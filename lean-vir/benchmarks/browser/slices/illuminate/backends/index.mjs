import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync } from "node:fs";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath, pathToFileURL } from "node:url";

import {
  bytesEqual,
  createHrtimeMsClock,
  hashTrackedFiles,
  makeIdentityVerifier,
  parseBackendSpecFor,
  registerJsTree,
  requireNonEmptyPath,
  sha256Json,
  summarizePhaseTimings,
  verifyFirSidecar,
  verifyManifestArtifact,
} from "../../lib/backend-common.mjs";
import { verifyIlluminateSvg } from "../vectors.mjs";

const sliceDir = resolve(dirname(fileURLToPath(import.meta.url)), "..");

export const ILLUMINATE_BACKENDS = Object.freeze([
  "native",
  "vir",
  "fir-native",
  "emscripten",
]);

export const ILLUMINATE_TIMING_PHASES = Object.freeze(["total", "execute"]);

function validateTimingPhase(timingPhase) {
  if (!ILLUMINATE_TIMING_PHASES.includes(timingPhase)) {
    throw new Error(
      `invalid illuminate timing phase "${timingPhase}"; expected ${ILLUMINATE_TIMING_PHASES.join("|")}`,
    );
  }
  return timingPhase;
}

export function parseIlluminateBackendSpec(spec) {
  return parseBackendSpecFor(spec, ILLUMINATE_BACKENDS, {
    pairedVirKinds: ["vir"],
    unknownPrefix: "unknown illuminate backend",
  });
}

async function createNativeBackend(spec, cfg, { timingPhase = "total" } = {}) {
  const rawBin =
    spec.overridePath ??
    cfg.nativeBin ??
    (cfg.projectDir ? join(cfg.projectDir, ".lake/build/bin/illuminateSliceBench") : null);
  const binPath = requireNonEmptyPath(
    rawBin,
    "native: missing binary path (pass --native-bin PATH or --project-dir PATH)",
  );
  if (!existsSync(binPath)) {
    throw new Error(
      `native illuminate bench binary not found at ${binPath} (build illuminateSliceBench or pass --native-bin PATH)`,
    );
  }
  const tracked = { binary: binPath };
  const hashes = await hashTrackedFiles(tracked);
  const scratchDir = await mkdtemp(join(tmpdir(), "hillclimb-illuminate-native-"));
  const timingBoundary =
    "in-process pure renderSceneSvg (IO.monoNanosNow); excludes process startup and SVG file I/O";
  const executionFingerprint = sha256Json({
    kind: "native-lean-c",
    binarySha256: hashes.binary.sha256,
  });
  const identity = {
    backend: "native",
    label: spec.label,
    kind: "native-lean-c",
    timingPhase,
    timingBoundary,
    executionFingerprint,
    binaryPath: binPath,
    binarySha256: hashes.binary.sha256,
    binaryBytes: hashes.binary.bytes,
  };
  identity.identitySha256 = sha256Json(identity);

  let callSeq = 0;
  return {
    id: "native",
    label: spec.label,
    kind: "native",
    profileMode: "native",
    timingPhase,
    timingBoundary,
    sidecarPath: null,
    identity,
    verifyIdentity: makeIdentityVerifier(tracked, hashes),
    async runOnce(sceneId, count) {
      callSeq += 1;
      const outFile = join(scratchDir, `out-${callSeq}.svg`);
      const stdout = execFileSync(
        binPath,
        [
          "--scene",
          String(sceneId),
          "--count",
          String(count),
          "--out-bytes",
          outFile,
          "--warmup",
          "0",
          "--repeats",
          "1",
        ],
        { encoding: "utf8", maxBuffer: 32 * 1024 * 1024 },
      ).trim();
      const parsed = JSON.parse(stdout);
      const elapsedNs = Number(parsed.samplesNs[0]);
      const rawBytes = new Uint8Array(await readFile(outFile));
      const { svg, bytes } = verifyIlluminateSvg(rawBytes, "illuminate(native)");
      return {
        svg,
        bytes,
        elapsedNs,
        phaseTimings: summarizePhaseTimings([
          { marshalMs: 0, executeMs: elapsedNs / 1e6, decodeMs: 0, totalMs: elapsedNs / 1e6 },
        ]),
      };
    },
    async runSteady(sceneId, count, { warmup = 2, repeats = 5 } = {}) {
      callSeq += 1;
      const outFile = join(scratchDir, `steady-out-${callSeq}.svg`);
      const stdout = execFileSync(
        binPath,
        [
          "--scene",
          String(sceneId),
          "--count",
          String(count),
          "--out-bytes",
          outFile,
          "--warmup",
          String(warmup),
          "--repeats",
          String(repeats),
        ],
        { encoding: "utf8", maxBuffer: 32 * 1024 * 1024 },
      ).trim();
      const parsed = JSON.parse(stdout);
      if (parsed.allRepeatsEqual === false) {
        throw new Error("native illuminate: nondeterministic SVG output detected across repeats");
      }
      if (repeats > 1 && parsed.allRepeatsEqual !== true) {
        throw new Error(
          `native binary ${binPath} does not report allRepeatsEqual for repeats=${repeats}; rebuild illuminateSliceBench or pass --repeats 1`,
        );
      }
      const samplesNs = parsed.samplesNs.map(Number);
      const rawBytes = new Uint8Array(await readFile(outFile));
      const { svg, bytes } = verifyIlluminateSvg(rawBytes, "illuminate(native)");
      return {
        svg,
        bytes,
        samplesNs,
        phaseTimings: summarizePhaseTimings(
          samplesNs.map((ns) => ({
            marshalMs: 0,
            executeMs: ns / 1e6,
            decodeMs: 0,
            totalMs: ns / 1e6,
          })),
        ),
        allRepeatsValidated: parsed.allRepeatsEqual === true || repeats <= 1,
      };
    },
    async prepareNativeProfileCommand(sceneId, count, { warmup = 2, repeats = 100, outBytesPath } = {}) {
      const args = [
        "--scene",
        String(sceneId),
        "--count",
        String(count),
        "--warmup",
        String(warmup),
        "--repeats",
        String(repeats),
        "--steady-only",
      ];
      if (outBytesPath) args.push("--out-bytes", outBytesPath);
      return {
        command: binPath,
        args,
        cwd: scratchDir,
        parseOutputFile: async (p) => {
          const rawBytes = new Uint8Array(await readFile(p));
          return verifyIlluminateSvg(rawBytes, "illuminate(native)");
        },
      };
    },
    async dispose() {
      await rm(scratchDir, { recursive: true, force: true });
    },
  };
}

async function createVirBackend(spec, cfg, { forProfile = false, timingPhase = "total" } = {}) {
  const virRoot = requireNonEmptyPath(cfg.virRoot, `${spec.kind}: --vir-root PATH is required`);
  const wasmPath = requireNonEmptyPath(
    spec.overridePath ??
      (forProfile
        ? cfg.virDevWasm ??
          (cfg.virWasm
            ? existsSync(cfg.virWasm.replace(/\.wasm$/, ".dev.wasm"))
              ? cfg.virWasm.replace(/\.wasm$/, ".dev.wasm")
              : cfg.virWasm
            : join(virRoot, "web/public/vir-upstream.dev.wasm"))
        : cfg.virWasm ?? join(virRoot, "web/public/vir-upstream.wasm")),
    `${spec.kind}: Wasm path is required (pass --vir-wasm PATH)`,
  );
  const irpkgPath = requireNonEmptyPath(
    spec.overrideIrpkgPath ?? cfg.virIrpkg,
    "vir: .irpkg path is required (pass --vir-irpkg PATH)",
  );
  const runtimeJsPath = join(virRoot, "web/src/vir-runtime-node.js");
  for (const [label, p] of [
    ["Wasm binary", wasmPath],
    [".irpkg", irpkgPath],
    ["VIR Node runtime JS", runtimeJsPath],
  ]) {
    if (!existsSync(p)) throw new Error(`${spec.kind}: ${label} not found at ${p}`);
  }

  const slice = JSON.parse(await readFile(join(sliceDir, "slice.json"), "utf8"));
  const exportName = slice.entry.virExport;
  const tracked = {
    wasm: wasmPath,
    irpkg: irpkgPath,
    runtimeJs: runtimeJsPath,
  };
  const runtimeJsTree = registerJsTree(tracked, join(virRoot, "web/src"), "runtimeSrc");
  const hashes = await hashTrackedFiles(tracked);
  const runtimeJsTreeSha256 = runtimeJsTree.computeTreeSha256(hashes);

  const { createVirRuntime } = await import(pathToFileURL(runtimeJsPath).href);
  const [wasmBytes, irpkgBytes] = await Promise.all([readFile(wasmPath), readFile(irpkgPath)]);
  const t0 = performance.now();
  const runtime = await createVirRuntime({ wasmBytes, irPackageSet: [irpkgBytes] });
  const prepareMs = performance.now() - t0;
  const hasCallTimed = typeof runtime.callTimed === "function";
  try {
    assert.notEqual(
      runtime.findManifestEntry(exportName),
      null,
      `${spec.kind}: missing export ${exportName}`,
    );
    if (timingPhase === "execute" && !hasCallTimed) {
      throw new Error(
        `${spec.kind}: --timing-phase execute requires VirRuntime.callTimed (not exposed by ${runtimeJsPath})`,
      );
    }
  } catch (error) {
    runtime.dispose();
    throw error;
  }

  const timingBoundary =
    timingPhase === "execute"
      ? "VIR execute phase (VirRuntime.callTimed vir_call_resolved_objects): pure Wasm IR interpreter execution of renderSceneSvgExport; JS Nat lowering and SVG String lifting excluded"
      : hasCallTimed
        ? "VIR runtime.callTimed(renderSceneSvgExport) total duration including JS Nat lowering and SVG String lifting"
        : "VIR runtime.call(renderSceneSvgExport) including JS Nat lowering and SVG String lifting";
  const executionFingerprint = sha256Json({
    kind: "vir-wasm32-wasip1",
    exportName,
    wasmSha256: hashes.wasm.sha256,
    irpkgSha256: hashes.irpkg.sha256,
    runtimeJsTreeSha256,
  });
  const identity = {
    backend: "vir",
    label: spec.label,
    kind: "vir-wasm32-wasip1",
    timingPhase,
    timingBoundary,
    executionFingerprint,
    exportName,
    wasmPath,
    wasmSha256: hashes.wasm.sha256,
    wasmBytes: hashes.wasm.bytes,
    irpkgPath,
    irpkgSha256: hashes.irpkg.sha256,
    irpkgBytes: hashes.irpkg.bytes,
    runtimeJsPath,
    runtimeJsSha256: hashes.runtimeJs.sha256,
    runtimeJsFileCount: runtimeJsTree.files.length,
    runtimeJsTreeSha256,
    forProfile,
  };
  identity.identitySha256 = sha256Json(identity);

  const invokeRaw = (sceneId, count) =>
    runtime.call(exportName, BigInt(sceneId), BigInt(count));

  const invokeTimed = (sceneId, count) =>
    runtime.callTimed(exportName, BigInt(sceneId), BigInt(count));

  const measureCall = (sceneId, count) => {
    if (hasCallTimed) {
      const start = process.hrtime.bigint();
      const { value: rawSvg, timings } = invokeTimed(sceneId, count);
      const totalNs = Number(process.hrtime.bigint() - start);
      const elapsedNs =
        timingPhase === "execute" ? Math.round(timings.executeMs * 1e6) : totalNs;
      return {
        rawSvg,
        elapsedNs,
        phase: {
          marshalMs: timings.marshalMs,
          executeMs: timings.executeMs,
          decodeMs: timings.decodeMs,
          totalMs: totalNs / 1e6,
        },
      };
    }
    const start = process.hrtime.bigint();
    const rawSvg = invokeRaw(sceneId, count);
    const totalNs = Number(process.hrtime.bigint() - start);
    return { rawSvg, elapsedNs: totalNs, phase: null };
  };

  return {
    id: "vir",
    label: spec.label,
    kind: "wasm",
    profileMode: "v8-cpu",
    timingPhase,
    timingBoundary,
    sidecarPath: null,
    prepareMs,
    identity,
    verifyIdentity: makeIdentityVerifier(tracked, hashes),
    async runOnce(sceneId, count, { skipCanonicalBytes = false } = {}) {
      if (skipCanonicalBytes) {
        const start = process.hrtime.bigint();
        const rawSvg = invokeRaw(sceneId, count);
        const elapsedNs = Number(process.hrtime.bigint() - start);
        return { rawSvg, bytes: null, elapsedNs };
      }
      const { rawSvg, elapsedNs, phase } = measureCall(sceneId, count);
      const { svg, bytes } = verifyIlluminateSvg(rawSvg, "illuminate(vir)");
      return {
        svg,
        bytes,
        elapsedNs,
        phaseTimings: phase ? summarizePhaseTimings([phase]) : null,
      };
    },
    async runSteady(sceneId, count, { warmup = 2, repeats = 5 } = {}) {
      let lastRaw = null;
      for (let w = 0; w < warmup; w += 1) {
        lastRaw = measureCall(sceneId, count).rawSvg;
      }
      const samplesNs = [];
      const phaseSamples = [];
      let firstBytes = null;
      let lastSvg = null;
      let lastBytes = null;
      for (let r = 0; r < repeats; r += 1) {
        const { rawSvg, elapsedNs, phase } = measureCall(sceneId, count);
        samplesNs.push(elapsedNs);
        if (phase) phaseSamples.push(phase);
        const { svg, bytes } = verifyIlluminateSvg(rawSvg, "illuminate(vir)");
        if (firstBytes === null) firstBytes = bytes;
        else assert.ok(bytesEqual(bytes, firstBytes), `vir illuminate: repeat ${r + 1} drifted from repeat 1`);
        lastRaw = rawSvg;
        lastSvg = svg;
        lastBytes = bytes;
      }
      if (!lastSvg) {
        lastRaw = invokeRaw(sceneId, count);
        const verified = verifyIlluminateSvg(lastRaw, "illuminate(vir)");
        lastSvg = verified.svg;
        lastBytes = verified.bytes;
      }
      return {
        svg: lastSvg,
        bytes: lastBytes,
        samplesNs,
        phaseTimings: summarizePhaseTimings(phaseSamples),
        allRepeatsValidated: true,
      };
    },
    finalizeProfileResult(res) {
      return verifyIlluminateSvg(res.rawSvg, "illuminate(vir)");
    },
    async dispose() {
      runtime.dispose();
    },
  };
}

/**
 * FIR v4.37.1 `integration/examples/` + `fir-wasm-runtime.mjs` backend for
 * `illuminate` (`Nat -> Nat -> String`).
 */
async function createFirNativeBackend(spec, cfg, { timingPhase = "total" } = {}) {
  const pkgDir = requireNonEmptyPath(
    spec.overridePath ?? cfg.firPackage,
    "fir-native: package directory is required (pass --fir-package DIR)",
  );
  if (!existsSync(pkgDir)) {
    throw new Error(`fir-native illuminate: package directory not found at "${pkgDir}"`);
  }

  const manifestCandidates = [
    join(pkgDir, "illuminate.wasm.manifest.json"),
    join(pkgDir, "illuminate.wasm.json"),
    join(pkgDir, "manifest.json"),
  ];
  const manifestPath = manifestCandidates.find((p) => existsSync(p)) ?? null;
  const manifest = manifestPath ? JSON.parse(await readFile(manifestPath, "utf8")) : {};

  const wasmPath = join(pkgDir, manifest.wasmFile ?? manifest.wasm ?? "illuminate.wasm");
  if (!existsSync(wasmPath)) {
    throw new Error(`fir-native illuminate: missing required Wasm file ${wasmPath}`);
  }

  let runtimePath = null;
  if (cfg.firRuntime !== undefined && cfg.firRuntime !== null) {
    runtimePath = requireNonEmptyPath(
      cfg.firRuntime,
      "fir-native illuminate: --fir-runtime PATH must be a non-empty file path",
    );
    if (!existsSync(runtimePath)) {
      throw new Error(
        `fir-native illuminate: explicit --fir-runtime not found at "${runtimePath}"`,
      );
    }
  } else {
    const runtimeCandidates = [
      join(pkgDir, "fir-wasm-runtime.mjs"),
      resolve(pkgDir, "../../wasm-runtime/fir-wasm-runtime.mjs"),
      resolve(pkgDir, "../../../integration/wasm-runtime/fir-wasm-runtime.mjs"),
    ];
    runtimePath = runtimeCandidates.find((p) => existsSync(p)) ?? null;
    if (!runtimePath) {
      throw new Error(
        `fir-native illuminate: missing fir-wasm-runtime.mjs (pass --fir-runtime PATH or place it in ${pkgDir})`,
      );
    }
  }

  const rtOpsPath = `${wasmPath}.rt-ops.json`;
  const hasRtOps = existsSync(rtOpsPath);
  const sidecarPath = `${wasmPath}.functions.json`;
  const hasSidecar = existsSync(sidecarPath);

  const tracked = {
    wasm: wasmPath,
    manifest: manifestPath,
    rtOps: hasRtOps ? rtOpsPath : null,
    sidecar: hasSidecar ? sidecarPath : null,
    firRuntimeJs: runtimePath,
  };
  const packageJsTree = registerJsTree(tracked, pkgDir, "packageJs");
  const hashes = await hashTrackedFiles(tracked);
  const packageJsTreeSha256 = packageJsTree.computeTreeSha256(hashes);

  let sidecarDoc = null;
  if (hasSidecar) {
    await verifyFirSidecar(sidecarPath, wasmPath, hashes.wasm, "fir-native illuminate");
    sidecarDoc = JSON.parse(await readFile(sidecarPath, "utf8"));
  }
  const rtOps = hasRtOps ? JSON.parse(await readFile(rtOpsPath, "utf8")) : [];

  const [wasmBytes, firRuntimeMod] = await Promise.all([
    readFile(wasmPath),
    import(pathToFileURL(runtimePath).href),
  ]);

  const allowFrontierShims = manifest.runtimeMode === "diagnostic-frontier";
  const expectedMaxFrontierImports =
    Number.isInteger(manifest.maxFrontierImports) ? manifest.maxFrontierImports : null;

  const t0 = performance.now();
  const fir = await firRuntimeMod.instantiateFirModule(wasmBytes, {
    allowFrontierShims,
    expectedMaxFrontierImports,
    rtOps,
    sidecarDoc,
  });
  const prepareMs = performance.now() - t0;

  const entryName =
    manifest.entry ??
    manifest.entryName ??
    "VirSliceIlluminate_renderSceneSvgExport";
  assert.equal(
    typeof fir.exports[entryName],
    "function",
    `fir-native illuminate: missing Wasm export "${entryName}" in ${wasmPath}`,
  );

  const timingBoundary =
    timingPhase === "execute"
      ? `FIR execute phase (${entryName} inside callRewound via process.hrtime.bigint()): pure Wasm SVG render; Nat encoding, UTF-8 String decoding, and heap rewind excluded`
      : `FIR callRewound(${entryName}) including Nat encoding, Wasm SVG render, UTF-8 String decoding, and heap rewind`;
  const executionFingerprint = sha256Json({
    kind: "fir-resident-wasm",
    entry: entryName,
    wasmSha256: hashes.wasm.sha256,
    manifestSha256: hashes.manifest?.sha256 ?? null,
    rtOpsSha256: hasRtOps ? hashes.rtOps.sha256 : null,
    firRuntimeJsSha256: hashes.firRuntimeJs.sha256,
    packageJsTreeSha256,
  });
  const identity = {
    backend: "fir-native",
    label: spec.label,
    kind: "fir-resident-wasm",
    timingPhase,
    timingBoundary,
    executionFingerprint,
    entry: entryName,
    zeroImport: fir.zeroImport,
    packageDir: pkgDir,
    wasmPath,
    wasmSha256: hashes.wasm.sha256,
    wasmBytes: hashes.wasm.bytes,
    manifestSha256: hashes.manifest?.sha256 ?? null,
    rtOpsPath: hasRtOps ? rtOpsPath : null,
    rtOpsSha256: hasRtOps ? hashes.rtOps.sha256 : null,
    firRuntimeJsPath: runtimePath,
    firRuntimeJsSha256: hashes.firRuntimeJs.sha256,
    packageJsFileCount: packageJsTree.files.length,
    packageJsTreeSha256,
    sidecarPath: hasSidecar ? sidecarPath : null,
    sidecarSha256: hasSidecar ? hashes.sidecar.sha256 : null,
  };
  identity.identitySha256 = sha256Json(identity);

  const measureCall = (sceneId, count) => {
    let marshalNs = 0;
    let executeNs = 0;
    let decodeNs = 0;
    const totalStart = process.hrtime.bigint();
    const { result: rawSvg } = fir.callRewound((exports) => {
      const m0 = process.hrtime.bigint();
      const sWord = firRuntimeMod.encodeNat(exports, sceneId);
      const cWord = firRuntimeMod.encodeNat(exports, count);
      const e0 = process.hrtime.bigint();
      marshalNs = Number(e0 - m0);
      const ptr = exports[entryName](sWord, cWord) >>> 0;
      const d0 = process.hrtime.bigint();
      executeNs = Number(d0 - e0);
      const svg = firRuntimeMod.decodeString(new DataView(exports.memory.buffer), ptr);
      decodeNs = Number(process.hrtime.bigint() - d0);
      return svg;
    });
    const totalNs = Number(process.hrtime.bigint() - totalStart);
    return {
      rawSvg,
      elapsedNs: timingPhase === "execute" ? executeNs : totalNs,
      phase: {
        marshalMs: marshalNs / 1e6,
        executeMs: executeNs / 1e6,
        decodeMs: decodeNs / 1e6,
        totalMs: totalNs / 1e6,
      },
    };
  };

  return {
    id: "fir-native",
    label: spec.label,
    kind: "wasm",
    profileMode: "v8-cpu",
    timingPhase,
    timingBoundary,
    sidecarPath: hasSidecar ? sidecarPath : null,
    prepareMs,
    identity,
    verifyIdentity: makeIdentityVerifier(tracked, hashes),
    async runOnce(sceneId, count, { skipCanonicalBytes = false } = {}) {
      const { rawSvg, elapsedNs, phase } = measureCall(sceneId, count);
      if (skipCanonicalBytes) {
        return { rawSvg, bytes: null, elapsedNs };
      }
      const { svg, bytes } = verifyIlluminateSvg(rawSvg, "illuminate(fir-native)");
      return {
        svg,
        bytes,
        elapsedNs,
        phaseTimings: summarizePhaseTimings([phase]),
      };
    },
    async runSteady(sceneId, count, { warmup = 2, repeats = 5 } = {}) {
      let lastRaw = null;
      for (let w = 0; w < warmup; w += 1) {
        lastRaw = measureCall(sceneId, count).rawSvg;
      }
      const samplesNs = [];
      const phaseSamples = [];
      let firstBytes = null;
      let lastSvg = null;
      let lastBytes = null;
      for (let r = 0; r < repeats; r += 1) {
        const { rawSvg, elapsedNs, phase } = measureCall(sceneId, count);
        samplesNs.push(elapsedNs);
        phaseSamples.push(phase);
        const { svg, bytes } = verifyIlluminateSvg(rawSvg, "illuminate(fir-native)");
        if (firstBytes === null) firstBytes = bytes;
        else assert.ok(bytesEqual(bytes, firstBytes), `fir-native illuminate: repeat ${r + 1} drifted from repeat 1`);
        lastRaw = rawSvg;
        lastSvg = svg;
        lastBytes = bytes;
      }
      if (!lastSvg) {
        lastRaw = measureCall(sceneId, count).rawSvg;
        const verified = verifyIlluminateSvg(lastRaw, "illuminate(fir-native)");
        lastSvg = verified.svg;
        lastBytes = verified.bytes;
      }
      return {
        svg: lastSvg,
        bytes: lastBytes,
        samplesNs,
        phaseTimings: summarizePhaseTimings(phaseSamples),
        allRepeatsValidated: true,
      };
    },
    finalizeProfileResult(res) {
      return verifyIlluminateSvg(res.rawSvg, "illuminate(fir-native)");
    },
    async dispose() {},
  };
}

async function createEmscriptenBackend(spec, cfg, { forProfile = false, timingPhase = "total" } = {}) {
  const pkgDir = requireNonEmptyPath(
    spec.overridePath ??
      (forProfile && cfg.emscriptenProfilePackage
        ? cfg.emscriptenProfilePackage
        : cfg.emscriptenPackage),
    "emscripten: package directory is required (pass --emscripten-package DIR)",
  );
  if (!existsSync(pkgDir)) {
    throw new Error(`emscripten illuminate: package directory not found at "${pkgDir}"`);
  }
  const manifestPath = join(pkgDir, "illuminate.manifest.json");
  const adapterPath = join(pkgDir, "illuminate-emscripten-adapter.mjs");
  for (const p of [manifestPath, adapterPath]) {
    if (!existsSync(p)) throw new Error(`emscripten illuminate: missing required file ${p}`);
  }
  const manifest = JSON.parse(await readFile(manifestPath, "utf8"));
  const wasmPath = join(pkgDir, manifest.artifacts?.wasm?.file ?? "illuminate.wasm");
  const moduleJsPath = join(pkgDir, manifest.artifacts?.module?.file ?? "illuminate.mjs");
  for (const p of [wasmPath, moduleJsPath]) {
    if (!existsSync(p)) throw new Error(`emscripten illuminate: missing required file ${p}`);
  }

  const [wasmBytes, moduleJsBytes] = await Promise.all([
    readFile(wasmPath),
    readFile(moduleJsPath),
  ]);
  verifyManifestArtifact("wasm", wasmPath, wasmBytes, manifest.artifacts?.wasm, "Emscripten illuminate");
  verifyManifestArtifact("module", moduleJsPath, moduleJsBytes, manifest.artifacts?.module, "Emscripten illuminate");

  const tracked = {
    wasm: wasmPath,
    moduleJs: moduleJsPath,
    manifest: manifestPath,
    adapterJs: adapterPath,
  };
  const packageJsTree = registerJsTree(tracked, pkgDir, "packageJs");
  const hashes = await hashTrackedFiles(tracked);
  const packageJsTreeSha256 = packageJsTree.computeTreeSha256(hashes);

  const adapterMod = await import(pathToFileURL(adapterPath).href);
  const t0 = performance.now();
  const adapter = await adapterMod.loadEmscriptenIlluminateAdapter(manifestPath, {
    now: createHrtimeMsClock(),
  });
  const prepareMs = performance.now() - t0;

  const timingBoundary =
    timingPhase === "execute"
      ? "Emscripten execute phase (adapter timings.executeMs via relative hrtime clock): excludes JS encode/decode"
      : "Emscripten adapter.render(sceneId, count) including JS<->Wasm SVG transfer";
  const executionFingerprint = sha256Json({
    kind: "lean-c-llvm-emscripten",
    wasmSha256: hashes.wasm.sha256,
    moduleJsSha256: hashes.moduleJs.sha256,
    manifestSha256: hashes.manifest.sha256,
    packageJsTreeSha256,
  });
  const identity = {
    backend: "emscripten",
    label: spec.label,
    kind: "lean-c-llvm-emscripten",
    timingPhase,
    timingBoundary,
    executionFingerprint,
    packageDir: pkgDir,
    wasmPath,
    wasmSha256: hashes.wasm.sha256,
    wasmBytes: hashes.wasm.bytes,
    moduleJsPath,
    moduleJsSha256: hashes.moduleJs.sha256,
    manifestSha256: hashes.manifest.sha256,
    packageJsFileCount: packageJsTree.files.length,
    packageJsTreeSha256,
    forProfile,
  };
  identity.identitySha256 = sha256Json(identity);

  const measureCall = (sceneId, count) => {
    const start = process.hrtime.bigint();
    const res = adapter.render(sceneId, count);
    const totalNs = Number(process.hrtime.bigint() - start);
    if (timingPhase === "execute" && !Number.isFinite(res.timings?.executeMs)) {
      throw new Error(
        `emscripten illuminate: --timing-phase execute requires adapter timings.executeMs (not returned by ${adapterPath})`,
      );
    }
    const elapsedNs =
      timingPhase === "execute" ? Math.round(res.timings.executeMs * 1e6) : totalNs;
    return {
      res,
      elapsedNs,
      phase: res.timings
        ? {
            marshalMs: res.timings.encodeMs ?? 0,
            executeMs: res.timings.executeMs ?? null,
            decodeMs: res.timings.decodeMs ?? null,
            totalMs: totalNs / 1e6,
          }
        : null,
    };
  };

  return {
    id: "emscripten",
    label: spec.label,
    kind: "wasm",
    profileMode: "v8-cpu",
    timingPhase,
    timingBoundary,
    sidecarPath: null,
    prepareMs,
    identity,
    verifyIdentity: makeIdentityVerifier(tracked, hashes),
    async runOnce(sceneId, count, { skipCanonicalBytes = false } = {}) {
      const { res, elapsedNs, phase } = measureCall(sceneId, count);
      if (skipCanonicalBytes) {
        return { rawSvg: res.svg, bytes: null, elapsedNs };
      }
      const { svg, bytes } = verifyIlluminateSvg(res.svg, "illuminate(emscripten)");
      return {
        svg,
        bytes,
        elapsedNs,
        phaseTimings: phase ? summarizePhaseTimings([phase]) : null,
      };
    },
    async runSteady(sceneId, count, { warmup = 2, repeats = 5 } = {}) {
      let lastRes = null;
      for (let w = 0; w < warmup; w += 1) {
        lastRes = measureCall(sceneId, count).res;
      }
      const samplesNs = [];
      const phaseSamples = [];
      let firstBytes = null;
      let lastSvg = null;
      let lastBytes = null;
      for (let r = 0; r < repeats; r += 1) {
        const { res, elapsedNs, phase } = measureCall(sceneId, count);
        samplesNs.push(elapsedNs);
        if (phase) phaseSamples.push(phase);
        const { svg, bytes } = verifyIlluminateSvg(res.svg, "illuminate(emscripten)");
        if (firstBytes === null) firstBytes = bytes;
        else assert.ok(bytesEqual(bytes, firstBytes), `emscripten illuminate: repeat ${r + 1} drifted from repeat 1`);
        lastRes = res;
        lastSvg = svg;
        lastBytes = bytes;
      }
      if (!lastSvg) {
        lastRes = measureCall(sceneId, count).res;
        const verified = verifyIlluminateSvg(lastRes.svg, "illuminate(emscripten)");
        lastSvg = verified.svg;
        lastBytes = verified.bytes;
      }
      return {
        svg: lastSvg,
        bytes: lastBytes,
        samplesNs,
        phaseTimings: summarizePhaseTimings(phaseSamples),
        allRepeatsValidated: true,
      };
    },
    finalizeProfileResult(res) {
      return verifyIlluminateSvg(res.rawSvg, "illuminate(emscripten)");
    },
    async dispose() {
      if (typeof adapter.dispose === "function") adapter.dispose();
    },
  };
}

export async function openIlluminateBackend(specString, cfg, opts = {}) {
  const timingPhase = validateTimingPhase(opts.timingPhase ?? cfg.timingPhase ?? "total");
  const spec = parseIlluminateBackendSpec(specString);
  const resolvedOpts = { ...opts, timingPhase };
  switch (spec.kind) {
    case "native":
      return createNativeBackend(spec, cfg, resolvedOpts);
    case "vir":
      return createVirBackend(spec, cfg, resolvedOpts);
    case "fir-native":
      return createFirNativeBackend(spec, cfg, resolvedOpts);
    case "emscripten":
      return createEmscriptenBackend(spec, cfg, resolvedOpts);
    default:
      throw new Error(`unhandled illuminate backend kind: ${spec.kind}`);
  }
}
