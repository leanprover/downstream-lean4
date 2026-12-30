import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync } from "node:fs";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath, pathToFileURL } from "node:url";

import {
  bytesEqual,
  createHrtimeMsClock,
  hashTrackedFiles,
  inspectEmscriptenConLechePackage,
  inspectFirConLechePackage,
  makeIdentityVerifier,
  parseBackendSpecFor,
  registerJsTree,
  requireNonEmptyPath,
  sha256Json,
  summarizePhaseTimings,
  verifyFirSidecar,
  verifyManifestArtifact,
} from "../../lib/backend-common.mjs";
import { verifyConLecheVerdict } from "../vectors.mjs";

const sliceDir = resolve(dirname(fileURLToPath(import.meta.url)), "..");

export const CON_LECHE_BACKENDS = Object.freeze([
  "native",
  "vir-client-native",
  "fir-native",
  "emscripten",
]);

export const CON_LECHE_TIMING_PHASES = Object.freeze(["total", "execute"]);

function validateTimingPhase(timingPhase) {
  if (!CON_LECHE_TIMING_PHASES.includes(timingPhase)) {
    throw new Error(
      `invalid con-leche timing phase "${timingPhase}"; expected ${CON_LECHE_TIMING_PHASES.join("|")}`,
    );
  }
  return timingPhase;
}

export function parseConLecheBackendSpec(spec) {
  return parseBackendSpecFor(spec, CON_LECHE_BACKENDS, {
    pairedVirKinds: ["vir-client-native"],
    unknownPrefix: "unknown con-leche backend",
  });
}

async function createNativeBackend(spec, cfg, { timingPhase = "total" } = {}) {
  const rawBin =
    spec.overridePath ??
    cfg.nativeBin ??
    (cfg.projectDir ? join(cfg.projectDir, ".lake/build/bin/conLecheSliceBench") : null);
  const binPath = requireNonEmptyPath(
    rawBin,
    "native: missing binary path (pass --native-bin PATH or --project-dir PATH)",
  );
  if (!existsSync(binPath)) {
    throw new Error(
      `native con-leche bench binary not found at ${binPath} (build conLecheSliceBench or pass --native-bin PATH)`,
    );
  }
  const tracked = { binary: binPath };
  const hashes = await hashTrackedFiles(tracked);
  const scratchDir = await mkdtemp(join(tmpdir(), "hillclimb-con-leche-native-"));
  const timingBoundary =
    "in-process steady-state pure checkNdjsonCode (IO.monoNanosNow); excludes one-time builtinPreludeE init, process startup, and file I/O";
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
    async runOnce(inputBytes) {
      callSeq += 1;
      const inFile = join(scratchDir, `in-${callSeq}.ndjson`);
      const outFile = join(scratchDir, `out-${callSeq}.json`);
      await writeFile(inFile, inputBytes);
      const stdout = execFileSync(
        binPath,
        [
          "--input",
          inFile,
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
      const verified = verifyConLecheVerdict(rawBytes, null, "con-leche(native)");
      return {
        verdict: verified.verdict,
        label: verified.label,
        bytes: verified.bytes,
        elapsedNs,
        phaseTimings: summarizePhaseTimings([
          { marshalMs: 0, executeMs: elapsedNs / 1e6, decodeMs: 0, totalMs: elapsedNs / 1e6 },
        ]),
      };
    },
    async runSteady(inputBytes, { warmup = 2, repeats = 5 } = {}) {
      callSeq += 1;
      const inFile = join(scratchDir, `steady-in-${callSeq}.ndjson`);
      const outFile = join(scratchDir, `steady-out-${callSeq}.json`);
      await writeFile(inFile, inputBytes);
      const stdout = execFileSync(
        binPath,
        [
          "--input",
          inFile,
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
        throw new Error("native con-leche: nondeterministic verdict detected across repeats");
      }
      if (repeats > 1 && parsed.allRepeatsEqual !== true) {
        throw new Error(
          `native binary ${binPath} does not report allRepeatsEqual for repeats=${repeats}; rebuild conLecheSliceBench or pass --repeats 1`,
        );
      }
      const samplesNs = parsed.samplesNs.map(Number);
      const rawBytes = new Uint8Array(await readFile(outFile));
      const verified = verifyConLecheVerdict(rawBytes, null, "con-leche(native)");
      return {
        verdict: verified.verdict,
        label: verified.label,
        bytes: verified.bytes,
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
    async prepareNativeProfileCommand(inputBytes, { warmup = 2, repeats = 20, outBytesPath } = {}) {
      callSeq += 1;
      const inFile = join(scratchDir, `profile-in-${callSeq}.ndjson`);
      await writeFile(inFile, inputBytes);
      const args = [
        "--input",
        inFile,
        "--warmup",
        String(warmup),
        "--repeats",
        String(repeats),
        "--steady-only",
      ];
      if (outBytesPath) {
        args.push("--out-bytes", outBytesPath);
      }
      return { command: binPath, args, cwd: scratchDir };
    },
    async dispose() {
      await rm(scratchDir, { recursive: true, force: true });
    },
  };
}

async function createVirBackend(spec, cfg, { forProfile = false, timingPhase = "total" } = {}) {
  const virRoot = requireNonEmptyPath(cfg.virRoot, "vir-client-native: --vir-root PATH is required");
  const wasmPath = requireNonEmptyPath(
    spec.overridePath ??
      (forProfile
        ? cfg.virClientNativeDevWasm ??
          (cfg.virClientNativeWasm &&
          existsSync(cfg.virClientNativeWasm) &&
          existsSync(cfg.virClientNativeWasm.replace(/\.wasm$/, ".dev.wasm"))
            ? cfg.virClientNativeWasm.replace(/\.wasm$/, ".dev.wasm")
            : cfg.virClientNativeWasm)
        : cfg.virClientNativeWasm),
    "vir-client-native: Wasm path is required (pass --vir-client-native-wasm PATH)",
  );
  const irpkgPath = requireNonEmptyPath(
    spec.overrideIrpkgPath ?? cfg.virClientNativeIrpkg,
    "vir-client-native: .irpkg path is required (pass --vir-client-native-irpkg PATH)",
  );
  const runtimeJsPath = join(virRoot, "web/src/vir-runtime-node.js");
  for (const [label, p] of [
    ["Wasm binary", wasmPath],
    [".irpkg", irpkgPath],
    ["VIR Node runtime JS", runtimeJsPath],
  ]) {
    if (!existsSync(p)) {
      throw new Error(`vir-client-native con-leche: ${label} not found at ${p}`);
    }
  }

  const tracked = {
    wasm: wasmPath,
    irpkg: irpkgPath,
    runtimeJs: runtimeJsPath,
  };
  const virRuntimeJsTree = registerJsTree(tracked, join(virRoot, "web/src"), "virRuntimeJs");
  const hashes = await hashTrackedFiles(tracked);
  const virRuntimeJsTreeSha256 = virRuntimeJsTree.computeTreeSha256(hashes);

  const exportName = "VirSliceConLeche.checkNdjsonCodeExport";
  const { createVirRuntime } = await import(pathToFileURL(runtimeJsPath).href);
  const [wasmBytes, irpkgBytes] = await Promise.all([
    readFile(wasmPath),
    readFile(irpkgPath),
  ]);

  const t0 = performance.now();
  const runtime = await createVirRuntime({ wasmBytes, irPackageSet: [irpkgBytes] });
  try {
    assert.notEqual(
      runtime.findManifestEntry(exportName),
      null,
      `vir-client-native con-leche: missing export "${exportName}" in ${irpkgPath}`,
    );
    // Warm up one-time builtinPreludeE initialization before steady-state calls.
    const warmCode = runtime.call(exportName, new Uint8Array(0));
    verifyConLecheVerdict(warmCode, null, "con-leche(vir-warmup)");
  } catch (error) {
    runtime.dispose();
    throw error;
  }
  const prepareMs = performance.now() - t0;

  const timingBoundary =
    timingPhase === "execute"
      ? `VIR execute phase (VirRuntime.callTimed ${exportName} -> vir_call_resolved_objects): pure IR interpreter + native lean_nat_hash; ByteArray lowering and verdict decoding excluded; excludes one-time builtinPreludeE init`
      : `VIR runtime.call(${exportName}) including ByteArray lowering, IR interpretation, and verdict decoding; excludes one-time builtinPreludeE init`;
  const executionFingerprint = sha256Json({
    kind: "vir-wasm-client-native",
    exportName,
    wasmSha256: hashes.wasm.sha256,
    irpkgSha256: hashes.irpkg.sha256,
    virRuntimeJsTreeSha256,
  });
  const identity = {
    backend: "vir-client-native",
    label: spec.label,
    kind: "vir-wasm-client-native",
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
    virRuntimeJsFileCount: virRuntimeJsTree.files.length,
    virRuntimeJsTreeSha256,
    forProfile,
  };
  identity.identitySha256 = sha256Json(identity);

  const hasCallTimed = typeof runtime.callTimed === "function";
  if (timingPhase === "execute" && !hasCallTimed) {
    runtime.dispose();
    throw new Error(
      `vir-client-native con-leche: --timing-phase execute requires VirRuntime.callTimed (not found in ${runtimeJsPath})`,
    );
  }

  const measureCall = (inputBytes) => {
    if (hasCallTimed) {
      const start = process.hrtime.bigint();
      const { value: rawCode, timings } = runtime.callTimed(exportName, inputBytes);
      const totalNs = Number(process.hrtime.bigint() - start);
      if (timingPhase === "execute" && !Number.isFinite(timings?.executeMs)) {
        throw new Error(
          `vir-client-native con-leche: VirRuntime.callTimed did not return numeric timings.executeMs`,
        );
      }
      const elapsedNs =
        timingPhase === "execute" ? Math.round(timings.executeMs * 1e6) : totalNs;
      return {
        rawCode,
        elapsedNs,
        phase: timings
          ? {
              marshalMs: timings.marshalMs,
              executeMs: timings.executeMs,
              decodeMs: timings.decodeMs,
              totalMs: totalNs / 1e6,
            }
          : null,
      };
    }
    const start = process.hrtime.bigint();
    const rawCode = runtime.call(exportName, inputBytes);
    const totalNs = Number(process.hrtime.bigint() - start);
    return { rawCode, elapsedNs: totalNs, phase: null };
  };

  return {
    id: "vir-client-native",
    label: spec.label,
    kind: "wasm",
    profileMode: "v8-cpu",
    timingPhase,
    timingBoundary,
    sidecarPath: null,
    prepareMs,
    identity,
    verifyIdentity: makeIdentityVerifier(tracked, hashes),
    async runOnce(inputBytes, { skipCanonicalBytes = false } = {}) {
      const { rawCode, elapsedNs, phase } = measureCall(inputBytes);
      if (skipCanonicalBytes) {
        return { rawCode, bytes: null, elapsedNs };
      }
      const verified = verifyConLecheVerdict(rawCode, null, "con-leche(vir-client-native)");
      return {
        verdict: verified.verdict,
        label: verified.label,
        bytes: verified.bytes,
        elapsedNs,
        phaseTimings: phase ? summarizePhaseTimings([phase]) : null,
      };
    },
    async runSteady(inputBytes, { warmup = 2, repeats = 5 } = {}) {
      for (let w = 0; w < warmup; w += 1) {
        measureCall(inputBytes);
      }
      const samplesNs = [];
      const phaseSamples = [];
      let firstBytes = null;
      let lastVerified = null;
      for (let r = 0; r < repeats; r += 1) {
        const { rawCode, elapsedNs, phase } = measureCall(inputBytes);
        samplesNs.push(elapsedNs);
        if (phase) phaseSamples.push(phase);
        const verified = verifyConLecheVerdict(rawCode, null, "con-leche(vir-client-native)");
        if (firstBytes === null) firstBytes = verified.bytes;
        else {
          assert.ok(
            bytesEqual(verified.bytes, firstBytes),
            `vir-client-native con-leche: repeat ${r + 1} drifted from repeat 1`,
          );
        }
        lastVerified = verified;
      }
      if (!lastVerified) {
        const { rawCode } = measureCall(inputBytes);
        lastVerified = verifyConLecheVerdict(rawCode, null, "con-leche(vir-client-native)");
      }
      return {
        verdict: lastVerified.verdict,
        label: lastVerified.label,
        bytes: lastVerified.bytes,
        samplesNs,
        phaseTimings: summarizePhaseTimings(phaseSamples),
        allRepeatsValidated: true,
      };
    },
    finalizeProfileResult(res) {
      return verifyConLecheVerdict(res.rawCode, null, "con-leche(vir-client-native)");
    },
    async dispose() {
      runtime.dispose();
    },
  };
}

async function createFirNativeBackend(spec, cfg, { timingPhase = "total" } = {}) {
  const pkgDir = requireNonEmptyPath(
    spec.overridePath ?? cfg.firPackage,
    "fir-native: package directory is required (pass --fir-package DIR or --fir-root DIR)",
  );
  if (!existsSync(pkgDir)) {
    throw new Error(`fir-native con-leche: package directory not found at "${pkgDir}"`);
  }
  const pkg = inspectFirConLechePackage(pkgDir);
  if (!pkg.valid) {
    throw new Error(
      `fir-native con-leche: package at "${pkgDir}" is missing required file(s): ${pkg.missing.join(", ")}`,
    );
  }
  const { manifestPath, manifest, wasmPath, rtOpsPath, hasRtOps, sidecarPath, hasSidecar } = pkg;

  const hasExplicitFirRuntime =
    cfg.firRuntime !== null && cfg.firRuntime !== undefined && !cfg._discoveredFirRuntime;
  let runtimePath;
  if (hasExplicitFirRuntime) {
    runtimePath = resolve(cfg.firRuntime);
    if (!existsSync(runtimePath)) {
      throw new Error(
        `fir-native con-leche: explicit --fir-runtime path not found at "${runtimePath}"`,
      );
    }
  } else {
    const pkgLocalCandidates = [
      join(pkgDir, "fir-wasm-runtime.mjs"),
      resolve(pkgDir, "../../wasm-runtime/fir-wasm-runtime.mjs"),
      resolve(pkgDir, "../../../integration/wasm-runtime/fir-wasm-runtime.mjs"),
    ];
    const discoveredFallback = cfg.firRuntime ? [resolve(cfg.firRuntime)] : [];
    const candidates = spec.overridePath
      ? [...pkgLocalCandidates, ...discoveredFallback]
      : [...discoveredFallback, ...pkgLocalCandidates];
    runtimePath = candidates.find((p) => existsSync(p));
    if (!runtimePath) {
      throw new Error(
        `fir-native con-leche: fir-wasm-runtime.mjs not found (pass --fir-runtime PATH or --fir-root DIR; checked ${candidates.join(", ")})`,
      );
    }
  }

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
    await verifyFirSidecar(sidecarPath, wasmPath, hashes.wasm, "fir-native con-leche");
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

  const entryName =
    manifest.entry ??
    manifest.entryName ??
    "FirSliceConLeche.checkNdjsonCode";
  assert.equal(
    typeof fir.exports[entryName],
    "function",
    `fir-native con-leche: missing Wasm export "${entryName}" in ${wasmPath}`,
  );

  // Warm up once without rewinding so persistent builtinPreludeE initializes
  // cleanly before steady-state callRewound snapshots fir_heap_frontier().
  const warmPtr = firRuntimeMod.encodeByteArray(
    fir.exports,
    new Uint8Array(0),
    { persistent: true },
  );
  const warmCode = fir.exports[entryName](warmPtr) >>> 0;
  verifyConLecheVerdict(warmCode, null, "con-leche(fir-warmup)");
  const prepareMs = performance.now() - t0;

  const timingBoundary =
    timingPhase === "execute"
      ? `FIR execute phase (${entryName} inside callRewound via process.hrtime.bigint()): pure Wasm NDJSON checking; ByteArray encoding and heap rewind excluded; excludes one-time builtinPreludeE init`
      : `FIR callRewound(${entryName}) including ByteArray encoding, Wasm NDJSON checking, and heap rewind; excludes one-time builtinPreludeE init`;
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

  const measureCall = (inputBytes) => {
    let marshalNs = 0;
    let executeNs = 0;
    let decodeNs = 0;
    const totalStart = process.hrtime.bigint();
    const { result: rawCode } = fir.callRewound((exports) => {
      const m0 = process.hrtime.bigint();
      const ptr = firRuntimeMod.encodeByteArray(exports, inputBytes, { persistent: true });
      const e0 = process.hrtime.bigint();
      marshalNs = Number(e0 - m0);
      const code = exports[entryName](ptr) >>> 0;
      const d0 = process.hrtime.bigint();
      executeNs = Number(d0 - e0);
      decodeNs = 0;
      return code;
    });
    const totalNs = Number(process.hrtime.bigint() - totalStart);
    return {
      rawCode,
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
    async runOnce(inputBytes, { skipCanonicalBytes = false } = {}) {
      const { rawCode, elapsedNs, phase } = measureCall(inputBytes);
      if (skipCanonicalBytes) {
        return { rawCode, bytes: null, elapsedNs };
      }
      const verified = verifyConLecheVerdict(rawCode, null, "con-leche(fir-native)");
      return {
        verdict: verified.verdict,
        label: verified.label,
        bytes: verified.bytes,
        elapsedNs,
        phaseTimings: summarizePhaseTimings([phase]),
      };
    },
    async runSteady(inputBytes, { warmup = 2, repeats = 5 } = {}) {
      for (let w = 0; w < warmup; w += 1) {
        measureCall(inputBytes);
      }
      const samplesNs = [];
      const phaseSamples = [];
      let firstBytes = null;
      let lastVerified = null;
      for (let r = 0; r < repeats; r += 1) {
        const { rawCode, elapsedNs, phase } = measureCall(inputBytes);
        samplesNs.push(elapsedNs);
        phaseSamples.push(phase);
        const verified = verifyConLecheVerdict(rawCode, null, "con-leche(fir-native)");
        if (firstBytes === null) firstBytes = verified.bytes;
        else {
          assert.ok(
            bytesEqual(verified.bytes, firstBytes),
            `fir-native con-leche: repeat ${r + 1} drifted from repeat 1`,
          );
        }
        lastVerified = verified;
      }
      if (!lastVerified) {
        const { rawCode } = measureCall(inputBytes);
        lastVerified = verifyConLecheVerdict(rawCode, null, "con-leche(fir-native)");
      }
      return {
        verdict: lastVerified.verdict,
        label: lastVerified.label,
        bytes: lastVerified.bytes,
        samplesNs,
        phaseTimings: summarizePhaseTimings(phaseSamples),
        allRepeatsValidated: true,
      };
    },
    finalizeProfileResult(res) {
      return verifyConLecheVerdict(res.rawCode, null, "con-leche(fir-native)");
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
    throw new Error(`emscripten con-leche: package directory not found at "${pkgDir}"`);
  }
  const pkg = inspectEmscriptenConLechePackage(pkgDir);
  if (!pkg.valid) {
    throw new Error(
      `emscripten con-leche: package at "${pkgDir}" is missing required file(s): ${pkg.missing.join(", ")}`,
    );
  }
  const { manifestPath, adapterPath, manifest, wasmPath, moduleJsPath } = pkg;

  const [wasmBytes, moduleJsBytes] = await Promise.all([
    readFile(wasmPath),
    readFile(moduleJsPath),
  ]);
  verifyManifestArtifact("wasm", wasmPath, wasmBytes, manifest.artifacts?.wasm, "Emscripten con-leche");
  verifyManifestArtifact("module", moduleJsPath, moduleJsBytes, manifest.artifacts?.module, "Emscripten con-leche");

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
  const adapter = await adapterMod.loadEmscriptenConLecheAdapter(manifestPath, {
    now: createHrtimeMsClock(),
  });
  const warmRes = adapter.check(new Uint8Array(0));
  verifyConLecheVerdict(warmRes.verdict, null, "con-leche(emscripten-warmup)");
  const prepareMs = performance.now() - t0;

  const timingBoundary =
    timingPhase === "execute"
      ? "Emscripten execute phase (adapter timings.executeMs via relative hrtime clock): excludes JS ByteArray copy/release and one-time builtinPreludeE init"
      : "Emscripten adapter.check(bytes) including JS<->Wasm ByteArray copy and verdict return; excludes one-time builtinPreludeE init";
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

  const measureCall = (inputBytes) => {
    const start = process.hrtime.bigint();
    const res = adapter.check(inputBytes);
    const totalNs = Number(process.hrtime.bigint() - start);
    if (timingPhase === "execute" && !Number.isFinite(res.timings?.executeMs)) {
      throw new Error(
        `emscripten con-leche: --timing-phase execute requires adapter timings.executeMs (not returned by ${adapterPath})`,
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
            decodeMs: res.timings.decodeMs ?? 0,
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
    async runOnce(inputBytes, { skipCanonicalBytes = false } = {}) {
      const { res, elapsedNs, phase } = measureCall(inputBytes);
      if (skipCanonicalBytes) {
        return { rawCode: res.verdict, bytes: null, elapsedNs };
      }
      const verified = verifyConLecheVerdict(res.verdict, null, "con-leche(emscripten)");
      return {
        verdict: verified.verdict,
        label: verified.label,
        bytes: verified.bytes,
        elapsedNs,
        phaseTimings: phase ? summarizePhaseTimings([phase]) : null,
      };
    },
    async runSteady(inputBytes, { warmup = 2, repeats = 5 } = {}) {
      for (let w = 0; w < warmup; w += 1) {
        measureCall(inputBytes);
      }
      const samplesNs = [];
      const phaseSamples = [];
      let firstBytes = null;
      let lastVerified = null;
      for (let r = 0; r < repeats; r += 1) {
        const { res, elapsedNs, phase } = measureCall(inputBytes);
        samplesNs.push(elapsedNs);
        if (phase) phaseSamples.push(phase);
        const verified = verifyConLecheVerdict(res.verdict, null, "con-leche(emscripten)");
        if (firstBytes === null) firstBytes = verified.bytes;
        else {
          assert.ok(
            bytesEqual(verified.bytes, firstBytes),
            `emscripten con-leche: repeat ${r + 1} drifted from repeat 1`,
          );
        }
        lastVerified = verified;
      }
      if (!lastVerified) {
        const { res } = measureCall(inputBytes);
        lastVerified = verifyConLecheVerdict(res.verdict, null, "con-leche(emscripten)");
      }
      return {
        verdict: lastVerified.verdict,
        label: lastVerified.label,
        bytes: lastVerified.bytes,
        samplesNs,
        phaseTimings: summarizePhaseTimings(phaseSamples),
        allRepeatsValidated: true,
      };
    },
    finalizeProfileResult(res) {
      return verifyConLecheVerdict(res.rawCode, null, "con-leche(emscripten)");
    },
    async dispose() {
      if (typeof adapter.dispose === "function") adapter.dispose();
    },
  };
}

export async function openConLecheBackend(specString, cfg, opts = {}) {
  const timingPhase = validateTimingPhase(opts.timingPhase ?? cfg.timingPhase ?? "total");
  const spec = parseConLecheBackendSpec(specString);
  const resolvedOpts = { ...opts, timingPhase };
  switch (spec.kind) {
    case "native":
      return createNativeBackend(spec, cfg, resolvedOpts);
    case "vir-client-native":
      return createVirBackend(spec, cfg, resolvedOpts);
    case "fir-native":
      return createFirNativeBackend(spec, cfg, resolvedOpts);
    case "emscripten":
      return createEmscriptenBackend(spec, cfg, resolvedOpts);
    default:
      throw new Error(`unhandled con-leche backend kind: ${spec.kind}`);
  }
}
