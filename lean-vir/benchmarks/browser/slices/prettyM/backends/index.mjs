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
  makeIdentityVerifier,
  parseBackendSpecFor,
  registerJsTree,
  requireNonEmptyPath,
  sha256Json,
  summarizePhaseTimings,
  verifyFirSidecar,
  verifyManifestArtifact,
} from "../../lib/backend-common.mjs";
import {
  canonicalTraceBytes,
  normalizePrettyRequest,
  normalizeTrace,
  normalizeVirTrace,
} from "../vectors.mjs";

const sliceDir = resolve(dirname(fileURLToPath(import.meta.url)), "..");

export const PRETTY_M_BACKENDS = Object.freeze([
  "native",
  "vir",
  "fir-native",
  "emscripten",
]);

export const PRETTY_M_TIMING_PHASES = Object.freeze(["total", "execute"]);

const JSON_TRACE_CARRIERS = Object.freeze({
  allowBigInt: false,
  allowNumber: false,
  allowString: true,
});

const ADAPTER_TRACE_CARRIERS = Object.freeze({
  allowBigInt: true,
  allowNumber: true,
  allowString: false,
});

function validateTimingPhase(timingPhase) {
  if (!PRETTY_M_TIMING_PHASES.includes(timingPhase)) {
    throw new Error(
      `invalid prettyM timing phase "${timingPhase}"; expected ${PRETTY_M_TIMING_PHASES.join("|")}`,
    );
  }
  return timingPhase;
}

export function parsePrettyMBackendSpec(spec) {
  return parseBackendSpecFor(spec, PRETTY_M_BACKENDS, {
    pairedVirKinds: ["vir"],
    unknownPrefix: "unknown prettyM backend",
  });
}

async function createNativeBackend(spec, cfg, { timingPhase = "total" } = {}) {
  const rawBin =
    spec.overridePath ??
    cfg.nativeBin ??
    (cfg.projectDir ? join(cfg.projectDir, ".lake/build/bin/prettyMSliceBench") : null);
  const binPath = requireNonEmptyPath(
    rawBin,
    "native: missing binary path (pass --native-bin PATH or --project-dir PATH)",
  );
  if (!existsSync(binPath)) {
    throw new Error(
      `native prettyM bench binary not found at ${binPath} (build prettyMSliceBench or pass --native-bin PATH)`,
    );
  }
  const tracked = { binary: binPath };
  const hashes = await hashTrackedFiles(tracked);
  const scratchDir = await mkdtemp(join(tmpdir(), "hillclimb-prettym-native-"));
  const timingBoundary =
    "in-process pure prettyFormatTraceRaw (IO.monoNanosNow); compact JSON request parsed once outside timer";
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
    async runOnce(request) {
      callSeq += 1;
      const inFile = join(scratchDir, `in-${callSeq}.json`);
      const outFile = join(scratchDir, `out-${callSeq}.json`);
      await writeFile(inFile, JSON.stringify(request), "utf8");
      const stdout = execFileSync(
        binPath,
        ["--input", inFile, "--out-bytes", outFile, "--warmup", "0", "--repeats", "1"],
        { encoding: "utf8", maxBuffer: 32 * 1024 * 1024 },
      ).trim();
      const parsed = JSON.parse(stdout);
      const elapsedNs = Number(parsed.samplesNs[0]);
      const trace = normalizeTrace(JSON.parse(await readFile(outFile, "utf8")), {
        context: "prettyM(native)",
        ...JSON_TRACE_CARRIERS,
      });
      return {
        trace,
        bytes: canonicalTraceBytes(trace, JSON_TRACE_CARRIERS),
        elapsedNs,
        phaseTimings: summarizePhaseTimings([
          { marshalMs: 0, executeMs: elapsedNs / 1e6, decodeMs: 0, totalMs: elapsedNs / 1e6 },
        ]),
      };
    },
    async runSteady(request, { warmup = 2, repeats = 5 } = {}) {
      callSeq += 1;
      const inFile = join(scratchDir, `steady-in-${callSeq}.json`);
      const outFile = join(scratchDir, `steady-out-${callSeq}.json`);
      await writeFile(inFile, JSON.stringify(request), "utf8");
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
        throw new Error("native prettyM: nondeterministic output detected across repeats");
      }
      if (repeats > 1 && parsed.allRepeatsEqual !== true) {
        throw new Error(
          `native binary ${binPath} does not report allRepeatsEqual for repeats=${repeats}; rebuild prettyMSliceBench or pass --repeats 1`,
        );
      }
      const samplesNs = parsed.samplesNs.map(Number);
      const trace = normalizeTrace(JSON.parse(await readFile(outFile, "utf8")), {
        context: "prettyM(native)",
        ...JSON_TRACE_CARRIERS,
      });
      return {
        trace,
        bytes: canonicalTraceBytes(trace, JSON_TRACE_CARRIERS),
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
    async prepareNativeProfileCommand(request, { warmup = 2, repeats = 100, outBytesPath } = {}) {
      callSeq += 1;
      const inFile = join(scratchDir, `profile-in-${callSeq}.json`);
      await writeFile(inFile, JSON.stringify(request), "utf8");
      const args = [
        "--input",
        inFile,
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
          const trace = normalizeTrace(JSON.parse(await readFile(p, "utf8")), {
            context: "prettyM(native)",
            ...JSON_TRACE_CARRIERS,
          });
          return { trace, bytes: canonicalTraceBytes(trace, JSON_TRACE_CARRIERS) };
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
      ? "VIR execute phase (VirRuntime.callTimed vir_call_resolved_objects): pure Wasm IR interpreter execution of prettyFormatTraceRaw; JS<->Wasm lowering, lifting, event reversal, and canonicalization excluded"
      : hasCallTimed
        ? "VIR runtime.callTimed(prettyFormatTraceRaw) total duration including JS<->Wasm Std.Format lowering & raw trace lifting; event reversal and canonicalization excluded from timer"
        : "VIR runtime.call(prettyFormatTraceRaw) including JS<->Wasm Std.Format lowering & raw trace lifting; event reversal and canonicalization excluded from timer";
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

  const invokeRaw = (normReq) =>
    runtime.call(
      exportName,
      normReq.virFormat,
      normReq.width,
      normReq.indent,
      normReq.column,
    );

  const invokeTimed = (normReq) =>
    runtime.callTimed(
      exportName,
      normReq.virFormat,
      normReq.width,
      normReq.indent,
      normReq.column,
    );

  const measureCall = (normReq) => {
    if (hasCallTimed) {
      const start = process.hrtime.bigint();
      const { value: raw, timings } = invokeTimed(normReq);
      const totalNs = Number(process.hrtime.bigint() - start);
      const elapsedNs =
        timingPhase === "execute" ? Math.round(timings.executeMs * 1e6) : totalNs;
      return {
        raw,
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
    const raw = invokeRaw(normReq);
    const totalNs = Number(process.hrtime.bigint() - start);
    return { raw, elapsedNs: totalNs, phase: null };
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
    prepareRequest(request) {
      return normalizePrettyRequest(request);
    },
    async runOnce(request, { skipCanonicalBytes = false, preNormalizedRequest = null } = {}) {
      const normReq = preNormalizedRequest ?? normalizePrettyRequest(request);
      if (skipCanonicalBytes) {
        const start = process.hrtime.bigint();
        const raw = invokeRaw(normReq);
        const elapsedNs = Number(process.hrtime.bigint() - start);
        return { rawVirTrace: raw, bytes: null, elapsedNs };
      }
      const { raw, elapsedNs, phase } = measureCall(normReq);
      const trace = normalizeVirTrace(raw, "prettyM(vir)");
      return {
        trace,
        bytes: canonicalTraceBytes(trace, JSON_TRACE_CARRIERS),
        elapsedNs,
        phaseTimings: phase ? summarizePhaseTimings([phase]) : null,
      };
    },
    async runSteady(request, { warmup = 2, repeats = 5 } = {}) {
      const normReq = normalizePrettyRequest(request);
      let lastRaw = null;
      for (let w = 0; w < warmup; w += 1) {
        lastRaw = measureCall(normReq).raw;
      }
      const samplesNs = [];
      const phaseSamples = [];
      let firstBytes = null;
      let lastTrace = null;
      let lastBytes = null;
      for (let r = 0; r < repeats; r += 1) {
        const { raw, elapsedNs, phase } = measureCall(normReq);
        samplesNs.push(elapsedNs);
        if (phase) phaseSamples.push(phase);
        const trace = normalizeVirTrace(raw, "prettyM(vir)");
        const bytes = canonicalTraceBytes(trace, JSON_TRACE_CARRIERS);
        if (firstBytes === null) firstBytes = bytes;
        else assert.ok(bytesEqual(bytes, firstBytes), `vir: repeat ${r + 1} drifted from repeat 1`);
        lastRaw = raw;
        lastTrace = trace;
        lastBytes = bytes;
      }
      if (!lastTrace) {
        lastRaw = invokeRaw(normReq);
        lastTrace = normalizeVirTrace(lastRaw, "prettyM(vir)");
        lastBytes = canonicalTraceBytes(lastTrace, JSON_TRACE_CARRIERS);
      }
      return {
        trace: lastTrace,
        bytes: lastBytes,
        samplesNs,
        phaseTimings: summarizePhaseTimings(phaseSamples),
        allRepeatsValidated: true,
      };
    },
    finalizeProfileResult(res) {
      const trace = normalizeVirTrace(res.rawVirTrace, "prettyM(vir)");
      return { trace, bytes: canonicalTraceBytes(trace, JSON_TRACE_CARRIERS) };
    },
    async dispose() {
      runtime.dispose();
    },
  };
}

async function createFirNativeBackend(spec, cfg, { timingPhase = "total" } = {}) {
  const pkgDir = requireNonEmptyPath(
    spec.overridePath ?? cfg.firPackage,
    "fir-native: package directory is required (pass --fir-package DIR)",
  );
  if (!existsSync(pkgDir)) {
    throw new Error(`fir-native: package directory not found at "${pkgDir}"`);
  }
  const wasmPath = join(pkgDir, "prettyM.wasm");
  const manifestPath = join(pkgDir, "prettyM.wasm.json");
  const buildPath = join(pkgDir, "BUILD.json");
  const adapterPath = join(pkgDir, "prettyM-browser-adapter.mjs");
  const sidecarPath = join(pkgDir, "prettyM.wasm.functions.json");

  for (const p of [wasmPath, manifestPath, buildPath, adapterPath]) {
    if (!existsSync(p)) throw new Error(`fir-native prettyM: missing required file ${p}`);
  }
  const hasSidecar = existsSync(sidecarPath);
  const tracked = {
    wasm: wasmPath,
    manifest: manifestPath,
    build: buildPath,
    adapterJs: adapterPath,
    sidecar: hasSidecar ? sidecarPath : null,
  };
  const packageJsTree = registerJsTree(tracked, pkgDir, "packageJs");
  const hashes = await hashTrackedFiles(tracked);
  const packageJsTreeSha256 = packageJsTree.computeTreeSha256(hashes);

  if (hasSidecar) {
    await verifyFirSidecar(sidecarPath, wasmPath, hashes.wasm, "fir-native prettyM");
  }

  const [wasmBytes, manifestRaw, buildRaw, adapterMod] = await Promise.all([
    readFile(wasmPath),
    readFile(manifestPath, "utf8"),
    readFile(buildPath, "utf8"),
    import(pathToFileURL(adapterPath).href),
  ]);
  const manifest = JSON.parse(manifestRaw);
  const build = JSON.parse(buildRaw);
  const t0 = performance.now();
  const adapter = await adapterMod.createPrettyMAdapter({
    bytes: wasmBytes,
    manifest,
    build,
    now: createHrtimeMsClock(),
  });
  const prepareMs = performance.now() - t0;

  const hasSplitPhases =
    typeof adapter.prepare === "function" &&
    typeof adapter.execute === "function" &&
    typeof adapter.decode === "function";
  if (timingPhase === "execute" && !hasSplitPhases) {
    if (typeof adapter.dispose === "function") adapter.dispose();
    throw new Error(
      `fir-native prettyM: --timing-phase execute requires adapter.prepare/execute/decode (not exposed by ${adapterPath})`,
    );
  }

  const timingBoundary =
    timingPhase === "execute"
      ? "FIR execute phase (adapter.execute(prepared) via process.hrtime.bigint()): pure Wasm prettyFormatTraceRaw; JS prepare/encode, decode, and canonicalization excluded"
      : "FIR adapter.render(request) including JS<->Wasm Std.Format encoding, Wasm prettyFormatTraceRaw, and JS trace decoding; canonicalization excluded from timer";
  const executionFingerprint = sha256Json({
    kind: "fir-resident-wasm",
    entry: manifest.entry,
    wasmSha256: hashes.wasm.sha256,
    manifestSha256: hashes.manifest.sha256,
    packageJsTreeSha256,
  });
  const identity = {
    backend: "fir-native",
    label: spec.label,
    kind: "fir-resident-wasm",
    timingPhase,
    timingBoundary,
    executionFingerprint,
    entry: manifest.entry,
    packageDir: pkgDir,
    wasmPath,
    wasmSha256: hashes.wasm.sha256,
    wasmBytes: hashes.wasm.bytes,
    manifestSha256: hashes.manifest.sha256,
    buildSha256: hashes.build.sha256,
    adapterJsPath: adapterPath,
    adapterJsSha256: hashes.adapterJs.sha256,
    packageJsFileCount: packageJsTree.files.length,
    packageJsTreeSha256,
    sidecarPath: hasSidecar ? sidecarPath : null,
    sidecarSha256: hasSidecar ? hashes.sidecar.sha256 : null,
  };
  identity.identitySha256 = sha256Json(identity);

  const measureCall = (request) => {
    if (timingPhase === "execute") {
      const prepared = adapter.prepare(request);
      const start = process.hrtime.bigint();
      const executed = adapter.execute(prepared);
      const executeNs = Number(process.hrtime.bigint() - start);
      const res = adapter.decode(executed);
      const marshalMs = res.timings?.prepareMs ?? null;
      const decodeMs = res.timings?.decodeMs ?? null;
      const executeMs = executeNs / 1e6;
      return {
        res,
        elapsedNs: executeNs,
        phase: {
          marshalMs,
          executeMs,
          decodeMs,
          totalMs:
            marshalMs !== null && decodeMs !== null ? marshalMs + executeMs + decodeMs : null,
        },
      };
    }
    const start = process.hrtime.bigint();
    const res = adapter.render(request);
    const totalNs = Number(process.hrtime.bigint() - start);
    return {
      res,
      elapsedNs: totalNs,
      phase: res.timings
        ? {
            marshalMs: res.timings.prepareMs ?? null,
            executeMs: res.timings.executeMs ?? null,
            decodeMs: res.timings.decodeMs ?? null,
            totalMs: totalNs / 1e6,
          }
        : null,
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
    async runOnce(request, { skipCanonicalBytes = false } = {}) {
      if (skipCanonicalBytes) {
        const start = process.hrtime.bigint();
        const res = adapter.render(request);
        const elapsedNs = Number(process.hrtime.bigint() - start);
        return { trace: res.trace, bytes: null, elapsedNs };
      }
      const { res, elapsedNs, phase } = measureCall(request);
      const trace = normalizeTrace(res.trace, {
        context: "prettyM(fir-native)",
        ...ADAPTER_TRACE_CARRIERS,
      });
      return {
        trace,
        bytes: canonicalTraceBytes(trace, JSON_TRACE_CARRIERS),
        elapsedNs,
        phaseTimings: phase ? summarizePhaseTimings([phase]) : null,
      };
    },
    async runSteady(request, { warmup = 2, repeats = 5 } = {}) {
      let lastRes = null;
      for (let w = 0; w < warmup; w += 1) {
        lastRes = measureCall(request).res;
      }
      const samplesNs = [];
      const phaseSamples = [];
      let firstBytes = null;
      let lastTrace = null;
      let lastBytes = null;
      for (let r = 0; r < repeats; r += 1) {
        const { res, elapsedNs, phase } = measureCall(request);
        samplesNs.push(elapsedNs);
        if (phase) phaseSamples.push(phase);
        const trace = normalizeTrace(res.trace, {
          context: "prettyM(fir-native)",
          ...ADAPTER_TRACE_CARRIERS,
        });
        const bytes = canonicalTraceBytes(trace, JSON_TRACE_CARRIERS);
        if (firstBytes === null) firstBytes = bytes;
        else assert.ok(bytesEqual(bytes, firstBytes), `fir-native prettyM: repeat ${r + 1} drifted from repeat 1`);
        lastRes = res;
        lastTrace = trace;
        lastBytes = bytes;
      }
      if (!lastTrace) {
        lastRes = adapter.render(request);
        lastTrace = normalizeTrace(lastRes.trace, {
          context: "prettyM(fir-native)",
          ...ADAPTER_TRACE_CARRIERS,
        });
        lastBytes = canonicalTraceBytes(lastTrace, JSON_TRACE_CARRIERS);
      }
      return {
        trace: lastTrace,
        bytes: lastBytes,
        samplesNs,
        phaseTimings: summarizePhaseTimings(phaseSamples),
        allRepeatsValidated: true,
      };
    },
    finalizeProfileResult(res) {
      const trace = normalizeTrace(res.trace, {
        context: "prettyM(fir-native)",
        ...ADAPTER_TRACE_CARRIERS,
      });
      return { trace, bytes: canonicalTraceBytes(trace, JSON_TRACE_CARRIERS) };
    },
    async dispose() {
      if (typeof adapter.dispose === "function") adapter.dispose();
    },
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
    throw new Error(`emscripten prettyM: package directory not found at "${pkgDir}"`);
  }
  const manifestPath = join(pkgDir, "prettyM.manifest.json");
  const adapterPath = join(pkgDir, "prettyM-emscripten-adapter.mjs");
  for (const p of [manifestPath, adapterPath]) {
    if (!existsSync(p)) throw new Error(`emscripten prettyM: missing required file ${p}`);
  }
  const manifest = JSON.parse(await readFile(manifestPath, "utf8"));
  const wasmPath = join(pkgDir, manifest.artifacts?.wasm?.file ?? "prettyM.wasm");
  const moduleJsPath = join(pkgDir, manifest.artifacts?.module?.file ?? "prettyM.mjs");
  for (const p of [wasmPath, moduleJsPath]) {
    if (!existsSync(p)) throw new Error(`emscripten prettyM: missing required file ${p}`);
  }

  const [wasmBytes, moduleJsBytes] = await Promise.all([
    readFile(wasmPath),
    readFile(moduleJsPath),
  ]);
  verifyManifestArtifact("wasm", wasmPath, wasmBytes, manifest.artifacts?.wasm, "Emscripten prettyM");
  verifyManifestArtifact("module", moduleJsPath, moduleJsBytes, manifest.artifacts?.module, "Emscripten prettyM");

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
  const adapter = await adapterMod.loadEmscriptenPrettyMAdapter(manifestPath, {
    now: createHrtimeMsClock(),
  });
  const prepareMs = performance.now() - t0;

  const timingBoundary =
    timingPhase === "execute"
      ? "Emscripten execute phase (fir_lcnf_c_pretty_render via high-res adapter clock): excludes JS wire encode/decode; note fir_lcnf_c_pretty_render still includes in-Wasm Lean wire decode/encode (renderWire) around prettyM"
      : "Emscripten adapter.render(request) including JS<->Wasm wire encoding, Wasm prettyM render, and JS trace decoding; canonicalization excluded from timer";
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

  const measureCall = (request) => {
    const start = process.hrtime.bigint();
    const res = adapter.render(request);
    const totalNs = Number(process.hrtime.bigint() - start);
    if (timingPhase === "execute" && !Number.isFinite(res.timings?.executeMs)) {
      throw new Error(
        `emscripten prettyM: --timing-phase execute requires adapter timings.executeMs (not returned by ${adapterPath})`,
      );
    }
    const elapsedNs =
      timingPhase === "execute" ? Math.round(res.timings.executeMs * 1e6) : totalNs;
    return {
      res,
      elapsedNs,
      phase: res.timings
        ? {
            marshalMs: res.timings.encodeMs ?? null,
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
    async runOnce(request, { skipCanonicalBytes = false } = {}) {
      if (skipCanonicalBytes) {
        const start = process.hrtime.bigint();
        const res = adapter.render(request);
        const elapsedNs = Number(process.hrtime.bigint() - start);
        return { trace: res.trace, bytes: null, elapsedNs };
      }
      const { res, elapsedNs, phase } = measureCall(request);
      const trace = normalizeTrace(res.trace, {
        context: "prettyM(emscripten)",
        ...ADAPTER_TRACE_CARRIERS,
      });
      return {
        trace,
        bytes: canonicalTraceBytes(trace, JSON_TRACE_CARRIERS),
        elapsedNs,
        phaseTimings: phase ? summarizePhaseTimings([phase]) : null,
      };
    },
    async runSteady(request, { warmup = 2, repeats = 5 } = {}) {
      let lastRes = null;
      for (let w = 0; w < warmup; w += 1) {
        lastRes = measureCall(request).res;
      }
      const samplesNs = [];
      const phaseSamples = [];
      let firstBytes = null;
      let lastTrace = null;
      let lastBytes = null;
      for (let r = 0; r < repeats; r += 1) {
        const { res, elapsedNs, phase } = measureCall(request);
        samplesNs.push(elapsedNs);
        if (phase) phaseSamples.push(phase);
        const trace = normalizeTrace(res.trace, {
          context: "prettyM(emscripten)",
          ...ADAPTER_TRACE_CARRIERS,
        });
        const bytes = canonicalTraceBytes(trace, JSON_TRACE_CARRIERS);
        if (firstBytes === null) firstBytes = bytes;
        else assert.ok(bytesEqual(bytes, firstBytes), `emscripten prettyM: repeat ${r + 1} drifted from repeat 1`);
        lastRes = res;
        lastTrace = trace;
        lastBytes = bytes;
      }
      if (!lastTrace) {
        lastRes = adapter.render(request);
        lastTrace = normalizeTrace(lastRes.trace, {
          context: "prettyM(emscripten)",
          ...ADAPTER_TRACE_CARRIERS,
        });
        lastBytes = canonicalTraceBytes(lastTrace, JSON_TRACE_CARRIERS);
      }
      return {
        trace: lastTrace,
        bytes: lastBytes,
        samplesNs,
        phaseTimings: summarizePhaseTimings(phaseSamples),
        allRepeatsValidated: true,
      };
    },
    finalizeProfileResult(res) {
      const trace = normalizeTrace(res.trace, {
        context: "prettyM(emscripten)",
        ...ADAPTER_TRACE_CARRIERS,
      });
      return { trace, bytes: canonicalTraceBytes(trace, JSON_TRACE_CARRIERS) };
    },
    async dispose() {
      adapter.dispose();
    },
  };
}

export async function openPrettyMBackend(specString, cfg, opts = {}) {
  const timingPhase = validateTimingPhase(opts.timingPhase ?? cfg.timingPhase ?? "total");
  const spec = parsePrettyMBackendSpec(specString);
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
      throw new Error(`unhandled prettyM backend kind: ${spec.kind}`);
  }
}
