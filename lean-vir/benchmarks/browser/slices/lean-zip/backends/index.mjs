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
  inspectFirLeanZipPackage,
  makeIdentityVerifier,
  parseBackendSpecFor,
  registerJsTree,
  requireNonEmptyPath,
  sha256Json,
  splitBackendSpecList,
  summarizePhaseTimings,
  verifyFirSidecar,
} from "../../lib/backend-common.mjs";
import { loadEmscriptenLeanZipPackage } from "../emscripten/adapter.mjs";

const sliceDir = resolve(dirname(fileURLToPath(import.meta.url)), "..");

export { splitBackendSpecList };

export const KNOWN_BACKENDS = Object.freeze([
  "native",
  "vir-fallback",
  "vir-client-native",
  "fir-native",
  "emscripten",
]);

export const LEAN_ZIP_TIMING_PHASES = Object.freeze(["total", "execute"]);

function validateTimingPhase(timingPhase) {
  if (!LEAN_ZIP_TIMING_PHASES.includes(timingPhase)) {
    throw new Error(
      `invalid lean-zip timing phase "${timingPhase}"; expected ${LEAN_ZIP_TIMING_PHASES.join("|")}`,
    );
  }
  return timingPhase;
}

/**
 * Parse a backend spec of the form:
 *   <backend>
 *   <backend>:<overridePath>
 *   vir-fallback:<wasmPath>,<irpkgPath>
 *   vir-client-native:<wasmPath>,<irpkgPath>
 */
export function parseBackendSpec(spec) {
  return parseBackendSpecFor(spec, KNOWN_BACKENDS, {
    pairedVirKinds: ["vir-fallback", "vir-client-native"],
    unknownPrefix: "unknown backend",
  });
}

async function createNativeBackend(spec, cfg, { timingPhase = "total" } = {}) {
  const rawBin =
    spec.overridePath ??
    cfg.nativeBin ??
    (cfg.projectDir ? join(cfg.projectDir, ".lake/build/bin/leanZipSliceBench") : null);
  const binPath = requireNonEmptyPath(
    rawBin,
    "native: missing binary path (pass --native-bin PATH or --project-dir PATH)",
  );
  if (!existsSync(binPath)) {
    throw new Error(
      `native bench binary not found at ${binPath} (build leanZipSliceBench or pass --native-bin PATH)`,
    );
  }
  const tracked = { binary: binPath };
  const hashes = await hashTrackedFiles(tracked);
  const scratchDir = await mkdtemp(join(tmpdir(), "hillclimb-native-"));
  const timingBoundary =
    "in-process pure deflateRaw (IO.monoNanosNow); excludes process startup and file I/O";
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
    timingPhase,
    timingBoundary,
    identity,
    verifyIdentity: makeIdentityVerifier(tracked, hashes),
    profileMode: "native",
    async runOnce(inputBytes, level) {
      callSeq += 1;
      const inFile = join(scratchDir, `in-${callSeq}.bin`);
      const outFile = join(scratchDir, `out-${callSeq}.raw`);
      await writeFile(inFile, inputBytes);
      const stdout = execFileSync(
        binPath,
        ["--input", inFile, "--level", String(level), "--out-bytes", outFile, "--warmup", "0", "--repeats", "1"],
        { encoding: "utf8", maxBuffer: 16 * 1024 * 1024 },
      ).trim();
      const parsed = JSON.parse(stdout);
      const elapsedNs = Number(parsed.samplesNs[0]);
      const outputBytes = new Uint8Array(await readFile(outFile));
      return {
        bytes: outputBytes,
        elapsedNs,
        phaseTimings: summarizePhaseTimings([
          { marshalMs: 0, executeMs: elapsedNs / 1e6, decodeMs: 0, totalMs: elapsedNs / 1e6 },
        ]),
      };
    },
    async runSteady(inputBytes, level, { warmup = 2, repeats = 5 } = {}) {
      callSeq += 1;
      const inFile = join(scratchDir, `steady-in-${callSeq}.bin`);
      const outFile = join(scratchDir, `steady-out-${callSeq}.raw`);
      await writeFile(inFile, inputBytes);
      const stdout = execFileSync(
        binPath,
        [
          "--input",
          inFile,
          "--level",
          String(level),
          "--out-bytes",
          outFile,
          "--warmup",
          String(warmup),
          "--repeats",
          String(repeats),
        ],
        { encoding: "utf8", maxBuffer: 16 * 1024 * 1024 },
      ).trim();
      const parsed = JSON.parse(stdout);
      if (parsed.allRepeatsEqual === false) {
        throw new Error("native: nondeterministic output detected across repeats within a single batch");
      }
      if (repeats > 1 && parsed.allRepeatsEqual !== true) {
        throw new Error(
          `native binary ${binPath} does not report allRepeatsEqual for repeats=${repeats}; rebuild leanZipSliceBench or pass --repeats 1`,
        );
      }
      const samplesNs = parsed.samplesNs.map(Number);
      const outputBytes = new Uint8Array(await readFile(outFile));
      return {
        bytes: outputBytes,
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
    async prepareNativeProfileCommand(inputBytes, level, { warmup = 2, repeats = 100, outBytesPath } = {}) {
      callSeq += 1;
      const inFile = join(scratchDir, `profile-in-${callSeq}.bin`);
      await writeFile(inFile, inputBytes);
      const args = [
        "--input",
        inFile,
        "--level",
        String(level),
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
  const isClientNative = spec.kind === "vir-client-native";
  const virRoot = requireNonEmptyPath(cfg.virRoot, `${spec.kind}: --vir-root PATH is required`);
  const wasmPath = requireNonEmptyPath(
    spec.overridePath ??
      (isClientNative
        ? forProfile
          ? cfg.virClientNativeDevWasm ??
            (cfg.virClientNativeWasm &&
            existsSync(cfg.virClientNativeWasm) &&
            existsSync(cfg.virClientNativeWasm.replace(/\.wasm$/, ".dev.wasm"))
              ? cfg.virClientNativeWasm.replace(/\.wasm$/, ".dev.wasm")
              : cfg.virClientNativeWasm)
          : cfg.virClientNativeWasm
        : forProfile
          ? cfg.virDevWasm ??
            (cfg.virWasm
              ? existsSync(cfg.virWasm) && existsSync(cfg.virWasm.replace(/\.wasm$/, ".dev.wasm"))
                ? cfg.virWasm.replace(/\.wasm$/, ".dev.wasm")
                : cfg.virWasm
              : join(virRoot, "web/public/vir-upstream.dev.wasm"))
          : cfg.virWasm ?? join(virRoot, "web/public/vir-upstream.wasm")),
    `${spec.kind}: Wasm path is required (pass ${isClientNative ? "--vir-client-native-wasm" : "--vir-wasm"} PATH)`,
  );
  const irpkgPath = requireNonEmptyPath(
    spec.overrideIrpkgPath ?? (isClientNative ? cfg.virClientNativeIrpkg : cfg.virFallbackIrpkg),
    `${spec.kind}: .irpkg path is required (pass ${isClientNative ? "--vir-client-native-irpkg" : "--vir-fallback-irpkg"} PATH)`,
  );
  const runtimeJsPath = join(virRoot, "web/src/vir-runtime-node.js");
  for (const [label, p] of [
    ["Wasm binary", wasmPath],
    [".irpkg", irpkgPath],
    ["VIR Node runtime JS", runtimeJsPath],
  ]) {
    if (!existsSync(p)) {
      throw new Error(`${spec.kind}: ${label} not found at ${p}`);
    }
  }

  const probeIrpkgPath = !isClientNative
    ? cfg.virProbeIrpkg && !(spec.overrideIrpkgPath && cfg._discoveredVirProbeIrpkg)
      ? resolve(cfg.virProbeIrpkg)
      : join(dirname(irpkgPath), "native-extern-probe.irpkg")
    : null;
  if (!isClientNative && !existsSync(probeIrpkgPath)) {
    throw new Error(
      `vir-fallback: missing native-extern-probe.irpkg at ${probeIrpkgPath} (re-run slices/lean-zip/run-vir-parity.mjs --route vir-fallback or pass --vir-probe-irpkg PATH)`,
    );
  }

  const slice = JSON.parse(await readFile(join(sliceDir, "slice.json"), "utf8"));
  const exportName = isClientNative
    ? slice.entry.virClientNativeExport
    : slice.entry.virExport;

  const tracked = {
    wasm: wasmPath,
    irpkg: irpkgPath,
    runtimeJs: runtimeJsPath,
    probeIrpkg: probeIrpkgPath,
  };
  const runtimeJsTree = registerJsTree(tracked, join(virRoot, "web/src"), "runtimeSrc");
  const hashes = await hashTrackedFiles(tracked);
  const runtimeJsTreeSha256 = runtimeJsTree.computeTreeSha256(hashes);

  const { createVirRuntime } = await import(pathToFileURL(runtimeJsPath).href);
  const [wasmBytes, irpkgBytes] = await Promise.all([
    readFile(wasmPath),
    readFile(irpkgPath),
  ]);

  if (!isClientNative) {
    const probeBytes = await readFile(probeIrpkgPath);
    let unexpectedClientNative = false;
    try {
      const probeRuntime = await createVirRuntime({ wasmBytes, irPackageSet: [probeBytes] });
      probeRuntime.dispose();
      unexpectedClientNative = true;
    } catch (error) {
      const msg = error instanceof Error ? error.message : String(error);
      if (!msg.includes("ByteArray.pushUInt64LE") || !msg.includes("no native implementation")) {
        throw new Error(`vir-fallback: unexpected error probing Wasm runtime: ${msg}`);
      }
    }
    if (unexpectedClientNative) {
      throw new Error(
        `vir-fallback requires a generic VIR Wasm runtime without lean-zip client-native externs, but ${wasmPath} implements ByteArray.pushUInt64LE natively`,
      );
    }
  }

  const t0 = performance.now();
  const runtime = await createVirRuntime({ wasmBytes, irPackageSet: [irpkgBytes] });
  const prepareMs = performance.now() - t0;
  const hasCallTimed = typeof runtime.callTimed === "function";
  try {
    assert.notEqual(runtime.findManifestEntry(exportName), null, `${spec.kind}: missing export ${exportName}`);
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
      ? `VIR ${spec.kind} execute phase (VirRuntime.callTimed vir_call_resolved_objects): pure Wasm deflateRaw execution excluding JS<->Wasm ByteArray copy`
      : hasCallTimed
        ? `VIR ${spec.kind} runtime.callTimed(deflateRaw) total duration including JS<->Wasm ByteArray copy`
        : `VIR ${spec.kind} runtime.call(deflateRaw) including JS<->Wasm ByteArray copy`;
  const executionFingerprint = sha256Json({
    kind: "vir-wasm32-wasip1",
    exportName,
    wasmSha256: hashes.wasm.sha256,
    irpkgSha256: hashes.irpkg.sha256,
    runtimeJsTreeSha256,
  });
  const identity = {
    backend: spec.kind,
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

  const measureCall = (inputBytes, level) => {
    if (hasCallTimed) {
      const start = process.hrtime.bigint();
      const { value: out, timings } = runtime.callTimed(exportName, inputBytes, level);
      const totalNs = Number(process.hrtime.bigint() - start);
      const elapsedNs =
        timingPhase === "execute" ? Math.round(timings.executeMs * 1e6) : totalNs;
      return {
        out,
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
    const out = runtime.call(exportName, inputBytes, level);
    const totalNs = Number(process.hrtime.bigint() - start);
    return { out, elapsedNs: totalNs, phase: null };
  };

  return {
    id: spec.kind,
    label: spec.label,
    kind: "wasm",
    profileMode: "v8-cpu",
    timingPhase,
    timingBoundary,
    sidecarPath: null,
    prepareMs,
    identity,
    verifyIdentity: makeIdentityVerifier(tracked, hashes),
    async runOnce(inputBytes, level, { skipCanonicalBytes = false } = {}) {
      if (skipCanonicalBytes) {
        const start = process.hrtime.bigint();
        const out = runtime.call(exportName, inputBytes, level);
        const elapsedNs = Number(process.hrtime.bigint() - start);
        assert.ok(out instanceof Uint8Array, `${spec.kind}: expected Uint8Array`);
        return { bytes: out, elapsedNs };
      }
      const { out, elapsedNs, phase } = measureCall(inputBytes, level);
      assert.ok(out instanceof Uint8Array, `${spec.kind}: expected Uint8Array`);
      return {
        bytes: out,
        elapsedNs,
        phaseTimings: phase ? summarizePhaseTimings([phase]) : null,
      };
    },
    async runSteady(inputBytes, level, { warmup = 2, repeats = 5 } = {}) {
      let lastOut = null;
      for (let w = 0; w < warmup; w += 1) {
        lastOut = measureCall(inputBytes, level).out;
      }
      const samplesNs = [];
      const phaseSamples = [];
      let firstMeasured = null;
      for (let r = 0; r < repeats; r += 1) {
        const { out, elapsedNs, phase } = measureCall(inputBytes, level);
        samplesNs.push(elapsedNs);
        if (phase) phaseSamples.push(phase);
        assert.ok(out instanceof Uint8Array, `${spec.kind}: expected Uint8Array`);
        if (firstMeasured === null) firstMeasured = out;
        else assert.ok(bytesEqual(out, firstMeasured), `${spec.kind}: repeat ${r + 1} output drifted from repeat 1`);
        lastOut = out;
      }
      if (!lastOut) lastOut = runtime.call(exportName, inputBytes, level);
      return {
        bytes: lastOut,
        samplesNs,
        phaseTimings: summarizePhaseTimings(phaseSamples),
        allRepeatsValidated: true,
      };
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
    throw new Error(
      `fir-native: package directory not found at "${pkgDir}" (pass --fir-package DIR)`,
    );
  }
  const pkg = inspectFirLeanZipPackage(pkgDir);
  if (!pkg.valid) {
    throw new Error(
      `fir-native: package at "${pkgDir}" is missing required file(s): ${pkg.missing.join(", ")}`,
    );
  }
  const {
    wasmPath,
    descPath,
    sidecarPath,
    byteArrayAdapterPath,
    useRawAdapter,
    adapterPath,
    hasSidecar,
  } = pkg;
  const tracked = {
    wasm: wasmPath,
    descriptor: descPath,
    adapterJs: adapterPath,
    byteArrayAdapterJs: useRawAdapter && existsSync(byteArrayAdapterPath) ? byteArrayAdapterPath : null,
    sidecar: hasSidecar ? sidecarPath : null,
  };
  const packageJsTree = registerJsTree(tracked, pkgDir, "packageJs");
  const hashes = await hashTrackedFiles(tracked);
  const packageJsTreeSha256 = packageJsTree.computeTreeSha256(hashes);

  if (hasSidecar) {
    await verifyFirSidecar(sidecarPath, wasmPath, hashes.wasm, "fir-native");
  }

  const [wasmBytes, descRaw, adapterMod] = await Promise.all([
    readFile(wasmPath),
    readFile(descPath, "utf8"),
    import(pathToFileURL(adapterPath).href),
  ]);
  const descriptor = JSON.parse(descRaw);
  const t0 = performance.now();
  const hrNow = createHrtimeMsClock();
  let adapter;
  let invoke;
  if (useRawAdapter) {
    adapter = await adapterMod.createLeanZipRawAdapter({ bytes: wasmBytes, descriptor, now: hrNow });
    invoke = (inputBytes, level) => adapter.compressRaw(inputBytes, level);
  } else {
    adapter = await adapterMod.createLeanZipByteArrayAdapter({
      entry: descriptor.entry,
      bytes: wasmBytes,
      descriptor,
      parameterKinds: descriptor.params,
      allowPersistentCheckpointGrowth: true,
      reservedMemoryBytes: descriptor.externalRuntime?.reservedMemoryBytes ?? null,
      now: hrNow,
    });
    invoke = (inputBytes, level) => adapter.compress(inputBytes, [level]);
  }
  const prepareMs = performance.now() - t0;

  const timingBoundary =
    timingPhase === "execute"
      ? "FIR resident Wasm execute phase (adapter timings.executeMs via relative hrtime clock): pure Wasm deflateRaw excluding JS<->Wasm ByteArray copy and rewind"
      : "FIR resident Wasm deflateRaw call including JS<->Wasm ByteArray copy";
  const executionFingerprint = sha256Json({
    kind: "fir-resident-wasm",
    entry: descriptor.entry,
    wasmSha256: hashes.wasm.sha256,
    descriptorSha256: hashes.descriptor.sha256,
    packageJsTreeSha256,
  });
  const identity = {
    backend: "fir-native",
    label: spec.label,
    kind: "fir-resident-wasm",
    timingPhase,
    timingBoundary,
    executionFingerprint,
    entry: descriptor.entry,
    packageDir: pkgDir,
    wasmPath,
    wasmSha256: hashes.wasm.sha256,
    wasmBytes: hashes.wasm.bytes,
    descriptorSha256: hashes.descriptor.sha256,
    adapterJsPath: adapterPath,
    adapterJsSha256: hashes.adapterJs.sha256,
    byteArrayAdapterJsSha256: hashes.byteArrayAdapterJs?.sha256 ?? null,
    packageJsFileCount: packageJsTree.files.length,
    packageJsTreeSha256,
    sidecarPath: hasSidecar ? sidecarPath : null,
    sidecarSha256: hasSidecar ? hashes.sidecar.sha256 : null,
  };
  identity.identitySha256 = sha256Json(identity);

  const measureCall = (inputBytes, level) => {
    const start = process.hrtime.bigint();
    const res = invoke(inputBytes, level);
    const totalNs = Number(process.hrtime.bigint() - start);
    if (timingPhase === "execute" && !Number.isFinite(res.timings?.executeMs)) {
      throw new Error(
        `fir-native lean-zip: --timing-phase execute requires adapter timings.executeMs (not returned by ${adapterPath})`,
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
    async runOnce(inputBytes, level) {
      const { res, elapsedNs, phase } = measureCall(inputBytes, level);
      assert.ok(res.bytes instanceof Uint8Array, "fir-native: expected Uint8Array");
      return {
        bytes: res.bytes,
        elapsedNs,
        memory: res.memory,
        phaseTimings: phase ? summarizePhaseTimings([phase]) : null,
      };
    },
    async runSteady(inputBytes, level, { warmup = 2, repeats = 5 } = {}) {
      let lastRes = null;
      for (let w = 0; w < warmup; w += 1) {
        lastRes = measureCall(inputBytes, level).res;
      }
      const samplesNs = [];
      const phaseSamples = [];
      let firstMeasuredBytes = null;
      for (let r = 0; r < repeats; r += 1) {
        const { res, elapsedNs, phase } = measureCall(inputBytes, level);
        samplesNs.push(elapsedNs);
        if (phase) phaseSamples.push(phase);
        assert.ok(res.bytes instanceof Uint8Array, "fir-native: expected Uint8Array");
        if (firstMeasuredBytes === null) firstMeasuredBytes = res.bytes;
        else assert.ok(bytesEqual(res.bytes, firstMeasuredBytes), `fir-native: repeat ${r + 1} output drifted from repeat 1`);
        lastRes = res;
      }
      if (!lastRes) lastRes = invoke(inputBytes, level);
      return {
        bytes: lastRes.bytes,
        samplesNs,
        memory: lastRes.memory,
        phaseTimings: summarizePhaseTimings(phaseSamples),
        allRepeatsValidated: true,
      };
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
    throw new Error(
      `emscripten: package directory not found at "${pkgDir}" (pass --emscripten-package DIR)`,
    );
  }
  const loaded = await loadEmscriptenLeanZipPackage(pkgDir);
  const manifestPath = join(pkgDir, "lean-zip-emscripten.manifest.json");
  const moduleJsPath = join(pkgDir, loaded.manifest.artifacts?.module?.file ?? "lean-zip-emscripten.mjs");
  const tracked = {
    wasm: loaded.wasmPath,
    moduleJs: moduleJsPath,
    manifest: manifestPath,
  };
  const hashes = await hashTrackedFiles(tracked);

  const timingBoundary =
    timingPhase === "execute"
      ? "Emscripten execute phase (fir_lean_zip_c_compress via process.hrtime.bigint()): excludes JS HEAPU8 input/output copy and release; note fir_lean_zip_c_compress is a bridge-inclusive Wasm call that still allocates and memcpy's input/output ByteArrays in C around deflateRaw"
      : "Emscripten compressRaw call including JS<->Wasm ByteArray copy and C-bridge ByteArray allocation/memcpy";
  const executionFingerprint = sha256Json({
    kind: "lean-c-llvm-emscripten",
    wasmSha256: hashes.wasm.sha256,
    moduleJsSha256: hashes.moduleJs.sha256,
    manifestSha256: hashes.manifest.sha256,
  });
  const identity = {
    backend: "emscripten",
    label: spec.label,
    kind: "lean-c-llvm-emscripten",
    timingPhase,
    timingBoundary,
    executionFingerprint,
    packageDir: pkgDir,
    wasmPath: loaded.wasmPath,
    wasmSha256: hashes.wasm.sha256,
    wasmBytes: hashes.wasm.bytes,
    moduleJsPath,
    moduleJsSha256: hashes.moduleJs.sha256,
    manifestSha256: hashes.manifest.sha256,
    forProfile,
  };
  identity.identitySha256 = sha256Json(identity);

  const measureCall = (inputBytes, level) => {
    const res = loaded.compressRawTimed(inputBytes, level);
    const elapsedNs = timingPhase === "execute" ? res.timings.executeNs : res.timings.totalNs;
    return {
      bytes: res.bytes,
      elapsedNs,
      phase: {
        marshalMs: res.timings.marshalMs,
        executeMs: res.timings.executeMs,
        decodeMs: res.timings.decodeMs,
        totalMs: res.timings.totalMs,
      },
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
    prepareMs: loaded.prepareMs,
    identity,
    verifyIdentity: makeIdentityVerifier(tracked, hashes),
    async runOnce(inputBytes, level) {
      const { bytes, elapsedNs, phase } = measureCall(inputBytes, level);
      return {
        bytes,
        elapsedNs,
        phaseTimings: summarizePhaseTimings([phase]),
      };
    },
    async runSteady(inputBytes, level, { warmup = 2, repeats = 5 } = {}) {
      let lastOut = null;
      for (let w = 0; w < warmup; w += 1) {
        lastOut = measureCall(inputBytes, level).bytes;
      }
      const samplesNs = [];
      const phaseSamples = [];
      let firstMeasured = null;
      for (let r = 0; r < repeats; r += 1) {
        const { bytes, elapsedNs, phase } = measureCall(inputBytes, level);
        samplesNs.push(elapsedNs);
        phaseSamples.push(phase);
        if (firstMeasured === null) firstMeasured = bytes;
        else assert.ok(bytesEqual(bytes, firstMeasured), `emscripten: repeat ${r + 1} output drifted from repeat 1`);
        lastOut = bytes;
      }
      if (!lastOut) lastOut = loaded.compressRaw(inputBytes, level);
      return {
        bytes: lastOut,
        samplesNs,
        phaseTimings: summarizePhaseTimings(phaseSamples),
        allRepeatsValidated: true,
      };
    },
    async dispose() {
      loaded.dispose();
    },
  };
}

export async function openLeanZipBackend(specString, cfg, opts = {}) {
  const timingPhase = validateTimingPhase(opts.timingPhase ?? cfg.timingPhase ?? "total");
  const spec = parseBackendSpec(specString);
  const resolvedOpts = { ...opts, timingPhase };
  switch (spec.kind) {
    case "native":
      return createNativeBackend(spec, cfg, resolvedOpts);
    case "vir-fallback":
    case "vir-client-native":
      return createVirBackend(spec, cfg, resolvedOpts);
    case "fir-native":
      return createFirNativeBackend(spec, cfg, resolvedOpts);
    case "emscripten":
      return createEmscriptenBackend(spec, cfg, resolvedOpts);
    default:
      throw new Error(`unhandled backend kind: ${spec.kind}`);
  }
}
