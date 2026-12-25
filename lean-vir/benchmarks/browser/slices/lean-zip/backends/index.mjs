import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync, readdirSync } from "node:fs";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { dirname, join, relative, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath, pathToFileURL } from "node:url";

import { loadEmscriptenLeanZipPackage } from "../emscripten/adapter.mjs";

const sliceDir = resolve(dirname(fileURLToPath(import.meta.url)), "..");

export const KNOWN_BACKENDS = Object.freeze([
  "native",
  "vir-fallback",
  "vir-client-native",
  "fir-native",
  "emscripten",
]);

function sha256(bytes) {
  return createHash("sha256").update(bytes).digest("hex");
}

function sha256Json(obj) {
  return sha256(Buffer.from(JSON.stringify(obj), "utf8"));
}

function bytesEqual(a, b) {
  if (a.byteLength !== b.byteLength) return false;
  return Buffer.compare(a, b) === 0;
}

/**
 * Split a comma-separated `--backends` argument while keeping paired VIR
 * overrides (`vir-fallback:/a.wasm,/a.irpkg` or `vir-client-native:...`)
 * intact instead of splitting on the inner pair comma.
 */
export function splitBackendSpecList(raw) {
  const rawParts = raw
    .split(",")
    .map((s) => s.trim())
    .filter(Boolean);
  const specs = [];
  const startsWithKnownBackend = (token) =>
    KNOWN_BACKENDS.some((k) => token === k || token.startsWith(`${k}:`));
  for (let i = 0; i < rawParts.length; i += 1) {
    const cur = rawParts[i];
    const isVirOverride =
      cur.startsWith("vir-fallback:") || cur.startsWith("vir-client-native:");
    if (
      isVirOverride &&
      !cur.includes(",") &&
      i + 1 < rawParts.length &&
      !startsWithKnownBackend(rawParts[i + 1])
    ) {
      specs.push(`${cur},${rawParts[i + 1]}`);
      i += 1;
    } else {
      specs.push(cur);
    }
  }
  return specs;
}

function collectRuntimeJsFiles(dirPath) {
  const out = [];
  if (!existsSync(dirPath)) return out;
  const walk = (cur) => {
    for (const entry of readdirSync(cur, { withFileTypes: true })) {
      const full = join(cur, entry.name);
      if (entry.isDirectory()) walk(full);
      else if (entry.isFile() && /\.(?:m?js)$/.test(entry.name)) out.push(full);
    }
  };
  walk(dirPath);
  out.sort((a, b) => relative(dirPath, a).localeCompare(relative(dirPath, b)));
  return out;
}

async function hashTrackedFiles(tracked) {
  const result = {};
  for (const [role, filePath] of Object.entries(tracked)) {
    if (!filePath) continue;
    const bytes = await readFile(filePath);
    result[role] = {
      path: filePath,
      bytes: bytes.byteLength,
      sha256: sha256(bytes),
    };
  }
  return result;
}

function makeIdentityVerifier(trackedFiles, initialHashes) {
  return async function verifyIdentity() {
    const changes = [];
    for (const [role, filePath] of Object.entries(trackedFiles)) {
      if (!filePath) continue;
      if (!existsSync(filePath)) {
        changes.push({ role, path: filePath, reason: "missing_after_run" });
        continue;
      }
      const bytes = await readFile(filePath);
      const actualSha = sha256(bytes);
      const expectedSha = initialHashes[role]?.sha256;
      if (actualSha !== expectedSha) {
        changes.push({
          role,
          path: filePath,
          reason: "sha256_changed",
          before: expectedSha,
          after: actualSha,
        });
      }
    }
    return {
      checkedAt: new Date().toISOString(),
      checkedRoles: Object.keys(trackedFiles).filter((k) => Boolean(trackedFiles[k])),
      drifted: changes.length > 0,
      changes,
    };
  };
}

/**
 * Parse a backend spec of the form:
 *   <backend>
 *   <backend>:<overridePath>
 *   vir-fallback:<wasmPath>,<irpkgPath>
 *   vir-client-native:<wasmPath>,<irpkgPath>
 */
export function parseBackendSpec(spec) {
  const idx = spec.indexOf(":");
  if (idx === -1) {
    if (!KNOWN_BACKENDS.includes(spec)) {
      throw new Error(`unknown backend "${spec}"; expected one of ${KNOWN_BACKENDS.join(", ")}`);
    }
    return { kind: spec, overridePath: null, overrideIrpkgPath: null, label: spec };
  }
  const kind = spec.slice(0, idx);
  const rawOverride = spec.slice(idx + 1);
  if (!KNOWN_BACKENDS.includes(kind)) {
    throw new Error(`unknown backend "${kind}" in "${spec}"`);
  }
  if (!rawOverride) {
    throw new Error(`empty override path in backend spec "${spec}"`);
  }
  if ((kind === "vir-fallback" || kind === "vir-client-native") && rawOverride.includes(",")) {
    const parts = rawOverride.split(",");
    if (parts.length !== 2 || !parts[0] || !parts[1]) {
      throw new Error(
        `invalid VIR pair override "${spec}"; expected ${kind}:<wasmPath>,<irpkgPath>`,
      );
    }
    return {
      kind,
      overridePath: resolve(parts[0]),
      overrideIrpkgPath: resolve(parts[1]),
      label: spec,
    };
  }
  return {
    kind,
    overridePath: resolve(rawOverride),
    overrideIrpkgPath: null,
    label: spec,
  };
}

function requireNonEmptyPath(value, message) {
  if (typeof value !== "string" || value.trim() === "") {
    throw new Error(message);
  }
  return resolve(value);
}

async function createNativeBackend(spec, cfg) {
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
  const identity = {
    backend: "native",
    label: spec.label,
    kind: "native-lean-c",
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
      const outputBytes = new Uint8Array(await readFile(outFile));
      return {
        bytes: outputBytes,
        elapsedNs: Number(parsed.samplesNs[0]),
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
      const outputBytes = new Uint8Array(await readFile(outFile));
      return {
        bytes: outputBytes,
        samplesNs: parsed.samplesNs.map(Number),
        allRepeatsValidated: parsed.allRepeatsEqual === true,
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

async function createVirBackend(spec, cfg, { forProfile = false } = {}) {
  const isClientNative = spec.kind === "vir-client-native";
  const virRoot = requireNonEmptyPath(cfg.virRoot, `${spec.kind}: --vir-root PATH is required`);
  const wasmPath = requireNonEmptyPath(
    spec.overridePath ??
      (isClientNative
        ? forProfile
          ? cfg.virClientNativeDevWasm ??
            (cfg.virClientNativeWasm &&
            existsSync(cfg.virClientNativeWasm.replace(/\.wasm$/, ".dev.wasm"))
              ? cfg.virClientNativeWasm.replace(/\.wasm$/, ".dev.wasm")
              : cfg.virClientNativeWasm)
          : cfg.virClientNativeWasm
        : forProfile
          ? cfg.virDevWasm ??
            (cfg.virWasm
              ? existsSync(cfg.virWasm.replace(/\.wasm$/, ".dev.wasm"))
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
    ? cfg.virProbeIrpkg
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

  const runtimeSrcDir = join(virRoot, "web/src");
  const runtimeJsFiles = collectRuntimeJsFiles(runtimeSrcDir);
  const tracked = {
    wasm: wasmPath,
    irpkg: irpkgPath,
    runtimeJs: runtimeJsPath,
    probeIrpkg: probeIrpkgPath,
  };
  for (const jsFile of runtimeJsFiles) {
    const rel = relative(runtimeSrcDir, jsFile).split("\\").join("/");
    tracked[`runtimeSrc:${rel}`] = jsFile;
  }
  const hashes = await hashTrackedFiles(tracked);
  const runtimeJsTreeSha256 = sha256Json(
    runtimeJsFiles.map((jsFile) => {
      const rel = relative(runtimeSrcDir, jsFile).split("\\").join("/");
      return [rel, hashes[`runtimeSrc:${rel}`].sha256];
    }),
  );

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
  try {
    assert.notEqual(runtime.findManifestEntry(exportName), null, `${spec.kind}: missing export ${exportName}`);
  } catch (error) {
    runtime.dispose();
    throw error;
  }

  const identity = {
    backend: spec.kind,
    label: spec.label,
    kind: "vir-wasm32-wasip1",
    exportName,
    wasmPath,
    wasmSha256: hashes.wasm.sha256,
    wasmBytes: hashes.wasm.bytes,
    irpkgPath,
    irpkgSha256: hashes.irpkg.sha256,
    irpkgBytes: hashes.irpkg.bytes,
    runtimeJsPath,
    runtimeJsSha256: hashes.runtimeJs.sha256,
    runtimeJsFileCount: runtimeJsFiles.length,
    runtimeJsTreeSha256,
    forProfile,
  };
  identity.identitySha256 = sha256Json(identity);

  return {
    id: spec.kind,
    label: spec.label,
    kind: "wasm",
    profileMode: "v8-cpu",
    sidecarPath: null,
    prepareMs,
    identity,
    verifyIdentity: makeIdentityVerifier(tracked, hashes),
    async runOnce(inputBytes, level) {
      const start = process.hrtime.bigint();
      const out = runtime.call(exportName, inputBytes, level);
      const elapsedNs = Number(process.hrtime.bigint() - start);
      assert.ok(out instanceof Uint8Array, `${spec.kind}: expected Uint8Array`);
      return { bytes: out, elapsedNs };
    },
    async runSteady(inputBytes, level, { warmup = 2, repeats = 5 } = {}) {
      let lastOut = null;
      for (let w = 0; w < warmup; w += 1) {
        lastOut = runtime.call(exportName, inputBytes, level);
      }
      const samplesNs = [];
      let firstMeasured = null;
      for (let r = 0; r < repeats; r += 1) {
        const start = process.hrtime.bigint();
        const out = runtime.call(exportName, inputBytes, level);
        samplesNs.push(Number(process.hrtime.bigint() - start));
        assert.ok(out instanceof Uint8Array, `${spec.kind}: expected Uint8Array`);
        if (firstMeasured === null) firstMeasured = out;
        else assert.ok(bytesEqual(out, firstMeasured), `${spec.kind}: repeat ${r + 1} output drifted from repeat 1`);
        lastOut = out;
      }
      if (!lastOut) lastOut = runtime.call(exportName, inputBytes, level);
      return { bytes: lastOut, samplesNs, allRepeatsValidated: true };
    },
    async dispose() {
      runtime.dispose();
    },
  };
}

async function createFirNativeBackend(spec, cfg) {
  const pkgDir = requireNonEmptyPath(
    spec.overridePath ?? cfg.firPackage,
    "fir-native: package directory is required (pass --fir-package DIR)",
  );
  if (!existsSync(pkgDir)) {
    throw new Error(
      `fir-native: package directory not found at "${pkgDir}" (pass --fir-package DIR)`,
    );
  }
  const wasmPath = join(pkgDir, "lean-zip-raw.wasm");
  const descPath = join(pkgDir, "lean-zip-raw.wasm.json");
  const sidecarPath = join(pkgDir, "lean-zip-raw.wasm.functions.json");
  const rawAdapterPath = join(pkgDir, "lean-zip-raw-browser-adapter.mjs");
  const byteArrayAdapterPath = join(pkgDir, "lean-zip-byte-array-browser-adapter.mjs");
  for (const p of [wasmPath, descPath]) {
    if (!existsSync(p)) throw new Error(`fir-native: missing required file ${p}`);
  }
  const useRawAdapter = existsSync(rawAdapterPath);
  const adapterPath = useRawAdapter ? rawAdapterPath : byteArrayAdapterPath;
  if (!existsSync(adapterPath)) {
    throw new Error(
      `fir-native: missing adapter (expected ${rawAdapterPath} or ${byteArrayAdapterPath})`,
    );
  }

  const hasSidecar = existsSync(sidecarPath);
  const packageJsFiles = collectRuntimeJsFiles(pkgDir);
  const tracked = {
    wasm: wasmPath,
    descriptor: descPath,
    adapterJs: adapterPath,
    byteArrayAdapterJs: useRawAdapter && existsSync(byteArrayAdapterPath) ? byteArrayAdapterPath : null,
    sidecar: hasSidecar ? sidecarPath : null,
  };
  for (const jsFile of packageJsFiles) {
    const rel = relative(pkgDir, jsFile).split("\\").join("/");
    tracked[`packageJs:${rel}`] = jsFile;
  }
  const hashes = await hashTrackedFiles(tracked);
  const packageJsTreeSha256 = sha256Json(
    packageJsFiles.map((jsFile) => {
      const rel = relative(pkgDir, jsFile).split("\\").join("/");
      return [rel, hashes[`packageJs:${rel}`].sha256];
    }),
  );

  // Verify FIR function sidecar matches the loaded Wasm binary (fail closed on stale sidecar).
  if (hasSidecar) {
    const sidecarDoc = JSON.parse(await readFile(sidecarPath, "utf8"));
    const sidecarWasmSha = sidecarDoc.artifact?.sha256 ?? sidecarDoc.wasmSha256 ?? null;
    const sidecarWasmBytes = sidecarDoc.artifact?.byteLength ?? sidecarDoc.wasmBytes ?? null;
    if (sidecarWasmSha && sidecarWasmSha !== hashes.wasm.sha256) {
      throw new Error(
        `fir-native: stale sidecar ${sidecarPath} targets sha256:${sidecarWasmSha}, but ${wasmPath} is sha256:${hashes.wasm.sha256}`,
      );
    }
    if (sidecarWasmBytes !== null && sidecarWasmBytes !== hashes.wasm.bytes) {
      throw new Error(
        `fir-native: stale sidecar ${sidecarPath} targets ${sidecarWasmBytes} bytes, but ${wasmPath} is ${hashes.wasm.bytes} bytes`,
      );
    }
  }

  const [wasmBytes, descRaw, adapterMod] = await Promise.all([
    readFile(wasmPath),
    readFile(descPath, "utf8"),
    import(pathToFileURL(adapterPath).href),
  ]);
  const descriptor = JSON.parse(descRaw);
  const t0 = performance.now();
  let adapter;
  let invoke;
  if (useRawAdapter) {
    adapter = await adapterMod.createLeanZipRawAdapter({ bytes: wasmBytes, descriptor });
    invoke = (inputBytes, level) => adapter.compressRaw(inputBytes, level);
  } else {
    adapter = await adapterMod.createLeanZipByteArrayAdapter({
      entry: descriptor.entry,
      bytes: wasmBytes,
      descriptor,
      parameterKinds: descriptor.params,
      allowPersistentCheckpointGrowth: true,
      reservedMemoryBytes: descriptor.externalRuntime?.reservedMemoryBytes ?? null,
    });
    invoke = (inputBytes, level) => adapter.compress(inputBytes, [level]);
  }
  const prepareMs = performance.now() - t0;

  const identity = {
    backend: "fir-native",
    label: spec.label,
    kind: "fir-resident-wasm",
    entry: descriptor.entry,
    packageDir: pkgDir,
    wasmPath,
    wasmSha256: hashes.wasm.sha256,
    wasmBytes: hashes.wasm.bytes,
    descriptorSha256: hashes.descriptor.sha256,
    adapterJsPath: adapterPath,
    adapterJsSha256: hashes.adapterJs.sha256,
    byteArrayAdapterJsSha256: hashes.byteArrayAdapterJs?.sha256 ?? null,
    packageJsFileCount: packageJsFiles.length,
    packageJsTreeSha256,
    sidecarPath: hasSidecar ? sidecarPath : null,
    sidecarSha256: hasSidecar ? hashes.sidecar.sha256 : null,
  };
  identity.identitySha256 = sha256Json(identity);

  return {
    id: "fir-native",
    label: spec.label,
    kind: "wasm",
    profileMode: "v8-cpu",
    sidecarPath: hasSidecar ? sidecarPath : null,
    prepareMs,
    identity,
    verifyIdentity: makeIdentityVerifier(tracked, hashes),
    async runOnce(inputBytes, level) {
      const start = process.hrtime.bigint();
      const res = invoke(inputBytes, level);
      const elapsedNs = Number(process.hrtime.bigint() - start);
      assert.ok(res.bytes instanceof Uint8Array, "fir-native: expected Uint8Array");
      return { bytes: res.bytes, elapsedNs, memory: res.memory };
    },
    async runSteady(inputBytes, level, { warmup = 2, repeats = 5 } = {}) {
      let lastRes = null;
      for (let w = 0; w < warmup; w += 1) {
        lastRes = invoke(inputBytes, level);
      }
      const samplesNs = [];
      let firstMeasuredBytes = null;
      for (let r = 0; r < repeats; r += 1) {
        const start = process.hrtime.bigint();
        const res = invoke(inputBytes, level);
        samplesNs.push(Number(process.hrtime.bigint() - start));
        assert.ok(res.bytes instanceof Uint8Array, "fir-native: expected Uint8Array");
        if (firstMeasuredBytes === null) firstMeasuredBytes = res.bytes;
        else assert.ok(bytesEqual(res.bytes, firstMeasuredBytes), `fir-native: repeat ${r + 1} output drifted from repeat 1`);
        lastRes = res;
      }
      if (!lastRes) lastRes = invoke(inputBytes, level);
      return { bytes: lastRes.bytes, samplesNs, memory: lastRes.memory, allRepeatsValidated: true };
    },
    async dispose() {
      if (typeof adapter.dispose === "function") adapter.dispose();
    },
  };
}

async function createEmscriptenBackend(spec, cfg, { forProfile = false } = {}) {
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

  const identity = {
    backend: "emscripten",
    label: spec.label,
    kind: "lean-c-llvm-emscripten",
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

  return {
    id: "emscripten",
    label: spec.label,
    kind: "wasm",
    profileMode: "v8-cpu",
    sidecarPath: null,
    prepareMs: loaded.prepareMs,
    identity,
    verifyIdentity: makeIdentityVerifier(tracked, hashes),
    async runOnce(inputBytes, level) {
      const start = process.hrtime.bigint();
      const out = loaded.compressRaw(inputBytes, level);
      const elapsedNs = Number(process.hrtime.bigint() - start);
      return { bytes: out, elapsedNs };
    },
    async runSteady(inputBytes, level, { warmup = 2, repeats = 5 } = {}) {
      let lastOut = null;
      for (let w = 0; w < warmup; w += 1) {
        lastOut = loaded.compressRaw(inputBytes, level);
      }
      const samplesNs = [];
      let firstMeasured = null;
      for (let r = 0; r < repeats; r += 1) {
        const start = process.hrtime.bigint();
        const out = loaded.compressRaw(inputBytes, level);
        samplesNs.push(Number(process.hrtime.bigint() - start));
        if (firstMeasured === null) firstMeasured = out;
        else assert.ok(bytesEqual(out, firstMeasured), `emscripten: repeat ${r + 1} output drifted from repeat 1`);
        lastOut = out;
      }
      if (!lastOut) lastOut = loaded.compressRaw(inputBytes, level);
      return { bytes: lastOut, samplesNs, allRepeatsValidated: true };
    },
    async dispose() {
      loaded.dispose();
    },
  };
}

export async function openLeanZipBackend(specString, cfg, opts = {}) {
  const spec = parseBackendSpec(specString);
  switch (spec.kind) {
    case "native":
      return createNativeBackend(spec, cfg);
    case "vir-fallback":
    case "vir-client-native":
      return createVirBackend(spec, cfg, opts);
    case "fir-native":
      return createFirNativeBackend(spec, cfg);
    case "emscripten":
      return createEmscriptenBackend(spec, cfg, opts);
    default:
      throw new Error(`unhandled backend kind: ${spec.kind}`);
  }
}
