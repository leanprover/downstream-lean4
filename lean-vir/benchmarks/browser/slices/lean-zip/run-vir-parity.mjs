#!/usr/bin/env node
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { copyFile, mkdir, mkdtemp, readFile, realpath, rm, writeFile } from "node:fs/promises";
import { existsSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath, pathToFileURL } from "node:url";

import { assertPathsDisjointFromSources } from "../path-guard.mjs";
import { collectSliceProvenance } from "../provenance.mjs";
import {
  makeBenchmarkInput,
  sha256Bytes,
  verifyIndependentInflate,
} from "./vectors.mjs";

const sliceDir = dirname(fileURLToPath(import.meta.url));

function requireValue(argv, index, flag) {
  if (index >= argv.length) {
    throw new Error(`missing value for ${flag}`);
  }
  return argv[index];
}

function parseArgs(argv) {
  const options = {
    study: "quick",
    route: "vir-fallback",
    leanZipCheckout: null,
    zipCommonCheckout: null,
    virRoot: null,
    wasmPath: null,
    projectDir: null,
    outDir: null,
  };
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--study") options.study = requireValue(argv, ++i, arg);
    else if (arg === "--route") options.route = requireValue(argv, ++i, arg);
    else if (arg === "--lean-zip") options.leanZipCheckout = requireValue(argv, ++i, arg);
    else if (arg === "--zip-common") options.zipCommonCheckout = requireValue(argv, ++i, arg);
    else if (arg === "--vir-root") options.virRoot = requireValue(argv, ++i, arg);
    else if (arg === "--wasm") options.wasmPath = requireValue(argv, ++i, arg);
    else if (arg === "--project-dir") options.projectDir = requireValue(argv, ++i, arg);
    else if (arg === "--out") options.outDir = requireValue(argv, ++i, arg);
    else throw new Error(`unknown argument: ${arg}`);
  }
  if (!["vir-fallback", "vir-client-native"].includes(options.route)) {
    throw new Error(`unsupported --route ${options.route}; expected vir-fallback or vir-client-native`);
  }
  if (!options.leanZipCheckout || !options.zipCommonCheckout || !options.virRoot || !options.outDir) {
    throw new Error(
      "usage: node run-vir-parity.mjs --lean-zip PATH --zip-common PATH --vir-root PATH --out DIR [--route vir-fallback|vir-client-native] [--wasm PATH] [--project-dir PATH] [--study quick|suite]",
    );
  }
  return options;
}

function run(cmd, args, opts = {}) {
  return execFileSync(cmd, args, {
    encoding: "utf8",
    stdio: opts.capture ? ["ignore", "pipe", "pipe"] : "inherit",
    ...opts,
  });
}

async function verifyCleanCheckout(path, expectedRev, label) {
  const root = await realpath(path);
  const top = await realpath(run("git", ["-C", root, "rev-parse", "--show-toplevel"], { capture: true }).trim());
  assert.equal(top, root, `${label} must be a Git worktree root`);
  const head = run("git", ["-C", root, "rev-parse", "HEAD"], { capture: true }).trim();
  assert.equal(head, expectedRev, `${label} revision mismatch: expected ${expectedRev}, got ${head}`);
  const dirty = run("git", ["-C", root, "status", "--porcelain"], { capture: true }).trim();
  assert.equal(dirty, "", `${label} checkout must be clean`);
  return { root, head };
}

function median(values) {
  const sorted = [...values].sort((a, b) => a - b);
  const mid = Math.floor(sorted.length / 2);
  return sorted.length % 2 === 1 ? sorted[mid] : (sorted[mid - 1] + sorted[mid]) / 2;
}

async function main() {
  const options = parseArgs(process.argv.slice(2));
  const slice = JSON.parse(await readFile(join(sliceDir, "slice.json"), "utf8"));
  const studyVectors = slice.studies[options.study];
  if (!Array.isArray(studyVectors) || studyVectors.length === 0) {
    throw new Error(`unknown study: ${options.study}`);
  }

  const leanZip = await verifyCleanCheckout(
    options.leanZipCheckout,
    slice.sources["lean-zip"].revision,
    "lean-zip",
  );
  const zipCommon = await verifyCleanCheckout(
    options.zipCommonCheckout,
    slice.sources["zip-common"].revision,
    "zip-common",
  );
  const virRoot = await realpath(options.virRoot);
  const provenance = await collectSliceProvenance(sliceDir, virRoot);
  const virCommit = provenance.virRoot.commit;
  const virToolchain = (await readFile(join(virRoot, "lean-toolchain"), "utf8")).trim();
  const virIrpkgBin = join(virRoot, ".lake/build/bin/vir_irpkg");
  const outDir = resolve(options.outDir);
  const projectDir = resolve(options.projectDir ?? join(outDir, "project"));
  const binsDir = join(outDir, "bins");
  await assertPathsDisjointFromSources(
    [
      { label: "--out", path: outDir },
      { label: "--project-dir", path: projectDir },
    ],
    [
      { label: "lean-zip", path: leanZip.root },
      { label: "zip-common", path: zipCommon.root },
    ],
  );
  await mkdir(projectDir, { recursive: true });
  await mkdir(binsDir, { recursive: true });

  const isClientNative = options.route === "vir-client-native";
  const targetModule = isClientNative
    ? "VirSliceLeanZip.NativeExports"
    : "VirSliceLeanZip.Exports";
  const exportName = isClientNative
    ? slice.entry.virClientNativeExport
    : slice.entry.virExport;

  // 1. Write out-of-tree read-only-source-view Lake project (zero writes to upstream!)
  await writeFile(join(projectDir, "lean-toolchain"), `${virToolchain}\n`);
  const lakefile = `import Lake
open System Lake DSL

package «vir_slice_lean_zip»

require lean_vir from ${JSON.stringify(virRoot)}

lean_lib «ZipForStd» where
  srcDir := ${JSON.stringify(zipCommon.root)}

lean_lib «ZipCommon» where
  srcDir := ${JSON.stringify(zipCommon.root)}

lean_lib «Zip» where
  srcDir := ${JSON.stringify(leanZip.root)}

input_file bytearray_wide_ffi.c where
  path := System.FilePath.mk ${JSON.stringify(leanZip.root)} / "c" / "bytearray_wide_ffi.c"
  text := true

target bytearray_wide_ffi.o pkg : FilePath := do
  let srcJob ← bytearray_wide_ffi.c.fetch
  let oFile := pkg.buildDir / "c" / "bytearray_wide_ffi.o"
  let flags := #["-O2", "-DNDEBUG"] ++ if Platform.isWindows then #[] else #["-fPIC"]
  buildLeanO oFile srcJob #[] flags

extern_lib libbytearray_wide_ffi pkg := do
  let ffiO ← bytearray_wide_ffi.o.fetch
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "bytearray_wide_ffi") #[ffiO]

lean_lib «VirSliceLeanZip» where
  srcDir := ${JSON.stringify(join(sliceDir, "lean"))}

lean_exe «leanZipSliceOracle» where
  srcDir := ${JSON.stringify(join(sliceDir, "lean"))}
  root := \`VirSliceLeanZip.NativeOracle

lean_exe «leanZipSliceBench» where
  srcDir := ${JSON.stringify(join(sliceDir, "lean"))}
  root := \`VirSliceLeanZip.NativeBench
`;
  await writeFile(join(projectDir, "lakefile.lean"), lakefile);

  // 2. Build native oracle + native steady bench + VIR slice exports (+ client-native Wasm if selected) + .irpkg
  const tBuildStart = performance.now();
  const buildTargets = isClientNative
    ? ["leanZipSliceOracle", "leanZipSliceBench", `+${targetModule}`]
    : ["leanZipSliceOracle", "leanZipSliceBench", `+${targetModule}`, "+VirSliceLeanZip.NativeProbe"];
  run("lake", ["build", ...buildTargets], { cwd: projectDir });

  let nativeManifestPath = null;
  let nativeManifestSha256 = null;
  let probeIrpkgPath = null;
  let wasmPath = resolve(options.wasmPath ?? join(virRoot, "web/public/vir-upstream.wasm"));
  const irpkgEnv = { ...process.env };
  delete irpkgEnv.VIR_NATIVE_EXTERN_MANIFEST;

  const manifestSource = join(sliceDir, "externs/vir-native-externs.json");
  const manifestBytes = await readFile(manifestSource);
  await mkdir(join(projectDir, "c"), { recursive: true });
  await copyFile(
    join(leanZip.root, "c/bytearray_wide_ffi.c"),
    join(projectDir, "c/bytearray_wide_ffi.c"),
  );
  const stagedManifestPath = join(projectDir, "lean-vir-native-externs.json");
  await writeFile(stagedManifestPath, manifestBytes);

  if (isClientNative) {
    nativeManifestSha256 = sha256Bytes(manifestBytes);
    nativeManifestPath = stagedManifestPath;
    irpkgEnv.VIR_NATIVE_EXTERN_MANIFEST = nativeManifestPath;

    if (!options.wasmPath) {
      const publicWasm = join(virRoot, "web/public/vir-upstream.wasm");
      const publicDevWasm = join(virRoot, "web/public/vir-upstream.dev.wasm");
      const backupDir = await mkdtemp(join(tmpdir(), "vir-wasm-backup-"));
      const hadPublicWasm = existsSync(publicWasm);
      const hadPublicDevWasm = existsSync(publicDevWasm);
      try {
        if (hadPublicWasm) await copyFile(publicWasm, join(backupDir, "vir-upstream.wasm"));
        if (hadPublicDevWasm) await copyFile(publicDevWasm, join(backupDir, "vir-upstream.dev.wasm"));
        run("bash", ["scripts/build-upstream-probe.sh"], {
          cwd: virRoot,
          env: {
            ...process.env,
            VIR_WASM_PROFILE: "release",
            VIR_SKIP_PACKAGES: "1",
            VIR_NATIVE_EXTERN_MANIFEST: nativeManifestPath,
          },
        });
        wasmPath = join(outDir, "vir-client-native.wasm");
        await copyFile(publicWasm, wasmPath);
        if (existsSync(publicDevWasm)) {
          await copyFile(publicDevWasm, join(outDir, "vir-client-native.dev.wasm"));
        }
      } finally {
        if (hadPublicWasm) {
          await copyFile(join(backupDir, "vir-upstream.wasm"), publicWasm);
        } else {
          await rm(publicWasm, { force: true });
        }
        if (hadPublicDevWasm) {
          await copyFile(join(backupDir, "vir-upstream.dev.wasm"), publicDevWasm);
        } else {
          await rm(publicDevWasm, { force: true });
        }
        await rm(backupDir, { recursive: true, force: true });
      }
    }
  } else {
    // Emit a tiny native-extern probe package so vir-fallback can prove the
    // loaded Wasm runtime does NOT implement lean-zip's client-native externs.
    probeIrpkgPath = join(outDir, "native-extern-probe.irpkg");
    const probeReportPath = join(outDir, "native-extern-probe.report.md");
    run(
      "lake",
      [
        "env",
        virIrpkgBin,
        probeIrpkgPath,
        probeReportPath,
        "--target-module",
        "VirSliceLeanZip.NativeProbe",
        "VirSliceLeanZip.probeWideExtern",
      ],
      { cwd: projectDir, env: { ...irpkgEnv, VIR_NATIVE_EXTERN_MANIFEST: stagedManifestPath } },
    );
  }

  const irpkgPath = join(outDir, `lean-zip-${options.route}.irpkg`);
  const reportPath = join(outDir, `lean-zip-${options.route}.report.md`);
  run(
    "lake",
    ["env", virIrpkgBin, irpkgPath, reportPath, "--target-marked-module", targetModule],
    { cwd: projectDir, env: irpkgEnv },
  );
  const buildMs = performance.now() - tBuildStart;

  // Verify upstream checkouts are still 100% untouched after build
  await verifyCleanCheckout(leanZip.root, slice.sources["lean-zip"].revision, "lean-zip (post-build)");
  await verifyCleanCheckout(zipCommon.root, slice.sources["zip-common"].revision, "zip-common (post-build)");

  // 3. Run native Lean oracle to emit parity-vectors.json
  const oracleBin = join(projectDir, ".lake/build/bin/leanZipSliceOracle");
  const vectorsOut = [];
  const preparedCases = [];
  for (const spec of studyVectors) {
    const inputBytes = makeBenchmarkInput(spec.kind, spec.bytes);
    const inputSha256 = sha256Bytes(inputBytes);
    const inputFile = join(binsDir, `${spec.id}.input.bin`);
    await writeFile(inputFile, inputBytes);

    const levelOutputs = [];
    for (const level of spec.levels) {
      const expectedFile = join(binsDir, `${spec.id}.level-${level}.raw`);
      run(oracleBin, [inputFile, String(level), expectedFile], { cwd: projectDir });
      const expectedBytes = new Uint8Array(await readFile(expectedFile));
      verifyIndependentInflate(expectedBytes, inputBytes, `native-oracle ${spec.id}@L${level}`);
      levelOutputs.push({
        level,
        outputBytes: expectedBytes.byteLength,
        outputSha256: sha256Bytes(expectedBytes),
        outputBase64: Buffer.from(expectedBytes).toString("base64"),
      });
      preparedCases.push({
        id: spec.id,
        level,
        inputBytes,
        expectedBytes,
      });
    }
    vectorsOut.push({
      id: spec.id,
      kind: spec.kind,
      bytes: spec.bytes,
      inputSha256,
      inputBase64: Buffer.from(inputBytes).toString("base64"),
      levels: levelOutputs,
    });
  }

  const parityVectorsDoc = {
    schemaVersion: "fir-vir.lean-zip-node-parity-vectors/v1",
    candidateName: `lean-zip-${slice.variant}`,
    notFrozenCatalogSet: true,
    study: options.study,
    sources: slice.sources,
    entry: slice.entry,
    contracts: slice.contracts,
    nativeOracleProducer: {
      effectiveLeanToolchain: virToolchain,
      compiledUpstreamCFfi: ["c/bytearray_wide_ffi.c"],
      independentInflateVerified: true,
    },
    vectors: vectorsOut,
  };
  const parityVectorsJson = `${JSON.stringify(parityVectorsDoc, null, 2)}\n`;
  const parityVectorsPath = join(outDir, "parity-vectors.json");
  await writeFile(parityVectorsPath, parityVectorsJson);
  const parityVectorsSha256 = sha256Bytes(Buffer.from(parityVectorsJson, "utf8"));

  // 4. Load VIR runtime + irpkg and verify exact byte-for-byte parity + independent inflate
  const { createVirRuntime } = await import(
    pathToFileURL(join(virRoot, "web/src/vir-runtime-node.js")).href
  );
  const [wasmBytes, irpkgBytes] = await Promise.all([
    readFile(wasmPath),
    readFile(irpkgPath),
  ]);

  if (!isClientNative) {
    const probeBytes = await readFile(probeIrpkgPath);
    let unexpectedClientNative = false;
    try {
      const probeRuntime = await createVirRuntime({
        wasmBytes,
        irPackageSet: [probeBytes],
      });
      probeRuntime.dispose();
      unexpectedClientNative = true;
    } catch (error) {
      const msg = error instanceof Error ? error.message : String(error);
      if (!msg.includes("ByteArray.pushUInt64LE") || !msg.includes("no native implementation")) {
        throw new Error(`unexpected error probing fallback Wasm runtime: ${msg}`);
      }
    }
    if (unexpectedClientNative) {
      throw new Error(
        `--route vir-fallback requires a generic VIR Wasm runtime without lean-zip client-native externs, but ${wasmPath} implements ByteArray.pushUInt64LE natively`,
      );
    }
  }

  const tPrepare = performance.now();
  const runtime = await createVirRuntime({
    wasmBytes,
    irPackageSet: [irpkgBytes],
  });
  const prepareMs = performance.now() - tPrepare;

  const parityResults = [];
  let firstCallMs = null;
  try {
    assert.notEqual(runtime.findManifestEntry(exportName), null);
    for (const c of preparedCases) {
      const t0 = performance.now();
      const actual = runtime.call(exportName, c.inputBytes, c.level);
      const callMs = performance.now() - t0;
      if (firstCallMs === null) firstCallMs = callMs;
      assert.ok(actual instanceof Uint8Array, `${c.id}@L${c.level}: VIR must return Uint8Array`);
      assert.deepEqual(
        actual,
        c.expectedBytes,
        `${c.id}@L${c.level}: VIR ${options.route} bytes differ from native Lean oracle`,
      );
      verifyIndependentInflate(actual, c.inputBytes, `${options.route} ${c.id}@L${c.level}`);
      parityResults.push({
        id: c.id,
        level: c.level,
        passed: true,
        inputBytes: c.inputBytes.byteLength,
        outputBytes: actual.byteLength,
        outputSha256: sha256Bytes(actual),
        firstCallMs: Number(callMs.toFixed(3)),
      });
    }

    // 5. Post-parity diagnostic steady timing
    const warmupRounds = 2;
    const measuredRounds = 5;
    for (let w = 0; w < warmupRounds; w += 1) {
      for (const c of preparedCases) {
        runtime.call(exportName, c.inputBytes, c.level);
      }
    }
    const roundTotalsMs = [];
    for (let r = 0; r < measuredRounds; r += 1) {
      const t0 = performance.now();
      for (const c of preparedCases) {
        runtime.call(exportName, c.inputBytes, c.level);
      }
      roundTotalsMs.push(performance.now() - t0);
    }

    const result = {
      schemaVersion: "fir-vir.lean-zip-node-parity-result/v1",
      candidateName: `lean-zip-${slice.variant}`,
      route: options.route,
      notFrozenCatalogSet: true,
      study: options.study,
      passed: true,
      casesChecked: parityResults.length,
      sources: slice.sources,
      provenance,
      parityVectorsFile: parityVectorsPath,
      parityVectorsSha256,
      virProducer: {
        commit: virCommit,
        dirty: provenance.virRoot.dirty,
        effectiveLeanToolchain: virToolchain,
        entry: exportName,
        nativeExternManifestSha256: nativeManifestSha256,
        wasmSha256: sha256Bytes(wasmBytes),
        wasmBytes: wasmBytes.byteLength,
        irpkgSha256: sha256Bytes(irpkgBytes),
        irpkgBytes: irpkgBytes.byteLength,
        nodeVersion: process.version,
        platform: `${process.platform}-${process.arch}`,
      },
      parity: parityResults,
      diagnosticTimingNote:
        "Post-parity diagnostic Node timing on shared developer machine; not cross-machine performance evidence.",
      diagnosticTimings: {
        buildMs: Number(buildMs.toFixed(1)),
        prepareMs: Number(prepareMs.toFixed(3)),
        firstCallMs: Number(firstCallMs.toFixed(3)),
        steadyWarmupRounds: warmupRounds,
        steadyMeasuredRounds: measuredRounds,
        steadyRoundMedianMs: Number(median(roundTotalsMs).toFixed(3)),
      },
    };
    await writeFile(join(outDir, "result.json"), `${JSON.stringify(result, null, 2)}\n`);
    console.log(JSON.stringify(result, null, 2));
  } finally {
    runtime.dispose();
  }
}

main().catch((error) => {
  console.error(error instanceof Error ? error.stack : error);
  process.exitCode = 1;
});
