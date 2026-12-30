#!/usr/bin/env node
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { existsSync } from "node:fs";
import { copyFile, mkdir, mkdtemp, readFile, realpath, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { dirname, join, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath, pathToFileURL } from "node:url";

import { assertPathsDisjointFromSources } from "../path-guard.mjs";
import { collectSliceProvenance } from "../provenance.mjs";
import {
  CON_LECHE_FIXTURE_BY_ID,
  loadConLecheFixtureBytes,
  resolveConLecheFixturesDir,
  verifyConLecheVerdict,
} from "./vectors.mjs";

const sliceDir = dirname(fileURLToPath(import.meta.url));

function requireValue(argv, index, flag) {
  if (index >= argv.length) {
    throw new Error(`missing value for ${flag}`);
  }
  return argv[index];
}

function sha256Bytes(bytes) {
  return createHash("sha256").update(bytes).digest("hex");
}

function parseArgs(argv) {
  const options = {
    study: "suite",
    conLecheCheckout: null,
    virRoot: null,
    wasmPath: null,
    outDir: null,
  };
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--study") options.study = requireValue(argv, ++i, arg);
    else if (arg === "--con-leche") options.conLecheCheckout = requireValue(argv, ++i, arg);
    else if (arg === "--vir-root") options.virRoot = requireValue(argv, ++i, arg);
    else if (arg === "--wasm") options.wasmPath = requireValue(argv, ++i, arg);
    else if (arg === "--out") options.outDir = requireValue(argv, ++i, arg);
    else throw new Error(`unknown argument: ${arg}`);
  }
  if (!options.conLecheCheckout || !options.virRoot || !options.outDir) {
    throw new Error(
      "usage: node run-vir-parity.mjs --con-leche PATH --vir-root PATH --out DIR [--wasm PATH] [--study quick|suite|scale]",
    );
  }
  return options;
}

function run(cmd, args, opts = {}) {
  return execFileSync(cmd, args, {
    encoding: "utf8",
    stdio: opts.capture ? ["ignore", "pipe", "pipe"] : "inherit",
    maxBuffer: 64 * 1024 * 1024,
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
  const studyIds = slice.studies[options.study];
  if (!Array.isArray(studyIds) || studyIds.length === 0) {
    throw new Error(
      `unknown study: ${options.study} (expected ${Object.keys(slice.studies).join("|")})`,
    );
  }

  const conLeche = await verifyCleanCheckout(
    options.conLecheCheckout,
    slice.sources["con-leche"].revision,
    "con-leche",
  );
  const fixturesCheck = resolveConLecheFixturesDir(conLeche.root);
  assert.ok(
    fixturesCheck.valid,
    `con-leche checkout at ${conLeche.root} is missing fixtures: ${fixturesCheck.missing.join(", ")}`,
  );

  const virRoot = await realpath(options.virRoot);
  const provenance = await collectSliceProvenance(sliceDir, virRoot);
  const virCommit = provenance.virRoot.commit;
  const virToolchain = (await readFile(join(virRoot, "lean-toolchain"), "utf8")).trim();
  const virIrpkgBin = join(virRoot, ".lake/build/bin/vir_irpkg");
  const outDir = resolve(options.outDir);
  const projectDir = join(outDir, "project");
  const verdictsDir = join(outDir, "verdicts");
  await assertPathsDisjointFromSources(
    [
      { label: "--out", path: outDir },
      { label: "projectDir", path: projectDir },
    ],
    [{ label: "con-leche", path: conLeche.root }],
  );
  await mkdir(projectDir, { recursive: true });
  await mkdir(verdictsDir, { recursive: true });

  await writeFile(join(projectDir, "lean-toolchain"), `${virToolchain}\n`);
  const lakefile = `import Lake
open System Lake DSL

package «vir_slice_con_leche»

require lean_vir from ${JSON.stringify(virRoot)}

lean_lib «ConLeche» where
  srcDir := ${JSON.stringify(conLeche.root)}
  globs := #[
    .submodules \`ConLeche.Kernel,
    .submodules \`ConLeche.Cached,
    .submodules \`ConLeche.Frontend,
    .submodules \`ConLeche.Json,
    .submodules \`ConLeche.PinGen
  ]

lean_lib «VirSliceConLeche» where
  srcDir := ${JSON.stringify(join(sliceDir, "lean"))}

lean_exe «conLecheSliceOracle» where
  srcDir := ${JSON.stringify(join(sliceDir, "lean"))}
  root := \`VirSliceConLeche.NativeOracle

lean_exe «conLecheSliceBench» where
  srcDir := ${JSON.stringify(join(sliceDir, "lean"))}
  root := \`VirSliceConLeche.NativeBench
`;
  await writeFile(join(projectDir, "lakefile.lean"), lakefile);

  const exportName = slice.entry.virClientNativeExport;
  assert.equal(typeof exportName, "string", "slice.entry.virClientNativeExport must be defined");

  // Stage slice-owned client-native extern manifest + lean_nat_hash provider shim.
  const manifestSource = join(sliceDir, "externs/vir-native-externs.json");
  const providerSource = join(sliceDir, "externs/con_leche_nat_hash_provider.c");
  const manifestBytes = await readFile(manifestSource);
  await mkdir(join(projectDir, "c"), { recursive: true });
  await copyFile(providerSource, join(projectDir, "c/con_leche_nat_hash_provider.c"));
  const stagedManifestPath = join(projectDir, "lean-vir-native-externs.json");
  await writeFile(stagedManifestPath, manifestBytes);
  const nativeManifestSha256 = sha256Bytes(manifestBytes);

  const tBuildStart = performance.now();
  run(
    "lake",
    ["build", "conLecheSliceOracle", "conLecheSliceBench", "+VirSliceConLeche.Exports"],
    { cwd: projectDir },
  );

  let wasmPath = options.wasmPath ? resolve(options.wasmPath) : null;
  if (!wasmPath) {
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
          VIR_NATIVE_EXTERN_MANIFEST: stagedManifestPath,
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

  const irpkgPath = join(outDir, "con-leche-slice-client-native.irpkg");
  const reportPath = join(outDir, "con-leche-slice-client-native.report.md");
  const irpkgEnv = {
    ...process.env,
    VIR_NATIVE_EXTERN_MANIFEST: stagedManifestPath,
  };
  run(
    "lake",
    ["env", virIrpkgBin, irpkgPath, reportPath, "--target-marked-module", "VirSliceConLeche.Exports"],
    { cwd: projectDir, env: irpkgEnv },
  );
  const buildMs = performance.now() - tBuildStart;

  await verifyCleanCheckout(
    conLeche.root,
    slice.sources["con-leche"].revision,
    "con-leche (post-build)",
  );

  const oracleBin = join(projectDir, ".lake/build/bin/conLecheSliceOracle");
  const vectorsOut = [];
  const preparedCases = [];
  for (const id of studyIds) {
    const fixture = CON_LECHE_FIXTURE_BY_ID[id];
    assert.ok(fixture, `unknown con-leche fixture ID "${id}" in study "${options.study}"`);
    const inputBytes = loadConLecheFixtureBytes(fixture, fixturesCheck.dir);
    const inputPath = join(fixturesCheck.dir, fixture.file);
    const expectedPath = join(verdictsDir, `${fixture.id}.json`);
    run(oracleBin, [inputPath, expectedPath], { cwd: projectDir });
    const rawExpected = new Uint8Array(await readFile(expectedPath));
    const verified = verifyConLecheVerdict(
      rawExpected,
      fixture.expectedVerdict,
      `con-leche(oracle:${fixture.id})`,
    );
    vectorsOut.push({
      id: fixture.id,
      file: fixture.file,
      inputBytes: inputBytes.byteLength,
      inputSha256: fixture.sha256,
      expectedVerdict: verified.verdict,
      expectedLabel: verified.label,
      expectedOutputSha256: sha256Bytes(verified.bytes),
    });
    preparedCases.push({ ...fixture, inputBytes, expectedBytes: verified.bytes });
  }

  const parityVectorsDoc = {
    schemaVersion: "fir-vir.con-leche-node-parity-vectors/v1",
    candidateName: `con-leche-${slice.variant}`,
    notFrozenCatalogSet: true,
    study: options.study,
    sources: slice.sources,
    entry: slice.entry,
    contracts: slice.contracts,
    nativeOracleProducer: {
      effectiveLeanToolchain: virToolchain,
      platform: `${process.platform}-${process.arch}`,
    },
    vectors: vectorsOut,
  };
  const parityVectorsJson = `${JSON.stringify(parityVectorsDoc, null, 2)}\n`;
  const parityVectorsPath = join(outDir, "parity-vectors.json");
  await writeFile(parityVectorsPath, parityVectorsJson);
  const parityVectorsSha256 = sha256Bytes(Buffer.from(parityVectorsJson, "utf8"));

  const { createVirRuntime } = await import(
    pathToFileURL(join(virRoot, "web/src/vir-runtime-node.js")).href
  );
  const [wasmBytes, irpkgBytes] = await Promise.all([
    readFile(wasmPath),
    readFile(irpkgPath),
  ]);
  const tPrepare = performance.now();
  const runtime = await createVirRuntime({ wasmBytes, irPackageSet: [irpkgBytes] });
  const prepareMs = performance.now() - tPrepare;

  const parityResults = [];
  let firstCallMs = null;
  try {
    assert.notEqual(runtime.findManifestEntry(exportName), null);
    // Warm up one-time builtinPreludeE initialization before measuring cases.
    const warmCode = runtime.call(exportName, new Uint8Array(0));
    verifyConLecheVerdict(warmCode, null, "con-leche(vir-warmup)");

    for (const c of preparedCases) {
      const t0 = performance.now();
      const rawCode = runtime.call(exportName, c.inputBytes);
      const callMs = performance.now() - t0;
      if (firstCallMs === null) firstCallMs = callMs;
      const verified = verifyConLecheVerdict(
        rawCode,
        c.expectedVerdict,
        `con-leche(vir-client-native:${c.id})`,
      );
      assert.equal(
        sha256Bytes(verified.bytes),
        sha256Bytes(c.expectedBytes),
        `${c.id}: VIR output bytes differ from native Lean oracle`,
      );
      parityResults.push({
        id: c.id,
        file: c.file,
        inputBytes: c.inputBytes.byteLength,
        verdict: verified.verdict,
        label: verified.label,
        passed: true,
        firstCallMs: Number(callMs.toFixed(3)),
      });
    }

    const warmupRounds = 1;
    const measuredRounds = 3;
    const steadySubset = preparedCases.slice(0, Math.min(4, preparedCases.length));
    for (let w = 0; w < warmupRounds; w += 1) {
      for (const c of steadySubset) {
        const warmCode = runtime.call(exportName, c.inputBytes);
        verifyConLecheVerdict(
          warmCode,
          c.expectedVerdict,
          `con-leche(vir-client-native:warmup:${c.id})`,
        );
      }
    }
    const roundTotalsMs = [];
    for (let r = 0; r < measuredRounds; r += 1) {
      const roundCodes = [];
      const t0 = performance.now();
      for (const c of steadySubset) {
        roundCodes.push(runtime.call(exportName, c.inputBytes));
      }
      roundTotalsMs.push(performance.now() - t0);
      for (let i = 0; i < steadySubset.length; i += 1) {
        const c = steadySubset[i];
        verifyConLecheVerdict(
          roundCodes[i],
          c.expectedVerdict,
          `con-leche(vir-client-native:round-${r + 1}:${c.id})`,
        );
      }
    }

    const result = {
      schemaVersion: "fir-vir.con-leche-node-parity-result/v1",
      candidateName: `con-leche-${slice.variant}`,
      notFrozenCatalogSet: true,
      route: "vir-client-native",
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
        wasmBytes: wasmBytes.length,
        irpkgSha256: sha256Bytes(irpkgBytes),
        irpkgBytes: irpkgBytes.length,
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
        steadySubsetSize: steadySubset.length,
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
