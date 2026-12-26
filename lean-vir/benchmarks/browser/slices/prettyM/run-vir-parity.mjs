#!/usr/bin/env node
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdir, readFile, realpath, writeFile } from "node:fs/promises";
import { dirname, join, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath, pathToFileURL } from "node:url";

import { isEqualOrDescendant, resolveCanonicalPath } from "../path-guard.mjs";
import { collectSliceProvenance } from "../provenance.mjs";
import {
  CANONICAL_VECTORS,
  normalizePrettyRequest,
  normalizeVirTrace,
  sha256Bytes,
  sha256Text,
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
    virRoot: null,
    wasmPath: null,
    vectorsPath: null,
    outDir: null,
  };
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--vir-root") options.virRoot = requireValue(argv, ++i, arg);
    else if (arg === "--wasm") options.wasmPath = requireValue(argv, ++i, arg);
    else if (arg === "--vectors") options.vectorsPath = requireValue(argv, ++i, arg);
    else if (arg === "--out") options.outDir = requireValue(argv, ++i, arg);
    else throw new Error(`unknown argument: ${arg}`);
  }
  if (!options.virRoot || !options.outDir) {
    throw new Error(
      "usage: node run-vir-parity.mjs --vir-root PATH --out DIR [--wasm PATH] [--vectors FIR_PARITY_VECTORS.json]",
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

function median(values) {
  const sorted = [...values].sort((a, b) => a - b);
  const mid = Math.floor(sorted.length / 2);
  return sorted.length % 2 === 1 ? sorted[mid] : (sorted[mid - 1] + sorted[mid]) / 2;
}

async function main() {
  const options = parseArgs(process.argv.slice(2));
  const slice = JSON.parse(await readFile(join(sliceDir, "slice.json"), "utf8"));
  const virRoot = await realpath(options.virRoot);
  const provenance = await collectSliceProvenance(sliceDir, virRoot);
  const virCommit = provenance.virRoot.commit;
  const virToolchain = (await readFile(join(virRoot, "lean-toolchain"), "utf8")).trim();
  const wasmPath = resolve(options.wasmPath ?? join(virRoot, "web/public/vir-upstream.wasm"));
  const virIrpkgBin = join(virRoot, ".lake/build/bin/vir_irpkg");
  const outDir = resolve(options.outDir);
  const projectDir = join(outDir, "project");
  const irpkgPath = join(outDir, "prettyM-vir.irpkg");
  const reportPath = join(outDir, "prettyM-vir.report.md");
  const oracleRequestsPath = join(outDir, "oracle-requests.json");
  const oracleOutputPath = join(outDir, "oracle-output.json");
  const parityVectorsPath = join(outDir, "parity-vectors.json");
  const resultPath = join(outDir, "result.json");

  if (options.vectorsPath) {
    const canonicalInput = await resolveCanonicalPath(options.vectorsPath);
    const canonicalProject = await resolveCanonicalPath(projectDir);
    if (isEqualOrDescendant(canonicalInput, canonicalProject)) {
      throw new Error(
        `--vectors (${canonicalInput}) must not reside inside managed project directory (${canonicalProject})`,
      );
    }
    for (const [label, target] of [
      ["parity-vectors.json", parityVectorsPath],
      ["oracle-requests.json", oracleRequestsPath],
      ["oracle-output.json", oracleOutputPath],
      ["result.json", resultPath],
      ["prettyM-vir.irpkg", irpkgPath],
      ["prettyM-vir.report.md", reportPath],
    ]) {
      const canonicalTarget = await resolveCanonicalPath(target);
      if (canonicalInput === canonicalTarget) {
        throw new Error(
          `--vectors (${canonicalInput}) collides with managed output ${label} (${canonicalTarget}); pass a distinct --out directory`,
        );
      }
    }
  }

  let vectorsSha256 = null;
  let vectors;
  if (options.vectorsPath) {
    const bytes = await readFile(resolve(options.vectorsPath));
    vectorsSha256 = sha256Bytes(bytes);
    const doc = JSON.parse(bytes.toString("utf8"));
    assert.equal(doc.schemaVersion, "fir-vir.prettyM-node-parity-vectors/v1");
    vectors = doc.vectors;
  } else {
    vectors = CANONICAL_VECTORS;
  }
  assert.ok(Array.isArray(vectors) && vectors.length > 0, "prettyM parity requires a non-empty vector list");

  // Validate and normalize every request before touching disk or invoking Lake.
  const normalizedRequests = vectors.map((vector) => normalizePrettyRequest(vector.request));

  await mkdir(projectDir, { recursive: true });

  await writeFile(join(projectDir, "lean-toolchain"), `${virToolchain}\n`);
  await writeFile(
    join(projectDir, "lakefile.toml"),
    [
      'name = "vir_slice_pretty_m"',
      "[[lean_lib]]",
      'name = "VirSlicePrettyM"',
      `srcDir = ${JSON.stringify(join(sliceDir, "lean"))}`,
      "[[lean_exe]]",
      'name = "prettyMSliceOracle"',
      `srcDir = ${JSON.stringify(join(sliceDir, "lean"))}`,
      'root = "VirSlicePrettyM.NativeOracle"',
      "[[lean_exe]]",
      'name = "prettyMSliceBench"',
      `srcDir = ${JSON.stringify(join(sliceDir, "lean"))}`,
      'root = "VirSlicePrettyM.NativeBench"',
      "",
    ].join("\n"),
  );

  const tBuildStart = performance.now();
  run("lake", ["build", "prettyMSliceOracle", "prettyMSliceBench", "+VirSlicePrettyM.Exports"], { cwd: projectDir });
  const irpkgEnv = { ...process.env };
  delete irpkgEnv.VIR_NATIVE_EXTERN_MANIFEST;
  run(
    "lake",
    [
      "env",
      virIrpkgBin,
      irpkgPath,
      reportPath,
      "--target-module",
      "VirSlicePrettyM.Exports",
      slice.entry.virExport,
    ],
    { cwd: projectDir, env: irpkgEnv },
  );
  const buildMs = performance.now() - tBuildStart;

  // Run standalone native-Lean oracle over the exact requests and emit parity-vectors.json
  const oracleBin = join(projectDir, ".lake/build/bin/prettyMSliceOracle");
  await writeFile(
    oracleRequestsPath,
    `${JSON.stringify(vectors.map((v) => ({ name: v.name, request: v.request })), null, 2)}\n`,
  );
  run(oracleBin, [oracleRequestsPath, oracleOutputPath], { cwd: projectDir });
  const oracleRows = JSON.parse(await readFile(oracleOutputPath, "utf8"));
  assert.equal(oracleRows.length, vectors.length, "native oracle vector count mismatch");

  const emittedVectors = [];
  for (let i = 0; i < vectors.length; i += 1) {
    const vector = vectors[i];
    const oracleRow = oracleRows[i];
    assert.equal(oracleRow.name, vector.name, `native oracle vector name mismatch at index ${i}`);
    const oracleTrace = oracleRow.trace;
    const oracleTextSha256 = sha256Text(oracleTrace.text);
    assert.equal(
      oracleTextSha256,
      vector.expectedTextSha256,
      `[${vector.name}] native Lean oracle text sha256 differs from vector expectation`,
    );
    assert.ok(
      vector.expectedTrace &&
        typeof vector.expectedTrace.text === "string" &&
        Array.isArray(vector.expectedTrace.events),
      `[${vector.name}] vector must provide expectedTrace with text and ordered events`,
    );
    assert.equal(oracleTrace.text, vector.expectedTrace.text, `[${vector.name}] native oracle text differs from vector`);
    assert.deepEqual(oracleTrace.events, vector.expectedTrace.events, `[${vector.name}] native oracle events differ from vector`);
    emittedVectors.push({
      name: vector.name,
      request: vector.request,
      expectedTextSha256: oracleTextSha256,
      expectedEventCount: oracleTrace.events.length,
      expectedTrace: oracleTrace,
    });
  }

  const parityVectorsDoc = {
    schemaVersion: "fir-vir.prettyM-node-parity-vectors/v1",
    candidateName: `prettyM-${slice.variant}`,
    notFrozenCatalogSet: true,
    entry: slice.entry,
    contracts: slice.contracts,
    nativeOracleProducer: {
      effectiveLeanToolchain: virToolchain,
      platform: `${process.platform}-${process.arch}`,
    },
    vectors: emittedVectors,
  };
  const parityVectorsJson = `${JSON.stringify(parityVectorsDoc, null, 2)}\n`;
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
  const preparedRequests = [];
  let firstCallMs = null;
  try {
    assert.notEqual(runtime.findManifestEntry(slice.entry.virExport), null);
    for (let i = 0; i < vectors.length; i += 1) {
      const vector = vectors[i];
      const { virFormat, width, indent, column } = normalizedRequests[i];
      preparedRequests.push({ virFormat, width, indent, column });

      const t0 = performance.now();
      const raw = runtime.call(slice.entry.virExport, virFormat, width, indent, column);
      const callMs = performance.now() - t0;
      if (firstCallMs === null) firstCallMs = callMs;

      const actual = normalizeVirTrace(raw);
      const actualTextSha256 = sha256Text(actual.text);
      assert.equal(actualTextSha256, vector.expectedTextSha256, `[${vector.name}] text sha256 mismatch`);
      assert.ok(
        vector.expectedTrace &&
          typeof vector.expectedTrace.text === "string" &&
          Array.isArray(vector.expectedTrace.events),
        `[${vector.name}] vector must provide expectedTrace with text and ordered events`,
      );
      assert.equal(actual.text, vector.expectedTrace.text, `[${vector.name}] text mismatch`);
      assert.deepEqual(actual.events, vector.expectedTrace.events, `[${vector.name}] events mismatch`);
      parityResults.push({
        name: vector.name,
        passed: true,
        textSha256: actualTextSha256,
        eventCount: actual.events.length,
        firstCallMs: Number(callMs.toFixed(4)),
      });
    }

    const warmupRounds = 20;
    const measuredRounds = 50;
    for (let w = 0; w < warmupRounds; w += 1) {
      for (const req of preparedRequests) {
        runtime.call(slice.entry.virExport, req.virFormat, req.width, req.indent, req.column);
      }
    }
    const roundTotalsMs = [];
    for (let r = 0; r < measuredRounds; r += 1) {
      const t0 = performance.now();
      for (const req of preparedRequests) {
        runtime.call(slice.entry.virExport, req.virFormat, req.width, req.indent, req.column);
      }
      roundTotalsMs.push(performance.now() - t0);
    }

    const result = {
      schemaVersion: "fir-vir.prettyM-node-parity-result/v1",
      candidateName: `prettyM-${slice.variant}`,
      notFrozenCatalogSet: true,
      passed: true,
      vectorsChecked: parityResults.length,
      provenance,
      vectorsFile: options.vectorsPath ? resolve(options.vectorsPath) : null,
      vectorsSha256,
      parityVectorsFile: parityVectorsPath,
      parityVectorsSha256,
      virProducer: {
        commit: virCommit,
        dirty: provenance.virRoot.dirty,
        effectiveLeanToolchain: virToolchain,
        entry: slice.entry.virExport,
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
        firstCallMs: Number(firstCallMs.toFixed(4)),
        steadyWarmupRounds: warmupRounds,
        steadyMeasuredRounds: measuredRounds,
        steadyRoundMedianMs: Number(median(roundTotalsMs).toFixed(4)),
      },
    };
    await writeFile(resultPath, `${JSON.stringify(result, null, 2)}\n`);
    console.log(JSON.stringify(result, null, 2));
  } finally {
    runtime.dispose();
  }
}

main().catch((error) => {
  console.error(error instanceof Error ? error.stack : error);
  process.exitCode = 1;
});
