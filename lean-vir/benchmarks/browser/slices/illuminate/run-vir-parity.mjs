#!/usr/bin/env node
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdir, readFile, realpath, writeFile } from "node:fs/promises";
import { dirname, join, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath, pathToFileURL } from "node:url";

import { assertPathsDisjointFromSources } from "../path-guard.mjs";
import { collectSliceProvenance } from "../provenance.mjs";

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

function sha256Text(text) {
  return sha256Bytes(Buffer.from(text, "utf8"));
}

function parseArgs(argv) {
  const options = {
    study: "suite",
    illuminateCheckout: null,
    virRoot: null,
    wasmPath: null,
    outDir: null,
  };
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i];
    if (arg === "--study") options.study = requireValue(argv, ++i, arg);
    else if (arg === "--illuminate") options.illuminateCheckout = requireValue(argv, ++i, arg);
    else if (arg === "--vir-root") options.virRoot = requireValue(argv, ++i, arg);
    else if (arg === "--wasm") options.wasmPath = requireValue(argv, ++i, arg);
    else if (arg === "--out") options.outDir = requireValue(argv, ++i, arg);
    else throw new Error(`unknown argument: ${arg}`);
  }
  if (!options.illuminateCheckout || !options.virRoot || !options.outDir) {
    throw new Error(
      "usage: node run-vir-parity.mjs --illuminate PATH --vir-root PATH --out DIR [--wasm PATH] [--study quick|suite]",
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
  const studyCases = slice.studies[options.study];
  if (!Array.isArray(studyCases) || studyCases.length === 0) {
    throw new Error(`unknown study: ${options.study}`);
  }

  const illuminate = await verifyCleanCheckout(
    options.illuminateCheckout,
    slice.sources.illuminate.revision,
    "illuminate",
  );
  const virRoot = await realpath(options.virRoot);
  const provenance = await collectSliceProvenance(sliceDir, virRoot);
  const virCommit = provenance.virRoot.commit;
  const virToolchain = (await readFile(join(virRoot, "lean-toolchain"), "utf8")).trim();
  const wasmPath = resolve(options.wasmPath ?? join(virRoot, "web/public/vir-upstream.wasm"));
  const virIrpkgBin = join(virRoot, ".lake/build/bin/vir_irpkg");
  const outDir = resolve(options.outDir);
  const projectDir = join(outDir, "project");
  const svgsDir = join(outDir, "svgs");
  await assertPathsDisjointFromSources(
    [
      { label: "--out", path: outDir },
      { label: "projectDir", path: projectDir },
    ],
    [{ label: "illuminate", path: illuminate.root }],
  );
  await mkdir(projectDir, { recursive: true });
  await mkdir(svgsDir, { recursive: true });

  await writeFile(join(projectDir, "lean-toolchain"), `${virToolchain}\n`);
  const lakefile = `import Lake
open System Lake DSL

package «vir_slice_illuminate»

require lean_vir from ${JSON.stringify(virRoot)}

lean_lib «Illuminate» where
  srcDir := ${JSON.stringify(join(illuminate.root, "src"))}

lean_lib «VirSliceIlluminate» where
  srcDir := ${JSON.stringify(join(sliceDir, "lean"))}

lean_exe «illuminateSliceOracle» where
  srcDir := ${JSON.stringify(join(sliceDir, "lean"))}
  root := \`VirSliceIlluminate.NativeOracle

lean_exe «illuminateSliceBench» where
  srcDir := ${JSON.stringify(join(sliceDir, "lean"))}
  root := \`VirSliceIlluminate.NativeBench
`;
  await writeFile(join(projectDir, "lakefile.lean"), lakefile);

  const exportName = slice.entry.virExport;
  assert.equal(typeof exportName, "string", "slice.entry.virExport must be defined");
  const irpkgEnv = { ...process.env };
  delete irpkgEnv.VIR_NATIVE_EXTERN_MANIFEST;

  const tBuildStart = performance.now();
  run("lake", ["build", "illuminateSliceOracle", "illuminateSliceBench", "+VirSliceIlluminate.Exports"], { cwd: projectDir });
  const irpkgPath = join(outDir, "illuminate-vir.irpkg");
  const reportPath = join(outDir, "illuminate-vir.report.md");
  run(
    "lake",
    ["env", virIrpkgBin, irpkgPath, reportPath, "--target-marked-module", "VirSliceIlluminate.Exports"],
    { cwd: projectDir, env: irpkgEnv },
  );
  const buildMs = performance.now() - tBuildStart;

  await verifyCleanCheckout(illuminate.root, slice.sources.illuminate.revision, "illuminate (post-build)");

  const oracleBin = join(projectDir, ".lake/build/bin/illuminateSliceOracle");
  const vectorsOut = [];
  const preparedCases = [];
  for (const spec of studyCases) {
    const expectedPath = join(svgsDir, `${spec.id}.svg`);
    run(oracleBin, [String(spec.sceneId), String(spec.count), expectedPath], { cwd: projectDir });
    const expectedSvg = await readFile(expectedPath, "utf8");
    assert.ok(expectedSvg.startsWith("<svg "), `${spec.id}: expected valid SVG root`);
    assert.ok(expectedSvg.endsWith("</svg>"), `${spec.id}: expected closing </svg>`);
    vectorsOut.push({
      id: spec.id,
      sceneId: spec.sceneId,
      count: spec.count,
      expectedBytes: Buffer.byteLength(expectedSvg, "utf8"),
      expectedSha256: sha256Text(expectedSvg),
      expectedSvg,
    });
    preparedCases.push({ ...spec, expectedSvg });
  }

  const parityVectorsDoc = {
    schemaVersion: "fir-vir.illuminate-node-parity-vectors/v1",
    candidateName: `illuminate-${slice.variant}`,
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
    for (const c of preparedCases) {
      const t0 = performance.now();
      const actual = runtime.call(exportName, BigInt(c.sceneId), BigInt(c.count));
      const callMs = performance.now() - t0;
      if (firstCallMs === null) firstCallMs = callMs;
      assert.equal(typeof actual, "string", `${c.id}: VIR must return String`);
      assert.equal(actual, c.expectedSvg, `${c.id}: VIR SVG differs from native Lean oracle`);
      parityResults.push({
        id: c.id,
        sceneId: c.sceneId,
        count: c.count,
        passed: true,
        svgBytes: Buffer.byteLength(actual, "utf8"),
        svgSha256: sha256Text(actual),
        firstCallMs: Number(callMs.toFixed(3)),
      });
    }

    const warmupRounds = 3;
    const measuredRounds = 10;
    for (let w = 0; w < warmupRounds; w += 1) {
      for (const c of preparedCases) {
        runtime.call(exportName, BigInt(c.sceneId), BigInt(c.count));
      }
    }
    const roundTotalsMs = [];
    for (let r = 0; r < measuredRounds; r += 1) {
      const t0 = performance.now();
      for (const c of preparedCases) {
        runtime.call(exportName, BigInt(c.sceneId), BigInt(c.count));
      }
      roundTotalsMs.push(performance.now() - t0);
    }

    const result = {
      schemaVersion: "fir-vir.illuminate-node-parity-result/v1",
      candidateName: `illuminate-${slice.variant}`,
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
