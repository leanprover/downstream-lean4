import assert from "node:assert/strict";
import { existsSync } from "node:fs";
import { mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";

import { resolveSliceArtifacts } from "../slices/lib/artifact-discovery.mjs";
import {
  appendExperimentLedger,
  buildCompareReviewManifest,
  buildSweepReviewManifest,
  ensureFreshOutDir,
  evaluateRunEligibility,
  renderReviewBundle,
  resolveBuildReviewScript,
  safeDatasetId,
  writeCompareBundle,
} from "../slices/lib/lean-profile-interop.mjs";
import {
  classifyFrame,
  loadWasmFunctionSidecar,
  summarizeV8CpuProfile,
} from "../slices/lib/profile-cpu.mjs";
import { parsePerfReportStdio, parsePerfSkillWeight } from "../slices/lib/profile-native.mjs";
import {
  bootstrapMedianCI95,
  fitScalingExponent,
  summarizePairedComparison,
  summarizeSamplesMs,
  throughputMiBps,
  twoSidedSignTestP,
} from "../slices/lib/stats.mjs";
import {
  countDistinctImplementations,
  getSliceDriver,
  parseCaseSpec,
  parseCli,
  runCheckEnv,
  runCompare,
  runSweep,
  withHandles,
} from "../slices/hillclimb.mjs";
import {
  createHrtimeMsClock,
  summarizePhaseTimings,
} from "../slices/lib/backend-common.mjs";
import {
  openLeanZipBackend,
  parseBackendSpec,
  splitBackendSpecList,
} from "../slices/lean-zip/backends/index.mjs";
import { loadEmscriptenLeanZipPackage } from "../slices/lean-zip/emscripten/adapter.mjs";
import { assertBuildPathsSafe } from "../slices/lean-zip/emscripten/build.mjs";
import {
  openConLecheBackend,
  parseConLecheBackendSpec,
} from "../slices/con-leche/backends/index.mjs";
import {
  CON_LECHE_ALL_FIXTURES,
  canonicalVerdictBytes,
  loadConLecheFixtureBytes,
  parseConLecheCaseSpec,
  resolveConLecheFixturesDir,
  verifyConLecheVerdict,
} from "../slices/con-leche/vectors.mjs";
import {
  openIlluminateBackend,
  parseIlluminateBackendSpec,
} from "../slices/illuminate/backends/index.mjs";
import {
  parseIlluminateCaseSpec,
  verifyIlluminateSvg,
} from "../slices/illuminate/vectors.mjs";
import { openPrettyMBackend, parsePrettyMBackendSpec } from "../slices/prettyM/backends/index.mjs";
import { assertPrettyMEmscriptenPathsSafe } from "../slices/prettyM/emscripten/build.mjs";
import {
  CANONICAL_VECTORS as PRETTY_M_CANONICAL_VECTORS,
  canonicalTraceBytes,
  countFormatNodes,
  makePrettyMBenchmarkRequest,
  normalizeTrace,
  normalizeVirTrace,
  parsePrettyMCaseSpec,
  verifyPrettyMTraceStructure,
} from "../slices/prettyM/vectors.mjs";

test("stats: summarizePairedComparison requires >=6 passes, sign-test p<=0.05, and 95% CI outside +-1%", () => {
  const fourPasses = summarizePairedComparison(
    [100e6, 102e6, 98e6, 101e6],
    [50e6, 51e6, 49e6, 50e6],
  );
  assert.equal(fourPasses.verdict, "inconclusive");

  const faster6 = summarizePairedComparison(
    [100e6, 102e6, 98e6, 101e6, 99e6, 103e6],
    [50e6, 51e6, 49e6, 50e6, 49.5e6, 51.5e6],
  );
  assert.equal(faster6.verdict, "faster");
  assert.equal(faster6.positivePasses, 6);
  assert.ok(faster6.sign_test_p <= 0.05);
  assert.ok(faster6.ci95_reduction_pct[0] > 48);
  assert.ok(faster6.speedupRatio > 1.95 && faster6.speedupRatio < 2.05);

  // 5/6 same sign has two-sided p = 0.21875 -> must remain inconclusive
  const fiveOfSix = summarizePairedComparison(
    [100e6, 100e6, 100e6, 100e6, 100e6, 100e6],
    [95e6, 95e6, 95e6, 95e6, 95e6, 101e6],
  );
  assert.equal(fiveOfSix.verdict, "inconclusive");
  assert.ok(twoSidedSignTestP(5, 1) > 0.2);

  // Alternating AB/BA values must not collapse to [5, 5] due to PRNG parity correlation
  const alternatingCI = bootstrapMedianCI95([0, 10, 0, 10, 0, 10]);
  assert.equal(alternatingCI.low, 0);
  assert.equal(alternatingCI.high, 10);

  // Exact +-1% changes across 6 passes must stay inconclusive (requires strictly outside +-1%)
  const exactPlusOnePct = summarizePairedComparison(
    [100e6, 100e6, 100e6, 100e6, 100e6, 100e6],
    [99e6, 99e6, 99e6, 99e6, 99e6, 99e6],
  );
  assert.equal(exactPlusOnePct.verdict, "inconclusive");
  const exactMinusOnePct = summarizePairedComparison(
    [100e6, 100e6, 100e6, 100e6, 100e6, 100e6],
    [101e6, 101e6, 101e6, 101e6, 101e6, 101e6],
  );
  assert.equal(exactMinusOnePct.verdict, "inconclusive");

  // Large-n sign test must not overflow or return NaN
  assert.equal(twoSidedSignTestP(512, 512), 1);
  const p520 = twoSidedSignTestP(520, 504);
  assert.ok(Number.isFinite(p520) && Math.abs(p520 - 0.63927) < 0.001, `unexpected p520=${p520}`);

  // Noisy near-zero difference must be inconclusive
  const noisy = summarizePairedComparison(
    [100e6, 100e6, 100e6, 100e6, 100e6, 100e6],
    [99e6, 101e6, 99.5e6, 100.5e6, 99.2e6, 100.8e6],
  );
  assert.equal(noisy.verdict, "inconclusive");
});

test("stats: fitScalingExponent distinguishes linear, quadratic, and low-R^2 warmup-skewed curves", () => {
  const linear = fitScalingExponent([
    { bytes: 1024, medianMs: 1.0 },
    { bytes: 4096, medianMs: 4.0 },
    { bytes: 16384, medianMs: 16.0 },
    { bytes: 65536, medianMs: 64.0 },
  ]);
  assert.equal(linear.exponent, 1);
  assert.equal(linear.rSquared, 1);
  assert.equal(linear.unreliableFit, false);
  assert.equal(linear.superlinearWarning, false);

  const quadratic = fitScalingExponent([
    { bytes: 1024, medianMs: 1.0 },
    { bytes: 4096, medianMs: 16.0 },
    { bytes: 16384, medianMs: 256.0 },
  ]);
  assert.equal(quadratic.exponent, 2);
  assert.equal(quadratic.unreliableFit, false);
  assert.equal(quadratic.superlinearWarning, true);

  // Warmup-inflated 1k point yields low R^2 -> exponent withheld and warning unknown (not false)
  const skewed = fitScalingExponent([
    { bytes: 1024, medianMs: 3.0 },
    { bytes: 4096, medianMs: 0.5 },
    { bytes: 16384, medianMs: 1.2 },
    { bytes: 65536, medianMs: 3.5 },
  ]);
  assert.equal(skewed.unreliableFit, true);
  assert.equal(skewed.exponent, null);
  assert.equal(skewed.superlinearWarning, "unknown");

  // Quadratic cost behind 1 ms fixed overhead (40 ms at 64 KiB) has R^2 < 0.85,
  // but tail slope between 16 KiB and 64 KiB is >= 1.75 -> must flag superlinearWarning
  const fixedPlusQuadratic = fitScalingExponent([
    { bytes: 1024, medianMs: 1.0 + 40 * (1 / 64) ** 2 },
    { bytes: 4096, medianMs: 1.0 + 40 * (4 / 64) ** 2 },
    { bytes: 16384, medianMs: 1.0 + 40 * (16 / 64) ** 2 },
    { bytes: 65536, medianMs: 1.0 + 40.0 },
  ]);
  assert.equal(fixedPlusQuadratic.unreliableFit, true);
  assert.equal(fixedPlusQuadratic.exponent, null);
  assert.ok(fixedPlusQuadratic.tailExponent >= 1.75);
  assert.equal(fixedPlusQuadratic.superlinearWarning, true);

  const summary = summarizeSamplesMs([10, 12, 11, 13, 14]);
  assert.equal(summary.medianMs, 12);
  assert.equal(throughputMiBps(1024 * 1024, 500), 2);
});

test("profile-cpu: weights samples by timeDeltas, resolves FIR sidecars, and rejects stale sidecars", async () => {
  const dir = await mkdtemp(join(tmpdir(), "hillclimb-sidecar-"));
  try {
    const sidecarPath = join(dir, "app.wasm.functions.json");
    await writeFile(
      sidecarPath,
      JSON.stringify({
        artifact: { sha256: "abc123", byteLength: 1024 },
        functions: [
          { wasmIndex: 42, name: "l_Zip_Native_Deflate_matchLoop", category: "wasm_lean_code" },
          { wasmIndex: 7, name: "fir_dec_once", category: "wasm_rc" },
        ],
      }),
    );
    await assert.rejects(
      () =>
        loadWasmFunctionSidecar(sidecarPath, {
          expectedWasmSha256: "deadbeef",
          expectedWasmBytes: 1024,
        }),
      /stale Wasm function sidecar/,
    );
    const sidecar = await loadWasmFunctionSidecar(sidecarPath, {
      expectedWasmSha256: "abc123",
      expectedWasmBytes: 1024,
    });
    const fakeProfile = {
      nodes: [
        { id: 1, callFrame: { functionName: "(root)", url: "" }, children: [2, 3, 5] },
        { id: 2, callFrame: { functionName: "wasm-function[42]", url: "wasm://wasm/001" }, children: [4] },
        { id: 3, callFrame: { functionName: "jsCaller", url: "file:///bench.mjs" }, children: [] },
        { id: 4, callFrame: { functionName: "wasm-function[7]", url: "wasm://wasm/001" }, children: [] },
        { id: 5, callFrame: { functionName: "post", url: "node:inspector" }, children: [] },
      ],
      samples: [5, 2, 4, 3],
      timeDeltas: [5000, 700, 200, 100],
    };
    const summary = summarizeV8CpuProfile(fakeProfile, { sidecar });
    assert.equal(summary.profilerHandshakeSamples, 1);
    assert.equal(summary.profilerHandshakeUs, 5000);
    assert.equal(summary.totalUs, 1000);
    assert.equal(summary.wasmSelfSamples, 2);
    assert.equal(summary.wasmSelfPct, 90);
    assert.equal(summary.quality, "low-wasm-self-sample-count");
    assert.equal(summary.topSelf[0].name, "l_Zip_Native_Deflate_matchLoop");
    assert.equal(summary.topSelf[0].pct, 70);
    assert.equal(summary.topSelf[1].name, "fir_dec_once");
    assert.equal(summary.topSelf[1].bucket, "wasm_rc");

    assert.throws(() =>
      summarizeV8CpuProfile({ nodes: [], samples: [1], timeDeltas: [] }),
    );
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
});

test("profile-native: parses perf report --stdio --no-children lines", () => {
  const sample = `
# Overhead  Command  Shared Object  Symbol
# ........  .......  .............  ......
    38.42%  leanZip  leanZipSlice   [.] l_Zip_Native_Deflate_findMatch
    14.10%  leanZip  leanZipSlice   [.] bytearray_uget_uint64_le
     6.50%  leanZip  libc.so.6      [.] memcpy
`;
  const frames = parsePerfReportStdio(sample);
  assert.equal(frames.length, 3);
  assert.equal(frames[0].name, "l_Zip_Native_Deflate_findMatch");
  assert.equal(frames[0].pct, 38.42);
  assert.equal(parsePerfSkillWeight("perf script, weight 154: unknown leaf frames 0.0%"), 154);
  assert.equal(parsePerfSkillWeight("perf script, weight 1,234: unknown leaf frames 0.0%"), 1234);
  assert.equal(parsePerfSkillWeight("perf script, weight 1: unknown leaf frames 0.0%"), 1);
  assert.equal(parsePerfSkillWeight("perf script, weight 1.5: invalid"), null);
});

test("lean-profile-interop: writes lean-profile-review-alpha without auto decision_status and preserves identityCheck", async () => {
  const dir = await mkdtemp(join(tmpdir(), "hillclimb-interop-"));
  try {
    const outDir = join(dir, "cmp-01");
    await writeCompareBundle(outDir, {
      createdAt: "2026-12-24T00:00:00.000Z",
      slice: "lean-zip",
      caseInfo: {
        id: "structured-16k@L6",
        bytes: 16384,
        level: 6,
        inputSha256: "aaaaaaaaaaaaaaaa",
        expectedOutputSha256: "bbbbbbbbbbbbbbbb",
      },
      schedule: { order: "AB/BA", passes: 6, warmup: 3, repeatsPerPass: 5 },
      host: { hostname: "test", platform: "linux-x64", nodeVersion: "v24.0.0" },
      baseline: {
        backend: "vir-fallback",
        label: "vir-fallback",
        kind: "vir-wasm32-wasip1",
        identitySha256: "b111111111111111",
      },
      candidate: {
        backend: "vir-client-native",
        label: "vir-client-native",
        kind: "vir-wasm32-wasip1",
        identitySha256: "c111111111111111",
      },
      identityCheck: {
        schema_version: "lean-vir.hillclimb-identity-check/v1",
        checked_post_run: true,
        drift_detected: false,
        all_outputs_validated: true,
        harness_error: null,
      },
      summary: {
        median_reduction_pct: 50,
        speedupRatio: 2,
        verdict: "faster",
        reason: "candidate beat baseline in 6/6 balanced passes",
      },
      runs: [
        {
          sequence: 1,
          phase: "measured",
          pass: 1,
          slot: "first",
          label: "baseline",
          backend: "vir-fallback",
          elapsed_ns: 2000,
          status: "ok",
          validated: true,
          output_sha256: "bbbbbbbbbbbbbbbb",
        },
        {
          sequence: 2,
          phase: "measured",
          pass: 1,
          slot: "second",
          label: "candidate",
          backend: "vir-client-native",
          elapsed_ns: 1000,
          status: "ok",
          validated: true,
          output_sha256: "bbbbbbbbbbbbbbbb",
        },
      ],
    });
    await assert.rejects(() => ensureFreshOutDir(outDir));
    const idCheck = JSON.parse(await readFile(join(outDir, "identity-check.json"), "utf8"));
    assert.equal(idCheck.checked_post_run, true);
    assert.equal(idCheck.drift_detected, false);

    const reviewManifest = JSON.parse(await readFile(join(outDir, "review-input.json"), "utf8"));
    assert.equal(reviewManifest.schema, "lean-profile-review-alpha");
    assert.equal(reviewManifest.comparisons[0].decision_status, undefined);

    const obsRows = (await readFile(join(outDir, "observations.jsonl"), "utf8"))
      .trim()
      .split("\n")
      .map((l) => JSON.parse(l));
    assert.equal(obsRows.length, 2);
    for (const row of obsRows) {
      assert.equal(typeof row.elapsed_ns, "number");
      assert.equal(row.wall_s, undefined);
      assert.equal(row.outcome, "completed");
      assert.equal(row.exit_status, 0);
      assert.equal(row.included, true);
      assert.equal(row.exclude_reason, "");
    }

    const ledger = join(dir, "ledger.jsonl");
    await appendExperimentLedger(ledger, {
      id: "exp-1",
      status: "measuring",
      hypothesis: "test",
      mechanism: null,
      representative_workload: {},
      baseline: {},
      candidate: {},
      inputs: [],
      measurement: {},
      endpoint: {},
      attribution: null,
      results: {},
      correctness: [],
      post_profile: null,
      remaining_hotspot: null,
      decision: "measured (faster)",
    });
    const lines = (await readFile(ledger, "utf8")).trim().split("\n");
    assert.equal(lines.length, 1);
    await assert.rejects(
      () =>
        appendExperimentLedger(ledger, {
          id: "exp-missing",
          status: "measuring",
          hypothesis: "test",
        }),
      /missing required field: mechanism/,
    );
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
});

test("lean-zip backends: parseBackendSpec supports single and VIR pair overrides, rejects missing paths", async () => {
  assert.deepEqual(parseBackendSpec("fir-native"), {
    kind: "fir-native",
    overridePath: null,
    overrideIrpkgPath: null,
    label: "fir-native",
  });
  const override = parseBackendSpec("vir-fallback:/tmp/custom.wasm");
  assert.equal(override.kind, "vir-fallback");
  assert.equal(override.overridePath, "/tmp/custom.wasm");
  assert.equal(override.overrideIrpkgPath, null);

  const virPair = parseBackendSpec("vir-client-native:/tmp/a.wasm,/tmp/a.irpkg");
  assert.equal(virPair.overridePath, "/tmp/a.wasm");
  assert.equal(virPair.overrideIrpkgPath, "/tmp/a.irpkg");

  assert.throws(() => parseBackendSpec("vir-client-native:/tmp/a.wasm,"));
  assert.throws(() => parseBackendSpec("unknown-backend"));

  // Missing path flags must fail instead of resolving "" to cwd
  await assert.rejects(() => openLeanZipBackend("fir-native", {}), /package directory is required/);
  await assert.rejects(() => openLeanZipBackend("emscripten", {}), /package directory is required/);
  await assert.rejects(() => openLeanZipBackend("native", {}), /missing binary path/);
});

test("profile-cpu: classifyFrame does not misclassify gcd symbols as v8_gc", () => {
  assert.equal(classifyFrame("(garbage collector)", ""), "v8_gc");
  assert.equal(classifyFrame("lean::gcd", "wasm://wasm/001"), "wasm_other");
  assert.equal(classifyFrame("lean_nat_gcd", "wasm://wasm/001"), "wasm_other");
  assert.equal(classifyFrame("l_Nat_gcd", "wasm://wasm/001"), "wasm_lean_code");
});

test("lean-zip backends: vir-fallback requires sibling native-extern-probe.irpkg", async () => {
  const dir = await mkdtemp(join(tmpdir(), "hillclimb-vir-probe-"));
  try {
    await mkdir(join(dir, "web/src"), { recursive: true });
    const wasmPath = join(dir, "vir-upstream.wasm");
    const irpkgPath = join(dir, "lean-zip-slice.irpkg");
    await writeFile(wasmPath, new Uint8Array([0, 97, 115, 109]));
    await writeFile(irpkgPath, new Uint8Array([1, 2, 3]));
    await writeFile(join(dir, "web/src/vir-runtime-node.js"), "export async function createVirRuntime() {}\n");

    await assert.rejects(
      () =>
        openLeanZipBackend("vir-fallback", {
          virRoot: dir,
          virWasm: wasmPath,
          virFallbackIrpkg: irpkgPath,
        }),
      /missing native-extern-probe\.irpkg/,
    );
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
});

test("cli parsing: splitBackendSpecList preserves paired VIR overrides and parseCaseSpec accepts B suffix", () => {
  assert.deepEqual(
    splitBackendSpecList("vir-fallback:/tmp/a.wasm,/tmp/a.irpkg,native"),
    ["vir-fallback:/tmp/a.wasm,/tmp/a.irpkg", "native"],
  );
  assert.deepEqual(
    splitBackendSpecList("native,vir-client-native:/tmp/c.wasm,/tmp/c.irpkg,fir-native"),
    ["native", "vir-client-native:/tmp/c.wasm,/tmp/c.irpkg", "fir-native"],
  );
  assert.deepEqual(parseCaseSpec("structured-256B@L1"), {
    id: "structured-256B@L1",
    kind: "structured",
    bytes: 256,
    size: 256,
    level: 1,
  });
});

test("emscripten/build: assertBuildPathsSafe rejects sources or project-dir nested under staging or out", async () => {
  const dir = await mkdtemp(join(tmpdir(), "hillclimb-emcc-guard-"));
  try {
    const outDir = join(dir, "out");
    const staging = join(outDir, "staging");
    const leanZipUnderStaging = join(staging, "lean-zip");
    const zipCommon = join(dir, "zip-common");
    const projectDir = join(dir, "proj");
    await mkdir(leanZipUnderStaging, { recursive: true });
    await mkdir(zipCommon, { recursive: true });

    await assert.rejects(
      () =>
        assertBuildPathsSafe({
          outDir,
          projectDir,
          stagingRoot: staging,
          leanZipRoot: leanZipUnderStaging,
          zipCommonRoot: zipCommon,
        }),
      /must not contain lean-zip/,
    );

    const leanZip = join(dir, "lean-zip");
    await mkdir(leanZip, { recursive: true });
    await assert.rejects(
      () =>
        assertBuildPathsSafe({
          outDir,
          projectDir: join(staging, "proj"),
          stagingRoot: staging,
          leanZipRoot: leanZip,
          zipCommonRoot: zipCommon,
        }),
      /must not contain --project-dir/,
    );

    // Clean disjoint layout succeeds
    await assertBuildPathsSafe({
      outDir,
      projectDir: join(outDir, "project"),
      stagingRoot: join(outDir, ".staging-owned"),
      leanZipRoot: leanZip,
      zipCommonRoot: zipCommon,
    });
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
});

test("emscripten/adapter: rejects manifest byteLength or sha256 mismatch before loading", async () => {
  const dir = await mkdtemp(join(tmpdir(), "hillclimb-emcc-manifest-"));
  try {
    await writeFile(join(dir, "lean-zip-emscripten.wasm"), new Uint8Array([0, 97, 115, 109]));
    await writeFile(join(dir, "lean-zip-emscripten.mjs"), "export default async () => ({});\n");
    await writeFile(
      join(dir, "lean-zip-emscripten.manifest.json"),
      JSON.stringify({
        artifacts: {
          wasm: { file: "lean-zip-emscripten.wasm", byteLength: 999, sha256: "0000" },
          module: { file: "lean-zip-emscripten.mjs", byteLength: 33 },
        },
      }),
    );
    await assert.rejects(
      () => loadEmscriptenLeanZipPackage(dir),
      /Emscripten manifest mismatch for wasm/,
    );
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
});

test("lean-profile-interop: buildSweepReviewManifest omits comparisons, guards reserved IDs, and handles warmup/zero-ns", () => {
  assert.equal(safeDatasetId("datasets"), "d-datasets");
  assert.equal(safeDatasetId("frame-1"), "d-frame-1");
  assert.equal(safeDatasetId("group-a"), "d-group-a");

  const { manifest, files } = buildSweepReviewManifest({
    slice: "lean-zip",
    kind: "structured",
    sizes: [1024],
    levels: [6],
    warmup: 1,
    repeats: 3,
    crossBackendParityChecked: false,
    host: { hostname: "test", platform: "linux-x64", nodeVersion: "v24.0.0" },
    backends: [{ label: "emscripten" }],
    measurements: [
      {
        backend: "emscripten",
        caseId: "structured-1k@L6",
        inputBytes: 1024,
        inputSha256: "aaaaaaaaaaaaaaaa",
        level: 6,
        outputSha256: "bbbbbbbbbbbbbbbb",
        inflateVerified: true,
        parityPassed: null,
        verificationMode: "inflate-only",
        allRepeatsValidated: false,
        samplesNs: [100, 110, 105],
      },
    ],
  });
  assert.deepEqual(manifest.comparisons, []);
  assert.match(manifest.summary, /inflate-only/i);
  assert.doesNotMatch(manifest.summary, /Parity-gated/i);
  assert.match(manifest.datasets[0].command, /--levels 6/);
  const rows = [...files.values()][0]
    .trim()
    .split("\n")
    .map((l) => JSON.parse(l));
  assert.equal(rows.length, 3);
  assert.equal(rows[0].validated, false);
  assert.equal(rows[0].included, false);
  assert.equal(rows[0].exclude_reason, "unvalidated_repeat");
  assert.equal(rows[1].validated, false);
  assert.equal(rows[1].included, false);
  assert.equal(rows[2].validated, true);
  assert.equal(rows[2].included, true);
  assert.equal(rows[2].validation_scope, "last-repeat-only");
  assert.equal(rows[2].verification_mode, "inflate-only");

  // Warmup rows must not be included and must keep empty exclude_reason;
  // measured 0-ns rows must be excluded with non_positive_duration;
  // multi-repeat last-repeat-only rows must preserve scope and be excluded.
  const cmp = buildCompareReviewManifest({
    slice: "lean-zip",
    caseInfo: {
      id: "structured-1k@L6",
      bytes: 1024,
      level: 6,
      inputSha256: "aaaaaaaaaaaaaaaa",
      expectedOutputSha256: "bbbbbbbbbbbbbbbb",
    },
    schedule: { order: "AB/BA", passes: 6, warmup: 1, repeatsPerPass: 3 },
    host: { hostname: "test", platform: "linux-x64", nodeVersion: "v24.0.0" },
    baseline: { backend: "native", label: "native", kind: "native", identitySha256: "1111111111111111" },
    candidate: { backend: "fir-native", label: "fir-native", kind: "fir", identitySha256: "2222222222222222" },
    summary: { median_reduction_pct: 50, speedupRatio: 2, verdict: "faster", reason: "ok" },
    runs: [
      { sequence: 1, phase: "warmup", pass: 1, slot: "first", label: "baseline", backend: "native", elapsed_ns: 1000, status: "ok", validated: true, output_sha256: "bbbb" },
      { sequence: 2, phase: "measured", pass: 1, slot: "second", label: "candidate", backend: "fir-native", elapsed_ns: 0, status: "ok", validated: true, output_sha256: "bbbb" },
      { sequence: 3, phase: "measured", pass: 2, slot: "first", label: "baseline", backend: "native", elapsed_ns: 1500, repeats: 3, status: "ok", validated: true, all_repeats_validated: false, validation_scope: "last-repeat-only", output_sha256: "bbbb" },
    ],
  });
  assert.equal(cmp.observations[0].included, false);
  assert.equal(cmp.observations[0].exclude_reason, "");
  assert.equal(cmp.observations[1].included, false);
  assert.equal(cmp.observations[1].exclude_reason, "non_positive_duration");
  assert.equal(cmp.observations[2].validated, false);
  assert.equal(cmp.observations[2].included, false);
  assert.equal(cmp.observations[2].validation_scope, "last-repeat-only");
  assert.equal(cmp.observations[2].exclude_reason, "unvalidated_repeat_aggregate");
});

test("prettyM slice: parametric generator, case specs, backend specs, and path guard", async () => {
  for (const kind of ["nested", "fill", "deep"]) {
    const req = makePrettyMBenchmarkRequest(kind, 32, 80);
    assert.equal(req.width, 80);
    assert.ok(countFormatNodes(req.format) > 32);
  }
  const parsedParam = parsePrettyMCaseSpec("nested-128@W40");
  assert.equal(parsedParam.kind, "nested");
  assert.equal(parsedParam.size, 128);
  assert.equal(parsedParam.width, 40);
  assert.throws(() => parsePrettyMCaseSpec("deep-2048@W80"), /exceeds safe limit/);

  const prettySweep = buildSweepReviewManifest({
    slice: "prettyM",
    sizeUnit: "nodes",
    scaleUnit: "leaves",
    singleBackendVerificationLabel: "structure-only-unvalidated",
    kind: "nested",
    sizes: [32],
    widths: [41],
    warmup: 1,
    repeats: 1,
    crossBackendParityChecked: false,
    host: { hostname: "test", platform: "linux-x64", nodeVersion: "v24.0.0" },
    backends: [{ label: "native" }],
    measurements: [
      {
        backend: "native",
        caseId: "nested-32@W41",
        inputSize: 32,
        nodeCount: 218,
        requestBytes: 7042,
        inputBytes: 7042,
        inputSha256: "aaaaaaaaaaaaaaaa",
        width: 41,
        outputSha256: "bbbbbbbbbbbbbbbb",
        selfVerified: false,
        structureChecked: true,
        semanticOracleChecked: false,
        parityPassed: null,
        verificationMode: "structure-only-unvalidated",
        allRepeatsValidated: true,
        samplesNs: [40000],
      },
    ],
  });
  assert.match(prettySweep.manifest.summary, /across sizes \[32\] leaves/);
  assert.match(prettySweep.manifest.summary, /structure-only-unvalidated/);
  assert.match(prettySweep.manifest.datasets[0].command, /--widths 41/);
  const prettyObs = JSON.parse([...prettySweep.files.values()][0].trim());
  assert.equal(prettyObs.workload_scale, 32);
  assert.equal(prettyObs.input_nodes, 218);
  assert.equal(prettyObs.input_bytes, 7042);
  assert.equal(prettyObs.validated, false);
  assert.equal(prettyObs.included, false);
  assert.equal(prettyObs.exclude_reason, "no_semantic_oracle");
  assert.equal(prettyObs.output_sha256, null);

  const parsedCanonical = parsePrettyMCaseSpec("styled-unicode-coverage");
  assert.equal(parsedCanonical.kind, "canonical");
  assert.ok(parsedCanonical.expectedTrace);
  verifyPrettyMTraceStructure(parsedCanonical.expectedTrace, "canonical");
  assert.ok(canonicalTraceBytes(PRETTY_M_CANONICAL_VECTORS[0].expectedTrace).byteLength > 20);

  assert.deepEqual(
    splitBackendSpecList("vir:/tmp/a.wasm,/tmp/a.irpkg,fir-native"),
    ["vir:/tmp/a.wasm,/tmp/a.irpkg", "fir-native"],
  );
  assert.equal(parsePrettyMBackendSpec("vir:/tmp/a.wasm,/tmp/a.irpkg").overrideIrpkgPath, "/tmp/a.irpkg");
  assert.throws(() => parsePrettyMBackendSpec("vir-fallback"), /unknown prettyM backend/);
  await assert.rejects(() => openPrettyMBackend("fir-native", {}), /package directory is required/);
  await assert.rejects(() => openPrettyMBackend("emscripten", {}), /package directory is required/);

  const dir = await mkdtemp(join(tmpdir(), "hillclimb-prettym-guard-"));
  try {
    const firRoot = join(dir, "fir");
    await mkdir(join(firRoot, "integration/lcnf-c-wasm"), { recursive: true });
    await mkdir(join(firRoot, "docs"), { recursive: true });
    await assert.rejects(
      () =>
        assertPrettyMEmscriptenPathsSafe({
          outDir: join(firRoot, "integration/lcnf-c-wasm/out"),
          firRoot,
        }),
      /must not equal or reside inside/,
    );
    await assert.rejects(
      () =>
        assertPrettyMEmscriptenPathsSafe({
          outDir: join(firRoot, "docs/out"),
          firRoot,
        }),
      /must not equal or reside inside/,
    );
    await assert.rejects(
      () =>
        assertPrettyMEmscriptenPathsSafe({
          outDir: join(dir, "deps/sub"),
          firRoot,
          depsRoot: join(dir, "deps"),
        }),
      /must not equal or reside inside/,
    );
    await assert.rejects(
      () => assertPrettyMEmscriptenPathsSafe({ outDir: dir, firRoot }),
      /must not contain --fir-root/,
    );
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
});

test("prettyM trace carrier validation: rejects null/boolean/numeric/invalid-decimal mutations before coercion", () => {
  const original = structuredClone(PRETTY_M_CANONICAL_VECTORS[0].expectedTrace);
  const nullBoolMutant = structuredClone(original);
  nullBoolMutant.events[2] = { kind: null, text: "α", value: false };
  assert.throws(() => verifyPrettyMTraceStructure(nullBoolMutant, "mutant"), /invalid event\.kind carrier/);
  assert.throws(() => canonicalTraceBytes(nullBoolMutant), /invalid event\.kind carrier/);

  const boolValueMutant = structuredClone(original);
  boolValueMutant.events[2] = { kind: 0, text: "α", value: false };
  assert.throws(() => verifyPrettyMTraceStructure(boolValueMutant, "bool-val"), /invalid event\.value carrier/);

  const numericTextMutant = structuredClone(original);
  numericTextMutant.events[2] = { kind: 0, text: 42, value: "0" };
  assert.throws(() => normalizeTrace(numericTextMutant), /event\.text must be a string/);

  const badDecimalMutant = structuredClone(original);
  badDecimalMutant.events[1] = { kind: 2, text: "", value: "07" };
  assert.throws(() => normalizeTrace(badDecimalMutant), /canonical Nat decimal/);

  const unsafeNumMutant = structuredClone(original);
  unsafeNumMutant.events[1] = { kind: 2, text: "", value: Number.MAX_SAFE_INTEGER + 1 };
  assert.throws(() => normalizeTrace(unsafeNumMutant), /safe non-negative integer/);

  const badVirRaw = {
    text: "α",
    eventsRev: [{ kind: null, text: "α", value: false }],
  };
  assert.throws(() => normalizeVirTrace(badVirRaw), /invalid event\.kind carrier/);

  // Valid large Nat (> 2^64) accepted in both canonical string and BigInt carriers
  const bigNatStr = "340282366920938463463374607431768211455";
  const bigStrTrace = normalizeTrace({
    text: "ok",
    events: [{ kind: 2, text: "", value: bigNatStr }],
  });
  assert.equal(bigStrTrace.events[0].value, bigNatStr);
  const bigIntVir = normalizeVirTrace({
    text: "ok",
    eventsRev: [{ kind: 2n, text: "", value: BigInt(bigNatStr) }],
  });
  assert.equal(bigIntVir.events[0].value, bigNatStr);
});

test("lean-profile-interop: identity drift invalidates all compare and sweep observations and summaries", () => {
  const driftedCompare = buildCompareReviewManifest({
    slice: "prettyM",
    caseInfo: {
      id: "nested-32@W80",
      size: 32,
      nodeCount: 218,
      requestBytes: 7042,
      width: 80,
      inputSha256: "aaaaaaaaaaaaaaaa",
      expectedOutputSha256: "bbbbbbbbbbbbbbbb",
    },
    schedule: { order: "AB/BA", passes: 6, warmup: 2, repeatsPerPass: 3 },
    host: { hostname: "test", platform: "linux-x64", nodeVersion: "v24.0.0" },
    baseline: { backend: "fir-native", label: "fir-native", kind: "fir", identitySha256: "1111111111111111" },
    candidate: { backend: "emscripten", label: "emscripten", kind: "emcc", identitySha256: "2222222222222222" },
    identityCheck: {
      checked_post_run: true,
      drift_detected: true,
      harness_error: "artifact identity drifted during comparison",
    },
    summary: { median_reduction_pct: 48, speedupRatio: 1.9, verdict: "inconclusive", reason: "drift" },
    runs: [
      { sequence: 1, phase: "measured", pass: 1, slot: "first", label: "baseline", backend: "fir-native", elapsed_ns: 2000, repeats: 3, all_repeats_validated: true, status: "ok", validated: true, output_sha256: "bbbb" },
      { sequence: 2, phase: "measured", pass: 1, slot: "second", label: "candidate", backend: "emscripten", elapsed_ns: 1000, repeats: 3, all_repeats_validated: true, status: "ok", validated: true, output_sha256: "bbbb" },
    ],
  });
  assert.equal(evaluateRunEligibility({ identityCheck: { drift_detected: true } }).invalidated, true);
  assert.match(driftedCompare.manifest.summary, /^INVALIDATED \(artifact_identity_drift\)/);
  assert.doesNotMatch(driftedCompare.manifest.comparisons[0].note, /^All measured passes verified/);
  for (const obs of driftedCompare.observations) {
    assert.equal(obs.validated, true);
    assert.equal(obs.included, false);
    assert.equal(obs.exclude_reason, "artifact_identity_drift");
  }

  const driftedSweep = buildSweepReviewManifest({
    slice: "prettyM",
    sizeUnit: "nodes",
    scaleUnit: "leaves",
    kind: "nested",
    sizes: [32],
    widths: [80],
    warmup: 1,
    repeats: 2,
    crossBackendParityChecked: true,
    host: { hostname: "test", platform: "linux-x64", nodeVersion: "v24.0.0" },
    backends: [{ label: "native" }, { label: "fir-native" }],
    identityCheck: {
      checked_post_run: true,
      drift_detected: true,
      harness_error: "artifact identity drifted during sweep",
    },
    measurements: [
      {
        backend: "native",
        caseId: "nested-32@W80",
        inputSize: 32,
        nodeCount: 218,
        requestBytes: 7042,
        inputSha256: "aaaaaaaaaaaaaaaa",
        width: 80,
        outputSha256: "bbbbbbbbbbbbbbbb",
        parityPassed: true,
        verificationMode: "cross-backend-exact",
        allRepeatsValidated: true,
        samplesNs: [40000, 41000],
      },
    ],
  });
  assert.match(driftedSweep.manifest.summary, /^INVALIDATED \(artifact_identity_drift\)/);
  const sweepObs = [...driftedSweep.files.values()][0]
    .trim()
    .split("\n")
    .map((l) => JSON.parse(l));
  for (const obs of sweepObs) {
    assert.equal(obs.validated, true);
    assert.equal(obs.included, false);
    assert.equal(obs.exclude_reason, "artifact_identity_drift");
  }
});

test("hillclimb RAII: withHandles disposes all handles in reverse order without masking primary errors", async () => {
  const disposed = [];
  await assert.rejects(
    () =>
      withHandles(
        ["a", "b", "c"],
        async (name) => {
          if (name === "c") throw new Error("open-c-failed");
          return {
            name,
            async dispose() {
              disposed.push(name);
            },
          };
        },
        async () => {},
      ),
    /open-c-failed/,
  );
  assert.deepEqual(disposed, ["b", "a"]);

  const disposed2 = [];
  await assert.rejects(
    () =>
      withHandles(
        ["x", "y"],
        async (name) => ({
          name,
          async dispose() {
            disposed2.push(name);
            if (name === "y") throw new Error("dispose-y-failed");
          },
        }),
        async () => {
          throw new Error("primary-body-error");
        },
      ),
    /primary-body-error/,
  );
  assert.deepEqual(disposed2, ["y", "x"]);

  // Throwing null or undefined must reject (not fulfill) and still dispose handles
  for (const falsyThrow of [null, undefined]) {
    const disposedFalsy = [];
    let caught = Symbol("not-caught");
    try {
      await withHandles(
        ["first", "second"],
        async (name) => ({
          name,
          async dispose() {
            disposedFalsy.push(name);
          },
        }),
        async () => {
          throw falsyThrow;
        },
      );
    } catch (err) {
      caught = err;
    }
    assert.equal(caught, falsyThrow);
    assert.deepEqual(disposedFalsy, ["second", "first"]);
  }
});

test("lean-profile-interop: sweep baseline reference aligns with native override anchor", () => {
  const { manifest } = buildSweepReviewManifest({
    slice: "prettyM",
    sizeUnit: "nodes",
    scaleUnit: "leaves",
    kind: "nested",
    sizes: [32],
    widths: [80],
    warmup: 1,
    repeats: 1,
    crossBackendParityChecked: true,
    nativeAnchorLabel: "native:/tmp/custom-pretty",
    host: { hostname: "test", platform: "linux-x64", nodeVersion: "v24.0.0" },
    backends: [{ label: "emscripten" }, { label: "native:/tmp/custom-pretty" }],
    measurements: [
      {
        backend: "emscripten",
        caseId: "nested-32@W80",
        inputSize: 32,
        nodeCount: 218,
        requestBytes: 7042,
        inputSha256: "aaaaaaaaaaaaaaaa",
        width: 80,
        outputSha256: "bbbbbbbbbbbbbbbb",
        parityPassed: true,
        verificationMode: "cross-backend-exact",
        allRepeatsValidated: true,
        samplesNs: [80000],
      },
      {
        backend: "native:/tmp/custom-pretty",
        caseId: "nested-32@W80",
        inputSize: 32,
        nodeCount: 218,
        requestBytes: 7042,
        inputSha256: "aaaaaaaaaaaaaaaa",
        width: 80,
        outputSha256: "bbbbbbbbbbbbbbbb",
        parityPassed: true,
        verificationMode: "cross-backend-exact",
        allRepeatsValidated: true,
        samplesNs: [40000],
      },
    ],
  });
  assert.equal(manifest.baselines[0].configuration, "native:/tmp/custom-pretty");
});

test("hillclimb compare: requires distinct implementation or oracle for prettyM semantic validation", async () => {
  const realDriver = getSliceDriver("prettyM");
  const syntheticTrace = { text: "ok", events: [{ kind: 0, text: "ok", value: "0" }] };
  const syntheticBytes = canonicalTraceBytes(syntheticTrace, {
    allowBigInt: false,
    allowNumber: false,
    allowString: true,
  });
  const canonicalVec = PRETTY_M_CANONICAL_VECTORS.find((v) => v.name === "styled-unicode-coverage");
  assert.ok(canonicalVec);
  const canonicalBytes = canonicalTraceBytes(canonicalVec.expectedTrace, {
    allowBigInt: false,
    allowNumber: false,
    allowString: true,
  });

  function makeStubDriver(fingerprintsBySpec, nsBySpec) {
    return {
      ...realDriver,
      async openBackend(spec) {
        const fp = fingerprintsBySpec[spec];
        const sampleNs = nsBySpec[spec] ?? 100000;
        return {
          id: spec.split(":")[0],
          label: spec,
          identity: {
            backend: spec.split(":")[0],
            label: spec,
            kind: "stub",
            executionFingerprint: fp,
            identitySha256: `id-${spec}`,
            timingBoundary: "stub steady call",
          },
          async runSteadyCase(c, { repeats }) {
            const isCanonical = c.id === "styled-unicode-coverage";
            const trace = isCanonical ? canonicalVec.expectedTrace : syntheticTrace;
            const bytes = isCanonical ? canonicalBytes : syntheticBytes;
            return {
              trace,
              bytes,
              samplesNs: Array.from({ length: repeats }, () => sampleNs),
              allRepeatsValidated: true,
            };
          },
          async verifyIdentity() {
            return { drifted: false };
          },
          async dispose() {},
        };
      },
    };
  }

  assert.equal(
    countDistinctImplementations([
      { identity: { executionFingerprint: "fp-same", identitySha256: "id-a" } },
      { identity: { executionFingerprint: "fp-same", identitySha256: "id-b" } },
    ]),
    1,
  );
  assert.equal(
    countDistinctImplementations([
      { identity: { executionFingerprint: "fp-a", identitySha256: "id-a" } },
      { identity: { executionFingerprint: "fp-b", identitySha256: "id-b" } },
    ]),
    2,
  );

  const dir = await mkdtemp(join(tmpdir(), "hillclimb-compare-oracle-"));
  try {
    // 1. Negative control: aliased same-build labels on generated case without oracle
    const negOut = join(dir, "neg-alias-generated");
    const negLedger = join(dir, "neg-ledger.jsonl");
    const negDriver = makeStubDriver(
      { emscripten: "fp-emcc-same", "emscripten:/same/pkg": "fp-emcc-same" },
      { emscripten: 200000, "emscripten:/same/pkg": 100000 },
    );
    await runCompare(
      {
        slice: "prettyM",
        outDir: negOut,
        baseline: "emscripten",
        candidate: "emscripten:/same/pkg",
        caseSpec: "nested-64@W80",
        passes: 6,
        warmup: 1,
        repeats: 2,
        ledgerPath: negLedger,
        expId: "exp-neg",
        hypothesis: "noise check",
      },
      { driverOverride: negDriver },
    );
    const negCmp = JSON.parse(await readFile(join(negOut, "compare.json"), "utf8"));
    const negId = JSON.parse(await readFile(join(negOut, "identity-check.json"), "utf8"));
    const negReview = JSON.parse(await readFile(join(negOut, "review-input.json"), "utf8"));
    const negObs = (await readFile(join(negOut, "observations.jsonl"), "utf8"))
      .trim()
      .split("\n")
      .map((l) => JSON.parse(l));
    const negLedgerRow = JSON.parse((await readFile(negLedger, "utf8")).trim());

    assert.equal(negCmp.distinctImplementations, 1);
    assert.equal(negCmp.semanticOracleChecked, false);
    assert.equal(negCmp.verificationMode, "structure-only-unvalidated");
    assert.equal(negId.all_outputs_validated, false);
    assert.equal(negCmp.summary.verdict, "inconclusive");
    assert.match(negCmp.summary.reason, /no semantic oracle/);
    assert.equal(negObs.length, 12);
    for (const o of negObs) {
      assert.ok(o.elapsed_ns > 0);
      assert.equal(o.validated, false);
      assert.equal(o.included, false);
      assert.equal(o.exclude_reason, "no_semantic_oracle");
      assert.equal(o.output_sha256, null);
    }
    assert.match(negReview.summary, /^UNVALIDATED \(no_semantic_oracle\)/);
    assert.match(negReview.comparisons[0].decision, /no_semantic_oracle/);
    assert.equal(negLedgerRow.status, "inconclusive");
    assert.equal(negLedgerRow.correctness[0].outcome, "unvalidated_no_semantic_oracle");

    // 2. Positive control: same-build canonical case (golden expectedTrace)
    const canonOut = join(dir, "pos-same-canonical");
    await runCompare(
      {
        slice: "prettyM",
        outDir: canonOut,
        baseline: "emscripten",
        candidate: "emscripten:/same/pkg",
        caseSpec: "styled-unicode-coverage",
        passes: 2,
        warmup: 1,
        repeats: 2,
      },
      { driverOverride: negDriver },
    );
    const canonCmp = JSON.parse(await readFile(join(canonOut, "compare.json"), "utf8"));
    const canonObs = (await readFile(join(canonOut, "observations.jsonl"), "utf8"))
      .trim()
      .split("\n")
      .map((l) => JSON.parse(l));
    assert.equal(canonCmp.distinctImplementations, 1);
    assert.equal(canonCmp.semanticOracleChecked, true);
    assert.equal(canonCmp.verificationMode, "golden-oracle");
    assert.equal(canonCmp.identityCheck.all_outputs_validated, true);
    assert.equal(canonObs.length, 4);
    for (const o of canonObs) {
      assert.equal(o.validated, true);
      assert.equal(o.included, true);
      assert.equal(o.exclude_reason, "");
    }

    // 3. Positive control: distinct implementations (FIR vs Emscripten) on generated case
    const distOut = join(dir, "pos-distinct-generated");
    const distLedger = join(dir, "dist-ledger.jsonl");
    const distDriver = makeStubDriver(
      { "fir-native": "fp-fir", emscripten: "fp-emcc" },
      { "fir-native": 200000, emscripten: 100000 },
    );
    await runCompare(
      {
        slice: "prettyM",
        outDir: distOut,
        baseline: "fir-native",
        candidate: "emscripten",
        caseSpec: "nested-64@W80",
        passes: 6,
        warmup: 1,
        repeats: 2,
        ledgerPath: distLedger,
        expId: "exp-dist",
        hypothesis: "distinct backend compare",
      },
      { driverOverride: distDriver },
    );
    const distCmp = JSON.parse(await readFile(join(distOut, "compare.json"), "utf8"));
    const distObs = (await readFile(join(distOut, "observations.jsonl"), "utf8"))
      .trim()
      .split("\n")
      .map((l) => JSON.parse(l));
    const distLedgerRow = JSON.parse((await readFile(distLedger, "utf8")).trim());
    assert.equal(distCmp.distinctImplementations, 2);
    assert.equal(distCmp.semanticOracleChecked, true);
    assert.equal(distCmp.verificationMode, "cross-backend-exact");
    assert.equal(distCmp.identityCheck.all_outputs_validated, true);
    assert.equal(distCmp.summary.verdict, "faster");
    assert.equal(distObs.length, 12);
    for (const o of distObs) {
      assert.equal(o.validated, true);
      assert.equal(o.included, true);
      assert.equal(o.exclude_reason, "");
    }
    assert.equal(distLedgerRow.correctness[0].outcome, "passed");

    // 4. Positive control: same-build generated case with explicit --expected-sha256 oracle
    const shaOut = join(dir, "pos-same-expected-sha");
    const expectedSha = negCmp.caseInfo.expectedOutputSha256;
    await runCompare(
      {
        slice: "prettyM",
        outDir: shaOut,
        baseline: "emscripten",
        candidate: "emscripten:/same/pkg",
        caseSpec: "nested-64@W80",
        passes: 2,
        warmup: 1,
        repeats: 2,
        expectedSha256: expectedSha,
      },
      { driverOverride: negDriver },
    );
    const shaCmp = JSON.parse(await readFile(join(shaOut, "compare.json"), "utf8"));
    const shaObs = (await readFile(join(shaOut, "observations.jsonl"), "utf8"))
      .trim()
      .split("\n")
      .map((l) => JSON.parse(l));
    assert.equal(shaCmp.semanticOracleChecked, true);
    assert.equal(shaCmp.verificationMode, "expected-sha256-oracle");
    assert.equal(shaCmp.identityCheck.all_outputs_validated, true);
    assert.equal(shaObs.length, 4);
    for (const o of shaObs) {
      assert.equal(o.validated, true);
      assert.equal(o.included, true);
      assert.equal(o.exclude_reason, "");
    }

    // 5. Phase-split execute compare propagates timingPhase and phaseBreakdown
    const execOut = join(dir, "pos-execute-phase");
    const execDriver = {
      ...realDriver,
      async openBackend(spec, opts) {
        assert.equal(opts.timingPhase, "execute");
        const isCand = spec === "emscripten";
        return {
          id: spec,
          label: spec,
          identity: {
            backend: spec,
            label: spec,
            kind: "stub",
            timingPhase: opts.timingPhase,
            executionFingerprint: isCand ? "fp-emcc" : "fp-fir",
            identitySha256: `id-${spec}-exec`,
            timingBoundary: `${spec} execute-only`,
          },
          async runSteadyCase(_c, { repeats }) {
            return {
              trace: syntheticTrace,
              bytes: syntheticBytes,
              samplesNs: Array.from({ length: repeats }, () => (isCand ? 50000 : 100000)),
              phaseTimings: {
                marshalMs: isCand ? 2.0 : 3.0,
                executeMs: isCand ? 0.05 : 0.1,
                decodeMs: isCand ? 0.5 : 1.0,
                totalMs: isCand ? 2.55 : 4.1,
              },
              allRepeatsValidated: true,
            };
          },
          async verifyIdentity() {
            return { drifted: false };
          },
          async dispose() {},
        };
      },
    };
    await runCompare(
      {
        slice: "prettyM",
        timingPhase: "execute",
        outDir: execOut,
        baseline: "fir-native",
        candidate: "emscripten",
        caseSpec: "nested-64@W80",
        passes: 2,
        warmup: 1,
        repeats: 2,
      },
      { driverOverride: execDriver },
    );
    const execCmp = JSON.parse(await readFile(join(execOut, "compare.json"), "utf8"));
    const execReview = JSON.parse(await readFile(join(execOut, "review-input.json"), "utf8"));
    assert.equal(execCmp.timingPhase, "execute");
    assert.equal(execCmp.identityCheck.timing_phase, "execute");
    assert.equal(execCmp.phaseBreakdown.baseline.executeMs, 0.1);
    assert.equal(execCmp.phaseBreakdown.candidate.executeMs, 0.05);
    assert.match(execReview.datasets[0].cohort, /timing_phase=execute/);
    assert.match(execReview.datasets[0].command, /--timing-phase execute/);
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
});

test("cli parsing and backend-common: --timing-phase validation, clock precision, and phase summaries", () => {
  const prettyExec = parseCli([
    "sweep",
    "--slice",
    "prettyM",
    "--timing-phase",
    "execute",
    "--backends",
    "native,vir",
    "--out",
    "/tmp/out",
  ]);
  assert.equal(prettyExec.timingPhase, "execute");

  const leanZipExec = parseCli([
    "sweep",
    "--slice",
    "lean-zip",
    "--timing-phase",
    "execute",
    "--backends",
    "native",
    "--out",
    "/tmp/out",
  ]);
  assert.equal(leanZipExec.timingPhase, "execute");
  assert.throws(
    () =>
      parseCli([
        "check-env",
        "--slice",
        "prettyM",
        "--timing-phase",
        "execute",
      ]),
    /--timing-phase execute is not valid for check-env/,
  );
  assert.throws(
    () => parseCli(["compare", "--slice", "prettyM", "--plots", "--out", "/tmp/out"]),
    /--plots requires --render-review/,
  );
  assert.throws(
    () => parseCli(["run", "--slice", "prettyM", "--backend", "vir", "--render-review"]),
    /--render-review is only valid for compare and sweep/,
  );
  for (const flag of ["--artifacts-dir", "--fir-root", "--profile-skill-dir"]) {
    assert.throws(
      () => parseCli(["check-env", flag, ""]),
      new RegExp(`${flag} requires a non-empty path`),
    );
  }
  assert.throws(
    () =>
      parseCli([
        "profile",
        "--slice",
        "prettyM",
        "--timing-phase",
        "execute",
        "--backend",
        "vir",
        "--out",
        "/tmp/out",
      ]),
    /--timing-phase execute is not valid for profile/,
  );
  assert.throws(
    () =>
      parseCli([
        "parity",
        "--slice",
        "prettyM",
        "--timing-phase",
        "execute",
        "--backends",
        "native,vir",
        "--out",
        "/tmp/out",
      ]),
    /--timing-phase execute is not valid for parity/,
  );
  assert.throws(
    () =>
      parseCli([
        "sweep",
        "--slice",
        "illuminate",
        "--levels",
        "6",
        "--backends",
        "native",
        "--out",
        "/tmp/out",
      ]),
    /--levels\/--level is only valid for --slice lean-zip/,
  );
  assert.throws(
    () =>
      parseCli([
        "sweep",
        "--slice",
        "illuminate",
        "--widths",
        "80",
        "--backends",
        "native",
        "--out",
        "/tmp/out",
      ]),
    /--widths\/--width is only valid for --slice prettyM/,
  );
  const illumCli = parseCli([
    "sweep",
    "--slice",
    "illuminate",
    "--timing-phase",
    "execute",
    "--kind",
    "ring",
    "--sizes",
    "16,64",
    "--fir-runtime",
    "/tmp/fir-wasm-runtime.mjs",
    "--backends",
    "native,vir",
    "--out",
    "/tmp/out",
  ]);
  assert.equal(illumCli.timingPhase, "execute");
  assert.equal(illumCli.kind, "ring");
  assert.equal(illumCli.firRuntime, "/tmp/fir-wasm-runtime.mjs");
  assert.throws(
    () => parseCli(["run", "--slice", "prettyM", "--timing-phase", "bogus", "--backend", "vir"]),
    /not supported/,
  );

  const clock = createHrtimeMsClock();
  const t0 = clock();
  const t1 = clock();
  assert.ok(Number.isFinite(t0) && t0 >= 0);
  assert.ok(Number.isFinite(t1) && t1 >= t0);

  const summary = summarizePhaseTimings([
    { marshalMs: 1.0, executeMs: 0.4, decodeMs: 0.6, totalMs: 2.0 },
    { marshalMs: 3.0, executeMs: 0.2, decodeMs: 0.8, totalMs: 4.0 },
    { marshalMs: 2.0, executeMs: 0.3, decodeMs: 0.7, totalMs: 3.0 },
  ]);
  assert.deepEqual(summary, {
    marshalMs: 2,
    executeMs: 0.3,
    decodeMs: 0.7,
    totalMs: 3,
  });

  const sweepExec = buildSweepReviewManifest({
    slice: "prettyM",
    timingPhase: "execute",
    sizeUnit: "nodes",
    scaleUnit: "leaves",
    kind: "nested",
    sizes: [32],
    widths: [80],
    warmup: 1,
    repeats: 1,
    crossBackendParityChecked: true,
    host: { hostname: "test", platform: "linux-x64", nodeVersion: "v24.0.0" },
    backends: [{ label: "native" }, { label: "vir" }],
    measurements: [
      {
        backend: "native",
        caseId: "nested-32@W80",
        inputSize: 32,
        nodeCount: 218,
        requestBytes: 7042,
        inputSha256: "aaaaaaaaaaaaaaaa",
        width: 80,
        outputSha256: "bbbbbbbbbbbbbbbb",
        parityPassed: true,
        verificationMode: "cross-backend-exact",
        allRepeatsValidated: true,
        samplesNs: [40000],
      },
    ],
  });
  assert.match(sweepExec.manifest.datasets[0].cohort, /timing_phase=execute/);
  assert.match(sweepExec.manifest.datasets[0].command, /--timing-phase execute/);
});

test("illuminate slice: case parsing, SVG validation, backend specs, driver parity/sweep, and compare oracle gate", async () => {
  assert.deepEqual(parseIlluminateCaseSpec("grid-48"), {
    id: "grid-48",
    kind: "grid",
    sceneId: 1,
    count: 48,
    size: 48,
  });
  assert.deepEqual(parseCaseSpec("ring-64", "illuminate"), {
    id: "ring-64",
    kind: "ring",
    sceneId: 2,
    count: 64,
    size: 64,
  });
  assert.throws(() => parseIlluminateCaseSpec("grid-0"), /invalid illuminate --case/);
  assert.throws(() => parseIlluminateCaseSpec("grid-4096"), /exceeds safe limit/);
  assert.throws(() => parseIlluminateCaseSpec("unknown-12"), /invalid illuminate --case/);

  const validSvg = `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 10 10"><rect width="10" height="10"/></svg>`;
  const verified = verifyIlluminateSvg(validSvg, "test");
  assert.equal(verified.svg, validSvg);
  assert.ok(verified.bytes instanceof Uint8Array);
  assert.throws(() => verifyIlluminateSvg("<div>nope</div>", "bad-root"), /SVG root/);
  assert.throws(() => verifyIlluminateSvg("<svg width=\"10\">", "bad-end"), /closing/);
  assert.throws(() => verifyIlluminateSvg("<svg >\u0000</svg>", "nul"), /NUL byte/);
  assert.throws(() => verifyIlluminateSvg("<svg >\ud800</svg>", "surrogate"), /unpaired UTF-16 surrogates/);
  assert.throws(() => verifyIlluminateSvg(new Uint8Array([0xff, 0xfe]), "utf8"), /valid UTF-8/);

  assert.throws(
    () =>
      parseCli([
        "sweep",
        "--slice",
        "illuminate",
        "--kind",
        "badge",
        "--backends",
        "native",
        "--out",
        "/tmp/out",
      ]),
    /invalid --kind "badge" for --slice illuminate/,
  );
  assert.throws(
    () =>
      parseCli([
        "run",
        "--slice",
        "illuminate",
        "--backend",
        "fir-native",
        "--fir-runtime",
        "",
      ]),
    /--fir-runtime requires a non-empty path/,
  );
  assert.throws(
    () =>
      parseCli([
        "run",
        "--slice",
        "prettyM",
        "--backend",
        "fir-native",
        "--fir-runtime",
        "/tmp/missing-runtime.mjs",
      ]),
    /--fir-runtime is only valid for --slice illuminate/,
  );
  assert.throws(
    () =>
      parseCli([
        "run",
        "--slice",
        "lean-zip",
        "--backend",
        "fir-native",
        "--fir-runtime",
        "/tmp/missing-runtime.mjs",
      ]),
    /--fir-runtime is only valid for --slice illuminate/,
  );

  assert.equal(parseIlluminateBackendSpec("vir:/tmp/a.wasm,/tmp/a.irpkg").overrideIrpkgPath, "/tmp/a.irpkg");
  assert.throws(() => parseIlluminateBackendSpec("vir-fallback"), /unknown illuminate backend/);
  await assert.rejects(() => openIlluminateBackend("fir-native", {}), /package directory is required/);
  await assert.rejects(() => openIlluminateBackend("emscripten", {}), /package directory is required/);
  await assert.rejects(() => openIlluminateBackend("native", {}), /missing binary path/);

  const driver = getSliceDriver("illuminate");
  assert.throws(
    () => driver.buildSweepCases({ kind: "badge", sizes: [1, 16] }),
    /does not support --kind badge/,
  );
  const quickCases = await driver.buildParityCases("quick");
  const suiteCases = await driver.buildParityCases("suite");
  assert.equal(quickCases.length, 3);
  assert.equal(suiteCases.length, 5);
  assert.deepEqual(
    suiteCases.map((c) => c.id),
    ["badge-1", "grid-12", "grid-48", "ring-16", "ring-64"],
  );
  const sweepCases = driver.buildSweepCases({ kind: "ring", sizes: [16, 64] });
  assert.deepEqual(
    sweepCases.map((c) => c.id),
    ["ring-16", "ring-64"],
  );

  const illumSweep = buildSweepReviewManifest({
    slice: "illuminate",
    timingPhase: "execute",
    sizeUnit: "elements",
    scaleUnit: "elements",
    singleBackendVerificationLabel: "structure-only-unvalidated",
    kind: "grid",
    sizes: [48],
    warmup: 1,
    repeats: 1,
    crossBackendParityChecked: false,
    host: { hostname: "test", platform: "linux-x64", nodeVersion: "v24.0.0" },
    backends: [{ label: "vir" }],
    measurements: [
      {
        backend: "vir",
        caseId: "grid-48",
        kind: "grid",
        param: "grid",
        inputSize: 48,
        inputBytes: 42,
        inputSha256: "aaaaaaaaaaaaaaaa",
        outputSha256: "bbbbbbbbbbbbbbbb",
        structureChecked: true,
        semanticOracleChecked: false,
        parityPassed: null,
        verificationMode: "structure-only-unvalidated",
        allRepeatsValidated: true,
        samplesNs: [120000],
      },
    ],
  });
  assert.match(illumSweep.manifest.datasets[0].cohort, /timing_phase=execute/);
  assert.match(illumSweep.manifest.datasets[0].cohort, /elements=48/);
  assert.match(illumSweep.manifest.datasets[0].command, /--slice illuminate --timing-phase execute/);
  const illumObs = JSON.parse([...illumSweep.files.values()][0].trim());
  assert.equal(illumObs.scene, "grid");
  assert.equal(illumObs.input_elements, 48);
  assert.equal(illumObs.validated, false);
  assert.equal(illumObs.included, false);
  assert.equal(illumObs.exclude_reason, "no_semantic_oracle");

  // Compare semantic oracle guard for illuminate (same-fingerprint negative vs distinct positive)
  const svgBytes = verified.bytes;
  function makeStubDriver(fps) {
    return {
      ...driver,
      async openBackend(spec, opts) {
        return {
          id: spec.split(":")[0],
          label: spec,
          identity: {
            backend: spec.split(":")[0],
            label: spec,
            kind: "stub",
            timingPhase: opts.timingPhase,
            executionFingerprint: fps[spec],
            identitySha256: `id-${spec}`,
            timingBoundary: "stub",
          },
          async runSteadyCase(_c, { repeats }) {
            return {
              svg: validSvg,
              bytes: svgBytes,
              samplesNs: Array.from({ length: repeats }, () => 50000),
              phaseTimings: { marshalMs: 0.01, executeMs: 0.05, decodeMs: 0.02, totalMs: 0.08 },
              allRepeatsValidated: true,
            };
          },
          async verifyIdentity() {
            return { drifted: false };
          },
          async dispose() {},
        };
      },
    };
  }

  const dir = await mkdtemp(join(tmpdir(), "hillclimb-illuminate-cmp-"));
  try {
    const negOut = join(dir, "neg");
    await runCompare(
      {
        slice: "illuminate",
        timingPhase: "execute",
        outDir: negOut,
        baseline: "vir",
        candidate: "vir:/same.wasm,/same.irpkg",
        caseSpec: "grid-48",
        passes: 2,
        warmup: 1,
        repeats: 2,
      },
      { driverOverride: makeStubDriver({ vir: "fp-same", "vir:/same.wasm,/same.irpkg": "fp-same" }) },
    );
    const negCmp = JSON.parse(await readFile(join(negOut, "compare.json"), "utf8"));
    const negObs = (await readFile(join(negOut, "observations.jsonl"), "utf8"))
      .trim()
      .split("\n")
      .map((l) => JSON.parse(l));
    assert.equal(negCmp.semanticOracleChecked, false);
    assert.equal(negCmp.verificationMode, "structure-only-unvalidated");
    assert.equal(negObs.filter((o) => o.included).length, 0);
    assert.equal(negObs[0].exclude_reason, "no_semantic_oracle");

    const posOut = join(dir, "pos");
    await runCompare(
      {
        slice: "illuminate",
        timingPhase: "execute",
        outDir: posOut,
        baseline: "native",
        candidate: "vir",
        caseSpec: "grid-48",
        passes: 2,
        warmup: 1,
        repeats: 2,
      },
      { driverOverride: makeStubDriver({ native: "fp-native", vir: "fp-vir" }) },
    );
    const posCmp = JSON.parse(await readFile(join(posOut, "compare.json"), "utf8"));
    const posObs = (await readFile(join(posOut, "observations.jsonl"), "utf8"))
      .trim()
      .split("\n")
      .map((l) => JSON.parse(l));
    assert.equal(posCmp.semanticOracleChecked, true);
    assert.equal(posCmp.verificationMode, "cross-backend-exact");
    assert.equal(posObs.filter((o) => o.included).length, 4);

    // Explicit --fir-runtime must fail closed when missing (even if pkgDir/fir-wasm-runtime.mjs exists)
    // and rtOps must be hashed into executionFingerprint + identity.
    const firPkgDir = join(dir, "fir-pkg");
    await mkdir(firPkgDir, { recursive: true });
    await writeFile(join(firPkgDir, "illuminate.wasm"), new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0]));
    await writeFile(
      join(firPkgDir, "illuminate.wasm.manifest.json"),
      JSON.stringify({ entry: "renderScene" }),
    );
    await writeFile(join(firPkgDir, "illuminate.wasm.rt-ops.json"), JSON.stringify(["opA"]));
    await writeFile(
      join(firPkgDir, "fir-wasm-runtime.mjs"),
      `export async function instantiateFirModule() {
        return {
          zeroImport: true,
          exports: { memory: { buffer: new ArrayBuffer(64) }, renderScene: () => 0 },
          callRewound: (fn) => ({ result: fn({ memory: { buffer: new ArrayBuffer(64) }, renderScene: () => 0 }) }),
        };
      }
      export function encodeNat(_e, n) { return Number(n); }
      export function decodeString() { return '<svg ></svg>'; }
      `,
    );

    await assert.rejects(
      () =>
        openIlluminateBackend("fir-native", {
          firPackage: firPkgDir,
          firRuntime: join(dir, "does-not-exist-runtime.mjs"),
        }),
      /explicit --fir-runtime not found/,
    );
    await assert.rejects(
      () =>
        openIlluminateBackend("fir-native", {
          firPackage: firPkgDir,
          firRuntime: "",
        }),
      /--fir-runtime PATH must be a non-empty file path/,
    );

    const h1 = await openIlluminateBackend("fir-native", { firPackage: firPkgDir });
    const fp1 = h1.identity.executionFingerprint;
    assert.equal(h1.identity.rtOpsPath, join(firPkgDir, "illuminate.wasm.rt-ops.json"));
    assert.ok(typeof h1.identity.rtOpsSha256 === "string" && h1.identity.rtOpsSha256.length === 64);
    await h1.dispose();

    await writeFile(join(firPkgDir, "illuminate.wasm.rt-ops.json"), JSON.stringify(["opA", "opB"]));
    const h2 = await openIlluminateBackend("fir-native", { firPackage: firPkgDir });
    assert.notEqual(h2.identity.executionFingerprint, fp1);
    assert.notEqual(h2.identity.rtOpsSha256, h1.identity.rtOpsSha256);
    await h2.dispose();
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
});

test("artifact discovery, check-env, and --render-review fail-closed contracts", async () => {
  const dir = await mkdtemp(join(tmpdir(), "hillclimb-discovery-"));
  try {
    const virRoot = join(dir, "vir");
    const artifactsDir = join(dir, "artifacts");
    const firRoot = join(dir, "fir");
    await mkdir(join(virRoot, "web/public"), { recursive: true });
    await mkdir(join(virRoot, "web/src"), { recursive: true });
    await writeFile(join(virRoot, "web/public/vir-upstream.wasm"), new Uint8Array([0, 97, 115, 109]));
    await writeFile(join(virRoot, "web/src/vir-runtime-node.js"), "export async function createVirRuntime() {}\n");

    // Populate complete prettyM artifacts under convention layout
    await mkdir(join(artifactsDir, "prettyM/vir-and-native/project/.lake/build/bin"), { recursive: true });
    await writeFile(
      join(artifactsDir, "prettyM/vir-and-native/project/.lake/build/bin/prettyMSliceBench"),
      "#!/bin/sh\n",
    );
    await writeFile(join(artifactsDir, "prettyM/vir-and-native/prettyM-vir.irpkg"), new Uint8Array([1, 2]));
    await mkdir(join(artifactsDir, "prettyM/emscripten-4371"), { recursive: true });
    await writeFile(
      join(artifactsDir, "prettyM/emscripten-4371/prettyM.manifest.json"),
      JSON.stringify({ artifacts: { wasm: { file: "prettyM.wasm" }, module: { file: "prettyM.mjs" } } }),
    );
    await writeFile(join(artifactsDir, "prettyM/emscripten-4371/prettyM-emscripten-adapter.mjs"), "export {};\n");
    await writeFile(join(artifactsDir, "prettyM/emscripten-4371/prettyM.wasm"), new Uint8Array([0, 97, 115, 109]));
    await writeFile(join(artifactsDir, "prettyM/emscripten-4371/prettyM.mjs"), "export default () => {};\n");
    // Incomplete auto candidate under artifactsDir/prettyM/fir must be skipped in favor of complete firRoot package
    await mkdir(join(artifactsDir, "prettyM/fir"), { recursive: true });
    await writeFile(join(artifactsDir, "prettyM/fir/prettyM.wasm"), new Uint8Array([0]));
    await mkdir(join(firRoot, ".deps/validation/slices-4371/prettyM/package"), { recursive: true });
    await writeFile(join(firRoot, ".deps/validation/slices-4371/prettyM/package/prettyM.wasm"), new Uint8Array([0]));
    await writeFile(join(firRoot, ".deps/validation/slices-4371/prettyM/package/prettyM.wasm.json"), "{}");
    await writeFile(join(firRoot, ".deps/validation/slices-4371/prettyM/package/BUILD.json"), "{}");
    await writeFile(join(firRoot, ".deps/validation/slices-4371/prettyM/package/prettyM-browser-adapter.mjs"), "export {};\n");
    await mkdir(join(firRoot, "integration/wasm-runtime"), { recursive: true });
    await writeFile(join(firRoot, "integration/wasm-runtime/fir-wasm-runtime.mjs"), "export {};\n");

    // Explicit missing --artifacts-dir / --fir-root / --project-dir fail closed
    assert.throws(
      () => resolveSliceArtifacts("prettyM", { virRoot, artifactsDir: join(dir, "missing-artifacts") }),
      /--artifacts-dir directory does not exist/,
    );
    assert.throws(
      () => resolveSliceArtifacts("prettyM", { virRoot, firRoot: join(dir, "missing-fir") }),
      /--fir-root directory does not exist/,
    );
    assert.throws(
      () => resolveSliceArtifacts("prettyM", { virRoot, projectDir: join(dir, "missing-project") }),
      /--project-dir directory does not exist/,
    );
    assert.throws(
      () => parseCli(["check-env", "--backends", " , "]),
      /--backends requires at least one backend name/,
    );
    await assert.rejects(
      () => runCheckEnv({ slice: "prettyM", virRoot, backends: ["native", "native"] }, { silent: true }),
      /duplicate backend "native"/,
    );
    await assert.rejects(
      () => runCheckEnv({ slice: "prettyM", virRoot, backends: ["vir:/tmp/a.wasm"] }, { silent: true }),
      /plain backend names without :path overrides/,
    );

    // Discovery resolves all 4 prettyM backends (skipping incomplete auto candidate) and never leaks firRuntime
    const discovered = resolveSliceArtifacts("prettyM", { virRoot, artifactsDir, firRoot });
    assert.equal(discovered.report.backends.native.ready, true);
    assert.equal(discovered.report.backends.vir.ready, true);
    assert.equal(discovered.report.backends["fir-native"].ready, true);
    assert.equal(
      discovered.opts.firPackage,
      join(firRoot, ".deps/validation/slices-4371/prettyM/package"),
    );
    assert.equal(discovered.report.backends.emscripten.ready, true);
    assert.equal(discovered.opts.firRuntime, undefined);

    // Explicit incomplete packages must NEVER report ready or substitute an auto candidate,
    // and paired open*Backend calls must fail consistently.
    const partialFirPrettyM = join(artifactsDir, "prettyM/fir");
    await assert.rejects(
      () =>
        runCheckEnv(
          { slice: "prettyM", virRoot, firRoot, firPackage: partialFirPrettyM, backends: ["fir-native"] },
          { silent: true },
        ),
      /not ready: fir-native/,
    );
    const partialPrettyReport = resolveSliceArtifacts("prettyM", {
      virRoot,
      firRoot,
      firPackage: partialFirPrettyM,
    });
    assert.equal(partialPrettyReport.opts.firPackage, partialFirPrettyM);
    assert.deepEqual(partialPrettyReport.report.backends["fir-native"].missing, ["manifest", "build", "adapterJs"]);
    await assert.rejects(
      () => openPrettyMBackend("fir-native", partialPrettyReport.opts),
      /missing required file\(s\): manifest, build, adapterJs/,
    );

    const partialFirLeanZip = join(dir, "partial-fir-leanzip");
    await mkdir(partialFirLeanZip, { recursive: true });
    await writeFile(join(partialFirLeanZip, "lean-zip-raw.wasm"), new Uint8Array([0]));
    const partialLzReport = resolveSliceArtifacts("lean-zip", { virRoot, firPackage: partialFirLeanZip });
    assert.equal(partialLzReport.report.backends["fir-native"].ready, false);
    assert.deepEqual(partialLzReport.report.backends["fir-native"].missing, ["descriptor", "adapterJs"]);
    await assert.rejects(
      () => openLeanZipBackend("fir-native", partialLzReport.opts),
      /missing required file\(s\): descriptor, adapterJs/,
    );

    const partialEmccLeanZip = join(dir, "partial-emcc-leanzip");
    await mkdir(partialEmccLeanZip, { recursive: true });
    await writeFile(join(partialEmccLeanZip, "lean-zip-emscripten.manifest.json"), "{}");
    const partialEmccReport = resolveSliceArtifacts("lean-zip", { virRoot, emscriptenPackage: partialEmccLeanZip });
    assert.equal(partialEmccReport.report.backends.emscripten.ready, false);
    assert.deepEqual(partialEmccReport.report.backends.emscripten.missing, ["wasm", "moduleJs"]);
    await assert.rejects(
      () => openLeanZipBackend("emscripten", partialEmccReport.opts),
      /missing required file\(s\): wasm, moduleJs/,
    );

    const partialFirIllum = join(dir, "partial-fir-illum");
    await mkdir(partialFirIllum, { recursive: true });
    await writeFile(join(partialFirIllum, "manifest.json"), JSON.stringify({ wasmFile: "custom.wasm" }));
    await writeFile(join(partialFirIllum, "fir-wasm-runtime.mjs"), "export {};\n");
    const partialIllumReport = resolveSliceArtifacts("illuminate", { virRoot, firPackage: partialFirIllum });
    assert.equal(partialIllumReport.report.backends["fir-native"].ready, false);
    assert.deepEqual(partialIllumReport.report.backends["fir-native"].missing, ["wasm"]);
    await assert.rejects(
      () => openIlluminateBackend("fir-native", partialIllumReport.opts),
      /missing required file\(s\): wasm/,
    );

    // Explicit --vir-wasm must NEVER silently pull virRoot/web/public/vir-upstream.dev.wasm in profile mode
    const profRoot = join(dir, "prof-vir-root");
    await mkdir(join(profRoot, "web/public"), { recursive: true });
    await mkdir(join(profRoot, "web/src"), { recursive: true });
    await writeFile(join(profRoot, "web/public/vir-upstream.wasm"), new Uint8Array([1, 1, 1, 1]));
    await writeFile(join(profRoot, "web/public/vir-upstream.dev.wasm"), new Uint8Array([2, 2, 2, 2]));
    await writeFile(join(profRoot, "candidate.wasm"), new Uint8Array([3, 3, 3, 3]));
    await writeFile(join(profRoot, "custom.dev.wasm"), new Uint8Array([4, 4, 4, 4]));
    await writeFile(join(profRoot, "test.irpkg"), new Uint8Array([9, 9]));
    await writeFile(
      join(profRoot, "web/src/vir-runtime-node.js"),
      `export async function createVirRuntime({ wasmBytes }) {
        return {
          loadedFirstByte: wasmBytes[0],
          findManifestEntry: () => ({ entry: "VirSlicePrettyM.prettyFormatTraceRaw" }),
          dispose: () => {},
        };
      }\n`,
    );
    const candResolved = resolveSliceArtifacts("prettyM", {
      virRoot: profRoot,
      virWasm: join(profRoot, "candidate.wasm"),
      virIrpkg: join(profRoot, "test.irpkg"),
    });
    assert.equal(candResolved.opts.virDevWasm, undefined);
    const candHandle = await openPrettyMBackend("vir", candResolved.opts, { forProfile: true });
    assert.equal(candHandle.identity.wasmPath, join(profRoot, "candidate.wasm"));
    await candHandle.dispose();

    const missingCandResolved = resolveSliceArtifacts("prettyM", {
      virRoot: profRoot,
      virWasm: join(profRoot, "missing-candidate.wasm"),
      virIrpkg: join(profRoot, "test.irpkg"),
    });
    assert.equal(missingCandResolved.opts.virDevWasm, undefined);
    await assert.rejects(
      () => openPrettyMBackend("vir", missingCandResolved.opts, { forProfile: true }),
      /Wasm binary not found at .*missing-candidate\.wasm/,
    );

    const explicitDevResolved = resolveSliceArtifacts("prettyM", {
      virRoot: profRoot,
      virWasm: join(profRoot, "candidate.wasm"),
      virDevWasm: join(profRoot, "custom.dev.wasm"),
      virIrpkg: join(profRoot, "test.irpkg"),
    });
    const explicitDevHandle = await openPrettyMBackend("vir", explicitDevResolved.opts, { forProfile: true });
    assert.equal(explicitDevHandle.identity.wasmPath, join(profRoot, "custom.dev.wasm"));
    await explicitDevHandle.dispose();

    // lean-zip execute boundary note must accurately report Emscripten's bridge-inclusive Wasm call
    assert.match(
      getSliceDriver("lean-zip").timingBoundaryNote(true, "execute"),
      /bridge-inclusive.*memcpy/i,
    );

    // lean-zip discovery matches run-vir-parity.mjs output names (lean-zip-vir-*.irpkg)
    const lzArts = join(dir, "lz-arts");
    await mkdir(join(lzArts, "lean-zip/vir-fallback"), { recursive: true });
    await writeFile(join(lzArts, "lean-zip/vir-fallback/lean-zip-vir-fallback.irpkg"), new Uint8Array([0]));
    await writeFile(join(lzArts, "lean-zip/vir-fallback/native-extern-probe.irpkg"), new Uint8Array([0]));
    await mkdir(join(lzArts, "lean-zip/vir-client-native"), { recursive: true });
    await writeFile(join(lzArts, "lean-zip/vir-client-native/vir-client-native.wasm"), new Uint8Array([0]));
    await writeFile(join(lzArts, "lean-zip/vir-client-native/lean-zip-vir-client-native.irpkg"), new Uint8Array([0]));
    const lzCheck = await runCheckEnv(
      {
        slice: "lean-zip",
        virRoot,
        artifactsDir: lzArts,
        backends: ["vir-fallback", "vir-client-native"],
      },
      { silent: true },
    );
    assert.equal(lzCheck.allRequestedReady, true);
    assert.equal(
      lzCheck.backends["vir-fallback"].resolved.irpkg.path,
      join(lzArts, "lean-zip/vir-fallback/lean-zip-vir-fallback.irpkg"),
    );
    assert.equal(
      lzCheck.backends["vir-client-native"].resolved.irpkg.path,
      join(lzArts, "lean-zip/vir-client-native/lean-zip-vir-client-native.irpkg"),
    );

    // Explicit missing --native-bin must NEVER silently fall back to discovered binary
    const explicitMissing = resolveSliceArtifacts("prettyM", {
      virRoot,
      artifactsDir,
      nativeBin: join(dir, "nonexistent-bench"),
    });
    assert.equal(explicitMissing.report.backends.native.ready, false);
    assert.equal(explicitMissing.report.backends.native.resolved.binary.source, "explicit");
    assert.equal(explicitMissing.opts.nativeBin, join(dir, "nonexistent-bench"));

    // check-env passes when requested backends are ready, fails when missing
    const okEnv = await runCheckEnv(
      {
        slice: "prettyM",
        virRoot,
        artifactsDir,
        firRoot,
        backends: ["native", "vir", "fir-native", "emscripten"],
      },
      { silent: true },
    );
    assert.equal(okEnv.allRequestedReady, true);

    await assert.rejects(
      () =>
        runCheckEnv(
          {
            slice: "illuminate",
            virRoot,
            artifactsDir,
            firRoot,
            backends: ["native", "vir"],
          },
          { silent: true },
        ),
      /requested illuminate backend\(s\) not ready: native, vir/,
    );

    // illuminate discovery resolves firRuntime from --fir-root
    await mkdir(join(firRoot, ".deps/examples-build/illuminate"), { recursive: true });
    await writeFile(join(firRoot, ".deps/examples-build/illuminate/illuminate.wasm"), new Uint8Array([0]));
    const illumDisc = resolveSliceArtifacts("illuminate", { virRoot, firRoot });
    assert.equal(illumDisc.report.backends["fir-native"].ready, true);
    assert.equal(illumDisc.opts.firRuntime, join(firRoot, "integration/wasm-runtime/fir-wasm-runtime.mjs"));

    // illuminate auto-discovery pairs (package, firRuntime) so wasm-only fir/ does not shadow complete fir-package/,
    // and malformed object-valued manifest.wasm does not crash check-env.
    const illumArts = join(dir, "illum-arts");
    await mkdir(join(illumArts, "illuminate/fir"), { recursive: true });
    await writeFile(join(illumArts, "illuminate/fir/illuminate.wasm"), new Uint8Array([0]));
    await writeFile(join(illumArts, "illuminate/fir/manifest.json"), JSON.stringify({ wasm: { nested: true } }));
    await mkdir(join(illumArts, "illuminate/fir-package"), { recursive: true });
    await writeFile(join(illumArts, "illuminate/fir-package/illuminate.wasm"), new Uint8Array([0]));
    await writeFile(join(illumArts, "illuminate/fir-package/fir-wasm-runtime.mjs"), "export {};\n");
    const pairedIllum = await runCheckEnv(
      { slice: "illuminate", virRoot, artifactsDir: illumArts, backends: ["fir-native"] },
      { silent: true },
    );
    assert.equal(pairedIllum.allRequestedReady, true);
    assert.equal(
      pairedIllum.backends["fir-native"].resolved.packageDir.path,
      join(illumArts, "illuminate/fir-package"),
    );
    // Even with a valid manifest and no runtime in fir/, fir/ does not shadow fir-package/
    await writeFile(join(illumArts, "illuminate/fir/manifest.json"), JSON.stringify({ wasm: "illuminate.wasm" }));
    const pairedIllum2 = await runCheckEnv(
      { slice: "illuminate", virRoot, artifactsDir: illumArts, backends: ["fir-native"] },
      { silent: true },
    );
    assert.equal(pairedIllum2.allRequestedReady, true);
    assert.equal(
      pairedIllum2.backends["fir-native"].resolved.packageDir.path,
      join(illumArts, "illuminate/fir-package"),
    );

    // --render-review fails closed BEFORE creating --out when build_review.py is missing or a directory
    assert.throws(() => resolveBuildReviewScript(""), /--render-review requires/);
    assert.throws(() => resolveBuildReviewScript(join(dir, "no-skill")), /missing regular file build_review\.py/);
    const dirNamedScript = join(dir, "dir-script-skill");
    await mkdir(join(dirNamedScript, "scripts/build_review.py"), { recursive: true });
    assert.throws(() => resolveBuildReviewScript(dirNamedScript), /missing regular file build_review\.py/);

    const uncreatedOut = join(dir, "should-not-exist");
    const realDriver = getSliceDriver("prettyM");
    await assert.rejects(
      () =>
        runCompare(
          {
            slice: "prettyM",
            outDir: uncreatedOut,
            baseline: "native",
            candidate: "vir",
            caseSpec: "styled-unicode-coverage",
            passes: 2,
            warmup: 1,
            repeats: 1,
            renderReview: true,
            profileSkillDir: join(dir, "no-skill"),
          },
          { driverOverride: realDriver },
        ),
      /missing regular file build_review\.py/,
    );
    assert.equal(existsSync(uncreatedOut), false);

    // Stub build_review.py verifies end-to-end --render-review integration
    const stubSkill = join(dir, "stub-skill");
    await mkdir(join(stubSkill, "scripts"), { recursive: true });
    await writeFile(
      join(stubSkill, "scripts/build_review.py"),
      `import argparse, pathlib
p = argparse.ArgumentParser()
p.add_argument("manifest")
p.add_argument("--out", required=True)
p.add_argument("--plots", action="store_true")
a = p.parse_args()
out = pathlib.Path(a.out)
out.mkdir(parents=True)
(out / "index.html").write_text("<html><body>ok</body></html>", encoding="utf-8")
`,
    );
    const renderedDir = join(dir, "rendered-review");
    const manifestStub = join(dir, "manifest.json");
    await writeFile(manifestStub, "{}");
    const rendered = renderReviewBundle({
      manifestPath: manifestStub,
      outDir: renderedDir,
      skillDir: stubSkill,
    });
    assert.equal(rendered.indexHtml, join(renderedDir, "index.html"));
    assert.equal(existsSync(rendered.indexHtml), true);
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
});

test("con-leche slice: case parsing, verdict validation, CLI flags, driver, and paired discovery", async () => {
  // Case spec parsing
  const propProj = parseCaseSpec("prop_proj", "con-leche");
  assert.equal(propProj.id, "prop_proj");
  assert.equal(propProj.bytes, 5715);
  assert.equal(propProj.expectedVerdict, 0);
  assert.equal(propProj.expectedLabel, "ok");
  assert.equal(parseCaseSpec("oflist_lits.ndjson", "con-leche").id, "oflist_lits");
  assert.throws(() => parseConLecheCaseSpec("does_not_exist"), /unknown con-leche --case/);
  assert.throws(() => parseConLecheCaseSpec(""), /invalid con-leche --case/);

  // Verdict validation (scalar & canonical JSON bytes)
  const v2 = verifyConLecheVerdict(canonicalVerdictBytes(2), 2, "test");
  assert.equal(v2.verdict, 2);
  assert.equal(v2.label, "notImplemented");
  assert.throws(
    () => verifyConLecheVerdict(new Uint8Array(Buffer.from('{"verdict":0,"label":"invalid"}\n')), null, "bad-label"),
    /verdict label/,
  );
  assert.throws(
    () => verifyConLecheVerdict(new Uint8Array(Buffer.from('{"verdict": 0, "label": "ok"}\n')), null, "non-canonical"),
    /non-canonical verdict JSON/,
  );

  // Backend specs
  assert.equal(parseConLecheBackendSpec("native").kind, "native");
  assert.equal(parseConLecheBackendSpec("fir-native:/tmp/pkg").overridePath, "/tmp/pkg");
  const pairedCn = parseConLecheBackendSpec("vir-client-native:/a.wasm,/b.irpkg");
  assert.equal(pairedCn.kind, "vir-client-native");
  assert.equal(pairedCn.overridePath, "/a.wasm");
  assert.equal(pairedCn.overrideIrpkgPath, "/b.irpkg");
  assert.throws(() => parseConLecheBackendSpec("vir"), /unknown con-leche backend/);

  // CLI flag scoping
  const parsed = parseCli([
    "sweep",
    "--slice",
    "con-leche",
    "--timing-phase",
    "execute",
    "--backends",
    "native,fir-native",
    "--con-leche-dir",
    "/tmp/con-leche",
    "--fir-runtime",
    "/tmp/fir-wasm-runtime.mjs",
    "--out",
    "/tmp/out",
  ]);
  assert.equal(parsed.slice, "con-leche");
  assert.equal(parsed.kind, "scale");
  assert.equal(parsed.sizes, null);
  assert.equal(parsed.conLecheDir, "/tmp/con-leche");
  assert.equal(parsed.firRuntime, "/tmp/fir-wasm-runtime.mjs");
  assert.throws(
    () => parseCli(["run", "--slice", "lean-zip", "--con-leche-dir", "/tmp/x"]),
    /--con-leche-dir is only valid for --slice con-leche/,
  );
  assert.throws(
    () => parseCli(["run", "--slice", "con-leche", "--levels", "6"]),
    /--levels\/--level is only valid for --slice lean-zip/,
  );

  // Driver sweep case selection & --sizes matching
  const driver = getSliceDriver("con-leche");
  const scaleCases = driver.buildSweepCases({ kind: "scale", sizes: null });
  assert.equal(scaleCases.length, 11);
  assert.equal(scaleCases[0].id, "budget_block");
  assert.equal(scaleCases[10].id, "oflist_lits");
  assert.equal(scaleCases[0].param, "scale");
  const subsetCases = driver.buildSweepCases({ kind: "scale", sizes: [3530, 883873] });
  assert.deepEqual(subsetCases.map((c) => c.id), ["budget_block", "oflist_lits"]);
  assert.throws(
    () => driver.buildSweepCases({ kind: "scale", sizes: [99999] }),
    /does not match any fixture/,
  );
  const parityCases = await driver.buildParityCases("suite");
  assert.equal(parityCases.length, 19);

  // Artifact discovery, fixtures check, and paired (package, firRuntime) resolution
  const dir = await mkdtemp(join(tmpdir(), "hillclimb-con-leche-test-"));
  try {
    const virRoot = join(dir, "vir");
    await mkdir(join(virRoot, "web/src"), { recursive: true });
    await writeFile(join(virRoot, "web/src/vir-runtime-node.js"), "export {};\n");

    const firRoot = join(dir, "fir");
    await mkdir(join(firRoot, "integration/wasm-runtime"), { recursive: true });
    await writeFile(join(firRoot, "integration/wasm-runtime/fir-wasm-runtime.mjs"), "export {};\n");
    await mkdir(join(firRoot, ".deps/examples-build/con-leche"), { recursive: true });
    await writeFile(join(firRoot, ".deps/examples-build/con-leche/con-leche.wasm"), new Uint8Array([0]));

    // Without fixtures, fir-native is NOT ready
    const missingFixtures = resolveSliceArtifacts("con-leche", { virRoot, firRoot });
    assert.equal(missingFixtures.report.backends["fir-native"].ready, false);
    assert.deepEqual(missingFixtures.report.backends["fir-native"].missing, ["fixtures"]);

    // Populate all 30 fixture filenames under firRoot/.deps/source-views/con-leche-latest/tests/e2e
    const e2eDir = join(firRoot, ".deps/source-views/con-leche-latest/tests/e2e");
    await mkdir(e2eDir, { recursive: true });
    for (const f of CON_LECHE_ALL_FIXTURES) {
      await writeFile(join(e2eDir, f.file), "dummy\n");
    }
    assert.equal(resolveConLecheFixturesDir(join(firRoot, ".deps/source-views/con-leche-latest")).valid, true);
    const readyFir = await runCheckEnv(
      { slice: "con-leche", virRoot, firRoot, backends: ["fir-native"] },
      { silent: true },
    );
    assert.equal(readyFir.allRequestedReady, true);
    assert.equal(
      readyFir.backends["fir-native"].resolved.fixtures.path,
      e2eDir,
    );

    // loadConLecheFixtureBytes fails closed on size / SHA-256 mismatch
    assert.throws(
      () => loadConLecheFixtureBytes(propProj, e2eDir),
      /size mismatch/,
    );

    // Paired (package, firRuntime) auto-discovery under artifactsDir
    const arts = join(dir, "arts");
    await mkdir(join(arts, "con-leche/fir"), { recursive: true });
    await writeFile(join(arts, "con-leche/fir/con-leche.wasm"), new Uint8Array([0]));
    await mkdir(join(arts, "con-leche/fir-package"), { recursive: true });
    await writeFile(join(arts, "con-leche/fir-package/con-leche.wasm"), new Uint8Array([0]));
    await writeFile(join(arts, "con-leche/fir-package/fir-wasm-runtime.mjs"), "export {};\n");
    const paired = await runCheckEnv(
      {
        slice: "con-leche",
        virRoot,
        artifactsDir: arts,
        conLecheDir: e2eDir,
        backends: ["fir-native"],
      },
      { silent: true },
    );
    assert.equal(paired.allRequestedReady, true);
    assert.equal(
      paired.backends["fir-native"].resolved.packageDir.path,
      join(arts, "con-leche/fir-package"),
    );

    // Paired (wasm, irpkg) auto-discovery for vir-client-native:
    // (a) Incomplete nested wasm + lone root irpkg must NOT combine or report ready.
    const partialCnArts = join(dir, "partial-cn-arts");
    await mkdir(join(partialCnArts, "con-leche/vir-client-native"), { recursive: true });
    await writeFile(
      join(partialCnArts, "con-leche/vir-client-native/vir-client-native.wasm"),
      new Uint8Array([1, 2, 3]),
    );
    await writeFile(
      join(partialCnArts, "con-leche-slice-client-native.irpkg"),
      new Uint8Array([4, 5, 6]),
    );
    await assert.rejects(
      () =>
        runCheckEnv(
          {
            slice: "con-leche",
            virRoot,
            artifactsDir: partialCnArts,
            conLecheDir: e2eDir,
            backends: ["vir-client-native"],
          },
          { silent: true },
        ),
      /requested con-leche backend\(s\) not ready: vir-client-native/,
    );
    const partialCnReport = resolveSliceArtifacts("con-leche", {
      virRoot,
      artifactsDir: partialCnArts,
      conLecheDir: e2eDir,
    });
    assert.equal(partialCnReport.report.backends["vir-client-native"].ready, false);
    assert.deepEqual(partialCnReport.report.backends["vir-client-native"].missing, ["wasm", "irpkg"]);

    // (b) Incomplete nested dev wasm must NOT shadow a complete release pair at root.
    const shadowCnArts = join(dir, "shadow-cn-arts");
    await mkdir(join(shadowCnArts, "con-leche/vir-client-native"), { recursive: true });
    await writeFile(
      join(shadowCnArts, "con-leche/vir-client-native/vir-client-native.wasm"),
      new Uint8Array([9, 9, 9, 9]),
    );
    await writeFile(join(shadowCnArts, "vir-client-native.wasm"), new Uint8Array([1, 1]));
    await writeFile(
      join(shadowCnArts, "con-leche-slice-client-native.irpkg"),
      new Uint8Array([2, 2]),
    );
    const shadowCnCheck = await runCheckEnv(
      {
        slice: "con-leche",
        virRoot,
        artifactsDir: shadowCnArts,
        conLecheDir: e2eDir,
        backends: ["vir-client-native"],
      },
      { silent: true },
    );
    assert.equal(shadowCnCheck.allRequestedReady, true);
    assert.equal(
      shadowCnCheck.backends["vir-client-native"].resolved.wasm.path,
      join(shadowCnArts, "vir-client-native.wasm"),
    );
    assert.equal(
      shadowCnCheck.backends["vir-client-native"].resolved.irpkg.path,
      join(shadowCnArts, "con-leche-slice-client-native.irpkg"),
    );

    // (c) Explicit overrides are preserved even when paired auto-discovery has a root pair.
    const explicitCnCheck = await runCheckEnv(
      {
        slice: "con-leche",
        virRoot,
        artifactsDir: shadowCnArts,
        conLecheDir: e2eDir,
        virClientNativeWasm: join(shadowCnArts, "con-leche/vir-client-native/vir-client-native.wasm"),
        virClientNativeIrpkg: join(shadowCnArts, "con-leche-slice-client-native.irpkg"),
        backends: ["vir-client-native"],
      },
      { silent: true },
    );
    assert.equal(explicitCnCheck.allRequestedReady, true);
    assert.equal(
      explicitCnCheck.backends["vir-client-native"].resolved.wasm.path,
      join(shadowCnArts, "con-leche/vir-client-native/vir-client-native.wasm"),
    );
    assert.equal(explicitCnCheck.backends["vir-client-native"].resolved.wasm.source, "explicit");
    assert.equal(explicitCnCheck.backends["vir-client-native"].resolved.irpkg.source, "explicit");

    // Reject missing package in openConLecheBackend
    await assert.rejects(
      () => openConLecheBackend("fir-native", { firPackage: join(dir, "missing") }),
      /package directory not found/,
    );

    // Mixed-corpus sweep omits scaling fits & SUPERLINEAR warnings for both quick and scale,
    // shows expected verdicts and verdict-agreement labels across JSON, Markdown, and review-input,
    // while controlled slices (e.g. illuminate) still compute scaling exponents.
    const realConLecheDriver = getSliceDriver("con-leche");
    const fakeConLecheDriver = {
      ...realConLecheDriver,
      async openBackend(spec) {
        const isNative = spec === "native";
        const fp = isNative ? "fp-native" : "fp-fir";
        return {
          id: isNative ? "native" : "fir-native",
          label: spec,
          kind: isNative ? "native" : "wasm",
          timingPhase: "execute",
          timingBoundary: isNative ? "native test boundary" : "fir test boundary",
          identity: {
            backend: isNative ? "native" : "fir-native",
            label: spec,
            kind: isNative ? "native-lean-c" : "fir-resident-wasm",
            executionFingerprint: fp,
            identitySha256: `${fp}-sha`,
            timingBoundary: isNative ? "native test boundary" : "fir test boundary",
          },
          verifyIdentity: async () => ({ drifted: false, changes: [] }),
          async runOnceCase(c) {
            return { verdict: c.expectedVerdict, bytes: canonicalVerdictBytes(c.expectedVerdict), elapsedNs: 1e6 };
          },
          async runSteadyCase(c) {
            // Deliberately create steep jump on largest case (oflist_lits / sorry_use) that would
            // trigger SUPERLINEAR (>1.30) if scaling fits were erroneously enabled on this mixed corpus.
            const baseMs = c.id === "oflist_lits" || c.id === "sorry_use" ? 500 : 1;
            const ns = Math.round((isNative ? baseMs : baseMs * 2) * 1e6);
            return {
              verdict: c.expectedVerdict,
              bytes: canonicalVerdictBytes(c.expectedVerdict),
              samplesNs: [ns, ns, ns],
              allRepeatsValidated: true,
            };
          },
          async dispose() {},
        };
      },
    };
    for (const studyKind of ["quick", "scale"]) {
      const outDir = join(dir, `con-leche-sweep-${studyKind}`);
      const res = await runSweep(
        {
          slice: "con-leche",
          timingPhase: "execute",
          kind: studyKind,
          sizes: null,
          backends: ["native", "fir-native"],
          warmup: 0,
          warmupMs: 0,
          repeats: 3,
          outDir,
          renderReview: false,
          plots: false,
        },
        { driverOverride: fakeConLecheDriver },
      );
      assert.equal(res.bundle.controlledInputFamily, false);
      assert.deepEqual(res.bundle.scaling, []);
      assert.match(res.bundle.scalingOmittedReason, /mixed corpus/i);
      assert.doesNotMatch(res.markdown, /Empirical Scaling Exponents|SUPERLINEAR/);
      assert.match(res.markdown, /Expected Verdict/);
      assert.match(res.markdown, /PASS \(verdict agreement\)/);
      assert.match(res.markdown, /2=notImplemented/);
      const reviewManifest = JSON.parse(await readFile(join(outDir, "review-input.json"), "utf8"));
      assert.doesNotMatch(reviewManifest.title, /scalability/i);
      assert.match(reviewManifest.summary, /scaling exponents omitted/i);
      assert.match(reviewManifest.datasets[0].title, /expected verdict=/);
      assert.doesNotMatch(reviewManifest.datasets[0].boundary, /SVG/);
    }

    // Controlled slice (illuminate) still computes scaling fits intact
    const realIllumDriver = getSliceDriver("illuminate");
    const fakeIllumDriver = {
      ...realIllumDriver,
      async openBackend(spec) {
        const isNative = spec === "native";
        const fp = isNative ? "fp-illum-native" : "fp-illum-vir";
        return {
          id: isNative ? "native" : "vir",
          label: spec,
          kind: isNative ? "native" : "wasm",
          timingPhase: "execute",
          timingBoundary: "illum test boundary",
          identity: {
            backend: isNative ? "native" : "vir",
            label: spec,
            kind: isNative ? "native-lean-c" : "vir-wasm",
            executionFingerprint: fp,
            identitySha256: `${fp}-sha`,
            timingBoundary: "illum test boundary",
          },
          verifyIdentity: async () => ({ drifted: false, changes: [] }),
          async runOnceCase(c) {
            const svg = `<svg width="${c.count}"></svg>`;
            return { svg, bytes: new Uint8Array(Buffer.from(svg, "utf8")), elapsedNs: 1e6 };
          },
          async runSteadyCase(c) {
            const svg = `<svg width="${c.count}"></svg>`;
            const ns = Math.round(c.count * (isNative ? 1e5 : 1e6));
            return {
              svg,
              bytes: new Uint8Array(Buffer.from(svg, "utf8")),
              samplesNs: [ns, ns, ns],
              allRepeatsValidated: true,
            };
          },
          async dispose() {},
        };
      },
    };
    const illumOut = join(dir, "illum-controlled-sweep");
    const illumRes = await runSweep(
      {
        slice: "illuminate",
        timingPhase: "execute",
        kind: "grid",
        sizes: [12, 48, 192],
        backends: ["native", "vir"],
        warmup: 0,
        warmupMs: 0,
        repeats: 3,
        outDir: illumOut,
        renderReview: false,
        plots: false,
      },
      { driverOverride: fakeIllumDriver },
    );
    assert.equal(illumRes.bundle.controlledInputFamily, true);
    assert.equal(illumRes.bundle.scaling.length, 2);
    assert.equal(illumRes.bundle.scaling[0].exponent, 1);
    assert.match(illumRes.markdown, /Empirical Scaling Exponents/);
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
});
