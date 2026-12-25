#!/usr/bin/env node
/**
 * Compiler hill-climbing CLI over bench-slice/v1 workloads.
 *
 * Subcommands:
 *   run      Single-backend driver for lean-profile-skill compare_commands.py / check_outputs.py
 *   parity   Verify exact byte-for-byte parity across >= 2 selected backends
 *   sweep    Parametric scalability sweep (sizes/levels) + scaling exponent alpha
 *   compare  Order-balanced AB/BA comparison + lean-profile-review-alpha bundle / ledger
 *   profile  Isolated steady-state diagnostic CPU profiling (V8 inspector or perf/samply)
 */
import assert from "node:assert/strict";
import { cpus, hostname, platform, arch } from "node:os";
import { readFile, writeFile } from "node:fs/promises";
import { dirname, join, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath } from "node:url";

import {
  appendExperimentLedger,
  ensureFreshOutDir,
  writeCompareBundle,
  writeSweepBundle,
} from "./lib/lean-profile-interop.mjs";
import { captureV8CpuProfile } from "./lib/profile-cpu.mjs";
import { captureNativeProfile } from "./lib/profile-native.mjs";
import {
  fitScalingExponent,
  median,
  round,
  summarizePairedComparison,
  summarizeSamplesMs,
  throughputMiBps,
} from "./lib/stats.mjs";
import { openLeanZipBackend, splitBackendSpecList } from "./lean-zip/backends/index.mjs";
import {
  makeBenchmarkInput,
  sha256Bytes,
  verifyIndependentInflate,
} from "./lean-zip/vectors.mjs";

const slicesRoot = dirname(fileURLToPath(import.meta.url));

function requireValue(argv, index, flag) {
  if (index >= argv.length) throw new Error(`missing value for ${flag}`);
  return argv[index];
}

function parseNonNegInt(raw, flag) {
  if (!/^(?:0|[1-9][0-9]*)$/.test(raw)) {
    throw new Error(`${flag} expects a non-negative integer, got: ${raw}`);
  }
  const value = Number(raw);
  if (!Number.isSafeInteger(value)) {
    throw new Error(`${flag} exceeds safe integer range: ${raw}`);
  }
  return value;
}

function parsePositiveInt(raw, flag) {
  const value = parseNonNegInt(raw, flag);
  if (value < 1) {
    throw new Error(`${flag} expects an integer >= 1, got: ${raw}`);
  }
  return value;
}

function parseIntList(raw, flag) {
  const vals = raw.split(",").map((s) => parsePositiveInt(s.trim(), flag));
  if (vals.length === 0) {
    throw new Error(`${flag} expects comma-separated positive integers, got: ${raw}`);
  }
  return vals;
}

export function parseCaseSpec(spec) {
  const match = spec.match(/^(repeated|random|structured)-(\d+)([bBkKmM]?)@L(\d+)$/);
  if (!match) {
    throw new Error(
      `invalid --case "${spec}"; expected "<repeated|random|structured>-<N[B|k|m]>@L<1..10>" (e.g. structured-16k@L6 or structured-256B@L1)`,
    );
  }
  const kind = match[1];
  const base = Number(match[2]);
  const unit = match[3].toLowerCase();
  const mult = unit === "k" ? 1024 : unit === "m" ? 1024 * 1024 : 1;
  const bytes = base * mult;
  const level = Number(match[4]);
  if (level < 1 || level > 10) throw new Error(`invalid level ${level} in "${spec}"`);
  return { id: spec, kind, bytes, level };
}

function parseCli(argv) {
  const [subcommand, ...rest] = argv;
  if (!subcommand || ["-h", "--help"].includes(subcommand)) {
    return { help: true };
  }
  if (!["run", "parity", "sweep", "compare", "profile"].includes(subcommand)) {
    throw new Error(`unknown subcommand "${subcommand}"; expected run|parity|sweep|compare|profile`);
  }
  const opts = {
    subcommand,
    slice: "lean-zip",
    outDir: null,
    outBytesPath: null,
    stdoutBytes: false,
    expectedSha256: null,
    study: "suite",
    backends: [],
    baseline: null,
    candidate: null,
    backend: null,
    caseSpec: "structured-16k@L6",
    kind: "structured",
    sizes: [1024, 4096, 16384, 65536],
    levels: [6],
    warmup: 3,
    warmupMs: 250,
    repeats: 5,
    passes: 6,
    profileRounds: 20,
    profiler: "auto",
    samplingIntervalUs: 100,
    // Backend artifact paths
    virRoot: resolve(slicesRoot, "../../.."),
    projectDir: null,
    nativeBin: null,
    virWasm: null,
    virDevWasm: null,
    virFallbackIrpkg: null,
    virProbeIrpkg: null,
    virClientNativeWasm: null,
    virClientNativeDevWasm: null,
    virClientNativeIrpkg: null,
    firPackage: null,
    emscriptenPackage: null,
    emscriptenProfilePackage: null,
    // Optional experiment ledger metadata
    ledgerPath: null,
    expId: null,
    hypothesis: null,
    mechanism: null,
    attribution: null,
    postProfile: null,
    remainingHotspot: null,
  };

  for (let i = 0; i < rest.length; i += 1) {
    const arg = rest[i];
    if (arg === "--slice") opts.slice = requireValue(rest, ++i, arg);
    else if (arg === "--out") opts.outDir = requireValue(rest, ++i, arg);
    else if (arg === "--out-bytes") opts.outBytesPath = resolve(requireValue(rest, ++i, arg));
    else if (arg === "--stdout-bytes") opts.stdoutBytes = true;
    else if (arg === "--expected-sha256") opts.expectedSha256 = requireValue(rest, ++i, arg);
    else if (arg === "--study") opts.study = requireValue(rest, ++i, arg);
    else if (arg === "--backends") {
      opts.backends.push(...splitBackendSpecList(requireValue(rest, ++i, arg)));
    } else if (arg === "--baseline") opts.baseline = requireValue(rest, ++i, arg);
    else if (arg === "--candidate") opts.candidate = requireValue(rest, ++i, arg);
    else if (arg === "--backend") {
      const specVal = requireValue(rest, ++i, arg);
      if (subcommand === "parity" || subcommand === "sweep") {
        opts.backends.push(specVal);
      } else {
        opts.backend = specVal;
      }
    }
    else if (arg === "--case") opts.caseSpec = requireValue(rest, ++i, arg);
    else if (arg === "--kind") {
      const k = requireValue(rest, ++i, arg);
      if (!["repeated", "random", "structured"].includes(k)) {
        throw new Error(`invalid --kind "${k}"; expected repeated|random|structured`);
      }
      opts.kind = k;
    } else if (arg === "--sizes") opts.sizes = parseIntList(requireValue(rest, ++i, arg), arg);
    else if (arg === "--levels" || arg === "--level") {
      opts.levels = parseIntList(requireValue(rest, ++i, arg), arg);
      for (const lv of opts.levels) {
        if (lv < 1 || lv > 10) throw new Error(`invalid compression level ${lv}; expected 1..10`);
      }
    } else if (arg === "--warmup") opts.warmup = parseNonNegInt(requireValue(rest, ++i, arg), arg);
    else if (arg === "--warmup-ms") opts.warmupMs = parseNonNegInt(requireValue(rest, ++i, arg), arg);
    else if (arg === "--repeats") opts.repeats = parsePositiveInt(requireValue(rest, ++i, arg), arg);
    else if (arg === "--passes") opts.passes = parsePositiveInt(requireValue(rest, ++i, arg), arg);
    else if (arg === "--profile-rounds") opts.profileRounds = parsePositiveInt(requireValue(rest, ++i, arg), arg);
    else if (arg === "--profiler") {
      const p = requireValue(rest, ++i, arg);
      if (!["auto", "v8", "perf", "samply"].includes(p)) {
        throw new Error(`invalid --profiler "${p}"; expected auto|v8|perf|samply`);
      }
      opts.profiler = p;
    }
    else if (arg === "--sampling-us") {
      opts.samplingIntervalUs = parsePositiveInt(requireValue(rest, ++i, arg), arg);
      if (opts.samplingIntervalUs < 10) {
        throw new Error("--sampling-us must be >= 10");
      }
    } else if (arg === "--vir-root") opts.virRoot = resolve(requireValue(rest, ++i, arg));
    else if (arg === "--project-dir") opts.projectDir = resolve(requireValue(rest, ++i, arg));
    else if (arg === "--native-bin") opts.nativeBin = resolve(requireValue(rest, ++i, arg));
    else if (arg === "--vir-wasm") opts.virWasm = resolve(requireValue(rest, ++i, arg));
    else if (arg === "--vir-dev-wasm") opts.virDevWasm = resolve(requireValue(rest, ++i, arg));
    else if (arg === "--vir-fallback-irpkg") opts.virFallbackIrpkg = resolve(requireValue(rest, ++i, arg));
    else if (arg === "--vir-probe-irpkg") opts.virProbeIrpkg = resolve(requireValue(rest, ++i, arg));
    else if (arg === "--vir-client-native-wasm") opts.virClientNativeWasm = resolve(requireValue(rest, ++i, arg));
    else if (arg === "--vir-client-native-dev-wasm") opts.virClientNativeDevWasm = resolve(requireValue(rest, ++i, arg));
    else if (arg === "--vir-client-native-irpkg") opts.virClientNativeIrpkg = resolve(requireValue(rest, ++i, arg));
    else if (arg === "--fir-package") opts.firPackage = resolve(requireValue(rest, ++i, arg));
    else if (arg === "--emscripten-package") opts.emscriptenPackage = resolve(requireValue(rest, ++i, arg));
    else if (arg === "--emscripten-profile-package") opts.emscriptenProfilePackage = resolve(requireValue(rest, ++i, arg));
    else if (arg === "--ledger") opts.ledgerPath = resolve(requireValue(rest, ++i, arg));
    else if (arg === "--id") opts.expId = requireValue(rest, ++i, arg);
    else if (arg === "--hypothesis") opts.hypothesis = requireValue(rest, ++i, arg);
    else if (arg === "--mechanism") opts.mechanism = requireValue(rest, ++i, arg);
    else if (arg === "--attribution") opts.attribution = requireValue(rest, ++i, arg);
    else if (arg === "--post-profile") opts.postProfile = requireValue(rest, ++i, arg);
    else if (arg === "--remaining-hotspot") opts.remainingHotspot = requireValue(rest, ++i, arg);
    else throw new Error(`unknown argument: ${arg}`);
  }
  if (opts.slice !== "lean-zip") {
    throw new Error(`hillclimb v1 currently supports --slice lean-zip (got "${opts.slice}")`);
  }
  return opts;
}

function hostInfo() {
  const cpuList = cpus();
  return {
    hostname: hostname(),
    platform: `${platform()}-${arch()}`,
    cpuModel: cpuList[0]?.model ?? "unknown",
    cpuCount: cpuList.length,
    nodeVersion: process.version,
    v8Version: process.versions.v8,
  };
}

function printHelp() {
  console.log(`Usage: node benchmarks/browser/slices/hillclimb.mjs <subcommand> [options]

Subcommands:
  run      --backend SPEC [--case structured-16k@L6] [--warmup 3] [--repeats 5] [--out-bytes FILE] [--stdout-bytes] [--expected-sha256 HEX]
  parity   (--backends LIST | --backend SPEC ...) [--study quick|suite|scale] --out DIR
  sweep    (--backends LIST | --backend SPEC ...) [--kind structured] [--sizes 1024,4096,16384,65536] [--levels 6] [--warmup 3] [--warmup-ms 250] --out DIR
  compare  --baseline SPEC --candidate SPEC [--case structured-16k@L6] [--passes 6] [--repeats 5] --out DIR
  profile  --backend SPEC [--case structured-16k@L6] [--profile-rounds 20] [--profiler auto|v8|perf|samply] --out DIR

Backend specs:
  native | vir-fallback | vir-client-native | fir-native | emscripten
  Optionally override artifact path with <backend>:/path/to/artifact-or-pkg
  or paired VIR override with vir-fallback:/path/a.wasm,/path/a.irpkg
  (use repeatable --backend SPEC for unambiguous multi-backend lists).

Artifact flags:
  --vir-root PATH
  --native-bin PATH
  --vir-wasm PATH / --vir-dev-wasm PATH / --vir-fallback-irpkg PATH / --vir-probe-irpkg PATH
  --vir-client-native-wasm PATH / --vir-client-native-dev-wasm PATH / --vir-client-native-irpkg PATH
  --fir-package DIR
  --emscripten-package DIR / --emscripten-profile-package DIR

Optional ledger flags (for compare):
  --ledger PATH --id EXP_ID --hypothesis TEXT [--mechanism TEXT] [--attribution TEXT] [--post-profile TEXT] [--remaining-hotspot TEXT]`);
}

async function runSingle(opts) {
  assert.ok(opts.backend, "run requires --backend SPEC");
  const c = parseCaseSpec(opts.caseSpec);
  const inputBytes = makeBenchmarkInput(c.kind, c.bytes);
  const handle = await openLeanZipBackend(opts.backend, opts);
  try {
    const steady = await handle.runSteady(inputBytes, c.level, {
      warmup: opts.warmup,
      repeats: opts.repeats,
    });
    verifyIndependentInflate(steady.bytes, inputBytes, `${handle.label} ${c.id}`);
    const outputSha256 = sha256Bytes(steady.bytes);
    if (opts.expectedSha256) {
      assert.equal(
        outputSha256,
        opts.expectedSha256,
        `${handle.label} ${c.id}: output sha256 ${outputSha256} != expected ${opts.expectedSha256}`,
      );
    }
    if (opts.outBytesPath) {
      await writeFile(opts.outBytesPath, steady.bytes);
    }
    if (opts.stdoutBytes) {
      process.stdout.write(steady.bytes);
      return;
    }
    const samplesMs = steady.samplesNs.map((ns) => ns / 1e6);
    console.log(
      JSON.stringify({
        backend: handle.label,
        case: c.id,
        inputBytes: c.bytes,
        outputBytes: steady.bytes.byteLength,
        outputSha256,
        samplesNs: steady.samplesNs,
        stats: summarizeSamplesMs(samplesMs),
      }),
    );
  } finally {
    await handle.dispose();
  }
}

function assertDistinctBackendSpecs(specs, { minCount = 1, command }) {
  assert.ok(
    specs.length >= minCount,
    `${command} requires at least ${minCount} distinct backend(s)`,
  );
  const seen = new Set();
  for (const s of specs) {
    if (seen.has(s)) {
      throw new Error(`${command}: duplicate backend label "${s}"; pass distinct backend specs`);
    }
    seen.add(s);
  }
}

async function runParity(opts) {
  assert.ok(opts.outDir, "parity requires --out DIR");
  assertDistinctBackendSpecs(opts.backends, { minCount: 2, command: "parity" });
  const outDir = await ensureFreshOutDir(opts.outDir);
  const slice = JSON.parse(await readFile(join(slicesRoot, "lean-zip/slice.json"), "utf8"));
  const study = slice.studies[opts.study];
  assert.ok(Array.isArray(study) && study.length > 0, `unknown study: ${opts.study}`);

  const handles = [];
  try {
    for (const spec of opts.backends) {
      handles.push(await openLeanZipBackend(spec, opts));
    }
    const cases = [];
    for (const s of study) {
      const inputBytes = makeBenchmarkInput(s.kind, s.bytes);
      const inputSha256 = sha256Bytes(inputBytes);
      for (const level of s.levels) {
        cases.push({
          id: `${s.id}@L${level}`,
          kind: s.kind,
          bytes: s.bytes,
          level,
          inputBytes,
          inputSha256,
        });
      }
    }

    const referenceByCase = new Map();
    const results = [];
    for (const c of cases) {
      const perBackend = {};
      for (const h of handles) {
        const res = await h.runOnce(c.inputBytes, c.level);
        verifyIndependentInflate(res.bytes, c.inputBytes, `${h.label} ${c.id}`);
        const outSha = sha256Bytes(res.bytes);
        if (!referenceByCase.has(c.id)) {
          referenceByCase.set(c.id, { bytes: res.bytes, sha256: outSha, producer: h.label });
        } else {
          const ref = referenceByCase.get(c.id);
          assert.deepEqual(
            res.bytes,
            ref.bytes,
            `parity mismatch on ${c.id}: ${h.label} (${outSha}) != ${ref.producer} (${ref.sha256})`,
          );
        }
        perBackend[h.label] = {
          passed: true,
          outputBytes: res.bytes.byteLength,
          outputSha256: outSha,
          firstCallMs: round(res.elapsedNs / 1e6, 3),
        };
      }
      results.push({
        caseId: c.id,
        inputBytes: c.bytes,
        inputSha256: c.inputSha256,
        level: c.level,
        expectedSha256: referenceByCase.get(c.id).sha256,
        backends: perBackend,
      });
    }

    const doc = {
      schemaVersion: "lean-vir.hillclimb-parity/v1",
      createdAt: new Date().toISOString(),
      slice: opts.slice,
      study: opts.study,
      passed: true,
      casesChecked: results.length,
      host: hostInfo(),
      backends: handles.map((h) => h.identity),
      results,
    };
    await writeFile(join(outDir, "parity-result.json"), `${JSON.stringify(doc, null, 2)}\n`);
    console.log(JSON.stringify(doc, null, 2));
  } finally {
    for (const h of handles) await h.dispose();
  }
}

async function warmupBackendOnLargest(handle, largestCase, { minCalls, targetMs, maxCalls = 200 }) {
  if (minCalls === 0 && targetMs === 0) return { calls: 0, elapsedMs: 0 };
  if (handle.id === "native") {
    // Native runs each case in a fresh process, so runSteady applies per-call
    // warmup inside each process directly.
    return { calls: minCalls, elapsedMs: 0, note: "per-process native warmup" };
  }
  const t0 = performance.now();
  let calls = 0;
  while (calls < minCalls || (performance.now() - t0 < targetMs && calls < maxCalls)) {
    await handle.runOnce(largestCase.inputBytes, largestCase.level);
    calls += 1;
  }
  return { calls, elapsedMs: round(performance.now() - t0, 2) };
}

async function runSweep(opts) {
  assert.ok(opts.outDir, "sweep requires --out DIR");
  assertDistinctBackendSpecs(opts.backends, { minCount: 1, command: "sweep" });
  if (new Set(opts.sizes).size !== opts.sizes.length) {
    throw new Error(`sweep: duplicate values in --sizes (${opts.sizes.join(",")}); pass unique sizes`);
  }
  if (new Set(opts.levels).size !== opts.levels.length) {
    throw new Error(`sweep: duplicate values in --levels (${opts.levels.join(",")}); pass unique levels`);
  }
  const outDir = await ensureFreshOutDir(opts.outDir);

  const handles = [];
  try {
    for (const spec of opts.backends) {
      handles.push(await openLeanZipBackend(spec, opts));
    }
    const crossBackendParityChecked = handles.length >= 2;

    const cases = [];
    const seenCaseIds = new Set();
    for (const bytes of opts.sizes) {
      const inputBytes = makeBenchmarkInput(opts.kind, bytes);
      const inputSha256 = sha256Bytes(inputBytes);
      const labelBytes = bytes >= 1024 && bytes % 1024 === 0 ? `${bytes / 1024}k` : `${bytes}B`;
      for (const level of opts.levels) {
        const id = `${opts.kind}-${labelBytes}@L${level}`;
        if (seenCaseIds.has(id)) {
          throw new Error(`sweep: duplicate case ID "${id}"`);
        }
        seenCaseIds.add(id);
        cases.push({
          id,
          kind: opts.kind,
          bytes,
          level,
          inputBytes,
          inputSha256,
        });
      }
    }

    // Warm up each backend on the largest case first to avoid cold JIT skewing small sizes.
    const largestCase = cases.reduce((best, cur) => (cur.bytes > best.bytes ? cur : best), cases[0]);
    const warmupSummary = {};
    for (const h of handles) {
      warmupSummary[h.label] = await warmupBackendOnLargest(h, largestCase, {
        minCalls: opts.warmup,
        targetMs: opts.warmupMs,
      });
    }

    const measurements = [];
    const referenceByCase = new Map();

    for (const c of cases) {
      for (const h of handles) {
        const steady = await h.runSteady(c.inputBytes, c.level, {
          warmup: opts.warmup,
          repeats: opts.repeats,
        });
        verifyIndependentInflate(steady.bytes, c.inputBytes, `${h.label} ${c.id}`);
        const outSha = sha256Bytes(steady.bytes);
        if (!referenceByCase.has(c.id)) {
          referenceByCase.set(c.id, { bytes: steady.bytes, sha256: outSha, producer: h.label });
        } else {
          const ref = referenceByCase.get(c.id);
          assert.deepEqual(
            steady.bytes,
            ref.bytes,
            `sweep parity mismatch on ${c.id}: ${h.label} != ${ref.producer}`,
          );
        }
        const samplesMs = steady.samplesNs.map((ns) => ns / 1e6);
        const stats = summarizeSamplesMs(samplesMs);
        measurements.push({
          backend: h.label,
          backendKind: h.id,
          caseId: c.id,
          kind: c.kind,
          inputBytes: c.bytes,
          inputSha256: c.inputSha256,
          level: c.level,
          outputBytes: steady.bytes.byteLength,
          outputSha256: outSha,
          inflateVerified: true,
          parityPassed: crossBackendParityChecked ? true : null,
          verificationMode: crossBackendParityChecked ? "cross-backend-exact+inflate" : "inflate-only",
          allRepeatsValidated: steady.allRepeatsValidated === true,
          validationScope: steady.allRepeatsValidated === true ? "every-repeat" : "last-repeat-only",
          samplesNs: steady.samplesNs,
          stats,
          throughputMiBps: throughputMiBps(c.bytes, stats.medianMs),
        });
      }
    }

    const nativeMedianByCase = new Map();
    for (const m of measurements) {
      if (m.backendKind === "native") nativeMedianByCase.set(m.caseId, m.stats.medianMs);
    }
    for (const m of measurements) {
      const nat = nativeMedianByCase.get(m.caseId);
      m.ratioVsNative = nat && nat > 0 ? round(m.stats.medianMs / nat, 2) : null;
    }

    const scaling = [];
    for (const h of handles) {
      for (const level of opts.levels) {
        const pts = measurements
          .filter((m) => m.backend === h.label && m.level === level)
          .map((m) => ({ bytes: m.inputBytes, medianMs: m.stats.medianMs }));
        scaling.push({
          backend: h.label,
          level,
          ...fitScalingExponent(pts),
        });
      }
    }

    const backendVerifications = {};
    for (const h of handles) {
      backendVerifications[h.label] = await h.verifyIdentity();
    }
    const driftDetected = Object.values(backendVerifications).some((v) => v.drifted);
    const identityCheck = {
      schema_version: "lean-vir.hillclimb-identity-check/v1",
      checked_post_run: true,
      drift_detected: driftDetected,
      backends: backendVerifications,
      all_outputs_validated: measurements.every((m) =>
        crossBackendParityChecked ? m.parityPassed === true : m.inflateVerified === true,
      ),
      all_repeats_validated: measurements.every((m) => m.allRepeatsValidated === true),
      harness_error: driftDetected ? "artifact identity drifted during sweep" : null,
    };

    const boundaryNote = crossBackendParityChecked
      ? "Timing boundary note: `native` times pure `deflateRaw` in-process (`IO.monoNanosNow`), while Wasm backends (`emscripten`, `fir-native`, `vir-*`) include JS<->Wasm input/output ByteArray copy + call overhead. All outputs passed cross-backend byte-exact parity and independent `zlib.inflateRawSync`."
      : "Timing boundary note: single-backend sweep; outputs passed independent `zlib.inflateRawSync` only (cross-backend byte-exact parity requires >= 2 distinct backends). `native` times pure `deflateRaw` in-process (`IO.monoNanosNow`), while Wasm backends include JS<->Wasm copy + call overhead.";

    const bundle = {
      schemaVersion: "lean-vir.hillclimb-sweep/v1",
      createdAt: new Date().toISOString(),
      slice: opts.slice,
      kind: opts.kind,
      sizes: opts.sizes,
      levels: opts.levels,
      warmup: opts.warmup,
      warmupMs: opts.warmupMs,
      warmupSummary,
      repeats: opts.repeats,
      crossBackendParityChecked,
      host: hostInfo(),
      backends: handles.map((h) => h.identity),
      identityCheck,
      measurements,
      scaling,
      boundaryNote,
      note: "Single-machine parametric sweep; use `compare` (balanced AB/BA with >= 6 passes) for before/after landing decisions.",
    };

    const mdLines = [
      `# lean-zip Parametric Scalability Sweep (${opts.kind})`,
      "",
      `> ${boundaryNote}`,
      "",
      "| Case | Backend | Median (ms) | IQR (ms) | MiB/s | vs Native* | Verification |",
      "| --- | --- | ---: | ---: | ---: | ---: | --- |",
      ...measurements.map(
        (m) =>
          `| \`${m.caseId}\` | \`${m.backend}\` | ${m.stats.medianMs} | ${m.stats.iqrMs} | ${m.throughputMiBps ?? "-"} | ${m.ratioVsNative ? `${m.ratioVsNative}×` : "-"} | ${m.parityPassed === true ? "PASS (exact+inflate)" : "INFLATE-ONLY"} |`,
      ),
      "",
      "## Empirical Scaling Exponents (`time ~ bytes^alpha`)",
      "",
      "| Backend | Level | Points | Exponent alpha | Tail alpha | R^2 | Status |",
      "| --- | ---: | ---: | ---: | ---: | ---: | --- |",
      ...scaling.map(
        (s) =>
          `| \`${s.backend}\` | L${s.level} | ${s.points} | ${s.exponent ?? "withheld"} | ${s.tailExponent ?? "-"} | ${s.rSquared ?? "-"} | ${s.superlinearWarning === true ? "SUPERLINEAR (>1.30)" : s.superlinearWarning === "unknown" ? "unknown (low R^2)" : "ok"} |`,
      ),
      "",
    ];
    const markdown = mdLines.join("\n");
    await writeSweepBundle(outDir, bundle, markdown, { allowExisting: true });
    if (driftDetected) {
      throw new Error(`artifact identity drifted during sweep (see ${join(outDir, "identity-check.json")})`);
    }
    console.log(markdown);
    console.log(`Saved sweep bundle to ${outDir}`);
  } finally {
    for (const h of handles) await h.dispose();
  }
}

async function runCompare(opts) {
  assert.ok(opts.outDir, "compare requires --out DIR");
  assert.ok(opts.baseline, "compare requires --baseline SPEC");
  assert.ok(opts.candidate, "compare requires --candidate SPEC");
  assert.ok(
    Number.isInteger(opts.passes) && opts.passes >= 2 && opts.passes % 2 === 0,
    "--passes must be an even integer >= 2 for balanced AB/BA order (>= 6 required for a directional verdict)",
  );

  const outDir = await ensureFreshOutDir(opts.outDir);
  const c = parseCaseSpec(opts.caseSpec);
  const inputBytes = makeBenchmarkInput(c.kind, c.bytes);
  const inputSha256 = sha256Bytes(inputBytes);

  let baseline = null;
  let candidate = null;
  try {
    baseline = await openLeanZipBackend(opts.baseline, opts);
    candidate = await openLeanZipBackend(opts.candidate, opts);

    // Warmup & initial semantic gate
    const baseWarm = await baseline.runSteady(inputBytes, c.level, {
      warmup: opts.warmup,
      repeats: 1,
    });
    const candWarm = await candidate.runSteady(inputBytes, c.level, {
      warmup: opts.warmup,
      repeats: 1,
    });
    verifyIndependentInflate(baseWarm.bytes, inputBytes, `baseline ${c.id}`);
    verifyIndependentInflate(candWarm.bytes, inputBytes, `candidate ${c.id}`);
    assert.deepEqual(
      candWarm.bytes,
      baseWarm.bytes,
      `semantic mismatch during warmup on ${c.id}: candidate differs from baseline`,
    );
    const expectedSha256 = sha256Bytes(baseWarm.bytes);

    const runs = [];
    const baselinePassNs = [];
    const candidatePassNs = [];
    let sequence = 0;

    for (let pass = 1; pass <= opts.passes; pass += 1) {
      const order = pass % 2 === 1 ? ["baseline", "candidate"] : ["candidate", "baseline"];
      const passResults = {};
      for (let slotIdx = 0; slotIdx < order.length; slotIdx += 1) {
        const role = order[slotIdx];
        const handle = role === "baseline" ? baseline : candidate;
        sequence += 1;
        // Native runs a fresh child process per pass, so always pass opts.warmup to native.
        const passWarmup = handle.id === "native" ? opts.warmup : 0;
        const steady = await handle.runSteady(inputBytes, c.level, {
          warmup: passWarmup,
          repeats: opts.repeats,
        });
        const outSha = sha256Bytes(steady.bytes);
        assert.equal(outSha, expectedSha256, `parity drift on pass ${pass} (${role})`);
        const medNs = Math.round(median(steady.samplesNs));
        passResults[role] = medNs;
        runs.push({
          sequence,
          phase: "measured",
          pass,
          slot: slotIdx === 0 ? "first" : "second",
          order: pass % 2 === 1 ? "AB" : "BA",
          label: role,
          backend: handle.label,
          elapsed_ns: medNs,
          repeats: opts.repeats,
          raw_samples_ns: steady.samplesNs,
          status: "ok",
          validated: true,
          all_repeats_validated: steady.allRepeatsValidated === true,
          validation_scope: steady.allRepeatsValidated === true ? "every-repeat" : "last-repeat-only",
          output_sha256: outSha,
        });
      }
      baselinePassNs.push(passResults.baseline);
      candidatePassNs.push(passResults.candidate);
    }

    // Real post-run identity re-hash check on both sides
    const [baseVerify, candVerify] = await Promise.all([
      baseline.verifyIdentity(),
      candidate.verifyIdentity(),
    ]);
    const driftDetected = baseVerify.drifted || candVerify.drifted;
    const identityCheck = {
      schema_version: "lean-vir.hillclimb-identity-check/v1",
      checked_post_run: true,
      drift_detected: driftDetected,
      baseline_identity_sha256: baseline.identity.identitySha256,
      candidate_identity_sha256: candidate.identity.identitySha256,
      baseline_verification: baseVerify,
      candidate_verification: candVerify,
      input_sha256: inputSha256,
      all_outputs_validated: runs.every((r) => r.validated === true),
      harness_error: driftDetected ? "artifact identity drifted during comparison" : null,
    };

    const summary = summarizePairedComparison(baselinePassNs, candidatePassNs);
    if (driftDetected) {
      summary.verdict = "inconclusive";
      summary.reason = "artifact identity drifted during run (see identity-check.json)";
    }

    const bundle = {
      schemaVersion: "lean-vir.hillclimb-compare/v1",
      createdAt: new Date().toISOString(),
      slice: opts.slice,
      caseInfo: {
        id: c.id,
        kind: c.kind,
        bytes: c.bytes,
        level: c.level,
        inputSha256,
        expectedOutputSha256: expectedSha256,
      },
      schedule: {
        order: "AB/BA",
        passes: opts.passes,
        warmup: opts.warmup,
        repeatsPerPass: opts.repeats,
      },
      host: hostInfo(),
      baseline: baseline.identity,
      candidate: candidate.identity,
      identityCheck,
      summary,
      runs,
    };

    await writeCompareBundle(outDir, bundle, { allowExisting: true });

    if (opts.ledgerPath) {
      const ledgerRecord = {
        id: opts.expId ?? `compare-${Date.now()}`,
        status: summary.verdict === "inconclusive" ? "inconclusive" : "measuring",
        measured_verdict: summary.verdict,
        hypothesis: opts.hypothesis ?? `Compare ${candidate.label} against ${baseline.label} on ${c.id}`,
        mechanism: opts.mechanism ?? null,
        representative_workload: { slice: opts.slice, case: c.id, repeatsPerPass: opts.repeats },
        focused_workload: null,
        baseline: baseline.identity,
        candidate: candidate.identity,
        inputs: [{ id: c.id, bytes: c.bytes, sha256: inputSha256 }],
        measurement: {
          host: hostInfo().hostname,
          node: process.version,
          warmups: opts.warmup,
          repetitions: opts.passes,
          order: "AB/BA",
        },
        endpoint: { expected: `sha256:${expectedSha256}`, observed: `sha256:${expectedSha256}` },
        attribution: opts.attribution ?? null,
        results: {
          raw: outDir,
          review_manifest: join(outDir, "review-input.json"),
          observations_jsonl: join(outDir, "observations.jsonl"),
          paired_savings_ns: summary.paired_savings_ns,
          summary: {
            median_reduction_pct: summary.median_reduction_pct,
            median_paired_reduction_pct: summary.median_paired_reduction_pct,
            ci95_reduction_pct: summary.ci95_reduction_pct,
            sign_test_p: summary.sign_test_p,
            speedup_ratio: summary.speedupRatio,
          },
        },
        correctness: [
          {
            command: `hillclimb compare --case ${c.id} (byte-exact + zlib.inflateRawSync)`,
            outcome: "passed",
          },
        ],
        post_profile: opts.postProfile ?? null,
        remaining_hotspot: opts.remainingHotspot ?? null,
        decision: `measured (${summary.verdict}): ${summary.reason} (investigator confirmation pending)`,
      };
      await appendExperimentLedger(opts.ledgerPath, ledgerRecord);
    }

    if (driftDetected) {
      throw new Error(`artifact identity drift detected during comparison (see ${join(outDir, "identity-check.json")})`);
    }

    console.log(JSON.stringify({ outDir, case: c.id, summary }, null, 2));
  } finally {
    if (baseline) await baseline.dispose();
    if (candidate) await candidate.dispose();
  }
}

async function runProfile(opts) {
  assert.ok(opts.outDir, "profile requires --out DIR");
  assert.ok(opts.backend, "profile requires --backend SPEC");
  const outDir = await ensureFreshOutDir(opts.outDir);
  const c = parseCaseSpec(opts.caseSpec);
  const inputBytes = makeBenchmarkInput(c.kind, c.bytes);
  const inputSha256 = sha256Bytes(inputBytes);

  const handle = await openLeanZipBackend(opts.backend, opts, { forProfile: true });
  try {
    const pre = await handle.runOnce(inputBytes, c.level);
    verifyIndependentInflate(pre.bytes, inputBytes, `pre-profile ${handle.label} ${c.id}`);
    const expectedSha256 = sha256Bytes(pre.bytes);

    let capture;
    if (handle.profileMode === "native") {
      if (opts.profiler === "v8") {
        throw new Error(
          `--profiler v8 is not compatible with native backend "${handle.label}"; use auto|perf|samply`,
        );
      }
      const profiler = opts.profiler === "auto" ? "perf" : opts.profiler;
      const outBytesPath = join(outDir, "verified-output.raw");
      const cmd = await handle.prepareNativeProfileCommand(inputBytes, c.level, {
        warmup: opts.warmup,
        repeats: opts.profileRounds,
        outBytesPath,
      });
      capture = await captureNativeProfile({
        outDir,
        command: cmd.command,
        args: cmd.args,
        cwd: cmd.cwd,
        profiler,
      });
      const postBytes = new Uint8Array(await readFile(outBytesPath));
      assert.equal(sha256Bytes(postBytes), expectedSha256, "post-profile native output sha256 mismatch");
    } else {
      if (opts.profiler === "perf" || opts.profiler === "samply") {
        throw new Error(
          `--profiler ${opts.profiler} is not compatible with Wasm backend "${handle.label}"; use auto|v8`,
        );
      }
      await handle.runSteady(inputBytes, c.level, { warmup: opts.warmup, repeats: 1 });
      let lastBytes = null;
      capture = await captureV8CpuProfile({
        outDir,
        samplingIntervalUs: opts.samplingIntervalUs,
        sidecarPath: handle.sidecarPath,
        expectedWasmSha256: handle.identity.wasmSha256 ?? null,
        expectedWasmBytes: handle.identity.wasmBytes ?? null,
        runSteadyLoop: async () => {
          for (let r = 0; r < opts.profileRounds; r += 1) {
            const res = await handle.runOnce(inputBytes, c.level);
            lastBytes = res.bytes;
          }
          return { rounds: opts.profileRounds };
        },
      });
      assert.ok(lastBytes instanceof Uint8Array, "profile steady loop produced no output bytes");
      const postSha = sha256Bytes(lastBytes);
      assert.equal(postSha, expectedSha256, "post-profile output sha256 mismatch");
      capture.steadyObservation.verifiedSha256 = postSha;
    }

    const report = {
      schemaVersion: "lean-vir.hillclimb-profile/v1",
      createdAt: new Date().toISOString(),
      diagnosticOnly: true,
      note: "Diagnostic attribution capture only; do not use profiled elapsed times as headline performance evidence.",
      slice: opts.slice,
      caseInfo: {
        id: c.id,
        kind: c.kind,
        bytes: c.bytes,
        level: c.level,
        inputSha256,
        verifiedOutputSha256: expectedSha256,
      },
      rounds: opts.profileRounds,
      host: hostInfo(),
      backend: handle.identity,
      capture,
    };
    await writeFile(join(outDir, "profile-summary.json"), `${JSON.stringify(report, null, 2)}\n`);
    console.log(
      JSON.stringify(
        {
          outDir,
          backend: handle.label,
          case: c.id,
          profiler: capture.profiler,
          quality: capture.summary?.quality ?? "native",
          wasmSelfSamples: capture.summary?.wasmSelfSamples ?? null,
          buckets: capture.summary?.buckets ?? null,
          topSelf: (capture.summary?.topSelf ?? []).slice(0, 10),
        },
        null,
        2,
      ),
    );
  } finally {
    await handle.dispose();
  }
}

async function main() {
  const opts = parseCli(process.argv.slice(2));
  if (opts.help) {
    printHelp();
    return;
  }
  if (opts.subcommand === "run") await runSingle(opts);
  else if (opts.subcommand === "parity") await runParity(opts);
  else if (opts.subcommand === "sweep") await runSweep(opts);
  else if (opts.subcommand === "compare") await runCompare(opts);
  else if (opts.subcommand === "profile") await runProfile(opts);
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  main().catch((error) => {
    console.error(error instanceof Error ? error.stack : error);
    process.exitCode = 1;
  });
}
