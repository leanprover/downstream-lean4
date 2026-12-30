#!/usr/bin/env node
/**
 * Compiler hill-climbing CLI over bench-slice/v1 workloads (`lean-zip`, `prettyM`, `illuminate`).
 *
 * Subcommands:
 *   run      Single-backend driver for lean-profile-skill compare_commands.py / check_outputs.py
 *   parity   Verify exact byte-for-byte parity across >= 2 distinct implementations
 *   sweep    Parametric scalability sweep (sizes/levels or sizes/widths) + scaling exponent alpha
 *   compare  Order-balanced AB/BA comparison + lean-profile-review-alpha bundle / ledger
 *   profile  Isolated diagnostic CPU profiling (V8 inspector or perf/samply)
 */
import assert from "node:assert/strict";
import { cpus, hostname, platform, arch } from "node:os";
import { readFile, writeFile } from "node:fs/promises";
import { dirname, join, resolve } from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath } from "node:url";

import { resolveSliceArtifacts } from "./lib/artifact-discovery.mjs";
import {
  sha256,
  splitBackendSpecList,
  summarizePhaseTimings,
} from "./lib/backend-common.mjs";
import {
  appendExperimentLedger,
  ensureFreshOutDir,
  evaluateRunEligibility,
  renderReviewBundle,
  resolveBuildReviewScript,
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
} from "./lib/stats.mjs";
import { createConLecheDriver } from "./con-leche/driver.mjs";
import { parseConLecheCaseSpec } from "./con-leche/vectors.mjs";
import { createIlluminateDriver } from "./illuminate/driver.mjs";
import { parseIlluminateCaseSpec } from "./illuminate/vectors.mjs";
import { createLeanZipDriver, parseLeanZipCaseSpec } from "./lean-zip/driver.mjs";
import { createPrettyMDriver } from "./prettyM/driver.mjs";
import { parsePrettyMCaseSpec } from "./prettyM/vectors.mjs";

const slicesRoot = dirname(fileURLToPath(import.meta.url));

const SLICE_DRIVER_FACTORIES = Object.freeze({
  "lean-zip": createLeanZipDriver,
  prettyM: createPrettyMDriver,
  illuminate: createIlluminateDriver,
  "con-leche": createConLecheDriver,
});

/**
 * Scoped RAII helper for acquiring and disposing 1..N backend handles.
 * Disposes every acquired handle in reverse order even after partial
 * acquisition failure or if an earlier disposer throws, and never allows a
 * disposal error to mask a primary error from `body` or `openFn`.
 */
export async function withHandles(specs, openFn, body) {
  const handles = [];
  let hasPrimaryError = false;
  let primaryError;
  let result;
  try {
    for (const spec of specs) {
      handles.push(await openFn(spec));
    }
    result = await body(handles);
  } catch (error) {
    hasPrimaryError = true;
    primaryError = error;
  } finally {
    const disposeErrors = [];
    for (let i = handles.length - 1; i >= 0; i -= 1) {
      const h = handles[i];
      if (h && typeof h.dispose === "function") {
        try {
          await h.dispose();
        } catch (disposeError) {
          disposeErrors.push(disposeError);
        }
      }
    }
    if (hasPrimaryError) {
      throw primaryError;
    }
    if (disposeErrors.length === 1) {
      throw disposeErrors[0];
    }
    if (disposeErrors.length > 1) {
      throw new AggregateError(disposeErrors, "multiple backend disposal failures");
    }
  }
  return result;
}

export function countDistinctImplementations(handles) {
  return new Set(
    handles.map((h) => h.identity.executionFingerprint ?? h.identity.identitySha256),
  ).size;
}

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

export function parseCaseSpec(spec, slice = "lean-zip") {
  if (slice === "prettyM") {
    return parsePrettyMCaseSpec(spec);
  }
  if (slice === "illuminate") {
    return parseIlluminateCaseSpec(spec);
  }
  if (slice === "con-leche") {
    return parseConLecheCaseSpec(spec);
  }
  return parseLeanZipCaseSpec(spec);
}

export function getSliceDriver(sliceId) {
  const factory = SLICE_DRIVER_FACTORIES[sliceId];
  if (!factory) {
    throw new Error(
      `unsupported --slice "${sliceId}"; expected ${Object.keys(SLICE_DRIVER_FACTORIES).join("|")}`,
    );
  }
  return factory();
}

export function parseCli(argv) {
  const [subcommand, ...rest] = argv;
  if (!subcommand || ["-h", "--help"].includes(subcommand)) {
    return { help: true };
  }
  if (!["run", "parity", "sweep", "compare", "profile", "check-env"].includes(subcommand)) {
    throw new Error(
      `unknown subcommand "${subcommand}"; expected run|parity|sweep|compare|profile|check-env`,
    );
  }
  const opts = {
    subcommand,
    slice: "lean-zip",
    timingPhase: "total",
    outDir: null,
    outBytesPath: null,
    stdoutBytes: false,
    expectedSha256: null,
    study: null,
    backends: [],
    baseline: null,
    candidate: null,
    backend: null,
    caseSpec: null,
    kind: null,
    sizes: null,
    levels: null,
    widths: null,
    warmup: 3,
    warmupMs: 250,
    repeats: 5,
    passes: 6,
    profileRounds: 20,
    profiler: "auto",
    samplingIntervalUs: 100,
    // Artifact discovery roots and explicit paths
    virRoot: resolve(slicesRoot, "../../.."),
    artifactsDir: null,
    firRoot: null,
    conLecheDir: null,
    projectDir: null,
    nativeBin: null,
    virWasm: null,
    virDevWasm: null,
    virIrpkg: null,
    virFallbackIrpkg: null,
    virProbeIrpkg: null,
    virClientNativeWasm: null,
    virClientNativeDevWasm: null,
    virClientNativeIrpkg: null,
    firPackage: null,
    firRuntime: null,
    emscriptenPackage: null,
    emscriptenProfilePackage: null,
    // Optional lean-profile-skill HTML review rendering
    profileSkillDir: null,
    renderReview: false,
    plots: false,
    // Optional experiment ledger metadata
    ledgerPath: null,
    expId: null,
    hypothesis: null,
    mechanism: null,
    attribution: null,
    postProfile: null,
    remainingHotspot: null,
  };

  const requireNonEmptyPathFlag = (flag, value) => {
    if (value.trim() === "") {
      throw new Error(`${flag} requires a non-empty path`);
    }
    return resolve(value);
  };

  for (let i = 0; i < rest.length; i += 1) {
    const arg = rest[i];
    if (arg === "--slice") opts.slice = requireValue(rest, ++i, arg);
    else if (arg === "--timing-phase") opts.timingPhase = requireValue(rest, ++i, arg);
    else if (arg === "--out") opts.outDir = requireValue(rest, ++i, arg);
    else if (arg === "--out-bytes") opts.outBytesPath = resolve(requireValue(rest, ++i, arg));
    else if (arg === "--stdout-bytes") opts.stdoutBytes = true;
    else if (arg === "--expected-sha256") opts.expectedSha256 = requireValue(rest, ++i, arg);
    else if (arg === "--study") opts.study = requireValue(rest, ++i, arg);
    else if (arg === "--backends") {
      const parsed = splitBackendSpecList(requireValue(rest, ++i, arg));
      if (parsed.length === 0) {
        throw new Error("--backends requires at least one backend name");
      }
      opts.backends.push(...parsed);
    } else if (arg === "--baseline") opts.baseline = requireValue(rest, ++i, arg);
    else if (arg === "--candidate") opts.candidate = requireValue(rest, ++i, arg);
    else if (arg === "--backend") {
      const specVal = requireValue(rest, ++i, arg);
      if (subcommand === "parity" || subcommand === "sweep" || subcommand === "check-env") {
        opts.backends.push(specVal);
      } else {
        opts.backend = specVal;
      }
    } else if (arg === "--case") opts.caseSpec = requireValue(rest, ++i, arg);
    else if (arg === "--kind") opts.kind = requireValue(rest, ++i, arg);
    else if (arg === "--sizes") opts.sizes = parseIntList(requireValue(rest, ++i, arg), arg);
    else if (arg === "--levels" || arg === "--level") {
      opts.levels = parseIntList(requireValue(rest, ++i, arg), arg);
      for (const lv of opts.levels) {
        if (lv < 1 || lv > 10) throw new Error(`invalid compression level ${lv}; expected 1..10`);
      }
    } else if (arg === "--widths" || arg === "--width") {
      opts.widths = parseIntList(requireValue(rest, ++i, arg), arg);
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
    } else if (arg === "--sampling-us") {
      opts.samplingIntervalUs = parsePositiveInt(requireValue(rest, ++i, arg), arg);
      if (opts.samplingIntervalUs < 10) throw new Error("--sampling-us must be >= 10");
    } else if (arg === "--vir-root") opts.virRoot = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--artifacts-dir") opts.artifactsDir = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--fir-root") opts.firRoot = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--con-leche-dir") opts.conLecheDir = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--project-dir") opts.projectDir = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--native-bin") opts.nativeBin = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--vir-wasm") opts.virWasm = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--vir-dev-wasm") opts.virDevWasm = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--vir-irpkg") opts.virIrpkg = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--vir-fallback-irpkg") opts.virFallbackIrpkg = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--vir-probe-irpkg") opts.virProbeIrpkg = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--vir-client-native-wasm") opts.virClientNativeWasm = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--vir-client-native-dev-wasm") opts.virClientNativeDevWasm = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--vir-client-native-irpkg") opts.virClientNativeIrpkg = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--fir-package") opts.firPackage = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--fir-runtime") opts.firRuntime = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--emscripten-package") opts.emscriptenPackage = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--emscripten-profile-package") opts.emscriptenProfilePackage = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--profile-skill-dir") opts.profileSkillDir = requireNonEmptyPathFlag(arg, requireValue(rest, ++i, arg));
    else if (arg === "--render-review") opts.renderReview = true;
    else if (arg === "--plots") opts.plots = true;
    else if (arg === "--ledger") opts.ledgerPath = resolve(requireValue(rest, ++i, arg));
    else if (arg === "--id") opts.expId = requireValue(rest, ++i, arg);
    else if (arg === "--hypothesis") opts.hypothesis = requireValue(rest, ++i, arg);
    else if (arg === "--mechanism") opts.mechanism = requireValue(rest, ++i, arg);
    else if (arg === "--attribution") opts.attribution = requireValue(rest, ++i, arg);
    else if (arg === "--post-profile") opts.postProfile = requireValue(rest, ++i, arg);
    else if (arg === "--remaining-hotspot") opts.remainingHotspot = requireValue(rest, ++i, arg);
    else throw new Error(`unknown argument: ${arg}`);
  }

  const driver = getSliceDriver(opts.slice);
  const supportedPhases = driver.supportedTimingPhases ?? ["total"];
  if (!supportedPhases.includes(opts.timingPhase)) {
    throw new Error(
      `--timing-phase "${opts.timingPhase}" is not supported for --slice ${opts.slice}; expected ${supportedPhases.join("|")}`,
    );
  }
  if (subcommand === "profile" && opts.timingPhase !== "total") {
    throw new Error(
      `--timing-phase ${opts.timingPhase} is not valid for profile (CPU profiling captures full call stacks and separates js_host vs wasm_* buckets automatically)`,
    );
  }
  if ((subcommand === "parity" || subcommand === "check-env") && opts.timingPhase !== "total") {
    throw new Error(
      `--timing-phase ${opts.timingPhase} is not valid for ${subcommand}`,
    );
  }
  if (opts.plots && !opts.renderReview) {
    throw new Error("--plots requires --render-review");
  }
  if (opts.renderReview && !["compare", "sweep"].includes(subcommand)) {
    throw new Error(`--render-review is only valid for compare and sweep (not ${subcommand})`);
  }
  if (opts.slice !== "lean-zip" && opts.levels !== null) {
    throw new Error(`--levels/--level is only valid for --slice lean-zip (not --slice ${opts.slice})`);
  }
  if (opts.slice !== "prettyM" && opts.widths !== null) {
    throw new Error(`--widths/--width is only valid for --slice prettyM (not --slice ${opts.slice})`);
  }
  if (opts.slice !== "con-leche" && opts.conLecheDir !== null) {
    throw new Error(`--con-leche-dir is only valid for --slice con-leche (not --slice ${opts.slice})`);
  }
  if (!["illuminate", "con-leche"].includes(opts.slice) && opts.firRuntime !== null) {
    throw new Error(
      `--fir-runtime is only valid for --slice illuminate|con-leche (not --slice ${opts.slice}; ${opts.slice} uses its FIR package's bundled adapter)`,
    );
  }
  opts.caseSpec = opts.caseSpec ?? driver.defaultCase;
  opts.kind = opts.kind ?? driver.defaultKind;
  if (!driver.validKinds.includes(opts.kind)) {
    throw new Error(
      `invalid --kind "${opts.kind}" for --slice ${opts.slice}; expected ${driver.validKinds.join("|")}`,
    );
  }
  opts.study = opts.study ?? driver.defaultStudy;
  opts.sizes =
    opts.sizes ??
    (driver.defaultSizesForKind ? driver.defaultSizesForKind(opts.kind) : driver.defaultSizes);
  if (opts.slice === "lean-zip") {
    opts.levels = opts.levels ?? driver.defaultParams;
  } else if (opts.slice === "prettyM") {
    opts.widths = opts.widths ?? driver.defaultParams;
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

Slices (--slice):
  lean-zip (default)  Backends: native | vir-fallback | vir-client-native | fir-native | emscripten
                      Cases: <repeated|random|structured>-<N[B|k|m]>@L<1..10> (default structured-16k@L6)
                      Timing phases: --timing-phase total (default) | execute (pure deflateRaw on native/vir/fir-native; bridge-inclusive Wasm call on emscripten)
  prettyM             Backends: native | vir | fir-native | emscripten
                      Cases: <nested|fill|deep>-<N>@W<width> or canonical vector name (default nested-256@W80; deep <= 256)
                      Timing phases: --timing-phase total (default) | execute (isolates Wasm compute from JS marshaling)
  illuminate          Backends: native | vir | fir-native | emscripten
                      Cases: <badge|grid|ring>-<N> (default grid-48; count <= 2048)
                      Timing phases: --timing-phase total (default) | execute (isolates Wasm compute from JS decoding)
  con-leche           Backends: native | vir-client-native | fir-native | emscripten
                      Cases: 30 pinned e2e fixtures from leanprover/con-leche@441d63e4 (default prop_proj; --kind scale|quick|suite)
                      Timing phases: --timing-phase total (default) | execute (isolates steady-state checkNdjsonCode from JS ByteArray marshaling)

Subcommands:
  check-env [--slice S] [--artifacts-dir DIR] [--fir-root DIR] [--vir-root DIR] [--backends LIST]
  run       [--slice S] [--timing-phase total|execute] --backend SPEC [--case SPEC] [--warmup 3] [--repeats 5] [--out-bytes FILE] [--stdout-bytes] [--expected-sha256 HEX]
  parity    [--slice S] (--backends LIST | --backend SPEC ...) [--study quick|suite|scale] --out DIR
  sweep     [--slice S] [--timing-phase total|execute] (--backends LIST | --backend SPEC ...) [--kind K] [--sizes LIST] [--levels LIST | --widths LIST] [--warmup 3] [--warmup-ms 250] [--render-review [--plots]] --out DIR
  compare   [--slice S] [--timing-phase total|execute] --baseline SPEC --candidate SPEC [--case SPEC] [--passes 6] [--repeats 5] [--expected-sha256 HEX] [--render-review [--plots]] --out DIR
  profile   [--slice S] --backend SPEC [--case SPEC] [--profile-rounds 20] [--profiler auto|v8|perf|samply] --out DIR

Backend specs:
  Optionally override artifact path with <backend>:/path/to/artifact-or-pkg
  or paired VIR override with vir:/path/a.wasm,/path/a.irpkg (or vir-fallback:...).
  Use repeatable --backend SPEC for unambiguous multi-backend lists.

Artifact discovery & explicit flags:
  --vir-root PATH / --artifacts-dir DIR / --fir-root DIR / --con-leche-dir DIR (con-leche only)
  --native-bin PATH
  --vir-wasm PATH / --vir-dev-wasm PATH / --vir-irpkg PATH / --vir-fallback-irpkg PATH / --vir-probe-irpkg PATH
  --vir-client-native-wasm PATH / --vir-client-native-dev-wasm PATH / --vir-client-native-irpkg PATH
  --fir-package DIR / --fir-runtime PATH (illuminate & con-leche only)
  --emscripten-package DIR / --emscripten-profile-package DIR

Review rendering & ledger flags:
  --render-review [--plots] [--profile-skill-dir PATH] (uses LEAN_PROFILE_SKILL_DIR if omitted)
  --ledger PATH --id EXP_ID --hypothesis TEXT [--mechanism TEXT] [--attribution TEXT] [--post-profile TEXT] [--remaining-hotspot TEXT]`);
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

export async function runCheckEnv(opts, { silent = false } = {}) {
  const { report } = resolveSliceArtifacts(opts.slice, opts);
  const known = Object.keys(report.backends);
  const seenRequested = new Set();
  const requested = (opts.backends ?? []).map((spec) => {
    if (typeof spec !== "string" || spec.trim() === "") {
      throw new Error("check-env --backends requires non-empty backend names");
    }
    if (spec.includes(":")) {
      throw new Error(
        `check-env --backends expects plain backend names without :path overrides (got "${spec}"); pass explicit artifact flags instead`,
      );
    }
    if (!known.includes(spec)) {
      throw new Error(
        `check-env: unknown ${opts.slice} backend "${spec}"; expected ${known.join(", ")}`,
      );
    }
    if (seenRequested.has(spec)) {
      throw new Error(`check-env: duplicate backend "${spec}"; pass unique backend names`);
    }
    seenRequested.add(spec);
    return spec;
  });
  const missingBackends = requested.filter((k) => !report.backends[k].ready);
  const result = {
    ...report,
    ...(requested.length > 0
      ? {
          requestedBackends: requested,
          allRequestedReady: missingBackends.length === 0,
          missingBackends,
        }
      : {}),
  };
  if (!silent) {
    console.log(JSON.stringify(result, null, 2));
  }
  if (missingBackends.length > 0) {
    throw new Error(
      `check-env: requested ${opts.slice} backend(s) not ready: ${missingBackends.join(", ")}`,
    );
  }
  return result;
}

async function runSingle(opts) {
  assert.ok(opts.backend, "run requires --backend SPEC");
  const resolvedOpts = resolveSliceArtifacts(opts.slice, opts).opts;
  const driver = getSliceDriver(resolvedOpts.slice);
  const c = driver.makeCaseFromSpec(resolvedOpts.caseSpec, resolvedOpts);
  await withHandles(
    [resolvedOpts.backend],
    (spec) => driver.openBackend(spec, resolvedOpts),
    async ([handle]) => {
      const steady = await handle.runSteadyCase(c, {
        warmup: opts.warmup,
        repeats: opts.repeats,
      });
      const ver = driver.verifyResult(steady, c, `${handle.label} ${c.id}`);
      const outputSha256 = sha256(steady.bytes);
      let semanticOracleChecked = ver.semanticOracleChecked;
      if (opts.expectedSha256) {
        assert.equal(
          outputSha256,
          opts.expectedSha256,
          `${handle.label} ${c.id}: output sha256 ${outputSha256} != expected ${opts.expectedSha256}`,
        );
        semanticOracleChecked = true;
      }
      if (opts.outBytesPath) {
        await writeFile(opts.outBytesPath, steady.bytes, { flag: "wx" });
      }
      if (opts.stdoutBytes) {
        process.stdout.write(steady.bytes);
        return;
      }
      const samplesMs = steady.samplesNs.map((ns) => ns / 1e6);
      console.log(
        JSON.stringify({
          slice: opts.slice,
          timingPhase: opts.timingPhase,
          backend: handle.label,
          case: c.id,
          inputSize: c.size,
          ...(c.nodeCount !== undefined ? { nodeCount: c.nodeCount } : {}),
          inputBytes: c.bytes,
          outputBytes: steady.bytes.byteLength,
          outputSha256,
          semanticOracleChecked,
          timingBoundary: handle.timingBoundary ?? null,
          ...(steady.phaseTimings ? { phaseTimings: steady.phaseTimings } : {}),
          samplesNs: steady.samplesNs,
          stats: summarizeSamplesMs(samplesMs),
        }),
      );
    },
  );
}

async function runParity(opts) {
  assert.ok(opts.outDir, "parity requires --out DIR");
  assertDistinctBackendSpecs(opts.backends, { minCount: 2, command: "parity" });
  const resolvedOpts = resolveSliceArtifacts(opts.slice, opts).opts;
  const driver = getSliceDriver(resolvedOpts.slice);
  // Build & validate cases BEFORE creating --out or opening handles.
  const cases = await driver.buildParityCases(resolvedOpts.study, resolvedOpts);

  await withHandles(
    resolvedOpts.backends,
    (spec) => driver.openBackend(spec, resolvedOpts),
    async (handles) => {
      const distinctImplementations = countDistinctImplementations(handles);
      if (distinctImplementations < 2) {
        throw new Error(
          `parity requires at least 2 distinct backend implementations (got ${handles.length} labels resolving to ${distinctImplementations} execution fingerprint); pass distinct backends or artifacts`,
        );
      }

      const outDir = await ensureFreshOutDir(opts.outDir);
      const referenceByCase = new Map();
      const results = [];
      for (const c of cases) {
        const perBackend = {};
        for (const h of handles) {
          const res = await h.runOnceCase(c);
          driver.verifyResult(res, c, `${h.label} ${c.id}`);
          const outSha = sha256(res.bytes);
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
          inputSize: c.size,
          ...(c.nodeCount !== undefined ? { nodeCount: c.nodeCount } : {}),
          inputBytes: c.bytes,
          inputSha256: c.inputSha256,
          ...(c.level !== undefined ? { level: c.level } : {}),
          ...(c.width !== undefined ? { width: c.width } : {}),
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
        distinctImplementations,
        casesChecked: results.length,
        host: hostInfo(),
        backends: handles.map((h) => h.identity),
        results,
      };
      await writeFile(join(outDir, "parity-result.json"), `${JSON.stringify(doc, null, 2)}\n`);
      console.log(JSON.stringify(doc, null, 2));
    },
  );
}

async function warmupBackendOnLargest(handle, largestCase, { minCalls, targetMs, maxCalls = 200 }) {
  if (minCalls === 0 && targetMs === 0) return { calls: 0, elapsedMs: 0 };
  if (handle.id === "native") {
    return { calls: minCalls, elapsedMs: 0, note: "per-process native warmup" };
  }
  const t0 = performance.now();
  let calls = 0;
  while (calls < minCalls || (performance.now() - t0 < targetMs && calls < maxCalls)) {
    await handle.runOnceCase(largestCase);
    calls += 1;
  }
  return { calls, elapsedMs: round(performance.now() - t0, 2) };
}

export async function runSweep(opts, { driverOverride = null } = {}) {
  assert.ok(opts.outDir, "sweep requires --out DIR");
  assertDistinctBackendSpecs(opts.backends, { minCount: 1, command: "sweep" });
  const skillDir = opts.profileSkillDir ?? process.env.LEAN_PROFILE_SKILL_DIR ?? null;
  if (opts.renderReview) {
    // Fail closed BEFORE creating --out or opening handles if build_review.py is missing.
    resolveBuildReviewScript(skillDir);
  }
  const resolvedOpts = driverOverride ? opts : resolveSliceArtifacts(opts.slice, opts).opts;
  const driver = driverOverride ?? getSliceDriver(resolvedOpts.slice);
  const params = driver.getParams(resolvedOpts);
  if (
    Array.isArray(resolvedOpts.sizes) &&
    new Set(resolvedOpts.sizes).size !== resolvedOpts.sizes.length
  ) {
    throw new Error(`sweep: duplicate values in --sizes (${resolvedOpts.sizes.join(",")}); pass unique sizes`);
  }
  if (new Set(params).size !== params.length) {
    throw new Error(
      `sweep: duplicate values in ${driver.paramFlagName} (${params.join(",")}); pass unique values`,
    );
  }
  // Build & validate cases BEFORE creating --out or opening handles.
  const cases = driver.buildSweepCases(resolvedOpts);

  return await withHandles(
    resolvedOpts.backends,
    (spec) => driver.openBackend(spec, resolvedOpts),
    async (handles) => {
      const outDir = await ensureFreshOutDir(opts.outDir);
      const distinctImplementations = countDistinctImplementations(handles);
      const crossBackendParityChecked = distinctImplementations >= 2;

      const largestCase = cases.reduce((best, cur) => (cur.size > best.size ? cur : best), cases[0]);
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
          const steady = await h.runSteadyCase(c, {
            warmup: opts.warmup,
            repeats: opts.repeats,
          });
          const ver = driver.verifyResult(steady, c, `${h.label} ${c.id}`);
          const outSha = sha256(steady.bytes);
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
          const tp = driver.throughput(c, stats.medianMs);
          const semanticOracleChecked = crossBackendParityChecked || ver.semanticOracleChecked;
          const verificationMode = crossBackendParityChecked
            ? opts.slice === "lean-zip"
              ? "cross-backend-exact+inflate"
              : "cross-backend-exact"
            : opts.slice === "lean-zip"
              ? "inflate-only"
              : ver.semanticOracleChecked
                ? "golden-oracle"
                : "structure-only-unvalidated";
          measurements.push({
            backend: h.label,
            backendKind: h.id,
            caseId: c.id,
            kind: c.kind,
            inputSize: c.size,
            ...(c.nodeCount !== undefined ? { nodeCount: c.nodeCount } : {}),
            ...(c.requestBytes !== undefined
              ? { requestBytes: c.requestBytes, inputBytes: c.requestBytes }
              : { inputBytes: c.bytes }),
            inputSha256: c.inputSha256,
            ...(c.level !== undefined ? { level: c.level } : {}),
            ...(c.width !== undefined ? { width: c.width } : {}),
            ...(c.expectedVerdict !== undefined
              ? { expectedVerdict: c.expectedVerdict, expectedLabel: c.expectedLabel }
              : {}),
            param: c.param,
            outputBytes: steady.bytes.byteLength,
            outputSha256: outSha,
            inflateVerified: opts.slice === "lean-zip",
            structureChecked: ver.structureChecked,
            semanticOracleChecked,
            selfVerified: semanticOracleChecked,
            parityPassed: crossBackendParityChecked ? true : null,
            verificationMode,
            allRepeatsValidated: steady.allRepeatsValidated === true,
            validationScope: steady.allRepeatsValidated === true ? "every-repeat" : "last-repeat-only",
            ...(steady.phaseTimings ? { phaseTimings: steady.phaseTimings } : {}),
            samplesNs: steady.samplesNs,
            stats,
            throughput: tp,
            ...(opts.slice === "lean-zip" || opts.slice === "con-leche"
              ? { throughputMiBps: tp }
              : opts.slice === "prettyM"
                ? { throughputNodesPerSec: tp }
                : { throughputElementsPerSec: tp }),
          });
        }
      }

      // Anchor ratioVsNative on the literal "native" label if present, else first native backend.
      const nativeAnchorLabel =
        handles.find((h) => h.label === "native")?.label ??
        handles.find((h) => h.id === "native")?.label ??
        null;
      const nativeMedianByCase = new Map();
      if (nativeAnchorLabel) {
        for (const m of measurements) {
          if (m.backend === nativeAnchorLabel) nativeMedianByCase.set(m.caseId, m.stats.medianMs);
        }
      }
      for (const m of measurements) {
        const nat = nativeMedianByCase.get(m.caseId);
        m.ratioVsNative = nat && nat > 0 ? round(m.stats.medianMs / nat, 2) : null;
      }

      const controlledInputFamily = driver.controlledInputFamily !== false;
      const scalingOmittedReason = controlledInputFamily
        ? null
        : (driver.scalingOmittedReason ?? "mixed corpus without a controlled scaling parameter");
      const scaling = [];
      if (controlledInputFamily) {
        for (const h of handles) {
          for (const param of params) {
            const pts = measurements
              .filter((m) => m.backend === h.label && m.param === param)
              .map((m) => ({ bytes: m.nodeCount ?? m.inputSize, medianMs: m.stats.medianMs }));
            scaling.push({
              backend: h.label,
              ...(opts.slice === "lean-zip"
                ? { level: param }
                : opts.slice === "prettyM"
                  ? { width: param }
                  : opts.slice === "illuminate"
                    ? { scene: param }
                    : { study: param }),
              param,
              ...fitScalingExponent(pts),
            });
          }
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
        all_outputs_validated: measurements.every((m) => m.semanticOracleChecked === true),
        all_repeats_validated: measurements.every((m) => m.allRepeatsValidated === true),
        harness_error: driftDetected ? "artifact identity drifted during sweep" : null,
      };

      const eligibility = evaluateRunEligibility({ identityCheck });
      const boundaryNote = driver.timingBoundaryNote(crossBackendParityChecked, opts.timingPhase);
      const passLabel =
        opts.slice === "lean-zip"
          ? "PASS (exact+inflate)"
          : opts.slice === "con-leche"
            ? "PASS (verdict agreement)"
            : "PASS (exact)";
      const verificationCell = (m) => {
        if (eligibility.invalidated) return `INVALIDATED (${eligibility.reason})`;
        if (m.parityPassed === true) return passLabel;
        if (m.verificationMode === "inflate-only") return "INFLATE-ONLY";
        if (m.verificationMode === "golden-oracle") {
          return opts.slice === "con-leche" ? "PASS (golden verdict)" : "PASS (golden-oracle)";
        }
        return "STRUCTURE-ONLY (UNVALIDATED)";
      };

      const bundle = {
        schemaVersion: "lean-vir.hillclimb-sweep/v1",
        createdAt: new Date().toISOString(),
        slice: opts.slice,
        timingPhase: opts.timingPhase,
        controlledInputFamily,
        ...(scalingOmittedReason ? { scalingOmittedReason } : {}),
        sizeUnit: driver.sizeUnit,
        scaleUnit: driver.scaleUnitForKind(opts.kind),
        singleBackendVerificationLabel: driver.singleBackendVerificationLabel,
        kind: opts.kind,
        sizes: opts.sizes ?? cases.map((c) => c.size),
        ...(opts.slice === "lean-zip"
          ? { levels: opts.levels }
          : opts.slice === "prettyM"
            ? { widths: opts.widths }
            : {}),
        warmup: opts.warmup,
        warmupMs: opts.warmupMs,
        warmupSummary,
        repeats: opts.repeats,
        distinctImplementations,
        crossBackendParityChecked,
        nativeAnchorLabel,
        host: hostInfo(),
        backends: handles.map((h) => h.identity),
        identityCheck,
        measurements,
        scaling: !controlledInputFamily
          ? []
          : eligibility.invalidated
            ? scaling.map((s) => ({
                ...s,
                exponent: null,
                tailExponent: null,
                unreliableFit: true,
                superlinearWarning: "unknown",
                note: `withheld (${eligibility.reason})`,
              }))
            : scaling,
        boundaryNote,
        note: controlledInputFamily
          ? "Single-machine parametric sweep; use `compare` (balanced AB/BA with >= 6 passes) for before/after landing decisions."
          : "Single-machine mixed-corpus sweep (scaling exponents omitted); use `compare` (balanced AB/BA with >= 6 passes) for before/after landing decisions.",
      };

      const hasPhaseTimings = measurements.some((m) => Boolean(m.phaseTimings));
      const phaseSection = hasPhaseTimings
        ? [
            "## Phase Breakdown (medians, ms)",
            "",
            "| Case | Backend | Marshal (ms) | Execute (ms) | Decode (ms) | Total (ms) |",
            "| --- | --- | ---: | ---: | ---: | ---: |",
            ...measurements.map((m) => {
              const p = m.phaseTimings;
              return `| \`${m.caseId}\` | \`${m.backend}\` | ${p?.marshalMs ?? "-"} | ${p?.executeMs ?? "-"} | ${p?.decodeMs ?? "-"} | ${p?.totalMs ?? "-"} |`;
            }),
            "",
          ]
        : [];

      const hasExpectedVerdict = measurements.some((m) => m.expectedVerdict !== undefined);
      const tableHeader = hasExpectedVerdict
        ? `| Case | Bytes | Expected Verdict | Backend | Median (ms) | IQR (ms) | ${driver.throughputHeader} | vs Native* | Verification |`
        : `| Case | Backend | Median (ms) | IQR (ms) | ${driver.throughputHeader} | vs Native* | Verification |`;
      const tableDivider = hasExpectedVerdict
        ? "| --- | ---: | --- | --- | ---: | ---: | ---: | ---: | --- |"
        : "| --- | --- | ---: | ---: | ---: | ---: | --- |";
      const tableRows = measurements.map((m) =>
        hasExpectedVerdict
          ? `| \`${m.caseId}\` | ${m.inputBytes} | \`${m.expectedVerdict}=${m.expectedLabel}\` | \`${m.backend}\` | ${m.stats.medianMs} | ${m.stats.iqrMs} | ${m.throughput ?? "-"} | ${m.ratioVsNative ? `${m.ratioVsNative}×` : "-"} | ${verificationCell(m)} |`
          : `| \`${m.caseId}\` | \`${m.backend}\` | ${m.stats.medianMs} | ${m.stats.iqrMs} | ${m.throughput ?? "-"} | ${m.ratioVsNative ? `${m.ratioVsNative}×` : "-"} | ${verificationCell(m)} |`,
      );

      const scalingSection = controlledInputFamily
        ? [
            `## Empirical Scaling Exponents (\`time ~ ${driver.sizeUnit}^alpha\`)`,
            "",
            `| Backend | ${driver.paramHeader} | Points | Exponent alpha | Tail alpha | R^2 | Status |`,
            "| --- | ---: | ---: | ---: | ---: | ---: | --- |",
            ...bundle.scaling.map(
              (s) =>
                `| \`${s.backend}\` | ${driver.formatParam(s.param)} | ${s.points} | ${eligibility.invalidated ? "withheld (drift)" : (s.exponent ?? "withheld")} | ${eligibility.invalidated ? "-" : (s.tailExponent ?? "-")} | ${s.rSquared ?? "-"} | ${eligibility.invalidated ? "INVALIDATED (drift)" : s.superlinearWarning === true ? "SUPERLINEAR (>1.30)" : s.superlinearWarning === "unknown" ? "unknown (low R^2)" : "ok"} |`,
            ),
            "",
          ]
        : [
            `> Scaling exponents omitted: ${scalingOmittedReason}.`,
            "",
          ];

      const phaseHeading = opts.timingPhase === "total" ? "" : `, phase=${opts.timingPhase}`;
      const sweepHeading = controlledInputFamily
        ? `# ${opts.slice} Parametric Scalability Sweep (${opts.kind}${phaseHeading})`
        : `# ${opts.slice} Corpus Sweep (${opts.kind}${phaseHeading})`;
      const mdLines = [
        sweepHeading,
        "",
        ...(eligibility.invalidated
          ? [
              `> [!CAUTION]`,
              `> **INVALIDATED (${eligibility.reason}):** ${eligibility.harnessError ?? "artifact identity drifted during run"}. All review observations are excluded and scaling exponents are withheld.`,
              "",
            ]
          : []),
        `> ${boundaryNote}`,
        "",
        tableHeader,
        tableDivider,
        ...tableRows,
        "",
        ...phaseSection,
        ...scalingSection,
      ];
      const markdown = mdLines.join("\n");
      await writeSweepBundle(outDir, bundle, markdown, { allowExisting: true });
      let reviewHtml = null;
      if (opts.renderReview) {
        reviewHtml = renderReviewBundle({
          manifestPath: join(outDir, "review-input.json"),
          outDir: join(outDir, "review"),
          skillDir,
          plots: opts.plots,
        }).indexHtml;
      }
      if (driftDetected) {
        throw new Error(`artifact identity drifted during sweep (see ${join(outDir, "identity-check.json")})`);
      }
      if (!driverOverride) {
        console.log(markdown);
        console.log(`Saved sweep bundle to ${outDir}`);
        if (reviewHtml) {
          console.log(`Rendered HTML review to ${reviewHtml}`);
        }
      }
      return { outDir, bundle, markdown, reviewHtml };
    },
  );
}

export async function runCompare(opts, { driverOverride = null } = {}) {
  assert.ok(opts.outDir, "compare requires --out DIR");
  assert.ok(opts.baseline, "compare requires --baseline SPEC");
  assert.ok(opts.candidate, "compare requires --candidate SPEC");
  assert.ok(
    Number.isInteger(opts.passes) && opts.passes >= 2 && opts.passes % 2 === 0,
    "--passes must be an even integer >= 2 for balanced AB/BA order (>= 6 required for a directional verdict)",
  );

  const skillDir = opts.profileSkillDir ?? process.env.LEAN_PROFILE_SKILL_DIR ?? null;
  if (opts.renderReview) {
    // Fail closed BEFORE creating --out or opening handles if build_review.py is missing.
    resolveBuildReviewScript(skillDir);
  }
  const resolvedOpts = driverOverride ? opts : resolveSliceArtifacts(opts.slice, opts).opts;
  const timingPhase = resolvedOpts.timingPhase ?? "total";
  const driver = driverOverride ?? getSliceDriver(resolvedOpts.slice);
  // Validate case BEFORE creating --out or opening handles.
  const c = driver.makeCaseFromSpec(resolvedOpts.caseSpec, resolvedOpts);

  return await withHandles(
    [resolvedOpts.baseline, resolvedOpts.candidate],
    (spec) => driver.openBackend(spec, { ...resolvedOpts, timingPhase }),
    async ([baseline, candidate]) => {
      const outDir = await ensureFreshOutDir(opts.outDir);
      const distinctImplementations = countDistinctImplementations([baseline, candidate]);
      const crossBackendParityChecked = distinctImplementations >= 2;

      // Warmup & initial semantic gate
      const baseWarm = await baseline.runSteadyCase(c, { warmup: opts.warmup, repeats: 1 });
      const candWarm = await candidate.runSteadyCase(c, { warmup: opts.warmup, repeats: 1 });
      const baseVer = driver.verifyResult(baseWarm, c, `baseline ${c.id}`);
      const candVer = driver.verifyResult(candWarm, c, `candidate ${c.id}`);
      assert.deepEqual(
        candWarm.bytes,
        baseWarm.bytes,
        `semantic mismatch during warmup on ${c.id}: candidate differs from baseline`,
      );
      const expectedSha256 = sha256(baseWarm.bytes);
      if (opts.expectedSha256) {
        assert.equal(
          expectedSha256,
          opts.expectedSha256,
          `warmup ${c.id}: output sha256 ${expectedSha256} != expected ${opts.expectedSha256}`,
        );
      }

      const driverOracleChecked =
        baseVer.semanticOracleChecked === true && candVer.semanticOracleChecked === true;
      const independentOracleChecked = driverOracleChecked || Boolean(opts.expectedSha256);
      const semanticOracleChecked = crossBackendParityChecked || independentOracleChecked;
      const verificationMode = crossBackendParityChecked
        ? opts.slice === "lean-zip"
          ? "cross-backend-exact+inflate"
          : "cross-backend-exact"
        : opts.slice === "lean-zip"
          ? "inflate-only"
          : independentOracleChecked
            ? driverOracleChecked
              ? "golden-oracle"
              : "expected-sha256-oracle"
            : "structure-only-unvalidated";

      const runs = [];
      const baselinePassNs = [];
      const candidatePassNs = [];
      const baselinePhaseSamples = [];
      const candidatePhaseSamples = [];
      let sequence = 0;

      for (let pass = 1; pass <= opts.passes; pass += 1) {
        const order = pass % 2 === 1 ? ["baseline", "candidate"] : ["candidate", "baseline"];
        const passResults = {};
        for (let slotIdx = 0; slotIdx < order.length; slotIdx += 1) {
          const role = order[slotIdx];
          const handle = role === "baseline" ? baseline : candidate;
          sequence += 1;
          const passWarmup = handle.id === "native" ? opts.warmup : 0;
          const steady = await handle.runSteadyCase(c, {
            warmup: passWarmup,
            repeats: opts.repeats,
          });
          const outSha = sha256(steady.bytes);
          assert.equal(outSha, expectedSha256, `parity drift on pass ${pass} (${role})`);
          const medNs = Math.round(median(steady.samplesNs));
          passResults[role] = medNs;
          if (steady.phaseTimings) {
            (role === "baseline" ? baselinePhaseSamples : candidatePhaseSamples).push(
              steady.phaseTimings,
            );
          }
          const repeatsValidated = steady.allRepeatsValidated === true || opts.repeats <= 1;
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
            ...(steady.phaseTimings ? { phase_timings: steady.phaseTimings } : {}),
            status: "ok",
            validated: semanticOracleChecked && repeatsValidated,
            semantic_oracle_checked: semanticOracleChecked,
            verification_mode: verificationMode,
            all_repeats_validated: steady.allRepeatsValidated === true,
            validation_scope: steady.allRepeatsValidated === true ? "every-repeat" : "last-repeat-only",
            output_sha256: outSha,
          });
        }
        baselinePassNs.push(passResults.baseline);
        candidatePassNs.push(passResults.candidate);
      }

      const [baseVerify, candVerify] = await Promise.all([
        baseline.verifyIdentity(),
        candidate.verifyIdentity(),
      ]);
      const driftDetected = baseVerify.drifted || candVerify.drifted;
      const identityCheck = {
        schema_version: "lean-vir.hillclimb-identity-check/v1",
        checked_post_run: true,
        drift_detected: driftDetected,
        distinct_implementations: distinctImplementations,
        semantic_oracle_checked: semanticOracleChecked,
        verification_mode: verificationMode,
        timing_phase: timingPhase,
        baseline_identity_sha256: baseline.identity.identitySha256,
        candidate_identity_sha256: candidate.identity.identitySha256,
        baseline_verification: baseVerify,
        candidate_verification: candVerify,
        input_sha256: c.inputSha256,
        all_outputs_validated: runs.every((r) => r.validated === true),
        harness_error: driftDetected ? "artifact identity drifted during comparison" : null,
      };

      const summary = summarizePairedComparison(baselinePassNs, candidatePassNs);
      if (driftDetected) {
        summary.verdict = "inconclusive";
        summary.reason = "artifact identity drifted during run (see identity-check.json)";
      } else if (!semanticOracleChecked) {
        summary.verdict = "inconclusive";
        summary.reason =
          "no semantic oracle (single distinct implementation on generated case without golden trace or --expected-sha256); raw measurements retained for noise analysis only";
      }

      const phaseBreakdown =
        baselinePhaseSamples.length > 0 || candidatePhaseSamples.length > 0
          ? {
              baseline: summarizePhaseTimings(baselinePhaseSamples),
              candidate: summarizePhaseTimings(candidatePhaseSamples),
            }
          : null;

      const bundle = {
        schemaVersion: "lean-vir.hillclimb-compare/v1",
        createdAt: new Date().toISOString(),
        slice: opts.slice,
        timingPhase,
        caseInfo: driver.caseInfoSummary(c, expectedSha256),
        schedule: {
          order: "AB/BA",
          passes: opts.passes,
          warmup: opts.warmup,
          repeatsPerPass: opts.repeats,
        },
        distinctImplementations,
        crossBackendParityChecked,
        semanticOracleChecked,
        verificationMode,
        ...(phaseBreakdown ? { phaseBreakdown } : {}),
        host: hostInfo(),
        baseline: baseline.identity,
        candidate: candidate.identity,
        identityCheck,
        summary,
        runs,
      };

      await writeCompareBundle(outDir, bundle, { allowExisting: true });
      let reviewHtml = null;
      if (opts.renderReview) {
        reviewHtml = renderReviewBundle({
          manifestPath: join(outDir, "review-input.json"),
          outDir: join(outDir, "review"),
          skillDir,
          plots: opts.plots,
        }).indexHtml;
      }

      if (opts.ledgerPath) {
        const ledgerRecord = {
          id: opts.expId ?? `compare-${Date.now()}`,
          status:
            driftDetected || !semanticOracleChecked || summary.verdict === "inconclusive"
              ? "inconclusive"
              : "measuring",
          measured_verdict: summary.verdict,
          hypothesis: opts.hypothesis ?? `Compare ${candidate.label} against ${baseline.label} on ${c.id}`,
          mechanism: opts.mechanism ?? null,
          representative_workload: {
            slice: opts.slice,
            timingPhase,
            case: c.id,
            repeatsPerPass: opts.repeats,
          },
          focused_workload: null,
          baseline: baseline.identity,
          candidate: candidate.identity,
          inputs: [
            {
              id: c.id,
              bytes: c.bytes,
              size: c.size,
              ...(c.nodeCount !== undefined ? { nodeCount: c.nodeCount } : {}),
              sha256: c.inputSha256,
            },
          ],
          measurement: {
            host: hostInfo().hostname,
            node: process.version,
            warmups: opts.warmup,
            repetitions: opts.passes,
            order: "AB/BA",
            timing_phase: timingPhase,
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
              command: driver.correctnessLabel(c),
              outcome: driftDetected
                ? "invalidated_drift"
                : !semanticOracleChecked
                  ? "unvalidated_no_semantic_oracle"
                  : "passed",
            },
          ],
          post_profile: opts.postProfile ?? null,
          remaining_hotspot: opts.remainingHotspot ?? null,
          decision: driftDetected
            ? "invalidated (artifact identity drifted during run)"
            : !semanticOracleChecked
              ? "unvalidated (no semantic oracle; raw measurements retained for noise analysis only)"
              : `measured (${summary.verdict}): ${summary.reason} (investigator confirmation pending)`,
        };
        await appendExperimentLedger(opts.ledgerPath, ledgerRecord);
      }

      if (driftDetected) {
        throw new Error(`artifact identity drift detected during comparison (see ${join(outDir, "identity-check.json")})`);
      }

      const output = {
        outDir,
        slice: opts.slice,
        timingPhase,
        case: c.id,
        verificationMode,
        semanticOracleChecked,
        ...(phaseBreakdown ? { phaseBreakdown } : {}),
        ...(reviewHtml ? { reviewHtml } : {}),
        summary,
      };
      if (!driverOverride) {
        console.log(JSON.stringify(output, null, 2));
      }
      return { ...output, bundle };
    },
  );
}

async function runProfile(opts) {
  assert.ok(opts.outDir, "profile requires --out DIR");
  assert.ok(opts.backend, "profile requires --backend SPEC");
  const resolvedOpts = resolveSliceArtifacts(opts.slice, opts).opts;
  const driver = getSliceDriver(resolvedOpts.slice);
  // Validate case BEFORE creating --out or opening handles.
  const c = driver.makeCaseFromSpec(resolvedOpts.caseSpec, resolvedOpts);

  await withHandles(
    [resolvedOpts.backend],
    (spec) => driver.openBackend(spec, resolvedOpts, { forProfile: true }),
    async ([handle]) => {
      if (handle.profileMode === "native" && opts.profiler === "v8") {
        throw new Error(
          `--profiler v8 is not compatible with native backend "${handle.label}"; use auto|perf|samply`,
        );
      }
      if (handle.profileMode !== "native" && (opts.profiler === "perf" || opts.profiler === "samply")) {
        throw new Error(
          `--profiler ${opts.profiler} is not compatible with Wasm backend "${handle.label}"; use auto|v8`,
        );
      }
      const outDir = await ensureFreshOutDir(opts.outDir);
      const pre = await handle.runOnceCase(c);
      const ver = driver.verifyResult(pre, c, `pre-profile ${handle.label} ${c.id}`);
      const expectedSha256 = sha256(pre.bytes);
      let semanticOracleChecked = ver.semanticOracleChecked;
      if (opts.expectedSha256) {
        assert.equal(expectedSha256, opts.expectedSha256, "pre-profile expected sha256 mismatch");
        semanticOracleChecked = true;
      }

      let capture;
      if (handle.profileMode === "native") {
        const profiler = opts.profiler === "auto" ? "perf" : opts.profiler;
        const outBytesPath = join(outDir, driver.profileOutputFilename);
        const cmd = await handle.prepareNativeProfileCase(c, {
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
        const postBytes = cmd.parseOutputFile
          ? (await cmd.parseOutputFile(outBytesPath)).bytes
          : new Uint8Array(await readFile(outBytesPath));
        assert.equal(sha256(postBytes), expectedSha256, "post-profile native output sha256 mismatch");
      } else {
        await handle.runSteadyCase(c, { warmup: opts.warmup, repeats: 1 });
        const preNormalizedRequest =
          typeof handle.prepareProfileCase === "function" ? handle.prepareProfileCase(c) : null;
        let lastRes = null;
        capture = await captureV8CpuProfile({
          outDir,
          samplingIntervalUs: opts.samplingIntervalUs,
          sidecarPath: handle.sidecarPath,
          expectedWasmSha256: handle.identity.wasmSha256 ?? null,
          expectedWasmBytes: handle.identity.wasmBytes ?? null,
          runSteadyLoop: async () => {
            for (let r = 0; r < opts.profileRounds; r += 1) {
              lastRes = await handle.runOnceCase(c, {
                skipCanonicalBytes: true,
                preNormalizedRequest,
              });
            }
            return { rounds: opts.profileRounds };
          },
        });
        const finalized =
          typeof handle.finalizeProfileResult === "function"
            ? handle.finalizeProfileResult(lastRes)
            : lastRes;
        const lastBytes = finalized?.bytes instanceof Uint8Array ? finalized.bytes : null;
        assert.ok(lastBytes instanceof Uint8Array, "profile steady loop produced no output bytes");
        const postSha = sha256(lastBytes);
        assert.equal(postSha, expectedSha256, "post-profile output sha256 mismatch");
        capture.steadyObservation.verifiedSha256 = postSha;
      }

      const report = {
        schemaVersion: "lean-vir.hillclimb-profile/v1",
        createdAt: new Date().toISOString(),
        diagnosticOnly: true,
        note: "Diagnostic attribution capture only; do not use profiled elapsed times as headline performance evidence.",
        slice: opts.slice,
        semanticOracleChecked,
        caseInfo: {
          ...driver.caseInfoSummary(c, null),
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
            slice: opts.slice,
            backend: handle.label,
            case: c.id,
            profiler: capture.profiler,
            semanticOracleChecked,
            quality: capture.summary?.quality ?? "native",
            wasmSelfSamples: capture.summary?.wasmSelfSamples ?? null,
            buckets: capture.summary?.buckets ?? null,
            topSelf: (capture.summary?.topSelf ?? []).slice(0, 10),
          },
          null,
          2,
        ),
      );
    },
  );
}

async function main() {
  const opts = parseCli(process.argv.slice(2));
  if (opts.help) {
    printHelp();
    return;
  }
  if (opts.subcommand === "check-env") await runCheckEnv(opts);
  else if (opts.subcommand === "run") await runSingle(opts);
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
