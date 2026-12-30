import { execFileSync } from "node:child_process";
import { existsSync, statSync } from "node:fs";
import { appendFile, mkdir, writeFile } from "node:fs/promises";
import { dirname, join, resolve } from "node:path";

function isRegularFile(filePath) {
  if (typeof filePath !== "string" || filePath.trim() === "" || !existsSync(filePath)) {
    return false;
  }
  try {
    return statSync(filePath).isFile();
  } catch {
    return false;
  }
}

/**
 * Validate and locate `lean-profile-skill/scripts/build_review.py` before
 * running benchmarks so `--render-review` fails closed up front.
 */
export function resolveBuildReviewScript(skillDir) {
  if (typeof skillDir !== "string" || skillDir.trim() === "") {
    throw new Error(
      "--render-review requires --profile-skill-dir PATH or LEAN_PROFILE_SKILL_DIR pointing to lean-profile-skill",
    );
  }
  const resolvedDir = resolve(skillDir);
  const scriptPath = join(resolvedDir, "scripts/build_review.py");
  if (!isRegularFile(scriptPath)) {
    throw new Error(
      `--render-review: missing regular file build_review.py at "${scriptPath}" (check --profile-skill-dir or LEAN_PROFILE_SKILL_DIR)`,
    );
  }
  return { skillDir: resolvedDir, scriptPath };
}

/**
 * Render a `lean-profile-review-alpha` bundle into a fresh HTML review
 * directory using `lean-profile-skill/scripts/build_review.py`.
 */
export function renderReviewBundle({ manifestPath, outDir, skillDir, plots = false }) {
  const { scriptPath } = resolveBuildReviewScript(skillDir);
  const resolvedManifest = resolve(manifestPath);
  const resolvedOut = resolve(outDir);
  const args = [scriptPath, resolvedManifest, "--out", resolvedOut];
  if (plots) args.push("--plots");
  execFileSync("python3", args, {
    encoding: "utf8",
    stdio: ["ignore", "pipe", "pipe"],
  });
  const indexHtml = join(resolvedOut, "index.html");
  if (!isRegularFile(indexHtml) || statSync(indexHtml).size === 0) {
    throw new Error(`build_review.py did not produce non-empty regular file ${indexHtml}`);
  }
  return {
    reviewDir: resolvedOut,
    indexHtml,
    builderPath: scriptPath,
  };
}

/**
 * Create a fresh output directory atomically, refusing to overwrite existing
 * evidence (matching lean-profile-skill's no-overwrite rule).
 */
export async function ensureFreshOutDir(outDir, { allowExisting = false } = {}) {
  const resolved = resolve(outDir);
  if (allowExisting) {
    await mkdir(resolved, { recursive: true });
    return resolved;
  }
  await mkdir(dirname(resolved), { recursive: true });
  try {
    await mkdir(resolved);
  } catch (error) {
    if (error && error.code === "EEXIST") {
      throw new Error(
        `refusing to overwrite existing output directory: ${resolved} (pass a fresh --out path)`,
      );
    }
    throw error;
  }
  return resolved;
}

/**
 * Single eligibility decision shared across compare/sweep exporters and
 * Markdown summaries: any artifact identity drift or harness error invalidates
 * every timing observation in the bundle so offline consumers never compute
 * results from drifted artifacts.
 */
export function evaluateRunEligibility(bundle) {
  const idCheck = bundle?.identityCheck ?? null;
  const driftDetected = idCheck?.drift_detected === true;
  const harnessError = idCheck?.harness_error ?? null;
  const invalidated = driftDetected || Boolean(harnessError);
  const reason = driftDetected
    ? "artifact_identity_drift"
    : harnessError
      ? "harness_error"
      : null;
  return { invalidated, driftDetected, harnessError, reason };
}

const RESERVED_REVIEW_IDS = new Set([
  "baselines",
  "datasets",
  "progress",
  "attribution",
  "measurements",
  "evidence",
  "filter",
  "decision-filter",
  "count",
  "toast",
]);

export function safeDatasetId(raw) {
  let cleaned = String(raw)
    .replace(/[^A-Za-z0-9_-]+/g, "-")
    .replace(/^[^A-Za-z]+/, "d-");
  if (!cleaned) cleaned = "dataset";
  if (
    RESERVED_REVIEW_IDS.has(cleaned) ||
    cleaned.startsWith("frame-") ||
    cleaned.startsWith("group-")
  ) {
    cleaned = `d-${cleaned}`;
  }
  return cleaned;
}

/**
 * Build a `lean-profile-review-alpha` manifest + exact observation JSONL
 * directly consumable by `lean-profile-skill/scripts/build_review.py`.
 */
export function buildCompareReviewManifest(bundle, { samplesFile = "observations.jsonl" } = {}) {
  const datasetId = safeDatasetId(`cmp-${bundle.slice}-${bundle.caseInfo.id}`);
  const baselineName = bundle.baseline.label ?? bundle.baseline.backend;
  const candidateName = bundle.candidate.label ?? bundle.candidate.backend;
  const configNames =
    baselineName === candidateName
      ? ["control", "candidate"]
      : [baselineName, candidateName];
  const [controlConfig, candidateConfig] = configNames;

  const eligibility = evaluateRunEligibility(bundle);
  const bundleNoSemanticOracle =
    bundle.semanticOracleChecked === false ||
    bundle.verificationMode === "structure-only-unvalidated";
  const observations = bundle.runs.map((r) => {
    const phase = r.phase === "warmup" ? "warmup" : "measured";
    const isMeasured = phase === "measured";
    const elapsedNs = Math.round(r.elapsed_ns);
    const validTiming = Number.isFinite(elapsedNs) && elapsedNs > 0;
    const unvalidatedRepeatAggregate =
      (r.repeats ?? 1) > 1 &&
      (r.all_repeats_validated === false || r.validation_scope === "last-repeat-only");
    const noSemanticOracle =
      bundleNoSemanticOracle ||
      r.semantic_oracle_checked === false ||
      r.verification_mode === "structure-only-unvalidated";
    const validated = !noSemanticOracle && r.validated === true && !unvalidatedRepeatAggregate;
    const ok = validated && r.status === "ok";
    const included = !eligibility.invalidated && isMeasured && ok && validTiming;
    let excludeReason = "";
    if (isMeasured && !included) {
      if (eligibility.invalidated) excludeReason = eligibility.reason;
      else if (noSemanticOracle) excludeReason = "no_semantic_oracle";
      else if (unvalidatedRepeatAggregate) excludeReason = "unvalidated_repeat_aggregate";
      else if (!ok) excludeReason = "validation_or_execution_error";
      else excludeReason = "non_positive_duration";
    }
    const verificationMode = r.verification_mode ?? bundle.verificationMode ?? null;
    return {
      id: `${r.label}-pass-${r.pass}-seq-${r.sequence}`,
      configuration: r.label === "baseline" ? controlConfig : candidateConfig,
      block: String(r.pass),
      slot: r.slot === "first" ? 1 : 2,
      elapsed_ns: elapsedNs,
      exit_status: r.status === "ok" ? 0 : 1,
      phase,
      outcome: r.status === "ok" ? "completed" : "error",
      validated,
      ...(r.validation_scope ? { validation_scope: r.validation_scope } : {}),
      ...(r.all_repeats_validated !== undefined
        ? { all_repeats_validated: r.all_repeats_validated }
        : {}),
      ...(verificationMode ? { verification_mode: verificationMode } : {}),
      included,
      exclude_reason: excludeReason,
      backend: r.backend,
      output_sha256: validated ? r.output_sha256 : null,
    };
  });

  const measuredObs = observations.filter((o) => o.phase === "measured");
  const allMeasuredValidated =
    measuredObs.length > 0 && measuredObs.every((o) => o.validated === true);
  const baseBoundary = bundle.baseline.timingBoundary ?? null;
  const candBoundary = bundle.candidate.timingBoundary ?? null;
  const routeBoundaryText =
    baseBoundary || candBoundary
      ? `baseline (${controlConfig}): ${baseBoundary ?? "default"}; candidate (${candidateConfig}): ${candBoundary ?? "default"}`
      : "in-process steady-state call duration (median of per-pass repeats) after warmup and exact byte parity check";

  const summaryText = eligibility.invalidated
    ? `INVALIDATED (${eligibility.reason}): ${bundle.schedule.passes}-pass AB/BA comparison on ${bundle.caseInfo.id} — all observations excluded due to ${eligibility.harnessError ?? eligibility.reason}.`
    : bundleNoSemanticOracle
      ? `UNVALIDATED (no_semantic_oracle): ${bundle.schedule.passes}-pass AB/BA comparison on ${bundle.caseInfo.id} — raw measurements retained for noise analysis only; all observations excluded because baseline and candidate share one execution fingerprint with no independent oracle.`
      : `Order-balanced ${bundle.schedule.passes}-pass AB/BA comparison on ${bundle.caseInfo.id} (median reduction ${bundle.summary.median_reduction_pct}%, speedup ${bundle.summary.speedupRatio}x, verdict: ${bundle.summary.verdict}).`;

  const comparisonNote = eligibility.invalidated
    ? `Run invalidated (${eligibility.reason}: ${eligibility.harnessError ?? "artifact identity changed during run"}). Output validation fact: ${allMeasuredValidated ? "outputs matched expected digest" : "not all measured passes validated"}.`
    : bundleNoSemanticOracle
      ? `No semantic oracle (${bundle.verificationMode ?? "structure-only-unvalidated"}): baseline and candidate produced matching outputs (sha256:${bundle.caseInfo.expectedOutputSha256.slice(0, 12)}), establishing repeatability only; all measured observations excluded with no_semantic_oracle.`
      : allMeasuredValidated
        ? bundle.slice === "lean-zip"
          ? `All measured passes verified byte-for-byte identical (sha256:${bundle.caseInfo.expectedOutputSha256.slice(0, 12)}) and checked with zlib.inflateRawSync.`
          : bundle.slice === "con-leche"
            ? `All measured passes agreed on expected verdict ${bundle.caseInfo.expectedVerdict} (${bundle.caseInfo.expectedLabel}, sha256:${bundle.caseInfo.expectedOutputSha256.slice(0, 12)}).`
            : `All measured passes verified byte-for-byte identical (sha256:${bundle.caseInfo.expectedOutputSha256.slice(0, 12)}).`
        : "Not all measured passes were fully validated (see observation validation_scope / exclude_reason).";

  const comparisonDecision = eligibility.invalidated
    ? `Invalidated (${eligibility.reason}): observations excluded; do not use for performance decisions.`
    : bundleNoSemanticOracle
      ? "Unvalidated (no_semantic_oracle): directional verdict withheld; observations excluded from performance decisions."
      : `Measured verdict (${bundle.summary.verdict}): ${bundle.summary.reason}. Leave final acceptance/rejection to investigator review.`;

  const timingPhase = bundle.timingPhase ?? "total";
  const phaseFlag = timingPhase !== "total" ? ` --timing-phase ${timingPhase}` : "";
  const phaseCohort = timingPhase !== "total" ? `; timing_phase=${timingPhase}` : "";
  const manifest = {
    schema: "lean-profile-review-alpha",
    title: `${bundle.slice} AB/BA comparison (${bundle.caseInfo.id}${timingPhase !== "total" ? `, ${timingPhase}` : ""}): ${controlConfig} vs ${candidateConfig}`,
    summary: summaryText,
    datasets: [
      {
        id: datasetId,
        title: `${bundle.slice} ${bundle.caseInfo.id} (${bundle.schedule.order}, ${bundle.schedule.passes} passes × ${bundle.schedule.repeatsPerPass} repeats/pass)`,
        configurations: configNames,
        samples: samplesFile,
        format: "jsonl",
        boundary: routeBoundaryText,
        cohort: `slice=${bundle.slice}; case=${bundle.caseInfo.id}${phaseCohort}; ${bundle.caseInfo.nodeCount !== undefined ? `scale=${bundle.caseInfo.size}; nodes=${bundle.caseInfo.nodeCount}; request_bytes=${bundle.caseInfo.requestBytes}; width=${bundle.caseInfo.width}` : bundle.caseInfo.count !== undefined ? `scene=${bundle.caseInfo.kind}; elements=${bundle.caseInfo.count}` : `input_bytes=${bundle.caseInfo.bytes}; level=${bundle.caseInfo.level}`}; warmups=${bundle.schedule.warmup}`,
        identity: `host=${bundle.host.hostname} (${bundle.host.platform}, node ${bundle.host.nodeVersion}); baseline=${bundle.baseline.identitySha256.slice(0, 12)}; candidate=${bundle.candidate.identitySha256.slice(0, 12)}; input=${bundle.caseInfo.inputSha256.slice(0, 12)}`,
        command: `hillclimb compare --slice ${bundle.slice}${phaseFlag} --baseline ${bundle.baseline.label} --candidate ${bundle.candidate.label} --case ${bundle.caseInfo.id} --passes ${bundle.schedule.passes} --repeats ${bundle.schedule.repeatsPerPass}`,
        expected_exit_status: 0,
      },
    ],
    baselines: [
      {
        id: "baseline-control",
        title: controlConfig,
        note: `Control configuration (${bundle.baseline.kind}, identity ${bundle.baseline.identitySha256.slice(0, 12)}).`,
        dataset: datasetId,
        configuration: controlConfig,
      },
    ],
    comparisons: [
      {
        id: "cmp-primary",
        title: `${bundle.caseInfo.id}: ${controlConfig} -> ${candidateConfig}`,
        note: comparisonNote,
        dataset: datasetId,
        control: controlConfig,
        candidate: candidateConfig,
        decision: comparisonDecision,
      },
    ],
    links: [
      { title: "Full structured compare report (compare.json)", path: "compare.json" },
      { title: "Identity and validation check (identity-check.json)", path: "identity-check.json" },
    ],
  };

  return { manifest, observations };
}

/**
 * Build a `lean-profile-review-alpha` manifest + per-case observation JSONL
 * for a parametric scalability sweep (one dataset per case size/level so
 * `build_review.py` keeps distinct workloads separate).
 */
export function buildSweepReviewManifest(bundle) {
  const eligibility = evaluateRunEligibility(bundle);
  const caseIds = [...new Set(bundle.measurements.map((m) => m.caseId))];
  const datasets = [];
  const baselines = [];
  const comparisons = [];
  const files = new Map();
  const routeBoundaries = (bundle.backends ?? [])
    .filter((b) => b.timingBoundary)
    .map((b) => `${b.label ?? b.backend}: ${b.timingBoundary}`)
    .join("; ");

  for (let idx = 0; idx < caseIds.length; idx += 1) {
    const caseId = caseIds[idx];
    const rows = bundle.measurements.filter((m) => m.caseId === caseId);
    const configs = rows.map((r) => r.backend);
    const datasetId = safeDatasetId(`sweep-${idx}-${caseId}`);
    const samplesFile = `observations-${datasetId}.jsonl`;

    const obs = [];
    for (const row of rows) {
      const noSemanticOracle = row.verificationMode === "structure-only-unvalidated";
      const batchCheckedOk = noSemanticOracle
        ? false
        : row.verificationMode === "inflate-only"
          ? row.inflateVerified === true
          : row.verificationMode === "golden-oracle"
            ? row.semanticOracleChecked === true
            : row.verificationMode === "self-check-only"
              ? row.selfVerified === true
              : row.parityPassed === true;
      const allRepeatsChecked = row.allRepeatsValidated === true;
      for (let s = 0; s < row.samplesNs.length; s += 1) {
        const elapsedNs = Math.round(row.samplesNs[s]);
        const validTiming = Number.isFinite(elapsedNs) && elapsedNs > 0;
        const sampleValidated =
          batchCheckedOk && (allRepeatsChecked || s === row.samplesNs.length - 1);
        const included = !eligibility.invalidated && sampleValidated && validTiming;
        let excludeReason = "";
        if (!included) {
          if (eligibility.invalidated) excludeReason = eligibility.reason;
          else if (noSemanticOracle) excludeReason = "no_semantic_oracle";
          else if (!batchCheckedOk) excludeReason = "validation_failed";
          else if (!sampleValidated) excludeReason = "unvalidated_repeat";
          else excludeReason = "non_positive_duration";
        }
        obs.push({
          id: `${row.backend}-${caseId}-s${s + 1}`,
          configuration: row.backend,
          // Sequential non-interleaved runs must not share cross-backend matched blocks.
          block: `${row.backend}-s${s + 1}`,
          elapsed_ns: elapsedNs,
          exit_status: 0,
          phase: "measured",
          outcome: "completed",
          validated: sampleValidated,
          validation_scope: allRepeatsChecked ? "every-repeat" : "last-repeat-only",
          verification_mode:
            row.verificationMode ?? (row.parityPassed === true ? "cross-backend-exact+inflate" : "unknown"),
          included,
          exclude_reason: excludeReason,
          workload_scale: row.inputSize ?? row.inputBytes,
          ...(row.nodeCount !== undefined ? { input_nodes: row.nodeCount } : {}),
          ...(row.requestBytes !== undefined
            ? { input_bytes: row.requestBytes }
            : row.inputBytes !== undefined
              ? { input_bytes: row.inputBytes }
              : {}),
          ...(row.level !== undefined ? { level: row.level } : {}),
          ...(row.width !== undefined ? { width: row.width } : {}),
          ...(row.expectedVerdict !== undefined
            ? { expected_verdict: row.expectedVerdict, expected_label: row.expectedLabel }
            : {}),
          ...(bundle.slice === "illuminate" ? { scene: row.kind, input_elements: row.inputSize } : {}),
          output_sha256: sampleValidated ? row.outputSha256 : null,
        });
      }
    }
    files.set(samplesFile, `${obs.map((o) => JSON.stringify(o)).join("\n")}\n`);

    const firstRow = rows[0];
    const sizeUnit = bundle.sizeUnit ?? "bytes";
    const paramLabel =
      firstRow.width !== undefined
        ? `W${firstRow.width}`
        : firstRow.level !== undefined
          ? `L${firstRow.level}`
          : String(firstRow.param ?? firstRow.kind ?? "default");
    const sizeValue =
      firstRow.nodeCount ??
      (bundle.slice === "illuminate" ? firstRow.inputSize : (firstRow.inputBytes ?? firstRow.inputSize));
    const singleModeLabel =
      bundle.singleBackendVerificationLabel ?? "inflate-only";
    const paramFlag = bundle.levels
      ? ` --levels ${bundle.levels.join(",")}`
      : bundle.widths
        ? ` --widths ${bundle.widths.join(",")}`
        : "";
    const timingPhase = bundle.timingPhase ?? "total";
    const phaseFlag = timingPhase !== "total" ? ` --timing-phase ${timingPhase}` : "";
    const phaseCohort = timingPhase !== "total" ? `; timing_phase=${timingPhase}` : "";
    const verdictSuffix =
      firstRow.expectedVerdict !== undefined
        ? `, expected verdict=${firstRow.expectedVerdict} (${firstRow.expectedLabel})`
        : "";
    const verdictCohort =
      firstRow.expectedVerdict !== undefined
        ? `; expected_verdict=${firstRow.expectedVerdict}:${firstRow.expectedLabel}`
        : "";
    const verificationBoundary =
      bundle.crossBackendParityChecked === false
        ? `${singleModeLabel}; single distinct implementation`
        : bundle.slice === "lean-zip"
          ? "exact cross-backend byte parity + zlib.inflateRawSync check"
          : bundle.slice === "prettyM"
            ? "exact cross-backend text + ordered style-event parity check"
            : bundle.slice === "con-leche"
              ? "cross-backend verdict agreement + pinned golden-corpus verdict oracle"
              : "exact cross-backend UTF-8 SVG byte parity check";
    datasets.push({
      id: datasetId,
      title: `${bundle.slice} ${caseId} (${sizeValue} ${sizeUnit}, ${paramLabel}${verdictSuffix})`,
      configurations: configs,
      samples: samplesFile,
      format: "jsonl",
      boundary: routeBoundaries
        ? `${verificationBoundary}; per-route boundaries: ${routeBoundaries}`
        : `in-process steady-state call duration after warmup (${verificationBoundary})`,
      cohort: `slice=${bundle.slice}; kind=${bundle.kind}${phaseCohort}${verdictCohort}; scale=${firstRow.inputSize ?? firstRow.inputBytes}; ${firstRow.nodeCount !== undefined ? `nodes=${firstRow.nodeCount}; request_bytes=${firstRow.requestBytes}` : bundle.slice === "illuminate" ? `elements=${firstRow.inputSize}` : `bytes=${firstRow.inputBytes}`}; param=${paramLabel}; warmup=${bundle.warmup}; repeats=${bundle.repeats}`,
      identity: `host=${bundle.host.hostname} (${bundle.host.platform}, node ${bundle.host.nodeVersion}); input=${firstRow.inputSha256.slice(0, 12)}`,
      command: `hillclimb sweep --slice ${bundle.slice}${phaseFlag} --backends ${configs.join(",")} --kind ${bundle.kind} --sizes ${bundle.sizes.join(",")}${paramFlag}`,
      expected_exit_status: 0,
    });

    const anchorConfig =
      bundle.nativeAnchorLabel && configs.includes(bundle.nativeAnchorLabel)
        ? bundle.nativeAnchorLabel
        : configs.includes("native")
          ? "native"
          : (configs.find((c) => c.startsWith("native:")) ?? configs[0]);
    baselines.push({
      id: `base-${idx}`,
      title: `${caseId} (${anchorConfig})`,
      note: eligibility.invalidated
        ? `INVALIDATED (${eligibility.reason}): observations excluded.`
        : `Reference backend for ${caseId}. Sequential sweep (unpaired); use hillclimb compare for AB/BA paired contrasts.`,
      dataset: datasetId,
      configuration: anchorConfig,
    });
  }

  const sizeUnit = bundle.sizeUnit ?? "bytes";
  const scaleUnit = bundle.scaleUnit ?? sizeUnit;
  const sweepPrefix = eligibility.invalidated
    ? `INVALIDATED (${eligibility.reason}) sweep`
    : bundle.crossBackendParityChecked === false
      ? `Single-implementation ${bundle.singleBackendVerificationLabel ?? "inflate-only"} sweep`
      : "Parity-gated sweep";
  const controlledInputFamily = bundle.controlledInputFamily !== false;
  const manifest = {
    schema: "lean-profile-review-alpha",
    title: controlledInputFamily
      ? `${bundle.slice} parametric scalability sweep (${bundle.kind})`
      : `${bundle.slice} corpus benchmark sweep (${bundle.kind})`,
    summary: controlledInputFamily
      ? `${sweepPrefix} across sizes [${bundle.sizes.join(", ")}] ${scaleUnit} and backends [${bundle.backends.map((b) => b.label).join(", ")}].`
      : `${sweepPrefix} across ${caseIds.length} mixed-corpus fixtures (${bundle.kind}) and backends [${bundle.backends.map((b) => b.label).join(", ")}] (scaling exponents omitted: ${bundle.scalingOmittedReason ?? "mixed input family"}).`,
    datasets,
    baselines,
    comparisons,
    links: [
      {
        title: controlledInputFamily
          ? "Full sweep JSON with scaling exponents (sweep.json)"
          : "Full sweep JSON (sweep.json)",
        path: "sweep.json",
      },
      ...(bundle.identityCheck
        ? [{ title: "Post-run artifact identity check (identity-check.json)", path: "identity-check.json" }]
        : []),
      { title: "Markdown summary table (sweep.md)", path: "sweep.md" },
    ],
  };

  return { manifest, files };
}

/**
 * Write a comparison bundle directly consumable by `lean-profile-skill`:
 * - compare.json (full structured comparison & raw samples)
 * - identity-check.json
 * - observations.jsonl (exact lean-profile-review-alpha observation contract)
 * - review-input.json (exact lean-profile-review-alpha manifest for build_review.py)
 */
export async function writeCompareBundle(outDir, bundle, { allowExisting = false } = {}) {
  const dir = await ensureFreshOutDir(outDir, { allowExisting });
  const identityCheck = bundle.identityCheck ?? {
    schema_version: "lean-vir.hillclimb-identity-check/v1",
    checked_post_run: false,
    drift_detected: null,
    baseline_identity_sha256: bundle.baseline.identitySha256,
    candidate_identity_sha256: bundle.candidate.identitySha256,
    input_sha256: bundle.caseInfo.inputSha256,
    all_outputs_validated: bundle.runs.every((r) => r.validated === true),
    harness_error: "post-run identity verification was not provided",
  };
  await writeFile(
    join(dir, "identity-check.json"),
    `${JSON.stringify(identityCheck, null, 2)}\n`,
  );
  await writeFile(join(dir, "compare.json"), `${JSON.stringify(bundle, null, 2)}\n`);

  const { manifest, observations } = buildCompareReviewManifest(bundle);
  await writeFile(
    join(dir, "observations.jsonl"),
    `${observations.map((o) => JSON.stringify(o)).join("\n")}\n`,
  );
  await writeFile(
    join(dir, "review-input.json"),
    `${JSON.stringify(manifest, null, 2)}\n`,
  );
  return dir;
}

/**
 * Write parametric scalability sweep evidence directly consumable by
 * `lean-profile-skill/scripts/build_review.py`:
 * - sweep.json
 * - sweep.md
 * - observations-<datasetId>.jsonl (one per case size/level)
 * - review-input.json (exact lean-profile-review-alpha manifest)
 */
export async function writeSweepBundle(
  outDir,
  bundle,
  markdownTable,
  { allowExisting = false } = {},
) {
  const dir = await ensureFreshOutDir(outDir, { allowExisting });
  if (bundle.identityCheck) {
    await writeFile(
      join(dir, "identity-check.json"),
      `${JSON.stringify(bundle.identityCheck, null, 2)}\n`,
    );
  }
  await writeFile(join(dir, "sweep.json"), `${JSON.stringify(bundle, null, 2)}\n`);
  await writeFile(join(dir, "sweep.md"), markdownTable);

  const { manifest, files } = buildSweepReviewManifest(bundle);
  for (const [filename, content] of files.entries()) {
    await writeFile(join(dir, filename), content);
  }
  await writeFile(
    join(dir, "review-input.json"),
    `${JSON.stringify(manifest, null, 2)}\n`,
  );
  return dir;
}

/**
 * Append a compact lean-profile-skill experiment-record JSONL line.
 */
export async function appendExperimentLedger(ledgerPath, record) {
  const resolved = resolve(ledgerPath);
  await mkdir(dirname(resolved), { recursive: true });
  const required = [
    "id",
    "status",
    "hypothesis",
    "mechanism",
    "representative_workload",
    "baseline",
    "candidate",
    "inputs",
    "measurement",
    "endpoint",
    "attribution",
    "results",
    "correctness",
    "post_profile",
    "remaining_hotspot",
    "decision",
  ];
  for (const key of required) {
    if (!(key in record) || record[key] === undefined) {
      throw new Error(`experiment ledger record missing required field: ${key}`);
    }
  }
  await appendFile(resolved, `${JSON.stringify(record)}\n`, "utf8");
  return resolved;
}
