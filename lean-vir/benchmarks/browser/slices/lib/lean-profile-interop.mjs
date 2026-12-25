import { existsSync } from "node:fs";
import { appendFile, mkdir, writeFile } from "node:fs/promises";
import { dirname, join, resolve } from "node:path";

/**
 * Create a fresh output directory, refusing to overwrite existing evidence
 * (matching lean-profile-skill's no-overwrite rule).
 */
export async function ensureFreshOutDir(outDir, { allowExisting = false } = {}) {
  const resolved = resolve(outDir);
  if (!allowExisting && existsSync(resolved)) {
    throw new Error(
      `refusing to overwrite existing output directory: ${resolved} (pass a fresh --out path)`,
    );
  }
  await mkdir(resolved, { recursive: true });
  return resolved;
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

  const observations = bundle.runs.map((r) => {
    const phase = r.phase === "warmup" ? "warmup" : "measured";
    const isMeasured = phase === "measured";
    const elapsedNs = Math.round(r.elapsed_ns);
    const validTiming = Number.isFinite(elapsedNs) && elapsedNs > 0;
    const ok = r.validated === true && r.status === "ok";
    const included = isMeasured && ok && validTiming;
    let excludeReason = "";
    if (isMeasured && !included) {
      excludeReason = !ok ? "validation_or_execution_error" : "non_positive_duration";
    }
    return {
      id: `${r.label}-pass-${r.pass}-seq-${r.sequence}`,
      configuration: r.label === "baseline" ? controlConfig : candidateConfig,
      block: String(r.pass),
      slot: r.slot === "first" ? 1 : 2,
      elapsed_ns: elapsedNs,
      exit_status: r.status === "ok" ? 0 : 1,
      phase,
      outcome: r.status === "ok" ? "completed" : "error",
      validated: r.validated === true,
      included,
      exclude_reason: excludeReason,
      backend: r.backend,
      output_sha256: r.output_sha256,
    };
  });

  const manifest = {
    schema: "lean-profile-review-alpha",
    title: `${bundle.slice} AB/BA comparison (${bundle.caseInfo.id}): ${controlConfig} vs ${candidateConfig}`,
    summary: `Order-balanced ${bundle.schedule.passes}-pass AB/BA comparison on ${bundle.caseInfo.id} (median reduction ${bundle.summary.median_reduction_pct}%, speedup ${bundle.summary.speedupRatio}x, verdict: ${bundle.summary.verdict}).`,
    datasets: [
      {
        id: datasetId,
        title: `${bundle.slice} ${bundle.caseInfo.id} (${bundle.schedule.order}, ${bundle.schedule.passes} passes × ${bundle.schedule.repeatsPerPass} repeats/pass)`,
        configurations: configNames,
        samples: samplesFile,
        format: "jsonl",
        boundary:
          "in-process steady-state call duration (median of per-pass repeats) after warmup and exact byte parity check",
        cohort: `slice=${bundle.slice}; case=${bundle.caseInfo.id}; input_bytes=${bundle.caseInfo.bytes}; level=${bundle.caseInfo.level}; warmups=${bundle.schedule.warmup}`,
        identity: `host=${bundle.host.hostname} (${bundle.host.platform}, node ${bundle.host.nodeVersion}); baseline=${bundle.baseline.identitySha256.slice(0, 12)}; candidate=${bundle.candidate.identitySha256.slice(0, 12)}; input=${bundle.caseInfo.inputSha256.slice(0, 12)}`,
        command: `hillclimb compare --slice ${bundle.slice} --baseline ${bundle.baseline.label} --candidate ${bundle.candidate.label} --case ${bundle.caseInfo.id} --passes ${bundle.schedule.passes} --repeats ${bundle.schedule.repeatsPerPass}`,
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
        note: `All passes verified byte-for-byte identical (sha256:${bundle.caseInfo.expectedOutputSha256.slice(0, 12)}) and checked with zlib.inflateRawSync.`,
        dataset: datasetId,
        control: controlConfig,
        candidate: candidateConfig,
        decision: `Measured verdict (${bundle.summary.verdict}): ${bundle.summary.reason}. Leave final acceptance/rejection to investigator review.`,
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
  const caseIds = [...new Set(bundle.measurements.map((m) => m.caseId))];
  const datasets = [];
  const baselines = [];
  const comparisons = [];
  const files = new Map();

  for (let idx = 0; idx < caseIds.length; idx += 1) {
    const caseId = caseIds[idx];
    const rows = bundle.measurements.filter((m) => m.caseId === caseId);
    const configs = rows.map((r) => r.backend);
    const datasetId = safeDatasetId(`sweep-${idx}-${caseId}`);
    const samplesFile = `observations-${datasetId}.jsonl`;

    const obs = [];
    for (const row of rows) {
      const batchCheckedOk =
        row.verificationMode === "inflate-only"
          ? row.inflateVerified === true
          : row.parityPassed === true;
      const allRepeatsChecked = row.allRepeatsValidated === true;
      for (let s = 0; s < row.samplesNs.length; s += 1) {
        const elapsedNs = Math.round(row.samplesNs[s]);
        const validTiming = Number.isFinite(elapsedNs) && elapsedNs > 0;
        const sampleValidated =
          batchCheckedOk && (allRepeatsChecked || s === row.samplesNs.length - 1);
        const included = batchCheckedOk && validTiming;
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
          exclude_reason: included ? "" : !batchCheckedOk ? "validation_failed" : "non_positive_duration",
          input_bytes: row.inputBytes,
          level: row.level,
          output_sha256: sampleValidated ? row.outputSha256 : null,
        });
      }
    }
    files.set(samplesFile, `${obs.map((o) => JSON.stringify(o)).join("\n")}\n`);

    const firstRow = rows[0];
    datasets.push({
      id: datasetId,
      title: `${bundle.slice} ${caseId} (${firstRow.inputBytes} B, L${firstRow.level})`,
      configurations: configs,
      samples: samplesFile,
      format: "jsonl",
      boundary:
        bundle.crossBackendParityChecked === false
          ? "in-process steady-state call duration after warmup and independent zlib.inflateRawSync check (single-backend inflate-only)"
          : "in-process steady-state call duration after warmup and exact cross-backend byte parity + zlib.inflateRawSync check",
      cohort: `slice=${bundle.slice}; kind=${bundle.kind}; bytes=${firstRow.inputBytes}; level=${firstRow.level}; warmup=${bundle.warmup}; repeats=${bundle.repeats}`,
      identity: `host=${bundle.host.hostname} (${bundle.host.platform}, node ${bundle.host.nodeVersion}); input=${firstRow.inputSha256.slice(0, 12)}`,
      command: `hillclimb sweep --slice ${bundle.slice} --backends ${configs.join(",")} --kind ${bundle.kind} --sizes ${bundle.sizes.join(",")} --levels ${bundle.levels.join(",")}`,
      expected_exit_status: 0,
    });

    const anchorConfig = configs.includes("native") ? "native" : configs[0];
    baselines.push({
      id: `base-${idx}`,
      title: `${caseId} (${anchorConfig})`,
      note: `Reference backend for ${caseId}. Sequential sweep (unpaired); use hillclimb compare for AB/BA paired contrasts.`,
      dataset: datasetId,
      configuration: anchorConfig,
    });
  }

  const manifest = {
    schema: "lean-profile-review-alpha",
    title: `${bundle.slice} parametric scalability sweep (${bundle.kind})`,
    summary: `Parity-gated sweep across sizes [${bundle.sizes.join(", ")}] bytes and backends [${bundle.backends.map((b) => b.label).join(", ")}].`,
    datasets,
    baselines,
    comparisons,
    links: [
      { title: "Full sweep JSON with scaling exponents (sweep.json)", path: "sweep.json" },
      { title: "Post-run artifact identity check (identity-check.json)", path: "identity-check.json" },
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
