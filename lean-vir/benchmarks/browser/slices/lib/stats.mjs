export function median(values) {
  if (!Array.isArray(values) || values.length === 0) {
    throw new Error("median requires a non-empty array");
  }
  const sorted = [...values].sort((a, b) => a - b);
  const mid = Math.floor(sorted.length / 2);
  return sorted.length % 2 === 1 ? sorted[mid] : (sorted[mid - 1] + sorted[mid]) / 2;
}

export function quantile(values, q) {
  if (!Array.isArray(values) || values.length === 0) {
    throw new Error("quantile requires a non-empty array");
  }
  const sorted = [...values].sort((a, b) => a - b);
  if (sorted.length === 1) return sorted[0];
  const pos = (sorted.length - 1) * q;
  const lo = Math.floor(pos);
  const hi = Math.ceil(pos);
  const frac = pos - lo;
  return sorted[lo] * (1 - frac) + sorted[hi] * frac;
}

export function iqr(values) {
  return quantile(values, 0.75) - quantile(values, 0.25);
}

export function mean(values) {
  if (!Array.isArray(values) || values.length === 0) {
    throw new Error("mean requires a non-empty array");
  }
  return values.reduce((acc, v) => acc + v, 0) / values.length;
}

export function stddev(values) {
  if (values.length < 2) return 0;
  const m = mean(values);
  const variance = values.reduce((acc, v) => acc + (v - m) ** 2, 0) / (values.length - 1);
  return Math.sqrt(variance);
}

export function round(value, digits = 3) {
  if (!Number.isFinite(value)) return null;
  const factor = 10 ** digits;
  return Math.round(value * factor) / factor;
}

export function summarizeSamplesMs(samplesMs) {
  const med = median(samplesMs);
  const avg = mean(samplesMs);
  const sd = stddev(samplesMs);
  return {
    n: samplesMs.length,
    minMs: round(Math.min(...samplesMs), 4),
    medianMs: round(med, 4),
    meanMs: round(avg, 4),
    p90Ms: round(quantile(samplesMs, 0.9), 4),
    maxMs: round(Math.max(...samplesMs), 4),
    iqrMs: round(iqr(samplesMs), 4),
    cv: avg > 0 ? round(sd / avg, 4) : 0,
  };
}

function lgamma(z) {
  // Lanczos approximation (g = 7, 9 coefficients), accurate to ~1e-15 for z > 0.
  const coeffs = [
    0.99999999999980993,
    676.5203681218851,
    -1259.1392167224028,
    771.32342877765313,
    -176.61502916214059,
    12.507343278686905,
    -0.13857109526572012,
    9.9843695780195716e-6,
    1.5056327351493116e-7,
  ];
  const x = z - 1;
  let a = coeffs[0];
  for (let i = 1; i < coeffs.length; i += 1) {
    a += coeffs[i] / (x + i);
  }
  const t = x + 7.5;
  return 0.5 * Math.log(2 * Math.PI) + (x + 0.5) * Math.log(t) - t + Math.log(a);
}

/**
 * Exact two-sided binomial sign-test p-value for `positive` vs `negative`
 * paired differences (ignoring ties), computed in log-space so large pass
 * counts (e.g. n >= 1024) never overflow.
 */
export function twoSidedSignTestP(positive, negative) {
  const n = positive + negative;
  if (n === 0) return 1;
  const k = Math.min(positive, negative);
  const logNFact = lgamma(n + 1);
  const log2N = n * Math.LN2;
  let sum = 0;
  for (let i = 0; i <= k; i += 1) {
    const logTerm = logNFact - lgamma(i + 1) - lgamma(n - i + 1) - log2N;
    sum += Math.exp(logTerm);
  }
  return Math.min(1, 2 * sum);
}

/**
 * Deterministic percentile bootstrap 95% CI for the median of `values`.
 * Uses mulberry32 + full-range high-bit scaling so resampled indices have no
 * low-bit parity correlation on even sample sizes (e.g. balanced AB/BA passes).
 */
export function bootstrapMedianCI95(values, { iterations = 2000, seed = 0x51a75 } = {}) {
  if (!Array.isArray(values) || values.length === 0) {
    return { low: null, high: null };
  }
  if (values.length === 1) {
    return { low: values[0], high: values[0] };
  }
  let state = seed >>> 0;
  const nextUnit = () => {
    state = (state + 0x6d2b79f5) >>> 0;
    let t = Math.imul(state ^ (state >>> 15), 1 | state);
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
    return ((t ^ (t >>> 14)) >>> 0) / 0x100000000;
  };
  const n = values.length;
  const bootMedians = new Array(iterations);
  const sample = new Array(n);
  for (let b = 0; b < iterations; b += 1) {
    for (let i = 0; i < n; i += 1) {
      sample[i] = values[Math.floor(nextUnit() * n)];
    }
    bootMedians[b] = median(sample);
  }
  return {
    low: quantile(bootMedians, 0.025),
    high: quantile(bootMedians, 0.975),
  };
}

/**
 * Summarize an order-balanced AB/BA comparison using lean-profile-skill's
 * convention: positive paired savings means candidate is faster than baseline.
 *
 * Requires at least 6 balanced AB/BA passes, two-sided sign test p <= 0.05,
 * and a 95% bootstrap CI on paired % reduction strictly outside [-1%, +1%]
 * with |median| > IQR before emitting a directional verdict.
 */
export function summarizePairedComparison(baselineNs, candidateNs) {
  if (!Array.isArray(baselineNs) || !Array.isArray(candidateNs)) {
    throw new Error("paired comparison requires arrays of nanosecond timings");
  }
  if (baselineNs.length !== candidateNs.length || baselineNs.length === 0) {
    throw new Error("baseline and candidate must have the same non-empty pass count");
  }
  const passes = baselineNs.length;
  const pairedSavingsNs = baselineNs.map((b, i) => Math.round(b - candidateNs[i]));
  const pairedReductionPct = baselineNs.map((b, i) =>
    b > 0 ? ((b - candidateNs[i]) / b) * 100 : 0,
  );
  const baselineMedianNs = median(baselineNs);
  const candidateMedianNs = median(candidateNs);
  const medianSavingsNs = Math.round(median(pairedSavingsNs));
  // Align `median_reduction_pct` with lean-profile-skill's group-median
  // formula `100 * (1 - candidate_median / control_median)`, while exposing
  // the per-pass paired reduction median separately.
  const medianGroupReductionPct =
    baselineMedianNs > 0 ? 100 * (1 - candidateMedianNs / baselineMedianNs) : 0;
  const medianPairedReductionPct = median(pairedReductionPct);
  const iqrReductionPct = iqr(pairedReductionPct);
  const positivePasses = pairedSavingsNs.filter((v) => v > 0).length;
  const negativePasses = pairedSavingsNs.filter((v) => v < 0).length;
  const zeroPasses = passes - positivePasses - negativePasses;
  const signTestP = twoSidedSignTestP(positivePasses, negativePasses);
  const ci95 = bootstrapMedianCI95(pairedReductionPct);

  let verdict = "inconclusive";
  let reason = "";
  if (passes < 6 || passes % 2 !== 0) {
    verdict = "inconclusive";
    reason = `requires an even number of balanced AB/BA passes >= 6 for a directional verdict (got ${passes})`;
  } else if (
    signTestP <= 0.05 &&
    positivePasses > negativePasses &&
    ci95.low > 1.0 &&
    medianPairedReductionPct > iqrReductionPct
  ) {
    verdict = "faster";
    reason = `candidate beat baseline in ${positivePasses}/${passes} balanced passes (sign-test p=${round(signTestP, 4)}, 95% CI [${round(ci95.low, 2)}%, ${round(ci95.high, 2)}%])`;
  } else if (
    signTestP <= 0.05 &&
    negativePasses > positivePasses &&
    ci95.high < -1.0 &&
    Math.abs(medianPairedReductionPct) > iqrReductionPct
  ) {
    verdict = "slower";
    reason = `candidate regressed in ${negativePasses}/${passes} balanced passes (sign-test p=${round(signTestP, 4)}, 95% CI [${round(ci95.low, 2)}%, ${round(ci95.high, 2)}%])`;
  } else {
    verdict = "inconclusive";
    reason = `effect (${round(medianGroupReductionPct, 2)}%, 95% CI [${round(ci95.low, 2)}%, ${round(ci95.high, 2)}%], sign-test p=${round(signTestP, 4)}) not separable from dispersion/order noise (IQR ${round(iqrReductionPct, 2)}%, +${positivePasses}/-${negativePasses})`;
  }

  return {
    passes,
    baselineMedianMs: round(baselineMedianNs / 1e6, 4),
    candidateMedianMs: round(candidateMedianNs / 1e6, 4),
    speedupRatio: candidateMedianNs > 0 ? round(baselineMedianNs / candidateMedianNs, 4) : null,
    paired_savings_ns: pairedSavingsNs,
    median_savings_ns: medianSavingsNs,
    median_reduction_pct: round(medianGroupReductionPct, 3),
    median_paired_reduction_pct: round(medianPairedReductionPct, 3),
    iqr_reduction_pct: round(iqrReductionPct, 3),
    ci95_reduction_pct: [round(ci95.low, 3), round(ci95.high, 3)],
    sign_test_p: round(signTestP, 5),
    positivePasses,
    negativePasses,
    zeroPasses,
    verdict,
    reason,
  };
}

/**
 * Fit log-log empirical scaling exponent alpha in time ~ bytes^alpha.
 * Withholds `exponent` when R^2 < minRSquared (default 0.85), while also
 * computing `tailExponent` between the two largest distinct sizes so a
 * superlinear tail behind fixed overhead is still flagged. When the overall
 * fit is withheld and the tail slope does not flag superlinearity,
 * `superlinearWarning` is reported as `"unknown"` rather than `false`.
 */
export function fitScalingExponent(
  points,
  { superlinearThreshold = 1.3, minRSquared = 0.85 } = {},
) {
  const valid = points
    .filter(
      (p) => Number.isFinite(p.bytes) && p.bytes > 0 && Number.isFinite(p.medianMs) && p.medianMs > 0,
    )
    .sort((a, b) => a.bytes - b.bytes);
  if (valid.length < 2) {
    return {
      points: valid.length,
      exponent: null,
      rawExponent: null,
      tailExponent: null,
      rSquared: null,
      unreliableFit: true,
      superlinearWarning: "unknown",
      note: "fewer than 2 valid size points",
    };
  }
  const xs = valid.map((p) => Math.log(p.bytes));
  const ys = valid.map((p) => Math.log(p.medianMs));
  const xBar = mean(xs);
  const yBar = mean(ys);
  let sxx = 0;
  let sxy = 0;
  let syy = 0;
  for (let i = 0; i < xs.length; i += 1) {
    const dx = xs[i] - xBar;
    const dy = ys[i] - yBar;
    sxx += dx * dx;
    sxy += dx * dy;
    syy += dy * dy;
  }
  if (sxx === 0) {
    return {
      points: valid.length,
      exponent: null,
      rawExponent: null,
      tailExponent: null,
      rSquared: null,
      unreliableFit: true,
      superlinearWarning: "unknown",
      note: "identical input sizes; cannot fit scaling exponent",
    };
  }
  // Compute tail slope between the two largest distinct sizes (catches
  // quadratic/superlinear growth hidden behind fixed startup/copy overhead).
  const largest = valid[valid.length - 1];
  let prevLargest = null;
  for (let i = valid.length - 2; i >= 0; i -= 1) {
    if (valid[i].bytes < largest.bytes) {
      prevLargest = valid[i];
      break;
    }
  }
  const tailSlope = prevLargest
    ? Math.log(largest.medianMs / prevLargest.medianMs) / Math.log(largest.bytes / prevLargest.bytes)
    : null;
  const tailSuperlinear = tailSlope !== null && tailSlope > superlinearThreshold;

  const slope = sxy / sxx;
  const rSquared = syy > 0 ? (sxy * sxy) / (sxx * syy) : 1;
  const unreliableFit = rSquared < minRSquared;
  const superlinearWarning = unreliableFit
    ? tailSuperlinear
      ? true
      : "unknown"
    : slope > superlinearThreshold || tailSuperlinear;
  return {
    points: valid.length,
    exponent: unreliableFit ? null : round(slope, 3),
    rawExponent: round(slope, 3),
    tailExponent: tailSlope !== null ? round(tailSlope, 3) : null,
    rSquared: round(rSquared, 4),
    unreliableFit,
    superlinearWarning,
    note: unreliableFit
      ? tailSuperlinear
        ? `R^2=${round(rSquared, 3)} < ${minRSquared}; overall exponent withheld, but tail slope ${round(tailSlope, 3)} between largest sizes exceeds ${superlinearThreshold}`
        : `R^2=${round(rSquared, 3)} < ${minRSquared}; scaling exponent withheld (warmup or fixed-overhead dominated)`
      : null,
  };
}

export function throughputMiBps(bytes, ms) {
  if (!Number.isFinite(bytes) || !Number.isFinite(ms) || ms <= 0) return null;
  return round(bytes / (1024 * 1024) / (ms / 1000), 3);
}
