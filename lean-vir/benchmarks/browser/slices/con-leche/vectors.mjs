import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { existsSync, readFileSync, statSync } from "node:fs";
import { join, resolve } from "node:path";

export const CON_LECHE_VERDICT_LABELS = Object.freeze([
  "ok",
  "invalid",
  "notImplemented",
  "internal",
]);

/**
 * 19 canonical mixed valid / invalid / declined e2e fixtures from
 * `leanprover/con-leche@441d63e48b1f2cca06757332e5c9b988435ba1bc`
 * (matching FIR's `integration/examples/registry.mjs`).
 */
export const CON_LECHE_PARITY_FIXTURES = Object.freeze([
  Object.freeze({
    id: "indexed_vec",
    file: "indexed_vec.ndjson",
    bytes: 17620,
    expectedVerdict: 0,
    sha256: "486498e27b7d6f9c642d7e828a0500a903256ab928ebd63d1db1f6f9b383b24f",
  }),
  Object.freeze({
    id: "prop_proj",
    file: "prop_proj.ndjson",
    bytes: 5715,
    expectedVerdict: 0,
    sha256: "5155d5837a517c6e2b696a0b246ea917098edbb7f5dc471eafe5ea1a8ab89f5f",
  }),
  Object.freeze({
    id: "nat_ops",
    file: "nat_ops.ndjson",
    bytes: 50687,
    expectedVerdict: 0,
    sha256: "d92697d1ff644999af685470166e330eb31c11adcd2b9fa752e69d6a7b1ff603",
  }),
  Object.freeze({
    id: "prop_proj_raw",
    file: "prop_proj_raw.ndjson",
    bytes: 8390,
    expectedVerdict: 0,
    sha256: "9102fd7c60e2796c11b8ecaa208363c3095ac324d3cf3f3c29ec82c67bfa401e",
  }),
  Object.freeze({
    id: "sorry_unused",
    file: "sorry_unused.ndjson",
    bytes: 26013,
    expectedVerdict: 0,
    sha256: "3c27231ea648234412e143e172578031318754150ffa357736b280d64fe7753b",
  }),
  Object.freeze({
    id: "sorry_use",
    file: "sorry_use.ndjson",
    bytes: 570808,
    expectedVerdict: 2,
    sha256: "0e5a869c9ba74c6dd9863beca478a354933e9b99b4dec5accf40fe50b45fa18f",
  }),
  Object.freeze({
    id: "tolerated_axiom_unused",
    file: "tolerated_axiom_unused.ndjson",
    bytes: 892,
    expectedVerdict: 0,
    sha256: "0a56c6bb75e601a5471e86dc06c8cfbaec136f134e2e1df115da333ec193dec2",
  }),
  Object.freeze({
    id: "tolerated_axiom_use",
    file: "tolerated_axiom_use.ndjson",
    bytes: 1203,
    expectedVerdict: 2,
    sha256: "21799dbdb8c6644bf56c58a66b2b95b565ac46fca928280b2b6c1979dbfedb4b",
  }),
  Object.freeze({
    id: "custom_axiom_declined",
    file: "custom_axiom_declined.ndjson",
    bytes: 854,
    expectedVerdict: 2,
    sha256: "d1b7b0d6399161372e820697c0ea94127179ae4eaea59bd05676702e393c2808",
  }),
  Object.freeze({
    id: "native_decide_axiom",
    file: "native_decide_axiom.ndjson",
    bytes: 117170,
    expectedVerdict: 2,
    sha256: "fe04f48eb41fcebbedfc859be4eb9a0bcf98d6b6884d1003c04eed9cc93faec5",
  }),
  Object.freeze({
    id: "decide_native_axiom",
    file: "decide_native_axiom.ndjson",
    bytes: 117163,
    expectedVerdict: 2,
    sha256: "cbf5344e141eceeade8eeb0d50112829103bb181286f35617e5dc53dad00020c",
  }),
  Object.freeze({
    id: "sorry_use_midstream",
    file: "sorry_use_midstream.ndjson",
    bytes: 1351,
    expectedVerdict: 2,
    sha256: "0b7c2c28dbfebaf1a8e1225f6646334370885298f1f0876eba7adb11e42ddff4",
  }),
  Object.freeze({
    id: "sorry_use_before_invalid",
    file: "sorry_use_before_invalid.ndjson",
    bytes: 1351,
    expectedVerdict: 2,
    sha256: "19aa0b34a6f3f2b19b75677e9503cb6d001dbb8c3cf51de8df40c84d8f0c2b90",
  }),
  Object.freeze({
    id: "trust_family",
    file: "trust_family.ndjson",
    bytes: 18608,
    expectedVerdict: 0,
    sha256: "3e806de39c86e2aceef88d80b8f8a60954b0f92716f48a56b14e3828cd414ca9",
  }),
  Object.freeze({
    id: "trust_native_use",
    file: "trust_native_use.ndjson",
    bytes: 19264,
    expectedVerdict: 1,
    sha256: "3b6f04aa41bf69c206cd94ca0602795445c3a8842b14737aecaa09e15254e136",
  }),
  Object.freeze({
    id: "trust_reduce_perturbed",
    file: "trust_reduce_perturbed.ndjson",
    bytes: 18698,
    expectedVerdict: 2,
    sha256: "154e708046111770cc138da1906f7e64671d38f725b2cc27f8c5f04e751535e9",
  }),
  Object.freeze({
    id: "unit_sizeof_rescue",
    file: "unit_sizeof_rescue.ndjson",
    bytes: 16565,
    expectedVerdict: 0,
    sha256: "fb043c93e928ec3d4009881cb5e2e3f993df44ef54276e8c18d6605c73a74650",
  }),
  Object.freeze({
    id: "basis_eq_rec_swapped_names_bad",
    file: "basis_eq_rec_swapped_names_bad.ndjson",
    bytes: 7404,
    expectedVerdict: 1,
    sha256: "27e30be576356cdb5d5881467e32e18ab5b81b79b42ca1e23056f199b44770fb",
  }),
  Object.freeze({
    id: "basis_eq_refl_other_name_bad",
    file: "basis_eq_refl_other_name_bad.ndjson",
    bytes: 7404,
    expectedVerdict: 1,
    sha256: "82fbe6aae4567d4e5ca69eb9ecc8bbd0364bb4a2d9b03512b7a22897e0af0584",
  }),
]);

/**
 * 11-point monotonic scalability ladder (3.5 KB -> 884 KB) from
 * `leanprover/con-leche@441d63e48b1f2cca06757332e5c9b988435ba1bc`.
 */
export const CON_LECHE_SCALE_FIXTURES = Object.freeze([
  Object.freeze({
    id: "budget_block",
    file: "budget_block.ndjson",
    bytes: 3530,
    expectedVerdict: 0,
    sha256: "c75332817faaca674d1d82e347a7cccb11309a939416aaba36556ad27cf0b86c",
  }),
  Object.freeze({
    id: "basis_binderinfo",
    file: "basis_binderinfo.ndjson",
    bytes: 6992,
    expectedVerdict: 0,
    sha256: "907ff47ccbdf8622cae9206402e29cb5503eaad059b0e26c0cabc79db8d9bef6",
  }),
  Object.freeze({
    id: "acc_rec_opaque",
    file: "acc_rec_opaque.ndjson",
    bytes: 20316,
    expectedVerdict: 1,
    sha256: "d4da5c5985c1034bfd3e09743ff2ef81b97738f65256a7de4070fa02817787a1",
  }),
  Object.freeze({
    id: "proj_cheap_struct",
    file: "proj_cheap_struct.ndjson",
    bytes: 85676,
    expectedVerdict: 0,
    sha256: "f5ad1fea5354eab2caefcd913ed1e8fbbbb8e16c06a98cdde43c2c482baaef61",
  }),
  Object.freeze({
    id: "delta_chain",
    file: "delta_chain.ndjson",
    bytes: 124926,
    expectedVerdict: 0,
    sha256: "cdd4f4e4b8a7962f78cac7ea4576159c440ffa17201743097747734294e0b993",
  }),
  Object.freeze({
    id: "binder_shared_local",
    file: "binder_shared_local.ndjson",
    bytes: 192063,
    expectedVerdict: 0,
    sha256: "df7b11eb78d3364fb9c4e06b11c4a9c77d0e7f4c6594a09e6740bccb3bc018af",
  }),
  Object.freeze({
    id: "inmodel_nested",
    file: "inmodel_nested.ndjson",
    bytes: 307359,
    expectedVerdict: 0,
    sha256: "8f1974af1ff61a2ef679558b3e00bcc21181fefffd9d1ff139a40487b9345cfb",
  }),
  Object.freeze({
    id: "nat_divmod_ok",
    file: "nat_divmod_ok.ndjson",
    bytes: 573810,
    expectedVerdict: 2,
    sha256: "c6cacc1f3cf2a330304bff83af675880d1e85c7adb109ac397468b1d69a77f91",
  }),
  Object.freeze({
    id: "str_lits",
    file: "str_lits.ndjson",
    bytes: 617187,
    expectedVerdict: 2,
    sha256: "f3d0a56b5374d9a7c167813e5d5539963c6e5aae6f1047bf6b774a7bfb1471ca",
  }),
  Object.freeze({
    id: "byte_lits",
    file: "byte_lits.ndjson",
    bytes: 740840,
    expectedVerdict: 2,
    sha256: "453a499ef42243716e2e77ae0debe2892e8b7402a0ab441540e99eccf2d747b3",
  }),
  Object.freeze({
    id: "oflist_lits",
    file: "oflist_lits.ndjson",
    bytes: 883873,
    expectedVerdict: 2,
    sha256: "c432730918bd9732de932404188d0511b6c8d8e5436e909567ab09fe02530496",
  }),
]);

export const CON_LECHE_QUICK_IDS = Object.freeze([
  "prop_proj",
  "budget_block",
  "basis_eq_rec_swapped_names_bad",
  "sorry_use",
]);

export const CON_LECHE_ALL_FIXTURES = Object.freeze([
  ...CON_LECHE_PARITY_FIXTURES,
  ...CON_LECHE_SCALE_FIXTURES,
]);

export const CON_LECHE_FIXTURE_BY_ID = Object.freeze(
  Object.fromEntries(CON_LECHE_ALL_FIXTURES.map((f) => [f.id, f])),
);

export function verdictLabelForCode(code) {
  if (!Number.isInteger(code) || code < 0 || code >= CON_LECHE_VERDICT_LABELS.length) {
    throw new Error(
      `invalid con-leche verdict code ${JSON.stringify(code)}; expected integer 0..3`,
    );
  }
  return CON_LECHE_VERDICT_LABELS[code];
}

export function canonicalVerdictBytes(code) {
  const label = verdictLabelForCode(code);
  return new Uint8Array(Buffer.from(`${JSON.stringify({ verdict: code, label })}\n`, "utf8"));
}

/**
 * Validate structural verdict invariants (`code in 0..3` and canonical JSON
 * carrier if bytes are provided) and optionally verify against a pinned
 * golden `expectedVerdict`.
 */
export function verifyConLecheVerdict(verdictOrBytes, expectedVerdict = null, context = "con-leche") {
  let code;
  let bytes;
  if (typeof verdictOrBytes === "number" || typeof verdictOrBytes === "bigint") {
    const n = typeof verdictOrBytes === "bigint" ? Number(verdictOrBytes) : verdictOrBytes;
    assert.ok(
      Number.isInteger(n) && n >= 0 && n <= 3,
      `${context}: invalid verdict code ${verdictOrBytes}; expected integer 0..3`,
    );
    code = n;
    bytes = canonicalVerdictBytes(code);
  } else if (verdictOrBytes instanceof Uint8Array) {
    const text = Buffer.from(verdictOrBytes).toString("utf8");
    let parsed;
    try {
      parsed = JSON.parse(text);
    } catch (error) {
      throw new Error(`${context}: verdict output is not valid JSON: ${error}`);
    }
    assert.ok(
      parsed !== null && typeof parsed === "object" && !Array.isArray(parsed),
      `${context}: verdict JSON must be an object`,
    );
    const keys = Object.keys(parsed).sort();
    assert.deepEqual(keys, ["label", "verdict"], `${context}: unexpected verdict JSON keys`);
    assert.ok(
      Number.isInteger(parsed.verdict) && parsed.verdict >= 0 && parsed.verdict <= 3,
      `${context}: invalid verdict code ${JSON.stringify(parsed.verdict)}`,
    );
    const expectedLabel = verdictLabelForCode(parsed.verdict);
    assert.equal(
      parsed.label,
      expectedLabel,
      `${context}: verdict label "${parsed.label}" does not match code ${parsed.verdict} ("${expectedLabel}")`,
    );
    const canonical = canonicalVerdictBytes(parsed.verdict);
    assert.equal(
      text,
      Buffer.from(canonical).toString("utf8"),
      `${context}: non-canonical verdict JSON encoding`,
    );
    code = parsed.verdict;
    bytes = canonical;
  } else {
    throw new Error(`${context}: expected integer verdict code or canonical Uint8Array`);
  }

  if (expectedVerdict !== null && expectedVerdict !== undefined) {
    assert.equal(
      code,
      expectedVerdict,
      `${context}: verdict mismatch (got ${code}=${verdictLabelForCode(code)}, expected ${expectedVerdict}=${verdictLabelForCode(expectedVerdict)})`,
    );
  }
  return {
    verdict: code,
    label: verdictLabelForCode(code),
    bytes,
  };
}

export function parseConLecheCaseSpec(spec) {
  if (typeof spec !== "string" || spec.trim() === "") {
    throw new Error(`invalid con-leche --case "${spec}"; expected a fixture ID (e.g. prop_proj, inmodel_nested)`);
  }
  const normalized = spec.trim().replace(/\.ndjson$/, "");
  const entry = CON_LECHE_FIXTURE_BY_ID[normalized];
  if (!entry) {
    throw new Error(
      `unknown con-leche --case "${spec}"; expected one of the 30 pinned e2e fixtures (e.g. prop_proj, budget_block, inmodel_nested, oflist_lits)`,
    );
  }
  return {
    id: entry.id,
    file: entry.file,
    kind: CON_LECHE_SCALE_FIXTURES.some((f) => f.id === entry.id) ? "scale" : "suite",
    param: "ndjson",
    size: entry.bytes,
    bytes: entry.bytes,
    expectedVerdict: entry.expectedVerdict,
    expectedLabel: verdictLabelForCode(entry.expectedVerdict),
    inputSha256: entry.sha256,
  };
}

function isDir(p) {
  try {
    return typeof p === "string" && p.trim() !== "" && existsSync(p) && statSync(p).isDirectory();
  } catch {
    return false;
  }
}

function isFile(p) {
  try {
    return typeof p === "string" && p.trim() !== "" && existsSync(p) && statSync(p).isFile();
  } catch {
    return false;
  }
}

/**
 * Resolve a directory containing the 30 pinned `con-leche` `.ndjson` fixtures.
 * Accepts either a `con-leche` repository root (checks `<dir>/tests/e2e`) or
 * a direct `e2e` directory containing `prop_proj.ndjson`.
 */
export function resolveConLecheFixturesDir(rawPath) {
  if (typeof rawPath !== "string" || rawPath.trim() === "") {
    return { valid: false, dir: null, missing: ["fixturesDir"] };
  }
  const base = resolve(rawPath);
  if (!isDir(base)) {
    return { valid: false, dir: base, missing: ["fixturesDir"] };
  }
  const nested = join(base, "tests/e2e");
  const candidate = isDir(nested) ? nested : base;
  const missing = [];
  for (const fixture of CON_LECHE_ALL_FIXTURES) {
    if (!isFile(join(candidate, fixture.file))) {
      missing.push(fixture.file);
    }
  }
  return {
    valid: missing.length === 0,
    dir: candidate,
    missing,
  };
}

/**
 * Load a pinned `.ndjson` fixture and verify its exact byte length and SHA-256
 * digest against the pinned `leanprover/con-leche@441d63e4` metadata.
 */
export function loadConLecheFixtureBytes(entry, fixturesDir) {
  assert.ok(
    typeof fixturesDir === "string" && fixturesDir.trim() !== "",
    `con-leche fixture "${entry.id}": missing fixtures directory (pass --con-leche-dir PATH or --fir-root PATH)`,
  );
  const fullPath = join(fixturesDir, entry.file);
  if (!isFile(fullPath)) {
    throw new Error(
      `con-leche fixture "${entry.id}": file not found at ${fullPath} (pass --con-leche-dir pointing to leanprover/con-leche@441d63e4)`,
    );
  }
  const bytes = new Uint8Array(readFileSync(fullPath));
  if (bytes.byteLength !== entry.bytes) {
    throw new Error(
      `con-leche fixture "${entry.id}": size mismatch at ${fullPath} (got ${bytes.byteLength} bytes, expected ${entry.bytes} for commit 441d63e4)`,
    );
  }
  const expectedSha = entry.sha256 ?? entry.inputSha256;
  const actualSha = createHash("sha256").update(bytes).digest("hex");
  if (actualSha !== expectedSha) {
    throw new Error(
      `con-leche fixture "${entry.id}": SHA-256 mismatch at ${fullPath} (got ${actualSha}, expected ${expectedSha} for commit 441d63e4)`,
    );
  }
  return bytes;
}
