import assert from "node:assert/strict";
import { mkdtemp, mkdir, readFile, rm, symlink, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import test from "node:test";
import { deflateRawSync } from "node:zlib";

import { appRoot } from "../scripts/package-root.mjs";
import { assertPathsDisjointFromSources } from "../slices/path-guard.mjs";
import { collectSliceProvenance, computeDirectoryDigest } from "../slices/provenance.mjs";
import {
  CON_LECHE_ALL_FIXTURES,
  CON_LECHE_PARITY_FIXTURES,
  CON_LECHE_SCALE_FIXTURES,
  canonicalVerdictBytes,
  parseConLecheCaseSpec,
  verifyConLecheVerdict,
} from "../slices/con-leche/vectors.mjs";
import {
  makeBenchmarkInput,
  sha256Bytes,
  verifyIndependentInflate,
} from "../slices/lean-zip/vectors.mjs";
import {
  CANONICAL_VECTORS as PRETTY_M_CANONICAL_VECTORS,
  normalizeGroupBehavior,
  normalizePrettyRequest,
  normalizeVirTrace,
  sha256Text,
  toVirStdFormat,
} from "../slices/prettyM/vectors.mjs";

const revisionPattern = /^[0-9a-f]{40}$/;

test("lean-zip upstream-direct slice descriptor and client-native extern manifest are valid", async () => {
  const slice = JSON.parse(
    await readFile(join(appRoot, "slices/lean-zip/slice.json"), "utf8"),
  );
  assert.equal(slice.schemaVersion, 1);
  assert.equal(slice.kind, "bench-slice/v1");
  assert.equal(slice.id, "lean-zip");
  assert.equal(slice.notFrozenCatalogSet, true);
  assert.equal(
    slice.sources["lean-zip"].repository,
    "https://github.com/ejgallego/lean-zip",
  );
  assert.match(slice.sources["lean-zip"].revision, revisionPattern);
  assert.match(slice.sources["lean-zip"].upstreamBase, revisionPattern);
  assert.equal(
    slice.sources["zip-common"].repository,
    "https://github.com/ejgallego/lean-zip-common",
  );
  assert.match(slice.sources["zip-common"].revision, revisionPattern);
  assert.match(slice.sources["zip-common"].upstreamBase, revisionPattern);
  assert.equal(slice.entry.upstream, "Zip.Native.Deflate.deflateRaw");
  assert.equal(slice.entry.virExport, "VirSliceLeanZip.compressRaw");
  assert.equal(slice.entry.virClientNativeExport, "VirSliceLeanZip.compressRawNative");
  assert.ok(slice.studies.quick.some((v) => v.id === "repeated-1k"));
  assert.ok(slice.studies.suite.length >= 3);

  const manifest = JSON.parse(
    await readFile(
      join(appRoot, "slices/lean-zip/externs/vir-native-externs.json"),
      "utf8",
    ),
  );
  assert.equal(manifest.format, "lean-vir-client-native-externs");
  assert.equal(manifest.version, 1);
  assert.deepEqual(manifest.modules, ["Zip.Native.Wide"]);
  assert.deepEqual(manifest.externs, slice.ffiPolicy.virFallbackExterns);
  assert.deepEqual(manifest.providerSources, slice.ffiPolicy.upstreamCFfiFiles);
});

test("lean-zip deterministic vector generator produces canonical digests and checks inflate", () => {
  const repeated = makeBenchmarkInput("repeated", 1024);
  assert.equal(repeated.byteLength, 1024);
  assert.equal(
    sha256Bytes(repeated),
    "1af1f5ba952c524f3b65183de10f1cb8116c4707baef5037208dd77ac9f78f56",
  );

  const random = makeBenchmarkInput("random", 4096);
  assert.equal(
    sha256Bytes(random),
    "e12cb0fd5c41f23e77ebade5db1b9fcf0dcd5e0e028de5a2aa032d6679a1edb4",
  );

  const structured = makeBenchmarkInput("structured", 16384);
  assert.equal(
    sha256Bytes(structured),
    "c95c5bc42011b5de5ddde37c878c1c4deee2ff40ede097f27a21e21773b44b14",
  );

  const deflated = new Uint8Array(deflateRawSync(repeated));
  verifyIndependentInflate(deflated, repeated, "self-check");

  const corrupted = new Uint8Array(repeated);
  corrupted[0] ^= 0xff;
  assert.throws(() =>
    verifyIndependentInflate(deflated, corrupted, "negative-check"),
  );
});

test("prettyM stdlib slice descriptor and format/trace helpers are valid", async () => {
  const slice = JSON.parse(
    await readFile(join(appRoot, "slices/prettyM/slice.json"), "utf8"),
  );
  assert.equal(slice.schemaVersion, 1);
  assert.equal(slice.kind, "bench-slice/v1");
  assert.equal(slice.id, "prettyM");
  assert.equal(slice.notFrozenCatalogSet, true);
  assert.deepEqual(slice.sources, {});
  assert.equal(slice.entry.upstream, "Std.Format.prettyM");
  assert.equal(slice.entry.virExport, "VirSlicePrettyM.prettyFormatTraceRaw");
  assert.deepEqual(
    slice.studies.quick,
    PRETTY_M_CANONICAL_VECTORS.map((v) => v.name),
  );
  for (const vector of PRETTY_M_CANONICAL_VECTORS) {
    assert.ok(vector.expectedTrace, `${vector.name} must include full expectedTrace`);
    assert.equal(sha256Text(vector.expectedTrace.text), vector.expectedTextSha256);
    assert.equal(vector.expectedTrace.events.length, vector.expectedEventCount);
  }

  const converted = toVirStdFormat(PRETTY_M_CANONICAL_VECTORS[0].request.format);
  assert.equal(converted.kind, "append");
  assert.equal(converted.fields.arg2.kind, "nest");
  assert.equal(converted.fields.arg2.fields.indent, 2n);

  // Compact/v1 normalizations matching FIR's prettyM adapters
  assert.equal(normalizeGroupBehavior(undefined), "allOrNone");
  assert.equal(normalizeGroupBehavior(null), "allOrNone");
  assert.equal(normalizeGroupBehavior(0), "allOrNone");
  assert.equal(normalizeGroupBehavior("allOrNone"), "allOrNone");
  assert.equal(normalizeGroupBehavior(1), "fill");
  assert.equal(normalizeGroupBehavior("fill"), "fill");
  assert.throws(() => normalizeGroupBehavior(2));
  assert.throws(() => normalizeGroupBehavior(-1));
  assert.throws(() => normalizeGroupBehavior("bogus"));
  assert.throws(() => normalizeGroupBehavior(true));

  const groupOmitted = toVirStdFormat({ kind: "group", body: { kind: "text", text: "x" } });
  assert.equal(groupOmitted.fields.behavior, "allOrNone");
  const groupZero = toVirStdFormat({ kind: "group", body: { kind: "text", text: "x" }, behavior: 0 });
  assert.equal(groupZero.fields.behavior, "allOrNone");
  const groupOne = toVirStdFormat({ kind: "group", body: { kind: "text", text: "x" }, behavior: 1 });
  assert.equal(groupOne.fields.behavior, "fill");

  const defaultedReq = normalizePrettyRequest({
    format: { kind: "text", text: "hi" },
    width: 80,
  });
  assert.equal(defaultedReq.width, 80n);
  assert.equal(defaultedReq.indent, 0n);
  assert.equal(defaultedReq.column, 0n);

  // Canonical decimal string inputs (including arbitrary-precision values) and unsafe-number rejection
  const decimalReq = normalizePrettyRequest({
    format: {
      kind: "tag",
      tag: "1",
      body: { kind: "nest", indent: "-4", body: { kind: "text", text: "ok" } },
    },
    width: "80",
    indent: "1",
    column: "3",
  });
  assert.equal(decimalReq.width, 80n);
  assert.equal(decimalReq.indent, 1n);
  assert.equal(decimalReq.column, 3n);
  assert.equal(decimalReq.virFormat.fields.arg1, 1n);
  assert.equal(decimalReq.virFormat.fields.arg2.fields.indent, -4n);

  const hugeDecimalReq = normalizePrettyRequest({
    format: { kind: "tag", tag: "9007199254740993", body: { kind: "nil" } },
    width: "9007199254740995",
  });
  assert.equal(hugeDecimalReq.width, 9007199254740995n);
  assert.equal(hugeDecimalReq.virFormat.fields.arg1, 9007199254740993n);

  assert.throws(() => normalizePrettyRequest({ format: { kind: "nil" }, width: -1 }));
  assert.throws(() => normalizePrettyRequest({ format: { kind: "nil" }, width: 80, indent: -2 }));
  assert.throws(() => normalizePrettyRequest({ format: { kind: "nil" }, width: 9007199254740992 }));
  assert.throws(() => normalizePrettyRequest({ format: { kind: "nil" }, width: "080" }));
  assert.throws(() => normalizePrettyRequest({ format: { kind: "nest", indent: "-0", body: { kind: "nil" } }, width: 80 }));
  assert.throws(() => normalizePrettyRequest({ format: { kind: "nest", indent: 9007199254740992, body: { kind: "nil" } }, width: 80 }));

  const normalized = normalizeVirTrace({
    text: "ok",
    eventsRev: [
      { kind: 2, text: "", value: 7n },
      { kind: 0, text: "ok", value: 0n },
    ],
  });
  assert.deepEqual(normalized, {
    text: "ok",
    events: [
      { kind: 0, text: "ok", value: "0" },
      { kind: 2, text: "", value: "7" },
    ],
  });
});

test("illuminate upstream-direct slice descriptor pins exact unmodified upstream revision", async () => {
  const slice = JSON.parse(
    await readFile(join(appRoot, "slices/illuminate/slice.json"), "utf8"),
  );
  assert.equal(slice.schemaVersion, 1);
  assert.equal(slice.kind, "bench-slice/v1");
  assert.equal(slice.id, "illuminate");
  assert.equal(slice.notFrozenCatalogSet, true);
  assert.equal(
    slice.sources.illuminate.repository,
    "https://github.com/leanprover/illuminate",
  );
  assert.match(slice.sources.illuminate.revision, revisionPattern);
  assert.equal(slice.entry.upstream, "Illuminate.Diagram.renderDiagram");
  assert.equal(slice.entry.virExport, "VirSliceIlluminate.renderSceneSvgExport");
  assert.ok(slice.studies.quick.some((v) => v.id === "badge-1"));
  assert.ok(slice.studies.suite.some((v) => v.id === "ring-64"));
});

test("con-leche upstream-direct slice descriptor, extern manifest, and 30-fixture corpus are valid", async () => {
  const slice = JSON.parse(
    await readFile(join(appRoot, "slices/con-leche/slice.json"), "utf8"),
  );
  assert.equal(slice.schemaVersion, 1);
  assert.equal(slice.kind, "bench-slice/v1");
  assert.equal(slice.id, "con-leche");
  assert.equal(slice.notFrozenCatalogSet, true);
  assert.equal(
    slice.sources["con-leche"].repository,
    "https://github.com/leanprover/con-leche",
  );
  assert.match(slice.sources["con-leche"].revision, revisionPattern);
  assert.equal(slice.entry.upstream, "ConLeche.Cached.checkDecls");
  assert.equal(slice.entry.virClientNativeExport, "VirSliceConLeche.checkNdjsonCodeExport");
  assert.equal(slice.entry.firExport, "FirSliceConLeche.checkNdjsonCode");
  assert.equal(slice.studies.suite.length, 19);
  assert.equal(slice.studies.scale.length, 11);
  assert.equal(CON_LECHE_PARITY_FIXTURES.length, 19);
  assert.equal(CON_LECHE_SCALE_FIXTURES.length, 11);
  assert.equal(CON_LECHE_ALL_FIXTURES.length, 30);

  // Monotonic byte sizes across the 11-point scalability ladder
  for (let i = 1; i < CON_LECHE_SCALE_FIXTURES.length; i += 1) {
    assert.ok(
      CON_LECHE_SCALE_FIXTURES[i].bytes > CON_LECHE_SCALE_FIXTURES[i - 1].bytes,
      `scale fixture ${CON_LECHE_SCALE_FIXTURES[i].id} must be strictly larger than ${CON_LECHE_SCALE_FIXTURES[i - 1].id}`,
    );
  }
  for (const f of CON_LECHE_ALL_FIXTURES) {
    assert.match(f.sha256, /^[0-9a-f]{64}$/);
    const parsed = parseConLecheCaseSpec(f.id);
    assert.equal(parsed.id, f.id);
    assert.equal(parsed.bytes, f.bytes);
    assert.equal(parsed.expectedVerdict, f.expectedVerdict);
    assert.equal(parseConLecheCaseSpec(`${f.id}.ndjson`).id, f.id);
  }

  const okVer = verifyConLecheVerdict(0, 0, "self-check");
  assert.equal(okVer.label, "ok");
  assert.deepEqual(okVer.bytes, canonicalVerdictBytes(0));
  assert.throws(() => verifyConLecheVerdict(1, 0, "mismatch"), /verdict mismatch/);
  assert.throws(() => verifyConLecheVerdict(4, null, "oob"), /invalid verdict code/);

  const manifest = JSON.parse(
    await readFile(
      join(appRoot, "slices/con-leche/externs/vir-native-externs.json"),
      "utf8",
    ),
  );
  assert.equal(manifest.format, "lean-vir-client-native-externs");
  assert.equal(manifest.version, 1);
  assert.deepEqual(manifest.modules, ["ConLeche.Kernel.NatHash"]);
  assert.deepEqual(manifest.externs, ["ConLeche.natHash"]);
  assert.deepEqual(manifest.providerSources, ["c/con_leche_nat_hash_provider.c"]);
});

test("slice path guard rejects equal, nested ignored, and symlinked source paths", async () => {
  const root = await mkdtemp(join(tmpdir(), "slice-path-guard-"));
  try {
    const sourceDir = join(root, "upstream-src");
    const ignoredLake = join(sourceDir, ".lake");
    const siblingOut = join(root, "out-dir");
    const aliasLink = join(root, "src-alias");
    await mkdir(ignoredLake, { recursive: true });
    await writeFile(join(sourceDir, "lakefile.lean"), "-- original\n");
    await symlink(sourceDir, aliasLink);

    const sources = [{ label: "upstream", path: sourceDir }];

    // Disjoint sibling output & project directories are allowed
    await assertPathsDisjointFromSources(
      [
        { label: "--out", path: siblingOut },
        { label: "--project-dir", path: join(siblingOut, "project") },
      ],
      sources,
    );

    // Equal root rejected
    await assert.rejects(
      () =>
        assertPathsDisjointFromSources(
          [{ label: "--project-dir", path: sourceDir }],
          sources,
        ),
      /must not equal or reside inside read-only source/,
    );

    // Nested ignored descendant (.lake/review-project) rejected
    await assert.rejects(
      () =>
        assertPathsDisjointFromSources(
          [{ label: "--project-dir", path: join(sourceDir, ".lake", "review-project") }],
          sources,
        ),
      /must not equal or reside inside read-only source/,
    );

    // Symlink alias equal or nested rejected
    await assert.rejects(
      () =>
        assertPathsDisjointFromSources(
          [{ label: "--out", path: aliasLink }],
          sources,
        ),
      /must not equal or reside inside read-only source/,
    );
    await assert.rejects(
      () =>
        assertPathsDisjointFromSources(
          [{ label: "--out", path: join(aliasLink, ".lake", "out") }],
          sources,
        ),
      /must not equal or reside inside read-only source/,
    );

    // Original tracked file untouched
    assert.equal(await readFile(join(sourceDir, "lakefile.lean"), "utf8"), "-- original\n");
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("slice provenance records repo state and deterministic slice content digest", async () => {
  const dir = await mkdtemp(join(tmpdir(), "slice-prov-"));
  try {
    await writeFile(join(dir, "a.txt"), "hello\n");
    await mkdir(join(dir, ".lake"), { recursive: true });
    await writeFile(join(dir, ".lake", "ignored.txt"), "noise\n");
    const d1 = await computeDirectoryDigest(dir);
    await writeFile(join(dir, ".lake", "ignored.txt"), "different noise\n");
    const d2 = await computeDirectoryDigest(dir);
    assert.equal(d1, d2, "ignored .lake files must not change slice content digest");
    await writeFile(join(dir, "a.txt"), "changed\n");
    const d3 = await computeDirectoryDigest(dir);
    assert.notEqual(d1, d3, "real slice file edits must change slice content digest");

    const prevCeiling = process.env.GIT_CEILING_DIRECTORIES;
    process.env.GIT_CEILING_DIRECTORIES = dirname(dir);
    let prov;
    try {
      prov = await collectSliceProvenance(join(appRoot, "slices/prettyM"), dir);
    } finally {
      if (prevCeiling === undefined) delete process.env.GIT_CEILING_DIRECTORIES;
      else process.env.GIT_CEILING_DIRECTORIES = prevCeiling;
    }
    assert.equal(prov.virRoot.commit, null);
    assert.match(prov.slice.contentSha256, /^[0-9a-f]{64}$/);
  } finally {
    await rm(dir, { recursive: true, force: true });
  }
});
