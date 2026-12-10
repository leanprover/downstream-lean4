import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdirSync, mkdtempSync, readFileSync, readdirSync, writeFileSync } from "node:fs";
import { delimiter, dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { test } from "node:test";
import { RUNTIME_ABI_VERSION } from "../../web/src/runtime/versions.js";

const root = fileURLToPath(new URL("../../", import.meta.url));
const scratch = mkdtempSync(join(root, "build/sdk-fetch-"));
const bin = join(scratch, "bin");
const installs = join(scratch, "installs");
const payload = join(scratch, "lean-vir-sdk");
const commit = "d".repeat(40);
for (const directory of [bin, installs, payload]) mkdirSync(directory);
for (const variant of ["older", "newer"]) {
  writeFileSync(join(payload, "fixture.txt"), variant);
  writeFileSync(join(payload, "lean-vir-artifact.json"), JSON.stringify({
    name: "lean-vir-sdk", version: "0.1.0", gitCommit: commit,
    runtimeAbiVersion: RUNTIME_ABI_VERSION,
    files: [{ path: "fixture.txt", sha256: createHash("sha256").update(variant).digest("hex") }],
  }));
  const tarball = join(scratch, "lean-vir-sdk.tar.gz");
  execFileSync("tar", ["-czf", tarball, "-C", scratch, "lean-vir-sdk"]);
  execFileSync("zip", ["-q", `${variant}.zip`, "lean-vir-sdk.tar.gz"], { cwd: scratch });
}

const api = "https://api.github.com/repos/fixture/vir";
const artifact = (variant, day, head = commit, expired = false) => ({
  name: "lean-vir-sdk", created_at: `2026-11-${day}T12:00:00Z`, expired,
  workflow_run: { head_sha: head }, archive_download_url: `${api}/download/${variant}`,
});
const pageOne = [
  artifact("older", "20"),
  ...Array.from({ length: 99 }, () => artifact("older", "19", "a".repeat(40))),
];
const pageTwo = [artifact("newer", "25"), artifact("older", "21"), artifact("older", "26", commit, true)];
for (const [number, records] of [[1, pageOne], [2, pageTwo]]) {
  writeFileSync(join(scratch, `page-${number}.json`), JSON.stringify({
    total_count: pageOne.length + pageTwo.length, artifacts: records,
  }));
}
writeFileSync(join(bin, "gh"), "#!/bin/sh\nprintf 'fixture-token\\n'\n", { mode: 0o755 });
writeFileSync(join(bin, "curl"), `#!${process.execPath}
import { appendFileSync, copyFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
const args = process.argv.slice(2);
const url = new URL(args.find((arg) => arg.startsWith("https://")));
const dest = args[args.indexOf("-o") + 1];
appendFileSync(process.env.FETCH_LOG, JSON.stringify({ url: String(url), dest,
  authenticated: args.includes("Authorization: Bearer fixture-token") }) + "\\n");
if (process.env.FAIL_FETCH) {
  writeFileSync(dest, "partial");
  process.exit(18);
}
const source = url.pathname.endsWith("/actions/artifacts")
  ? "page-" + (url.searchParams.get("page") ?? "1") + ".json"
  : url.pathname.includes("/download/newer") ? "newer.zip"
  : url.pathname.includes("/download/older") ? "older.zip" : "lean-vir-sdk.tar.gz";
copyFileSync(join(process.env.SDK_FIXTURES, source), dest);
`, { mode: 0o755 });

function fetchSdk(label, args, overrides = {}) {
  const out = join(installs, label);
  const log = join(scratch, `${label}.jsonl`);
  writeFileSync(log, "");
  const env = { ...process.env };
  for (const key of Object.keys(env)) if (key.startsWith("VIR_SDK_")) delete env[key];
  const result = spawnSync(join(root, ".lake/build/bin/vir_fetch_sdk"), ["--out", out, ...args], {
    encoding: "utf8", env: { ...env, PATH: [bin, env.PATH].join(delimiter),
      SDK_FIXTURES: scratch, FETCH_LOG: log, GITHUB_TOKEN: "", ...overrides },
  });
  assert.ifError(result.error);
  const requests = readFileSync(log, "utf8").trim().split("\n").filter(Boolean).map(JSON.parse);
  return { result, out, requests };
}

test("commit acquisition uses the environment repo and picks the newest live match across pages", () => {
  const { result, out, requests } = fetchSdk("commit", ["--commit", commit], { VIR_SDK_REPO: "fixture/vir" });
  assert.equal(result.status, 0, result.stderr);
  assert.equal(readFileSync(join(out, "fixture.txt"), "utf8"), "newer");
  assert.deepEqual(requests.map(({ url }) => new URL(url).pathname), [
    "/repos/fixture/vir/actions/artifacts", "/repos/fixture/vir/actions/artifacts",
    "/repos/fixture/vir/download/newer",
  ]);
  assert.deepEqual(requests.slice(0, 2).map(({ url }) => new URL(url).searchParams.get("page")), ["1", "2"]);
  assert.ok(requests.every(({ authenticated }) => authenticated));
});

test("tag acquisition uses the environment repo, gives --repo priority, and ignores empty selectors", () => {
  const { result, requests } = fetchSdk("environment-tag", ["--tag", "fixture-tag"], { VIR_SDK_REPO: "fixture/vir" });
  assert.equal(result.status, 0, result.stderr);
  assert.match(requests[0].url, /^https:\/\/github.com\/fixture\/vir\//);
  const explicit = fetchSdk("explicit-tag", ["--repo", "fixture/explicit"], {
    VIR_SDK_ARCHIVE: "", VIR_SDK_URL: "", VIR_SDK_TAG: "fixture-tag", VIR_SDK_COMMIT: "",
    VIR_SDK_EXPECT_COMMIT: "", VIR_SDK_REPO: "fixture/vir",
  });
  assert.equal(explicit.result.status, 0, explicit.result.stderr);
  assert.match(explicit.requests[0].url, /^https:\/\/github.com\/fixture\/explicit\//);
});

test("network acquisition cleans sibling staging on failure", () => {
  const { result, out, requests } = fetchSdk("failed-download", ["--tag", "fixture-tag"], { FAIL_FETCH: "1" });
  assert.notEqual(result.status, 0);
  assert.match(result.stderr, /failed to download SDK/);
  assert.ok(requests[0].dest.startsWith(dirname(out) + "/"), requests[0].dest);
  assert.ok(!readdirSync(installs).some((entry) => entry.startsWith(".vir-payload-")));
});
