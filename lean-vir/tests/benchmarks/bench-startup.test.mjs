/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

const script = fileURLToPath(new URL("../../benchmarks/harness/bench-startup.mjs", import.meta.url));

function run(...args) {
  return spawnSync(process.execPath, [script, ...args], { encoding: "utf8" });
}

test("startup benchmark help lists the workloads and sampling options", () => {
  const result = run("--help");
  assert.equal(result.status, 0, result.stderr);
  assert.match(result.stdout, /--package fixtures-basic\|demo-host/);
  assert.match(result.stdout, /--warmup N.*--samples N/);
});

test("startup benchmark rejects invalid workloads and sample counts", () => {
  for (const [args, message] of [
    [["--package", "unknown"], /unknown package unknown/],
    [["--warmup=-1"], /--warmup requires a nonnegative integer/],
    [["--samples", "0"], /--samples requires a positive integer/],
  ]) {
    const result = run(...args);
    assert.equal(result.status, 1, result.stderr);
    assert.match(result.stderr, message);
  }
});

test("startup benchmark rejects an existing report before sampling", (t) => {
  const dir = mkdtempSync(join(tmpdir(), "vir-startup-"));
  t.after(() => rmSync(dir, { recursive: true, force: true }));
  const path = join(dir, "report.json");
  writeFileSync(path, "{}");
  const result = run("--json", path);
  assert.equal(readFileSync(path, "utf8"), "{}");
  assert.equal(result.status, 1);
  assert.match(result.stderr, /already exists/);
  assert.equal(result.stdout, "");
});
