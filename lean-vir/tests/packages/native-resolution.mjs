/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { repositoryRoot } from "../../scripts/repository-paths.mjs";

const result = spawnSync("lake", ["env", "lean", "--run", "tests/packages/NativeResolution.lean"], {
  cwd: repositoryRoot,
  encoding: "utf8",
});
assert.equal(result.status, 0, result.error?.message ?? `${result.stdout}${result.stderr}`);
assert.match(result.stdout, /provenance, live input, recovery and precedence checks passed/);
assert.match(result.stderr, /missing native extern registrations:\n  - NativeResolution\.body \(via Root -> NativeResolution\.body\)/);
assert.match(result.stderr, /from module EmptyInput: NativeResolution\.body: no Lean IR declaration found/);
assert.match(result.stderr, /from module BodyInput: NativeResolution\.body: no standard C extern symbol found/);
console.log("native resolution report and CLI diagnostics passed");
