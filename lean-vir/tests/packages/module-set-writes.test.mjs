/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */
import assert from "node:assert/strict";
import test from "node:test";
import { spawnSync } from "node:child_process";
import { chmodSync, mkdtempSync, mkdirSync, writeFileSync, readFileSync, linkSync, rmSync, existsSync, statSync, readdirSync, realpathSync } from "node:fs";
import { join } from "node:path";
import { tmpdir } from "node:os";
import { createHash } from "node:crypto";
import { repositoryRoot } from "../../scripts/repository-paths.mjs";

function run(args, expected = 0, cwd = repositoryRoot, env = process.env) {
  const r = spawnSync("lake", args, { cwd, env, encoding: "utf8" });
  assert.equal(r.status, expected, `${r.error ?? ""}\n${r.stdout}\n${r.stderr}`);
  return r.stdout;
}
run(["build", "Vir.GeneratePackage", "Vir.Compiler.Interface.JsonSafeWriter", "+ModuleSetFixture.Root"]);
function temporary(t) {
  const path = mkdtempSync(join(tmpdir(), "vir-module-writes-"));
  t.after(() => rmSync(path, { recursive: true, force: true }));
  return path;
}

test("package writers replace hardlinks and preserve permissions and identical outputs", t => {
  const previousUmask = process.umask(0o022);
  t.after(() => process.umask(previousUmask));
  const scratch = temporary(t), dir = join(scratch, "outputs");
  mkdirSync(dir);
  for (const name of ["text", "binary"]) {
    writeFileSync(join(dir, name), "before");
    chmodSync(join(dir, name), 0o600);
    linkSync(join(dir, name), join(dir, `${name}-cache`));
  }
  // Observe the staging permissions after the payload is written and before
  // the destination mode is copied. The stat call makes this check synchronous.
  const stageModes = join(scratch, "stage-modes");
  const statProbe = join(scratch, "stat");
  writeFileSync(statProbe, `#!/bin/sh
set -eu
export PATH="$VIR_TEST_ORIGINAL_PATH"
for path do :; done
case "$path" in
  "$VIR_TEST_OUTPUTS"/text|"$VIR_TEST_OUTPUTS"/binary)
    for payload in "$VIR_TEST_OUTPUTS"/.vir-irpkg-*/payload; do
      [ -s "$payload" ] || continue
      stage=$(dirname "$payload")
      if [ "$1" = -f ]; then
        mode=$(stat -f %Lp "$stage")
      else
        mode=$(stat -c %a "$stage")
      fi
      printf '%s %s\\n' "$(basename "$path")" "$mode" >> "$VIR_TEST_STAGE_MODES"
    done
    ;;
esac
exec stat "$@"
`, { mode: 0o700 });
  const env = {
    ...process.env,
    PATH: `${scratch}:${process.env.PATH}`,
    VIR_TEST_ORIGINAL_PATH: process.env.PATH,
    VIR_TEST_OUTPUTS: realpathSync(dir),
    VIR_TEST_STAGE_MODES: stageModes,
  };
  run(["env", "lean", "--run", "tests/packages/ModuleSetWrites.lean", "atomic", dir],
    0, repositoryRoot, env);
  assert.deepEqual(readFileSync(stageModes, "utf8").trim().split("\n"), ["text 700", "binary 700"]);
  for (const name of ["text", "binary"]) {
    assert.equal(readFileSync(join(dir, name), "utf8"), "after");
    assert.equal(statSync(join(dir, name)).mode & 0o777, 0o600);
    assert.equal(statSync(join(dir, `${name}-cache`)).mode & 0o777, 0o600);
    assert.equal(readFileSync(join(dir, `${name}-cache`), "utf8"), "before");
  }
  const before = statSync(join(dir, "binary"), { bigint: true });
  run(["env", "lean", "--run", "tests/packages/ModuleSetWrites.lean", "atomic", dir]);
  const after = statSync(join(dir, "binary"), { bigint: true });
  assert.equal(after.mode & 0o777n, 0o600n);
  assert.equal(after.ino, before.ino);
  assert.equal(after.mtimeNs, before.mtimeNs);
});

test("failed atomic replacement preserves the destination and removes temporary siblings", t => {
  const dir = temporary(t);
  mkdirSync(join(dir, "text"));
  writeFileSync(join(dir, "text", "keep"), "original");
  run(["env", "lean", "--run", "tests/packages/ModuleSetWrites.lean", "atomic", dir], 1);
  assert.equal(readFileSync(join(dir, "text", "keep"), "utf8"), "original");
  assert.deepEqual(readdirSync(dir), ["text"]);
});

test("direct module sets remove stale shards and publish portable valid paths", t => {
  const dir = temporary(t), shards = join(dir, "nested", "shards");
  mkdirSync(shards, { recursive: true });
  writeFileSync(join(shards, "obsolete.irpkg"), "stale");
  writeFileSync(join(shards, "keep.txt"), "keep");
  run(["env", "lean", "--run", "tests/packages/ModuleSetWrites.lean", "module", dir]);
  const { packages } = JSON.parse(readFileSync(join(dir, "set.json"), "utf8"));
  assert.ok(packages.length > 1);
  assert.ok(packages.every(p => !p.path.includes("\\")), "descriptor paths must use /");
  assert.equal(existsSync(join(shards, "obsolete.irpkg")), false);
  assert.equal(readFileSync(join(shards, "keep.txt"), "utf8"), "keep");
  for (const p of packages) {
    const bytes = readFileSync(join(dir, p.path));
    assert.equal(bytes.length, p.byteLength);
    assert.equal(createHash("sha256").update(bytes).digest("hex"), p.sha256);
  }
  const descriptor = readFileSync(join(dir, "set.json"));
  const root = readFileSync(join(dir, "nested", "root.irpkg"));
  writeFileSync(join(shards, "older.irpkg"), "stale again");
  run(["env", "lean", "--run", "tests/packages/ModuleSetWrites.lean", "failure", dir], 1);
  assert.deepEqual(readFileSync(join(dir, "set.json")), descriptor);
  assert.deepEqual(readFileSync(join(dir, "nested", "root.irpkg")), root);
  assert.equal(existsSync(join(shards, "older.irpkg")), true, "failure must not clean the previous set");
  run(["env", "lean", "--run", "tests/packages/ModuleSetWrites.lean", "module", dir]);
  assert.equal(existsSync(join(shards, "older.irpkg")), false);
});


test("descriptor paths use portable separators", t => {
  const dir = temporary(t);
  run(["env", "lean", "--run", "tests/packages/ModuleSetWrites.lean", "portable", dir]);
  const { packages } = JSON.parse(readFileSync(join(dir, "set.json"), "utf8"));
  assert.ok(packages.every(p => !p.path.includes("\\")));
});

test("JSON writer rejects Prop before emitting declarations", () => {
  run(["env", "lean", "tests/packages/PropWriter.lean"]);
});

for (const mode of ["shared", "shared-dot", "shared-trailing", "shared-relative"]) {
  test(`shared shard directory retains the root and all descriptor members (${mode})`, t => {
    const dir = temporary(t), shards = join(dir, "nested");
    mkdirSync(shards);
    writeFileSync(join(shards, "obsolete.irpkg"), "stale");
    writeFileSync(join(shards, "keep.txt"), "keep");
    for (let generation = 0; generation < 2; generation++) {
      run(["env", "lean", "--run", "tests/packages/ModuleSetWrites.lean", mode, dir]);
      const { packages } = JSON.parse(readFileSync(join(dir, "set.json"), "utf8"));
      assert.ok(packages.length > 1);
      assert.ok(packages.some(p => p.path === "nested/root.irpkg"));
      for (const p of packages) {
        const bytes = readFileSync(join(dir, p.path));
        assert.equal(bytes.length, p.byteLength);
        assert.equal(createHash("sha256").update(bytes).digest("hex"), p.sha256);
      }
      assert.equal(existsSync(join(shards, "obsolete.irpkg")), false);
      assert.equal(readFileSync(join(shards, "keep.txt"), "utf8"), "keep");
    }
  });
}

test("package writers replace actual read-only Lake cache hardlinks", t => {
  const dir = temporary(t), cached = new Map();
  for (const name of ["report.md", "package.irpkg"]) {
    const output = join(dir, name);
    writeFileSync(output, `before-${name}`);
    const cachePath = run(["env", "lean", "--run", "tests/packages/SaveArtifact.lean",
      join(dir, "cache"), output]).trim();
    cached.set(name, cachePath);
    assert.equal(statSync(output).mode & 0o777, 0o444);
    assert.equal(statSync(output).ino, statSync(cachePath).ino);
    assert.ok(statSync(output).nlink > 1);
  }
  run(["env", "lean", "--run", "tests/packages/ModuleSetWrites.lean", "atomic-cache", dir]);
  for (const [name, cachePath] of cached) {
    const output = join(dir, name), before = statSync(output, { bigint: true });
    assert.equal(readFileSync(output, "utf8"), "after");
    assert.equal(before.mode & 0o777n, 0o444n);
    assert.notEqual(before.ino, statSync(cachePath, { bigint: true }).ino);
    assert.equal(readFileSync(cachePath, "utf8"), `before-${name}`);
    assert.equal(statSync(cachePath).mode & 0o777, 0o444);
    run(["env", "lean", "--run", "tests/packages/ModuleSetWrites.lean", "atomic-cache", dir]);
    const after = statSync(output, { bigint: true });
    assert.equal(after.ino, before.ino);
    assert.equal(after.mtimeNs, before.mtimeNs);
    assert.equal(after.mode, before.mode);
  }
});

test("adding a dependency reserves a shared numeric root filename", t => {
  const dir = temporary(t), project = join(dir, "project"), output = join(project, "output");
  mkdirSync(join(project, "Growth"), { recursive: true });
  mkdirSync(join(output, "shared"), { recursive: true });
  writeFileSync(join(project, "lean-toolchain"), readFileSync(join(repositoryRoot, "lean-toolchain")));
  writeFileSync(join(project, "lakefile.toml"), `name = "growth"
[[require]]
name = "lean_vir"
path = ${JSON.stringify(repositoryRoot)}
[[lean_lib]]
name = "Growth"
`);
  writeFileSync(join(project, "Growth", "Leaf.lean"), `module
namespace Growth.Leaf
@[noinline] public def bump (n : Nat) : Nat := n + 1
end Growth.Leaf
`);
  for (const dependency of [false, true]) {
    writeFileSync(join(project, "Growth", "Root.lean"), `module
meta import Vir.Attributes
${dependency ? "import Growth.Leaf" : ""}
namespace Growth.Root
@[vir_export] public def value (n : Nat) : Nat := ${dependency ? "Growth.Leaf.bump n" : "n"}
end Growth.Root
`);
    run(["build", "+Growth.Root"], 0, project);
    // Keep the physical and descriptor paths unchanged when the dependency appears.
    run(["env", "lean", "--run", join(repositoryRoot, "tools", "GeneratePackage.lean"),
      join(output, "shared", "0.irpkg"), join(output, "report.md"), "--module-set-output",
      join(output, "set.json"), join(output, "shared"), "Growth.Root", "shared/0.irpkg",
      "shared", "--target-marked-module", "Growth.Root"], 0, project);
    const { packages } = JSON.parse(readFileSync(join(output, "set.json"), "utf8"));
    assert.equal(packages.length, dependency ? 2 : 1);
    assert.equal(new Set(packages.map(p => p.path)).size, packages.length);
    assert.ok(packages.some(p => p.role === "root" && p.path === "shared/0.irpkg"));
    for (const member of packages) {
      const bytes = readFileSync(join(output, member.path));
      assert.equal(bytes.length, member.byteLength);
      assert.equal(createHash("sha256").update(bytes).digest("hex"), member.sha256);
    }
  }
});
