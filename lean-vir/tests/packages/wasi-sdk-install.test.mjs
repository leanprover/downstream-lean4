import assert from "node:assert/strict";
import { execFile, execFileSync, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import {
  copyFileSync, existsSync, lstatSync, mkdirSync, mkdtempSync, readdirSync,
  readFileSync, readlinkSync, rmSync, symlinkSync, unlinkSync, writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { delimiter, join } from "node:path";
import { test } from "node:test";
import { promisify } from "node:util";

function setupInstaller(t) {
  const root = mkdtempSync(join(tmpdir(), "vir-wasi-sdk-"));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const scripts = join(root, "scripts");
  const bin = join(root, "bin");
  const fixture = join(root, "fixture");
  for (const path of [scripts, bin, join(fixture, "wasi-sdk", "bin")])
    mkdirSync(path, { recursive: true });
  copyFileSync(new URL("../../scripts/install-wasi-sdk.sh", import.meta.url),
    join(scripts, "install-wasi-sdk.sh"));
  writeFileSync(join(fixture, "wasi-sdk", "bin", "clang"), "#!/bin/sh\n", { mode: 0o755 });
  const packed = join(root, "fixture.tar.gz");
  execFileSync("tar", ["-czf", packed, "-C", fixture, "wasi-sdk"]);
  const valid = readFileSync(packed);

  writeFileSync(join(bin, "curl"), `#!${process.execPath}
import { copyFileSync, writeFileSync } from "node:fs";
const dest = process.argv[process.argv.indexOf("--output") + 1];
if (process.env.INTERRUPT_DOWNLOAD) {
  writeFileSync(dest, "partial transfer");
  process.exit(18);
}
copyFileSync(process.env.PACKED_SDK, dest);
`, { mode: 0o755 });
  const env = {
    ...process.env, PATH: [bin, process.env.PATH].join(delimiter), PACKED_SDK: packed,
    WASI_SDK_VERSION: "fixture", WASI_SDK_VERSION_FULL: "fixture",
    WASI_SDK_OS: "linux", WASI_SDK_ARCH: "x86_64",
    WASI_SDK_SHA256: createHash("sha256").update(valid).digest("hex"),
  };
  const script = join(scripts, "install-wasi-sdk.sh");
  const install = (extra = {}) => spawnSync("bash", [script],
    { cwd: root, env: { ...env, ...extra }, encoding: "utf8" });
  const cache = join(root, ".tools", "cache");
  const filename = "wasi-sdk-fixture-x86_64-linux.tar.gz";
  const cached = join(cache, filename);
  return { root, bin, script, env, install, cache, filename, cached, valid };
}

test("WASI SDK installer retries interrupted and corrupt cached downloads", (t) => {
  const { root, install, cache, filename, cached, valid } = setupInstaller(t);
  assert.equal(install({ INTERRUPT_DOWNLOAD: "1" }).status, 18);
  assert.deepEqual(readdirSync(cache), []);
  assert.equal(install().status, 0);
  assert.ok(existsSync(join(root, ".tools", "wasi-sdk", "bin", "clang")));

  writeFileSync(cached, "previous partial transfer");
  assert.equal(install().status, 0);
  assert.deepEqual(readFileSync(cached), valid);
  assert.deepEqual(readdirSync(cache), [filename]);

  writeFileSync(cached, "truncated archive without a pinned checksum");
  assert.equal(install({ WASI_SDK_SHA256: "" }).status, 0);
  assert.deepEqual(readFileSync(cached), valid);
});

test("WASI SDK installer rejects archives without Clang before caching them", (t) => {
  const { root, install, cached, valid } = setupInstaller(t);
  const incomplete = join(root, "incomplete");
  mkdirSync(join(incomplete, "wasi-sdk", "bin"), { recursive: true });
  const archive = join(root, "incomplete.tar.gz");
  execFileSync("tar", ["-czf", archive, "-C", incomplete, "wasi-sdk"]);
  const unpinned = { WASI_SDK_SHA256: "" };

  const rejected = install({ ...unpinned, PACKED_SDK: archive });
  assert.notEqual(rejected.status, 0);
  assert.match(rejected.stderr, /does not contain a compiler/);
  assert.equal(existsSync(cached), false);

  copyFileSync(archive, cached);
  const recovered = install(unpinned);
  assert.equal(recovered.status, 0, recovered.stderr);
  assert.deepEqual(readFileSync(cached), valid);
});

test("WASI SDK installer keeps a correct link and publishes concurrent replacements", async (t) => {
  const { root, bin, script, env, install } = setupInstaller(t);
  const link = join(root, ".tools", "wasi-sdk");
  const sdk = "wasi-sdk-fixture-x86_64-linux";
  assert.equal(install().status, 0);

  unlinkSync(link);
  symlinkSync("old-sdk", link);
  const sync = join(root, "sync");
  mkdirSync(sync);
  const realLn = execFileSync("sh", ["-c", "command -v ln"], { encoding: "utf8" }).trim();
  // Synchronize both installers after reaching ln so the second sees the
  // first publication. This also works when each ln creates a private link.
  writeFileSync(join(bin, "ln"), `#!/usr/bin/env bash
set -eu
touch "$TEST_SYNC/$TEST_INSTALL.ready"
for i in {1..200}; do
  if [ -f "$TEST_SYNC/a.ready" ] && [ -f "$TEST_SYNC/b.ready" ]; then break; fi
  sleep .02
done
test -f "$TEST_SYNC/a.ready" && test -f "$TEST_SYNC/b.ready"
if [ "$TEST_INSTALL" = b ]; then
  for i in {1..200}; do
    if [ -f "$TEST_SYNC/a.done" ]; then break; fi
    sleep .02
  done
  test -f "$TEST_SYNC/a.done"
fi
"$TEST_LN" "$@"
touch "$TEST_SYNC/$TEST_INSTALL.done"
`, { mode: 0o755 });
  const run = promisify(execFile);
  await Promise.all(["a", "b"].map((id) => run("bash", [script], {
    cwd: root, timeout: 15_000,
    env: { ...env, TEST_SYNC: sync, TEST_LN: realLn, TEST_INSTALL: id },
  })));
  unlinkSync(join(bin, "ln"));
  assert.equal(readlinkSync(link), sdk);
  assert.deepEqual(readdirSync(join(root, ".tools", sdk)), ["bin"]);
  assert.deepEqual(readdirSync(join(root, ".tools")).sort(), ["cache", "wasi-sdk", sdk]);

  const before = lstatSync(link, { bigint: true });
  assert.equal(install().status, 0);
  const after = lstatSync(link, { bigint: true });
  assert.deepEqual([after.ino, after.ctimeNs], [before.ino, before.ctimeNs]);
});
