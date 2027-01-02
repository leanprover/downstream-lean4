/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { copyFile, mkdir, mkdtemp, readFile, writeFile } from "node:fs/promises";
import { join } from "node:path";
import { virIrpkgLakeBuildArgs, resolveVirIrpkgPathSync } from "../../scripts/packages/irpkg-generator.mjs";
import { repositoryPath, repositoryRoot } from "../../scripts/repository-paths.mjs";
import { createVirRuntimeFactory } from "../../web/src/vir-runtime-node.js";

// This check builds a client-specific reactor. CI builds the generic
// artifacts separately in the build-demo job.
const fixture = repositoryPath("fixtures", "client-native-extern");
const buildRoot = repositoryPath("build");
await mkdir(buildRoot, { recursive: true });
const client = await mkdtemp(join(buildRoot, "client-native-cache-"));
console.log(`Client provider cache evidence: ${client}`);
await mkdir(join(client, "lane"));
for (const name of ["lean-toolchain", "ClientNativeFixture.lean"])
  await copyFile(join(fixture, name), join(client, name));
const lakefile = await readFile(join(fixture, "lakefile.lean"), "utf8");
await writeFile(join(client, "lakefile.lean"), lakefile.replace('"../.."', JSON.stringify(repositoryRoot)));
const manifestPath = join(client, "lean-vir-native-externs.json");
const manifest = JSON.parse(await readFile(join(fixture, "lean-vir-native-externs.json"), "utf8"));
const source = await readFile(join(fixture, "client_native_fixture.c"), "utf8");
const provider = '#include "increment.h"\n' + source.replace("value + 1;", "value + PROVIDER_INCREMENT;");
const select = (path) => writeFile(manifestPath, JSON.stringify({ ...manifest, providerSources: [path] }));
const writeHeader = (directory, increment) => writeFile(
  join(client, directory, "increment.h"), `#define PROVIDER_INCREMENT ${increment}\n`,
);
await writeFile(join(client, "lane", "provider.c"), provider);
await writeHeader("lane", 1);
await select("lane/provider.c");

const env = { ...process.env, VIR_NATIVE_EXTERN_MANIFEST: manifestPath,
  VIR_SKIP_PACKAGES: "1", VIR_WASM_PROFILE: "release" };
delete env.VIR_NATIVE_EXTERN_EXTRAS_FILE;
async function run(label, command, args, cwd = repositoryRoot, expectedStatus = 0) {
  const result = spawnSync(command, args, {
    cwd, env, encoding: "utf8", timeout: 300_000, maxBuffer: 8 * 1024 * 1024,
  });
  const output = (result.stdout ?? "") + (result.stderr ?? "");
  const log = join(client, `${label}.log`);
  await writeFile(log, output);
  assert.ifError(result.error);
  assert.equal(result.status, expectedStatus, `${label} failed. See ${log}\n${output.slice(-1600)}`);
  return output;
}

await run("package-tool", "lake", virIrpkgLakeBuildArgs(["vir_native_wrappers"]));
await run("client-lean", "lake", ["build"], client);
const packagePath = join(client, "native.irpkg");
await run("client-package", "lake", ["env", resolveVirIrpkgPathSync(), packagePath,
  join(client, "package.md"), "--target-marked-module", "ClientNativeFixture"], client);
const packageBytes = await readFile(packagePath);
const wasmPath = repositoryPath("web/public/vir-upstream.wasm");

async function check(label, expected, timing) {
  const output = await run(label, "npm", ["run", "probe:upstream"]);
  assert.match(output, /strict unresolved symbols: 0/);
  if (timing) assert.match(output, timing);
  const wasmBytes = await readFile(wasmPath);
  const runtime = await createVirRuntimeFactory({ wasmBytes }).createRuntime({
    irPackageSet: [packageBytes],
  });
  try {
    assert.equal(runtime.call("ClientNativeFixture.exportedIncrement", 1), expected, label);
    assert.equal(runtime.call("ClientNativeFixture.exportedIncrementWithProof", 1), expected, label);
    assert.equal(runtime.call("ClientNativeFixture.exportedEnding", 1), 141, label);
  } finally {
    runtime.dispose();
  }
  console.log(`${label}: result ${expected}, ${output.match(/compiled_objects=.*$/m)?.[0]}`);
}

await check("first-provider", 2);
const helper = await readFile(repositoryPath("scripts/wasm-compile-common.sh"));
const helperDigest = createHash("sha256").update(helper).digest("hex");
const stamp = await readFile(repositoryPath("build/upstream-probe/obj/compile-flags.stamp"), "utf8");
assert.ok(stamp.split("\n").includes(`compile_helper_sha256=${helperDigest}`));
await check("warm-provider", 2, /compiled_objects=0 link_reused=yes/);
await writeFile(join(client, "lane_provider.c"), provider);
await writeHeader(".", 2);
await select("lane_provider.c");
await check("switched-provider", 3, /compiled_objects=1 link_reused=no/);
await writeHeader(".", 3);
await check("header-only", 4, /compiled_objects=1 link_reused=no/);

// A mismatched call can become a trapping stub at the first link that sees
// both signatures. Exercise the relocatable bundle and final reactor separately.
const lastGoodWasm = await readFile(wasmPath);
async function rejectMismatch(label, contents, symbol) {
  await writeFile(join(client, `${label}.c`), contents);
  await select(`${label}.c`);
  const output = await run(label, "npm", ["run", "probe:upstream"], repositoryRoot, 1);
  assert.ok(output.includes(`error: function signature mismatch: ${symbol}`), output);
  assert.ok(lastGoodWasm.equals(await readFile(wasmPath)), `${label} replaced the working reactor`);
}
await rejectMismatch("bad-provider",
  source.replace("uint32_t vir_client_native_increment", "float vir_client_native_increment"),
  "vir_client_native_increment");
await rejectMismatch("bad-runtime-call",
  "extern double lean_float32_of_nat(void *);\n" +
    source.replace("value + 1;", "(uint32_t)lean_float32_of_nat(lean_box(value));"),
  "lean_float32_of_nat");

await select("lane/provider.c");
await check("return-to-first-provider", 2, /compiled_objects=0 link_reused=no/);
