/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import { createVirRuntimeFactory } from "../../web/src/vir-runtime-node.js";
import { spawnSync } from "node:child_process";
import { copyFile, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { virIrpkgLakeBuildArgs, resolveVirIrpkgPathSync } from "../../scripts/packages/irpkg-generator.mjs";
import { readIrPackageFile } from "../../scripts/packages/irpkg-format.mjs";
import {
  repositoryPath,
  repositoryRoot as repoRoot,
} from "../../scripts/repository-paths.mjs";

const fixtureRoot = repositoryPath("fixtures", "client-native-extern");
const manifestPath = join(fixtureRoot, "lean-vir-native-externs.json");
const wrapperTool = repositoryPath(".lake", "build", "bin", "vir_native_wrappers");

// This fixture runs host tools built in VIR's workspace against its own compiled
// modules. Reject a stale nested pin before Elan downloads another toolchain.
assert.equal(
  (await readFile(join(fixtureRoot, "lean-toolchain"), "utf8")).trim(),
  (await readFile(repositoryPath("lean-toolchain"), "utf8")).trim(),
  "client-native-extern fixture must use VIR's exact Lean toolchain",
);

function run(command, args, options = {}) {
  const result = spawnSync(command, args, {
    cwd: options.cwd ?? repoRoot,
    env: options.env ?? process.env,
    encoding: "utf8",
  });
  if (result.error) throw result.error;
  assert.equal(result.status, 0, result.stderr || result.stdout);
  return result;
}

function runManifest(path, outputs) {
  return spawnSync(
    "lake",
    ["-d", fixtureRoot, "env", wrapperTool, "--manifest", path, ...outputs],
    { cwd: repoRoot, encoding: "utf8" },
  );
}

async function expectManifestFailure(tempRoot, name, manifest, pattern) {
  const path = join(tempRoot, `${name}.json`);
  await writeFile(path, `${JSON.stringify(manifest, null, 2)}\n`);
  const outputs = [
    "wrappers.cpp",
    "registry.inc",
    "sources.txt",
    "symbols.tsv",
  ].map((file) => join(tempRoot, `${name}-${file}`));
  const result = runManifest(path, outputs);
  assert.notEqual(result.status, 0, `${name} unexpectedly succeeded`);
  assert.match(result.stderr || result.stdout, pattern);
}

run("lake", virIrpkgLakeBuildArgs(["vir_native_wrappers"]));
run("lake", ["env", "lean", "tests/native/NativeSymbols.lean"]);
const virIrpkgPath = resolveVirIrpkgPathSync();
run("lake", ["-d", fixtureRoot, "build"]);

const tempRoot = await mkdtemp(join(tmpdir(), "vir-client-native-extern-"));
try {
  const baseManifest = JSON.parse(await readFile(manifestPath, "utf8"));
  const wrapperPath = join(tempRoot, "wrappers.cpp");
  const registryPath = join(tempRoot, "registry.inc");
  const sourcesPath = join(tempRoot, "sources.txt");
  const symbolsPath = join(tempRoot, "symbols.tsv");
  const generated = runManifest(manifestPath, [
    wrapperPath,
    registryPath,
    sourcesPath,
    symbolsPath,
  ]);
  assert.equal(generated.status, 0, generated.stderr || generated.stdout);

  const wrappers = await readFile(wrapperPath, "utf8");
  const registry = await readFile(registryPath, "utf8");
  assert.match(wrappers, /vir_client_native_increment/);
  assert.match(registry, /s436c69656e744e617469766546697874757265\/s696e6372656d656e74\/", "([^"]+)", \1___boxed\)/);
  const ending = registry.match(/"(\w+_ending__)", (\1_00__boxed)\)/);
  assert.ok(ending, "expected the escaped boxed name for ending_");
  assert.ok(wrappers.includes(ending[2] + "("), "the compiler must emit the registered target");
  assert.equal(
    (await readFile(sourcesPath, "utf8")).trim(),
    join(fixtureRoot, "client_native_fixture.c"),
  );
  // Manifest order. The exotic names have distinct native and fallback results for input 1.
  const cases = [
    { name: "increment", symbol: "vir_client_native_increment", entry: "Increment", native: 2, fallback: 2 },
    { name: "incrementWithProof", symbol: "vir_client_native_increment", entry: "IncrementWithProof", native: 2, fallback: 2 },
    { name: "«quoted.dot»", symbol: "vir_client_native_quoted_dot", entry: "QuotedDot", native: 111, fallback: 11 },
    { name: "«1»", symbol: "vir_client_native_quoted_numeral", entry: "QuotedNumeral", native: 121, fallback: 21 },
    { name: "café", symbol: "vir_client_native_cafe", entry: "Cafe", native: 131, fallback: 31 },
    { name: "ending_", symbol: "vir_client_native_ending", entry: "Ending", native: 141, fallback: 41 },
  ];
  assert.equal(
    (await readFile(symbolsPath, "utf8")).trim(),
    cases.map(({ name, symbol }) => `ClientNativeFixture.${name}\t${symbol}`).join("\n"),
  );

  // Exercise both selections against the same compiled module, without
  // inheriting a native profile from the shell running this contract test.
  const profileEnv = { ...process.env };
  delete profileEnv.VIR_NATIVE_EXTERN_MANIFEST;
  delete profileEnv.VIR_NATIVE_EXTERN_EXTRAS_FILE;
  for (const native of [true, false]) {
    const profile = native ? "native" : "fallback";
    const packagePath = join(tempRoot, `${profile}.irpkg`);
    const reportPath = join(tempRoot, `${profile}.report.md`);
    run(
      "lake",
      [
        "env",
        virIrpkgPath,
        packagePath,
        reportPath,
        "--target-marked-module",
        "ClientNativeFixture",
      ],
      {
        cwd: fixtureRoot,
        env: native
          ? { ...profileEnv, VIR_NATIVE_EXTERN_MANIFEST: manifestPath }
          : profileEnv,
      },
    );
    const { manifest } = await readIrPackageFile(packagePath);
    assert.equal(manifest.metadata.targets[0].mode, "markedModule");
    assert.equal(manifest.metadata.targets[0].module, "ClientNativeFixture");
    assert.deepEqual(
      manifest.exports.map((entry) => entry.entry).sort(),
      cases.map(({ entry }) => `ClientNativeFixture.exported${entry}`).sort(),
    );
    // A client-enabled Wasm artifact makes native lookup an executable check.
    if (process.env.VIR_CLIENT_NATIVE_WASM) {
      const factory = createVirRuntimeFactory({ wasmBytes: await readFile(process.env.VIR_CLIENT_NATIVE_WASM) });
      const runtime = await factory.createRuntime({ irPackageSet: [await readFile(packagePath)] });
      try {
        for (const test of cases) {
          const value = runtime.call(`ClientNativeFixture.exported${test.entry}`, 1);
          assert.equal(value, test[profile], `${profile} ${test.name}`);
        }
      } finally { runtime.dispose(); }
    }
    const report = await readFile(reportPath, "utf8");
    for (const { name, symbol } of cases) {
      const nativeBoundary = `\`ClientNativeFixture.${name}\` -> \`${symbol}\``;
      const referenceBody = `Lean reference body for \`ClientNativeFixture.${name}\``;
      assert.equal(report.includes(nativeBoundary), native, nativeBoundary);
      assert.equal(report.includes(referenceBody), !native, referenceBody);
    }
  }

  await copyFile(
    join(fixtureRoot, "client_native_fixture.c"),
    join(tempRoot, "client_native_fixture.c"),
  );
  // Ordinary IO keeps its native ABI. Runtime effects use a different
  // error type even though the generated boxed signatures look identical.
  const ioManifest = join(tempRoot, "io-action.json");
  await writeFile(ioManifest, JSON.stringify({
    ...baseManifest, externs: ["ClientNativeFixture.ioAction"],
  }));
  const io = runManifest(ioManifest, [wrapperPath, registryPath, sourcesPath, symbolsPath]);
  assert.equal(io.status, 0, io.stderr || io.stdout);
  for (const action of ["runtimeAction", "domAction", "reactAction"]) {
    await expectManifestFailure(
      tempRoot, action,
      { ...baseManifest, externs: [`ClientNativeFixture.${action}`] },
      /native extern .* returns (RuntimeM|DomM|ReactM)/,
    );
  }
  const rejectedPackage = spawnSync("lake", [
    "env", virIrpkgPath, join(tempRoot, "invalid.irpkg"), join(tempRoot, "invalid.md"),
    "--target-module", "ClientNativeFixture", "ClientNativeFixture.runtimeAction",
  ], {
    cwd: fixtureRoot, encoding: "utf8",
    env: { ...profileEnv, VIR_NATIVE_EXTERN_MANIFEST: join(tempRoot, "runtimeAction.json") },
  });
  assert.notEqual(rejectedPackage.status, 0);
  assert.match(rejectedPackage.stderr + rejectedPackage.stdout,
    /native extern .*runtimeAction. returns RuntimeM/);
  await expectManifestFailure(
    tempRoot,
    "duplicate-extern",
    {
      ...baseManifest,
      externs: [baseManifest.externs[0], baseManifest.externs[0]],
    },
    /duplicate `ClientNativeFixture\.increment`/,
  );
  await expectManifestFailure(
    tempRoot,
    "builtin-collision",
    { ...baseManifest, externs: ["Nat.add"] },
    /collides with the built-in native extern catalog/,
  );
  await expectManifestFailure(
    tempRoot,
    "unknown-extern",
    { ...baseManifest, externs: ["ClientNativeFixture.missing"] },
    /no Lean IR declaration found/,
  );
  await expectManifestFailure(
    tempRoot,
    "constant",
    { ...baseManifest, externs: ["ClientNativeFixture.unsupportedConstant"] },
    /unsupportedConstant.*must be a function/,
  );
  await expectManifestFailure(
    tempRoot,
    "incompatible-shared-provider",
    {
      ...baseManifest,
      externs: [
        "ClientNativeFixture.increment",
        "ClientNativeFixture.incompatibleIncrement",
      ],
    },
    /share provider `vir_client_native_increment` with incompatible ABIs \(parameter count 1 vs 2\)/,
  );
  await expectManifestFailure(
    tempRoot,
    "unknown-field",
    { ...baseManifest, nativeLookup: "dynamic" },
    /unknown field `nativeLookup`/,
  );
  await expectManifestFailure(
    tempRoot,
    "empty-modules",
    { ...baseManifest, modules: [] },
    /field `modules` must not be empty/,
  );
  await expectManifestFailure(
    tempRoot,
    "absolute-provider",
    {
      ...baseManifest,
      providerSources: [join(tempRoot, "client_native_fixture.c")],
    },
    /must be relative to the manifest/,
  );
  await expectManifestFailure(
    tempRoot,
    "parent-provider",
    { ...baseManifest, providerSources: ["../client_native_fixture.c"] },
    /must be a normalized relative path/,
  );
  await expectManifestFailure(
    tempRoot,
    "missing-provider",
    { ...baseManifest, providerSources: ["missing.c"] },
    /provider source `missing\.c` does not exist/,
  );
  await expectManifestFailure(
    tempRoot,
    "unsupported-provider-extension",
    { ...baseManifest, providerSources: ["client_native_fixture.h"] },
    /must be a C or C\+\+ source file/,
  );
} finally {
  await rm(tempRoot, { recursive: true, force: true });
}

console.log("client-native extern manifest smoke ok");
