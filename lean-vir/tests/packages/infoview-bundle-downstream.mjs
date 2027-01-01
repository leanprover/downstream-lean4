/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import {
  cpSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { encodeDescriptor } from "../../web/src/resources/descriptor.js";
import { readRuntimeExpectation } from "../resources/expected-runtime.mjs";
import { replaceFixture } from "../resources/fixture-edit.mjs";

const repo = fileURLToPath(new URL("../..", import.meta.url));
const temporary = mkdtempSync(path.join(tmpdir(), "vir-downstream-bundle-"));
const producer = path.join(temporary, "producer");
const consumer = path.join(temporary, "consumer");
const staged = path.join(producer, ".vir-generated/VirResourceRuntime.virres");
const shellPath = "vir-infoview-widget.js";
const roles = [
  { role: "runtimeModule", path: "runtime.js" },
  { role: "wasm", path: "runtime.wasm" },
];
const compatibility = JSON.parse(readFileSync(path.join(repo, "vir-resources/compatibility.json")));

// The runtime bytes are a size control. This smoke exercises elaboration, not Wasm execution.
function makePack(name, widget, {
  logicalId = "test/infoview-runtime", mediaType = "text/javascript",
  corrupt = false, wasm = Buffer.alloc(1024 * 1024),
} = {}) {
  const members = [
    ["runtime.js", Buffer.from("export {};"), "text/javascript"],
    ["runtime.wasm", wasm, "application/wasm"],
  ];
  if (widget !== undefined) members.push([shellPath, widget, mediaType]);
  const descriptor = encodeDescriptor({
    schemaVersion: 2,
    logicalId,
    kind: "runtime",
    compatibility,
    fileEntries: widget === undefined ? roles : [...roles, { role: "infoviewWidget", path: shellPath }],
    files: members.map(([path, bytes, mediaType]) => ({
      path, mediaType, byteLength: bytes.length,
      sha256: createHash("sha256").update(bytes).digest("hex"),
    })),
  });
  const header = Buffer.from([86, 73, 82, 82, 69, 83, 0, 1, 0, 0, 0, 0]);
  header.writeUInt32LE(descriptor.length, 8);
  const pack = Buffer.concat([header, descriptor, ...members.map(([, bytes]) => bytes)]);
  if (corrupt) pack[pack.length - 1] ^= 1;
  const file = path.join(temporary, `${name}.virres`);
  writeFileSync(file, pack);
  return file;
}

try {
  mkdirSync(producer);
  mkdirSync(consumer);
  for (const file of [
    "lakefile.lean",
    "lean-toolchain",
    "Vir",
    "Vir.lean",
    "tools",
    "vir-resources",
    "wasm/upstream_shim/abi/resource_null_host.c",
  ]) {
    const destination = path.join(producer, file);
    mkdirSync(path.dirname(destination), { recursive: true });
    cpSync(path.join(repo, file), destination, { recursive: true });
  }
  cpSync(
    path.join(repo, "lean-toolchain"),
    path.join(consumer, "lean-toolchain"),
  );
  writeFileSync(
    path.join(consumer, "lakefile.lean"),
    [
      "import Lake",
      "open Lake DSL",
      "package bundle_consumer",
      'require lean_vir from "../producer"',
      "@[default_target] lean_exe native_imports where",
      "  root := `NativeImports",
      "lean_lib HandleImports",
      "lean_lib AssetImports",
      "lean_lib BrowserImports",
      "lean_lib WidgetImports",
      "lean_lib WidgetBodyFixtures where",
      "  roots := #[`WidgetBodyHelper, `WidgetBodyFacade]",
      "lean_lib InfoviewImports",
      "lean_lib RuntimeOnly",
      "lean_lib RuntimeImports",
      "",
    ].join("\n"),
  );
  for (const [module, lines] of [
    ["HandleImports", [
      "import Vir.Infoview.Panel.Types",
      "#check Lean.Vir.Infoview.PanelWidgetProps",
      "#check Lean.Vir.Infoview.RpcSession",
    ]],
    ["AssetImports", [
      "import Vir.Infoview.Assets",
      '#guard Lean.Vir.Infoview.base64Encode "widget".toUTF8 == "d2lkZ2V0"',
    ]],
    ["NativeImports", [
      "import Vir.Infoview.Client.Types",
      "import Vir.Infoview.Panel.Types",
      "import Vir.Infoview.Assets",
      "import Vir.Infoview.Package",
      "import Vir.Compiler.Interface.Encode",
      "#check Lean.Vir.Infoview.prepareWidgetPackage",
      "#check Lean.Vir.Infoview.WidgetPackagePreparationError",
      "#check Vir.Interface.ExpectedSignature.matches",
      'def main : IO Unit := IO.println "native Infoview imports ok"',
    ]],
    ["BrowserImports", [
      "import Vir.Infoview.Client",
      "import Vir.Infoview.Panel",
      "#check Lean.Vir.Infoview.RpcSession.call",
      "#check Lean.Vir.Infoview.InteractiveGoals.goals",
    ]],
    ["RuntimeOnly", [
      "import Vir.Infoview.Runtime",
      "#check Lean.Vir.Infoview.readRuntime",
      "example : True := by",
      "  fail_if_success have _ := Lean.Vir.Infoview.widget",
      "  trivial",
    ]],
    ["RuntimeImports", [
      "import Vir.Infoview.RuntimeData",
      "run_cmd do",
      "  let (id, descriptor, wasm) := Lean.Vir.Infoview.Internal.runtimeFields",
      '  IO.FS.writeFile "runtime-fields.json" (Lean.toJson [id, descriptor, wasm]).compress',
    ]],
  ]) {
    writeFileSync(path.join(consumer, `${module}.lean`), lines.join("\n") + "\n");
  }

  for (const file of ["WidgetImports.lean", "InfoviewImports.lean",
    "WidgetBodyHelper.lean", "WidgetBodyFacade.lean"])
    cpSync(path.join(repo, "tests/packages", file), path.join(consumer, file));

  function lakeBuild(targets, pack, failure) {
    const result = spawnSync(
      "lake",
      ["--offline", "-v", "build", ...targets],
      {
        cwd: consumer,
        encoding: "utf8",
        env: { ...withoutNpm, VIR_RUNTIME_PACK: pack },
        timeout: 300_000,
        maxBuffer: 8 * 1024 * 1024,
      },
    );
    const log = `${result.stdout ?? ""}\n${result.stderr ?? ""}`;
    assert.ifError(result.error);
    if (failure) {
      assert.notEqual(result.status, 0, log);
      assert.match(log, failure);
    } else {
      assert.equal(result.status, 0, log);
    }
    return log;
  }

  const noNpmBin = path.join(temporary, "no-npm");
  mkdirSync(noNpmBin);
  const unexpectedNpm = "unexpected npm invocation from an Infoview import";
  writeFileSync(path.join(noNpmBin, "npm"), `#!/bin/sh\necho '${unexpectedNpm}' >&2\nexit 92\n`, { mode: 0o755 });
  writeFileSync(path.join(noNpmBin, "npm.cmd"), `@echo ${unexpectedNpm} 1>&2\r\n@exit /b 92\r\n`);
  const withoutNpm = { ...process.env, PATH: [noNpmBin, process.env.PATH].join(path.delimiter) };
  const leanArtifacts = path.join(producer, ".lake/build/lib/lean/Vir/Infoview");
  function buildWithoutPack(targets) {
    assert.doesNotMatch(lakeBuild(targets, path.join(temporary, "not-present.virres")), /virRuntimePack/);
    assert.ok(!existsSync(staged));
    assert.ok(!existsSync(path.join(leanArtifacts, "Shell.olean")));
  }
  // Check which libraries Lean loads for each consumer. A shared library
  // can still be on disk after its precompilation setting is removed.
  function importedLibraries(module) {
    const setup = path.join(consumer, ".lake/build/ir", module + ".setup.json");
    return JSON.parse(readFileSync(setup, "utf8")).dynlibs.map(file => path.basename(file));
  }
  function buildWithoutCompiler(module) {
    buildWithoutPack([module]);
    const libraries = importedLibraries(module);
    assert.ok(libraries.every(name => !/VirInfoviewServer|VirCompiler|VirPackage\./.test(name)),
      `${module} must not load the package compiler`);
    assert.ok(!existsSync(path.join(leanArtifacts, "Package.olean")));
    assert.ok(!existsSync(path.join(leanArtifacts, "..", "GeneratePackage.olean")));
    return libraries;
  }
  const handles = buildWithoutCompiler("HandleImports");
  assert.ok(!handles.some(name => name.includes("VirInfoviewAssets")),
    "handle-only clients must not load the asset RPC");
  assert.ok(!existsSync(path.join(leanArtifacts, "Assets.olean")));
  const assets = buildWithoutCompiler("AssetImports");
  assert.ok(assets.some(name => name.includes("VirInfoviewAssets")), "asset RPC must load natively");
  buildWithoutPack([]);
  assert.ok(importedLibraries("NativeImports").some(name => name.includes("VirInfoviewServer")),
    "package RPC must load natively");
  for (const module of ["Client", "Panel"]) {
    assert.ok(existsSync(path.join(leanArtifacts, module, "Types.olean")));
    assert.ok(!existsSync(path.join(leanArtifacts, module, "Generated.olean")));
  }
  for (const module of ["Browser", "React", "Js/Generated"])
    assert.ok(!existsSync(path.join(leanArtifacts, "..", `${module}.olean`)),
      `native imports unexpectedly built Vir.${module}`);
  const executable = process.platform === "win32" ? "native_imports.exe" : "native_imports";
  const native = spawnSync(path.join(consumer, ".lake", "build", "bin", executable),
    { cwd: consumer, encoding: "utf8", timeout: 10_000 });
  assert.ifError(native.error);
  assert.equal(native.status, 0, native.stderr);
  assert.equal(native.stdout.trim(), "native Infoview imports ok");
  console.log("VIR downstream native Infoview imports built and ran without npm or generated bindings");

  buildWithoutPack(["BrowserImports"]);
  for (const module of ["Client", "Panel"])
    assert.ok(existsSync(path.join(leanArtifacts, module, "Generated.olean")));
  console.log("VIR downstream Infoview Client and Panel built without npm");

  const widget = Buffer.from('export default "widget π 🍃";\n');
  const selected = makePack("runtime", widget);
  const compiledShell = path.join(leanArtifacts, "Shell.olean");
  const embedded = path.join(consumer, "embedded-widget.js");
  lakeBuild(["WidgetImports"], selected);
  assert.deepEqual(readFileSync(staged), readFileSync(selected));
  assert.deepEqual(readFileSync(embedded), widget);
  const compiledSize = statSync(compiledShell).size;
  assert.ok(compiledSize < 512 * 1024, `Shell.olean is ${compiledSize} bytes`);

  // Only a private dependency of the imported view changes. Keep every Lake artifact.
  const fingerprint = () => readFileSync(path.join(consumer, "widget-fingerprint.txt"), "utf8");
  const before = fingerprint();
  const fixedWrapper = () => readFileSync(path.join(consumer, "generated-widget.js"), "utf8");
  const originalFixed = fixedWrapper();
  const dynamicWrapper = () => readFileSync(path.join(consumer, "dynamic-widget.js"), "utf8");
  const originalDynamic = dynamicWrapper();
  const helper = path.join(consumer, "WidgetBodyHelper.lean");
  const original = readFileSync(helper, "utf8");
  writeFileSync(helper, replaceFixture(original, "initial widget text", "updated widget text"));
  lakeBuild(["WidgetImports"], selected);
  const after = fingerprint();
  assert.notEqual(after, before, "the retained widget must include the updated helper body");
  assert.equal(fixedWrapper(), replaceFixture(originalFixed, before, after),
    "only the program fingerprint should change in the fixed wrapper");
  assert.equal(dynamicWrapper(), originalDynamic, "the dynamic wrapper must survive program edits");
  writeFileSync(helper, original);
  lakeBuild(["WidgetImports"], selected);
  assert.equal(fingerprint(), before, "reverting the helper must restore the original widget fingerprint");
  assert.equal(fixedWrapper(), originalFixed, "reverting the helper must restore the fixed wrapper");

  const carrier = path.join(leanArtifacts, "..", "Resources", "Runtime.olean");
  assert.ok(!existsSync(carrier), "the shell alone must not embed the full runtime");
  const runtimeData = path.join(leanArtifacts, "RuntimeData.olean");
  assert.ok(!existsSync(runtimeData), "shell pulled in RPC data");
  function checkRuntime(pack) {
    // The public import must prepare the data before the inspection fixture names it.
    lakeBuild(["RuntimeOnly"], pack);
    assert.ok(existsSync(runtimeData), "the runtime RPC did not build its data module");
    lakeBuild(["RuntimeImports"], pack);
    const expected = readRuntimeExpectation(pack);
    const [id, descriptor, wasm] = JSON.parse(readFileSync(path.join(consumer, "runtime-fields.json")));
    assert.equal(id, expected.contentId);
    assert.deepEqual(JSON.parse(descriptor), expected.descriptor);
    assert.ok(wasm === expected.files.get("runtime.wasm").toString("base64"), "stale or incorrect Wasm");
    return id;
  }
  const originalId = checkRuntime(selected);
  lakeBuild(["InfoviewImports", "@lean_vir/VirInfoview"], selected);
  assert.ok(!existsSync(carrier), "Infoview unexpectedly built the full runtime carrier");

  // Change only the descriptor. The wrapper must follow the RPC's new pack ID
  // even when the shared shell, Wasm bytes and Lean program are unchanged.
  const rotated = makePack("rotated", widget, { logicalId: "test/rotated-runtime" });
  const rotatedId = checkRuntime(rotated);
  lakeBuild(["WidgetImports"], rotated);
  assert.deepEqual(readFileSync(embedded), widget);
  assert.equal(fingerprint(), before);
  assert.equal(fixedWrapper(), replaceFixture(originalFixed, originalId, rotatedId));
  assert.equal(dynamicWrapper(), replaceFixture(originalDynamic, originalId, rotatedId));

  lakeBuild(["WidgetImports"], makePack("old-runtime"), /missing role infoviewWidget/);
  lakeBuild(["WidgetImports"], makePack("wrong-type", widget, { mediaType: "text/plain" }),
    /infoviewWidget .*requires text\/javascript/);
  lakeBuild(["WidgetImports"], makePack("bad-utf8", Buffer.from([255])),
    /infoviewWidget .*requires valid UTF-8/);
  lakeBuild(["WidgetImports"], makePack("corrupt", widget, { corrupt: true }),
    /HASH_MISMATCH[\s\S]*vir-infoview-widget\.js/);
  lakeBuild(["RuntimeOnly"], makePack("bad-runtime", widget, { corrupt: true }),
    /HASH_MISMATCH[\s\S]*vir-infoview-widget\.js/);
  const replacement = Buffer.from('export default "replacement";\n');
  const updated = makePack("replacement", replacement, { wasm: Buffer.from([255, 0, 1, 2, 3]) });
  // Rebuild just the RPC first. Its trace must be independent of the shell.
  checkRuntime(updated);
  lakeBuild(["WidgetImports"], updated);
  assert.deepEqual(readFileSync(embedded), replacement);
  for (const checkout of [producer, consumer])
    assert.ok(!existsSync(path.join(checkout, "node_modules")));
  console.log(`VIR downstream widget pack smoke ok (Shell.olean: ${compiledSize} bytes)`);
} finally {
  rmSync(temporary, { recursive: true, force: true });
}
