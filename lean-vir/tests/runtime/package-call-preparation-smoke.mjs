/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import test from "node:test";
import { createVirRuntimeFactory } from "../../web/src/vir-runtime-node.js";
import {
  IR_PACKAGE_SECTION as SECTION,
  readIrPackageInfo,
  replaceIrPackageManifest,
} from "../../scripts/packages/irpkg-format.mjs";
import { declarationRecords, editPackageTables, readUleb, replaceSection, sectionBytes, uleb } from "./irpkg-fixture.mjs";
import { assert, createRuntimeModuleProject, join, readFile } from "./shared.mjs";

const directory = await mkdtemp(join(tmpdir(), "vir-call-preparation-"));
try {
  const project = await createRuntimeModuleProject(join(directory, "modules"), {
    CallPreparation: `module
public def CallPreparation.nat (value : Nat) : Nat := value
public def CallPreparation.wide (value : UInt64) : UInt64 := value
`,
  });
  const built = project.build();
  assert.equal(built.status, 0, built.stderr || built.stdout);
  const path = join(directory, "calls.irpkg");
  const generated = project.runVirIrpkg([
    path, join(directory, "calls.report.md"),
    "--target-all-module", "CallPreparation",
  ]);
  assert.equal(generated.status, 0, generated.stderr || generated.stdout);
  const bytes = await readFile(path);
  const info = readIrPackageInfo(bytes);
  const factory = createVirRuntimeFactory({
    wasmBytes: await readFile(new URL("../../web/public/vir-upstream.wasm", import.meta.url)),
  });

  // Both metadata copies agree, but neither establishes that the export has
  // an executable declaration. This must fail at prepare, not the first call.
  const renamedManifest = structuredClone(info.manifest);
  renamedManifest.exports.find(entry => entry.entry === "CallPreparation.nat").entry =
    "CallPreparation.bad";
  renamedManifest.exports.find(entry => entry.entry === "CallPreparation.bad").nameKey =
    "s43616c6c5072657061726174696f6e/s626164/";
  const names = editPackageTables(bytes);
  const oldExport = readUleb(names.name("CallPreparation.nat")).value;
  const newExport = names.name("CallPreparation.bad");
  const summaries = Uint8Array.from(sectionBytes(bytes, SECTION.EXPORT_SUMMARIES));
  const summaryCount = readUleb(summaries);
  let replaced = false;
  let offset = summaryCount.offset;
  for (let i = 0; i < summaryCount.value; i++) {
    const ref = readUleb(summaries, offset);
    if (ref.value === oldExport) {
      assert.equal(newExport.length, ref.offset - offset);
      summaries.set(newExport, offset);
      replaced = true;
    }
    offset = readUleb(summaries, ref.offset + 1).offset + 1;
  }
  assert.ok(replaced);
  const missingExport = replaceIrPackageManifest(
    names.finish(replaceSection(bytes, SECTION.EXPORT_SUMMARIES, summaries)), renamedManifest,
  );
  await test("unbound exports are rejected before finalization", () =>
    assertRejectedBeforeFinish(missingExport,
      /interface export `CallPreparation.bad` has no IR declaration/));

  // Keep the 64-bit base and wrapper body intact, but remove the wrapper's
  // association with this export. A base cannot satisfy a boxed boundary.
  const boxedNames = editPackageTables(bytes);
  const boxedName = readUleb(boxedNames.name("CallPreparation.wide._boxed")).value;
  const boxedEntry = declarationRecords(bytes).find(entry => entry.name === boxedName);
  assert.ok(boxedEntry?.boxed);
  const boxBase = boxedNames.name("CallPreparation.wide");
  const lostBase = boxedNames.name("CallPreparation.lost");
  assert.equal(lostBase.length, boxBase.length);
  const boxedDecls = Uint8Array.from(sectionBytes(bytes, SECTION.DECLARATIONS));
  boxedDecls.set(lostBase, boxedEntry.boxed.offset - boxBase.length);
  const missingBoxed = boxedNames.finish(replaceSection(bytes, SECTION.DECLARATIONS, boxedDecls));
  await test("64-bit exports require their boxed declaration before finalization", () =>
    assertRejectedBeforeFinish(missingBoxed,
      /interface export `CallPreparation.wide` requires a boxed IR declaration/));

  // Declarations may be in a dependency while the root owns their public
  // summaries. Resolving separately within each decoded member loses them.
  const dependencyManifest = structuredClone(info.manifest);
  dependencyManifest.exports = [];
  dependencyManifest.metadata.targets = [];
  dependencyManifest.metadata.packageSetMember = {
    module: "CallPreparation.Declarations", role: "dependency",
  };
  const dependency = replaceIrPackageManifest(
    emptySection(bytes, SECTION.EXPORT_SUMMARIES), dependencyManifest,
  );
  const rootManifest = structuredClone(info.manifest);
  rootManifest.metadata.packageSetMember = {
    module: "CallPreparation.Exports", role: "root",
  };
  rootManifest.metadata.targets = [{
    module: "CallPreparation.Exports", mode: "markedModule", roots: [],
    resolvedRoots: info.manifest.metadata.targets.flatMap(target => target.resolvedRoots),
  }];
  const root = replaceIrPackageManifest(
    emptySection(bytes, SECTION.DECLARATIONS), rootManifest,
  );
  await test("root exports resolve base and boxed declarations in another member", async () => {
    const splitRuntime = await factory.createRuntime({ irPackageSet: [dependency, root] });
    try {
      assert.equal(splitRuntime.packageInfo.packageCount, 2);
      assert.equal(splitRuntime.packageDeclCount(), info.package.declarationCount);
      assertCallable(splitRuntime);
    } finally {
      splitRuntime.dispose();
    }
  });

  await test("unused malformed bodies are deferred until an interpreter lookup", async () => {
    const decls = Uint8Array.from(sectionBytes(bytes, SECTION.DECLARATIONS));
    const params = readUleb(decls, boxedEntry.payloadOffset);
    let pos = params.offset;
    for (let i = 0; i < params.value; i++) pos = readUleb(decls, pos).offset + 2;
    const bodyStart = pos + 1; // result type precedes body
    assert.ok(bodyStart < boxedEntry.payloadOffset + boxedEntry.payloadLength);
    decls[bodyStart] = 0xff;
    const malformed = replaceSection(bytes, SECTION.DECLARATIONS, decls);
    const runtime = await factory.createRuntime({ irPackageSet: [malformed] });
    try {
      assert.equal(runtime.call("CallPreparation.nat", 42n), 42n);
      assert.throws(() => runtime.call("CallPreparation.wide", 42n),
        /invalid IR declaration .*CallPreparation.wide._boxed.*unsupported function body tag 255/);
      assert.ok(runtime.failure instanceof Error);
      assert.throws(() => runtime.call("CallPreparation.nat", 42n), /fresh runtime/);
    } finally {
      runtime.dispose();
    }
  });

  async function assertRejectedBeforeFinish(packageBytes, pattern) {
    const runtime = await factory.createRuntime();
    let finishes = 0;
    const exports = runtime.exports;
    runtime.exports = {
      ...exports,
      vir_finish_ir_package_set() {
        finishes += 1;
        return exports.vir_finish_ir_package_set();
      },
    };
    try {
      assert.throws(() => runtime.loadIrPackageSetBytes([packageBytes]), pattern);
      assert.equal(finishes, 0, "invalid exports must fail before initializers can run");
      assert.equal(runtime.packageDeclCount(), 0);
      assert.equal(runtime.packageInfo, null);
      assert.equal(runtime.interfaceManifest, null);
      assert.equal(runtime.exports.vir_package_interface_manifest_size(), 0);
      // Failed preparation/abort must leave the initial-install path reusable.
      runtime.loadIrPackageSetBytes([bytes]);
      assert.equal(finishes, 1);
      assertCallable(runtime);
    } finally {
      runtime.dispose();
    }
  }
} finally {
  await rm(directory, { recursive: true, force: true });
}

function assertCallable(runtime) {
  assert.equal(runtime.call("CallPreparation.nat", "12345678901234567890"), 12345678901234567890n);
  assert.equal(runtime.call("CallPreparation.wide", "18446744073709551615"), 18446744073709551615n);
}

function emptySection(input, kind) {
  return replaceSection(input, kind, kind === SECTION.DECLARATIONS ? [] : uleb(0));
}
