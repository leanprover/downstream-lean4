/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import test from "node:test";
import { appendInitializerRecords, editPackageTables, replaceHostRecords, replaceSection, uleb } from "./irpkg-fixture.mjs";
import { createVirRuntimeFactory, VIR_HOST_DISPOSE } from "../../web/src/vir-runtime-node.js";
import {
  IR_PACKAGE_SECTION as SECTION, readIrPackageInfo, replaceIrPackageManifest,
} from "../../scripts/packages/irpkg-format.mjs";
import { assert, createRuntimeModuleProject, join, readFile } from "./shared.mjs";

const directory = await mkdtemp(join(tmpdir(), "vir-package-lifecycle-"));
try {
  const project = await createRuntimeModuleProject(join(directory, "modules"), {
    Lifecycle: `module
meta import Vir.Attributes
public import Vir.Js
open Lean.Vir
public initialize Lifecycle.counter : RuntimeRef Nat ← (RuntimeRef.new 0).run
public initialize Lifecycle.value : Nat ← RuntimeM.run do
  Lifecycle.counter.modify (· + 1)
  Lifecycle.counter.get
@[vir_export] public def Lifecycle.read : RuntimeM Nat := Lifecycle.counter.get
@[vir_export] public def Lifecycle.answer : Nat := Lifecycle.value
@[vir_export] public def Lifecycle.failure : RuntimeM Nat := throw (.new "lifecycle failure")
@[vir_js "test.lifecycle.a"] public opaque Lifecycle.hostA : RuntimeM Unit
@[vir_js "test.lifecycle.b"] public opaque Lifecycle.hostB : RuntimeM Unit
@[vir_export] public def Lifecycle.hostValue : Unit := ()
@[vir_export] public def Lifecycle.readA : RuntimeM Unit := Lifecycle.hostA
@[vir_export] public def Lifecycle.readB : RuntimeM Unit := Lifecycle.hostB
public def Lifecycle.initHost : IO Unit := Lifecycle.hostA.run
public def Lifecycle.initFailure : IO Unit := throw (IO.userError "lifecycle failure")
-- Keep the initializer actions in the package. Exports cannot return \`IO\`.
@[noinline] public def Lifecycle.initializers : Array (IO Unit) := #[Lifecycle.initHost, Lifecycle.initFailure]
@[vir_export] public def Lifecycle.initializerCount : Nat := Lifecycle.initializers.size
`,
    // The counter from docs/guides/JS_EXCEPTIONS.md. `Vir.Runtime` is its only
    // runtime import, so the generator must supply `RuntimeM.run` itself.
    RuntimeOnly: `module
meta import Vir.Attributes
public import Vir.Runtime
public section
open Lean.Vir
initialize RuntimeOnly.counter : RuntimeRef Nat ← (RuntimeRef.new 0).run
@[vir_export] def RuntimeOnly.next : RuntimeM Nat := do
  RuntimeOnly.counter.modify (· + 1)
  RuntimeOnly.counter.get
`,
  });
  const built = project.build();
  assert.equal(built.status, 0, `${built.stderr}\n${built.stdout}`);
  const path = join(directory, "lifecycle.irpkg");
  const generated = project.runVirIrpkg([
    path, join(directory, "lifecycle.report.md"), "--target-marked-module", "Lifecycle",
  ]);
  assert.equal(generated.status, 0, `${generated.stderr}\n${generated.stdout}`);
  const bytes = await readFile(path);
  const info = readIrPackageInfo(bytes);
  const hostCalls = [];
  const factory = createVirRuntimeFactory({
    hostBindings: {
      "test.lifecycle.a": () => { hostCalls.push("A"); },
      "test.lifecycle.b": () => { hostCalls.push("B"); },
    },
    wasmBytes: await readFile(process.argv[2] ??
      new URL("../../web/public/vir-upstream.wasm", import.meta.url)),
  });

  const emptyManifest = structuredClone(info.manifest);
  emptyManifest.exports = [];
  emptyManifest.hostImports = [];
  emptyManifest.metadata.targets = [];
  let empty = bytes;
  for (const kind of [SECTION.DECLARATIONS, SECTION.INIT_GLOBALS,
    SECTION.HOST_IMPORTS, SECTION.EXPORT_SUMMARIES]) {
    empty = replaceSection(empty, kind,
      kind === SECTION.DECLARATIONS ? new Uint8Array() : uleb(0));
  }
  empty = replaceIrPackageManifest(empty, emptyManifest);

  await test("empty package succeeds with status 1 and declaration count 0", async () => {
    const runtime = await factory.createRuntime({ irPackageSet: [empty] });
    try {
      assert.equal(runtime.packageInfo.count, 0);
      assert.equal(runtime.packageInfo.packageCount, 1);
      assert.deepEqual(runtime.interfaceManifest.exports, []);
    } finally { runtime.dispose(); }
  });

  await test("empty dependency before nonempty root preserves count and initialization", async () => {
    const dependencyManifest = structuredClone(emptyManifest);
    dependencyManifest.metadata.packageSetMember = { module: "Lifecycle.Empty", role: "dependency" };
    const rootManifest = structuredClone(info.manifest);
    rootManifest.metadata.packageSetMember = { module: "Lifecycle", role: "root" };
    rootManifest.metadata.targets = rootManifest.metadata.targets.map(target => ({
      ...target, mode: "markedModule", roots: [],
    }));
    const runtime = await factory.createRuntime({ irPackageSet: [
      replaceIrPackageManifest(empty, dependencyManifest),
      replaceIrPackageManifest(bytes, rootManifest),
    ] });
    try {
      assert.equal(runtime.packageInfo.count, info.package.declarationCount);
      assert.equal(runtime.packageInfo.packageCount, 2);
      assert.equal(runtime.call("Lifecycle.answer"), 1n);
      assert.equal(runtime.call("Lifecycle.read"), 1n);
      assert.throws(() => runtime.call("Lifecycle.failure"), { name: "LeanError", message: "lifecycle failure" });
      assert.equal(runtime.call("Lifecycle.read"), 1n, "ordinary Lean failure must preserve initialized globals");
      assert.equal(runtime.exports.vir_finish_ir_package_set(), 0);
      assert.match(runtime.lastPackageError(), /not prepared/);
      assert.equal(runtime.call("Lifecycle.read"), 1n, "invalid finish must neither rerun nor retire initializers");
    } finally { runtime.dispose(); }
  });

  await test("raw phases, partial decoding, duplicates and abort remain transactional", async () => {
    const runtime = await factory.createRuntime();
    const e = runtime.exports;
    const append = input => withBytes(runtime, input, (ptr, size) => e.vir_append_ir_package(ptr, size));
    try {
      assert.equal(append(bytes), 0);
      assert.equal(e.vir_prepare_ir_package_set(), 0);
      assert.equal(e.vir_finish_ir_package_set(), 0);
      assert.equal(e.vir_begin_ir_package_set(), 1);
      assert.equal(e.vir_finish_ir_package_set(), 0);
      assert.equal(e.vir_prepare_ir_package_set(), 0);
      assert.match(runtime.lastPackageError(), /contains no packages/);
      assert.equal(append(empty), 1);
      assert.equal(runtime.packageDeclCount(), 0);
      assert.equal(runtime.lastPackageError(), "");
      // Truncate the declaration section after decoding has begun; the staged
      // empty member must survive cleanup of the partially decoded candidate.
      const decls = info.package.sections.find(section => section.kind === SECTION.DECLARATIONS);
      const partial = replaceSection(bytes, SECTION.DECLARATIONS,
        bytes.subarray(decls.offset, decls.offset + decls.byteLength - 1));
      assert.equal(append(partial), 0);
      assert.notEqual(runtime.lastPackageError(), "");
      assert.equal(runtime.packageDeclCount(), 0);
      assert.equal(append(bytes), 1);
      assert.equal(append(bytes), 0);
      assert.match(runtime.lastPackageError(), /duplicate IR declaration/);
      assert.equal(runtime.packageDeclCount(), info.package.declarationCount);
      assert.equal(e.vir_prepare_ir_package_set(), 1);
      assert.equal(runtime.lastPackageError(), "");
      assert.equal(e.vir_prepare_ir_package_set(), 0);
      assert.equal(append(empty), 0);
      assert.equal(e.vir_finish_ir_package_set(), 1);
      assert.equal(runtime.lastPackageError(), "");
      assert.equal(e.vir_finish_ir_package_set(), 0);
      assert.equal(runtime.packageDeclCount(), info.package.declarationCount);
      e.vir_abort_ir_package_set();
      e.vir_abort_ir_package_set();
      assert.equal(runtime.packageDeclCount(), 0);
      assert.equal(e.vir_package_interface_manifest_size(), 0);
      assert.equal(e.vir_package_format_version(), 0);
      assert.equal(e.vir_begin_ir_package_set(), 1);
      const table = editPackageTables(bytes);
      const missingExport = table.finish(replaceSection(bytes, SECTION.EXPORT_SUMMARIES,
        Uint8Array.from([1, ...table.name("Lifecycle.missing"), 0, 0, 0])));
      assert.equal(append(missingExport), 1);
      assert.equal(e.vir_prepare_ir_package_set(), 0);
      assert.match(runtime.lastPackageError(), /has no IR declaration/);
      assert.equal(append(empty), 0);
      assert.equal(e.vir_finish_ir_package_set(), 0);
      assert.equal(runtime.packageDeclCount(), info.package.declarationCount);
      assert.equal(e.vir_begin_ir_package_set(), 1);
      assert.equal(append(empty), 1);
      assert.equal(e.vir_prepare_ir_package_set(), 1);
      // Raw primitives may finish trusted bytes without a JS manifest parser.
      assert.equal(e.vir_finish_ir_package_set(), 1);
      assert.equal(runtime.packageDeclCount(), 0);
    } finally { runtime.dispose(); }
  });

  await test("initializer failure retires the instance and recovery uses a fresh installation", async () => {
    const failing = appendInitializerRecords(bytes, [
      ["Lifecycle.hostValue", "Lifecycle.initHost"],
      ["Lifecycle.failed", "Lifecycle.initFailure"],
    ]);
    // The native primitive also refuses to reopen the failed initializer's
    // generation, independently of the JavaScript installer's failure latch.
    const raw = await factory.createRuntime();
    try {
      raw.hostState.setManifest(info.manifest);
      assert.equal(raw.exports.vir_begin_ir_package_set(), 1);
      assert.equal(withBytes(raw, failing, (ptr, len) => raw.exports.vir_append_ir_package(ptr, len)), 1);
      assert.equal(raw.exports.vir_prepare_ir_package_set(), 1);
      assert.equal(raw.exports.vir_finish_ir_package_set(), 0);
      assert.match(raw.lastPackageError(), /lifecycle failure/);
      raw.exports.vir_abort_ir_package_set();
      assert.equal(raw.exports.vir_begin_ir_package_set(), 0);
      assert.match(raw.lastPackageError(), /create a fresh runtime/);
    } finally { raw.dispose(); }
    hostCalls.length = 0;
    const runtime = await factory.createRuntime();
    try {
      assert.throws(() => runtime.loadIrPackageSetBytes([failing]),
        /initializer failed for `Lifecycle.failed` via `Lifecycle.initFailure`:.*lifecycle failure/);
      assert.ok(runtime.failure instanceof Error);
      assert.throws(() => runtime.packageDeclCount(), /fresh runtime/);
      assert.throws(() => runtime.loadIrPackageSetBytes([bytes]), /fresh runtime/);
      assert.equal(runtime.packageInfo, null);
      assert.equal(runtime.interfaceManifest, null);
      // Recover through a new instance with different host slots: no interpreter
      // or initialized globals from the failed generation can be reused.
      const retryManifest = structuredClone(info.manifest);
      assert.equal(retryManifest.hostImports.length, 2);
      retryManifest.hostImports.reverse().forEach((entry, slot) => { entry.slot = slot; });
      const retry = replaceIrPackageManifest(replaceHostRecords(bytes, retryManifest.hostImports), retryManifest);
      const recovered = await factory.createRuntime({ irPackageSet: [retry] });
      try {
        assert.equal(recovered.call("Lifecycle.answer"), 1n);
        assert.equal(recovered.call("Lifecycle.read"), 1n);
        assert.deepEqual(hostCalls, ["A"], "the failed initializer must have called host A");
        hostCalls.length = 0;
        recovered.call("Lifecycle.readA");
        recovered.call("Lifecycle.readB");
        assert.deepEqual(hostCalls, ["A", "B"], "fresh runtime must resolve the new host slots");
      } finally { recovered.dispose(); }
    } finally { runtime.dispose(); }
  });

  await test("required host bindings fail before initializers and leave the instance reusable", async () => {
    const calls = [];
    let disposals = 0;
    const hostA = () => { calls.push("A"); };
    const options = {
      wasmModule: await factory.module(),
      hostBindings: { "test.lifecycle.a": hostA },
      defaultHostBindings: () => ({ [VIR_HOST_DISPOSE]() { disposals++; } }),
    };
    // One initializer calls host A, so a late check would leave a trace.
    const program = appendInitializerRecords(bytes, [["Lifecycle.hostValue", "Lifecycle.initHost"]]);

    const lazy = await createVirRuntimeFactory(options).createRuntime({ irPackageSet: [program] });
    try {
      assert.deepEqual(calls.splice(0), ["A"]);
      assert.throws(() => lazy.call("Lifecycle.readB"), /binding not found: test\.lifecycle\.b/);
      assert.equal(lazy.failure, null);
    } finally { lazy.dispose(); }
    assert.equal(disposals, 1);

    await assert.rejects(
      createVirRuntimeFactory({ ...options, requireHostBindings: true }).createRuntime({ irPackageSet: [program] }),
      { name: "TypeError", message: "Vir host import binding not found: test.lifecycle.b" });
    assert.deepEqual(calls, []);
    assert.equal(disposals, 2, "failed creation disposes the bindings that VIR owns");

    await assert.rejects(
      createVirRuntimeFactory({ ...options, hostBindings: null, requireHostBindings: true })
        .createRuntime({ irPackageSet: [program] }),
      /bindings not found: (?=.*test\.lifecycle\.a)(?=.*test\.lifecycle\.b)/);

    // Nothing ran, so the same instance accepts the program once the map is complete.
    const hostBindings = new Map([["test.lifecycle.a", hostA]]);
    const runtime = await createVirRuntimeFactory({ ...options, hostBindings, requireHostBindings: true }).createRuntime();
    try {
      assert.throws(() => runtime.loadIrPackageSetBytes([program]), /binding not found: test\.lifecycle\.b/);
      assert.equal(runtime.failure, null);
      assert.equal(runtime.interfaceManifest, null);
      assert.equal(runtime.packageDeclCount(), 0);
      assert.deepEqual(calls, []);
      hostBindings.set("test.lifecycle.b", () => { calls.push("B"); });
      runtime.loadIrPackageSetBytes([program]);
      runtime.call("Lifecycle.readB");
      assert.deepEqual(calls, ["A", "B"]);
    } finally { runtime.dispose(); }
  });

  await test("exports share state created by a module that imports only Vir.Runtime", async () => {
    const counterPath = join(directory, "runtime-only.irpkg");
    const counter = project.runVirIrpkg([
      counterPath, join(directory, "runtime-only.report.md"), "--target-marked-module", "RuntimeOnly",
    ]);
    assert.equal(counter.status, 0, `${counter.stderr}\n${counter.stdout}`);
    const irPackageSet = [await readFile(counterPath)];
    const first = await factory.createRuntime({ irPackageSet });
    const second = await factory.createRuntime({ irPackageSet });
    try {
      assert.deepEqual([first, second, first, second, first].map(runtime => runtime.call("RuntimeOnly.next")),
        [1n, 1n, 2n, 2n, 3n], "each runtime owns its state");
    } finally {
      first.dispose();
      second.dispose();
    }
  });
} finally {
  await rm(directory, { recursive: true, force: true });
}

function withBytes(runtime, bytes, action) {
  const ptr = runtime.allocBytes(bytes);
  try { return action(ptr, bytes.length); }
  finally { runtime.freeBytes(ptr); }
}
