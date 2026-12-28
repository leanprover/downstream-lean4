/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
import { countLiveCallbacks } from "../support/lean-ownership.js";

import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { createVirRuntimeFactory } from "../../web/src/vir-runtime-node.js";
import { appendInitializerRecords } from "./irpkg-fixture.mjs";
import { assert, createRuntimeModuleProject, join, readFile } from "./shared.mjs";

const directory = await mkdtemp(join(tmpdir(), "vir-initializer-retirement-"));
try {
  const project = await createRuntimeModuleProject(join(directory, "modules"), {
    InitializerRetirement: `module
meta import Vir.Attributes
public import Vir.Js
public section
open Lean.Vir
namespace InitializerRetirement
@[vir_export] def persistentJsValue : Unit := ()
@[vir_export] def retainFirstValue : Unit := ()
@[vir_export] def failSecondValue : Unit := ()
@[vir_js "retirement.makeToken"] opaque makeToken : RuntimeM Js.Object
@[vir_js "retirement.retain"] opaque retainHandle
    (handle : JSL (Unit → Nat)) : RuntimeM Unit
@[vir_js "retirement.shouldFail"] opaque shouldFail : RuntimeM (Js Bool)
def persistentJs : IO Js.Object := makeToken.run
def retainFirst : IO Unit := RuntimeM.run do
  let handle ← LeanRef.toJSL (fun (_ : Unit) => 17)
  retainHandle handle
def failSecond : IO Unit := do
  let flag ← shouldFail.run
  if ← (JsValue.toBool flag).run then throw (IO.userError "initializer IO failure")
def throwToken : IO Unit := RuntimeM.run do
  throw (.js (Js.erase (← makeToken)))
def missingFile : IO Unit := throw (.noFileOrDirectory "a.txt" 2 "missing")
def invalidArgument : IO Unit := throw (.invalidArgument none 22 "bad")
def largeCode : IO Unit := throw (.otherError 4294967295 "other")
-- Keep the initializer actions in the package. Exports cannot return \`IO\`.
@[noinline] def tokenInitializers : Array (IO Js.Object) := #[persistentJs]
@[noinline] def unitInitializers : Array (IO Unit) := #[retainFirst, failSecond, throwToken,
  missingFile, invalidArgument, largeCode]
@[vir_export] def initializerCount : Nat := tokenInitializers.size + unitInitializers.size
@[vir_export] def consume (handle : JSL (Unit → Nat)) : RuntimeM Nat := do
  let closure ← LeanRef.fromJSL handle
  pure (closure ())
end InitializerRetirement`,
  });
  const built = project.build();
  assert.equal(built.status, 0, `${built.stderr}\n${built.stdout}`);

  const packagePath = join(directory, "initializer-retirement.irpkg");
  const generated = project.runVirIrpkg([
    packagePath,
    join(directory, "initializer-retirement.report.md"),
    "--target-marked-module",
    "InitializerRetirement",
  ]);
  assert.equal(generated.status, 0, `${generated.stderr}\n${generated.stdout}`);

  const rootBytes = await readFile(packagePath);
  const packageBytes = appendInitializers(
    rootBytes,
    "InitializerRetirement.persistentJs",
    "InitializerRetirement.retainFirst",
    "InitializerRetirement.failSecond",
  );
  let failNextInitializer = true;
  let failedRuntime = null;
  let stateBeforeFailure = null;
  const retainedHandles = [];
  const persistentToken = { kind: "persistent-js-resource" };
  const factory = createVirRuntimeFactory({
    wasmBytes: await readFile(
      process.argv[2] ?? new URL("../../web/public/vir-upstream.wasm", import.meta.url),
    ),
    hostBindings: {
      "retirement.makeToken": () => persistentToken,
      "retirement.retain": (handle) => { retainedHandles.push(handle); },
      "retirement.shouldFail": () => {
        if (failNextInitializer) {
          failNextInitializer = false;
          stateBeforeFailure = {
            callbacks: countLiveCallbacks(failedRuntime.hostState),
            objectHandles: failedRuntime.hostState.leanObjectHandleCells.size,
          };
          return true;
        }
        return false;
      },
    },
  });

  failedRuntime = await factory.createRuntime();
  try {
    assert.throws(
      () => failedRuntime.loadIrPackageSetBytes([packageBytes]),
      /initializer failed for `InitializerRetirement\.failSecondValue` via `InitializerRetirement\.failSecond`:.*initializer IO failure/,
    );
    assert.deepEqual(stateBeforeFailure, { callbacks: 0, objectHandles: 1 },
      "the first initializer must export a JSL root containing its Lean closure");
    assert.equal(retainedHandles.length, 1);
    const escapedHandle = retainedHandles[0];
    assert.equal(failedRuntime.failure instanceof Error, true,
      "an initializer that has started and failed must retire its interpreter");
    assert.throws(
      () => failedRuntime.loadIrPackageSetBytes([packageBytes]),
      /fresh runtime/,
      "a failed initializer must not permit a replacement package install",
    );
    assert.throws(
      () => failedRuntime.call("InitializerRetirement.consume", escapedHandle),
      /fresh runtime/,
      "the failed interpreter cannot revalidate its escaped JSL closure",
    );
    assert.throws(() => failedRuntime.retainLeanObjectHandleValue(escapedHandle, "escaped initializer handle"),
      /fresh runtime/, "direct handle retention cannot re-enter the failed instance");
    assert.equal(retainedHandles.length, 1,
      "rejected reinstall must not run the initializer or retain a second handle");

    const freshRuntime = await factory.createRuntime({ irPackageSet: [packageBytes] });
    try {
      assert.equal(retainedHandles.length, 2,
        "a fresh interpreter can complete the initializer sequence");
      assert.equal(countLiveCallbacks(freshRuntime.hostState), 0,
        "the retained value is a JSL handle rather than a converted JS callback");
      assert.equal(freshRuntime.call("InitializerRetirement.consume", retainedHandles[1]), 17n);
      assert.throws(
        () => freshRuntime.call("InitializerRetirement.consume", escapedHandle),
        /live Lean object handle resource/,
        "a new interpreter cannot revalidate the retired interpreter's JSL handle",
      );
      assert.equal(freshRuntime.exports.vir_resource_roots_active(), 1,
        "persistent Js initializer result stays rooted across lean_mark_persistent");
      assert.equal(freshRuntime.call("InitializerRetirement.consume", retainedHandles[1]), 17n,
        "rejecting the stale handle leaves the fresh interpreter usable");
    } finally {
      freshRuntime.dispose();
    }
    assert.equal(freshRuntime.exports.vir_resource_roots_active(), 0,
      "disposing the runtime clears persistent Js initializer roots");
  } finally {
    failedRuntime.dispose();
  }
  // `RuntimeM.run` passes an uncaught JavaScript value on to the installer.
  const throwing = appendInitializerRecords(rootBytes, [
    ["InitializerRetirement.retainFirstValue", "InitializerRetirement.throwToken"],
  ]);
  await assert.rejects(() => factory.createRuntime({ irPackageSet: [throwing] }),
    error => error instanceof Error && error.cause === persistentToken);
  // The Wasm runtime formats an initializer's `IO.Error`, including its OS code.
  for (const [name, message] of [
    ["missingFile", "no such file or directory (error code: 2)\n  file: a.txt"],
    ["invalidArgument", "invalid argument (error code: 22, bad)"],
    ["largeCode", "other (error code: 4294967295)"],
  ]) {
    const failing = appendInitializerRecords(rootBytes, [
      ["InitializerRetirement.retainFirstValue", `InitializerRetirement.${name}`],
    ]);
    await assert.rejects(() => factory.createRuntime({ irPackageSet: [failing] }),
      error => error.message.endsWith(`via \`InitializerRetirement.${name}\`: ${message}`));
  }
  console.log("real-Wasm initializer failure retires escaped Lean closure handles; fresh factory runtime succeeds");
} finally {
  await rm(directory, { recursive: true, force: true });
}

function appendInitializers(input, ...entries) {
  return appendInitializerRecords(input, entries.map(entry => [`${entry}Value`, entry]));
}
