/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/
import { countLiveCallbacks } from "../support/lean-ownership.js";

import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { createVirRuntime, createVirRuntimeFactory } from "../../web/src/vir-runtime-node.js";
import {
  assert,
  createRuntimeModuleProject,
  join,
  readFile,
  runVirIrpkg,
  spawnSync,
} from "./shared.mjs";

const prefix = "Vir.Fixtures.HostErrorPropagation.";
const temp = await mkdtemp(join(tmpdir(), "vir-host-error-"));
try {
  const built = spawnSync("lake", ["build", "+HostErrorPropagation"], {
    cwd: new URL("../../", import.meta.url), encoding: "utf8",
  });
  assert.equal(built.status, 0, built.stderr || built.stdout);
  const path = join(temp, "host-error.irpkg");
  const generated = runVirIrpkg([
    path, join(temp, "host-error.report.md"), "--target-module", "HostErrorPropagation",
    ...[
      "newCounter", "readCounter", "failThenWork", "failureCallback",
      "invoke", "invocationCallback", "failLean", "makeFailureCallback",
    ].map(x => prefix + x),
  ]);
  assert.equal(generated.status, 0, generated.stderr || generated.stdout);
  let failure = new Error("original host error");
  let hostCalls = 0;
  let shouldThrow = true;
  let catchNested = false;
  let nestedMethod = "closure";
  let callAfterCatch = false;
  let runtime;
  runtime = await createVirRuntime({
    wasmBytes: await readFile(new URL("../../web/public/vir-upstream.wasm", import.meta.url)),
    irPackageSet: [await readFile(path)],
    hostBindings: {
      "test.hostError.fail": () => { if (shouldThrow) throw failure; },
      "test.hostError.record": () => { hostCalls += 1; },
      "test.hostError.invoke": (callback) => {
        const invokeNested = () => nestedMethod === "closure"
          ? callback(undefined)
          : runtime[nestedMethod](prefix + "failThenWork", counter);
        if (!catchNested) return invokeNested();
        assert.throws(invokeNested, error => error === failure);
        if (callAfterCatch) {
          assert.equal(runtime.call(prefix + "readCounter", counter), 0n);
        }
      },
    },
  });
  const counter = runtime.call(prefix + "newCounter");
  try {
    const rootedValues = runtime.hostState.resourceRootCounts().active;
    for (const method of ["call", "callTimed"]) {
      assert.throws(() => runtime[method](prefix + "failThenWork", counter), error => error === failure);
      assert.equal(runtime.call(prefix + "readCounter", counter), 0n, "Lean continuation must not mutate its reference");
      assert.equal(countLiveCallbacks(runtime.hostState), 0, "later callback allocation must not run");
      assert.equal(hostCalls, 0, "later native effects must not run");
      assert.deepEqual(runtime.hostState.callFrames, []);
      assert.equal(runtime.hostState.callTimings.length, 0);
      assert.equal(runtime.hostState.resourceRootCounts().active, rootedValues,
        "failed calls must release their temporary argument roots");
    }
    const callback = runtime.call(prefix + "failureCallback", counter);
    const invokeCallback = runtime.call(prefix + "invocationCallback", callback);
    const roots = countLiveCallbacks(runtime.hostState);
    const resourceRoots = runtime.hostState.resourceRootCounts().active;
    assert.throws(() => callback(undefined), error => error === failure);
    for (nestedMethod of ["call", "callTimed", "closure"]) {
      for (const [outer, invoke] of [
        ["call", () => runtime.call(prefix + "invoke", callback)],
        ["callTimed", () => runtime.callTimed(prefix + "invoke", callback)],
        ["closure", () => invokeCallback(undefined)],
      ]) {
        catchNested = false;
        assert.throws(invoke, error => error === failure,
          `${outer} must preserve an uncaught ${nestedMethod} error`);
        catchNested = true;
        for (callAfterCatch of [false, true]) {
          // Checking the outer result before any further named call is essential:
          // another call clears the C++ diagnostic left by the nested failure.
          assert.doesNotThrow(invoke,
            `${outer} must succeed after catching ${nestedMethod}; subsequent call: ${callAfterCatch}`);
          assert.deepEqual(runtime.hostState.callFrames, []);
          assert.equal(runtime.hostState.callTimings.length, 0);
          assert.equal(countLiveCallbacks(runtime.hostState), roots);
          assert.equal(runtime.hostState.resourceRootCounts().active, resourceRoots,
            "nested calls must release their temporary argument roots");
          assert.equal(runtime.call(prefix + "readCounter", counter), 0n);
          assert.equal(hostCalls, 0, "caught errors must still stop the failed Lean continuation");
        }
      }
    }
    for (const method of ["call", "callTimed"]) {
      assert.throws(() => runtime[method](prefix + "failLean"),
        error => error instanceof Error && error.message === "Lean failure",
        "a Lean error reports its message without an IO prefix");
      assert.equal(runtime.call(prefix + "readCounter", counter), 0n);
    }
    const failureCallback = runtime.call(prefix + "makeFailureCallback");
    assert.throws(
      () => failureCallback(0),
      error => error instanceof Error && error.message === "Lean callback failure",
      "closure errors report the Lean message without an IO prefix",
    );
    // Exact-value rethrow must never invoke Proxy traps on an escaping JS throw.
    const traps = [];
    const silentProxy = new Proxy({}, {
      get(_t, prop) { traps.push(`get:${String(prop)}`); throw new Error("trap"); },
      getPrototypeOf() { traps.push("getPrototypeOf"); throw new Error("trap"); },
      has(_t, prop) { traps.push(`has:${String(prop)}`); throw new Error("trap"); },
      ownKeys() { traps.push("ownKeys"); throw new Error("trap"); },
      getOwnPropertyDescriptor(_t, prop) { traps.push(`gopd:${String(prop)}`); throw new Error("trap"); },
    });
    failure = silentProxy;
    for (const invoke of [
      () => runtime.call(prefix + "failThenWork", counter),
      () => runtime.callTimed(prefix + "failThenWork", counter),
      () => callback(undefined),
    ]) {
      shouldThrow = true;
      assert.throws(invoke, error => error === silentProxy);
      assert.deepEqual(traps, [], "exact rethrow must keep all Proxy traps silent");
      assert.equal(hostCalls, 0);
      assert.equal(runtime.call(prefix + "readCounter", counter), 0n);
      assert.equal(runtime.failure, null, "an effectful exception stays recoverable");
    }
    shouldThrow = false;
    runtime.call(prefix + "failThenWork", counter);
    assert.equal(runtime.call(prefix + "readCounter", counter), 1n);
    assert.equal(hostCalls, 1, "successful imports still permit ordinary continuation");
  } finally {
    runtime.dispose();
    assert.equal(countLiveCallbacks(runtime.hostState), 0);
  }

  // Every RuntimeM host throw is catchable in Lean without poisoning later
  // imports, whereas a throw from a pure import is a terminal fault that
  // permanently retires the runtime (latching runtime.failure before inspecting
  // any thrown Proxy).
  const recoveryProject = await createRuntimeModuleProject(
    join(temp, "recovery-modules"),
    {
      HostErrorRecovery: `module
meta import Vir.Attributes
public import Vir.Js
public section
open Lean.Vir
namespace HostErrorRecovery
@[vir_js "test.recovery.fail"] opaque failHost : RuntimeM Unit
@[vir_js "test.recovery.effect"] opaque laterEffect (value : Js.String) : RuntimeM Unit
@[vir_js "test.recovery.pure"] opaque pureProbe (value : Js.String) : Js.String := value
@[vir_export] def catchThenContinue (value : Js.String) : RuntimeM Js.String := do
  try failHost catch _ => pure ()
  laterEffect value
  pure (pureProbe value)
@[vir_export] def pureFail (value : Js.String) : Js.String := pureProbe value
end HostErrorRecovery`,
    },
  );
  const recoveryBuilt = recoveryProject.build();
  assert.equal(recoveryBuilt.status, 0,
    `${recoveryBuilt.stderr}\n${recoveryBuilt.stdout}`);
  const recoveryPath = join(temp, "host-error-recovery.irpkg");
  const recoveryGenerated = recoveryProject.runVirIrpkg([
    recoveryPath,
    join(temp, "host-error-recovery.report.md"),
    "--target-marked-module",
    "HostErrorRecovery",
  ]);
  assert.equal(recoveryGenerated.status, 0,
    `${recoveryGenerated.stderr}\n${recoveryGenerated.stdout}`);
  let laterEffects = 0;
  let pureShouldThrow = false;
  const pureInspections = [];
  let recoveryRuntime;
  const pureProxy = new Proxy({}, {
    getPrototypeOf() {
      pureInspections.push(recoveryRuntime.failure !== null);
      return Object.prototype;
    },
  });
  recoveryRuntime = await createVirRuntimeFactory({
    wasmBytes: await readFile(
      new URL("../../web/public/vir-upstream.wasm", import.meta.url),
    ),
    hostBindings: {
      "test.recovery.fail": () => { throw new Error("catchable custom throw"); },
      "test.recovery.effect": () => { laterEffects += 1; },
      "test.recovery.pure": value => {
        if (pureShouldThrow) throw pureProxy;
        return value;
      },
    },
  }).createRuntime({ irPackageSet: [await readFile(recoveryPath)] });
  try {
    assert.equal(recoveryRuntime.call("HostErrorRecovery.catchThenContinue", "ok"), "ok");
    assert.equal(laterEffects, 1, "catching a custom RuntimeM throw allows subsequent effects");
    assert.equal(recoveryRuntime.failure, null);

    pureShouldThrow = true;
    assert.throws(
      () => recoveryRuntime.call("HostErrorRecovery.pureFail", "boom"),
      error => error === recoveryRuntime.failure && error.cause === pureProxy,
    );
    assert.ok(pureInspections.length > 0 && pureInspections.every(Boolean),
      "fatal pure import failure latches runtime.failure before inspecting a Proxy");
    assert.throws(
      () => recoveryRuntime.call("HostErrorRecovery.catchThenContinue", "after"),
      /fresh runtime/,
    );
  } finally {
    recoveryRuntime.dispose();
  }

  console.log("real-Wasm host errors, exact rethrow, custom recovery and pure fault retirement PASS");
} finally {
  await rm(temp, { recursive: true, force: true });
}
