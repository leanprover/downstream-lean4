/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import test from "node:test";
import { setImmediate } from "node:timers/promises";
import { runInNewContext } from "node:vm";
import { registerHostCallRollback } from "../../web/src/host-boundary.js";
import { VirHostState } from "../../web/src/runtime/host-state.js";
import { VirRuntime } from "../../web/src/runtime/core.js";
import { RuntimeCallTiming } from "../../web/src/runtime/call-timing.js";
import { HOST_IMPORT_BOUNDARY } from "../../web/src/runtime/interface-manifest.js";
import { booleanBoundary, resourceBoundary } from "../support/interface-fixtures.mjs";

test("finalizing the same manifest reuses host plans and reset clears them", () => {
  const state = new VirHostState();
  const manifest = Object.freeze({ hostImports: [{
    target: "test.bool", args: [], result: booleanBoundary(),
    boundary: HOST_IMPORT_BOUNDARY.HOST_RESOURCE,
  }] });
  state.setManifest(manifest);
  const plans = state.hostImportPlans;
  assert.equal(plans.length, 1);
  state.setManifest(manifest);
  assert.equal(state.hostImportPlans, plans);

  state.setManifest(null);
  assert.deepEqual(state.hostImportPlans, []);
  state.setManifest(manifest);
  assert.notEqual(state.hostImportPlans, plans);
  assert.equal(state.hostImportPlans.length, 1);
  state.setManifest(Object.freeze({ hostImports: [] }));
  assert.deepEqual(state.hostImportPlans, []);
});

test("required host bindings are looked up as calls do and all missing targets are named", () => {
  const { HOST_RESOURCE, OBJECT_HANDLE, EXPLICIT_CONVERSION } = HOST_IMPORT_BOUNDARY;
  const entry = (target, boundary = HOST_RESOURCE) =>
    ({ target, args: [], result: booleanBoundary(), boundary });
  const manifest = Object.freeze({ hostImports: [
    entry("test.user"), entry("test.default"), entry("test.shadowed"),
    entry("test.b"), entry("test.a"), entry("test.b"), entry("toString"), entry("test.text"),
    // The runtime implements these two itself.
    entry("js.leanRef", OBJECT_HANDLE), entry("js.jsonSafeV1.decode", EXPLICIT_CONVERSION),
  ] });
  const run = () => true;
  const user = { "test.user": run, "test.shadowed": null, "test.text": "not a function" };
  const defaultHostBindings = { "test.default": run, "test.shadowed": run };
  for (const hostBindings of [user, new Map(Object.entries(user))]) {
    const lazy = new VirHostState({ hostBindings, defaultHostBindings });
    lazy.setManifest(manifest);
    lazy.checkRequiredHostBindings();

    const state = new VirHostState({ hostBindings, defaultHostBindings, requireHostBindings: true });
    state.checkRequiredHostBindings();
    state.setManifest(manifest);
    assert.throws(() => state.checkRequiredHostBindings(), {
      name: "TypeError",
      message: "Vir host import bindings not found: test.b, test.a, toString, test.text",
    });
  }
  const state = new VirHostState({ requireHostBindings: true });
  state.setManifest({ hostImports: [entry("test.only")] });
  assert.throws(() => state.checkRequiredHostBindings(), /^TypeError: Vir host import binding not found: test\.only$/);
});

test("per-call frames isolate exact uncaught values including falsy primitives", () => {
  const hostState = new VirHostState({ defaultHostBindings: {} });
  const outer = hostState.beginCallFrame();
  for (const value of [undefined, null, false, 0, "", Symbol("s")]) {
    const inner = hostState.beginCallFrame();
    hostState.recordUncaughtValue(value);
    // First value recorded in a frame wins.
    hostState.recordUncaughtValue("second");
    assert.ok(Object.is(inner.uncaught.value, value));
    assert.equal(outer.uncaught, null);
    hostState.endCallFrame(inner);
  }
  hostState.endCallFrame(outer);
  assert.deepEqual(hostState.callFrames, []);
});

test("export errors preserve the first terminal fault over secondary traps and balance timing", () => {
  for (const timed of [false, true]) {
    const hostState = new VirHostState({ defaultHostBindings: {} });
    const failure = new Error("original host fault");
    const runtime = new VirRuntime({
      memory: new WebAssembly.Memory({ initial: 1 }),
      vir_call_resolved_objects() {
        hostState.retireWithFault(failure);
        throw new WebAssembly.RuntimeError("secondary trap");
      },
    }, { hostState });
    runtime.resolveCallSlot = () => 1;
    const timing = timed ? new RuntimeCallTiming() : null;
    assert.throws(
      () => runtime.callResolvedObjects({ entry: "test" }, null, [], () => {}, timing),
      error => error === failure,
    );
    assert.equal(runtime.failure, failure);
    assert.deepEqual(hostState.callFrames, []);
    assert.equal(hostState.callTimings.length, 0);
    timing?.finish();
    runtime.dispose();
  }
});

test("rejected Promises from either realm preserve synchronous TypeError and run rollback", async () => {
  const results = [
    () => Promise.reject(new Error("discarded Bool result")),
    () => {
      const promise = runInNewContext('Promise.reject(new Error("discarded cross-realm Bool result"))');
      assert.equal(promise instanceof Promise, false);
      return promise;
    },
    () => ({
      then() { assert.fail("ordinary thenables must not be awaited"); },
      get catch() { assert.fail("ordinary thenables must not have catch read"); },
    }),
  ];
  let rollbacks = 0;
  const hostState = new VirHostState({ hostBindings: {
    "test.asyncBool"() {
      registerHostCallRollback(() => rollbacks++);
      return results.shift()();
    },
  } });
  const runtime = new VirRuntime({ memory: new WebAssembly.Memory({ initial: 1 }) }, { hostState });
  try {
    hostState.setManifest({ hostImports: [{
      target: "test.asyncBool", args: [], result: booleanBoundary(),
      boundary: HOST_IMPORT_BOUNDARY.HOST_RESOURCE,
    }] });
    const calls = results.length;
    for (let call = 1; call <= calls; call++) {
      assert.throws(() => hostState.callObjects(0, 0, 0),
        error => error instanceof TypeError && /Promise where Bool requires/.test(error.message));
      assert.equal(rollbacks, call);
    }
    await setImmediate();
  } finally { runtime.dispose(); }
});

test("promise and any views keep the exact cross-realm Promise", () => {
  const promise = runInNewContext("Promise.resolve(37)");
  Object.defineProperties(promise, {
    then: { get() { assert.fail("exact Js result must not have then read"); } },
    catch: { get() { assert.fail("exact Js result must not have catch read"); } },
  });
  const hostState = new VirHostState({ hostBindings: { "test.exactPromise": () => promise } });
  const runtime = new VirRuntime({
    memory: new WebAssembly.Memory({ initial: 1 }),
    vir_obj_resource(value) {
      assert.equal(value, promise);
      return 42;
    },
  }, { hostState });
  try {
    for (const jsKind of ["promise", "any"]) {
      hostState.setManifest({ hostImports: [{
        target: "test.exactPromise", args: [],
        result: resourceBoundary({ tag: "jsReference" }, { declaration: "Test.Resource", jsKind }),
        boundary: HOST_IMPORT_BOUNDARY.HOST_RESOURCE,
      }] });
      assert.equal(hostState.callObjects(0, 0, 0), 42);
    }
  } finally { runtime.dispose(); }
});

test("failed exception rooting retires the runtime after rollback and preserves the cause", () => {
  const events = [];
  const failure = new Proxy({}, {
    getPrototypeOf() { assert.fail("hostile proxy must not be inspected"); },
  });
  const hostState = new VirHostState({ hostBindings: {
    "test.failure": () => {
      registerHostCallRollback(() => events.push("rollback"));
      throw failure;
    },
  } });
  const runtime = new VirRuntime({
    memory: new WebAssembly.Memory({ initial: 1 }),
    vir_obj_resource() { events.push("root"); return 0; },
  }, { hostState });
  try {
    hostState.setManifest({ hostImports: [{
      target: "test.failure", args: [], result: booleanBoundary(),
      boundary: HOST_IMPORT_BOUNDARY.HOST_RESOURCE,
    }] });
    assert.throws(
      () => hostState.callObjects(0, 0, 0, 4),
      error => error === runtime.failure && /resource root table exhausted/.test(error.message) && error.cause === failure,
    );
    assert.deepEqual(events, ["rollback", "root"]);
    assert.throws(() => runtime.requireLiveRuntime(), /fresh runtime/);
  } finally { runtime.dispose(); }
});

test("failed transactional rollback retires the runtime with an AggregateError preserving both causes", () => {
  const primary = new Error("provider failure");
  const rollbackFailure = new Error("rollback failure");
  const hostState = new VirHostState({ hostBindings: {
    "test.brokenRollback": () => {
      registerHostCallRollback(() => { throw rollbackFailure; });
      throw primary;
    },
  } });
  const runtime = new VirRuntime({
    memory: new WebAssembly.Memory({ initial: 1 }),
    vir_obj_resource() { assert.fail("failed rollback must not root exception"); },
  }, { hostState });
  try {
    hostState.setManifest({ hostImports: [{
      target: "test.brokenRollback", args: [], result: booleanBoundary(),
      boundary: HOST_IMPORT_BOUNDARY.HOST_RESOURCE,
    }] });
    assert.throws(
      () => hostState.callObjects(0, 0, 0, 4),
      error => error === runtime.failure && error instanceof AggregateError &&
        error.errors[0] === primary && error.errors[1] === rollbackFailure,
    );
    assert.throws(() => runtime.requireLiveRuntime(), /fresh runtime/);
  } finally { runtime.dispose(); }
});

test("ordinary resource rooting exhaustion retires live runtimes and cannot be swallowed, while disposal stays distinct", () => {
  const hostState = new VirHostState({ hostBindings: {
    "test.outer": () => {
      try {
        runtime.makeObjectResource({}, "nested argument");
      } catch {
        // An outer JS provider catching the exhaustion error cannot revive the instance.
      }
      return true;
    },
  } });
  const runtime = new VirRuntime({
    memory: new WebAssembly.Memory({ initial: 1 }),
    vir_obj_resource() { return 0; },
  }, { hostState });
  try {
    hostState.setManifest({ hostImports: [{
      target: "test.outer", args: [], result: booleanBoundary(),
      boundary: HOST_IMPORT_BOUNDARY.HOST_RESOURCE,
    }] });
    assert.throws(
      () => hostState.callObjects(0, 0, 0, 4),
      error => error === runtime.failure && /could not be lowered to a Lean host resource object/.test(error.message),
    );
    assert.throws(() => runtime.requireLiveRuntime(), /fresh runtime/);
  } finally { runtime.dispose(); }

  // Explicit disposal before or during vir_obj_resource must not latch runtime.failure.
  const disposedBefore = new VirRuntime({
    memory: new WebAssembly.Memory({ initial: 1 }),
    vir_obj_resource() { assert.fail("disposed runtime must not call vir_obj_resource"); },
  });
  disposedBefore.dispose();
  assert.throws(() => disposedBefore.makeObjectResource({}, "before"), /has been disposed/);
  assert.equal(disposedBefore.failure, null);

  let disposedDuring;
  disposedDuring = new VirRuntime({
    memory: new WebAssembly.Memory({ initial: 1 }),
    vir_obj_resource() { disposedDuring.dispose(); return 0; },
  });
  assert.throws(() => disposedDuring.makeObjectResource({}, "during"), /has been disposed/);
  assert.equal(disposedDuring.failure, null);
});

test("empty Lean error messages are preserved across call and closure boundaries", () => {
  const unitBoundary = { native: { type: { tag: "unit" } }, value: { tag: "unit" } };
  const entry = { entry: "Test.empty", args: [], result: unitBoundary, effect: "runtime" };
  const runtime = new VirRuntime({
    memory: new WebAssembly.Memory({ initial: 1 }),
    vir_resolve_call_export: () => 1,
    vir_call_resolved_objects: () => 0,
    vir_call_error: () => 0,
    vir_call_error_size: () => 0,
    vir_closure_apply_objects: () => 0,
    vir_closure_call_error: () => 0,
    vir_closure_call_error_size: () => 0,
    vir_obj_unit: () => 1,
    vir_obj_dec: () => {},
  });
  runtime.hasObjectValueExports = () => true;
  runtime.interfaceManifest = { exports: [entry] };
  runtime.rebuildManifestExports();
  try {
    assert.throws(
      () => runtime.call("Test.empty"),
      error => error instanceof Error && error.message === "",
    );
    assert.throws(
      () => runtime.callWith({}, "Test.empty"),
      error => error instanceof Error && error.message === "",
    );
    assert.throws(
      () => runtime.callTimed("Test.empty"),
      error => error instanceof Error && error.message === "",
    );
    const cell = {
      runtime,
      object: 1,
      live: true,
      callType: {
        native: {
          type: { tag: "closure" },
          metadata: { signature: { effect: "runtime", args: [], result: unitBoundary.native } },
        },
        value: { tag: "function", args: [], result: unitBoundary.value },
      },
    };
    assert.throws(
      () => runtime.callClosure(cell, []),
      error => error instanceof Error && error.message === "",
    );
    assert.equal(runtime.failure, null);
  } finally { runtime.dispose(); }
});
