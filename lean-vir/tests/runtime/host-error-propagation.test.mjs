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
import { canRecover, recoverable } from "../../web/src/runtime/recoverable.js";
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

test("a pending host error forbids dispatch and reentry without clearing the original", () => {
  const hostState = new VirHostState({ defaultHostBindings: {} });
  const failure = new Error("first failure");
  hostState.recordCallError(failure);
  const runtime = Object.create(VirRuntime.prototype);
  Object.assign(runtime, { hostState, resolveCallSlot: () => 1 });
  for (const operation of [
    () => hostState.callObjectsImpl(0, 0, 0),
    () => runtime.callClosure(1, []),
    () => runtime.callResolvedObjects({ entry: "test" }, null, [], () => {}),
  ]) {
    assert.throws(operation, error => error === failure);
    assert.equal(hostState.callError, failure);
  }
  assert.equal(hostState.takeCallError(), failure);
});

test("export errors preserve the original host error over secondary traps and balance timing", () => {
  for (const timed of [false, true]) {
    const hostState = new VirHostState({ defaultHostBindings: {} });
    const failure = new Error("original host exception");
    const runtime = Object.create(VirRuntime.prototype);
    Object.assign(runtime, {
      hostState,
      resolveCallSlot: () => 1,
      exports: {
        vir_call_resolved_objects() {
          hostState.recordCallError(failure);
          throw new WebAssembly.RuntimeError("secondary trap");
        },
      },
    });
    const timing = timed ? new RuntimeCallTiming() : null;
    assert.throws(
      () => runtime.callResolvedObjects({ entry: "test" }, null, [], () => {}, timing),
      error => error === failure,
    );
    assert.equal(hostState.callError, null);
    assert.equal(hostState.callTimings.length, 0);
    timing?.finish();
  }
});

test("rejected Promises from either realm preserve synchronous Bool host errors", async () => {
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
      assert.throws(() => hostState.callObjects(0, 0, 0), /Promise where Bool requires/);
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

test("only the original marked provider is eligible for recovery", () => {
  const binding = recoverable(() => {});
  assert.equal(canRecover(binding), true);
  assert.equal(canRecover(binding.bind(null)), false);
  assert.equal(canRecover(new Proxy(binding, {})), false);
  const wrapped = Object.defineProperties(() => {}, Object.getOwnPropertyDescriptors(binding));
  assert.equal(canRecover(wrapped), false);
});

test("failed exception rooting or marker lookup preserves the provider throw after rollback", () => {
  for (const proxy of [false, true]) {
    const events = [];
    const failure = new Error("original");
    const provider = recoverable(() => {
      registerHostCallRollback(() => events.push("rollback"));
      throw failure;
    });
    const binding = proxy ? new Proxy(provider, {
      getOwnPropertyDescriptor() {
        events.push("check");
        throw new Error("marker unavailable");
      },
    }) : provider;
    const hostState = new VirHostState({ hostBindings: { "test.failure": binding } });
    const runtime = new VirRuntime({
      memory: new WebAssembly.Memory({ initial: 1 }),
      vir_obj_resource() { events.push("root"); return 0; },
    }, { hostState });
    try {
      hostState.setManifest({ hostImports: [{
        target: "test.failure", args: [], result: booleanBoundary(),
        boundary: HOST_IMPORT_BOUNDARY.HOST_RESOURCE,
      }] });
      assert.throws(() => hostState.callObjects(0, 0, 0, 4), error => error === failure);
      assert.deepEqual(events, ["rollback", proxy ? "check" : "root"]);
    } finally { runtime.dispose(); }
  }
});
