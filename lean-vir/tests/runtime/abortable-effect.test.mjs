/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
import assert from "node:assert/strict";
import test from "node:test";
import { createAbortableSetup, createHostLifecycle, resourcesFor } from "../../web/src/host/vir-active-host-bindings.js";
import { createBrowserEventHostBindings } from "../../web/src/host/vir-dom-host-bindings.js";
import { beginHostCallTransaction, abortHostCallTransaction } from "../../web/src/host-boundary.js";

const guard = createBrowserEventHostBindings()["browser.abortSignal.unlessAborted"];
const aborted = createBrowserEventHostBindings()["browser.abortSignal.aborted"];

function harness() {
  const lifecycle = createHostLifecycle();
  return { lifecycle, prepare: createAbortableSetup(lifecycle) };
}

test("preparing a setup acquires nothing", () => {
  const h = harness();
  const setup = h.prepare(() => assert.fail("preparation ran setup"));
  assert.equal(typeof setup, "function");
  assert.equal(h.lifecycle.debugResourceCounts().active, 0);
});

test("fresh committed setups, native idempotent cleanup, abort-listener reentry", () => {
  const h = harness();
  const signals = [];
  let calls = 0;
  const setup = h.prepare(signal => {
    signals.push(signal);
    // Registered before the guard's own retirement listener.
    signal.addEventListener("abort", () => callback("late"));
    const callback = guard(signal, () => calls++);
    callback("active");
  });
  const first = setup();
  first(); first();
  assert.equal(calls, 1);
  assert.equal(aborted(signals[0]), true);
  assert.equal(h.lifecycle.debugResourceCounts().active, 0);
  const second = setup();
  assert.notEqual(signals[0], signals[1]);
  assert.equal(aborted(signals[1]), false);
  h.lifecycle.dispose();
  second();
  assert.equal(calls, 2);
  assert.equal(aborted(signals[1]), true);
  assert.throws(() => setup(), /disposed/);
});

test("setup failure rolls back ownership and preserves exact primary error", () => {
  const h = harness();
  const primary = {};
  let signal;
  const setup = h.prepare(value => { signal = value; throw primary; });
  assert.throws(() => setup(), error => error === primary);
  assert.equal(signal.aborted, true);
  assert.equal(h.lifecycle.debugResourceCounts().active, 0);
});

test("modeled cleanup fault preserves primary-first aggregate and closes ownership", () => {
  const h = harness();
  const primary = new Error("setup");
  const cleanupFailure = new Error("modeled abort failure");
  const Original = globalThis.AbortController;
  globalThis.AbortController = class extends Original {
    abort() { super.abort(); throw cleanupFailure; }
  };
  try {
    const setup = h.prepare(() => { throw primary; });
    assert.throws(() => setup(), error =>
      error instanceof AggregateError && error.errors[0] === primary &&
      error.errors[1] === cleanupFailure);
    assert.equal(h.lifecycle.debugResourceCounts().active, 0);
    h.lifecycle.dispose();
  } finally { globalThis.AbortController = Original; }
});

test("modeled unregister failure still attempts native abort and cannot reopen cleanup", () => {
  const h = harness();
  const failure = new Error("modeled unregister failure");
  let signal;
  const setup = h.prepare(value => { signal = value; });
  const cleanup = setup();
  h.lifecycle.removeDisposable = () => { throw failure; };
  assert.throws(cleanup, error => error === failure);
  assert.equal(signal.aborted, true);
  cleanup();
  h.lifecycle.dispose();
});

test("active void wrapper preserves argument and error until retirement", () => {
  const controller = new AbortController();
  const argument = {};
  const failure = {};
  const callback = guard(controller.signal, value => {
    assert.equal(value, argument);
    throw failure;
  });
  assert.throws(() => callback(argument), error => error === failure);
  controller.abort();
  assert.equal(callback(argument), undefined);
  assert.equal(guard(controller.signal, () => assert.fail("retired"))(), undefined);
});

test("an unrelated transaction cannot cancel a committed setup", () => {
  const h = harness();
  let signal;
  let callback;
  const calls = [];
  const setup = h.prepare(value => {
    signal = value;
    callback = guard(value, arg => calls.push(arg));
  });
  const transaction = beginHostCallTransaction();
  const cleanup = setup();
  abortHostCallTransaction(transaction);
  assert.equal(signal.aborted, false);
  callback("live");
  cleanup();
  callback("late");
  assert.deepEqual(calls, ["live"]);
  assert.equal(signal.aborted, true);
  assert.equal(h.lifecycle.debugResourceCounts().active, 0);
});

test("guards share one cleanup independently of ambient transactions", () => {
  const controller = new AbortController();
  const { signal } = controller;
  signal.addEventListener("abort", event => event.stopImmediatePropagation());
  const calls = [];
  const callback = value => calls.push(value);
  const first = guard(signal, callback);
  const transaction = beginHostCallTransaction();
  const second = guard(signal, callback);
  abortHostCallTransaction(transaction);
  first(1);
  second(2);
  first(3);
  const owner = resourcesFor(signal);
  assert.equal(owner.debugResourceCounts().active, 1);
  controller.abort();
  first(4);
  assert.equal(owner.debugResourceCounts().active, 0);
  assert.deepEqual(calls, [1, 2, 3]);
});

test("AbortSignal.any preserves input order and native first reason across both branches", async () => {
  const compose = createBrowserEventHostBindings()["browser.abortSignal.any"];
  const first = new AbortController();
  const second = new AbortController();
  const signals = [first.signal, second.signal];
  const combined = compose(signals);
  const retired = guard(combined, () => assert.fail("retired continuation"));
  const success = Promise.resolve(1).then(retired, retired);
  const failure = Promise.reject(2).then(retired, retired);
  const reason = {};
  second.abort(reason);
  first.abort({});
  assert.equal(combined.reason, reason);
  assert.equal(compose(signals).reason, first.signal.reason);
  assert.equal(compose([]).aborted, false);
  assert.deepEqual(await Promise.all([success, failure]), [undefined, undefined]);
});

test("synthetic events cannot retire an active signal or consume the real abort listener", () => {
  const controller = new AbortController();
  let calls = 0;
  const callback = guard(controller.signal, () => ++calls);
  controller.signal.dispatchEvent(new Event("abort"));
  assert.equal(callback(), undefined);
  assert.equal(calls, 1);
  controller.abort();
  callback();
  assert.equal(calls, 1);
});

test("interaction ref cleanup uses the exact value and refuses an already aborted signal", async () => {
  const { createBrowserReactHostBindings } = await import("../../web/src/vir-react-host-bindings.js");
  const h = harness();
  const reset = createBrowserReactHostBindings(h.lifecycle)["react.ref.resetOnDispose"];
  const ref = { current: "active" }, initial = {};
  let signal;
  const cleanup = h.prepare(owner => {
    signal = owner;
    reset(ref, signal, initial);
  })();
  assert.equal(ref.current, "active");
  cleanup();
  assert.equal(ref.current, initial);
  assert.throws(() => reset(ref, signal, null), error => error === signal.reason);
  assert.equal(ref.current, initial);
  h.lifecycle.dispose();
});

test("server rendering acquires no controller or callback", async () => {
  const { createElement } = await import("react");
  const { renderToString } = await import("react-dom/server");
  const { createBrowserReactHostBindings } = await import("../../web/src/vir-react-host-bindings.js");
  const lifecycle = createHostLifecycle();
  const hook = createBrowserReactHostBindings(lifecycle)["react.useEffect"];
  function Server() {
    hook(createAbortableSetup(lifecycle)(() => assert.fail("ran setup on server")), []);
    return "ready";
  }
  assert.equal(renderToString(createElement(Server)), "ready");
  assert.equal(lifecycle.debugResourceCounts().active, 0);
});

test("guard preserves ordinary native callable proxies and rechecks abort after reflection", () => {
  const controller = new AbortController();
  const values = [];
  const fn = value => values.push(value);
  guard(controller.signal, new Proxy(fn, { get: () => true }))(1);
  guard(controller.signal, new Proxy(fn, {
    getOwnPropertyDescriptor() { throw new Error("opaque callable"); },
  }))(2);
  guard(controller.signal, new Proxy(fn, {
    getOwnPropertyDescriptor() { controller.abort(); },
  }))(3);
  assert.deepEqual(values, [1, 2]);
});
