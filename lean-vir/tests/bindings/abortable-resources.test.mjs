/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import test from "node:test";

import {
  abortHostCallTransaction,
  beginHostCallTransaction,
  VIR_CALLBACK_RETIRED,
} from "../../web/src/host-boundary.js";
import { createHostLifecycle } from "../../web/src/host/vir-active-host-bindings.js";
import { createBrowserHostBindings } from "../../web/src/vir-host-bindings.js";
import { VirHostState } from "../../web/src/runtime/host-state.js";
import { HOST_IMPORT_BOUNDARY } from "../../web/src/runtime/interface-manifest.js";

function geometryEnvironment({
  failObserve = null,
  failAdd = null,
  failDisconnect = null,
} = {}) {
  const observations = [];
  const listeners = [];
  const calls = [];
  let resize;
  const view = {
    ResizeObserver: class {
      constructor(callback) {
        resize = callback;
        calls.push(["construct"]);
      }

      observe(element) {
        calls.push(["observe", element]);
        const failedElement = failObserve === "reference"
          ? reference
          : failObserve === "popup"
            ? popup
            : failObserve;
        if (failedElement === element) throw new Error("observe failed");
        observations.push(element);
      }

      disconnect() {
        calls.push(["disconnect"]);
        if (failDisconnect !== null) throw failDisconnect;
        observations.length = 0;
      }
    },

    addEventListener(type, listener, options) {
      const capture = options?.capture ?? options;
      calls.push(["add", type, listener, capture]);
      if (failAdd === type) throw new Error(`${type} listener failed`);
      if (failAdd?.type === type) throw failAdd.error;
      listeners.push([type, listener, capture]);
      options?.signal?.addEventListener("abort", () =>
        this.removeEventListener(type, listener, capture), { once: true });
    },

    removeEventListener(type, listener, capture) {
      calls.push(["remove", type, listener, capture]);
      const index = listeners.findIndex(entry =>
        entry[0] === type && entry[1] === listener && entry[2] === capture,
      );
      if (index !== -1) listeners.splice(index, 1);
    },
  };
  const reference = { ownerDocument: { defaultView: view } };
  const popup = {};
  return {
    reference,
    popup,
    view,
    observations,
    notify: () => resize(),
    listeners,
    calls,
    state() {
      return { observations: observations.length, listeners: listeners.length };
    },
  };
}

function assertAggregateWithErrors(error, expected) {
  assert.equal(error instanceof AggregateError, true);
  for (const failure of expected) assert.ok(error.errors.includes(failure));
}

function mountGeometry(bindings, reference, popup, update) {
  return bindings["browser.abortSignal.setup"](signal => {
    const view = bindings["browser.abortSignal.observeResize"](signal, [reference, popup], update);
    const listener = bindings["browser.abortSignal.unlessAborted"](signal, update);
    bindings["browser.eventTarget.addEventListener"](view, "resize", listener, { signal });
    bindings["browser.eventTarget.addEventListener"](view, "scroll", listener, { signal, capture: true });
  })();
}

function callResizeThroughHostState({ environment, loweringError, captured, bindings, signal }) {
  const resourceType = {
    native: {
      type: { tag: "resource" },
      metadata: { declaration: "Lean.Vir.Js", jsKind: "value" },
    },
    value: { tag: "jsReference" },
  };
  const values = new Map([
    [1, signal],
    [2, [environment.reference, environment.popup]],
    [3, () => assert.fail("rolled-back observer entered Lean")],
  ]);
  const hostState = new VirHostState({
    hostBindings: {
      "browser.abortSignal.observeResize": bindings["browser.abortSignal.observeResize"],
    },
    defaultHostBindings: {},
  });
  hostState.attach({ memory: new WebAssembly.Memory({ initial: 1 }) });
  hostState.attachRuntime({
    liftJsObjectValue: (_type, pointer) => values.get(pointer),
    makeJsObjectValue: (_type, value) => {
      if (captured !== undefined) captured.value = value;
      if (loweringError !== null) throw loweringError;
      return value;
    },
  });
  hostState.setManifest({
    hostImports: [{
      target: "browser.abortSignal.observeResize",
      boundary: HOST_IMPORT_BOUNDARY.HOST_RESOURCE,
      args: [
        { name: "signal", type: resourceType },
        { name: "elements", type: resourceType },
        { name: "callback", type: resourceType },
      ],
      result: resourceType,
    }],
  });
  const view = new DataView(hostState.exports.memory.buffer);
  view.setUint32(4, 1, true);
  view.setUint32(8, 2, true);
  view.setUint32(12, 3, true);
  return hostState.callObjectsImpl(0, 4, 3);
}

test("synchronous delivery may dispose the owner before subscribe returns", () => {
  const lifecycle = createHostLifecycle();
  const bindings = createBrowserHostBindings({ lifecycle });
  const subscribe = bindings["browser.abortSignal.subscribe"];
  const calls = [];
  let deliver;
  const unmount = bindings["browser.abortSignal.setup"](signal => {
    subscribe(signal, notify => {
      deliver = notify;
      notify("first");
      notify("aborted");
      calls.push("return");
      return () => { calls.push("release"); notify("reentrant"); };
    }, value => {
      calls.push(value);
      lifecycle.dispose();
    });
    assert.deepEqual(calls, ["first", "return", "release"]);
    subscribe(signal, () => assert.fail("already aborted"), assert.fail);
  })();
  unmount();
  deliver("queued");
  assert.deepEqual(calls, ["first", "return", "release"]);
  assert.equal(lifecycle.debugResourceCounts().active, 0);
});

test("failed or rolled-back subscriptions detach without aborting sibling registrations", () => {
  const subscribe = createBrowserHostBindings()["browser.abortSignal.subscribe"];
  const controller = new AbortController();
  const { signal } = controller;
  const calls = [], listeners = [];
  const release = () => calls.push("release");
  const source = listener => { listeners.push(listener); return release; };
  subscribe(signal, source, value => calls.push(value));
  const failure = new Error("subscribe failed");
  assert.throws(() => subscribe(signal, listener => {
    listeners.push(listener);
    throw failure;
  }, assert.fail), e => e === failure);
  assert.throws(() => subscribe(signal, listener => listeners.push(listener), assert.fail),
    /unsubscribe function/);
  const transaction = beginHostCallTransaction();
  try {
    subscribe(signal, source, assert.fail);
  } finally {
    abortHostCallTransaction(transaction);
  }
  for (const listener of listeners) listener("live");
  assert.deepEqual(calls, ["release", "live"]);
  subscribe(signal, source, assert.fail);
  controller.abort();
  for (const listener of listeners) listener("late");
  assert.deepEqual(calls, ["release", "live", "release", "release"]);
});

test("async sources and unsubscribes report a synchronous contract error", async () => {
  const bindings = createBrowserHostBindings();
  const mount = source => bindings["browser.abortSignal.setup"](signal => {
    bindings["browser.abortSignal.subscribe"](signal, source, assert.fail);
  })();
  const reject = async () => { throw new Error("must not escape as an unhandled rejection"); };
  assert.throws(() => mount(reject), /synchronously return an unsubscribe function/);
  const cleanup = mount(() => reject);
  assert.throws(cleanup, /unsubscribe must run synchronously/);
  cleanup();
  await new Promise(resolve => setImmediate(resolve));
});

test("teardown detaches before unsubscribe and preserves setup and release errors", () => {
  const bindings = createBrowserHostBindings();
  const setup = new Error("setup"), release = new Error("unsubscribe");
  const calls = [];
  let deliver;
  const mount = bindings["browser.abortSignal.setup"](signal => {
    const subscribe = bindings["browser.abortSignal.subscribe"];
    subscribe(signal, () => () => calls.push("first"), assert.fail);
    subscribe(signal, notify => {
      deliver = notify;
      return () => { calls.push("last"); notify(); throw release; };
    }, assert.fail);
    throw setup;
  });
  assert.throws(mount, error => {
    assert.deepEqual(error.errors, [setup, release]);
    return true;
  });
  deliver();
  assert.deepEqual(calls, ["last", "first"]);
});

test("a resize adapter closing its owner during observe cannot install a later observation", () => {
  const { reference, popup, view, observations, calls, notify } = geometryEnvironment();
  const controller = new AbortController();
  const observe = view.ResizeObserver.prototype.observe;
  view.ResizeObserver.prototype.observe = function (element) {
    observe.call(this, element);
    notify();
  };
  createBrowserHostBindings()["browser.abortSignal.observeResize"](
    controller.signal, [reference, popup], () => controller.abort(),
  );
  assert.deepEqual(calls.map(([kind]) => kind), ["construct", "observe", "disconnect"]);
  assert.deepEqual(observations, []);
});

test("abortable geometry disconnects before reentrant and queued notifications", () => {
  const bindings = createBrowserHostBindings();
  const reference = {};
  const listeners = [];
  const observed = [];
  let resize;
  let disconnected = false;
  let calls = 0;
  const view = {
    ResizeObserver: class {
      constructor(callback) { resize = callback; }
      observe(element) { observed.push(element); }
      disconnect() { resize(); disconnected = true; }
    },
    addEventListener(type, listener, options) {
      listeners.push([type, listener, Boolean(options.capture)]);
      options.signal.addEventListener("abort", () =>
        this.removeEventListener(type, listener, Boolean(options.capture)), { once: true });
    },
    removeEventListener(...args) {
      const index = listeners.findIndex(entry => entry.every((value, i) => value === args[i]));
      assert.notEqual(index, -1, "removal uses the original callback and capture flag");
      listeners.splice(index, 1);
    },
  };
  reference.ownerDocument = { defaultView: view };
  const popup = {};
  const cleanup = mountGeometry(bindings, reference, popup, value => {
    assert.equal(value, undefined);
    calls++;
  });
  assert.deepEqual(observed, [reference, popup]);
  assert.equal(listeners[1][2], true, "scroll observation includes nested scroll containers");
  resize();
  listeners[0][1]();
  assert.equal(calls, 2);
  const lateScroll = listeners[1][1];
  cleanup();
  cleanup();
  resize();
  lateScroll();
  assert.equal(calls, 2, "saved callbacks cannot reenter the panel after cleanup");
  assert.equal(disconnected, true);
  assert.deepEqual(listeners, []);
});

test("abortable geometry activity follows the shared lifecycle and rejects setup during disposal", () => {
  const lifecycle = createHostLifecycle();
  const environment = geometryEnvironment();
  const bindings = createBrowserHostBindings({ lifecycle });
  const cleanup = mountGeometry(bindings,
    environment.reference,
    environment.popup,
    () => undefined,
  );
  assert.deepEqual(lifecycle.debugResourceCounts(), { active: 1 });
  cleanup();
  assert.deepEqual(lifecycle.debugResourceCounts(), { active: 0 });
  assert.deepEqual(environment.state(), { observations: 0, listeners: 0 });
  lifecycle.dispose();

  const disposalLifecycle = createHostLifecycle();
  const disposalEnvironment = geometryEnvironment();
  const disposalBindings = createBrowserHostBindings({
    lifecycle: disposalLifecycle,
  });
  const disposalCleanup = mountGeometry(disposalBindings,
    disposalEnvironment.reference,
    disposalEnvironment.popup,
    () => undefined,
  );
  assert.deepEqual(disposalLifecycle.debugResourceCounts(), { active: 1 });
  let reentrantError = null;
  const reentrantEnvironment = geometryEnvironment();
  disposalLifecycle.addDisposable({}, () => {
    try {
      mountGeometry(disposalBindings,
        reentrantEnvironment.reference,
        reentrantEnvironment.popup,
        () => undefined,
      );
    } catch (error) {
      reentrantError = error;
    }
  });
  disposalLifecycle.dispose();
  assert.deepEqual(disposalEnvironment.state(), { observations: 0, listeners: 0 });
  assert.deepEqual(disposalLifecycle.debugResourceCounts(), { active: 0 });
  assert.match(
    reentrantError?.message ?? "",
    /host lifecycle cannot register active resources/,
  );
  assert.deepEqual(reentrantEnvironment.calls, []);
  const callsAfterDispose = disposalEnvironment.calls.length;
  disposalCleanup();
  assert.equal(
    disposalEnvironment.calls.length,
    callsAfterDispose,
    "lifecycle disposal leaves the returned cleanup idempotent",
  );

  const rejectedEnvironment = geometryEnvironment();
  assert.throws(
    () => mountGeometry(disposalBindings,
      rejectedEnvironment.reference,
      rejectedEnvironment.popup,
      () => undefined,
    ),
    /host lifecycle cannot register active resources/,
  );
  assert.deepEqual(rejectedEnvironment.state(), { observations: 0, listeners: 0 });
  assert.deepEqual(rejectedEnvironment.calls, []);
});

test("abortable geometry setup rolls back each partial observer and listener installation", () => {
  const bindings = createBrowserHostBindings();
  for (const [stage, options] of [
    ["reference observation", { failObserve: "reference" }],
    ["popup observation", { failObserve: "popup" }],
    ["resize listener", { failAdd: "resize" }],
    ["scroll listener", { failAdd: "scroll" }],
  ]) {
    const environment = geometryEnvironment(options);
    assert.throws(
      () => mountGeometry(bindings,
        environment.reference,
        environment.popup,
        () => undefined,
      ),
      /failed/,
    );
    assert.deepEqual(environment.state(), { observations: 0, listeners: 0 }, stage);
    assert.equal(
      environment.calls.filter(([kind]) => kind === "disconnect").length,
      1,
      `${stage} disconnects the allocated observer`,
    );
  }
});

test("abort runs all manual releases in reverse order even when several fail", () => {
  const bindings = createBrowserHostBindings();
  const calls = [];
  const failures = [new Error("first"), new Error("second")];
  const environment = geometryEnvironment({ failDisconnect: new Error("disconnect") });
  const cleanup = bindings["browser.abortSignal.setup"](signal => {
    bindings["browser.abortSignal.observeResize"](signal, [environment.reference], () => {});
    const style = {
      getPropertyValue: () => "1px",
      getPropertyPriority: () => "important",
      setProperty(name, value, priority) {
        calls.push([signal.aborted, name, value, priority]);
        throw failures[name];
      },
    };
    for (const name of [0, 1]) bindings["browser.abortSignal.saveStyle"](signal, style, name);
  })();
  assert.throws(cleanup, error => {
    assertAggregateWithErrors(error, failures);
    assert.equal(error.errors[2].message, "disconnect");
    return true;
  });
  cleanup();
  assert.deepEqual(calls, [[true, 1, "1px", "important"], [true, 0, "1px", "important"]]);
});

test("abortable geometry preserves setup and disconnect errors", () => {
  const bindings = createBrowserHostBindings();
  const primary = new Error("scroll listener setup failed");
  const failure = new Error("disconnect failed");
  const env = geometryEnvironment({
    failAdd: { type: "scroll", error: primary }, failDisconnect: failure,
  });
  assert.throws(() => mountGeometry(bindings, env.reference, env.popup, () => {}), error => {
    assert.deepEqual(error.errors, [primary, failure]);
    return true;
  });
  assert.deepEqual(env.listeners, []);
});

test("failed host result lowering disconnects only the new observer", () => {
  const environment = geometryEnvironment();
  const lifecycle = createHostLifecycle();
  const bindings = createBrowserHostBindings({ lifecycle });
  const loweringError = new Error("window lowering failed");
  const captured = {};
  const cleanup = bindings["browser.abortSignal.setup"](signal => {
    assert.throws(() => callResizeThroughHostState({
      environment, loweringError, captured, bindings, signal,
    }), error => error === loweringError);
    assert.equal(captured.value, environment.view);
    environment.notify();
    assert.deepEqual(environment.state(), { observations: 0, listeners: 0 });
    assert.equal(signal.aborted, false);
  })();
  const callsAfterRollback = environment.calls.length;
  cleanup();
  assert.deepEqual(lifecycle.debugResourceCounts(), { active: 0 });
  assert.equal(environment.calls.length, callsAfterRollback);
});

test("the listener binding preserves native duplicate registration and removal", () => {
  const bindings = createBrowserHostBindings();
  const trace = add => {
    const target = new EventTarget();
    const first = new AbortController();
    const second = new AbortController();
    let calls = 0;
    const listener = () => { calls++; };
    const ping = () => {
      target.dispatchEvent(new Event("ping"));
      return calls;
    };
    add(target, "ping", listener, { signal: first.signal });
    add(target, "ping", listener, { signal: second.signal });
    const initial = ping();
    second.abort();
    const afterSecond = ping();
    first.abort();
    return [initial, afterSecond, ping()];
  };
  const native = trace((target, ...args) => target.addEventListener(...args));
  assert.equal(native[0], 1);
  assert.deepEqual(trace(bindings["browser.eventTarget.addEventListener"]), native);
});

test("retirement before passive setup or before provider cleanup prevents Lean entry", () => {
  const lifecycle = createHostLifecycle();
  const bindings = createBrowserHostBindings({ lifecycle });
  const target = new EventTarget();
  let retired = false, calls = 0, notify;
  const listener = () => { calls++; };
  const start = signal => {
    bindings["browser.abortSignal.subscribe"](signal, dispatch => {
      notify = dispatch;
      return () => { notify = null; };
    }, listener);
    const guarded = bindings["browser.abortSignal.unlessAborted"](signal, listener);
    bindings["browser.eventTarget.addEventListener"](target, "ping", guarded, { signal, capture: true });
  };
  for (const fn of [listener, start]) {
    Object.defineProperty(fn, VIR_CALLBACK_RETIRED, { get: () => retired });
  }
  const setup = bindings["browser.abortSignal.setup"](start);
  const close = setup();
  target.dispatchEvent(new Event("ping"));
  notify("live");
  retired = true;
  target.dispatchEvent(new Event("ping"));
  notify("retired");
  assert.equal(calls, 2);
  assert.equal(setup(), undefined);
  assert.deepEqual(lifecycle.debugResourceCounts(), { active: 1 });
  lifecycle.dispose();
  close();
  assert.equal(notify, null);
  assert.deepEqual(lifecycle.debugResourceCounts(), { active: 0 });
});

test("a combined signal retires replaced observers and follows parent shutdown", () => {
  const bindings = createBrowserHostBindings();
  const first = geometryEnvironment(), second = geometryEnvironment();
  let calls = 0;
  const close = bindings["browser.abortSignal.setup"](parent => {
    const attach = env => {
      let release;
      bindings["browser.abortSignal.attach"](parent, (signal, dispose) => {
        bindings["browser.abortSignal.observeResize"](signal, [env.reference], () => calls++);
        release = dispose;
      });
      return release;
    };
    const old = attach(first);
    first.notify();
    old();
    attach(second);
    first.notify();
    second.notify();
  })();
  assert.equal(calls, 2);
  assert.equal(first.observations.length, 0);
  assert.equal(second.observations.length, 1);
  close();
  second.notify();
  assert.equal(calls, 2);
  assert.equal(second.observations.length, 0);
});

test("failed setup releases only the new attachment, even when cleanup throws", () => {
  const b = createBrowserHostBindings();
  const setup = new Error("setup failed"), release = new Error("release failed");
  let sibling, failed, calls = 0;
  const close = b["browser.abortSignal.setup"](parent => {
    b["browser.abortSignal.attach"](parent, signal => { sibling = signal; });
    assert.throws(() => b["browser.abortSignal.attach"](parent, signal => {
      failed = signal;
      b["browser.abortSignal.subscribe"](signal, () => () => { calls++; throw release; }, assert.fail);
      throw setup;
    }), error => {
      assert.deepEqual(error.errors, [setup, release]);
      return true;
    });
    assert.equal(failed.aborted, true);
    assert.equal(sibling.aborted, false);
    assert.equal(parent.aborted, false);
  })();
  close();
  assert.equal(sibling.aborted, true);
  assert.equal(calls, 1);
});

test("a failed host call releases an attachment even after its setup returned", () => {
  const b = createBrowserHostBindings();
  const close = b["browser.abortSignal.setup"](parent => {
    const transaction = beginHostCallTransaction();
    let child;
    b["browser.abortSignal.attach"](parent, signal => { child = signal; });
    assert.equal(child.aborted, false);
    abortHostCallTransaction(transaction);
    assert.equal(child.aborted, true);
    assert.equal(parent.aborted, false);
  })();
  close();
});

test("attachment failures reach the caller on replacement and parent cleanup", () => {
  for (const replace of [false, true]) {
    const lifecycle = createHostLifecycle();
    const b = createBrowserHostBindings({ lifecycle });
    const failure = new Error("disconnect failed");
    const env = geometryEnvironment({ failDisconnect: failure });
    let child, release;
    const close = b["browser.abortSignal.setup"](parent => {
      b["browser.abortSignal.attach"](parent, (signal, dispose) => {
        child = signal;
        release = dispose;
        b["browser.abortSignal.observeResize"](signal, [env.reference], () => assert.fail("late observer"));
      });
    })();
    assert.throws(replace ? release : close, e => e === failure);
    assert.equal(child.aborted, true);
    env.notify();
    release();
    close();
    lifecycle.dispose();
    assert.equal(env.calls.filter(([call]) => call === "disconnect").length, 1);
  }
});

test("a partially installed dismissal stack leaves no document listeners", () => {
  const bindings = createBrowserHostBindings();
  const env = geometryEnvironment({ failAdd: "pointerdown" });
  const listener = () => {};
  const setup = bindings["browser.abortSignal.setup"](signal => {
    bindings["browser.event.addDismissLayer"](signal, env.view, listener, listener);
  });
  assert.throws(setup, /pointerdown listener failed/);
  assert.deepEqual(env.listeners, []);
});

test("one signal stops native events, queued continuations, timers and geometry in either cleanup order", async t => {
  const pending = new Set();
  function schedule(run, delay, ...args) {
    assert.deepEqual(args, [], "the signal never becomes a callback argument");
    const token = { run, delay };
    pending.add(token);
    return token;
  }
  function clear(token) {
    assert.equal(pending.delete(token), true, "each live token is canceled once");
  }
  t.mock.method(globalThis, "setTimeout", schedule);
  t.mock.method(globalThis, "setInterval", schedule);
  t.mock.method(globalThis, "clearTimeout", clear);
  t.mock.method(globalThis, "clearInterval", clear);

  for (const providerFirst of [false, true]) {
    const lifecycle = createHostLifecycle();
    const b = createBrowserHostBindings({ lifecycle });
    const env = geometryEnvironment();
    const target = new EventTarget();
    const calls = [];
    const style = {
      getPropertyValue: () => "initial",
      getPropertyPriority: () => "important",
      setProperty: (...args) => calls.push(args),
    };
    let signal, settled, timeout, duringAbort;
    const cleanup = b["browser.abortSignal.setup"](owner => {
      signal = owner;
      b["browser.abortSignal.saveStyle"](owner, style, "position");
      b["browser.abortSignal.observeResize"](owner, [env.reference], () => calls.push("resize"));
      b["browser.eventTarget.addEventListener"](target, "ping", () => calls.push("event"), { signal });
      const then = b["browser.abortSignal.unlessAborted"](owner, () => calls.push("settled"));
      settled = Promise.resolve().then(then);
      const early = b["browser.abortSignal.delay"](owner, () => calls.push("early"), 0);
      b["browser.timer.clearTimeout"](early);
      early.run();
      timeout = b["browser.abortSignal.delay"](owner, () => calls.push("timeout"), 10);
      duringAbort = b["browser.abortSignal.delay"](owner, () => calls.push("aborting"), 15);
      owner.addEventListener("abort", () => {
        env.notify();
        // Deliver a one-shot while the signal is aborted but its cleanups
        // have not yet drained. A fired timeout leaves the platform queue.
        pending.delete(duringAbort);
        duringAbort.run();
      });
    })();
    assert.ok(signal instanceof AbortSignal);
    assert.deepEqual([...pending], [timeout, duringAbort]);
    const interval = b["browser.timer.setInterval"](() => calls.push("interval"), 20);
    target.dispatchEvent(new Event("ping"));
    interval.run();
    env.notify();
    if (providerFirst) lifecycle.dispose();
    cleanup();
    assert.equal(signal.aborted, true);
    if (!providerFirst) {
      assert.deepEqual([...pending], [interval], "an ordinary timer has its own lifetime");
      b["browser.timer.clearInterval"](interval);
    }
    assert.equal(pending.size, 0);
    assert.equal(lifecycle.debugResourceCounts().active, 0);
    assert.equal(env.observations.length, 0);
    target.dispatchEvent(new Event("ping"));
    env.notify();
    interval.run();
    timeout.run();
    await settled;
    assert.deepEqual(calls, ["event", "interval", "resize", ["position", "initial", "important"]]);
    assert.equal(b["browser.abortSignal.delay"](signal, assert.fail, 10), null);
    assert.equal(pending.size, 0);
    lifecycle.dispose();
  }
});

test("an external signal cleans up through synthetic and stopped abort events", () => {
  const bindings = createBrowserHostBindings();
  const { reference, observations } = geometryEnvironment();
  const controller = new AbortController();
  const { signal } = controller;
  signal.addEventListener("abort", event => event.stopImmediatePropagation());
  bindings["browser.abortSignal.observeResize"](signal, [reference], () => {});
  signal.dispatchEvent(new Event("abort"));
  assert.deepEqual(observations, [reference]);
  controller.abort();
  assert.deepEqual(observations, []);
});

test("disposing a provider lifecycle removes external-signal dismiss layers and unblocks underlying layers", () => {
  const doc = new EventTarget();
  let listenerCount = 0;
  const origAdd = doc.addEventListener.bind(doc);
  const origRemove = doc.removeEventListener.bind(doc);
  doc.addEventListener = (...args) => { listenerCount++; return origAdd(...args); };
  doc.removeEventListener = (...args) => { listenerCount--; return origRemove(...args); };

  const liveLifecycle = createHostLifecycle();
  const liveBindings = createBrowserHostBindings({ lifecycle: liveLifecycle });
  const deadLifecycle = createHostLifecycle();
  const deadBindings = createBrowserHostBindings({ lifecycle: deadLifecycle });

  const events = [];
  const liveCtrl = new AbortController();
  const deadCtrl = new AbortController();
  const rmLive = liveBindings["browser.event.addDismissLayer"](
    liveCtrl.signal, doc,
    () => { rmLive(); events.push("live-escape"); },
    () => { rmLive(); events.push("live-outside"); },
  );
  deadBindings["browser.event.addDismissLayer"](
    deadCtrl.signal, doc,
    () => events.push("dead-escape"),
    () => events.push("dead-outside"),
  );
  assert.equal(listenerCount, 3);
  assert.equal(deadLifecycle.debugResourceCounts().active, 1);

  // Disposing the top provider removes its layer even before its external AbortController aborts.
  deadLifecycle.dispose();
  assert.equal(deadCtrl.signal.aborted, false);
  assert.equal(deadLifecycle.debugResourceCounts().active, 0);
  // Registering on the disposed lifecycle with a live external signal must fail closed.
  assert.throws(() => deadBindings["browser.event.addDismissLayer"](
    deadCtrl.signal, doc, () => {}, () => {},
  ), /disposing or disposed/);

  // Escape and pointerdown now reach the underlying live layer immediately.
  doc.dispatchEvent(Object.assign(new Event("keydown"), { key: "Escape" }));
  assert.deepEqual(events, ["live-escape"]);
  assert.equal(listenerCount, 0);
  assert.equal(liveLifecycle.debugResourceCounts().active, 0);

  // Re-test pointerdown unblocking as well.
  const rmLive2 = liveBindings["browser.event.addDismissLayer"](
    liveCtrl.signal, doc, () => {}, () => { rmLive2(); events.push("live-outside-2"); },
  );
  const deadLifecycle2 = createHostLifecycle();
  const deadBindings2 = createBrowserHostBindings({ lifecycle: deadLifecycle2 });
  const deadCtrl2 = new AbortController();
  deadBindings2["browser.event.addDismissLayer"](
    deadCtrl2.signal, doc, () => events.push("dead2-escape"), () => events.push("dead2-outside"),
  );
  deadLifecycle2.dispose();
  doc.dispatchEvent(new Event("pointerdown"));
  assert.deepEqual(events, ["live-escape", "live-outside-2"]);
  assert.equal(listenerCount, 0);

  // Aborting the already-disposed external controllers afterwards is a safe no-op.
  deadCtrl.abort();
  deadCtrl2.abort();
  liveCtrl.abort();
  liveLifecycle.dispose();
});

test("outside dismissal skips removed layers but leaves replacements alone", () => {
  const lifecycle = createHostLifecycle();
  const add = createBrowserHostBindings({ lifecycle })["browser.event.addDismissLayer"];
  const doc = new EventTarget();
  const ctrl = new AbortController();
  const events = [];
  const layer = (name, onDismiss) => {
    const remove = add(ctrl.signal, doc, () => {}, () => {
      remove();
      events.push(name);
      onDismiss?.();
    });
    return remove;
  };

  layer("base");
  const removeMiddle = layer("middle");
  layer("top", removeMiddle);
  doc.dispatchEvent(new Event("pointerdown"));
  assert.deepEqual(events, ["top", "base"]);

  layer("parent");
  const removeChild = layer("child");
  layer("popup", () => { removeChild(); layer("replacement"); });
  doc.dispatchEvent(new Event("focusin"));
  assert.deepEqual(events, ["top", "base", "popup"]);
  doc.dispatchEvent(new Event("focusin"));
  assert.deepEqual(events, ["top", "base", "popup", "replacement", "parent"]);
  ctrl.abort();
  lifecycle.dispose();
});

test("dismiss stack guards synchronous focusin during Escape, across throwing handlers and last-layer replacement", () => {
  const listeners = new Map();
  let listenerCount = 0;
  const doc = {
    addEventListener(type, fn) {
      let set = listeners.get(type);
      if (!set) { set = new Set(); listeners.set(type, set); }
      if (!set.has(fn)) { set.add(fn); listenerCount++; }
    },
    removeEventListener(type, fn) {
      const set = listeners.get(type);
      if (set?.delete(fn)) listenerCount--;
    },
    dispatchEvent(event) {
      for (const fn of [...(listeners.get(event.type) ?? [])]) fn(event);
    },
  };

  const lifecycle = createHostLifecycle();
  const b = createBrowserHostBindings({ lifecycle });
  const ctrl = new AbortController();
  const events = [];

  // 1. Removing the last layer and installing a replacement + firing focusin during Escape
  //    must keep the replacement open on the same escapeDepth > 0 stack, while later focusin closes it.
  let rmReplacement;
  const rmSingle = b["browser.event.addDismissLayer"](
    ctrl.signal, doc,
    () => {
      rmSingle();
      events.push("single-escape");
      rmReplacement = b["browser.event.addDismissLayer"](
        ctrl.signal, doc,
        () => { rmReplacement(); events.push("replacement-escape"); },
        () => { rmReplacement(); events.push("replacement-outside"); },
      );
      doc.dispatchEvent({ type: "focusin" });
    },
    () => { rmSingle(); events.push("single-outside"); },
  );
  doc.dispatchEvent({ type: "keydown", key: "Escape", defaultPrevented: false, isComposing: false, repeat: false });
  assert.deepEqual(events, ["single-escape"]);
  assert.equal(listenerCount, 3);
  doc.dispatchEvent({ type: "focusin" });
  assert.deepEqual(events, ["single-escape", "replacement-outside"]);
  assert.equal(listenerCount, 0);

  // 2. A throwing Escape handler resets escapeDepth and leaves remaining layer dismissible on later focusin.
  const boom = new Error("escape boom");
  const rmThrows = b["browser.event.addDismissLayer"](
    ctrl.signal, doc,
    () => {
      doc.dispatchEvent({ type: "focusin" });
      throw boom;
    },
    () => { rmThrows(); events.push("throws-outside"); },
  );
  assert.throws(
    () => doc.dispatchEvent({ type: "keydown", key: "Escape", defaultPrevented: false, isComposing: false, repeat: false }),
    err => err === boom,
  );
  assert.deepEqual(events, ["single-escape", "replacement-outside"]);
  doc.dispatchEvent({ type: "focusin" });
  assert.deepEqual(events, ["single-escape", "replacement-outside", "throws-outside"]);
  assert.equal(listenerCount, 0);

  // 3. Throwing after popping the last layer still tears down the stack cleanly.
  const rmPopThrow = b["browser.event.addDismissLayer"](
    ctrl.signal, doc,
    () => { rmPopThrow(); throw boom; },
    () => {},
  );
  assert.throws(
    () => doc.dispatchEvent({ type: "keydown", key: "Escape", defaultPrevented: false, isComposing: false, repeat: false }),
    err => err === boom,
  );
  assert.equal(listenerCount, 0);

  // Preserve even a null throw if removing the last listener also fails.
  const removeListener = doc.removeEventListener;
  const teardown = new Error("listener teardown");
  doc.removeEventListener = (type, fn) => {
    removeListener(type, fn);
    if (type === "pointerdown") throw teardown;
  };
  const pop = b["browser.event.addDismissLayer"](
    ctrl.signal, doc, () => { pop(); throw null; }, () => {},
  );
  assert.throws(
    () => doc.dispatchEvent({ type: "keydown", key: "Escape" }),
    error => {
      assertAggregateWithErrors(error, [null, teardown]);
      return true;
    },
  );
  assert.equal(listenerCount, 0);

  ctrl.abort();
  lifecycle.dispose();
});
