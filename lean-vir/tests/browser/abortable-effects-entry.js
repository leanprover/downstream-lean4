/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
import * as React from "react";
import { flushSync } from "react-dom";
import { createRoot } from "react-dom/client";
import { createVirRuntime } from "../../web/src/vir-runtime.js";
import { createBrowserHostBindings, createHostLifecycle } from "../../web/src/vir-host-bindings.js";
import { createBrowserReactHostBindings } from "../../web/src/vir-react-host-bindings.js";
import { createAbortableSetup } from "../../web/src/host/vir-active-host-bindings.js";
import { createBrowserEventHostBindings } from "../../web/src/host/vir-dom-host-bindings.js";

const check = (value, message) => { if (!value) throw new Error(message); };
const deferred = () => {
  let resolve, reject;
  const promise = new Promise((yes, no) => { resolve = yes; reject = no; });
  return { promise, resolve, reject };
};
const guard = createBrowserEventHostBindings()["browser.abortSignal.unlessAborted"];

async function ordering() {
  const lifecycle = createHostLifecycle();
  const prepare = createAbortableSetup(lifecycle);
  const layout = createBrowserReactHostBindings(lifecycle)["react.useBrowserLayoutEffect"];
  const hook = (start, deps) => layout(prepare(start), deps);
  const div = document.createElement("div");
  document.body.append(div);
  const root = createRoot(div);
  const records = [];
  const order = [];
  const never = new Promise(() => {});
  function Child({ value, suspend = false }) {
    hook(signal => {
      const record = { signal, entries: 0 };
      record.callback = guard(signal, () => record.entries++);
      records.push(record);
      signal.addEventListener("abort", () => order.push(`abort:${value}`));
    }, [value]);
    React.useEffect(() => () => {
      const old = records.find(record => !record.checked);
      if (old) {
        old.checked = true;
        const before = old.entries;
        old.callback();
        check(old.signal.aborted && old.entries === before, "passive cleanup must see retired callback");
      }
      order.push(`passive:${value}`);
    }, [value]);
    if (suspend) throw never;
    return React.createElement("span", null, String(value));
  }
  class Snapshot extends React.Component {
    getSnapshotBeforeUpdate() {
      const old = records.at(-1);
      if (old && !old.signal.aborted) {
        const before = old.entries;
        old.callback();
        check(old.entries === before + 1, "before own cleanup is not a retirement barrier");
        order.push("early-commit");
      }
      return null;
    }
    componentDidUpdate() {}
    render() { return this.props.children; }
  }
  const node = (value, suspend = false) => React.createElement(Snapshot, null,
    React.createElement(React.Suspense, { fallback: "waiting" }, React.createElement(Child, { value, suspend })));
  try {
    await React.act(async () => root.render(node(1)));
    const first = records[0];
    await React.act(async () => {
      React.startTransition(() => root.render(node(2, true)));
    });
    check(records.length === 1 && !first.signal.aborted && div.textContent === "1",
      "abandoned render must not acquire or retire committed owner");
    await React.act(async () => root.render(node(3)));
    check(first.signal.aborted && records.length === 2, "replacement aborts old owner");
    check(order.indexOf("abort:1") < order.indexOf("passive:1"), "layout precedes passive cleanup");
    check(order.includes("early-commit"), "early commit reentry exercised");
    const dependencies = [];
    function Dependencies({ deps }) {
      hook(signal => dependencies.push(signal), deps);
      return null;
    }
    const commitDeps = async (deps, key = "fixed") => React.act(async () =>
      root.render(React.createElement(Dependencies, { deps, key })));
    await commitDeps([NaN, +0]);
    await commitDeps([NaN, +0]);
    check(dependencies.length === 1, "Object.is preserves NaN dependencies");
    await commitDeps([NaN, -0]);
    check(dependencies.length === 2 && dependencies[0].aborted, "Object.is distinguishes signed zero");
    await commitDeps([], "empty");
    await commitDeps([], "empty");
    check(dependencies.length === 3, "empty arrays retain a single owner");
    await commitDeps(undefined, "omitted");
    await commitDeps(undefined, "omitted");
    check(dependencies.length === 5 && dependencies[3].aborted, "undefined reruns committed setup");
    await React.act(async () => root.unmount());
    check(records.every(record => record.signal.aborted), "unmount aborts all owners");
    return { setups: records.length, dependencySetups: dependencies.length, order };
  } finally { lifecycle.dispose(); div.remove(); }
}

async function leanProfile(wasm, pkg, terminal) {
  const requests = [];
  const guards = [];
  const cleanups = [];
  const errors = [];
  const delayed = [];
  const setupFailure = new Error("native request setup failed");
  let failSetup = false;
  let holdUpdaters = false;
  let leanEntries = 0;
  let terminalPromise;
  let lastSetup;
  let hostLifecycle;
  let runtime;
  const session = { call(method, params, options) {
    const pending = deferred();
    const request = { ...pending, method, params, signal: options.abortSignal, session: this };
    requests.push(request);
    if (failSetup) throw setupFailure;
    return pending.promise;
  } };
  const makeBindings = () => {
    const lifecycle = createHostLifecycle();
    hostLifecycle = lifecycle;
    const bindings = createBrowserHostBindings({
      lifecycle,
      infoviewUseClientNotificationEffect: () => {},
      reactHostBindings: () => {
        const bindings = createBrowserReactHostBindings(lifecycle);
        return {
          ...bindings,
          "react.useEffect": (setup, deps) => React.useEffect(() => {
            lastSetup = setup;
            const cleanup = setup();
            if (cleanup) cleanups.push(cleanup);
            return cleanup;
          }, deps),
          "react.useState": initial => {
            const [value, set] = React.useState(initial);
            return [value, action => {
              if (holdUpdaters && typeof action === "function") delayed.push(() => set(action));
              else set(action);
            }];
          },
        };
      },
    });
    const then = bindings["js.promise.thenVoidWithRejection"];
    bindings["js.promise.thenVoidWithRejection"] = (...args) => {
      terminalPromise = then(...args);
      return terminalPromise;
    };
    const unlessAborted = bindings["browser.abortSignal.unlessAborted"];
    bindings["browser.abortSignal.unlessAborted"] = (signal, callback) => {
      const wrapped = unlessAborted(signal, callback);
      guards.push({ signal, wrapped, callback });
      return wrapped;
    };
    return bindings;
  };
  const shared = terminal === "shared" || terminal === "sharedFatal";
  runtime = await createVirRuntime({
    wasmBytes: wasm, irPackageSet: [pkg],
    defaultHostBindings: shared ? makeBindings() : makeBindings,
  });
  const callClosure = runtime.callClosure;
  runtime.callClosure = function (...args) {
    leanEntries++;
    return callClosure.apply(this, args);
  };
  const div = document.createElement("div");
  document.body.append(div);
  const root = createRoot(div, { onUncaughtError: error => errors.push(error) });
  const component = runtime.call("RpcReferenceWidget.View");
  const query = label => ({ label });
  const render = input => {
    const view = runtime.call("RpcReferenceWidget.render", component,
      { session, query: input, uri: "file:///effect.lean" });
    // Isolate one thrown setup for the error identity check. All other
    // scenarios keep the Strict Mode boundary across every update.
    return terminal === "setup" ? view : React.createElement(React.StrictMode, null, view);
  };
  const replace = async input => React.act(async () => root.render(render(input)));
  const settle = async (request, value, reject = false) => React.act(async () => {
    request[reject ? "reject" : "resolve"](value);
    await Promise.resolve();
  });
  const sameEntries = action => {
    const before = leanEntries;
    action();
    check(leanEntries === before, "retired native guard must cause zero Lean callback entries");
  };
  try {
    if (terminal === "setup") {
      failSetup = true;
      let rejected;
      try { await replace(query("setup-failure")); } catch (error) { rejected = error; }
      check(rejected === setupFailure || errors.includes(setupFailure), "setup preserves exact active error");
      check(requests.at(-1).signal.aborted && hostLifecycle.debugResourceCounts().active === 0,
        "real Lean setup failure after starting work aborts and unregisters");
      check(runtime.failure === null, "effectful setup rejection is not fatal recovery");
      failSetup = false;
      await replace(query("after-failed-setup"));
      await settle(requests.at(-1), { message: "recovered", ref: {} });
      check(div.textContent.includes("recovered / local 0"), "valid setup after recoverable failure works");
      return { setupFailure: true, requests: requests.length };
    }
    const initialQuery = query("strict");
    await replace(initialQuery);
    check(requests.length === 2 && requests[0].signal.aborted && !requests[1].signal.aborted,
      "real Lean StrictMode setup must get distinct native owners");
    check(requests[1].params === initialQuery && requests[1].session === session,
      "native request and session identity must be preserved");
    const reply = { message: "first", ref: {} };
    await settle(requests[1], reply);
    check(div.textContent.includes("first / local 0"), "Lean independently renders received reply");
    check(runtime.call("RpcReferenceWidget.reference", reply) === reply.ref, "nested native reference identity");
    const beforeLate = leanEntries;
    await settle(requests[0], { message: "obsolete", ref: {} });
    check(leanEntries === beforeLate && !div.textContent.includes("obsolete"), "retired fulfillment never enters Lean");

    await replace(query("old"));
    const old = requests.at(-1);
    await replace(query("new"));
    const live = requests.at(-1);
    const beforeReject = leanEntries;
    await settle(old, new Error("late failure"), true);
    check(leanEntries === beforeReject, "retired rejection never enters Lean");
    await settle(live, { message: "new", ref: {} });
    check(div.textContent.includes("new / local 0"), "replacement publishes normally");

    await replace(query("reentry"));
    const reentrant = requests.at(-1);
    let didReenter = false;
    const replacingReply = { ref: {}, get message() {
      if (!didReenter) {
        didReenter = true;
        flushSync(() => root.render(render(query("after-reentry"))));
      }
      return "must-not-publish";
    } };
    await settle(reentrant, replacingReply);
    check(didReenter && reentrant.signal.aborted && !div.textContent.includes("must-not-publish"),
      "Lean handler rechecks after foreign reentry");

    // Modeled scheduling hold; the updater itself executes in real Lean/React.
    holdUpdaters = true;
    await settle(requests.at(-1), { message: "delayed-old", ref: {} });
    check(delayed.length > 0, "captured a deferred real Lean state updater");
    holdUpdaters = false;
    await replace(query("after-delay"));
    await React.act(async () => delayed.splice(0).forEach(run => run()));
    check(!div.textContent.includes("delayed-old"), "queued update ignores a different request identity");

    // Exercise the exact active callback's thrown host error, not cancellation.
    const activeSignal = requests.at(-1).signal;
    const activeGuard = guards.find(record => record.signal === activeSignal).wrapped;
    const original = new Error("reply validation getter failed");
    let thrown;
    try { activeGuard({ get message() { throw original; } }); } catch (error) { thrown = error; }
    check(thrown === original && !activeSignal.aborted, "active callback error identity remains out of band");

    if (terminal === "fatal" || terminal === "sharedFatal") {
      // Queue guarded reactions before the trap. The signal is still active
      // when they run because failure cleanup is also a microtask.
      const [success, , failure] = guards.filter(record => record.signal === activeSignal);
      const composed = AbortSignal.any([activeSignal, new AbortController().signal]);
      const onSuccess = guard(composed, success.callback);
      const onFailure = guard(composed, failure.callback);
      // Reject the tutorial's first chain and let the rejection propagate
      // one step so its final reaction is already queued when the trap hits.
      requests.at(-1).reject(new Error("late tutorial rejection"));
      await Promise.resolve();
      const observed = Promise.allSettled([
        terminalPromise,
        Promise.resolve({ message: "late" }).then(onSuccess, onFailure),
        Promise.reject(new Error("late rejection")).then(onSuccess, onFailure),
      ]);
      const beforeTrap = leanEntries;
      // Actual out-of-bounds Wasm access through the production quarantine,
      // not a thrown JS RuntimeError or a guest-panic reproduction.
      try { runtime.exports.vir_obj_nat(0xfffffff0, 32); } catch (error) {
        check(error instanceof WebAssembly.RuntimeError, "actual Wasm trap");
      }
      check(runtime.failure instanceof WebAssembly.RuntimeError, "runtime quarantined after real trap");
      check(terminalPromise instanceof Promise, "observed tutorial terminal Promise");
      check(!activeSignal.aborted, "fatal listener must remain asynchronous");
      const outcomes = await observed;
      check(leanEntries === beforeTrap, "pre-notification settlement attempted Lean entry");
      check(outcomes.every(o => o.status === "fulfilled" && o.value === undefined),
        "a guarded settlement after a trap must fulfill the terminal Promise");
      check(composed.aborted === !shared, "only owned fatal cleanup retires composed signals");
      const afterFailure = await Promise.allSettled([
        Promise.resolve(0).then(onSuccess), Promise.reject(0).catch(onFailure),
      ]);
      check(afterFailure.every(o => o.status === "fulfilled" && o.value === undefined)
        && leanEntries === beforeTrap, "post-trap settlement attempted Lean entry");
    } else runtime.dispose();
    check(activeSignal.aborted === !shared, "only owned bindings abort on runtime shutdown");
    sameEntries(() => {
      check(lastSetup() === undefined, "retired setup cannot enter Lean on replay");
      for (const record of guards) record.wrapped(undefined);
      for (const cleanup of cleanups) { cleanup(); cleanup(); }
    });
    await React.act(async () => root.unmount());
    check(activeSignal.aborted && errors.length === 0, "native cleanup survives runtime shutdown");
    runtime.dispose();
    return { terminal, requests: requests.length, guardedCallbacks: guards.length, leanEntries };
  } finally {
    // This cleanup remains native even when entering Lean is impossible.
    await React.act(async () => root.unmount());
    runtime.dispose();
    if (shared) hostLifecycle.dispose();
    div.remove();
  }
}

// A failed host call may have synchronously committed an independent tree.
// Its transaction must never own the other runtime's request.
async function isolatedCommit(wasmBytes, pkg, host) {
  const div = document.createElement("div");
  document.body.append(div);
  const root = createRoot(div);
  const requests = [];
  const session = { call(_method, _params, options) {
    const pending = deferred();
    requests.push({ ...pending, signal: options.abortSignal });
    return pending.promise;
  } };
  const widget = await createVirRuntime({
    wasmBytes, irPackageSet: [pkg],
    defaultHostBindings: () => createBrowserHostBindings({
      infoviewUseClientNotificationEffect: () => {},
      reactHostBindings: createBrowserReactHostBindings,
    }),
  });
  let parent;
  try {
    const component = widget.call("RpcReferenceWidget.View");
    const input = { session, query: {}, uri: "file:///isolated.lean" };
    const never = new Promise(() => {});
    function Sibling({ hide }) {
      if (hide) throw never;
      return null;
    }
    const render = (hide = false) => flushSync(() => root.render(
      React.createElement(React.Suspense, { fallback: "waiting" },
        widget.call("RpcReferenceWidget.render", component, input),
        React.createElement(Sibling, { hide }))));

    const marker = new Error("unrelated host failure");
    parent = await createVirRuntime({
      wasmBytes, irPackageSet: [host],
      hostBindings: {
        "test.callNatCallback": () => {
          render();
          check(requests.length === 1, "independent setup committed inside host call");
          throw marker;
        },
        "test.recordNat": () => {},
      },
    });
    let caught;
    await React.act(async () => {
      try { parent.call("HostInterop.callbackRoundTrip", 3); } catch (error) { caught = error; }
    });
    check(caught === marker && !requests[0].signal.aborted, "unrelated failure must leave request live");
    await React.act(async () => render(true));
    check(div.textContent.includes("waiting") && !requests[0].signal.aborted,
      "Suspense hides the tree without restarting its passive RPC");
    await React.act(async () => {
      requests[0].resolve({ message: "loaded", ref: {} });
    });
    check(div.textContent.includes("waiting"), "reply settled while hidden");
    await React.act(async () => render());
    check(!div.textContent.includes("waiting") && requests.length === 1 &&
      div.textContent.includes("loaded / local 0"),
      "independent widget must reveal the response without a second request");
    return { requests: requests.length };
  } finally {
    await React.act(async () => root.unmount());
    widget.dispose();
    parent?.dispose();
    div.remove();
  }
}

export async function runAbortableEffects(wasm, pkg, host) {
  globalThis.IS_REACT_ACT_ENVIRONMENT = true;
  return {
    ordering: await ordering(),
    isolatedCommit: await isolatedCommit(wasm, pkg, host),
    disposed: await leanProfile(wasm, pkg, "disposed"),
    shared: await leanProfile(wasm, pkg, "shared"),
    fatal: await leanProfile(wasm, pkg, "fatal"),
    sharedFatal: await leanProfile(wasm, pkg, "sharedFatal"),
    setupFailure: await leanProfile(wasm, pkg, "setup"),
  };
}
