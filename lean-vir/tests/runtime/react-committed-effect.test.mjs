/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
import assert from "node:assert/strict";
import test from "node:test";
import * as React from "react";
import { renderToString } from "react-dom/server";

import {
  createHostLifecycle,
  HostLifecycle,
  resourcesFor,
} from "../../web/src/host/vir-active-host-bindings.js";
import { createBrowserEventHostBindings } from "../../web/src/host/vir-dom-host-bindings.js";
import { VIR_CALLBACK_RETIRED } from "../../web/src/host-boundary.js";
import { createCommittedEffectHostBindings } from "../../web/src/react/vir-committed-effect.js";

const unlessAborted = createBrowserEventHostBindings()["browser.abortSignal.unlessAborted"];

function createHookDriver() {
  const slots = [];
  let cursor = 0;
  let pendingInsertion = [];
  let pendingPassive = [];
  let mountedInsertion = new Map();
  let mountedPassive = new Map();

  function sameDeps(prev, next) {
    if (prev === undefined || next === undefined) return false;
    if (prev.length !== next.length) {
      throw new Error(`hook dependency array length changed (${prev.length} -> ${next.length})`);
    }
    for (let i = 0; i < prev.length; i++) {
      if (!Object.is(prev[i], next[i])) return false;
    }
    return true;
  }

  function scheduleEffect(mounted, pending, setup, deps) {
    const i = cursor++;
    const previous = mounted.get(i);
    if (previous && sameDeps(previous.deps, deps)) return;
    pending.push(() => {
      previous?.cleanup?.();
      const cleanup = setup();
      mounted.set(i, { deps, setup, cleanup });
    });
  }

  const react = {
    useRef(initial) {
      const i = cursor++;
      if (i === slots.length) slots.push({ current: initial });
      return slots[i];
    },
    useMemo(calc, deps) {
      const i = cursor++;
      if (i < slots.length && sameDeps(slots[i].deps, deps)) return slots[i].value;
      const value = calc();
      slots[i] = { deps, value };
      return value;
    },
    useInsertionEffect(setup, deps) {
      scheduleEffect(mountedInsertion, pendingInsertion, setup, deps);
    },
    useEffect(setup, deps) {
      scheduleEffect(mountedPassive, pendingPassive, setup, deps);
    },
  };

  return {
    react,
    render(fn) {
      cursor = 0;
      pendingInsertion = [];
      pendingPassive = [];
      return fn();
    },
    commitInsertion() {
      for (const run of pendingInsertion.splice(0)) run();
    },
    commitPassive() {
      for (const run of pendingPassive.splice(0)) run();
    },
    commitAll() {
      this.commitInsertion();
      this.commitPassive();
    },
    strictReplay() {
      // Simulate React 19 StrictMode unmount/remount of passive and insertion effects.
      for (const entry of mountedPassive.values()) {
        entry.cleanup?.();
        entry.cleanup = undefined;
      }
      for (const entry of mountedInsertion.values()) {
        entry.cleanup?.();
        entry.cleanup = undefined;
      }
      for (const entry of mountedInsertion.values()) {
        entry.cleanup = entry.setup();
      }
      for (const entry of mountedPassive.values()) {
        entry.cleanup = entry.setup();
      }
    },
    unmountInsertion() {
      for (const entry of mountedInsertion.values()) {
        entry.cleanup?.();
        entry.cleanup = undefined;
      }
    },
    unmountPassive() {
      for (const entry of mountedPassive.values()) {
        entry.cleanup?.();
        entry.cleanup = undefined;
      }
    },
  };
}

function retireable(fn) {
  let retired = false;
  Object.defineProperty(fn, VIR_CALLBACK_RETIRED, { get: () => retired });
  fn.retire = () => { retired = true; };
  return fn;
}

test("SSR renderToString runs no effects and acquires no lifecycle resources", () => {
  const lifecycle = createHostLifecycle();
  const bindings = createCommittedEffectHostBindings(lifecycle, React);
  let setups = 0;
  function Component() {
    bindings["react.useCommittedEffect"](() => { setups++; }, [], undefined, undefined);
    return React.createElement("span", null, "ssr-ok");
  }
  const html = renderToString(React.createElement(Component));
  assert.equal(html, "<span>ssr-ok</span>");
  assert.equal(setups, 0);
  assert.equal(lifecycle.debugResourceCounts().active, 0);
  lifecycle.dispose();
});

test("replacement/unmount retires identity in insertion phase before new layout effects, even with identical selection", () => {
  const driver = createHookDriver();
  const lifecycle = createHostLifecycle();
  const bindings = createCommittedEffectHostBindings(lifecycle, driver.react);
  const isCurrentCall = bindings["react.useCommittedEffectIsCurrent"];

  const selection = { id: "same-selection" };
  const external = new AbortController();
  let capturedSignal = null;
  let capturedPredicate = null;

  driver.render(() => {
    bindings["react.useCommittedEffect"](
      (sig, pred) => {
        capturedSignal = sig;
        capturedPredicate = pred;
      },
      [selection],
      external.signal,
      undefined,
    );
  });
  driver.commitAll();
  assert.equal(isCurrentCall(capturedPredicate), true);
  assert.equal(capturedSignal.aborted, false);

  // Replacement/unmount: insertion cleanup runs BEFORE any replacement layout effect
  // and BEFORE passive cleanup aborts the signal.
  driver.unmountInsertion();
  assert.equal(
    isCurrentCall(capturedPredicate),
    false,
    "insertion cleanup must retire isCurrent before replacement layout effects run",
  );
  assert.equal(capturedSignal.aborted, false, "abort stays passive, not during insertion");

  driver.unmountPassive();
  assert.equal(capturedSignal.aborted, true);
  assert.equal(isCurrentCall(capturedPredicate), false);
  assert.equal(lifecycle.debugResourceCounts().active, 0);
  lifecycle.dispose();
});

test("StrictMode replay never makes an earlier setup current again", () => {
  const driver = createHookDriver();
  const lifecycle = createHostLifecycle();
  const bindings = createCommittedEffectHostBindings(lifecycle, driver.react);
  const isCurrentCall = bindings["react.useCommittedEffectIsCurrent"];

  const attempts = [];
  const selection = { id: "v1" };
  driver.render(() => {
    bindings["react.useCommittedEffect"](
      (signal, predicate) => {
        attempts.push({ signal, predicate });
      },
      [selection],
      undefined,
      undefined,
    );
  });
  driver.commitAll();
  assert.equal(attempts.length, 1);
  assert.equal(isCurrentCall(attempts[0].predicate), true);

  driver.strictReplay();
  assert.equal(attempts.length, 2);
  assert.equal(attempts[0].signal.aborted, true);
  assert.equal(
    isCurrentCall(attempts[0].predicate),
    false,
    "earlier setup from StrictMode mount #1 must stay retired forever",
  );
  assert.equal(attempts[1].signal.aborted, false);
  assert.equal(isCurrentCall(attempts[1].predicate), true);

  driver.unmountInsertion();
  driver.unmountPassive();
  assert.equal(isCurrentCall(attempts[1].predicate), false);
  assert.equal(lifecycle.debugResourceCounts().active, 0);
  lifecycle.dispose();
});

test("external signal pre-abort skips setup, mid-flight abort disposes resourcesFor immediately, and toggling signal keeps deps length fixed", () => {
  const driver = createHookDriver();
  const lifecycle = createHostLifecycle();
  const bindings = createCommittedEffectHostBindings(lifecycle, driver.react);
  const isCurrentCall = bindings["react.useCommittedEffectIsCurrent"];

  const abortedExternal = new AbortController();
  abortedExternal.abort("already-dead");
  let setups = 0;

  driver.render(() => {
    bindings["react.useCommittedEffect"](
      () => { setups++; },
      ["k1"],
      abortedExternal.signal,
      undefined,
    );
  });
  driver.commitAll();
  assert.equal(setups, 0, "pre-aborted external signal skips setup");
  assert.equal(lifecycle.debugResourceCounts().active, 0);

  // Switch from AbortSignal -> undefined -> fresh AbortSignal without changing hook deps length.
  let active = null;
  driver.render(() => {
    bindings["react.useCommittedEffect"](
      (signal, predicate) => { setups++; active = { signal, predicate }; },
      ["k1"],
      undefined,
      undefined,
    );
  });
  driver.commitAll();
  assert.equal(setups, 1);
  assert.equal(isCurrentCall(active.predicate), true);

  const liveExternal = new AbortController();
  const disposed = [];
  driver.render(() => {
    bindings["react.useCommittedEffect"](
      (signal, predicate) => {
        setups++;
        active = { signal, predicate };
        resourcesFor(signal).defer(() => disposed.push("resource"));
      },
      ["k1"],
      liveExternal.signal,
      undefined,
    );
  });
  driver.commitAll();
  assert.equal(setups, 2);
  assert.equal(isCurrentCall(active.predicate), true);
  assert.equal(lifecycle.debugResourceCounts().active, 1);

  // Aborting externalSignal while mounted must immediately dispose resourcesFor(signal)
  // and remove the lifecycle disposable without waiting for unmount or deps change.
  liveExternal.abort("stop-now");
  assert.equal(active.signal.aborted, true);
  assert.equal(isCurrentCall(active.predicate), false);
  assert.deepEqual(disposed, ["resource"]);
  assert.equal(lifecycle.debugResourceCounts().active, 0);

  driver.unmountInsertion();
  driver.unmountPassive();
  assert.equal(lifecycle.debugResourceCounts().active, 0);
  lifecycle.dispose();
});

test("external signal aborting synchronously inside setup without throwing cleans up immediately", () => {
  const driver = createHookDriver();
  const lifecycle = createHostLifecycle();
  const bindings = createCommittedEffectHostBindings(lifecycle, driver.react);

  const ext = new AbortController();
  const disposed = [];
  let capturedPredicate = null;
  driver.render(() => {
    bindings["react.useCommittedEffect"](
      (signal, predicate) => {
        capturedPredicate = predicate;
        resourcesFor(signal).defer(() => disposed.push("sync-abort"));
        ext.abort("cancelled-sync");
      },
      ["sync"],
      ext.signal,
      undefined,
    );
  });
  driver.commitAll();
  assert.deepEqual(disposed, ["sync-abort"]);
  assert.equal(bindings["react.useCommittedEffectIsCurrent"](capturedPredicate), false);
  assert.equal(lifecycle.debugResourceCounts().active, 0);
  lifecycle.dispose();
});

test("pre-aborted lifecycle.signal skips setup cleanly", () => {
  const driver = createHookDriver();
  const parent = new AbortController();
  parent.abort("parent-dead");
  const lifecycle = new HostLifecycle(parent.signal);
  const bindings = createCommittedEffectHostBindings(lifecycle, driver.react);

  let setups = 0;
  driver.render(() => {
    bindings["react.useCommittedEffect"](() => { setups++; }, ["k"], undefined, undefined);
  });
  driver.commitAll();
  assert.equal(setups, 0);
  assert.equal(lifecycle.debugResourceCounts().active, 0);
});

test("deps === undefined re-runs every commit, while unchanged deps keep current attempt with fresh setup closure", () => {
  const driver = createHookDriver();
  const lifecycle = createHostLifecycle();
  const bindings = createCommittedEffectHostBindings(lifecycle, driver.react);
  const isCurrentCall = bindings["react.useCommittedEffectIsCurrent"];

  // deps === undefined -> runs on every render/commit, retiring prior attempt.
  const runs = [];
  driver.render(() => {
    bindings["react.useCommittedEffect"](
      (signal, pred) => runs.push({ signal, pred }),
      undefined,
      undefined,
      undefined,
    );
  });
  driver.commitAll();
  assert.equal(runs.length, 1);
  assert.equal(isCurrentCall(runs[0].pred), true);

  driver.render(() => {
    bindings["react.useCommittedEffect"](
      (signal, pred) => runs.push({ signal, pred }),
      undefined,
      undefined,
      undefined,
    );
  });
  driver.commitAll();
  assert.equal(runs.length, 2);
  assert.equal(runs[0].signal.aborted, true);
  assert.equal(isCurrentCall(runs[0].pred), false);
  assert.equal(isCurrentCall(runs[1].pred), true);

  // Unchanged deps with a brand new setup closure keeps attempt #1 alive without re-running.
  const driver2 = createHookDriver();
  const bindings2 = createCommittedEffectHostBindings(lifecycle, driver2.react);
  let captured = null;
  let count = 0;
  driver2.render(() => {
    bindings2["react.useCommittedEffect"](
      (signal, pred) => { count++; captured = { signal, pred }; },
      ["stable"],
      undefined,
      undefined,
    );
  });
  driver2.commitAll();
  assert.equal(count, 1);

  driver2.render(() => {
    bindings2["react.useCommittedEffect"](
      () => { count++; },
      ["stable"],
      undefined,
      undefined,
    );
  });
  driver2.commitAll();
  assert.equal(count, 1);
  assert.equal(bindings2["react.useCommittedEffectIsCurrent"](captured.pred), true);

  driver.unmountInsertion();
  driver.unmountPassive();
  driver2.unmountInsertion();
  driver2.unmountPassive();
  lifecycle.dispose();
});

test("both promise branches are guarded before Lean entry via per-setup signal", async () => {
  const driver = createHookDriver();
  const lifecycle = createHostLifecycle();
  const bindings = createCommittedEffectHostBindings(lifecycle, driver.react);

  const okGate = Promise.withResolvers();
  const errGate = Promise.withResolvers();
  let enteredOk = 0;
  let enteredErr = 0;

  driver.render(() => {
    bindings["react.useCommittedEffect"](
      (signal) => {
        const onOk = unlessAborted(signal, () => { enteredOk++; });
        const onErr = unlessAborted(signal, () => { enteredErr++; });
        okGate.promise.then(onOk, onErr);
        errGate.promise.then(onOk, onErr);
      },
      ["req"],
      undefined,
      undefined,
    );
  });
  driver.commitAll();

  driver.unmountInsertion();
  driver.unmountPassive();

  okGate.resolve("late-ok");
  errGate.reject(new Error("late-err"));
  await Promise.allSettled([okGate.promise, errGate.promise]);
  await new Promise(resolve => setTimeout(resolve, 0));

  assert.equal(enteredOk, 0, "fulfilled branch skipped before Lean entry after abort");
  assert.equal(enteredErr, 0, "rejected branch skipped before Lean entry after abort");
  lifecycle.dispose();
});

test("ordinary synchronous setup throws reach onSetupError only while current; cleanup errors and fatal retirement propagate", () => {
  const driver = createHookDriver();
  const lifecycle = createHostLifecycle();
  const bindings = createCommittedEffectHostBindings(lifecycle, driver.react);

  // 1. Ordinary throw while current: partial resources released, onSetupError called with exact error.
  const ordinary = new Error("ordinary-setup-failure");
  const reported = [];
  let partialReleased = 0;
  const setup1 = retireable((signal) => {
    resourcesFor(signal).defer(() => { partialReleased++; });
    throw ordinary;
  });
  const onErr1 = retireable((err) => reported.push(err));
  driver.render(() => {
    bindings["react.useCommittedEffect"](setup1, ["c1"], undefined, onErr1);
  });
  driver.commitAll();
  assert.equal(partialReleased, 1, "partial resources released before reporting setup error");
  assert.deepEqual(reported, [ordinary]);
  assert.equal(lifecycle.debugResourceCounts().active, 0);

  // 2. Ordinary throw after external signal aborts inside setup: not current -> onSetupError NOT called.
  const ext = new AbortController();
  const reported2 = [];
  driver.render(() => {
    bindings["react.useCommittedEffect"](
      () => {
        ext.abort("cancelled-during-setup");
        throw new Error("superseded-error");
      },
      ["c2"],
      ext.signal,
      (err) => reported2.push(err),
    );
  });
  driver.commitAll();
  assert.deepEqual(reported2, [], "stale setup error must not call onSetupError");

  // 3. Cleanup aborting externalSignal during setup failure suppresses onSetupError.
  const ext3 = new AbortController();
  const reported3 = [];
  driver.render(() => {
    bindings["react.useCommittedEffect"](
      (signal) => {
        resourcesFor(signal).defer(() => ext3.abort("aborted-in-cleanup"));
        throw new Error("boom-before-cleanup-abort");
      },
      ["c2b"],
      ext3.signal,
      (err) => reported3.push(err),
    );
  });
  driver.commitAll();
  assert.deepEqual(reported3, [], "post-cleanup recheck must skip onSetupError");

  // 4. Cleanup error + onSetupError throw produces AggregateError preserving both.
  const cleanupErr = new Error("cleanup-boom");
  const handlerErr = new Error("handler-boom");
  driver.render(() => {
    bindings["react.useCommittedEffect"](
      (signal) => {
        resourcesFor(signal).defer(() => { throw cleanupErr; });
        throw new Error("setup-boom");
      },
      ["c2c"],
      undefined,
      () => { throw handlerErr; },
    );
  });
  driver.commitInsertion();
  assert.throws(
    () => driver.commitPassive(),
    (err) =>
      err instanceof AggregateError &&
      err.errors[0] === handlerErr &&
      err.errors[1] === cleanupErr,
  );

  // 5. Ordinary throw without onSetupError rethrows exact error.
  const uncaught = new Error("no-handler");
  driver.render(() => {
    bindings["react.useCommittedEffect"](() => { throw uncaught; }, ["c3"], undefined, undefined);
  });
  driver.commitInsertion();
  assert.throws(() => driver.commitPassive(), (err) => err === uncaught);

  // 6. Fatal runtime retirement during setup NEVER calls onSetupError and propagates the error.
  const fatal = new WebAssembly.RuntimeError("wasm trap");
  const fatalReported = [];
  const fatalSetup = retireable(() => {
    fatalSetup.retire();
    throw fatal;
  });
  const fatalOnErr = retireable((err) => fatalReported.push(err));
  driver.render(() => {
    bindings["react.useCommittedEffect"](fatalSetup, ["c4"], undefined, fatalOnErr);
  });
  driver.commitInsertion();
  assert.throws(() => driver.commitPassive(), (err) => err === fatal);
  assert.deepEqual(fatalReported, [], "fatal runtime retirement must never be turned into a recoverable error");

  // 7. Passive cleanup after runtime disposal stays safe and idempotent.
  const liveSetup = retireable(() => {});
  driver.render(() => {
    bindings["react.useCommittedEffect"](liveSetup, ["c5"], undefined, undefined);
  });
  driver.commitAll();
  lifecycle.dispose();
  assert.doesNotThrow(() => {
    driver.unmountInsertion();
    driver.unmountPassive();
  });
});
