/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { callbackRetired, hostContext, registerHostCallRollback } from "../host-boundary.js";
import {
  collectCleanupError,
  throwCollectedErrors,
  throwWithCleanup,
} from "../runtime/cleanup.js";

// A signal is the public cancellation token. Each setup owns a child of
// the provider. Only resources without native signal support need this map.
export function resourcesFor(signal) {
  signal.throwIfAborted();
  const { signalResources } = hostContext();
  const existing = signalResources.get(signal);
  if (existing) {
    existing.requireActive();
    return existing;
  }
  const group = new HostLifecycle(signal);
  if (existing === undefined) {
    // An external controller or AbortSignal.any owns its own cancellation.
    // A private dependent signal ignores synthetic events and stopped listeners.
    AbortSignal.any([signal]).addEventListener("abort", () => group.dispose(), { once: true });
  }
  signalResources.set(signal, group);
  return group;
}

// Block new acquisitions and guarded deliveries in a React commit phase
// that cannot run user code. The owner must still abort and drain the group.
export function retireSignal(signal) {
  const groups = hostContext().signalResources;
  const group = groups.get(signal) ?? new HostLifecycle(signal);
  if (group.phase === "active") group.phase = "retiring";
  groups.set(signal, group);
}

// Even a guard created in replacement layout must be inert before abort.
export function signalRetired(signal) {
  return signal.aborted || hostContext().signalResources.get(signal)?.phase === "retiring";
}

export class HostLifecycle {
  constructor(signal) {
    this.signal = signal;
    this.phase = "active";
    this.activeCleanups = new Map();
  }

  addDisposable(value, cleanup) {
    if (typeof cleanup !== "function") {
      throw new Error("active host cleanup must be a function");
    }
    try {
      this.requireActive();
    } catch (error) {
      const errors = [error];
      collectCleanupError(errors, cleanup);
      throwCollectedErrors(
        errors,
        "active host value registration failed during rollback",
      );
    }
    this.activeCleanups.set(value, cleanup);
    return undefined;
  }

  removeDisposable(value) {
    this.activeCleanups.delete(value);
    return undefined;
  }

  guard(callback) {
    this.requireActive();
    const dispatch = (...args) => {
      if (!callback || this.phase !== "active" || this.signal?.aborted) return;
      // Reading retirement metadata on a callable proxy may trigger disposal.
      if (!callbackRetired(callback) && callback && this.phase === "active" && !this.signal?.aborted)
        return callback(...args);
    };
    // A failed platform removal or a queued delivery may retain dispatch.
    // A single host call can also roll back while the group stays active.
    dispatch.detach = () => { callback = null; };
    return dispatch;
  }

  // Register rollback with the acquiring call, never the ambient call that
  // happened to run a React effect. A transfer can disarm restoration.
  defer(release) {
    const forget = () => {
      release = null;
      this.removeDisposable(cleanup);
    };
    const cleanup = () => {
      const run = release;
      forget();
      run?.();
    };
    this.addDisposable(cleanup, cleanup);
    registerHostCallRollback(cleanup);
    return forget;
  }

  // Debug-only lifecycle visibility for runtime tests; not a stable host API.
  debugResourceCounts() {
    return {
      active: this.activeCleanups.size,
    };
  }

  dispose() {
    if (this.phase === "disposed" || this.phase === "disposing")
      return undefined;
    this.phase = "disposing";
    const errors = [];
    try {
      const cleanups = Array.from(this.activeCleanups.values());
      for (const cleanup of this.signal ? cleanups.reverse() : cleanups) {
        collectCleanupError(errors, cleanup);
      }
      this.activeCleanups.clear();
    } finally {
      this.phase = "disposed";
    }
    throwCollectedErrors(errors, "host lifecycle disposal failed");
    return undefined;
  }

  requireActive() {
    this.signal?.throwIfAborted();
    if (this.phase !== "active") {
      throw new Error(
        "host lifecycle cannot register active resources while disposing or disposed",
      );
    }
  }
}

export function createHostLifecycle() {
  return new HostLifecycle();
}

// Effects and replaceable attachments use the same acquisition. A child's
// native signal follows its parent immediately. Its manual releases run on
// the owner's call stack so failures reach the caller of cleanup.
function runSetup(lifecycle, setup) {
  lifecycle.requireActive();
  let controller = new AbortController();
  const signal = lifecycle.signal
    ? AbortSignal.any([lifecycle.signal, controller.signal])
    : controller.signal;
  // Null marks an owned signal. Allocate a cleanup list only on first use.
  const { signalResources } = hostContext();
  signalResources.set(signal, null);
  const cleanup = () => {
    if (!controller) return;
    const current = controller;
    controller = null;
    const errors = [];
    collectCleanupError(errors, () => lifecycle.removeDisposable(cleanup));
    collectCleanupError(errors, () => current.abort());
    collectCleanupError(errors, () => signalResources.get(signal)?.dispose());
    throwCollectedErrors(errors, "effect cleanup failed");
  };
  lifecycle.addDisposable(cleanup, cleanup);
  // A failed attachment must release its own partial work even when
  // the parent remains mounted across commits.
  try {
    setup(signal, cleanup);
    return cleanup;
  } catch (error) {
    throwWithCleanup(error, cleanup, "effect setup failed during cleanup");
  }
}

export function attach(parent, setup) {
  const cleanup = runSetup(resourcesFor(parent), setup);
  registerHostCallRollback(cleanup);
}

// The caller owns the returned setup and chooses when to invoke it. There
// is no relationship to a host call which happens to be on the stack then.
export function createAbortableSetup(lifecycle) {
  return setup => () => {
    if (callbackRetired(setup)) return undefined;
    return runSetup(lifecycle, signal => setup(signal));
  };
}

// Portals can live in unrelated DOM subtrees or React roots. Dispatch once
// per document so a synchronous close cannot pass the same key to its parent.
export function createDismissHostBindings(lifecycle = null) {
  return {
    "browser.event.addDismissLayer": (signal, doc, escape, outside) => {
      lifecycle?.requireActive();
      const group = resourcesFor(signal);
      return addDismissLayer(group, doc, {
        escape: guardDismissCallback(group, lifecycle, escape),
        outside: guardDismissCallback(group, lifecycle, outside),
      }, lifecycle);
    },
  };
}

function guardDismissCallback(group, lifecycle, callback) {
  const guarded = group.guard(callback);
  if (!lifecycle || lifecycle === group) return guarded;
  const dispatch = (...args) => {
    if (lifecycle.phase !== "active") return;
    return guarded(...args);
  };
  dispatch.detach = () => guarded.detach();
  return dispatch;
}

function createDismissStack(doc, dismissLayers) {
  const layers = [];
  let escapeDepth = 0;
  // Keep the stack through focus restoration, even if its last layer closes.
  const releaseIfEmpty = () => {
    if (layers.length || escapeDepth) return;
    dismissLayers.delete(doc);
    remove();
  };
  const finishEscape = () => {
    escapeDepth--;
    releaseIfEmpty();
  };
  const keydown = event => {
    if (event.key !== "Escape" || event.defaultPrevented || event.isComposing || event.repeat) return;
    const top = layers.at(-1);
    if (!top) return;
    escapeDepth++;
    try {
      top.escape(event);
    } catch (error) {
      throwWithCleanup(error, finishEscape, "dismiss listener removal failed");
    }
    finishEscape();
  };
  // Visit only the current top from the original snapshot. A handler may
  // remove several layers. A surviving or new top shields everything below it.
  const outside = event => {
    if (escapeDepth && event.type === "focusin") return;
    for (const layer of layers.slice().reverse()) {
      if (layers.at(-1) === layer) layer.outside(event);
    }
  };
  const listeners = [["keydown", keydown], ["focusin", outside], ["pointerdown", outside]];
  const remove = () => {
    const errors = [];
    for (const [name, handler] of listeners) {
      collectCleanupError(errors, () => doc.removeEventListener(name, handler));
    }
    throwCollectedErrors(errors, "dismiss listener removal failed");
  };
  try {
    for (const [name, handler] of listeners) doc.addEventListener(name, handler);
  } catch (error) {
    throwWithCleanup(error, remove, "dismiss listener setup failed");
  }
  const stack = { layers, releaseIfEmpty };
  dismissLayers.set(doc, stack);
  return stack;
}

function addDismissLayer(group, doc, layer, lifecycle = null) {
  const { dismissLayers } = hostContext();
  const stack = dismissLayers.get(doc) ?? createDismissStack(doc, dismissLayers);
  stack.layers.push(layer);
  const remove = () => {
    const index = stack.layers.indexOf(layer);
    if (index < 0) return;
    layer.escape.detach();
    layer.outside.detach();
    group.removeDisposable(layer);
    if (lifecycle && lifecycle !== group) lifecycle.removeDisposable(layer);
    stack.layers.splice(index, 1);
    stack.releaseIfEmpty();
  };
  // addDisposable rolls back the registration if either owner has retired.
  group.addDisposable(layer, remove);
  if (lifecycle && lifecycle !== group) lifecycle.addDisposable(layer, remove);
  registerHostCallRollback(remove);
  return remove;
}

export function createTimerHostBindings(lifecycle) {
  const timeouts = new Map();
  const intervals = new Map();
  function schedule(tokens, callback, delay, oneShot, signal) {
    const group = signal && resourcesFor(signal);
    const register = oneShot ? globalThis.setTimeout : globalThis.setInterval;
    const cancel = oneShot ? globalThis.clearTimeout : globalThis.clearInterval;
    const registration = createCallbackRegistration(lifecycle, callback, {
      oneShot,
      signal,
      schedule: run => register.call(globalThis, run, delay),
      cancel: cancel.bind(globalThis),
      onInactive: (token, inactive) => {
        group?.removeDisposable(inactive);
        if (tokens.get(token) === inactive) tokens.delete(token);
      },
    });
    if (registration.active) {
      tokens.set(registration.token, registration);
      group?.addDisposable(registration, registration.dispose);
    }
    registerHostCallRollback(registration.dispose);
    return registration.token;
  }
  return {
    "browser.abortSignal.delay": (signal, callback, delayMs) =>
      signal.aborted ? null : schedule(timeouts, callback, delayMs, true, signal),
    "browser.timer.setTimeout": (callback, delayMs) =>
      schedule(timeouts, callback, delayMs, true),
    "browser.timer.clearTimeout": timeout => {
      const registration = timeouts.get(timeout);
      if (registration === undefined) globalThis.clearTimeout(timeout);
      else registration.dispose();
    },
    "browser.timer.setInterval": (callback, delayMs) =>
      schedule(intervals, callback, delayMs, false),
    "browser.timer.clearInterval": interval => {
      const registration = intervals.get(interval);
      if (registration === undefined) globalThis.clearInterval(interval);
      else registration.dispose();
    },
  };
}

export function createAnimationHostBindings(
  lifecycle,
  { requestFrame, cancelFrame },
) {
  const frames = new Map();
  return {
    "browser.animation.requestAnimationFrame": (callback) => {
      const registration = createCallbackRegistration(lifecycle, callback, {
        oneShot: true,
        schedule: requestFrame,
        cancel: cancelFrame,
        onInactive: (token) => frames.delete(token),
      });
      if (registration.active) frames.set(registration.token, registration);
      registerHostCallRollback(registration.dispose);
      return registration.token;
    },
    "browser.animation.cancelAnimationFrame": (frame) => {
      const registration = frames.get(frame);
      if (registration === undefined) cancelFrame(frame);
      else registration.dispose();
      return undefined;
    },
  };
}

function createCallbackRegistration(
  lifecycle,
  callback,
  { oneShot, signal, schedule, cancel, onInactive },
) {
  let token;
  let active = true;
  const registration = {
    get token() {
      return token;
    },
    get active() {
      return active;
    },
    dispose: () => {
      if (!active) return undefined;
      active = false;
      callback = null;
      lifecycle.removeDisposable(registration);
      onInactive?.(token, registration);
      cancel(token);
      return undefined;
    },
  };
  const run = (...args) => {
    if (!active) return undefined;
    const invoke = callback;
    if (oneShot) {
      active = false;
      callback = null;
      lifecycle.removeDisposable(registration);
      onInactive?.(token, registration);
    }
    if (signal && (callbackRetired(invoke) || signal.aborted)) return;
    return invoke(...args);
  };
  token = schedule(run);
  if (active) {
    lifecycle.addDisposable(registration, registration.dispose);
  }
  return registration;
}
