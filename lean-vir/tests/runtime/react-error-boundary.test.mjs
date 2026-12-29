/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import test from "node:test";
import * as React from "react";
import { renderToString } from "react-dom/server";
import { build } from "esbuild";

import {
  createHostLifecycle,
  HostLifecycle,
  resourcesFor,
} from "../../web/src/host/vir-active-host-bindings.js";
import { createBrowserEventHostBindings } from "../../web/src/host/vir-dom-host-bindings.js";
import { VIR_CALLBACK_RETIRED } from "../../web/src/host-boundary.js";
import {
  createErrorBoundaryHostBindings,
  getBoundarySignalContext,
  useBoundarySignalFor,
} from "../../web/src/react/vir-error-boundary.js";
import {
  createBrowserReactHostBindings,
  useBoundarySignal,
  useCommittedEffect,
} from "../../web/src/vir-react-host-bindings.js";

// Minimal in-memory DOM so tests drive real React 19.2 (`createRoot`,
// `hydrateRoot`, `flushSync`, `<React.StrictMode>`, `<React.Suspense>`)
// directly in Node with zero external DOM dependencies.
class MiniNode {
  constructor(nodeType, ownerDocument = null) {
    this.nodeType = nodeType;
    this.childNodes = [];
    this.parentNode = null;
    this.ownerDocument = ownerDocument;
  }
  get firstChild() { return this.childNodes[0] ?? null; }
  get lastChild() { return this.childNodes.at(-1) ?? null; }
  get nextSibling() {
    if (!this.parentNode) return null;
    const i = this.parentNode.childNodes.indexOf(this);
    return i >= 0 ? this.parentNode.childNodes[i + 1] ?? null : null;
  }
  appendChild(child) {
    if (child.parentNode) child.parentNode.removeChild(child);
    child.parentNode = this;
    this.childNodes.push(child);
    return child;
  }
  insertBefore(child, before) {
    if (!before) return this.appendChild(child);
    if (child.parentNode) child.parentNode.removeChild(child);
    const i = this.childNodes.indexOf(before);
    child.parentNode = this;
    this.childNodes.splice(i, 0, child);
    return child;
  }
  removeChild(child) {
    const i = this.childNodes.indexOf(child);
    if (i >= 0) {
      this.childNodes.splice(i, 1);
      child.parentNode = null;
    }
    return child;
  }
}

class MiniText extends MiniNode {
  constructor(data, doc) {
    super(3, doc);
    this.nodeValue = String(data);
  }
  get data() { return this.nodeValue; }
  set data(v) { this.nodeValue = String(v); }
  get textContent() { return this.nodeValue; }
  set textContent(v) { this.nodeValue = String(v); }
}

class MiniComment extends MiniNode {
  constructor(data, doc) {
    super(8, doc);
    this.data = String(data);
    this.nodeValue = this.data;
  }
  get textContent() { return ""; }
}

class MiniElement extends MiniNode {
  constructor(tag, doc) {
    super(1, doc);
    this.nodeName = tag.toUpperCase();
    this.tagName = this.nodeName;
    this.localName = tag.toLowerCase();
    this.namespaceURI = "http://www.w3.org/1999/xhtml";
    this.attributes = new Map();
    this.style = {
      setProperty(k, v) { this[k] = v; },
      removeProperty(k) { delete this[k]; },
    };
    this._listeners = new Map();
  }
  setAttribute(k, v) { this.attributes.set(k, String(v)); }
  removeAttribute(k) { this.attributes.delete(k); }
  getAttribute(k) { return this.attributes.get(k) ?? null; }
  hasAttribute(k) { return this.attributes.has(k); }
  addEventListener(type, fn) {
    const set = this._listeners.get(type) ?? new Set();
    set.add(fn);
    this._listeners.set(type, set);
  }
  removeEventListener(type, fn) { this._listeners.get(type)?.delete(fn); }
  get textContent() {
    return this.childNodes.map((c) => c.textContent ?? "").join("");
  }
  set textContent(v) {
    for (const c of this.childNodes) c.parentNode = null;
    this.childNodes = [];
    if (v !== "" && v != null) this.appendChild(new MiniText(v, this.ownerDocument));
  }
}

class MiniIFrameElement extends MiniElement {}

function createMiniDocument() {
  const doc = new MiniNode(9);
  doc.defaultView = globalThis;
  doc.documentElement = new MiniElement("html", doc);
  doc.body = new MiniElement("body", doc);
  doc.documentElement.appendChild(doc.body);
  doc.activeElement = doc.body;
  doc.createElement = (tag) => new MiniElement(tag, doc);
  doc.createElementNS = (_ns, tag) => new MiniElement(tag, doc);
  doc.createTextNode = (data) => new MiniText(data, doc);
  doc.createComment = (data) => new MiniComment(data, doc);
  doc.addEventListener = () => {};
  doc.removeEventListener = () => {};
  return doc;
}

const domDoc = createMiniDocument();
globalThis.window = globalThis;
globalThis.document = domDoc;
globalThis.Node = MiniNode;
globalThis.Element = MiniElement;
globalThis.HTMLElement = MiniElement;
globalThis.HTMLIFrameElement = MiniIFrameElement;

const { createRoot, hydrateRoot } = await import("react-dom/client");
const { flushSync } = await import("react-dom");

async function settlePassive() {
  // Let React schedule and flush passive effects.
  await new Promise((resolve) => setTimeout(resolve, 25));
}

function markRetired(fn, isRetired) {
  Object.defineProperty(fn, VIR_CALLBACK_RETIRED, {
    get: isRetired,
    configurable: true,
  });
  return fn;
}

class OuterFatalBoundary extends React.Component {
  constructor(props) {
    super(props);
    this.state = { caught: null };
  }
  static getDerivedStateFromError(error) {
    return { caught: { value: error } };
  }
  componentDidCatch(error) {
    this.props.onFatal?.(error);
  }
  render() {
    if (this.state.caught !== null) {
      return React.createElement("div", null, "OUTER_FATAL");
    }
    return this.props.children;
  }
}

// Keep expected React error-boundary console noise quiet while still allowing
// tests to inspect console.error calls.
async function withMutedConsoleError(fn) {
  const calls = [];
  const orig = console.error;
  console.error = (...args) => calls.push(args);
  try {
    return await fn(calls);
  } finally {
    console.error = orig;
  }
}

test("useBoundarySignal returns null outside a boundary and shares one signal across Lean and JS children", () => {
  const lifecycle = createHostLifecycle();
  const bindings = createBrowserReactHostBindings(lifecycle);
  const BoundarySignalContext = getBoundarySignalContext(React);

  let outsideLean = "unset";
  let outsideJs = "unset";
  function OutsideProbe() {
    outsideLean = bindings["react.useBoundarySignal"]();
    outsideJs = useBoundarySignal();
    useCommittedEffect(() => assert.fail("SSR must skip setup"), [], outsideJs);
    return React.createElement("span", null, "outside");
  }
  assert.equal(renderToString(React.createElement(OutsideProbe)), "<span>outside</span>");
  assert.equal(outsideLean, null);
  assert.equal(outsideJs, null);

  let insideLean = null;
  let insideJs = null;
  let insideDirect = null;
  let insideContext = null;
  function InsideProbe() {
    insideLean = bindings["react.useBoundarySignal"]();
    insideJs = useBoundarySignal();
    insideDirect = useBoundarySignalFor(React);
    insideContext = React.useContext(BoundarySignalContext);
    return React.createElement("span", null, "inside");
  }
  const tree = bindings["react.node.errorBoundary"](
    React.createElement(InsideProbe),
    () => React.createElement("span", null, "fallback"),
    undefined,
    undefined,
    undefined,
  );
  assert.equal(renderToString(tree), "<span>inside</span>");
  assert.ok(insideLean instanceof AbortSignal);
  assert.equal(insideLean, insideJs);
  assert.equal(insideLean, insideDirect);
  assert.equal(insideLean, insideContext);
  assert.equal(insideLean.aborted, false);
  // Pure SSR leaves zero lifecycle disposables registered.
  assert.equal(lifecycle.debugResourceCounts().active, 0);
  lifecycle.dispose();
});

test("duplicate SDK bundle shares the same realm BoundarySignalContext symbol", async () => {
  const bundled = await build({
    entryPoints: [new URL("../../web/src/react/vir-error-boundary.js", import.meta.url).pathname],
    write: false,
    bundle: true,
    format: "esm",
  });
  const copy = await import(
    `data:text/javascript;base64,${Buffer.from(bundled.outputFiles[0].text).toString("base64")}`
  );
  assert.equal(
    copy.getBoundarySignalContext(React),
    getBoundarySignalContext(React),
  );
});

test("native committed effects retire before replacement layout, even on a same-input remount", () => {
  const parent = new AbortController();
  const root = createRoot(domDoc.createElement("div"));
  const attempts = [];
  const layout = [];
  function Child({ id }) {
    useCommittedEffect((signal, isCurrent) => {
      attempts.push({ signal, isCurrent });
    }, [id], parent.signal);
    return null;
  }
  function Observer({ previous }) {
    React.useLayoutEffect(() => {
      if (previous) layout.push([previous.isCurrent(), previous.signal.aborted]);
    });
    return null;
  }
  const render = (key, id) => flushSync(() => root.render(React.createElement(
    React.StrictMode, null,
    React.createElement(Child, { key, id }),
    React.createElement(Observer, { previous: attempts.at(-1) }),
  )));

  render("a", 1);
  assert.equal(attempts.length, 2);
  assert.equal(attempts[0].signal.aborted, true);
  assert.equal(attempts[0].isCurrent(), false);
  assert.equal(attempts[1].isCurrent(), true);
  render("a", 1);
  assert.equal(attempts.length, 2);
  render("a", 2);
  assert.equal(attempts[1].signal.aborted, true);
  render("b", 2);
  assert.deepEqual(layout, [[true, false], [false, false], [false, false]]);
  assert.equal(attempts.filter(a => a.isCurrent()).length, 1);
  assert.equal(parent.signal.aborted, false);
  parent.abort();
  assert.ok(attempts.every(a => a.signal.aborted && !a.isCurrent()));
  const count = attempts.length;
  render("b", 3);
  assert.equal(attempts.length, count, "skip setup under an aborted parent");
  root.unmount();
});

test("only the live setup reports a rejected request across replay and parent changes", async () => {
  const root = createRoot(domDoc.createElement("div"));
  const parent = new AbortController();
  const started = [], reported = [];
  function Child({ source }) {
    useCommittedEffect((signal, isCurrent) => {
      started.push(signal);
      Promise.reject(signal).catch(reason => {
        if (isCurrent()) reported.push(reason);
      });
    }, [], source);
    return null;
  }
  const render = source => flushSync(() => root.render(React.createElement(
    React.StrictMode, null, React.createElement(Child, { source }),
  )));
  render(null);
  await Promise.resolve();
  assert.equal(started.length, 2);
  assert.deepEqual(reported, [started[1]], "the replay supersedes the first rejection");
  render(parent.signal);
  render(null);
  await Promise.resolve();
  assert.equal(started.length, 4);
  assert.equal(started[2].aborted, true);
  assert.deepEqual(reported, [started[1], started[3]]);
  root.unmount();
});

test("native committed effects without deps restart on each commit", () => {
  const root = createRoot(domDoc.createElement("div"));
  const signals = [];
  function Child() {
    useCommittedEffect(signal => { signals.push(signal); });
    return null;
  }
  flushSync(() => root.render(React.createElement(Child)));
  flushSync(() => root.render(React.createElement(Child)));
  assert.deepEqual(signals.map(signal => signal.aborted), [true, false]);
  root.unmount();
  assert.equal(signals[1].aborted, true);
});

test("native setup failure releases its signal and reaches the enclosing React boundary", () => {
  const lifecycle = createHostLifecycle();
  const boundary = createErrorBoundaryHostBindings(lifecycle, React)["react.node.errorBoundary"];
  const root = createRoot(domDoc.createElement("div"), { onCaughtError() {} });
  const failure = Error("setup");
  let attempt, caught;
  function Child() {
    useCommittedEffect((signal, isCurrent) => {
      attempt = { signal, isCurrent };
      throw failure;
    }, []);
    return null;
  }
  flushSync(() => root.render(boundary(React.createElement(Child), error => {
    caught = error;
    return null;
  })));
  assert.equal(caught, failure);
  assert.equal(attempt.signal.aborted, true);
  assert.equal(attempt.isCurrent(), false);
  root.unmount();
  lifecycle.dispose();
});

test("real React 19 StrictMode keeps boundary signal live across double-invoke and releases on real unmount", async () => {
  const lifecycle = createHostLifecycle();
  const bindings = createErrorBoundaryHostBindings(lifecycle, React);
  const container = domDoc.createElement("div");
  const root = createRoot(container);

  const observedSignals = [];
  const cleanups = [];
  let fallbackCount = 0;

  function HealthyChild() {
    const signal = bindings["react.useBoundarySignal"]();
    React.useLayoutEffect(() => {
      observedSignals.push(["layout", signal, signal.aborted]);
      const forget = resourcesFor(signal).defer(() => cleanups.push("layout-resource"));
      return () => forget();
    }, [signal]);
    React.useEffect(() => {
      observedSignals.push(["passive", signal, signal.aborted]);
      const forget = resourcesFor(signal).defer(() => cleanups.push("passive-resource"));
      return () => forget();
    }, [signal]);
    return React.createElement("span", null, "healthy");
  }

  flushSync(() => {
    root.render(
      React.createElement(
        React.StrictMode,
        null,
        bindings["react.node.errorBoundary"](
          React.createElement(HealthyChild),
          (err) => {
            fallbackCount++;
            return React.createElement("span", null, `FALLBACK:${err?.name ?? err}`);
          },
          undefined,
          undefined,
          undefined,
        ),
      ),
    );
  });
  await settlePassive();

  assert.equal(fallbackCount, 0, "StrictMode must not crash healthy child into fallback");
  assert.equal(container.textContent, "healthy");
  assert.ok(observedSignals.length >= 4, "expected StrictMode double-invoke of layout + passive effects");
  const committedSignal = observedSignals.at(-1)[1];
  for (const [phase, sig, wasAborted] of observedSignals) {
    assert.equal(wasAborted, false, `${phase} effect observed an already-aborted signal`);
    assert.equal(sig, committedSignal);
  }
  assert.equal(committedSignal.aborted, false);
  assert.equal(lifecycle.debugResourceCounts().active, 1);

  // Register a boundary-scoped resource not cleaned up by child effects, then truly unmount.
  resourcesFor(committedSignal).defer(() => cleanups.push("boundary-unmount"));
  flushSync(() => root.unmount());
  await settlePassive();

  assert.equal(committedSignal.aborted, true);
  assert.ok(cleanups.includes("boundary-unmount"));
  assert.equal(lifecycle.debugResourceCounts().active, 0);
  lifecycle.dispose();
});

test("real React 19 Suspense hide/reveal keeps boundary signal live without AbortError, and lifecycle disposal aborts even while hidden", async () => {
  const lifecycle = createHostLifecycle();
  const bindings = createErrorBoundaryHostBindings(lifecycle, React);
  const container = domDoc.createElement("div");
  const root = createRoot(container);

  let gate = null;
  function SuspendingSibling({ suspend }) {
    if (suspend) throw gate.promise;
    return React.createElement("span", null, "ready");
  }

  const tasks = [];
  let latestSignal = null;
  let fallbackCount = 0;
  let layoutMounts = 0;
  function BoundaryChild() {
    const signal = bindings["react.useBoundarySignal"]();
    latestSignal = signal;
    useCommittedEffect((taskSignal, isCurrent) => {
      tasks.push({ signal: taskSignal, isCurrent });
    }, [], signal);
    React.useLayoutEffect(() => {
      layoutMounts++;
      const forget = resourcesFor(signal).defer(() => {});
      return () => forget();
    }, [signal]);
    React.useEffect(() => {
      const forget = resourcesFor(signal).defer(() => {});
      return () => forget();
    }, [signal]);
    return React.createElement("span", null, "inside-suspense");
  }

  function App({ suspend }) {
    return React.createElement(
      React.Suspense,
      { fallback: React.createElement("span", null, "SUSPENDED") },
      bindings["react.node.errorBoundary"](
        React.createElement(BoundaryChild),
        (err) => {
          fallbackCount++;
          return React.createElement("span", null, `FALLBACK:${err?.name ?? err}`);
        },
        undefined,
        undefined,
        undefined,
      ),
      React.createElement(SuspendingSibling, { suspend }),
    );
  }

  flushSync(() => root.render(React.createElement(App, { suspend: false })));
  await settlePassive();
  assert.equal(container.textContent, "inside-suspenseready");
  const sigBeforeHide = latestSignal;
  assert.equal(sigBeforeHide.aborted, false);
  assert.equal(layoutMounts, 1);

  // Trigger Suspense hide (runs componentWillUnmount / disappearLayoutEffects).
  gate = Promise.withResolvers();
  flushSync(() => root.render(React.createElement(App, { suspend: true })));
  await settlePassive();
  assert.equal(sigBeforeHide.aborted, false, "Suspense hide must NOT abort boundary signal");
  assert.equal(fallbackCount, 0);

  // Reveal Suspense subtree (re-runs child useLayoutEffect before parent componentDidMount).
  gate.resolve();
  flushSync(() => root.render(React.createElement(App, { suspend: false })));
  await settlePassive();
  assert.equal(fallbackCount, 0, "Suspense reveal must NOT throw AbortError");
  assert.equal(sigBeforeHide.aborted, false);
  assert.equal(layoutMounts, 2);

  // Hide again and dispose lifecycle while hidden -> must STILL abort the signal!
  const disposed = [];
  resourcesFor(sigBeforeHide).defer(() => disposed.push("hidden-disposed"));
  gate = Promise.withResolvers();
  flushSync(() => root.render(React.createElement(App, { suspend: true })));
  await settlePassive();
  assert.equal(tasks.length, 1, "Suspense reveal keeps the same passive setup");
  assert.equal(tasks[0].isCurrent(), true);
  lifecycle.dispose();
  assert.equal(tasks[0].signal.aborted, true);
  assert.equal(tasks[0].isCurrent(), false);
  assert.equal(sigBeforeHide.aborted, true);
  assert.deepEqual(disposed, ["hidden-disposed"]);

  flushSync(() => root.unmount());
});

test("Activity reconnects committed effects with a live boundary signal", async () => {
  const lifecycle = createHostLifecycle();
  const bindings = createBrowserReactHostBindings(lifecycle);
  const root = createRoot(domDoc.createElement("div"));
  const attempts = [];
  function Child() {
    const parent = useBoundarySignal();
    bindings["react.useCommittedEffect"]((signal, isCurrent) => {
      attempts.push({ parent, signal, isCurrent });
    }, [], parent);
    return null;
  }
  const render = mode => flushSync(() => root.render(React.createElement(
    React.Activity, { mode },
    bindings["react.node.errorBoundary"](React.createElement(Child), () => null),
  )));
  render("visible");
  assert.equal(attempts.length, 1);
  render("hidden");
  await settlePassive();
  assert.equal(attempts[0].isCurrent(), false);
  assert.equal(attempts[0].signal.aborted, true);
  assert.equal(attempts[0].parent.aborted, false);
  render("visible");
  assert.equal(attempts.length, 2);
  assert.equal(attempts[1].parent, attempts[0].parent);
  assert.equal(attempts[1].isCurrent(), true);
  root.unmount();
  assert.equal(attempts[1].parent.aborted, true);
  assert.equal(lifecycle.debugResourceCounts().active, 0);
  lifecycle.dispose();
});

test("replacement layout cannot deliver to the previous boundary before passive cleanup", () => {
  const lifecycle = createHostLifecycle();
  const bindings = createBrowserReactHostBindings(lifecycle);
  const guard = createBrowserEventHostBindings()["browser.abortSignal.unlessAborted"];
  const root = createRoot(domDoc.createElement("div"));
  let deliver;
  let firstGuardSignal;
  const events = [];
  function Child() {
    const signal = useBoundarySignal();
    React.useEffect(() => {
      deliver = guard(signal, () => events.push("stale"));
      resourcesFor(signal).defer(() => events.push("release"));
    }, [signal]);
    return null;
  }
  function OtherChild() {
    firstGuardSignal = useBoundarySignal();
    return null;
  }
  function Replacement() {
    React.useLayoutEffect(() => {
      events.push("layout");
      deliver();
      // This boundary had no guards until retirement. Registering one now
      // must be as harmless as wrapping a callback with an aborted signal.
      guard(firstGuardSignal, () => events.push("late"))();
    }, []);
    return null;
  }
  const boundary = bindings["react.node.errorBoundary"];
  flushSync(() => root.render(React.createElement(React.Fragment, null,
    boundary(React.createElement(Child), () => null),
    boundary(React.createElement(OtherChild), () => null),
  )));
  flushSync(() => root.render(React.createElement(Replacement)));
  assert.deepEqual(events, ["layout", "release"]);
  root.unmount();
  lifecycle.dispose();
});

for (const mode of ["visible", "Suspense", "Activity"]) {
  test(`boundary deletion (${mode}) blocks already queued delivery`, async () => {
    const lifecycle = createHostLifecycle();
    const bindings = createBrowserReactHostBindings(lifecycle);
    const guard = createBrowserEventHostBindings()["browser.abortSignal.unlessAborted"];
    const root = createRoot(domDoc.createElement("div"));
    const pending = new Promise(() => {});
    let signal;
    function Child({ hide }) {
      signal = useBoundarySignal();
      if (hide && mode === "Suspense") throw pending;
      return React.createElement("span");
    }
    function render(hide) {
      const tree = bindings["react.node.errorBoundary"](
        React.createElement(Child, { hide }), () => null,
      );
      flushSync(() => root.render(mode === "Activity"
        ? React.createElement(React.Activity, { mode: hide ? "hidden" : "visible" }, tree)
        : React.createElement(React.Suspense, { fallback: null }, tree)));
    }
    render(false);
    const committed = signal;
    let releases = 0;
    resourcesFor(committed).defer(() => releases++);
    if (mode !== "visible") render(true);
    await settlePassive();
    assert.equal(committed.aborted, false);
    let deliveries = 0;
    const deliver = guard(committed, () => deliveries++);
    const reply = Promise.resolve().then(deliver);
    root.unmount();
    deliver();
    if (mode !== "Activity") assert.equal(committed.aborted, true);
    await reply;
    assert.equal(deliveries, 0);
    assert.equal(committed.aborted, true);
    assert.equal(releases, 1);
    assert.equal(lifecycle.debugResourceCounts().active, 0);
    lifecycle.dispose();
  });
}

test("real React 19 simultaneous resetKey change + child throw catches error on first pass without swallowing or leaking", async () => {
  await withMutedConsoleError(async () => {
    const lifecycle = createHostLifecycle();
    const bindings = createErrorBoundaryHostBindings(lifecycle, React);
    const container = domDoc.createElement("div");
    const root = createRoot(container, {
      onCaughtError: () => {},
      onRecoverableError: () => {},
    });

    // React 19 createRoot always performs 1 initial render + 1 built-in sync
    // recovery pass on error before committing a boundary fallback. Throwing on
    // passes 1–2 and succeeding on pass 3 proves getDerivedStateFromProps does
    // NOT wipe getDerivedStateFromError and trigger a 3rd/4th render or swallow
    // the error when resetKey changes simultaneously with a child throw.
    let bAttempts = 0;
    const errB = new Error("reset-key-b-boom");
    const reported = [];
    let sigA = null;
    let sigC = null;
    let setPageFn = null;

    function Page({ page }) {
      const sig = bindings["react.useBoundarySignal"]();
      if (page === "a") sigA = sig;
      if (page === "c") sigC = sig;
      if (page === "b") {
        bAttempts++;
        if (bAttempts <= 2) throw errB;
      }
      return React.createElement("span", null, `page:${page}`);
    }

    function Host() {
      const [page, setPage] = React.useState("a");
      const [, setTick] = React.useState(0);
      setPageFn = (next) => {
        if (next === "__rerender__") setTick((n) => n + 1);
        else setPage(next);
      };
      return bindings["react.node.errorBoundary"](
        React.createElement(Page, { page }),
        (err) => React.createElement("span", null, `FALLBACK:${err.message}`),
        page,
        (err, stack) => reported.push([err, typeof stack]),
        undefined,
      );
    }

    flushSync(() => root.render(React.createElement(Host)));
    await settlePassive();
    assert.equal(container.textContent, "page:a");
    assert.equal(sigA.aborted, false);

    // Switch to "b": must catch errB without wiping error into a 3rd render!
    flushSync(() => setPageFn("b"));
    await settlePassive();
    assert.equal(bAttempts, 2, "must not re-render past React's single sync recovery pass");
    assert.equal(container.textContent, "FALLBACK:reset-key-b-boom");
    assert.equal(sigA.aborted, true);
    assert.deepEqual(reported, [[errB, "string"]]);
    assert.equal(lifecycle.debugResourceCounts().active, 0);

    // Re-rendering with same resetKey "b" stays on fallback.
    flushSync(() => setPageFn("__rerender__"));
    assert.equal(container.textContent, "FALLBACK:reset-key-b-boom");

    // Switching resetKey to "c" clears error and provides a fresh live signal.
    flushSync(() => setPageFn("c"));
    await settlePassive();
    assert.equal(container.textContent, "page:c");
    assert.ok(sigC instanceof AbortSignal);
    assert.notEqual(sigC, sigA);
    assert.equal(sigC.aborted, false);

    flushSync(() => root.unmount());
    await settlePassive();
    assert.equal(sigC.aborted, true);
    assert.equal(lifecycle.debugResourceCounts().active, 0);
    lifecycle.dispose();
  });
});

test("real React 19 catches Error, null, and undefined verbatim, aborts before onError, and scopes retry per failure", async () => {
  await withMutedConsoleError(async () => {
    const lifecycle = createHostLifecycle();
    const bindings = createErrorBoundaryHostBindings(lifecycle, React);
    const container = domDoc.createElement("div");
    const root = createRoot(container, {
      onCaughtError: () => {},
      onRecoverableError: () => {},
    });

    let mode = "ok";
    const events = [];
    let latestRetry = null;
    const caught = [];
    let currentSignal = null;
    let updateHost = null;

    function Child() {
      currentSignal = bindings["react.useBoundarySignal"]();
      if (mode === "throw-undefined") throw undefined;
      if (mode === "throw-null") throw null;
      return React.createElement("span", null, "ok-child");
    }

    function Host() {
      const [state, setState] = React.useState({ resetKey: NaN, tick: 0 });
      updateHost = (resetKey) => setState((prev) => ({ resetKey, tick: prev.tick + 1 }));
      return bindings["react.node.errorBoundary"](
        React.createElement(Child),
        (err, retry) => {
          React.useId(); // Recovery has its own function component.
          caught.push(err);
          latestRetry = retry;
          return React.createElement("span", null, `fallback:${String(err)}`);
        },
        state.resetKey,
        (err, stack) => events.push(["onError", err, typeof stack === "string"]),
        undefined,
      );
    }

    flushSync(() => root.render(React.createElement(Host)));
    await settlePassive();
    const sig1 = currentSignal;
    assert.equal(sig1.aborted, false);
    sig1.addEventListener("abort", () => events.push(["abort1"]));
    resourcesFor(sig1).defer(() => events.push(["resource1"]));

    // Object.is(NaN, NaN) is true -> must NOT rotate signal!
    flushSync(() => updateHost(NaN));
    assert.equal(currentSignal, sig1);
    assert.equal(sig1.aborted, false);

    // Throw `undefined` — boxed failure token must catch it and abort before onError!
    mode = "throw-undefined";
    flushSync(() => updateHost(NaN));
    assert.equal(container.textContent, "fallback:undefined");
    assert.equal(sig1.aborted, true);
    assert.deepEqual(events, [
      ["abort1"],
      ["resource1"],
      ["onError", undefined, true],
    ]);
    assert.equal(caught.at(-1), undefined);

    // Retry #1 recovers with a fresh live signal.
    const retry1 = latestRetry;
    mode = "ok";
    flushSync(() => retry1());
    await settlePassive();
    assert.equal(container.textContent, "ok-child");
    const sig2 = currentSignal;
    assert.notEqual(sig2, sig1);
    assert.equal(sig2.aborted, false);

    // Throw `null`.
    events.length = 0;
    mode = "throw-null";
    flushSync(() => updateHost(NaN));
    assert.equal(container.textContent, "fallback:null");
    assert.equal(sig2.aborted, true);
    assert.equal(caught.at(-1), null);
    assert.deepEqual(events, [["onError", null, true]]);

    // Stale retry #1 MUST NOT clear failure #2!
    const retry2 = latestRetry;
    mode = "ok";
    flushSync(() => retry1());
    assert.equal(container.textContent, "fallback:null");

    // Failure #2's own retry clears it.
    flushSync(() => retry2());
    await settlePassive();
    assert.equal(container.textContent, "ok-child");
    const sig3 = currentSignal;
    assert.equal(sig3.aborted, false);

    // Rotating resetKey while healthy synchronously aborts sig3 and allocates sig4.
    flushSync(() => updateHost("next-key"));
    assert.equal(sig3.aborted, true);
    const sig4 = currentSignal;
    assert.notEqual(sig4, sig3);
    assert.equal(sig4.aborted, false);

    flushSync(() => root.unmount());
    await settlePassive();
    assert.equal(sig4.aborted, true);
    assert.equal(lifecycle.debugResourceCounts().active, 0);
    // Late retry after unmount is a no-op.
    retry2();
    lifecycle.dispose();
  });
});

test("real React 19 fatal runtime retirement rethrows to outer boundary and skips Lean fallback and onError", async () => {
  await withMutedConsoleError(async () => {
    const lifecycle = createHostLifecycle();
    const bindings = createErrorBoundaryHostBindings(lifecycle, React);
    const container = domDoc.createElement("div");
    const root = createRoot(container);

    let retired = false;
    let shouldTrap = false;
    let fallbackCalls = 0;
    let onErrorCalls = 0;
    const fatalErrors = [];
    const trapErr = new Error("wasm unreachable trap");

    const fallback = markRetired(() => {
      fallbackCalls++;
      return React.createElement("span", null, "INNER_FALLBACK");
    }, () => retired);
    const onError = markRetired(() => {
      onErrorCalls++;
    }, () => retired);

    function Child() {
      if (shouldTrap) {
        retired = true;
        throw trapErr;
      }
      return React.createElement("span", null, "alive");
    }

    const render = () =>
      flushSync(() => {
        root.render(
          React.createElement(
            OuterFatalBoundary,
            { onFatal: (e) => fatalErrors.push(e) },
            bindings["react.node.errorBoundary"](
              React.createElement(Child),
              fallback,
              undefined,
              onError,
              undefined,
            ),
          ),
        );
      });

    render();
    await settlePassive();
    assert.equal(container.textContent, "alive");

    shouldTrap = true;
    render();
    await settlePassive();
    assert.equal(container.textContent, "OUTER_FATAL");
    assert.equal(fallbackCalls, 0);
    assert.equal(onErrorCalls, 0);
    assert.deepEqual(fatalErrors, [trapErr]);
    assert.equal(lifecycle.debugResourceCounts().active, 0);

    flushSync(() => root.unmount());
    lifecycle.dispose();
  });
});

test("real React 19 onError logs ordinary reporting errors but rethrows fatal traps; abort cleanup fatal trap rethrows too", async () => {
  await withMutedConsoleError(async (logged) => {
    // 1. Ordinary throw inside onError is caught and logged without crashing fallback UI.
    const lifecycle1 = createHostLifecycle();
    const bindings1 = createErrorBoundaryHostBindings(lifecycle1, React);
    const container1 = domDoc.createElement("div");
    const root1 = createRoot(container1);
    const reportBoom = new Error("telemetry failed");

    function Failing() { throw new Error("render boom"); }
    flushSync(() => {
      root1.render(
        bindings1["react.node.errorBoundary"](
          React.createElement(Failing),
          () => React.createElement("span", null, "FALLBACK_OK"),
          undefined,
          () => { throw reportBoom; },
          undefined,
        ),
      );
    });
    assert.equal(container1.textContent, "FALLBACK_OK");
    assert.ok(logged.some((args) => args[0] === reportBoom));
    flushSync(() => root1.unmount());
    lifecycle1.dispose();

    // 2. Fatal trap inside resourcesFor(signal) abort cleanup rethrows when runtime retires.
    const lifecycle2 = createHostLifecycle();
    const bindings2 = createErrorBoundaryHostBindings(lifecycle2, React);
    const container2 = domDoc.createElement("div");
    const root2 = createRoot(container2);
    let retired = false;
    let shouldFail = false;
    const fatalCleanupErr = new Error("wasm trap in abort cleanup");
    const fatalObserved = [];

    const fallback2 = markRetired(
      () => React.createElement("span", null, "INNER_FALLBACK"),
      () => retired,
    );

    function Child2() {
      const sig = bindings2["react.useBoundarySignal"]();
      React.useEffect(() => {
        const forget = resourcesFor(sig).defer(() => {
          retired = true;
          throw fatalCleanupErr;
        });
        return () => forget();
      }, [sig]);
      if (shouldFail) throw new Error("ordinary render error");
      return React.createElement("span", null, "ok2");
    }

    const render2 = () =>
      flushSync(() => {
        root2.render(
          React.createElement(
            OuterFatalBoundary,
            { onFatal: (e) => fatalObserved.push(e) },
            bindings2["react.node.errorBoundary"](
              React.createElement(Child2),
              fallback2,
              undefined,
              undefined,
              undefined,
            ),
          ),
        );
      });

    render2();
    await settlePassive();
    shouldFail = true;
    render2();
    await settlePassive();
    assert.equal(container2.textContent, "OUTER_FATAL");
    assert.ok(fatalObserved.includes(fatalCleanupErr));
    flushSync(() => root2.unmount());
    lifecycle2.dispose();
  });
});

test("aborting lifecycle.signal directly disposes resourcesFor(boundarySignal), and SSR leaves zero listeners", async () => {
  const parentController = new AbortController();
  const lifecycle = new HostLifecycle(parentController.signal);
  const bindings = createErrorBoundaryHostBindings(lifecycle, React);

  // SSR must register nothing on lifecycle.
  renderToString(
    bindings["react.node.errorBoundary"](
      React.createElement("span", null, "ssr"),
      () => React.createElement("span", null, "fb"),
      undefined,
      undefined,
      undefined,
    ),
  );
  assert.equal(lifecycle.debugResourceCounts().active, 0);

  // Mounted boundary registers on commit and disposes resourcesFor on parent abort.
  const container = domDoc.createElement("div");
  const root = createRoot(container);
  let capturedSignal = null;
  const disposed = [];
  function Child() {
    capturedSignal = bindings["react.useBoundarySignal"]();
    return React.createElement("span", null, "mounted");
  }
  flushSync(() => {
    root.render(
      bindings["react.node.errorBoundary"](
        React.createElement(Child),
        () => React.createElement("span", null, "fb"),
        undefined,
        undefined,
        undefined,
      ),
    );
  });
  await settlePassive();
  resourcesFor(capturedSignal).defer(() => disposed.push("resource"));

  parentController.abort();
  assert.equal(capturedSignal.aborted, true);
  assert.deepEqual(disposed, ["resource"]);
  assert.equal(lifecycle.debugResourceCounts().active, 0);
  flushSync(() => root.unmount());
});

test("real React 19 SSR + hydrateRoot: none skips gate, explicit empty staticFallback activates SSR/hydration gate", async () => {
  const lifecycle = createHostLifecycle();
  const bindings = createErrorBoundaryHostBindings(lifecycle, React);
  let childRenders = 0;

  function LiveChild() {
    childRenders++;
    return React.createElement("p", null, "live");
  }

  // 1. staticFallback === undefined -> no gate, renders children directly on SSR!
  const directHtml = renderToString(
    bindings["react.node.errorBoundary"](
      React.createElement(LiveChild),
      () => React.createElement("p", null, "fallback"),
      undefined,
      undefined,
      undefined,
    ),
  );
  assert.equal(directHtml, "<p>live</p>");
  assert.equal(childRenders, 1);

  // 2. staticFallback === () => undefined -> explicit empty static fallback activates SSR & hydration gate!
  let staticCalls = 0;
  const makeEmptyGated = () =>
    bindings["react.node.errorBoundary"](
      React.createElement(LiveChild),
      () => React.createElement("p", null, "fallback"),
      undefined,
      undefined,
      () => {
        React.useId(); // Must not change the gate's hook order on hydration.
        staticCalls++;
        return undefined;
      },
    );

  const emptyGateHtml = renderToString(makeEmptyGated());
  assert.equal(emptyGateHtml, "");
  assert.equal(staticCalls, 1);
  assert.equal(childRenders, 1, "gated LiveChild must not render during SSR");

  // Hydrate empty container matching SSR output with ZERO recoverable hydration errors,
  // then verify client switches to LiveChild automatically!
  const emptyContainer = domDoc.createElement("div");
  const recoverable1 = [];
  const hydrated1 = hydrateRoot(emptyContainer, makeEmptyGated(), {
    onRecoverableError: (e) => recoverable1.push(e),
  });
  await settlePassive();
  assert.deepEqual(recoverable1, [], "empty staticFallback hydration must produce zero hydration mismatches");
  assert.equal(emptyContainer.textContent, "live");
  assert.equal(childRenders, 2);
  flushSync(() => hydrated1.unmount());

  // 3. staticFallback === () => <span>ssr</span> -> SSR renders <span>ssr</span>,
  //    hydrateRoot matches <span>ssr</span> with zero errors, then transitions to <p>live</p>!
  const makeCustomGated = () =>
    bindings["react.node.errorBoundary"](
      React.createElement(LiveChild),
      () => React.createElement("p", null, "fallback"),
      undefined,
      undefined,
      () => React.createElement("span", null, "ssr"),
    );

  const customHtml = renderToString(makeCustomGated());
  assert.equal(customHtml, "<span>ssr</span>");
  assert.equal(childRenders, 2);

  const customContainer = domDoc.createElement("div");
  const ssrSpan = domDoc.createElement("span");
  ssrSpan.appendChild(domDoc.createTextNode("ssr"));
  customContainer.appendChild(ssrSpan);
  const recoverable2 = [];
  const hydrated2 = hydrateRoot(customContainer, makeCustomGated(), {
    onRecoverableError: (e) => recoverable2.push(e),
  });
  await settlePassive();
  assert.deepEqual(recoverable2, [], "custom staticFallback hydration must produce zero hydration mismatches");
  assert.equal(customContainer.textContent, "live");
  assert.equal(childRenders, 3);
  flushSync(() => hydrated2.unmount());

  await settlePassive();
  lifecycle.dispose();
});
