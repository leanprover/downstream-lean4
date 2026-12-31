/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */
// Runs against real Chromium history on a local HTTP origin.
import assert from "node:assert/strict";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";
import { evaluate, launchChromium, navigate, openChromiumPage } from "../browser/harness.mjs";
import { generateIrPackage } from "./shared.mjs";

async function checkNavigation(runtime) {
  function check(condition, message) {
    if (!condition) throw new Error(message);
  }
  function same(actual, expected, message) {
    check(JSON.stringify(actual) === JSON.stringify(expected),
      message + ": " + JSON.stringify(actual));
  }
  const call = (name, ...args) => runtime.call("Vir.Fixtures.BrowserNavigation." + name, ...args);
  const atHash = hash => {
    const url = new URL(location.href);
    url.hash = hash;
    return url.href;
  };

  const length = call("historyLength");
  const initialUrl = location.href;
  const initialState = { id: 1 };
  const storedState = call("writeHistory", false, initialState, null);
  same(storedState, initialState, "replace without a URL");
  check(storedState !== initialState, "history applies native state cloning");
  check(location.href === initialUrl, "native null keeps the current URL");
  same(call("writeHistory", true, { id: 2 }, atHash("push")), { id: 2 }, "push state");
  check(location.hash === "#push" && call("historyLength") === length + 1, "push adds one entry");
  same(call("writeHistory", false, { id: 3 }, atHash("replaced")), { id: 3 }, "replace state");
  check(location.hash === "#replaced" && call("historyLength") === length + 1,
    "replace changes the current entry without inserting");
  try {
    call("writeHistory", true, null, "https://example.invalid/");
    throw new Error("cross-origin history URL was accepted");
  } catch (error) {
    check(error instanceof DOMException && error.name === "SecurityError",
      "history propagates native same-origin checks");
  }

  const states = [];
  const listener = call("listenPopState", state => { states.push(state); });
  async function traverse(action, expected) {
    let timer;
    await new Promise((resolve, reject) => {
      timer = setTimeout(() => reject(new Error("popstate did not arrive")), 5000);
      window.addEventListener("popstate", resolve, { once: true });
      action();
    }).finally(() => clearTimeout(timer));
    same(states.at(-1), expected, "Lean popstate callback observed state");
  }
  try {
    await traverse(() => call("back"), { id: 1 });
    await traverse(() => call("forward"), { id: 3 });
    await traverse(() => call("go", -1), { id: 1 });
    await traverse(() => call("go", 1), { id: 3 });
  } finally {
    window.removeEventListener("popstate", listener);
  }

  call("writeLocation", "hash", "hash");
  check(location.hash === "#hash", "Location.setHash");
  call("writeLocation", "replace", atHash("replace"));
  check(location.hash === "#replace", "Location.replace");
  call("writeLocation", "assign", atHash("assign"));
  check(location.hash === "#assign", "Location.assign");
  call("writeLocation", "href", atHash("href"));
  check(location.hash === "#href", "Location.setHref");
  same(call("locationParts"), [
    location.href, location.hash, location.pathname, location.search, location.origin,
    location.host, location.hostname, location.protocol, location.port,
  ], "location URL components");

  const anchor = document.createElement("a");
  const div = document.createElement("div");
  check(call("isAnchor", anchor) && !call("isAnchor", div) && !call("isAnchor", null),
    "anchor cast checks the native brand");
  const base = location.origin + "/assets/";
  const url = new URL("guide?p=1#old", base);
  url.hash = "#fixed";
  const parts = [url.href, url.hash, url.pathname, url.search, url.origin, url.host,
    url.hostname, url.protocol, url.port];
  same(call("anchorParts", document, anchor, "guide?p=1#old", "#fixed"),
    { kind: "some", value: [base, base, ...parts, ...parts] },
    "Document and Element inherit Node.baseURI for anchor and URL resolution");
  same(call("anchorParts", document, div, "unused", ""), { kind: "none" }, "non-anchor narrowing");

  check(call("firstIndex", "🦀/x/🦀", "/").value === 2n, "first index is UTF-16");
  check(call("lastIndex", "🦀/x/🦀", "/").value === 4n, "last index is UTF-16");
  same(call("firstIndex", "🦀", "/"), { kind: "none" }, "first index miss");
  same(call("lastIndex", "🦀", "/"), { kind: "none" }, "last index miss");
  same(call("split", "node/slug/", "/"), ["node", "slug", ""], "native string split");
  same(call("replace", "a/a/a", "/", "$&x"), ["a/xa/a", "a/xa/xa"], "replacement substitutions");
  const encoded = call("encode", "a/🦀 b");
  check(encoded === "a%2F%F0%9F%A6%80%20b" && call("decode", encoded) === "a/🦀 b",
    "native URI component round trip");
  try {
    call("decode", "%E0%A4%A");
    throw new Error("malformed URI was accepted");
  } catch (error) {
    check(error instanceof URIError, "malformed URI propagates native URIError");
  }

  let reads = 0;
  const receiver = {
    total: 3,
    get add() {
      reads++;
      return function (a, b) { this.total += a + b; return this; };
    },
  };
  check(call("callMethod", receiver, "add", [4, 5]) === receiver &&
    receiver.total === 12 && reads === 1, "callMethod reads once and binds the receiver");
  try {
    call("callMethod", receiver, "total", []);
    throw new Error("non-callable property was accepted");
  } catch (error) {
    check(error instanceof TypeError, "native TypeError for a non-callable property");
  }

  const reason = { message: "no" };
  const settled = [];
  check(await call("onSettled", Promise.resolve(receiver),
    value => settled.push(value), value => settled.push(value)) === undefined, "fulfilled native chain");
  check(await call("onSettled", Promise.reject(reason),
    value => settled.push(value), value => settled.push(value)) === undefined, "rejected native chain");
  check(settled.length === 2 && settled[0] === receiver && settled[1] === reason,
    "DOM callbacks preserve exact fulfillment and rejection values");

  // Live signal preserves then(f, g), exact fulfillment/rejection values, and exact handler throws.
  const live = new AbortController();
  const liveSettled = [];
  check(await call("onSettledWithSignal", Promise.resolve(receiver), live.signal,
    value => liveSettled.push(["ok", value]), value => liveSettled.push(["err", value])) === undefined,
    "live signal fulfilled chain");
  check(await call("onSettledWithSignal", Promise.reject(reason), live.signal,
    value => liveSettled.push(["ok", value]), value => liveSettled.push(["err", value])) === undefined,
    "live signal rejected chain");
  check(liveSettled.length === 2 &&
    liveSettled[0][0] === "ok" && liveSettled[0][1] === receiver &&
    liveSettled[1][0] === "err" && liveSettled[1][1] === reason,
    "live signal onSettled preserves exact fulfillment and rejection values");

  const thrownFulfilled = { tag: "fulfilled-throw" };
  const thrownRejected = { tag: "rejected-throw" };
  for (const [label, signalOpt] of [
    ["no-signal", { kind: "none" }],
    ["live-signal", { kind: "some", value: live.signal }],
  ]) {
    const sawRejectedOnFulfilledThrow = [];
    try {
      await call("onSettledThrowing", Promise.resolve(receiver), signalOpt,
        true, thrownFulfilled, value => sawRejectedOnFulfilledThrow.push(value));
      throw new Error(label + " onFulfilled throw did not reject");
    } catch (error) {
      check(error === thrownFulfilled, label + " onFulfilled throw preserves exact JS value");
      check(sawRejectedOnFulfilledThrow.length === 0,
        label + " onRejected does not see errors thrown by onFulfilled");
    }
    const sawRejectedOnRejectedThrow = [];
    try {
      await call("onSettledThrowing", Promise.reject(reason), signalOpt,
        false, thrownRejected, value => sawRejectedOnRejectedThrow.push(value));
      throw new Error(label + " onRejected throw did not reject");
    } catch (error) {
      check(error === thrownRejected, label + " onRejected throw preserves exact JS value");
      check(sawRejectedOnRejectedThrow.length === 1 && sawRejectedOnRejectedThrow[0] === reason,
        label + " onRejected runs before rethrowing exact JS value");
    }
  }

  // Recover the chain, not the original transport rejection. Neither bridge
  // should read properties of a thrown value, even to construct an error.
  let inspected = 0;
  const opaque = { get message() { inspected++; throw Error("unexpected message read"); } };
  for (const thrown of [null, undefined, opaque]) {
    for (const fulfill of [true, false]) {
      const seen = [];
      const input = fulfill ? Promise.resolve(receiver) : Promise.reject(reason);
      const handled = call("onSettledThrowing", input, { kind: "some", value: live.signal },
        fulfill, thrown, value => seen.push(value));
      const recovered = call("onRejected", handled, live.signal, value => seen.push(value));
      check(await recovered === undefined, "recovery fulfills with undefined");
      check(seen.length === (fulfill ? 1 : 2) && seen.at(-1) === thrown &&
        (fulfill || seen[0] === reason), "original rejection and handler failure stay distinct");
    }
  }
  check(inspected === 0, "rejection reasons stay opaque");
  const [failed] = await Promise.allSettled([
    call("onRejected", Promise.reject(reason), live.signal, () => { throw thrownRejected; }),
  ]);
  check(failed.status === "rejected" && failed.reason === thrownRejected,
    "recovery cannot catch its own exception");

  // Already aborted signal skips both callbacks and fulfills with undefined.
  const alreadyAborted = new AbortController();
  alreadyAborted.abort();
  let abortedCalls = 0;
  const countAborted = () => { abortedCalls++; };
  const queued = new AbortController();
  const originalCall = runtime.callClosure;
  let entries = 0;
  runtime.callClosure = function (...args) {
    entries++;
    return originalCall.apply(this, args);
  };
  try {
    const success = call("onRejected", Promise.resolve(), live.signal, countAborted);
    const skipped = call("onRejected", Promise.reject(reason), alreadyAborted.signal, countAborted);
    const late = call("onRejected", Promise.reject(reason), queued.signal, countAborted);
    queued.abort();
    check((await Promise.all([success, skipped, late])).every(v => v === undefined),
      "success and cancelled recovery fulfill with undefined");
    check(entries === 0, "success and cancelled recovery never enter Lean");
    await call("onRejected", Promise.reject(reason), live.signal, () => {});
    check(entries === 1, "live recovery enters Lean exactly once");
  } finally {
    runtime.callClosure = originalCall;
  }
  check(await call("onSettledWithSignal", Promise.resolve(receiver), alreadyAborted.signal,
    countAborted, countAborted) === undefined, "already aborted fulfilled chain fulfills undefined");
  check(await call("onSettledWithSignal", Promise.reject(reason), alreadyAborted.signal,
    countAborted, countAborted) === undefined, "already aborted rejected chain fulfills undefined");
  check(abortedCalls === 0, "already aborted signal skips both onSettled callbacks");

  // Abort after registration and before settlement microtask (both already-settled and deferred).
  const beforeMicrotask = new AbortController();
  const deferredOk = Promise.withResolvers();
  const deferredErr = Promise.withResolvers();
  const pMicroOk = call("onSettledWithSignal", Promise.resolve(receiver), beforeMicrotask.signal,
    countAborted, countAborted);
  const pMicroErr = call("onSettledWithSignal", Promise.reject(reason), beforeMicrotask.signal,
    countAborted, countAborted);
  const pDefOk = call("onSettledWithSignal", deferredOk.promise, beforeMicrotask.signal,
    countAborted, countAborted);
  const pDefErr = call("onSettledWithSignal", deferredErr.promise, beforeMicrotask.signal,
    countAborted, countAborted);
  beforeMicrotask.abort();
  deferredOk.resolve(receiver);
  deferredErr.reject(reason);
  check((await Promise.all([pMicroOk, pMicroErr, pDefOk, pDefErr])).every(v => v === undefined),
    "abort before settlement microtask fulfills all chains with undefined");
  check(abortedCalls === 0, "abort before settlement microtask skips both onSettled callbacks");

  let actions = 0;
  const action = call("makeAction", () => { actions++; });
  check(action() === undefined && actions === 1, "DOM zero-argument action");

  // Public UI.addDismissLayer: nested Escape, outside press/focusin,
  // synchronous unregister, veto, preventDefault, remove, and abort edges.
  const dispatchEscape = (opts = {}) => {
    const ev = new KeyboardEvent("keydown", { key: "Escape", cancelable: true, bubbles: true, ...opts });
    document.dispatchEvent(ev);
    return ev;
  };
  const dispatchOutside = (target, type = "pointerdown") => {
    const ev = type === "focusin"
      ? new FocusEvent("focusin", { bubbles: true })
      : new PointerEvent("pointerdown", { bubbles: true });
    target.dispatchEvent(ev);
    return ev;
  };

  // 1. Nested Escape LIFO + repeat/composing/defaultPrevented filtering + preventDefault + DismissReason.
  const escEvents = [];
  const cBottom = new AbortController(), cTop = new AbortController();
  const rmBottom = call("addEscapeLayer", cBottom.signal, false, true, reason => escEvents.push("bottom:" + reason));
  const rmTop = call("addEscapeLayer", cTop.signal, true, true, reason => escEvents.push("top:" + reason));
  // Repeat and composing Escape are ignored by the shared stack.
  dispatchEscape({ repeat: true });
  dispatchEscape({ isComposing: true });
  same(escEvents, [], "repeat and composing Escape do not dismiss");
  // Already defaultPrevented Escape is ignored.
  const prePrevented = new KeyboardEvent("keydown", { key: "Escape", cancelable: true, bubbles: true });
  prePrevented.preventDefault();
  document.dispatchEvent(prePrevented);
  same(escEvents, [], "pre-prevented Escape does not dismiss");
  // First Escape closes only top and calls preventDefault inside onDismiss (.escape).
  const ev1 = dispatchEscape();
  check(ev1.defaultPrevented, "top onDismiss (.escape) preventDefault is observed");
  same(escEvents, ["top:escape"], "first Escape dismisses only topmost layer with escape reason");
  // Second Escape closes bottom and leaves defaultPrevented false.
  const ev2 = dispatchEscape();
  check(!ev2.defaultPrevented, "bottom onDismiss (.escape) does not preventDefault");
  same(escEvents, ["top:escape", "bottom:escape"], "second Escape dismisses next layer");
  // Extra Escape and idempotent remove are no-ops.
  dispatchEscape();
  rmTop();
  rmBottom();
  same(escEvents, ["top:escape", "bottom:escape"], "removed layers do not refire");

  // 2. onEscape returning false vetoes dismissal and keeps layer on top.
  const vetoEvents = [];
  const cUnder = new AbortController(), cVeto = new AbortController();
  call("addEscapeLayer", cUnder.signal, false, true, reason => vetoEvents.push("under:" + reason));
  const rmVeto = call("addEscapeLayer", cVeto.signal, false, false, reason => vetoEvents.push("veto:" + reason));
  dispatchEscape();
  same(vetoEvents, [], "onEscape returning false keeps layer open and blocks parent");
  rmVeto();
  dispatchEscape();
  same(vetoEvents, ["under:escape"], "after manual remove, parent receives Escape");
  cUnder.abort();
  cVeto.abort();

  // 3. Nested outside pointerdown + focusin, DismissReason provenance, synchronous focusin
  //    isolation during Escape (both parent protection and last-layer replacement), and reentrancy.
  const host = document.createElement("div");
  const outerBox = document.createElement("div");
  const innerBox = document.createElement("div");
  const outsideTarget = document.createElement("button");
  host.append(outerBox, innerBox, outsideTarget);
  document.body.append(host);
  try {
    const outsideLog = [];
    const cPanel = new AbortController(), cOuter = new AbortController(), cInner = new AbortController();
    call("addEscapeLayer", cPanel.signal, false, true, reason => outsideLog.push("panel:" + reason));
    call("addOutsideLayer", cOuter.signal, outerBox, null, reason => outsideLog.push("outer:" + reason));
    call("addOutsideLayer", cInner.signal, innerBox, null, reason => outsideLog.push("inner:" + reason));

    // Click inside innerBox: neither inner nor outer closes.
    dispatchOutside(innerBox, "pointerdown");
    same(outsideLog, [], "click inside inner closes nothing");

    // Click inside outerBox (outside innerBox): inner closes with outside reason, outer stays open.
    dispatchOutside(outerBox, "pointerdown");
    dispatchOutside(outerBox, "focusin");
    same(outsideLog, ["inner:outside"], "click inside outer closes inner once and stops at outer");

    // Reopen inner, then click completely outside: inner pops synchronously so the SAME
    // pointerdown also dismisses outer, stops at Escape-only panel, and focusin does not double-fire.
    const cInner2 = new AbortController();
    call("addOutsideLayer", cInner2.signal, innerBox, null, reason => outsideLog.push("inner2:" + reason));
    dispatchOutside(outsideTarget, "pointerdown");
    dispatchOutside(outsideTarget, "focusin");
    same(outsideLog, ["inner:outside", "inner2:outside", "outer:outside"],
      "outside click cascades synchronously across popovers, stops at Escape-only panel, no focusin double-fire");

    // Escape now dismisses the remaining Escape-only panel.
    dispatchEscape();
    same(outsideLog, ["inner:outside", "inner2:outside", "outer:outside", "panel:escape"],
      "Escape dismisses remaining panel");

    // Synchronous focusin inside onDismiss (.escape) focusing outsideTarget (outside BOTH child and parent)
    // must NOT dismiss the parent during Escape, while a later focusin DOES dismiss the parent.
    const focusLog = [];
    const cParentF = new AbortController(), cChildF = new AbortController();
    call("addOutsideLayer", cParentF.signal, outerBox, null, reason => focusLog.push("parent:" + reason));
    call("addOutsideLayer", cChildF.signal, innerBox, outsideTarget, reason => focusLog.push("child:" + reason));
    dispatchEscape();
    check(document.activeElement === outsideTarget, "Escape focus restoration moved focus to outsideTarget");
    same(focusLog, ["child:escape"], "synchronous focusin during Escape must not cascade to parent");
    dispatchOutside(outsideTarget, "focusin");
    same(focusLog, ["child:escape", "parent:outside"], "parent remains dismissible on later focusin");
    cParentF.abort(); cChildF.abort();

    // Last-layer Escape replacement: popping the last layer, registering a replacement, and focusing
    // outsideTarget during Escape must keep the replacement open, then a later focusin dismisses it.
    const replEscLog = [];
    const cLast = new AbortController(), cReplEsc = new AbortController();
    call("addOutsideLayer", cLast.signal, innerBox, null, reason => {
      replEscLog.push("last:" + reason);
      call("addOutsideLayer", cReplEsc.signal, innerBox, null, r => replEscLog.push("repl:" + r));
      outsideTarget.focus();
      dispatchOutside(outsideTarget, "focusin");
    });
    dispatchEscape();
    same(replEscLog, ["last:escape"], "replacement opened during last-layer Escape stays open across synchronous focusin");
    dispatchOutside(outsideTarget, "focusin");
    same(replEscLog, ["last:escape", "repl:outside"], "replacement closes on subsequent focusin");
    cLast.abort(); cReplEsc.abort();

    // Closing a group can abort another layer in the original event path.
    for (const type of ["pointerdown", "focusin"]) {
      const closed = [];
      const base = new AbortController(), group = new AbortController();
      call("addOutsideLayer", base.signal, outerBox, null, () => closed.push("base"));
      call("addOutsideLayer", group.signal, innerBox, null, () => closed.push("middle"));
      call("addOutsideLayer", group.signal, innerBox, null, () => {
        closed.push("top");
        group.abort();
      });
      dispatchOutside(outsideTarget, type);
      same(closed, ["top", "base"], type + " skips the cancelled middle layer");
      base.abort();
    }

    // Reentrant layer opened during onDismiss (.outside) is NOT dismissed by the same outside click
    // and protects the layer beneath it.
    const reentrantLog = [];
    const cBase = new AbortController(), cChild = new AbortController(), cRepl = new AbortController();
    call("addOutsideLayer", cBase.signal, outerBox, null, reason => reentrantLog.push("base:" + reason));
    call("addOutsideLayer", cChild.signal, innerBox, null, reason => {
      reentrantLog.push("child:" + reason);
      call("addOutsideLayer", cRepl.signal, innerBox, null, r => reentrantLog.push("replacement:" + r));
    });
    dispatchOutside(outsideTarget, "pointerdown");
    same(reentrantLog, ["child:outside"], "newly opened layer during onDismiss stops cascade and is not dismissed");
    dispatchEscape();
    same(reentrantLog, ["child:outside", "replacement:escape"], "replacement layer receives next Escape");
    cBase.abort(); cChild.abort(); cRepl.abort(); cPanel.abort(); cOuter.abort(); cInner.abort(); cInner2.abort();

    // Throwing in onEscape leaves layer registered and resets escapeDepth so later focusin dismisses it;
    // throwing in onDismiss leaves layer already unregistered and resets escapeDepth.
    const throwLog = [];
    const cThrowPred = new AbortController(), cThrowDismiss = new AbortController();
    const uncaught = [];
    const onError = ev => { ev.preventDefault(); uncaught.push(ev.error?.message ?? ev.message); };
    window.addEventListener("error", onError);
    try {
      call("addThrowingLayer", cThrowPred.signal, true, outsideTarget, r => throwLog.push("pred:" + r));
      dispatchEscape();
      same(throwLog, [], "throwing onEscape leaves layer open without calling onDismiss");
      dispatchOutside(outsideTarget, "focusin");
      same(throwLog, ["pred:outside"], "after throwing onEscape, escapeDepth resets and later focusin dismisses layer");

      call("addThrowingLayer", cThrowDismiss.signal, false, outsideTarget, r => throwLog.push("dismiss:" + r));
      dispatchEscape();
      dispatchEscape();
      dispatchOutside(outsideTarget, "focusin");
      same(throwLog, ["pred:outside"], "throwing onDismiss already unregistered layer so it never refires");
      check(uncaught.length >= 2, "expected thrown predicate and dismiss errors to surface");
    } finally {
      window.removeEventListener("error", onError);
      cThrowPred.abort(); cThrowDismiss.abort();
    }
  } finally {
    host.remove();
  }

  // 4. Already-aborted signal, abort before event, abort/remove during onEscape and during onOutside.
  const edgeLog = [];
  const abortedNow = new AbortController();
  abortedNow.abort();
  const rmAborted = call("addEscapeLayer", abortedNow.signal, false, true, r => edgeLog.push("already-aborted:" + r));
  rmAborted();
  dispatchEscape();
  same(edgeLog, [], "already aborted signal skips dismiss layer registration");

  const abortBefore = new AbortController();
  const rmAbortBefore = call("addEscapeLayer", abortBefore.signal, false, true, r => edgeLog.push("abort-before:" + r));
  abortBefore.abort();
  rmAbortBefore();
  dispatchEscape();
  same(edgeLog, [], "abort before Escape suppresses onDismiss and remove is safe after abort");

  const abortDuringEsc = new AbortController();
  call("addAbortDuringLayer", abortDuringEsc, true, () => edgeLog.push("abort-during-esc"));
  dispatchEscape();
  check(abortDuringEsc.signal.aborted, "abort during onEscape aborted controller");
  same(edgeLog, [], "abort during onEscape suppresses onDismiss");

  const abortDuringOut = new AbortController();
  call("addAbortDuringLayer", abortDuringOut, false, () => edgeLog.push("abort-during-out"));
  dispatchOutside(document.body, "pointerdown");
  check(abortDuringOut.signal.aborted, "abort during onOutside aborted controller");
  same(edgeLog, [], "abort during onOutside suppresses onDismiss");

  const selfRemoveEsc = new AbortController();
  call("addSelfRemoveLayer", selfRemoveEsc.signal, true, () => edgeLog.push("self-remove-esc"));
  dispatchEscape();
  same(edgeLog, [], "DismissLayer.remove during onEscape suppresses onDismiss");
  selfRemoveEsc.abort();

  const selfRemoveOut = new AbortController();
  call("addSelfRemoveLayer", selfRemoveOut.signal, false, () => edgeLog.push("self-remove-out"));
  dispatchOutside(document.body, "pointerdown");
  same(edgeLog, [], "DismissLayer.remove during onOutside suppresses onDismiss");
  selfRemoveOut.abort();
}

async function checkRetiredOnSettled(createRuntime) {
  function check(condition, message) {
    if (!condition) throw new Error(message);
  }
  const value = { kind: "ok" };
  const reason = { kind: "err" };
  let calls = 0;
  const unexpected = () => { calls++; };

  // Abort and dispose the runtime before the settlement microtask runs.
  const runtime = await createRuntime();
  const call = (name, ...args) => runtime.call("Vir.Fixtures.BrowserNavigation." + name, ...args);
  const alreadyAborted = new AbortController();
  alreadyAborted.abort();
  const beforeMicrotask = new AbortController();
  const deferredOk = Promise.withResolvers();
  const deferredErr = Promise.withResolvers();
  const pending = [
    call("onSettledWithSignal", Promise.resolve(value), alreadyAborted.signal, unexpected, unexpected),
    call("onSettledWithSignal", Promise.reject(reason), alreadyAborted.signal, unexpected, unexpected),
    call("onSettledWithSignal", Promise.resolve(value), beforeMicrotask.signal, unexpected, unexpected),
    call("onSettledWithSignal", Promise.reject(reason), beforeMicrotask.signal, unexpected, unexpected),
    call("onSettledWithSignal", deferredOk.promise, beforeMicrotask.signal, unexpected, unexpected),
    call("onSettledWithSignal", deferredErr.promise, beforeMicrotask.signal, unexpected, unexpected),
  ];
  beforeMicrotask.abort();
  runtime.dispose();
  deferredOk.resolve(value);
  deferredErr.reject(reason);
  const results = await Promise.all(pending);
  check(results.every(result => result === undefined),
    "aborted and retired onSettled chains fulfill with undefined");
  check(calls === 0, "aborted and retired onSettled never enters Lean callbacks");

  // Retiring the runtime before abort also skips callback entry and fulfills undefined.
  const retiredFirst = await createRuntime();
  const callRetired = (name, ...args) =>
    retiredFirst.call("Vir.Fixtures.BrowserNavigation." + name, ...args);
  const liveAfterDispose = new AbortController();
  const deferredOk2 = Promise.withResolvers();
  const deferredErr2 = Promise.withResolvers();
  const retiredPending = [
    callRetired("onSettledWithSignal", deferredOk2.promise, liveAfterDispose.signal, unexpected, unexpected),
    callRetired("onSettledWithSignal", deferredErr2.promise, liveAfterDispose.signal, unexpected, unexpected),
  ];
  retiredFirst.dispose();
  liveAfterDispose.abort();
  deferredOk2.resolve(value);
  deferredErr2.reject(reason);
  const retiredResults = await Promise.all(retiredPending);
  check(retiredResults.every(result => result === undefined),
    "disposed-then-aborted onSettled chains fulfill with undefined");
  // Retiring the runtime with a signal that stays live also exercises
  // callbackRetired, skips both callbacks, and fulfills with undefined.
  const retiredOnly = await createRuntime();
  const callRetiredOnly = (name, ...args) =>
    retiredOnly.call("Vir.Fixtures.BrowserNavigation." + name, ...args);
  const neverAborted = new AbortController();
  const deferredOk3 = Promise.withResolvers();
  const deferredErr3 = Promise.withResolvers();
  const retiredOnlyPending = [
    callRetiredOnly("onRejected", deferredErr3.promise, neverAborted.signal, unexpected),
    callRetiredOnly("onSettledWithSignal", deferredOk3.promise, neverAborted.signal, unexpected, unexpected),
    callRetiredOnly("onSettledWithSignal", deferredErr3.promise, neverAborted.signal, unexpected, unexpected),
  ];
  retiredOnly.dispose();
  check(!neverAborted.signal.aborted, "expected signal to remain unaborted");
  deferredOk3.resolve(value);
  deferredErr3.reject(reason);
  const retiredOnlyResults = await Promise.all(retiredOnlyPending);
  check(retiredOnlyResults.every(result => result === undefined),
    "disposed-without-abort onSettled chains fulfill with undefined");
  check(calls === 0, "disposed-without-abort onSettled never enters Lean callbacks");

  // Disposing a runtime with an external-AbortController dismiss layer detaches it
  // immediately and unblocks live layers underneath BEFORE the external controller aborts.
  const liveUnder = await createRuntime();
  const retiredDismiss = await createRuntime();
  const liveCtrl = new AbortController();
  const dismissCtrl = new AbortController();
  const liveEvents = [];
  let retiredDismissCalls = 0;
  try {
    const box = document.createElement("div");
    document.body.append(box);
    try {
      liveUnder.call("Vir.Fixtures.BrowserNavigation.addOutsideLayer",
        liveCtrl.signal, box, null, r => liveEvents.push("live1:" + r));
      retiredDismiss.call("Vir.Fixtures.BrowserNavigation.addEscapeLayer",
        dismissCtrl.signal, false, true, () => { retiredDismissCalls++; });
      retiredDismiss.dispose();
      check(!dismissCtrl.signal.aborted, "external controller stayed unaborted on runtime dispose");
      document.dispatchEvent(new KeyboardEvent("keydown", { key: "Escape", cancelable: true, bubbles: true }));
      check(retiredDismissCalls === 0, "disposed runtime dismiss layer never enters Lean");
      check(JSON.stringify(liveEvents) === JSON.stringify(["live1:escape"]),
        "disposing top external-signal runtime unblocks underlying live layer for Escape: " + JSON.stringify(liveEvents));

      // Also verify pointerdown unblocking on a second disposed top runtime.
      const retiredDismiss2 = await createRuntime();
      const dismissCtrl2 = new AbortController();
      liveUnder.call("Vir.Fixtures.BrowserNavigation.addOutsideLayer",
        liveCtrl.signal, box, null, r => liveEvents.push("live2:" + r));
      retiredDismiss2.call("Vir.Fixtures.BrowserNavigation.addEscapeLayer",
        dismissCtrl2.signal, false, true, () => { retiredDismissCalls++; });
      retiredDismiss2.dispose();
      document.body.dispatchEvent(new PointerEvent("pointerdown", { bubbles: true }));
      check(retiredDismissCalls === 0, "second disposed runtime dismiss layer never enters Lean");
      check(JSON.stringify(liveEvents) === JSON.stringify(["live1:escape", "live2:outside"]),
        "disposing top external-signal runtime unblocks underlying live layer for pointerdown: " + JSON.stringify(liveEvents));
      dismissCtrl2.abort();
    } finally {
      box.remove();
    }
  } finally {
    dismissCtrl.abort();
    liveCtrl.abort();
    liveUnder.dispose();
  }
}

const directory = await mkdtemp(join(tmpdir(), "vir-browser-navigation-"));
const server = createServer((_request, reply) => {
  reply.setHeader("Content-Type", "text/html");
  reply.end('<!doctype html><base href="/assets/"><title>VIR navigation smoke</title>');
});
let chromium;
let cdp;

try {
  const pkg = join(directory, "navigation.irpkg");
  const source = fileURLToPath(new URL("../../fixtures/runtime/BrowserNavigation.lean", import.meta.url));
  await generateIrPackage("BrowserNavigation", source, pkg, "marked");
  const report = await readFile(join(directory, "navigation.report.md"), "utf8");
  assert.doesNotMatch(report, / from `Init\.Data\.String(?:\.|\x60)/,
    "native string operations should not load Lean string IR");
  const [packageBytes, bundle] = await Promise.all([
    readFile(pkg),
    build({
      entryPoints: [fileURLToPath(new URL("../../web/src/vir-runtime.js", import.meta.url))],
      bundle: true, write: false, format: "iife", globalName: "virBrowserNavigation",
      platform: "browser", target: "chrome120",
    }),
  ]);

  await new Promise((resolve, reject) => server.once("error", reject).listen(0, "127.0.0.1", resolve));
  chromium = await launchChromium();
  cdp = await openChromiumPage(chromium);
  for (const profile of ["vir-upstream.wasm", "vir-upstream.dev.wasm"]) {
    await navigate(cdp, "http://127.0.0.1:" + server.address().port + "/page?profile=" + profile);
    await evaluate(cdp, bundle.outputFiles[0].text + "\nvoid 0;");
    const wasm = await readFile(new URL("../../web/public/" + profile, import.meta.url));
    const result = await evaluate(cdp, `(async () => {
      const bytes = encoded => Uint8Array.from(atob(encoded), c => c.charCodeAt(0));
      const createRuntime = () => virBrowserNavigation.createVirRuntime({
        wasmBytes: bytes("${wasm.toString("base64")}"),
        irPackageSet: [bytes("${packageBytes.toString("base64")}")],
      });
      try {
        const runtime = await createRuntime();
        try { await (${checkNavigation})(runtime); }
        finally { runtime.dispose(); }
        await (${checkRetiredOnSettled})(createRuntime);
        return { ok: true };
      } catch (error) { return { ok: false, error: error.stack ?? String(error) }; }
    })()`);
    assert.equal(result.ok, true, `${profile}: ${result.error}`);
    console.log(`Chromium browser navigation and string APIs passed on ${profile}`);
  }
} finally {
  cdp?.close();
  await chromium?.close();
  if (server.listening) await new Promise(resolve => server.close(resolve));
  await rm(directory, { recursive: true, force: true });
}
