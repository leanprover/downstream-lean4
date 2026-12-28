/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0 license. */
import * as React from "react";
import { createPortal } from "react-dom";
import { createRoot } from "react-dom/client";
import { renderToString } from "react-dom/server";
import { createBrowserHostBindings } from "../../web/src/vir-host-bindings.js";
import { createBrowserReactHostBindings } from "../../web/src/vir-react-host-bindings.js";
import { createVirRuntime } from "../../web/src/vir-runtime.js";

function check(ok, message) {
  if (!ok) throw new Error(message);
}

async function until(test, message) {
  const end = performance.now() + 4000;
  while (!test()) {
    check(performance.now() < end, message);
    await new Promise(resolve => requestAnimationFrame(resolve));
  }
}

function key(target, key, options) {
  return target.dispatchEvent(new KeyboardEvent("keydown", {
    key, bubbles: true, cancelable: true, ...options,
  }));
}

export async function checkInteractions(wasmBytes, packageBytes) {
  const trackedTypes = new Set([
    "keydown", "focusin", "pointerdown", "pointerup", "pointercancel",
    "pointerenter", "pointerleave", "scroll", "resize",
  ]);
  const listenerRecords = [];
  const eventTarget = EventTarget.prototype;
  const nativeAdd = eventTarget.addEventListener;
  const nativeRemove = eventTarget.removeEventListener;
  const captureOf = options => typeof options === "boolean" ? options : Boolean(options?.capture);
  eventTarget.addEventListener = function (type, listener, options) {
    const result = nativeAdd.call(this, type, listener, options);
    if (trackedTypes.has(type) && !listenerRecords.some(record =>
      record.target === this && record.type === type && record.listener === listener &&
      record.capture === captureOf(options))) {
      // Native abort removes a listener without calling removeEventListener.
      const record = { target: this, type, listener, capture: captureOf(options) };
      if (!options?.signal?.aborted) listenerRecords.push(record);
      options?.signal?.addEventListener("abort", () => {
        const index = listenerRecords.indexOf(record);
        if (index !== -1) listenerRecords.splice(index, 1);
      }, { once: true });
    }
    return result;
  };
  eventTarget.removeEventListener = function (type, listener, options) {
    const result = nativeRemove.call(this, type, listener, options);
    const index = listenerRecords.findIndex(record =>
      record.target === this && record.type === type && record.listener === listener &&
      record.capture === captureOf(options));
    if (index !== -1) listenerRecords.splice(index, 1);
    return result;
  };
  const nativeSetInterval = globalThis.setInterval;
  const nativeClearInterval = globalThis.clearInterval;
  const activeIntervals = new Set();
  globalThis.setInterval = function (...args) {
    const token = nativeSetInterval.apply(this, args);
    activeIntervals.add(token);
    return token;
  };
  globalThis.clearInterval = function (token) {
    activeIntervals.delete(token);
    return nativeClearInterval.call(this, token);
  };
  const resizeObserverDescriptor = Object.getOwnPropertyDescriptor(globalThis, "ResizeObserver");
  const NativeResizeObserver = globalThis.ResizeObserver;
  const activeObservers = new Set();
  globalThis.ResizeObserver = class extends NativeResizeObserver {
    constructor(...args) {
      super(...args);
      activeObservers.add(this);
    }
    disconnect() {
      try { return super.disconnect(); }
      finally { activeObservers.delete(this); }
    }
  };
  const runtime = await createVirRuntime({
    wasmBytes, irPackageSet: [packageBytes],
    defaultHostBindings: () => createBrowserHostBindings({
      reactHostBindings: createBrowserReactHostBindings,
    }),
  });
  const h = React.createElement;
  const host = document.createElement("div"), outside = document.createElement("button");
  const target = document.createElement("div");
  let committed, root, observedKey, sharedPressState, blurSawPress;
  let effectRoot = null;
  const effectHost = document.createElement("div");
  const closes = [];
  const pointerListenerCount = type => listenerRecords.filter(record =>
    record.target === document && record.type === type && record.capture).length;
  const listenersFor = target => listenerRecords.filter(record => record.target === target);
  const listenersSince = (target, snapshot) => listenersFor(target)
    .filter(record => !snapshot.has(record));
  const listenerSummary = target => listenersFor(target)
    .map(({ type, capture }) => type + (capture ? ":capture" : ""));
  function Sample({ revision, open = false, items, portal = true }) {
    const group = React.useRef(null), anchor = React.useRef(null), popup = React.useRef(null);
    const pressState = React.useRef(false);
    runtime.call("Vir.Fixtures.ReactPortalPrefix.useInteractions",
      group, anchor, popup, pressState, open, () => closes.push(revision));
    React.useEffect(() => { sharedPressState = pressState; committed = revision; });
    const popupNode = open && h(revision === "replace-popup" ? "aside" : "div", {
      ref: popup, "data-test-popup": "", style: { width: 140, height: 54, maxHeight: 180 },
    }, h("span", null, "selectable"), h("button", null, "nested"));
    const popupTree = portal && popupNode ? createPortal(popupNode, target) : popupNode;
    return h(React.Fragment, null, h("div", { ref: group, onKeyDown: e => {
        observedKey = runtime.call("Vir.Fixtures.ReactPortalPrefix.normalizedKey", e);
      },
      onBlurCapture: () => { blurSawPress = pressState.current; } },
      ...items.map(name => h("span", { key: name, "data-item": name,
        ref: name === "a" ? anchor : null }, name)),
      h("input")),
      popupTree);
  }
  const subscriptions = [], deliveries = [];
  const report = value => deliveries.push(value);
  function subscribe(listener) {
    const entry = { listener, releases: 0 };
    subscriptions.push(entry);
    listener(entry);
    return () => {
      entry.releases++;
      listener({ late: true });
    };
  }
  function Tick() {
    runtime.call("Vir.Fixtures.ReactPortalPrefix.useLiveTick");
    return null;
  }
  function EffectSample({ source, ticking }) {
    runtime.call("Vir.Fixtures.ReactPortalPrefix.useSubscription", source, report);
    return ticking ? h(Tick) : null;
  }
  const renderEffects = (source = subscribe, ticking = true) => React.act(async () => {
    effectRoot.render(h(React.StrictMode, null, h(EffectSample, { source, ticking })));
  });
  function checkSubscriptions(active) {
    check(subscriptions.length === deliveries.length &&
      subscriptions.every((entry, i) => deliveries[i] === entry &&
        entry.releases === (active && i === subscriptions.length - 1 ? 0 : 1)),
      "expected a single synchronous delivery per subscription and one release per cleanup");
  }
  // Dispatch from the parent layout effect, after Sample commits and before
  // passive effects. Waiting for the next frame would hide missed input.
  function Parent({ onCommit, children }) {
    React.useLayoutEffect(() => { onCommit?.(); });
    return children;
  }
  async function render(revision, open = false, items = ["a", "b", "c"], onCommit, portal = true) {
    root.render(h(React.StrictMode, null, h(Parent, { onCommit }, h(Sample, { revision, open, items, portal }))));
    await until(() => committed === revision, "missing commit " + revision);
  }
  try {
    const component = value => runtime.call("Vir.Fixtures.ReactPortalPrefix.component", value);
    for (const candidate of [Sample, React.memo(Sample), React.forwardRef(() => null),
      React.lazy(() => Promise.resolve({ default: Sample }))]) {
      check(component(candidate) === candidate, "component identity changed across Lean");
    }
    for (const value of ["div", h(Sample), { $$typeof: Symbol("react.memo") }]) {
      check(component(value) === null, "accepted an invalid component");
    }
    const html = renderToString(h(Sample, { revision: 0, items: ["a"] }));
    check(html.includes("data-item") && !/tabindex/i.test(html), "server rendering ran a DOM effect");
    host.style.cssText = "position:fixed;right:4px;bottom:4px;width:95px;height:36px;overflow:auto";
    document.body.append(host, target, outside);
    root = createRoot(host);
    await render(1);
    // React installs its delegated handlers on the first commit. Keep those
    // outside the hook-owned teardown assertions below.
    const normalListenerBaseline = new Set(listenerRecords);
    const [a, b, c] = host.querySelectorAll("[data-item]");
    const stops = () => host.querySelectorAll('[tabindex="0"]');
    check(stops().length === 1 && stops()[0] === a, "one initial tab stop");
    a.focus();
    for (const flag of ["altKey", "ctrlKey", "metaKey", "shiftKey", "isComposing"]) {
      check(key(a, "ArrowRight", { [flag]: true }) && document.activeElement === a,
        "roving focus stole " + flag);
    }
    const prevented = new KeyboardEvent("keydown", {
      key: "ArrowRight", bubbles: true, cancelable: true,
    });
    prevented.preventDefault();
    a.dispatchEvent(prevented);
    check(document.activeElement === a, "roving focus moved after preventDefault");
    check(key(a, "Esc") && observedKey === "Escape", "Lean missed React key normalization");
    check(key(a, "ArrowLeft"), "consumed an arrow at the boundary");
    check(!key(a, "ArrowRight") && document.activeElement === b, "arrow navigation");
    check(observedKey === "ArrowRight", "React parent did not see the arrow");
    check(key(b, "Enter"), "caller owns activation");
    let writes = 0;
    const observer = new MutationObserver(records => { writes += records.length; });
    observer.observe(host, { subtree: true, attributes: true, attributeFilter: ["tabindex"] });
    await render(2);
    writes += observer.takeRecords().length;
    observer.disconnect();
    check(writes === 0, "unchanged items rewrote tabindex");
    check(stops().length === 1 && stops()[0] === b && document.activeElement === b, "lost focus or Tab stop on edit");
    check(!key(b, "End", { repeat: true }) && document.activeElement === c,
      "repeated End still navigates");
    check(observedKey === undefined, "native repeat flag was lost");
    b.focus();
    check(stops().length === 1 && stops()[0] === b, "direct focus did not move the stop");
    key(b, "Home");
    check(document.activeElement === a, "Home");
    check(key(host.querySelector("input"), "ArrowLeft"), "nested input lost its arrow key");

    await render(3, true);
    let popup = target.firstElementChild, button = popup.querySelector("button");
    check(["pointerdown", "pointerup", "pointercancel"].every(type => pointerListenerCount(type) === 1),
      "useDismiss must reuse one document capture listener per pointer event");
    const box = () => popup.getBoundingClientRect();
    await until(() => box().bottom <= a.getBoundingClientRect().top && box().right <= innerWidth,
      "popup must flip above the anchor and stay in the viewport");
    check(box().left >= 0 && box().top >= 0 && getComputedStyle(popup).position === "fixed", "portal placement");
    const top = box().top;
    host.firstElementChild.style.paddingBottom = "150px";
    host.scrollTop = 6;
    await until(() => box().top < top - 4, "popup did not follow nested scrolling");
    const left = box().left;
    popup.style.width = "190px";
    await until(() => box().left < left - 40, "popup did not react to its size change");
    popup.style.height = "150vh";
    await until(() => box().top >= 0 && box().bottom <= a.getBoundingClientRect().top,
      "oversized popup covered its trigger");
    check(box().height <= 180, "lost the authored height limit");
    popup.style.height = "54px";
    await until(() => box().bottom <= a.getBoundingClientRect().top &&
      box().bottom >= a.getBoundingClientRect().top - 9, "popup did not shrink");

    // The parent blur runs after VIR's capture listener and can retain the
    // popup while focus transfers during text selection.
    a.focus();
    const selectable = popup.firstElementChild;
    selectable.dispatchEvent(new PointerEvent("pointerdown", { bubbles: true }));
    check(sharedPressState.current, "popup press state was not published on pointerdown");
    button.focus();
    check(blurSawPress === true, "parent blur missed popup press during selection");
    selectable.dispatchEvent(new PointerEvent("pointerup", { bubbles: true }));
    check(!sharedPressState.current, "popup press state survived pointerup");
    selectable.dispatchEvent(new PointerEvent("pointerdown", { bubbles: true }));
    selectable.dispatchEvent(new PointerEvent("pointercancel", { bubbles: true }));
    check(!sharedPressState.current, "popup press state survived pointercancel");

    target.tabIndex = -1;
    let released = false;
    const onRelease = () => {
      released = true;
      window.removeEventListener("pointerup", onRelease);
    };
    window.addEventListener("pointerup", onRelease);
    globalThis.dragSelection(JSON.stringify({
      anchor: a.getBoundingClientRect(), popup: box(), text: popup.firstElementChild.getBoundingClientRect(),
    }));
    await until(() => released, "missing pointer release");
    await new Promise(resolve => setTimeout(resolve, 220));
    check(window.getSelection().toString().includes("selectable") && !closes.length,
      "dragging out of the popup dismissed the selection");
    window.getSelection().removeAllRanges();

    await render(4, true, ["a", "c"]);
    check(host.querySelector("[data-item]") === a && target.firstElementChild === popup, "remounted on edit");
    check(["pointerdown", "pointerup", "pointercancel"].every(type => pointerListenerCount(type) === 1),
      "rerender added duplicate document pointer listeners");
    button.focus();
    popupEvent("pointerleave");
    await new Promise(resolve => setTimeout(resolve, 220));
    check(!closes.length, "pointer exit dismissed a focused popup");
    check(key(button, "Escape", { isComposing: true }) && !closes.length, "dismissed during IME composition");
    const preventEscapeOnce = event => {
      event.preventDefault();
      button.removeEventListener("keydown", preventEscapeOnce);
    };
    button.addEventListener("keydown", preventEscapeOnce);
    key(button, "Escape");
    check(!closes.length && document.activeElement === button, "ignored nested control");
    check(!key(button, "Escape"), "popup Escape must be handled");
    check(closes.join() === "4" && document.activeElement === a, "Escape must use latest callback and restore focus");
    popup.firstElementChild.dispatchEvent(new PointerEvent("pointerdown", { bubbles: true }));
    check(sharedPressState.current, "popup press state did not set before replacement");
    await render("replace-popup", true, ["a", "c"]);
    check(target.firstElementChild !== popup && target.firstElementChild.tagName === "ASIDE",
      "popup replacement fixture did not replace the node");
    check(!sharedPressState.current, "replaced popup retained its press state");
    popup = target.firstElementChild;
    button = popup.querySelector("button");
    await render(5);
    check(!sharedPressState.current, "closing the popup retained its press state");
    check(["pointerdown", "pointerup", "pointercancel"].every(type => pointerListenerCount(type) === 0),
      "closing left document pointer listeners registered");
    check(!popup.style.position && popup.style.maxHeight === "180px", "popup styles survived close");

    await render("inline-open", true, undefined, undefined, false);
    const inlinePopup = host.querySelector("[data-test-popup]");
    check(inlinePopup && !target.firstElementChild, "inline popup fixture did not render inline");
    check(["pointerdown", "pointerup", "pointercancel"].every(type => pointerListenerCount(type) === 1),
      "inline popup installed duplicate document pointer listeners");
    inlinePopup.firstElementChild.dispatchEvent(new PointerEvent("pointerdown", { bubbles: true }));
    check(sharedPressState.current, "inline popup did not publish its press state");
    inlinePopup.firstElementChild.dispatchEvent(new PointerEvent("pointercancel", { bubbles: true }));
    check(!sharedPressState.current, "inline popup press state survived pointercancel");
    await render("inline-close", false, undefined, undefined, false);
    check(["pointerdown", "pointerup", "pointercancel"].every(type => pointerListenerCount(type) === 0),
      "closing inline popup left document pointer listeners registered");
    outside.focus();
    let editorEscape;
    await render(6, true, undefined, () => { editorEscape = key(outside, "Escape"); });
    check(editorEscape, "an unrelated editor owns its Escape");
    check(closes.join() === "4,6" && document.activeElement === outside, "pointer popup stole focus");
    await render(7);
    a.focus();
    await render(8, true);
    outside.dispatchEvent(new PointerEvent("pointerdown", { bubbles: true }));
    await render(9, true);
    outside.focus();
    check(closes.join() === "4,6,8", "one outside interaction must dismiss once");
    await render(10);
    await render(11, true);
    a.dispatchEvent(new PointerEvent("pointerleave"));
    popupEvent("pointerenter");
    await new Promise(resolve => setTimeout(resolve, 220));
    check(closes.join() === "4,6,8", "pointer crossing the gap closed the popup");
    // Finishing a selection inside and then leaving is ordinary pointer exit.
    const text = target.firstElementChild.firstElementChild;
    const range = document.createRange();
    range.selectNodeContents(text);
    window.getSelection().addRange(range);
    for (const type of ["pointerdown", "pointerup"]) {
      text.dispatchEvent(new PointerEvent(type, { bubbles: true }));
    }
    popupEvent("pointerleave");
    await render(12, true);
    await until(() => closes.at(-1) === 12, "leaving both regions did not dismiss");
    window.getSelection().removeAllRanges();
    await render(13);
    host.querySelector('[data-item="b"]').focus();
    await render(14, false, ["a", "c"]);
    check(stops().length === 1 && stops()[0] === a, "removed item left no Tab stop");
    await render("replace", false, ["a", "d"]);
    const d = host.querySelector('[data-item="d"]');
    a.focus();
    key(a, "ArrowRight");
    check(document.activeElement === d && !c.hasAttribute("tabindex"), "missed same-length replacement");
    await render("reorder", false, ["d", "a"]);
    check(document.activeElement === d && stops().length === 1 && stops()[0] === d, "lost reordered stop");
    key(d, "ArrowRight");
    check(document.activeElement === a, "stale order after edit");
    await render(15, true, undefined, () => {
      target.querySelector("button").focus();
      outside.focus();
    });
    check(closes.join() === "4,6,8,12,15", "moving focus outside did not dismiss");
    await render(16);
    await render(17, true);
    popupEvent("pointerleave");
    target.firstElementChild.firstElementChild.dispatchEvent(new PointerEvent("pointerdown", { bubbles: true }));
    check(sharedPressState.current, "press state did not set before teardown");
    const normalGroup = host.firstElementChild;
    const normalPopup = target.firstElementChild;
    root.unmount();
    root = null;
    await until(() => !target.childElementCount, "portal survived unmount");
    check(!sharedPressState.current, "teardown retained popup press state");
    check(["pointerdown", "pointerup", "pointercancel"].every(type => pointerListenerCount(type) === 0),
      "teardown left document pointer listeners registered");
    key(outside, "Escape");
    await new Promise(resolve => setTimeout(resolve, 220));
    check(closes.join() === "4,6,8,12,15", "listener or timer survived unmount");
    check(!a.hasAttribute("tabindex"), "roving focus did not restore tabindex on normal unmount");
    check(listenersFor(normalGroup).length === 0 && listenersFor(normalPopup).length === 0 &&
      listenersSince(document, normalListenerBaseline).length === 0 &&
      listenersSince(window, normalListenerBaseline).length === 0,
      "normal unmount left a hook-owned DOM listener: " + JSON.stringify({
        group: listenerSummary(normalGroup),
        popup: listenerSummary(normalPopup),
        document: listenersSince(document, normalListenerBaseline)
          .map(({ type, capture }) => type + (capture ? ":capture" : "")),
        window: listenersSince(window, normalListenerBaseline)
          .map(({ type, capture }) => type + (capture ? ":capture" : "")),
      }));
    check(activeObservers.size === 0, "normal unmount left a ResizeObserver");
    check(!normalPopup.style.position && !normalPopup.style.left && !normalPopup.style.top &&
      normalPopup.style.maxHeight === "180px" && !normalPopup.style.overflowX,
      "normal unmount did not restore popup styles");

    await checkPortalOptions();

    document.body.append(effectHost);
    effectRoot = createRoot(effectHost);
    await renderEffects();
    check(activeIntervals.size === 1, "StrictMode should leave one live Tamagotchi tick");
    check(subscriptions.length === 2, "StrictMode did not replay the subscription");
    await renderEffects();
    check(subscriptions.length === 2, "stable dependencies resubscribed");
    const next = {};
    subscriptions[1].listener(next);
    check(deliveries.pop() === next, "lost a notification after setup");
    await renderEffects(listener => subscribe(listener));
    check(subscriptions.length === 3, "a changed source did not resubscribe");
    subscriptions[1].listener({ stale: true });
    checkSubscriptions(true);
    await React.act(async () => effectRoot.unmount());
    checkSubscriptions(false);
    check(activeIntervals.size === 0, "normal unmount left an interval");
    effectRoot = createRoot(effectHost);
    await renderEffects();
    check(activeIntervals.size === 1, "tick remount did not install one interval");
    checkSubscriptions(true);

    root = createRoot(host);
    const retiredListenerBaseline = new Set(listenerRecords);
    await render("retiring", true);
    const retiredGroup = host.firstElementChild;
    const retiredAnchor = retiredGroup.querySelector("[data-item]");
    const retiredPopup = target.firstElementChild;
    check(listenersFor(retiredGroup).length >= 2 && listenersFor(retiredPopup).length >= 3 &&
      listenersSince(document, retiredListenerBaseline).length >= 6 &&
      listenersSince(window, retiredListenerBaseline).length >= 4,
      "teardown fixture did not attach all three interaction hooks");
    check(activeObservers.size === 1, "floating hook did not attach its ResizeObserver");
    // React owns the Lean cleanup. Leave only the explicitly cancellable
    // subscription and interaction hooks mounted for provider-first teardown.
    await renderEffects(subscribe, false);
    check(activeIntervals.size === 0, "removing the tick did not run its Lean cleanup");
    checkSubscriptions(true);
    runtime.dispose();
    subscriptions.at(-1).listener({ retired: true });
    checkSubscriptions(false);
    const teardownErrors = [];
    for (const ownedRoot of [root, effectRoot]) {
      try {
        await React.act(async () => ownedRoot.unmount());
      } catch (error) {
        teardownErrors.push(...(error.errors ?? [error]).map(cause => String(cause)));
      }
    }
    root = null;
    effectRoot = null;
    const lateErrors = [];
    const onLateError = event => {
      lateErrors.push(event.message);
      event.preventDefault();
    };
    window.addEventListener("error", onLateError);
    retiredGroup.dispatchEvent(new FocusEvent("focusin", { bubbles: true }));
    retiredPopup.dispatchEvent(new PointerEvent("pointerdown", { bubbles: true }));
    document.dispatchEvent(new PointerEvent("pointerup", { bubbles: true }));
    window.dispatchEvent(new Event("resize"));
    await new Promise(resolve => setTimeout(resolve, 0));
    window.removeEventListener("error", onLateError);
    check(teardownErrors.length === 0,
      "runtime-first React cleanup entered retired Lean: " + teardownErrors.join("; "));
    check(lateErrors.length === 0,
      "post-retirement dispatch entered retired Lean: " + lateErrors.join("; "));
    check(listenersFor(retiredGroup).length === 0 && listenersFor(retiredPopup).length === 0 &&
      listenersSince(document, retiredListenerBaseline).length === 0 &&
      listenersSince(window, retiredListenerBaseline).length === 0,
      "runtime-first disposal left hook-owned DOM listeners: " + JSON.stringify({
        group: listenerSummary(retiredGroup),
        popup: listenerSummary(retiredPopup),
        document: listenersSince(document, retiredListenerBaseline)
          .map(({ type, capture }) => type + (capture ? ":capture" : "")),
        window: listenersSince(window, retiredListenerBaseline)
          .map(({ type, capture }) => type + (capture ? ":capture" : "")),
      }));
    check(activeObservers.size === 0, "runtime-first disposal left a ResizeObserver");
    check(activeIntervals.size === 0, "runtime-first disposal left an interval");
    checkSubscriptions(false);
    check(!retiredAnchor.hasAttribute("tabindex"), "runtime-first cleanup did not restore tabindex");
    check(!retiredPopup.style.position && !retiredPopup.style.left && !retiredPopup.style.top &&
      retiredPopup.style.maxHeight === "180px" && !retiredPopup.style.overflowX,
      "runtime-first cleanup did not restore popup styles");
    effectHost.remove();

    function popupEvent(type) {
      target.firstElementChild.dispatchEvent(new PointerEvent(type));
    }

    async function checkPortalOptions() {
      let testRoot, revision = 0, committed = 0;
      const nestedTarget = document.createElement("div");
      const dismissed = [];
      document.body.append(nestedTarget);
      function Layer({ id, active, pointer, destination, children }) {
        const anchor = React.useRef(null), popup = React.useRef(null);
        const pressState = React.useRef(false);
        runtime.call("Vir.Fixtures.ReactPortalPrefix.usePortalInteractions",
          anchor, popup, pressState, active, pointer, true, () => dismissed.push(id));
        return h(React.Fragment, null, h("button", { id: id + "-anchor", ref: anchor }, id),
          active && createPortal(h("div", { id: id + "-popup", ref: popup },
            children || h("button", { id: id + "-focus" }, "inside")), destination));
      }
      function Commit({ children, revision }) {
        React.useLayoutEffect(() => { committed = revision; });
        return children;
      }
      async function show(tree) {
        const next = ++revision;
        testRoot.render(h(Commit, { revision: next }, tree));
        await until(() => committed === next, "portal commit");
      }
      const layer = (id, active, pointer = false, destination = target, children) =>
        h(Layer, { key: id, id, active, pointer, destination }, children);
      try {
        testRoot = createRoot(host);
        await show(layer("pointer", false, true));
        const anchor = host.querySelector("#pointer-anchor");
        anchor.focus();
        await show(layer("pointer", true, true));
        await until(() => target.querySelector("#pointer-popup"), "pointer popup opened");
        await until(() => getComputedStyle(target.firstElementChild).position === "fixed",
          "floating listeners did not attach");
        anchor.dispatchEvent(new PointerEvent("pointerenter"));
        await new Promise(resolve => setTimeout(resolve, 200));
        check(!dismissed.length, "pointer entry did not cancel the opening timeout");
        anchor.dispatchEvent(new PointerEvent("pointerleave"));
        await until(() => dismissed.includes("pointer"), "focused pointer exit stayed open");
        check(document.activeElement === anchor, "pointer exit stole focus");

        await show(layer("initial", false, true));
        host.querySelector("#initial-anchor").focus();
        await show(layer("initial", true, true));
        await until(() => dismissed.includes("initial"), "already-left focused pointer popup stayed open");
        check(document.activeElement === host.querySelector("#initial-anchor"), "initial exit stole focus");

        await show(layer("keyboard", false));
        const trigger = host.querySelector("#keyboard-anchor");
        trigger.focus();
        await show(layer("keyboard", true));
        await until(() => target.firstElementChild.style.position === "fixed", "missing keyboard popup");
        trigger.dispatchEvent(new PointerEvent("pointerleave"));
        await new Promise(resolve => setTimeout(resolve, 200));
        check(!dismissed.includes("keyboard"), "pointer exit dismissed a keyboard preview");
        const focus = target.querySelector("#keyboard-focus");
        focus.focus();
        check(key(focus, "Escape", { isComposing: true }), "composing Escape was consumed");
        check(key(focus, "Escape", { repeat: true }), "repeated Escape was consumed");
        check(!key(focus, "Escape"), "popup Escape was not consumed");
        check(document.activeElement === host.querySelector("#keyboard-anchor"), "Escape did not restore focus");

        await show(layer("editor", false));
        outside.focus();
        await show(layer("editor", true));
        check(["pointerdown", "pointerup", "pointercancel"].every(type => pointerListenerCount(type) === 1),
          "portal popup installed duplicate document pointer listeners");
        let hostWouldClose;
        const observe = event => { if (event.key === "Escape") hostWouldClose = !event.defaultPrevented; };
        document.addEventListener("keydown", observe);
        check(!key(outside, "Escape"), "editor Escape was not consumed");
        document.removeEventListener("keydown", observe);
        check(hostWouldClose === false && document.activeElement === outside, "editor Escape reached host or stole focus");
        check(key(outside, "Escape"), "closing tooltip kept the next Escape");

        const nested = (outer, inner) => layer("outer", outer, false, target,
          layer("inner", inner, false, nestedTarget));
        await show(nested(true, false));
        await show(nested(true, true));
        check(["pointerdown", "pointerup", "pointercancel"].every(type => pointerListenerCount(type) === 2),
          "nested portals must each reuse one capture listener per popup");
        const inner = nestedTarget.querySelector("#inner-focus");
        inner.focus();
        check(!dismissed.includes("outer"), "focus inside a child portal dismissed the parent");
        check(!key(inner, "Escape"), "topmost inner Escape was not consumed");
        check(dismissed.at(-1) === "inner", "Escape dismissed the outer layer too");
        check(document.activeElement === target.querySelector("#inner-anchor"), "inner Escape did not restore focus");
        await show(nested(true, false));
        check(!key(target.querySelector("#inner-anchor"), "Escape"), "outer Escape was not consumed");
        check(dismissed.at(-1) === "outer", "second Escape did not dismiss the outer layer");
        check(document.activeElement === host.querySelector("#outer-anchor"), "outer Escape did not restore focus");
        await show(nested(false, false));
        check(["pointerdown", "pointerup", "pointercancel"].every(type => pointerListenerCount(type) === 0),
          "closing nested portals left document pointer listeners registered");
        await show(nested(true, false));
        await show(nested(true, true));
        target.querySelector("#outer-popup").dispatchEvent(new PointerEvent("pointerdown", { bubbles: true }));
        check(dismissed.join() === "pointer,initial,keyboard,editor,inner,outer,inner",
          "press inside the parent should dismiss only the child: " + dismissed.join(","));
        await show(nested(true, false));
        await show(nested(true, true));
        document.body.dispatchEvent(new PointerEvent("pointerdown", { bubbles: true }));
        check(dismissed.join() === "pointer,initial,keyboard,editor,inner,outer,inner,inner,outer",
          "outside press should dismiss both layers, inner first: " + dismissed.join(","));
        // A child layout effect may move focus before its parent publishes
        // this render's callback. The existing layer must still dismiss once.
        function MoveFocus() {
          React.useLayoutEffect(() => { outside.focus(); }, []);
          return null;
        }
        const moving = { key: "moving", active: true, pointer: false, destination: target };
        await show(h(Layer, { ...moving, id: "previous" }));
        host.querySelector("#previous-anchor").focus();
        const beforeMove = dismissed.length;
        await show(h(Layer, { ...moving, id: "next" }, h(MoveFocus)));
        check(document.activeElement === outside, "child layout effect did not move focus");
        check(dismissed.slice(beforeMove).join() === "previous",
          "child layout focus change must invoke the previous committed callback once");

        await show(nested(false, false));

        // A DOM UI.addDismissLayer underneath a UI.React.useDismiss popup
        // shares the exact same per-document stack (VBP panel + Cast popup pattern).
        const panelCtrl = new AbortController();
        const crossLog = [];
        const rmPanel = runtime.call("Vir.Fixtures.ReactPortalPrefix.addEscapeDismissLayer",
          panelCtrl.signal, () => crossLog.push("dom-panel"));
        const beforeCross = dismissed.length;
        await show(nested(true, false));
        // Outside press closes the React popup and stops at the Escape-only DOM panel.
        document.body.dispatchEvent(new PointerEvent("pointerdown", { bubbles: true }));
        check(dismissed.slice(beforeCross).join() === "outer" && crossLog.length === 0,
          "outside press should dismiss React popup and leave Escape-only DOM panel open");
        await show(nested(false, false));
        // Reopen React popup on top of DOM panel: first Escape closes only React popup,
        // second Escape closes DOM panel.
        const beforeCrossEsc = dismissed.length;
        await show(nested(true, false));
        key(outside, "Escape");
        check(dismissed.slice(beforeCrossEsc).join() === "outer" && crossLog.length === 0,
          "first Escape should dismiss topmost React popup, not DOM panel beneath");
        await show(nested(false, false));
        key(outside, "Escape");
        check(crossLog.join() === "dom-panel",
          "second Escape should dismiss underlying DOM panel");
        rmPanel();
        panelCtrl.abort();

        // Symmetric cross-stack: DOM Escape layer opened ON TOP of a React useDismiss popup.
        const topPanelCtrl = new AbortController();
        const topLog = [];
        const beforeTop = dismissed.length;
        await show(nested(true, false));
        const rmTopPanel = runtime.call("Vir.Fixtures.ReactPortalPrefix.addEscapeDismissLayer",
          topPanelCtrl.signal, () => topLog.push("top-dom"));
        key(outside, "Escape");
        check(topLog.join() === "top-dom" && dismissed.length === beforeTop,
          "first Escape should dismiss topmost DOM layer, leaving React popup beneath open");
        key(outside, "Escape");
        check(dismissed.slice(beforeTop).join() === "outer",
          "second Escape should dismiss underlying React popup");
        rmTopPanel();
        topPanelCtrl.abort();
        await show(nested(false, false));

        await show(nested(true, false));
        testRoot.unmount();
        testRoot = null;
        check(["pointerdown", "pointerup", "pointercancel"].every(type => pointerListenerCount(type) === 0),
          "unmounted portal layers left pointer listeners registered");
        check(key(outside, "Escape"), "unmounted layers kept their Escape listener");
      } finally {
        testRoot?.unmount();
        nestedTarget.remove();
      }
    }
  } finally {
    try { root?.unmount(); } catch {}
    try { effectRoot?.unmount(); } catch {}
    try { runtime.dispose(); } catch {}
    host.remove();
    target.remove();
    outside.remove();
    effectHost.remove();
    eventTarget.addEventListener = nativeAdd;
    eventTarget.removeEventListener = nativeRemove;
    globalThis.setInterval = nativeSetInterval;
    globalThis.clearInterval = nativeClearInterval;
    if (resizeObserverDescriptor) Object.defineProperty(globalThis, "ResizeObserver", resizeObserverDescriptor);
    else delete globalThis.ResizeObserver;
  }
}
