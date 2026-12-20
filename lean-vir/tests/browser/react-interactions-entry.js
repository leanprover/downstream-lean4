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
  const closes = [];
  const pointerListenerTypes = new Set(["pointerdown", "pointerup", "pointercancel"]);
  const pointerListeners = new Map([...pointerListenerTypes].map(type => [type, new Set()]));
  const addDescriptor = Object.getOwnPropertyDescriptor(document, "addEventListener");
  const removeDescriptor = Object.getOwnPropertyDescriptor(document, "removeEventListener");
  const nativeAdd = document.addEventListener, nativeRemove = document.removeEventListener;
  Object.defineProperty(document, "addEventListener", { configurable: true, value(type, listener, options) {
    const capture = typeof options === "boolean" ? options : Boolean(options?.capture);
    if (pointerListenerTypes.has(type) && capture) pointerListeners.get(type).add(listener);
    return nativeAdd.call(this, type, listener, options);
  } });
  Object.defineProperty(document, "removeEventListener", { configurable: true, value(type, listener, options) {
    const capture = typeof options === "boolean" ? options : Boolean(options?.capture);
    if (pointerListenerTypes.has(type) && capture) pointerListeners.get(type).delete(listener);
    return nativeRemove.call(this, type, listener, options);
  } });
  const pointerListenerCount = type => pointerListeners.get(type).size;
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
    window.addEventListener("pointerup", () => { released = true; }, { once: true });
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
    button.addEventListener("keydown", e => e.preventDefault(), { once: true });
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
    root.unmount();
    root = null;
    await until(() => !target.childElementCount, "portal survived unmount");
    check(!sharedPressState.current, "teardown retained popup press state");
    check(["pointerdown", "pointerup", "pointercancel"].every(type => pointerListenerCount(type) === 0),
      "teardown left document pointer listeners registered");
    key(outside, "Escape");
    await new Promise(resolve => setTimeout(resolve, 220));
    check(closes.join() === "4,6,8,12,15", "listener or timer survived unmount");
    check(!a.hasAttribute("tabindex"), "item attributes survived unmount");

    await checkPortalOptions();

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
    root?.unmount();
    runtime.dispose();
    host.remove();
    target.remove();
    outside.remove();
    if (addDescriptor) Object.defineProperty(document, "addEventListener", addDescriptor);
    else delete document.addEventListener;
    if (removeDescriptor) Object.defineProperty(document, "removeEventListener", removeDescriptor);
    else delete document.removeEventListener;
  }
}
