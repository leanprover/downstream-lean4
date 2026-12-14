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
  let committed, root, observedKey;
  const closes = [];
  function Sample({ revision, open = false, items }) {
    const group = React.useRef(null), anchor = React.useRef(null), popup = React.useRef(null);
    runtime.call("Vir.Fixtures.ReactPortalPrefix.useInteractions",
      group, anchor, popup, open, () => closes.push(revision));
    React.useEffect(() => { committed = revision; });
    return h(React.Fragment, null, h("div", { ref: group, onKeyDown: e => { observedKey = e.key; } },
      ...items.map(name => h("span", { key: name, "data-item": name,
        ref: name === "a" ? anchor : null }, name)),
      h("input")),
      open && createPortal(h("div", { ref: popup, style: { width: 140, height: 54, maxHeight: 180 } },
        h("span", null, "selectable"), h("button", null, "nested")), target));
  }
  // Dispatch from the parent layout effect, after Sample commits and before
  // passive effects. Waiting for the next frame would hide missed input.
  function Parent({ onCommit, children }) {
    React.useLayoutEffect(() => { onCommit?.(); });
    return children;
  }
  async function render(revision, open = false, items = ["a", "b", "c"], onCommit) {
    root.render(h(React.StrictMode, null, h(Parent, { onCommit }, h(Sample, { revision, open, items }))));
    await until(() => committed === revision, "missing commit " + revision);
  }
  try {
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
    check(key(a, "ArrowRight", { altKey: true }) && document.activeElement === a, "shortcut stolen");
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
    key(b, "End");
    check(document.activeElement === c, "End");
    b.focus();
    check(stops().length === 1 && stops()[0] === b, "direct focus did not move the stop");
    key(b, "Home");
    check(document.activeElement === a, "Home");
    check(key(host.querySelector("input"), "ArrowLeft"), "nested input lost its arrow key");

    await render(3, true);
    const popup = target.firstElementChild, button = popup.querySelector("button");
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
    await render(5);
    check(!popup.style.position && popup.style.maxHeight === "180px", "popup styles survived close");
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
    root.unmount();
    root = null;
    await until(() => !target.childElementCount, "portal survived unmount");
    key(outside, "Escape");
    await new Promise(resolve => setTimeout(resolve, 220));
    check(closes.join() === "4,6,8,12,15", "listener or timer survived unmount");
    check(!a.hasAttribute("tabindex"), "item attributes survived unmount");

    function popupEvent(type) {
      target.firstElementChild.dispatchEvent(new PointerEvent(type));
    }
  } finally {
    root?.unmount();
    runtime.dispose();
    host.remove();
    target.remove();
    outside.remove();
  }
}
