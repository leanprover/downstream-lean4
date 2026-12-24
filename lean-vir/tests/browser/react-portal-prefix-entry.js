/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */

import { checkInteractions } from "./react-interactions-entry.js";
import * as React from "react";
import { createPortal, flushSync } from "react-dom";
import { createRoot } from "react-dom/client";
import { createBrowserHostBindings } from "../../web/src/vir-host-bindings.js";
import { createBrowserReactHostBindings } from "../../web/src/vir-react-host-bindings.js";
import { createVirRuntime, VIR_HOST_DISPOSE } from "../../web/src/vir-runtime.js";

// Run the real Lean setups separately. A React error boundary would unmount
// the parent and hide an attachment left behind by a failed update.
async function checkFailedAttachment(wasmBytes, packageBytes, scenario) {
  const floating = scenario === "floating";
  const layouts = [], effects = [], releases = [];
  const bindings = createBrowserHostBindings({ reactHostBindings: createBrowserReactHostBindings });
  bindings["react.useRef"] = current => ({ current });
  bindings["react.useState"] = initial => [initial, () => { throw new Error("unexpected mount refresh"); }];
  bindings["react.useEffect"] = setup => { effects.push(setup); };
  bindings["react.useBrowserLayoutEffect"] = setup => { layouts.push(setup); };
  const runtime = await createVirRuntime({
    wasmBytes, irPackageSet: [packageBytes], defaultHostBindings: null, hostBindings: bindings,
  });
  const root = document.createElement("section");
  const item = document.createElement("span");
  item.dataset.item = "trigger";
  const popup = document.createElement("div");
  root.append(item);
  document.body.append(root, popup);
  const failure = new Error("failed " + scenario + " setup");
  const target = floating ? popup : root;
  let attached;
  target.addEventListener = function (type, listener, options) {
    if (scenario !== "transfer" && type === (floating ? "pointerdown" : "focusin")) throw failure;
    attached = options.signal;
    EventTarget.prototype.addEventListener.call(this, type, listener, options);
  };
  try {
    const ref = current => ({ current });
    if (floating) {
      runtime.call("Vir.Fixtures.ReactPortalPrefix.usePortalInteractions",
        ref(item), ref(popup), ref(false), true, false, false, () => {});
    } else {
      runtime.call("Vir.Fixtures.ReactPortalPrefix.useInteractions",
        ref(root), ref(null), ref(null), ref(false), false, () => {});
    }
    for (const setup of layouts) releases.push(setup());
    if (!floating) releases.push(effects.shift()());
    const [reconcile] = effects;
    if (scenario === "transfer") {
      check(reconcile() === undefined, "reconciliation has no per-commit cleanup");
      item.focus();
      check(document.activeElement === item && item.tabIndex === 0, "expected a focused roving item");
      // The retained item is second. Fail before the ordinary loop reaches it.
      const inserted = document.createElement("span");
      inserted.dataset.item = "inserted";
      inserted.getAttribute = () => { throw failure; };
      root.prepend(inserted);
    }
    let caught;
    try { reconcile(); } catch (error) { caught = error; }
    check(caught === failure, "setup must preserve the original failure: " + String(caught));
    check(attached?.aborted, scenario + " attachment stayed live");
    check(!item.hasAttribute("tabindex") && popup.style.position === "",
      scenario + " must restore DOM state before parent cleanup");
  } finally {
    for (const release of releases.reverse()) release?.();
    bindings[VIR_HOST_DISPOSE]();
    runtime.dispose();
    root.remove();
    popup.remove();
  }
}

async function checkReturnedCleanup(call) {
  const root = createRoot(document.createElement("div"));
  const events = [];
  const report = event => events.push(event);
  function Sample({ enabled }) {
    call("useCleanup", enabled, report);
    return null;
  }
  const render = enabled => React.act(async () => {
    root.render(React.createElement(Sample, { enabled }));
  });
  const cycle = "layout,passive,release layout,release passive";
  try {
    await render(false);
    await render(true);
    await render(true);
    check(events.join() === "layout,passive", "stable dependencies restarted a Lean effect");
    await render(false);
    check(events.join() === cycle, "dependency change must release each effect once");
    await render(true);
  } finally {
    await React.act(async () => root.unmount());
  }
  check(events.join() === cycle + "," + cycle, "unmount must finish both Lean cleanups");
}

async function checkDelay(call) {
  const owner = new AbortController();
  const live = new AbortController();
  const calls = [];
  const delay = (signal, name, cancel = false) => call("delay", signal, () => calls.push(name), cancel);
  check(delay(owner.signal, "cancelled"), "a live signal must return a timer");
  owner.abort();
  check(!delay(owner.signal, "skipped"), "an aborted signal must skip scheduling");
  check(delay(live.signal, "cleared", true), "a timer may be cleared before abort");
  check(delay(live.signal, "fired"), "clearing a timer must leave its signal usable");
  await new Promise(resolve => setTimeout(resolve, 0));
  live.abort();
  check(calls.join() === "fired", "only the live timeout should fire");
}

function portalRuntime(wasmBytes, packageBytes) {
  return createVirRuntime({
    wasmBytes,
    irPackageSet: [packageBytes],
    defaultHostBindings: () => createBrowserHostBindings({
      reactHostBindings: createBrowserReactHostBindings,
    }),
  });
}

// Production can reveal this memoized owner without rendering it. Its anchor
// is a later sibling whose ref is still null during the owner's layout setup.
export async function checkAttachmentReplay(wasmBytes, packageBytes) {
  const runtime = await portalRuntime(wasmBytes, packageBytes);
  const h = React.createElement;
  const host = document.createElement("div");
  const target = document.createElement("aside");
  document.body.append(host, target);
  const root = createRoot(host);
  const group = React.createRef(), anchor = React.createRef(), popup = React.createRef();
  const pending = new Promise(() => {});
  let leaves = 0, renders = 0;
  const Owner = React.memo(function Owner({ active }) {
    renders++;
    runtime.call("Vir.Fixtures.ReactPortalPrefix.useInteractions",
      group, anchor, popup, React.useRef(false), active, () => { leaves++; });
    return createPortal(h("div", { ref: popup }, "popup"), target);
  });
  function Gate({ hidden }) {
    if (hidden) throw pending;
    return null;
  }
  const render = (hidden, active) => flushSync(() => root.render(h(React.Suspense, { fallback: "waiting" },
    h(Owner, { active }), h("div", { ref: group }, h("span", { ref: anchor, "data-item": "" }, "anchor")),
    h(Gate, { hidden }))));
  try {
    render(false, true);
    const item = anchor.current, surface = popup.current;
    const attached = () => item.tabIndex === 0 && surface.style.position === "fixed";
    check(attached(), "missed the later sibling on mount");
    item.dispatchEvent(new PointerEvent("pointerleave"));
    render(true, true);
    check(!surface.style.position, "hidden popup kept its position overrides");
    check(item.tabIndex === 0, "hiding the popup rebuilt the roving group");
    await new Promise(resolve => setTimeout(resolve, 220));
    check(leaves === 0, "a pending leave closed the hidden popup");
    render(false, true);
    check(attached(), "memoized owner lost its attachments on reveal");
    item.dispatchEvent(new PointerEvent("pointerleave"));
    await new Promise(resolve => setTimeout(resolve, 220));
    check(leaves === 1, "reveal must install exactly one live listener");

    // A popup closed since mount must stay detached without a refresh on reveal.
    render(false, false);
    check(!surface.style.position, "closing kept the popup attached");
    render(true, false);
    const beforeReveal = renders;
    render(false, false);
    check(!surface.style.position && renders === beforeReveal, "reveal refreshed a closed popup");

    // Start a fresh owner closed, then open it before Suspense hides it.
    flushSync(() => root.render(null));
    render(false, false);
    check(!popup.current.style.position, "inactive popup attached on mount");
    render(false, true);
    check(popup.current.style.position === "fixed", "opening missed the popup");
    render(true, true);
    render(false, true);
    check(popup.current.style.position === "fixed", "reveal lost a popup opened after mount");
  } finally {
    try { root.unmount(); }
    finally { runtime.dispose(); host.remove(); target.remove(); }
  }
}

export async function checkPortalPrefix(wasmBytes, packageBytes) {
  for (const scenario of ["roving", "floating", "transfer"]) {
    await checkFailedAttachment(wasmBytes, packageBytes, scenario);
  }
  const runtime = await portalRuntime(wasmBytes, packageBytes);
  const call = (name, ...args) => runtime.call("Vir.Fixtures.ReactPortalPrefix." + name, ...args);
  const containers = [document.createElement("div"), document.createElement("div")];
  const portalTarget = document.createElement("aside");
  document.body.append(...containers, portalTarget);
  const previousActEnvironment = globalThis.IS_REACT_ACT_ENVIRONMENT;
  globalThis.IS_REACT_ACT_ENVIRONMENT = true;
  try {
    await checkReturnedCleanup(call);
    await checkDelay(call);
    const prefixes = ["alpha-", "beta-"];
    let roots;
    await React.act(async () => {
      roots = containers.map((container, index) => call("mount", container, portalTarget, prefixes[index]));
    });
    const ids = containers.map((container) => container.firstElementChild?.id);
    check(ids.every((id, index) => id?.includes(prefixes[index])) && ids[0] !== ids[1],
      "each Lean-created root must apply its prefix to useId");
    check(containers.every(container => container.querySelector('[data-item]')?.tabIndex === 0) &&
      [...portalTarget.children].every(child => child.style.position === "fixed"),
      "hooks must attach to refs created by a Lean component");
    check(containers.every((container) => !container.querySelector(".portal-child")),
      "the portal children must be outside both roots");
    const portalContents = () => [...portalTarget.children].map((element) => element.textContent);
    check(ids.every((id) => portalContents().includes(id)) && portalTarget.children.length === 2,
      "each portal must render its subtree into the caller's destination");
    await React.act(async () => call("unmount", roots[0]));
    check(portalTarget.children.length === 1 && portalContents()[0] === ids[1],
      "unmount must remove only the portal owned by that root");

    checkDecodedContainers(call);

    // A detached document has no window. A cancelled request must not touch it.
    const owner = new AbortController();
    owner.abort();
    const detached = document.implementation.createHTMLDocument();
    call("observeGeometry", detached.body, owner.signal);
  } finally {
    try {
      await React.act(async () => runtime.dispose());
    } finally {
      globalThis.IS_REACT_ACT_ENVIRONMENT = previousActEnvironment;
      [...containers, portalTarget].forEach((element) => element.remove());
    }
  }
  check(portalTarget.children.length === 0, "disposal must clear the remaining portal");
  await checkInteractions(wasmBytes, packageBytes);
}

function checkDecodedContainers(call) {
  const entries = [{ label: "first", count: "9007199254740993" }, { label: "second", count: "0" }];
  for (const decode of ["decodeArray", "decodeList"]) {
    const { kind, value } = call(decode, entries);
    check(kind === "ok" && value.length === 2 && value[0].label === "first" &&
      value[0].count === 9007199254740993n && value[1].label === "second" && value[1].count === 0n,
      decode + " must preserve element order and exact integers");
    const empty = call(decode, []);
    check(empty.kind === "ok" && empty.value.length === 0, decode + " must accept an empty array");
    for (const nonArray of [null, { length: 0 }, new Uint8Array()]) {
      const error = call(decode, nonArray);
      check(error.kind === "error" && error.value === "expected an array",
        decode + " must reject a non-array");
    }
    const invalid = call(decode, [entries[0], { label: "bad", count: 7 }]);
    check(invalid.kind === "error" && invalid.value.startsWith("[1]: ") && invalid.value.includes("count"),
      decode + " must report the invalid element index and the field error");
  }
  const sparse = call("decodeArray", Array(1));
  check(sparse.kind === "error" && sparse.value.startsWith("[0]: "), "a hole must reach the element decoder");
  const nested = call("decodeNested", [entries, [entries[0], null]]);
  check(nested.kind === "error" && nested.value.startsWith("[1]: [1]: "),
    "nested arrays must compose the element indices");
  check(call("decodeArray", entries).kind === "ok", "a mismatch must leave the runtime usable");
}

function check(condition, message) {
  if (!condition) throw new Error(message);
}
