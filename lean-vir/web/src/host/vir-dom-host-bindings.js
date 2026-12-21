/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { identityBindings } from "./vir-js-value-bindings.js";
import { browserForwards } from "./vir-common-host-bindings.js";
import { hasNativeGetterBrand } from "./generated/browser-forwards.js";
import { callbackRetired } from "../host-boundary.js";
import { throwWithCleanup } from "../runtime/cleanup.js";

// A long-lived signal must not keep settled Promise handlers alive. The
// wrapper owns its callback through a weak key. Abort drops the whole table,
// including callbacks whose wrappers are still held by pending Promises.
const signalCallbacks = new WeakMap();

function clearAbortedCallbacks() {
  // A manually dispatched event does not change the native signal state.
  if (!this.aborted) return;
  signalCallbacks.delete(this);
  this.removeEventListener("abort", clearAbortedCallbacks);
}

function makeGuard(signal) {
  return function guarded(argument) {
    // An earlier abort listener can reenter before our listener runs.
    if (signal.aborted) return;
    const callbacks = signalCallbacks.get(signal);
    const callback = callbacks?.get(guarded);
    if (callback === undefined) return;
    if (callbackRetired(callback)) callbacks.delete(guarded);
    // Inspecting a callable proxy above may itself trigger abort.
    else if (!signal.aborted) callback(argument);
  };
}

function unlessAborted(signal, callback) {
  const guarded = makeGuard(signal);
  if (signal.aborted) return guarded;
  let callbacks = signalCallbacks.get(signal);
  if (callbacks === undefined) {
    callbacks = new WeakMap();
    try {
      signal.addEventListener("abort", clearAbortedCallbacks);
    } catch (error) {
      throwWithCleanup(error, () => signal.removeEventListener("abort", clearAbortedCallbacks),
        "callback guard failed during cleanup");
    }
    signalCallbacks.set(signal, callbacks);
  }
  // The wrapper is a weak key. A failed conversion cannot retain it, and
  // an unrelated host transaction must not revoke a published guard.
  callbacks.set(guarded, callback);
  return guarded;
}

export const DOM_TOKEN_LIST_BINDINGS = Object.freeze(browserForwards("browser.domTokenList"));

export function createDOMTokenListHostBindings() {
  return { ...DOM_TOKEN_LIST_BINDINGS };
}

export const EVENT_BINDINGS = Object.freeze({
  ...browserForwards(
    "browser.abortController", "browser.abortSignal", "browser.event", "browser.eventTarget",
    "browser.focusEvent", "browser.keyboardEvent", "browser.mouseEvent", "browser.pointerEvent",
    "browser.popStateEvent", "browser.uiEvent", "browser.wheelEvent",
  ),
  "browser.abortSignal.unlessAborted": unlessAborted,
  ...identityBindings("js.value.browser", ["eventListener"]),
  "browser.event.formValue": (event) => formControlEventValue(event),
});

export function createBrowserEventHostBindings() {
  return { ...EVENT_BINDINGS };
}

export const ELEMENT_BINDINGS = Object.freeze({
  ...browserForwards(
    "browser.cssStyleDeclaration", "browser.domParser", "browser.element",
    "browser.elementCSSInlineStyle", "browser.htmlAnchorElement", "browser.htmlDetailsElement",
    "browser.htmlElement", "browser.htmlOrSvgElement", "browser.node",
    "browser.svgAnimatedRect", "browser.svgElement", "browser.svgGraphicsElement",
    "browser.svgRect", "browser.svgSvgElement",
  ),
});

export function createBrowserElementHostBindings() {
  return { ...ELEMENT_BINDINGS };
}

export const VIEWPORT_BINDINGS = Object.freeze({
  ...browserForwards(
    "browser.domRect", "browser.domRectList", "browser.history", "browser.location",
    "browser.resizeObserver", "browser.resizeObserverEntry", "browser.window",
  ),
});

export function createBrowserViewportHostBindings() {
  return { ...VIEWPORT_BINDINGS };
}

// `browser.fetch` is the global function itself, so its interface is `browser`.
export const FETCH_BINDINGS = Object.freeze(
  browserForwards("browser", "browser.response", "browser.url"),
);

export function createBrowserFetchHostBindings() {
  return { ...FETCH_BINDINGS };
}

export const HTML_INPUT_ELEMENT_BINDINGS = Object.freeze(
  browserForwards("browser.htmlInputElement"),
);

export function createBrowserHtmlInputElementHostBindings() {
  return { ...HTML_INPUT_ELEMENT_BINDINGS };
}

function isInputElement(value) {
  return hasNativeGetterBrand(value, "HTMLInputElement", "value");
}

function isTextAreaElement(value) {
  return (
    typeof globalThis.HTMLTextAreaElement === "function" &&
    value instanceof globalThis.HTMLTextAreaElement
  );
}

function isSelectElement(value) {
  return (
    typeof globalThis.HTMLSelectElement === "function" &&
    value instanceof globalThis.HTMLSelectElement
  );
}

function formControlEventValue(event) {
  const currentValue = formControlValue(event?.currentTarget);
  if (currentValue !== null) return currentValue;
  return formControlValue(event?.target);
}

function formControlValue(value) {
  if (
    !isInputElement(value) &&
    !isTextAreaElement(value) &&
    !isSelectElement(value)
  ) {
    return null;
  }
  return value.value;
}
