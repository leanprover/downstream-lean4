/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { identityBindings } from "./vir-js-value-bindings.js";
import { browserForwards } from "./vir-common-host-bindings.js";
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
  ...nativeGetterBrands({
    "browser.pointerEvent.fromEvent": ["PointerEvent", "pointerId"],
    "browser.mouseEvent.fromEvent": ["MouseEvent", "clientX"],
    "browser.focusEvent.fromEvent": ["FocusEvent", "relatedTarget"],
    "browser.keyboardEvent.fromEvent": ["KeyboardEvent", "key"],
    "browser.wheelEvent.fromEvent": ["WheelEvent", "deltaY"],
    "browser.popStateEvent.fromEvent": ["PopStateEvent", "state"],
  }),
  "browser.abortSignal.unlessAborted": unlessAborted,
  ...identityBindings("js.value.browser", ["eventListener"]),
  "browser.eventTarget.asElement": (target) =>
    isElement(target) ? target : null,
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
    "browser.svgAnimatedRect", "browser.svgGraphicsElement", "browser.svgRect",
    "browser.svgSvgElement",
  ),
  ...nativeGetterBrands({
    "browser.svgElement.fromElementNullable": ["SVGElement", "ownerSVGElement"],
    "browser.svgSvgElement.fromSVGElementNullable": ["SVGSVGElement", "viewBox"],
    "browser.svgGraphicsElement.fromSVGElementNullable": ["SVGGraphicsElement", "transform"],
    "browser.htmlElement.fromElement": ["HTMLElement", "hidden"],
    "browser.htmlDetailsElement.fromElement": ["HTMLDetailsElement", "open"],
    "browser.htmlAnchorElement.fromElement": ["HTMLAnchorElement", "target"],
  }),
  "browser.element.fromAny": (value) => (isElement(value) ? value : null),
  "browser.elementCSSInlineStyle.fromElement": (element) =>
    isElementCSSInlineStyle(element) ? element : null,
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

export const HTML_INPUT_ELEMENT_BINDINGS = Object.freeze({
  ...browserForwards("browser.htmlInputElement"),
  "browser.htmlInputElement.fromElement": (element) =>
    isInputElement(element) ? element : null,
});

export function createBrowserHtmlInputElementHostBindings() {
  return { ...HTML_INPUT_ELEMENT_BINDINGS };
}

function isElementCSSInlineStyle(value) {
  return typeof value?.style?.setProperty === "function";
}

function isElement(value) {
  return hasNativeGetterBrand(value, globalThis.Element, "tagName");
}

function nativeGetterBrands(entries) {
  // Look up constructors when called so Node and browser realms can load the same providers.
  return Object.fromEntries(Object.entries(entries).map(([target, [constructor, property]]) =>
    [target, value => hasNativeGetterBrand(value, globalThis[constructor], property) ? value : null]));
}

function hasNativeGetterBrand(value, constructor, property) {
  if (typeof constructor !== "function") return false;
  const getter = Object.getOwnPropertyDescriptor(constructor.prototype, property)?.get;
  if (typeof getter !== "function") return false;
  try {
    Reflect.apply(getter, value, []);
    return true;
  } catch {
    return false;
  }
}

function isInputElement(value) {
  return hasNativeGetterBrand(value, globalThis.HTMLInputElement, "value");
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
