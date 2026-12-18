/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import {
  identityBindings,
  methodBindings,
  propertyGetters,
  propertySetters,
} from "./vir-js-value-bindings.js";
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

export const DOM_TOKEN_LIST_BINDINGS = Object.freeze(
  methodBindings("browser.domTokenList", { add: 1, remove: 1, toggle: 1, contains: 1 }),
);

export function createDOMTokenListHostBindings() {
  return { ...DOM_TOKEN_LIST_BINDINGS };
}

export const EVENT_BINDINGS = Object.freeze({
  ...nativeGetterBrands({
    "browser.pointerEvent.fromEvent": ["PointerEvent", "pointerId"],
    "browser.mouseEvent.fromEvent": ["MouseEvent", "clientX"],
    "browser.focusEvent.fromEvent": ["FocusEvent", "relatedTarget"],
    "browser.keyboardEvent.fromEvent": ["KeyboardEvent", "key"],
    "browser.wheelEvent.fromEvent": ["WheelEvent", "deltaY"],
    "browser.popStateEvent.fromEvent": ["PopStateEvent", "state"],
  }),
  ...propertyGetters("browser.popStateEvent", { getState: "state" }),
  ...propertyGetters("browser.mouseEvent", {
    getClientX: "clientX", getClientY: "clientY", getRelatedTarget: "relatedTarget",
  }),
  ...propertyGetters("browser.focusEvent", { getRelatedTarget: "relatedTarget" }),
  ...propertyGetters("browser.uiEvent", { getDetail: "detail" }),
  ...methodBindings("browser.eventTarget", { addEventListener: 3, removeEventListener: 3 }),
  ...propertyGetters("browser.pointerEvent", {
    getButtons: "buttons", getPointerId: "pointerId",
  }),
  ...propertyGetters("browser.wheelEvent", {
    getDeltaX: "deltaX", getDeltaY: "deltaY", getCtrlKey: "ctrlKey",
  }),
  ...propertyGetters("browser.abortSignal", { aborted: "aborted" }),
  "browser.abortSignal.any": signals => AbortSignal.any(signals),
  "browser.abortSignal.unlessAborted": unlessAborted,
  "browser.abortController.create": () => new AbortController(),
  ...propertyGetters("browser.abortController", { getSignal: "signal" }),
  ...methodBindings("browser.abortController", { abort: 0 }),
  ...identityBindings("js.value.browser", ["eventListener"]),
  ...propertyGetters("browser.keyboardEvent", {
    getKey: "key", getIsComposing: "isComposing", getAltKey: "altKey",
    getCtrlKey: "ctrlKey", getMetaKey: "metaKey", getShiftKey: "shiftKey",
    getRepeat: "repeat",
  }),
  ...propertyGetters("browser.event", {
    target: "target", currentTarget: "currentTarget", defaultPrevented: "defaultPrevented",
  }),
  "browser.eventTarget.asElement": (target) =>
    isElement(target) ? target : null,
  ...methodBindings("browser.event", { preventDefault: 0, stopPropagation: 0 }),
  "browser.event.formValue": (event) => formControlEventValue(event),
});

export function createBrowserEventHostBindings() {
  return { ...EVENT_BINDINGS };
}

export const ELEMENT_BINDINGS = Object.freeze({
  ...propertyGetters("browser.svgSvgElement", { getViewBox: "viewBox" }),
  ...propertyGetters("browser.svgAnimatedRect", { getBaseVal: "baseVal" }),
  ...methodBindings("browser.svgGraphicsElement", { getBBox: 0 }),
  ...propertyGetters("browser.svgRect", {
    getX: "x", getY: "y", getWidth: "width", getHeight: "height",
  }),
  ...nativeGetterBrands({
    "browser.svgElement.fromElementNullable": ["SVGElement", "ownerSVGElement"],
    "browser.svgSvgElement.fromSVGElementNullable": ["SVGSVGElement", "viewBox"],
    "browser.svgGraphicsElement.fromSVGElementNullable": ["SVGGraphicsElement", "transform"],
    "browser.htmlElement.fromElement": ["HTMLElement", "hidden"],
    "browser.htmlDetailsElement.fromElement": ["HTMLDetailsElement", "open"],
    "browser.htmlAnchorElement.fromElement": ["HTMLAnchorElement", "target"],
  }),
  ...propertyGetters("browser.htmlAnchorElement", {
    getHref: "href", getHash: "hash", getPathname: "pathname", getSearch: "search",
    getOrigin: "origin", getHost: "host", getHostname: "hostname",
    getProtocol: "protocol", getPort: "port",
  }),
  ...propertySetters("browser.htmlAnchorElement", { setHref: "href", setHash: "hash" }),
  ...methodBindings("browser.element", {
    setPointerCapture: 1, releasePointerCapture: 1, querySelector: 1, querySelectorAll: 1,
    getAttribute: 1, setAttribute: 2, getBoundingClientRect: 0, removeAttribute: 1,
    getAttributeNames: 0, hasAttribute: 1, matches: 1, closest: 1, cloneNode: 1,
    appendChild: 1, getClientRects: 0, remove: 0,
  }),
  "browser.element.fromAny": (value) => (isElement(value) ? value : null),
  "browser.elementCSSInlineStyle.fromElement": (element) =>
    isElementCSSInlineStyle(element) ? element : null,
  ...propertyGetters("browser.elementCSSInlineStyle", { getStyle: "style" }),
  ...propertySetters("browser.elementCSSInlineStyle", { setStyle: "style" }),
  ...methodBindings("browser.cssStyleDeclaration", {
    setProperty: 2, getPropertyValue: 1, removeProperty: 1,
  }),
  "browser.domParser.create": () => new DOMParser(),
  ...methodBindings("browser.domParser", { parseFromString: 2 }),
  ...propertyGetters("browser.element", {
    getOuterHTML: "outerHTML", getTagName: "tagName", getInnerHTML: "innerHTML",
    getTextContent: "textContent", getClassList: "classList",
    getParentElement: "parentElement", getClientLeft: "clientLeft",
    getClientTop: "clientTop", getScrollLeft: "scrollLeft", getScrollTop: "scrollTop",
  }),
  ...propertySetters("browser.element", {
    setInnerHTML: "innerHTML", setTextContent: "textContent", setClassList: "classList",
  }),
  ...methodBindings("browser.node", { contains: 1, removeChild: 1, insertBefore: 2 }),
  "browser.element.replaceChildren": (element, children) =>
    element.replaceChildren(...children),
  ...propertyGetters("browser.node", { isConnected: "isConnected", getBaseURI: "baseURI" }),
  ...propertyGetters("browser.htmlElement", {
    getHidden: "hidden", getDataset: "dataset", getOffsetParent: "offsetParent",
  }),
  ...propertySetters("browser.htmlElement", { setHidden: "hidden" }),
  ...methodBindings("browser.htmlElement", { focus: 0, blur: 0 }),
  ...propertyGetters("browser.htmlOrSvgElement", { getTabIndex: "tabIndex" }),
  ...propertySetters("browser.htmlOrSvgElement", { setTabIndex: "tabIndex" }),
  ...propertyGetters("browser.htmlDetailsElement", { getOpen: "open" }),
  ...propertySetters("browser.htmlDetailsElement", { setOpen: "open" }),
});

export function createBrowserElementHostBindings() {
  return { ...ELEMENT_BINDINGS };
}

export const VIEWPORT_BINDINGS = Object.freeze({
  ...propertyGetters("browser.window", {
    getDevicePixelRatio: "devicePixelRatio", getInnerWidth: "innerWidth",
    getInnerHeight: "innerHeight", getScrollX: "scrollX", getScrollY: "scrollY",
    getLocation: "location", getHistory: "history",
  }),
  "browser.window.current": () => {
    const current = globalThis.window;
    if (current == null)
      throw new Error("browser.window.current requires a browser window");
    return current;
  },
  ...methodBindings("browser.window", { getComputedStyle: 1 }),
  ...propertyGetters("browser.location", {
    getHref: "href", getHash: "hash", getPathname: "pathname", getSearch: "search",
    getOrigin: "origin", getHost: "host", getHostname: "hostname",
    getProtocol: "protocol", getPort: "port",
  }),
  ...propertySetters("browser.location", { setHash: "hash", setHref: "href" }),
  ...methodBindings("browser.location", { assign: 1, replace: 1 }),
  ...propertyGetters("browser.history", { getLength: "length", getState: "state" }),
  ...methodBindings("browser.history", { pushState: 3, replaceState: 3, back: 0, forward: 0, go: 1 }),
  ...propertyGetters("browser.domRect", {
    getLeft: "left", getTop: "top", getRight: "right", getBottom: "bottom",
    getWidth: "width", getHeight: "height", getX: "x", getY: "y",
  }),
  ...propertyGetters("browser.domRectList", { getLength: "length" }),
  ...methodBindings("browser.domRectList", { item: 1 }),
  "browser.resizeObserver.create": (callback) => new ResizeObserver(callback),
  ...methodBindings("browser.resizeObserver", { observe: 1, unobserve: 1, disconnect: 0 }),
  ...propertyGetters("browser.resizeObserverEntry", {
    getTarget: "target", getContentRect: "contentRect",
  }),
});

export function createBrowserViewportHostBindings() {
  return { ...VIEWPORT_BINDINGS };
}

export const FETCH_BINDINGS = Object.freeze({
  "browser.fetch": (url, init) => globalThis.fetch(url, init),
  ...propertyGetters("browser.response", { getOk: "ok", getStatus: "status" }),
  ...methodBindings("browser.response", { text: 0, json: 0 }),
  "browser.url.createAbsolute": (url) => new URL(url),
  "browser.url.create": (relative, base) => new URL(relative, base),
  ...propertyGetters("browser.url", {
    getHref: "href", getPathname: "pathname", getSearch: "search", getHash: "hash",
    getOrigin: "origin", getHost: "host", getHostname: "hostname",
    getProtocol: "protocol", getPort: "port",
  }),
  ...propertySetters("browser.url", { setHash: "hash" }),
});

export function createBrowserFetchHostBindings() {
  return { ...FETCH_BINDINGS };
}

export const HTML_INPUT_ELEMENT_BINDINGS = Object.freeze({
  "browser.htmlInputElement.fromElement": (element) =>
    isInputElement(element) ? element : null,
  ...propertyGetters("browser.htmlInputElement", { getChecked: "checked", getValue: "value" }),
  ...propertySetters("browser.htmlInputElement", { setChecked: "checked", setValue: "value" }),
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
