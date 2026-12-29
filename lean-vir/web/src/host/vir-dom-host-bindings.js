/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { attach, resourcesFor, signalRetired } from "./vir-active-host-bindings.js";
import { identityBindings } from "./vir-js-value-bindings.js";
import { browserForwards } from "./vir-common-host-bindings.js";
import { hasNativeGetterBrand } from "./generated/browser-forwards.js";
import { callbackRetired, isPromiseLike, observeUnexpectedPromise } from "../host-boundary.js";
import { throwWithCleanup } from "../runtime/cleanup.js";

// A long-lived signal must not keep settled Promise handlers alive. The
// wrapper owns its callback through a weak key. Abort drops the whole table,
// including callbacks whose wrappers are still held by pending Promises.
const signalCallbacks = new WeakMap();

function makeGuard(signal) {
  return function guarded(argument) {
    // An earlier abort listener can reenter before our listener runs.
    if (signalRetired(signal)) return;
    const callbacks = signalCallbacks.get(signal);
    const callback = callbacks?.get(guarded);
    if (callback === undefined) return;
    if (callbackRetired(callback)) callbacks.delete(guarded);
    // Inspecting a callable proxy above may itself trigger abort.
    else if (!signalRetired(signal)) callback(argument);
  };
}

function unlessAborted(signal, callback) {
  const guarded = makeGuard(signal);
  if (signalRetired(signal)) return guarded;
  let callbacks = signalCallbacks.get(signal);
  if (callbacks === undefined) {
    callbacks = new WeakMap();
    // Use the owner's cleanup path even when an earlier listener stops
    // propagation. Individual guards are independent of host call rollback.
    resourcesFor(signal).addDisposable(callbacks, () => signalCallbacks.delete(signal));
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

// Acquire and register in a single host call. The first notification can
// synchronously close the owner before the source hands back its cleanup.
function subscribeUntilAbort(signal, source, listener) {
  if (signal.aborted) return;
  const group = resourcesFor(signal);
  const dispatch = group.guard(listener);
  let unsubscribe;
  try {
    unsubscribe = source(dispatch);
    if (typeof unsubscribe !== "function") {
      if (isPromiseLike(unsubscribe)) observeUnexpectedPromise(unsubscribe);
      throw new TypeError("subscribe must synchronously return an unsubscribe function");
    }
  } catch (error) {
    dispatch.detach();
    throw error;
  }
  const stop = () => {
    dispatch.detach();
    const result = unsubscribe();
    if (isPromiseLike(result)) {
      observeUnexpectedPromise(result);
      throw new TypeError("unsubscribe must run synchronously");
    }
  };
  if (signal.aborted) stop();
  else group.defer(stop);
}

function observeResize(signal, elements, callback) {
  const view = elements[0].ownerDocument.defaultView;
  subscribeUntilAbort(signal, update => {
    const observer = new view.ResizeObserver(() => update());
    const disconnect = () => observer.disconnect();
    try {
      for (const element of elements) {
        if (signal.aborted) break;
        observer.observe(element);
      }
    } catch (error) {
      update.detach();
      throwWithCleanup(error, disconnect, "resize observation failed during cleanup");
    }
    return disconnect;
  }, callback);
  return view;
}

export const EVENT_BINDINGS = Object.freeze({
  ...browserForwards(
    "browser.abortController", "browser.abortSignal", "browser.customEvent", "browser.event", "browser.eventTarget",
    "browser.focusEvent", "browser.keyboardEvent", "browser.mouseEvent", "browser.pointerEvent",
    "browser.popStateEvent", "browser.uiEvent", "browser.wheelEvent",
  ),
  "browser.abortSignal.attach": attach,
  "browser.abortSignal.observeResize": observeResize,
  "browser.abortSignal.restoreAttribute": (signal, element, name, prior) =>
    resourcesFor(signal).defer(() => prior === null ? element.removeAttribute(name) : element.setAttribute(name, prior)),
  "browser.abortSignal.saveStyle": (signal, style, name) => {
    const value = style.getPropertyValue(name);
    const priority = style.getPropertyPriority(name);
    resourcesFor(signal).defer(() => style.setProperty(name, value, priority));
  },
  "browser.abortSignal.subscribe": (signal, source, listener) =>
    subscribeUntilAbort(signal, dispatch => source(value => dispatch(value)), listener),
  "browser.abortSignal.unlessAborted": unlessAborted,
  ...identityBindings("js.value.browser", ["eventListener"]),
  "browser.event.formValue": (event) => formControlEventValue(event),
});

export function createBrowserEventHostBindings() {
  return { ...EVENT_BINDINGS };
}

export const ELEMENT_BINDINGS = Object.freeze({
  ...browserForwards(
    "browser.cssStyleDeclaration", "browser.domException", "browser.domParser", "browser.domStringMap", "browser.element",
    "browser.elementCSSInlineStyle", "browser.htmlAnchorElement", "browser.htmlDetailsElement",
    "browser.htmlDivElement", "browser.htmlFormElement", "browser.htmlImageElement", "browser.htmlVideoElement", "browser.svgImageElement",
    "browser.htmlElement", "browser.htmlOrSvgElement", "browser.node",
    "browser.svgAnimatedRect", "browser.svgElement", "browser.svgGraphicsElement",
    "browser.svgRect", "browser.svgSvgElement",
  ),
  "browser.domStringMap.get": (map, name) => Object.hasOwn(map, name) ? map[name] : undefined,
});

export function createBrowserElementHostBindings() {
  return { ...ELEMENT_BINDINGS };
}

export const VIEWPORT_BINDINGS = Object.freeze({
  ...browserForwards(
    "browser.domRect", "browser.domRectList", "browser.history", "browser.location", "browser.performance",
    "browser.resizeObserver", "browser.resizeObserverEntry", "browser.storage", "browser.window",
  ),
});

export function createBrowserViewportHostBindings() {
  return { ...VIEWPORT_BINDINGS };
}

// `browser.fetch` is the global function itself, so its interface is `browser`.
export const FETCH_BINDINGS = Object.freeze(
  browserForwards(
    "browser", "browser.blob", "browser.formData", "browser.headers", "browser.response",
    "browser.url", "browser.urlSearchParams",
  ),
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
