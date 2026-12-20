/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import {
  createAbortableSetup,
  createAnimationHostBindings,
  createDismissHostBindings,
  createHostLifecycle,
  createTimerHostBindings,
} from "./host/vir-active-host-bindings.js";
import {
  DOM_TOKEN_LIST_BINDINGS,
  ELEMENT_BINDINGS,
  EVENT_BINDINGS,
  FETCH_BINDINGS,
  HTML_INPUT_ELEMENT_BINDINGS,
  VIEWPORT_BINDINGS,
} from "./host/vir-dom-host-bindings.js";
import { createInfoviewHostBindings } from "./host/vir-infoview-host-bindings.js";
import { createInfoviewPanelBindings } from "./host/vir-infoview-panel-bindings.js";
import {
  browserForwards,
  COMMON_BINDINGS,
  CONSOLE_BINDINGS,
} from "./host/vir-common-host-bindings.js";
import { identityBindings } from "./host/vir-js-value-bindings.js";
export {
  createCommonHostBindings,
  createConsoleHostBindings,
} from "./host/vir-common-host-bindings.js";
import { VIR_HOST_DISPOSE } from "./host-boundary.js";

export {
  hasExternrefTableSupport,
  requireExternrefTableSupport,
} from "./host-boundary.js";
export { createHostLifecycle } from "./host/vir-active-host-bindings.js";
export {
  createBrowserElementHostBindings,
  createBrowserEventHostBindings,
  createBrowserHtmlInputElementHostBindings,
} from "./host/vir-dom-host-bindings.js";
export { createInfoviewHostBindings } from "./host/vir-infoview-host-bindings.js";

const DOCUMENT_BINDINGS = Object.freeze(browserForwards("browser.document"));

export function createBrowserDocumentHostBindings() {
  return { ...DOCUMENT_BINDINGS };
}

const CANVAS_BINDINGS = Object.freeze({
  ...browserForwards(
    "browser.canvas2d", "browser.canvas2d.textMetrics", "browser.canvasGradient",
    "browser.htmlCanvasElement", "browser.imageData", "browser.path2D",
  ),
  "browser.imageData.getRGBA8Data": (image) => {
    const pixels = image.data;
    return image.pixelFormat === "rgba-float16" ? null : pixels;
  },
  ...identityBindings("js.value.browser.canvasStyle", ["string"]),
  "browser.htmlCanvasElement.fromElement": (element) =>
    isCanvasElement(element) ? element : null,
});

export function createBrowserCanvasHostBindings() {
  return { ...CANVAS_BINDINGS };
}

const WEBGL2_BINDINGS = Object.freeze(browserForwards("browser.webgl2"));

export function createBrowserAnimationHostBindings(lifecycle) {
  const requestFrame = (callback) => {
    const request = browserAnimationFunction("requestAnimationFrame");
    browserAnimationFunction("cancelAnimationFrame");
    return request(callback);
  };
  const cancelFrame = (frame) =>
    browserAnimationFunction("cancelAnimationFrame")(frame);
  return createAnimationHostBindings(lifecycle, { requestFrame, cancelFrame });
}

const PASSIVE_BROWSER_HOST_BINDINGS = Object.freeze({
  ...COMMON_BINDINGS,
  ...CONSOLE_BINDINGS,
  ...DOCUMENT_BINDINGS,
  ...EVENT_BINDINGS,
  ...ELEMENT_BINDINGS,
  ...DOM_TOKEN_LIST_BINDINGS,
  ...HTML_INPUT_ELEMENT_BINDINGS,
  ...VIEWPORT_BINDINGS,
  ...FETCH_BINDINGS,
  ...CANVAS_BINDINGS,
  ...WEBGL2_BINDINGS,
});

export function createBrowserHostBindings({
  infoviewUseRpcSession = null,
  infoviewInteractiveCode = null,
  infoviewStripTags = null,
  infoviewUseClientNotificationEffect = null,
  infoviewUseServerNotificationEffect = null,
  infoviewUseEvent = null,
  lifecycle = createHostLifecycle(),
  infoviewEditorContext = null,
  infoviewPositionToTdpp = null,
  reactHostBindings = null,
} = {}) {
  const reactBindings =
    reactHostBindings === null || reactHostBindings === undefined
      ? {}
      : createReactHostBindings(reactHostBindings, lifecycle);
  return {
    ...PASSIVE_BROWSER_HOST_BINDINGS,
    "browser.abortSignal.setup": createAbortableSetup(lifecycle),
    ...createTimerHostBindings(lifecycle),
    ...createDismissHostBindings(lifecycle),
    ...createBrowserAnimationHostBindings(lifecycle),
    ...createInfoviewHostBindings({
      useClientNotificationEffect: infoviewUseClientNotificationEffect,
    }),
    ...reactBindings,
    ...createInfoviewPanelBindings({
      useRpcSession: infoviewUseRpcSession,
      interactiveCode: infoviewInteractiveCode,
      stripTags: infoviewStripTags,
      editorContext: infoviewEditorContext,
      positionToTdpp: infoviewPositionToTdpp,
      lifecycle,
      useServerNotificationEffect: infoviewUseServerNotificationEffect,
      useEvent: infoviewUseEvent,
    }),
    [VIR_HOST_DISPOSE]: () => lifecycle.dispose(),
  };
}

function createReactHostBindings(factory, lifecycle) {
  if (typeof factory !== "function") {
    throw new Error("reactHostBindings must be a host binding factory");
  }
  return normalizeHostBindingMap(
    factory(lifecycle),
    "reactHostBindings factory result",
  );
}

function normalizeHostBindingMap(value, label) {
  if (value === null || typeof value !== "object" || Array.isArray(value)) {
    throw new Error(`${label} must be a host binding object`);
  }
  return value;
}

function browserAnimationFunction(name) {
  const operation = globalThis[name];
  if (typeof operation !== "function") {
    throw new Error(
      `browser.animation host binding requires globalThis.${name}`,
    );
  }
  return operation.bind(globalThis);
}

function isCanvasElement(value) {
  const Canvas = globalThis.HTMLCanvasElement;
  return typeof Canvas === "function" && value instanceof Canvas;
}
