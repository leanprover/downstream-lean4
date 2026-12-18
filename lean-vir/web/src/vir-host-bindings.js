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
import { COMMON_BINDINGS, CONSOLE_BINDINGS } from "./host/vir-common-host-bindings.js";
import {
  identityBindings,
  methodBindings,
  propertyGetters,
  propertySetters,
} from "./host/vir-js-value-bindings.js";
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

const DOCUMENT_BINDINGS = Object.freeze({
  ...methodBindings("browser.document", {
    createElementNS: 2, querySelector: 1, querySelectorAll: 1, createElement: 1,
    getElementById: 1,
  }),
  ...propertyGetters("browser.document", {
    getTitle: "title", getBody: "body",
    getDocumentElement: "documentElement", getActiveElement: "activeElement",
  }),
  "browser.document.current": () => browserDocument(),
  ...propertySetters("browser.document", { setTitle: "title" }),
});

export function createBrowserDocumentHostBindings() {
  return { ...DOCUMENT_BINDINGS };
}

const CANVAS_BINDINGS = Object.freeze({
  ...methodBindings("browser.canvas2d", {
    setLineDash: 1, fillPath: [2, "fill"], scale: 2, resetTransform: 0, clip: 0,
    quadraticCurveTo: 4, rect: 4, strokeText: 3, createLinearGradient: 4,
    createImageData: 2, getImageData: 4, putImageData: 3, setTransform: 6, bezierCurveTo: 6,
    createRadialGradient: 6, ellipse: 8, roundRect: 5, clipPath: [2, "clip"],
    strokePath: [1, "stroke"], drawImage: 3, drawImageScaled: [5, "drawImage"],
    drawImageRegion: [9, "drawImage"], clearRect: 4, fillRect: 4, strokeRect: 4,
    beginPath: 0, closePath: 0, moveTo: 2, lineTo: 2, measureText: 1, arc: 5, fill: 0,
    stroke: 0, save: 0, restore: 0, translate: 2, rotate: 1,
  }),
  ...propertyGetters("browser.canvas2d", {
    getGlobalAlpha: "globalAlpha", getGlobalCompositeOperation: "globalCompositeOperation",
    getLineCap: "lineCap", getLineJoin: "lineJoin", getShadowColor: "shadowColor",
    getShadowBlur: "shadowBlur", getShadowOffsetX: "shadowOffsetX",
    getShadowOffsetY: "shadowOffsetY", getTextAlign: "textAlign",
    getTextBaseline: "textBaseline", getFillStyle: "fillStyle",
    getStrokeStyle: "strokeStyle", getLineWidth: "lineWidth",
  }),
  ...propertySetters("browser.canvas2d", {
    setGlobalAlpha: "globalAlpha", setGlobalCompositeOperation: "globalCompositeOperation",
    setLineCap: "lineCap", setLineJoin: "lineJoin", setShadowColor: "shadowColor",
    setShadowBlur: "shadowBlur", setShadowOffsetX: "shadowOffsetX",
    setShadowOffsetY: "shadowOffsetY", setTextAlign: "textAlign",
    setTextBaseline: "textBaseline", setFillStyleValue: "fillStyle",
    setStrokeStyleValue: "strokeStyle", setLineWidth: "lineWidth",
  }),
  ...methodBindings("browser.htmlCanvasElement", { toDataURL: 0 }),
  ...methodBindings("browser.canvasGradient", { addColorStop: 2 }),
  ...methodBindings("browser.path2D", { moveTo: 2, lineTo: 2, rect: 4, closePath: 0 }),
  "browser.path2D.create": () => new Path2D(),
  "browser.path2D.fromString": (path) => new Path2D(path),
  ...propertyGetters("browser.imageData", { getWidth: "width", getHeight: "height" }),
  "browser.imageData.create": (data, width, height) => new ImageData(data, width, height),
  "browser.imageData.getRGBA8Data": (image) => {
    const pixels = image.data;
    return image.pixelFormat === "rgba-float16" ? null : pixels;
  },
  ...identityBindings("js.value.browser.canvasStyle", ["string"]),
  "browser.htmlCanvasElement.fromElement": (element) =>
    isCanvasElement(element) ? element : null,
  ...propertyGetters("browser.htmlCanvasElement", { getWidth: "width", getHeight: "height" }),
  ...propertySetters("browser.htmlCanvasElement", { setWidth: "width", setHeight: "height" }),
  "browser.htmlCanvasElement.getContext2D": (canvas) =>
    canvas.getContext("2d"),
  "browser.htmlCanvasElement.getContextWebGL2": (canvas) => canvas.getContext("webgl2"),
  ...propertyGetters("browser.canvas2d.textMetrics", { getWidth: "width" }),
});

export function createBrowserCanvasHostBindings() {
  return { ...CANVAS_BINDINGS };
}

const WEBGL2_BINDINGS = Object.freeze(methodBindings("browser.webgl2", {
  createShader: 1, shaderSource: 2, compileShader: 1, getShaderParameter: 2,
  getShaderInfoLog: 1, createProgram: 0, attachShader: 2, linkProgram: 1,
  getProgramParameter: 2, getProgramInfoLog: 1, useProgram: 1, deleteShader: 1,
  deleteProgram: 1, getUniformLocation: 2, getAttribLocation: 2, createBuffer: 0,
  bindBuffer: 2, deleteBuffer: 1, createVertexArray: 0, bindVertexArray: 1,
  deleteVertexArray: 1, enableVertexAttribArray: 1, uniform1f: 2, uniform2f: 3,
  uniform3f: 4, uniform4f: 5, uniform1i: 2, viewport: 4, clearColor: 4, clear: 1,
  enable: 1, disable: 1, blendFunc: 2, depthFunc: 1, drawArrays: 3, drawElements: 4,
  getError: 0, bufferData: 3, vertexAttribPointer: 6, uniformMatrix4fv: 3, readPixels: 7,
}));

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

function browserDocument() {
  if (!globalThis.document) {
    throw new Error(
      "browser.document host binding requires globalThis.document; use vir-runtime-node.js or pass hostBindings in non-browser runtimes",
    );
  }
  return globalThis.document;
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
