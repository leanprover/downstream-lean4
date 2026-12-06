/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import {
  createAnimationHostBindings,
  createHostLifecycle,
  createTimerHostBindings,
} from "./host/vir-active-host-bindings.js";
import {
  createBrowserElementHostBindings,
  createBrowserEventHostBindings,
  createBrowserFetchHostBindings,
  createBrowserHtmlInputElementHostBindings,
  createBrowserViewportHostBindings,
  createDOMTokenListHostBindings,
} from "./host/vir-dom-host-bindings.js";
import { createInfoviewHostBindings } from "./host/vir-infoview-host-bindings.js";
import { createInfoviewPanelBindings } from "./host/vir-infoview-panel-bindings.js";
import {
  createCommonHostBindings,
  createConsoleHostBindings,
} from "./host/vir-common-host-bindings.js";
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

export function createBrowserDocumentHostBindings() {
  return {
    "browser.document.createElementNS": (document, namespace, name) => document.createElementNS(namespace, name),
    "browser.document.current": () => browserDocument(),
    "browser.document.getTitle": (documentValue) => documentValue.title,
    "browser.document.setTitle": (documentValue, title) => {
      documentValue.title = title;
      return undefined;
    },
    "browser.document.querySelector": (documentValue, selector) =>
      documentValue.querySelector(selector),
    "browser.document.querySelectorAll": (documentValue, selector) =>
      documentValue.querySelectorAll(selector),
    "browser.document.createElement": (documentValue, tagName) =>
      documentValue.createElement(tagName),
    "browser.document.getBody": (documentValue) => documentValue.body,
    "browser.document.getDocumentElement": (documentValue) => documentValue.documentElement,
    "browser.document.getActiveElement": (documentValue) => documentValue.activeElement,
    "browser.document.getElementById": (documentValue, id) =>
      documentValue.getElementById(id),
    "browser.document.addEventListener": (documentValue, eventName, listener) =>
      documentValue.addEventListener(eventName, listener),
    "browser.document.removeEventListener": (documentValue, eventName, listener) =>
      documentValue.removeEventListener(eventName, listener),
  };
}

export function createBrowserCanvasHostBindings() {
  return {
    "browser.canvas2d.setLineDash": (ctx, segments) => ctx.setLineDash(segments),
    "browser.canvas2d.fillPath": (ctx, path, rule) => ctx.fill(path, rule),
    "browser.canvas2d.scale": (ctx, x, y) => ctx.scale(x, y),
    "browser.canvas2d.resetTransform": (ctx) => ctx.resetTransform(),
    "browser.canvas2d.clip": (ctx) => ctx.clip(),
    "browser.canvas2d.quadraticCurveTo": (ctx, cpx, cpy, x, y) => ctx.quadraticCurveTo(cpx, cpy, x, y),
    "browser.canvas2d.rect": (ctx, x, y, width, height) => ctx.rect(x, y, width, height),
    "browser.canvas2d.strokeText": (ctx, text, x, y) => ctx.strokeText(text, x, y),
    "browser.canvas2d.createLinearGradient": (ctx, x0, y0, x1, y1) => ctx.createLinearGradient(x0, y0, x1, y1),
    "browser.canvas2d.createImageData": (ctx, width, height) => ctx.createImageData(width, height),
    "browser.canvas2d.getImageData": (ctx, x, y, width, height) => ctx.getImageData(x, y, width, height),
    "browser.canvas2d.putImageData": (ctx, data, x, y) => ctx.putImageData(data, x, y),
    "browser.canvas2d.getGlobalAlpha": (ctx) => ctx.globalAlpha,
    "browser.canvas2d.setGlobalAlpha": (ctx, value) => { ctx.globalAlpha = value; },
    "browser.canvas2d.getGlobalCompositeOperation": (ctx) => ctx.globalCompositeOperation,
    "browser.canvas2d.setGlobalCompositeOperation": (ctx, value) => { ctx.globalCompositeOperation = value; },
    "browser.canvas2d.getLineCap": (ctx) => ctx.lineCap,
    "browser.canvas2d.setLineCap": (ctx, value) => { ctx.lineCap = value; },
    "browser.canvas2d.getLineJoin": (ctx) => ctx.lineJoin,
    "browser.canvas2d.setLineJoin": (ctx, value) => { ctx.lineJoin = value; },
    "browser.canvas2d.getShadowColor": (ctx) => ctx.shadowColor,
    "browser.canvas2d.setShadowColor": (ctx, value) => { ctx.shadowColor = value; },
    "browser.canvas2d.getShadowBlur": (ctx) => ctx.shadowBlur,
    "browser.canvas2d.setShadowBlur": (ctx, value) => { ctx.shadowBlur = value; },
    "browser.canvas2d.getShadowOffsetX": (ctx) => ctx.shadowOffsetX,
    "browser.canvas2d.setShadowOffsetX": (ctx, value) => { ctx.shadowOffsetX = value; },
    "browser.canvas2d.getShadowOffsetY": (ctx) => ctx.shadowOffsetY,
    "browser.canvas2d.setShadowOffsetY": (ctx, value) => { ctx.shadowOffsetY = value; },
    "browser.canvas2d.getTextAlign": (ctx) => ctx.textAlign,
    "browser.canvas2d.setTextAlign": (ctx, value) => { ctx.textAlign = value; },
    "browser.canvas2d.getTextBaseline": (ctx) => ctx.textBaseline,
    "browser.canvas2d.setTextBaseline": (ctx, value) => { ctx.textBaseline = value; },
    "browser.htmlCanvasElement.toDataURL": (canvas) => canvas.toDataURL(),
    "browser.canvas2d.setTransform": (ctx, a, b, c, d, e, f) => ctx.setTransform(a, b, c, d, e, f),
    "browser.canvas2d.bezierCurveTo": (ctx, cp1x, cp1y, cp2x, cp2y, x, y) => ctx.bezierCurveTo(cp1x, cp1y, cp2x, cp2y, x, y),
    "browser.canvas2d.createRadialGradient": (ctx, x0, y0, r0, x1, y1, r1) => ctx.createRadialGradient(x0, y0, r0, x1, y1, r1),
    "browser.canvas2d.ellipse": (ctx, x, y, radiusX, radiusY, rotation, startAngle, endAngle, counterclockwise) =>
      ctx.ellipse(x, y, radiusX, radiusY, rotation, startAngle, endAngle, counterclockwise),
    "browser.canvas2d.roundRect": (ctx, x, y, width, height, radius) => ctx.roundRect(x, y, width, height, radius),
    "browser.canvas2d.clipPath": (ctx, path, rule) => ctx.clip(path, rule),
    "browser.canvas2d.strokePath": (ctx, path) => ctx.stroke(path),
    "browser.canvas2d.drawImage": (ctx, image, dx, dy) => ctx.drawImage(image, dx, dy),
    "browser.canvas2d.drawImageScaled": (ctx, image, dx, dy, dw, dh) => ctx.drawImage(image, dx, dy, dw, dh),
    "browser.canvas2d.drawImageRegion": (ctx, image, sx, sy, sw, sh, dx, dy, dw, dh) =>
      ctx.drawImage(image, sx, sy, sw, sh, dx, dy, dw, dh),
    "browser.canvasGradient.addColorStop": (value, offset, color) => value.addColorStop(offset, color),
    "browser.path2D.moveTo": (value, x, y) => value.moveTo(x, y),
    "browser.path2D.lineTo": (value, x, y) => value.lineTo(x, y),
    "browser.path2D.rect": (value, x, y, width, height) => value.rect(x, y, width, height),
    "browser.path2D.closePath": (value) => value.closePath(),
    "browser.path2D.create": () => new Path2D(),
    "browser.path2D.fromString": (path) => new Path2D(path),
    "browser.imageData.getWidth": (data) => data.width,
    "browser.imageData.getHeight": (data) => data.height,
    "browser.imageData.create": (data, width, height) => new ImageData(data, width, height),
    "browser.imageData.getRGBA8Data": (image) => {
      const pixels = image.data;
      return image.pixelFormat === "rgba-float16" ? null : pixels;
    },
    "js.value.browser.canvasStyle.string": (style) => style,
    "browser.htmlCanvasElement.fromElement": (element) =>
      isCanvasElement(element) ? element : null,
    "browser.htmlCanvasElement.getWidth": (canvas) => canvas.width,
    "browser.htmlCanvasElement.setWidth": (canvas, width) => {
      canvas.width = width;
      return undefined;
    },
    "browser.htmlCanvasElement.getHeight": (canvas) => canvas.height,
    "browser.htmlCanvasElement.setHeight": (canvas, height) => {
      canvas.height = height;
      return undefined;
    },
    "browser.htmlCanvasElement.getContext2D": (canvas) =>
      canvas.getContext("2d"),
    "browser.htmlCanvasElement.getContextWebGL2": (canvas) => canvas.getContext("webgl2"),
    "browser.canvas2d.clearRect": (ctx, x, y, width, height) =>
      ctx.clearRect(x, y, width, height),
    "browser.canvas2d.fillRect": (ctx, x, y, width, height) =>
      ctx.fillRect(x, y, width, height),
    "browser.canvas2d.strokeRect": (ctx, x, y, width, height) =>
      ctx.strokeRect(x, y, width, height),
    "browser.canvas2d.beginPath": (ctx) => ctx.beginPath(),
    "browser.canvas2d.closePath": (ctx) => ctx.closePath(),
    "browser.canvas2d.moveTo": (ctx, x, y) => ctx.moveTo(x, y),
    "browser.canvas2d.lineTo": (ctx, x, y) => ctx.lineTo(x, y),
    "browser.canvas2d.measureText": (ctx, text) => ctx.measureText(text),
    "browser.canvas2d.arc": (ctx, x, y, radius, startAngle, endAngle) =>
      ctx.arc(x, y, radius, startAngle, endAngle),
    "browser.canvas2d.fill": (ctx) => ctx.fill(),
    "browser.canvas2d.stroke": (ctx) => ctx.stroke(),
    "browser.canvas2d.getFillStyle": (ctx) => ctx.fillStyle,
    "browser.canvas2d.setFillStyleValue": (ctx, style) => {
      ctx.fillStyle = style;
      return undefined;
    },
    "browser.canvas2d.getStrokeStyle": (ctx) => ctx.strokeStyle,
    "browser.canvas2d.setStrokeStyleValue": (ctx, style) => {
      ctx.strokeStyle = style;
      return undefined;
    },
    "browser.canvas2d.getLineWidth": (ctx) => ctx.lineWidth,
    "browser.canvas2d.setLineWidth": (ctx, width) => {
      ctx.lineWidth = width;
      return undefined;
    },
    "browser.canvas2d.textMetrics.getWidth": (metrics) => metrics.width,
    "browser.canvas2d.save": (ctx) => ctx.save(),
    "browser.canvas2d.restore": (ctx) => ctx.restore(),
    "browser.canvas2d.translate": (ctx, x, y) => ctx.translate(x, y),
    "browser.canvas2d.rotate": (ctx, angle) => ctx.rotate(angle),
  };
}

function createBrowserWebGL2HostBindings() {
  return {
    "browser.webgl2.createShader": (gl, shaderType) => gl.createShader(shaderType),
    "browser.webgl2.shaderSource": (gl, shader, source) => gl.shaderSource(shader, source),
    "browser.webgl2.compileShader": (gl, shader) => gl.compileShader(shader),
    "browser.webgl2.getShaderParameter": (gl, shader, pname) => gl.getShaderParameter(shader, pname),
    "browser.webgl2.getShaderInfoLog": (gl, shader) => gl.getShaderInfoLog(shader),
    "browser.webgl2.createProgram": (gl) => gl.createProgram(),
    "browser.webgl2.attachShader": (gl, program, shader) => gl.attachShader(program, shader),
    "browser.webgl2.linkProgram": (gl, program) => gl.linkProgram(program),
    "browser.webgl2.getProgramParameter": (gl, program, pname) => gl.getProgramParameter(program, pname),
    "browser.webgl2.getProgramInfoLog": (gl, program) => gl.getProgramInfoLog(program),
    "browser.webgl2.useProgram": (gl, program) => gl.useProgram(program),
    "browser.webgl2.deleteShader": (gl, shader) => gl.deleteShader(shader),
    "browser.webgl2.deleteProgram": (gl, program) => gl.deleteProgram(program),
    "browser.webgl2.getUniformLocation": (gl, program, name) => gl.getUniformLocation(program, name),
    "browser.webgl2.getAttribLocation": (gl, program, name) => gl.getAttribLocation(program, name),
    "browser.webgl2.createBuffer": (gl) => gl.createBuffer(),
    "browser.webgl2.bindBuffer": (gl, target, buffer) => gl.bindBuffer(target, buffer),
    "browser.webgl2.deleteBuffer": (gl, buffer) => gl.deleteBuffer(buffer),
    "browser.webgl2.createVertexArray": (gl) => gl.createVertexArray(),
    "browser.webgl2.bindVertexArray": (gl, array) => gl.bindVertexArray(array),
    "browser.webgl2.deleteVertexArray": (gl, array) => gl.deleteVertexArray(array),
    "browser.webgl2.enableVertexAttribArray": (gl, index) => gl.enableVertexAttribArray(index),
    "browser.webgl2.uniform1f": (gl, location, x) => gl.uniform1f(location, x),
    "browser.webgl2.uniform2f": (gl, location, x, y) => gl.uniform2f(location, x, y),
    "browser.webgl2.uniform3f": (gl, location, x, y, z) => gl.uniform3f(location, x, y, z),
    "browser.webgl2.uniform4f": (gl, location, x, y, z, w) => gl.uniform4f(location, x, y, z, w),
    "browser.webgl2.uniform1i": (gl, location, x) => gl.uniform1i(location, x),
    "browser.webgl2.viewport": (gl, x, y, width, height) => gl.viewport(x, y, width, height),
    "browser.webgl2.clearColor": (gl, red, green, blue, alpha) => gl.clearColor(red, green, blue, alpha),
    "browser.webgl2.clear": (gl, mask) => gl.clear(mask),
    "browser.webgl2.enable": (gl, capability) => gl.enable(capability),
    "browser.webgl2.disable": (gl, capability) => gl.disable(capability),
    "browser.webgl2.blendFunc": (gl, source, destination) => gl.blendFunc(source, destination),
    "browser.webgl2.depthFunc": (gl, fn) => gl.depthFunc(fn),
    "browser.webgl2.drawArrays": (gl, mode, first, count) => gl.drawArrays(mode, first, count),
    "browser.webgl2.drawElements": (gl, mode, count, type, offset) => gl.drawElements(mode, count, type, offset),
    "browser.webgl2.getError": (gl) => gl.getError(),
    "browser.webgl2.bufferData": (gl, target, source, usage) => gl.bufferData(target, source, usage),
    "browser.webgl2.vertexAttribPointer": (gl, index, size, kind, normalized, stride, offset) =>
      gl.vertexAttribPointer(index, size, kind, normalized, stride, offset),
    "browser.webgl2.uniformMatrix4fv": (gl, location, transpose, matrix) => gl.uniformMatrix4fv(location, transpose, matrix),
    "browser.webgl2.readPixels": (gl, x, y, width, height, format, kind, destination) =>
      gl.readPixels(x, y, width, height, format, kind, destination),
  };
}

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

export function createBrowserHostBindings({
  infoviewUseRpcSession = null,
  infoviewInteractiveCode = null,
  infoviewStripTags = null,
  infoviewUseClientNotificationEffect = null,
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
    ...createCommonHostBindings(),
    ...createConsoleHostBindings(),
    ...createBrowserDocumentHostBindings(),
    ...createBrowserEventHostBindings(),
    ...createBrowserElementHostBindings(),
    ...createDOMTokenListHostBindings(),
    ...createBrowserHtmlInputElementHostBindings(),
    ...createBrowserViewportHostBindings(),
    ...createBrowserFetchHostBindings(),
    ...createBrowserCanvasHostBindings(),
    ...createBrowserWebGL2HostBindings(),
    ...createTimerHostBindings(lifecycle),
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
