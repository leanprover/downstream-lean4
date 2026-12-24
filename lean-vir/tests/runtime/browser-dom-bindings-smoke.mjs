/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";

import {
  createBrowserDocumentHostBindings,
  createBrowserElementHostBindings,
  createBrowserEventHostBindings,
  createBrowserHostBindings,
  createConsoleHostBindings,
} from "../../web/src/vir-host-bindings.js";
import { createDOMTokenListHostBindings } from "../../web/src/host/vir-dom-host-bindings.js";
import { VIR_HOST_DISPOSE } from "../../web/src/host-boundary.js";

// Node supplies its own native AbortController: no simulated cancellation host.
{
  const bindings = createBrowserHostBindings();
  const controller = bindings["browser.abortController.create"]();
  assert.ok(controller instanceof AbortController);
  const signal = bindings["browser.abortController.getSignal"](controller);
  assert.equal(signal, controller.signal);
  let aborted = 0;
  signal.addEventListener("abort", () => aborted++);
  assert.equal(bindings["browser.abortController.abort"](controller), undefined);
  assert.equal(signal.aborted, true);
  assert.equal(signal.reason.name, "AbortError");
  const reason = signal.reason;
  bindings["browser.abortController.abort"](controller);
  assert.equal(signal.reason, reason);
  assert.equal(aborted, 1);
  assert.equal(bindings["browser.abortController.getSignal"](controller), signal);

  const passive = bindings["browser.abortController.create"]();
  bindings[VIR_HOST_DISPOSE]();
  assert.equal(passive.signal.aborted, false, "disposal must not cancel native controllers");
  passive.abort();
  assert.equal(passive.signal.aborted, true);
}

const calls = [];
const consoleCalls = [];
const consoleBindings = createConsoleHostBindings();
const consoleValue = {
  log: (message) => {
    consoleCalls.push(message);
  },
};
consoleBindings["browser.console.log"](consoleValue, "exact receiver");
assert.deepEqual(consoleCalls, ["exact receiver"]);
assert.equal(
  consoleBindings["browser.console.current"](),
  globalThis.console,
);

const documentCalls = [];
const documentValue = {
  title: "initial",
  querySelector: (selector) => {
    documentCalls.push(["querySelector", selector]);
    return null;
  },
  querySelectorAll: (selector) => {
    documentCalls.push(["querySelectorAll", selector]);
    return [];
  },
  createElement: (tagName) => {
    documentCalls.push(["createElement", tagName]);
    return { tagName };
  },
};
const documentBindings = createBrowserDocumentHostBindings();
assert.equal(
  documentBindings["browser.document.getTitle"](documentValue),
  "initial",
);
documentBindings["browser.document.setTitle"](documentValue, "updated");
assert.equal(documentValue.title, "updated");
assert.equal(
  documentBindings["browser.document.querySelector"](documentValue, "#x"),
  null,
);
assert.deepEqual(
  documentBindings["browser.document.querySelectorAll"](
    documentValue,
    ".row",
  ),
  [],
);
assert.deepEqual(
  documentBindings["browser.document.createElement"](documentValue, "p"),
  { tagName: "p" },
);
assert.deepEqual(documentCalls, [
  ["querySelector", "#x"],
  ["querySelectorAll", ".row"],
  ["createElement", "p"],
]);

const child = { id: "child" };
const element = {
  textContent: "",
  attributes: new Map(),
  _classList: {
    add: (name) => {
      calls.push(["class.add", name]);
    },
    remove: (name) => {
      calls.push(["class.remove", name]);
    },
    toggle: (name) => {
      calls.push(["class.toggle", name]);
      return true;
    },
  },
  get classList() {
    return this._classList;
  },
  set classList(value) {
    calls.push(["class.set", value]);
  },
  _style: {
    setProperty: (name, value) => {
      calls.push(["style.property", name, value]);
    },
  },
  get style() {
    return this._style;
  },
  set style(value) {
    calls.push(["style.text", value]);
  },
  appendChild: (value) => {
    calls.push(["append", value]);
    return value;
  },
  remove: () => {
    calls.push(["remove"]);
  },
  getAttribute(name) {
    return this.attributes.get(name) ?? null;
  },
  setAttribute(name, value) {
    this.attributes.set(name, value);
  },
  addEventListener: (name, listener, capture) => {
    calls.push(["listener.add", name, listener, capture]);
  },
  removeEventListener: (name, listener, capture) => {
    calls.push(["listener.remove", name, listener, capture]);
  },
};
const elementBindings = createBrowserElementHostBindings();
const eventBindings = createBrowserEventHostBindings();
const tokenBindings = createDOMTokenListHostBindings();
const listener = () => undefined;

{
  const reads = [];
  const keyboard = {
    get key() { reads.push("key"); return " "; },
    get isComposing() { reads.push("isComposing"); return false; },
    get altKey() { reads.push("altKey"); return true; },
    get ctrlKey() { reads.push("ctrlKey"); return false; },
    get metaKey() { reads.push("metaKey"); return true; },
    get shiftKey() { reads.push("shiftKey"); return false; },
    get repeat() { reads.push("repeat"); return true; },
  };
  for (const [member, expected] of [
    ["getKey", " "], ["getIsComposing", false], ["getAltKey", true],
    ["getCtrlKey", false], ["getMetaKey", true], ["getShiftKey", false],
    ["getRepeat", true],
  ]) {
    assert.equal(eventBindings[`browser.keyboardEvent.${member}`](keyboard), expected);
  }
  assert.deepEqual(reads,
    ["key", "isComposing", "altKey", "ctrlKey", "metaKey", "shiftKey", "repeat"]);
}

{
  const event = new Event("keydown", { cancelable: true });
  assert.equal(eventBindings["browser.event.defaultPrevented"](event), false);
  event.preventDefault();
  assert.equal(eventBindings["browser.event.defaultPrevented"](event), true);
  const elementTarget = {};
  const nonElementTarget = {};
  assert.equal(
    eventBindings["browser.event.target"]({ target: elementTarget }),
    elementTarget,
  );
  assert.equal(
    eventBindings["browser.event.currentTarget"]({
      currentTarget: nonElementTarget,
    }),
    nonElementTarget,
  );
  // Node has no native Element brand. Success and cross-realm cases run in browsers.
  assert.equal(elementBindings["browser.element.hasBrand"](nonElementTarget), false);
  assert.equal(elementBindings["browser.element.hasBrand"](elementTarget), false);
  assert.equal(elementBindings["browser.element.hasBrand"]("not an element"), false);
  const hostileValue = new Proxy(
    {},
    {
      get() {
        throw new Error("hostile property access");
      },
    },
  );
  assert.equal(elementBindings["browser.element.hasBrand"](hostileValue), false);
}

assert.equal(
  eventBindings["js.value.browser.eventListener"](listener),
  listener,
);
eventBindings["browser.eventTarget.addEventListener"](element, "click", listener, true);
eventBindings["browser.eventTarget.removeEventListener"](element, "click", listener, true);

assert.equal(
  elementBindings["browser.element.appendChild"](element, child),
  child,
);
const tokenList = elementBindings["browser.element.getClassList"](element);
assert.equal(tokenList, element.classList);
tokenBindings["browser.domTokenList.add"](tokenList, "active");
tokenBindings["browser.domTokenList.remove"](tokenList, "hidden");
assert.equal(
  tokenBindings["browser.domTokenList.toggle"](tokenList, "ready"),
  true,
);
elementBindings["browser.element.setClassList"](element, "ready selected");
// The mixin brand is the native `style` getter of HTML, SVG and MathML
// elements, so an object that only has a style declaration is rejected.
assert.equal(elementBindings["browser.elementCSSInlineStyle.hasBrand"](element), false);
assert.equal(elementBindings["browser.elementCSSInlineStyle.hasBrand"]({}), false);
const declaration =
  elementBindings["browser.elementCSSInlineStyle.getStyle"](element);
assert.equal(declaration, element.style);
elementBindings["browser.cssStyleDeclaration.setProperty"](
  declaration,
  "color",
  "red",
);
elementBindings["browser.cssStyleDeclaration.setProperty"](
  declaration,
  "display",
  null,
);
elementBindings["browser.elementCSSInlineStyle.setStyle"](
  element,
  "color: blue",
);
elementBindings["browser.element.remove"](element);
assert.deepEqual(calls, [
  ["listener.add", "click", listener, true],
  ["listener.remove", "click", listener, true],
  ["append", child],
  ["class.add", "active"],
  ["class.remove", "hidden"],
  ["class.toggle", "ready"],
  ["class.set", "ready selected"],
  ["style.property", "color", "red"],
  ["style.property", "display", null],
  ["style.text", "color: blue"],
  ["remove"],
]);

console.log("vir browser DOM bindings smoke ok");
