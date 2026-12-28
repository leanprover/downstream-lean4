/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import test from "node:test";
import {
  createBrowserCanvasHostBindings,
  createBrowserEventHostBindings,
  createBrowserHostBindings,
} from "../../web/src/vir-host-bindings.js";
import { VIR_HOST_DISPOSE } from "../../web/src/host-boundary.js";
import { createJsCollectionHostBindings } from "../../web/src/host/vir-js-collection-bindings.js";

test("binding maps are independently mutable and reuse only their passive handlers", t => {
  const target = "browser.canvas2d.drawImageRegion";
  const passive = createBrowserCanvasHostBindings();
  const otherPassive = createBrowserCanvasHostBindings();
  const browser = createBrowserHostBindings();
  const otherBrowser = createBrowserHostBindings();
  t.after(() => {
    browser[VIR_HOST_DISPOSE]();
    otherBrowser[VIR_HOST_DISPOSE]();
  });

  assert.notEqual(passive, otherPassive);
  assert.notEqual(browser, otherBrowser);
  assert.equal(Object.getPrototypeOf(otherPassive), Object.prototype);
  assert.equal(Object.getPrototypeOf(otherBrowser), Object.prototype);
  const forward = passive[target];
  assert.equal(browser[target], forward);
  assert.equal(otherPassive[target], forward);
  assert.equal(otherBrowser[target], forward);
  assert.notEqual(browser["browser.timer.setTimeout"], otherBrowser["browser.timer.setTimeout"]);
  assert.notEqual(browser[VIR_HOST_DISPOSE], otherBrowser[VIR_HOST_DISPOSE]);

  passive[target] = () => {};
  delete browser[target];
  assert.equal(otherPassive[target], forward);
  assert.equal(otherBrowser[target], forward);
  assert.equal(createBrowserCanvasHostBindings()[target], forward);
});

test("Canvas aliases forward exactly the declared arguments to the live receiver", () => {
  const bindings = createBrowserCanvasHostBindings();
  const drawRegion = bindings["browser.canvas2d.drawImageRegion"];
  const drawScaled = bindings["browser.canvas2d.drawImageScaled"];
  const canvas = {
    drawImage(...args) {
      assert.equal(this, canvas);
      return args;
    },
  };
  const image = {};
  assert.equal(drawRegion.length, 10);
  assert.deepEqual(drawRegion(canvas, image, 1, 2, 3, 4, 5, 6, 7, 8, "extra"),
    [image, 1, 2, 3, 4, 5, 6, 7, 8]);
  assert.deepEqual(drawScaled(canvas, image, 1, 2), [image, 1, 2, undefined, undefined]);

  const failure = new Error("native method failure");
  canvas.drawImage = () => { throw failure; };
  assert.throws(() => drawScaled(canvas, image, 1, 2, 3, 4), error => error === failure);
});

test("property writes and explicit void calls return undefined", () => {
  const bindings = createBrowserCanvasHostBindings();
  const events = createBrowserEventHostBindings();
  const values = createJsCollectionHostBindings();
  const marker = {};
  const canvas = {
    set fillStyle(value) { this.current = value; return marker; },
    get fillStyle() { return this.current; },
  };
  assert.equal(bindings["browser.canvas2d.setFillStyleValue"](canvas, marker), undefined);
  assert.equal(bindings["browser.canvas2d.getFillStyle"](canvas), marker);
  assert.equal(values["js.function.call0Void"](() => marker), undefined);
  assert.equal(events["browser.event.preventDefault"]({ preventDefault: () => marker }), marker);
  assert.equal(values["js.value.function.unary"](marker), marker);
});

test("History forwards the state, title, nullable URL, and signed offset unchanged", t => {
  const bindings = createBrowserHostBindings();
  t.after(() => bindings[VIR_HOST_DISPOSE]());
  const state = {};
  const history = {
    pushState(...args) { assert.equal(this, history); return args; },
    replaceState(...args) { assert.equal(this, history); return args; },
    go(delta) { assert.equal(this, history); return delta; },
  };
  assert.deepEqual(bindings["browser.history.pushState"](history, state, "", "#state"),
    [state, "", "#state"]);
  assert.deepEqual(bindings["browser.history.replaceState"](history, state, "", null),
    [state, "", null]);
  assert.equal(bindings["browser.history.go"](history, -2), -2);
});

test("callMethod performs one lookup and forwards the original receiver and arguments", () => {
  const { "js.object.callMethod": callMethod } = createJsCollectionHostBindings();
  const argument = {};
  const failure = new Error("native method failure");
  let lookups = 0;
  const receiver = {
    get method() {
      lookups++;
      return function (value) {
        assert.equal(this, receiver);
        assert.equal(value, argument);
        return value;
      };
    },
    fail() { throw failure; },
    nonCallable: 1,
  };
  assert.equal(callMethod(receiver, "method", [argument]), argument);
  assert.equal(lookups, 1);
  assert.throws(() => callMethod(receiver, "fail", []), error => error === failure);
  assert.throws(() => callMethod(receiver, "nonCallable", []), TypeError);
});
