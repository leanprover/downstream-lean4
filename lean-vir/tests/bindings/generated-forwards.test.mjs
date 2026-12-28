/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import { resolve } from "node:path";
import test from "node:test";
import { repositoryRoot } from "../../scripts/repository-paths.mjs";
import { buildGeneratedOperations } from "../../scripts/bindings/binding-modalities.mjs";
import { hostCalls } from "../../scripts/bindings/optional-parameters.mjs";
import { forwardIneligibility } from "../../scripts/bindings/provider-forwards.mjs";
import { loadGeneratedOperations } from "../../scripts/bindings/typescript-to-lean.mjs";
import { BROWSER_FORWARDS } from "../../web/src/host/generated/browser-forwards.js";
import { browserForwards } from "../../web/src/host/vir-common-host-bindings.js";
import { createBrowserHostBindings } from "../../web/src/vir-host-bindings.js";
import { VIR_HOST_DISPOSE } from "../../web/src/host-boundary.js";

const generated = await loadGeneratedOperations(resolve(repositoryRoot, "Vir/Browser.bindings.json"));
// An operation with optional parameters has a host call for each argument count.
const byTarget = new Map(generated.operations.flatMap((operation) =>
  hostCalls(operation).map((call) => [call.target, { operation, call }])));

// Records every property read, write and call on a receiver. Each read returns
// a recording method, so a provider's member access and call are both visible.
function recordingReceiver() {
  const events = [];
  const result = {};
  const proxy = new Proxy({}, {
    get(_target, key) {
      if (typeof key === "symbol") return undefined;
      events.push({ kind: "get", key });
      return function (...args) {
        events.push({ kind: "call", key, args, receiver: this === proxy });
        return result;
      };
    },
    set(_target, key, value) {
      events.push({ kind: "set", key, value });
      return true;
    },
  });
  return { proxy, events, result };
}

// Temporarily replaces a host global with a recording stand-in.
function withGlobal(name, value, use) {
  const had = Object.hasOwn(globalThis, name);
  const saved = globalThis[name];
  globalThis[name] = value;
  try {
    return use();
  } finally {
    if (had) globalThis[name] = saved;
    else delete globalThis[name];
  }
}

function memberOf(operation) {
  if (operation.access !== undefined) return operation.access.member;
  return operation.typescript.member.slice(operation.typescript.member.lastIndexOf(".") + 1);
}

// Checks a receiver-based forward: one read of the declared member, then
// either nothing (getter), a write (setter) or a call on the same receiver.
function checkReceiverForward(target, forward, operation, callArgs) {
  const { proxy, events, result } = recordingReceiver();
  const args = Array.from({ length: callArgs.length - (operation.access ? 1 : 0) }, (_, index) => ({ index }));
  const passed = operation.access?.spreadLast ? [...args.slice(0, -1), [args.at(-1)]] : args;
  const returned = forward(proxy, ...passed);
  const [access, call] = events;
  const accessor = operation.typescript.accessor ?? operation.access?.kind;
  assert.equal(access.key, memberOf(operation), target);
  if (accessor === "set") {
    assert.deepEqual(events, [{ kind: "set", key: access.key, value: args[0] }], target);
    assert.equal(returned, undefined, target);
  } else if (accessor === "get") {
    assert.equal(events.length, 1, target);
    assert.equal(typeof returned, "function", target);
  } else {
    assert.equal(events.length, 2, target);
    assert.equal(call.key, access.key, target);
    assert.equal(call.receiver, true, target);
    // Lean arguments keep their order; literals are the only additions.
    assert.deepEqual(call.args.filter((value) => typeof value === "object"), args, target);
    const discards = operation.typescript.signaturePolicy?.discardResult === true;
    assert.equal(returned, discards ? undefined : result, target);
  }
}

// Checks a forward that names a host global rather than a receiver member.
function checkGlobalForward(target, forward, operation, callArgs) {
  const access = operation.access;
  const args = callArgs.map((_, index) => ({ index }));
  const seen = [];
  const result = {};
  switch (access.kind) {
    case "new": {
      class Recorder { constructor(...values) { seen.push(...values); } }
      const created = withGlobal(access.constructor, Recorder, () => forward(...args));
      assert.equal(created instanceof Recorder, true, target);
      break;
    }
    case "static": {
      const owner = { [access.member](...values) { seen.push(...values); return result; } };
      assert.equal(withGlobal(access.owner, owner, () => forward(...args)), result, target);
      break;
    }
    case "call-global": {
      const fn = (...values) => { seen.push(...values); return result; };
      assert.equal(withGlobal(access.name, fn, () => forward(...args)), result, target);
      break;
    }
    case "brand": {
      // A private field makes the getter a brand: it throws for any other
      // object, including one that only inherits the prototype.
      const owners = access.brands.map(({ owner, getter }) =>
        [owner, class { #slot = true; get [getter]() { return this.#slot; } }]);
      const installed = (body) => owners.reduceRight(
        (inner, [owner, Branded]) => () => withGlobal(owner, Branded, inner), body)();
      installed(() => {
        for (const [, Branded] of owners) {
          const value = new Branded();
          assert.equal(forward(value), true, target);
          assert.equal(forward(Object.create(Branded.prototype)), false, target);
        }
        assert.equal(forward({}), false, target);
      });
      assert.equal(forward(new owners[0][1]()), false, `${target} without its global`);
      // A global function without a prototype object, as a mock might install.
      assert.equal(withGlobal(owners[0][0], () => {}, () => forward(new owners[0][1]())), false,
        `${target} with a prototype-less global`);
      return;
    }
    case "global":
      assert.equal(withGlobal(access.name, result, () => forward()), result, target);
      assert.throws(() => withGlobal(access.name, undefined, () => forward()),
        new RegExp(`${target} requires globalThis\\.${access.name}`));
      return;
    default:
      assert.fail(`${target} has unexpected access ${access.kind}`);
  }
  assert.deepEqual(seen, args, target);
}

test("generated forwards are exactly the eligible browser operations", () => {
  const eligible = generated.operations.filter((operation) => forwardIneligibility(operation) === null)
    .flatMap(hostCalls).map((call) => call.target).sort();
  assert.deepEqual(Object.keys(BROWSER_FORWARDS).sort(), eligible);
});

test("the browser map ships the generated forwards and hand-writes only the rest", (t) => {
  const browser = createBrowserHostBindings();
  t.after(() => browser[VIR_HOST_DISPOSE]());
  for (const [target, forward] of Object.entries(BROWSER_FORWARDS)) {
    assert.equal(browser[target], forward, target);
  }
  const handWritten = Object.keys(browser)
    .filter((key) => key.startsWith("browser.") && !Object.hasOwn(BROWSER_FORWARDS, key));
  for (const target of handWritten) {
    const operation = byTarget.get(target)?.operation;
    if (operation === undefined) continue;
    assert.notEqual(forwardIneligibility(operation), null, `${target} could be generated`);
  }
});

test("each generated forward performs exactly its declared access", () => {
  for (const [target, forward] of Object.entries(BROWSER_FORWARDS)) {
    const { operation, call } = byTarget.get(target);
    const kind = operation.access?.kind;
    if (kind === undefined || kind === "method" || kind === "get") {
      checkReceiverForward(target, forward, operation, call.arguments);
    } else {
      checkGlobalForward(target, forward, operation, call.arguments);
    }
  }
});

// Programs that are already built use these names, so each must keep its exact
// call. The list is written out here so that it does not depend on the generator,
// which could give a function's shorter and longer calls each other's names.
const publishedCalls = {
  "browser.abortController.abort": ["abort"],
  "browser.canvas2d.arc": ["arc", 1, 2, 3, 4, 5],
  "browser.canvas2d.clip": ["clip"],
  "browser.canvas2d.clipPath": ["clip", 1, 2],
  "browser.canvas2d.ellipse": ["ellipse", 1, 2, 3, 4, 5, 6, 7, 8],
  "browser.canvas2d.fill": ["fill"],
  "browser.canvas2d.fillPath": ["fill", 1, 2],
  "browser.canvas2d.roundRect": ["roundRect", 1, 2, 3, 4, 5],
  "browser.canvas2d.strokeText": ["strokeText", 1, 2, 3],
  "browser.cssStyleDeclaration.setProperty": ["setProperty", 1, 2],
  "browser.domTokenList.toggle": ["toggle", 1],
  "browser.domTokenList.toggleForce": ["toggle", 1, 2],
  "browser.history.go": ["go", 1],
  "browser.history.pushState": ["pushState", 1, 2, 3],
  "browser.history.replaceState": ["replaceState", 1, 2, 3],
  "browser.htmlCanvasElement.toDataURL": ["toDataURL"],
  "browser.htmlInputElement.setSelectionRange": ["setSelectionRange", 1, 2],
  "browser.messagePort.postMessage": ["postMessage", 1],
  "browser.messagePort.postMessageWithTransfer": ["postMessage", 1, 2],
  "browser.urlSearchParams.delete": ["delete", 1],
  "browser.urlSearchParams.has": ["has", 1],
  "browser.window.getComputedStyle": ["getComputedStyle", 1],
  "browser.worker.create": ["Worker", 1],
  "browser.worker.createWithOptions": ["Worker", 1, 2],
  "browser.worker.postMessage": ["postMessage", 1],
  "browser.worker.postMessageWithTransfer": ["postMessage", 1, 2],
};

test("published host names keep their exact JavaScript call", () => {
  // More arguments than any call takes, so that an extra parameter shows up.
  const supplied = Array.from({ length: 10 }, (_, index) => index + 1);
  for (const [target, expected] of Object.entries(publishedCalls)) {
    const forward = BROWSER_FORWARDS[target];
    const { proxy, events } = recordingReceiver();
    if (expected[0] === "Worker") {
      class Recorder { constructor(...args) { events.push({ key: "Worker", args }); } }
      withGlobal("Worker", Recorder, () => forward(...supplied));
    } else {
      forward(proxy, ...supplied);
    }
    const { key, args } = events.at(-1);
    assert.deepEqual([key, ...args], expected, target);
  }
});

test("native failures propagate from generated forwards unchanged", () => {
  const failure = new Error("native failure");
  const receiver = {
    get tagName() { throw failure; },
    setAttribute() { throw failure; },
  };
  assert.throws(() => BROWSER_FORWARDS["browser.element.getTagName"](receiver),
    (error) => error === failure);
  assert.throws(() => BROWSER_FORWARDS["browser.element.setAttribute"](receiver, "a", "b"),
    (error) => error === failure);
});

test("browserForwards selects whole interfaces by exact target prefix", () => {
  const canvas = browserForwards("browser.canvas2d");
  assert.equal(Object.hasOwn(canvas, "browser.canvas2d.fillRect"), true);
  assert.equal(Object.hasOwn(canvas, "browser.canvas2d.textMetrics.getWidth"), false);
  assert.equal(canvas["browser.canvas2d.fillRect"], BROWSER_FORWARDS["browser.canvas2d.fillRect"]);
  assert.deepEqual(Object.keys(browserForwards("browser")), ["browser.fetch"]);
  assert.deepEqual(Object.keys(browserForwards("browser.noSuchInterface")), []);
});

test("only a result that TypeScript declares void can be discarded", () => {
  const { config, generation, descriptorsByRoot } = generated;
  const changed = structuredClone(generation);
  changed.methodPolicies["Element.hasAttribute"] = { discardResult: true };
  assert.throws(() => buildGeneratedOperations(config, changed, descriptorsByRoot),
    /Element\.hasAttribute can only discard a result that TypeScript declares void/u);
});

test("a discarded result must be an immediate Unit in Lean", () => {
  const { config, generation, descriptorsByRoot } = generated;
  for (const type of [
    { lean: "Bool", representation: "immediate" },
    { lean: "Lean.Vir.Js.String", representation: "js-resource" },
    { lean: "Unit", representation: "js-resource" },
  ]) {
    const changed = structuredClone(generation);
    changed.exceptions["browser.element.scrollIntoView"].result = { type };
    assert.throws(() => buildGeneratedOperations(config, changed, descriptorsByRoot),
      /Element\.scrollIntoView discards its result, so its Lean result must be an immediate Unit/u);
  }
});

test("scrollIntoView drops a promise but not an exception", () => {
  const scrollIntoView = BROWSER_FORWARDS["browser.element.scrollIntoView"];
  const options = {};
  const calls = [];
  const promise = Promise.resolve({ interrupted: false });
  assert.equal(scrollIntoView({
    scrollIntoView(...args) { calls.push(args); return promise; },
  }, options), undefined);
  assert.equal(calls.length, 1);
  assert.equal(calls[0].length, 1);
  assert.equal(calls[0][0], options);
  const failure = new Error("native failure");
  assert.throws(() => scrollIntoView({ scrollIntoView() { throw failure; } }, options),
    (error) => error === failure);
});
