/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import * as React from "react";

import { createHostLifecycle } from "../../web/src/host/vir-active-host-bindings.js";
import {
  abortHostCallTransaction,
  beginHostCallTransaction,
  VIR_CALLBACK_RETIRED,
} from "../../web/src/host-boundary.js";
import { createReactRootHostBindings } from "../../web/src/react/vir-react-root.js";
import { createBrowserReactHostBindings } from "../../web/src/vir-react-host-bindings.js";
import { createJsCollectionHostBindings } from "../../web/src/host/vir-js-collection-bindings.js";

const lifecycle = createHostLifecycle();
const reactBindings = createBrowserReactHostBindings(lifecycle);

{
  const data = {};
  const props = reactBindings["react.props.withData.make"](data);
  const other = reactBindings["react.props.withData.make"](data);
  assert.notEqual(props, other);
  assert.equal(Object.getPrototypeOf(props), Object.prototype);
  const component = p => reactBindings["react.props.withData.get"](p);
  for (const children of [[], ["one"], ["one", "two"]]) {
    const element = reactBindings["react.node.createElement"](component, props, children);
    assert.notEqual(element.props, props);
    assert.equal(element.type, component);
    assert.equal(element.type(element.props), data);
    assert.deepEqual(reactBindings["react.props.withData.children"](element.props),
      children.length === 0 ? undefined : children.length === 1 ? children[0] : children);
  }
}

{
  const component = ({ label }) => label;
  const props = { label: "first" };
  const firstNode = reactBindings["react.node.createElement"](component, props, []);
  assert.equal(firstNode.type, component);
  assert.equal(firstNode.props.label, "first");
  assert.equal(firstNode.type(firstNode.props), "first");
  const keyed = reactBindings["react.node.createElement"](component, { ...props, key: "counter-key" }, []);
  assert.equal(keyed.key, "counter-key");
}

const callback = () => "clicked";
const ref = { current: null };
const props = {};
assert.equal(Object.getPrototypeOf(props), Object.prototype);
props.key = "stable";
props.ref = ref;
props.className = "proof goal";
props.style = { fontWeight: "600" };
props.onClick = callback;
assert.equal(props.key, "stable");
assert.equal(props.ref, ref);
assert.equal(props.className, "proof goal");
assert.deepEqual(props.style, { fontWeight: "600" });
assert.equal(props.onClick, callback);
for (const name of ["__proto__", "constructor", "prototype"]) {
  const value = `exact-${name}`;
  Object.defineProperty(props, name, { value, enumerable: true });
  assert.equal(Object.hasOwn(props, name), true);
  assert.equal(props[name], value);
}
assert.equal(Object.getPrototypeOf(props), Object.prototype);

const children = [];
const first = "goal: ";
const second = "⊢ True";
children.push(first, second);
assert.deepEqual(children, [first, second]);

const element = reactBindings["react.node.createElement"](
  "section",
  props,
  children,
);
assert.equal(React.isValidElement(element), true);
assert.equal(element.type, "section");
assert.equal(element.props.onClick, callback);
assert.equal(element.props.children[0], first);
assert.equal(element.props.children[1], second);

const fragmentProps = { key: "fragment-key" };
const fragment = reactBindings["react.node.fragment"](fragmentProps, children);
assert.equal(React.isValidElement(fragment), true);
assert.equal(fragment.type, React.Fragment);

{
  const conversions = createJsCollectionHostBindings();
  const property = { name: "title", value: { kind: "string", value: "proof" } };
  const reducer = (state, action) => ({ state, action });
  const calculate = () => property;
  assert.equal(conversions["js.value.function.binary"](reducer), reducer);
  assert.equal(
    conversions["js.value.function.nullary"](calculate),
    calculate,
  );
  assert.equal(conversions["js.value.function.unaryVoid"](callback), callback);
  let cleaned;
  const cleanup = conversions["js.value.function.nullaryVoid"](() => { cleaned = property; });
  const setup = () => cleanup;
  const effect = conversions["js.value.function.nullary"](setup);
  assert.equal(effect, setup);
  assert.equal(effect(), cleanup, "setup returns the exact cleanup function");
  assert.equal(effect()(), undefined);
  assert.equal(cleaned, property);
  const noCleanup = () => undefined;
  assert.equal(conversions["js.value.function.nullary"](noCleanup)(), undefined);
  for (const target of ["js.value.react.reducer", "js.value.react.memoCalculation",
    "js.value.react.callback", "js.value.react.effectCallback", "react.state.modify"]) {
    assert.equal(Object.hasOwn(reactBindings, target), false);
  }
}

{
  let queuedUpdate = null;
  const update = (previous) => ({ previous });
  createJsCollectionHostBindings()["js.function.callVoid"]((action) => {
    queuedUpdate = action;
  }, update);
  assert.equal(
    queuedUpdate,
    update,
    "the state setter must receive the exact lifted updater function",
  );
  const previous = { exact: true };
  assert.deepEqual(queuedUpdate(previous), { previous });
}

{
  const directLifecycle = createHostLifecycle();
  const createArguments = [];
  const bindings = createReactRootHostBindings(directLifecycle, (...args) => {
    createArguments.push(args);
    return { render() {}, unmount() {} };
  });
  const container = {};
  const firstRoot = bindings["react.root.create"](container);
  const secondRoot = bindings["react.root.createWithPrefix"](container, "widget-");
  assert.notEqual(firstRoot, secondRoot);
  assert.deepEqual(createArguments, [[container], [container, { identifierPrefix: "widget-" }]]);
  bindings["react.root.unmount"](firstRoot);
  bindings["react.root.unmount"](secondRoot);
  assert.equal(directLifecycle.debugResourceCounts().active, 0);
  directLifecycle.dispose();
}

{
  const retryLifecycle = createHostLifecycle();
  let unmounts = 0;
  const bindings = createReactRootHostBindings(retryLifecycle, () => ({
    render() {},
    unmount() {
      unmounts++;
      if (unmounts === 1) throw new Error("unmount failed");
    },
  }));
  const root = bindings["react.root.create"]({});
  assert.throws(() => bindings["react.root.unmount"](root), /unmount failed/);
  assert.equal(retryLifecycle.debugResourceCounts().active, 1);
  retryLifecycle.dispose();
  assert.equal(unmounts, 2);
  assert.equal(retryLifecycle.debugResourceCounts().active, 0);
}

{
  const target = {};
  const rendered = [];
  let unmounts = 0;
  const roots = [];
  const bindings = createReactRootHostBindings(lifecycle, (container) => {
    assert.equal(container, target);
    const root = {
      render(value) {
        rendered.push(value);
      },
      unmount() {
        unmounts++;
      },
    };
    roots.push(root);
    return root;
  });
  const root = bindings["react.root.create"](target);
  assert.equal(root, roots[0]);
  bindings["react.root.renderNode"](root, element);
  assert.equal(rendered.at(-1), element);
  const component = () => element;
  const componentNode = reactBindings["react.node.createElement"](component, {}, []);
  bindings["react.root.renderNode"](root, componentNode);
  assert.equal(rendered.at(-1).type, component);
  bindings["react.root.unmount"](root);
  assert.equal(unmounts, 1);
  assert.equal(lifecycle.debugResourceCounts().active, 0);
  lifecycle.dispose();
  assert.equal(unmounts, 1);
  assert.equal(lifecycle.debugResourceCounts().active, 0);
}

{
  // Existing 2-argument callers omit react.root.hydrate without breaking.
  const twoArgLifecycle = createHostLifecycle();
  const twoArgBindings = createReactRootHostBindings(twoArgLifecycle, () => ({ render() {}, unmount() {} }));
  assert.equal(Object.hasOwn(twoArgBindings, "react.root.hydrate"), false);
  twoArgLifecycle.dispose();

  // 3-argument hydration forwards options, preserves exact JS error objects,
  // guards callback retirement, and unmounts roots independently.
  const hydrateLifecycle = createHostLifecycle();
  const calls = [];
  let unmountedRoots = [];
  const bindings = createReactRootHostBindings(
    hydrateLifecycle,
    () => ({ render() {}, unmount() {} }),
    (...args) => {
      calls.push(args);
      const id = calls.length;
      return { render() {}, unmount() { unmountedRoots.push(id); } };
    },
  );
  const containerA = { id: "a" };
  const containerB = { id: "b" };
  const initialA = { kind: "nodeA" };
  const initialB = { kind: "nodeB" };
  const rootPlain = bindings["react.root.hydrate"](containerA, initialA, undefined, undefined);
  assert.equal(calls[0].length, 2);
  assert.equal(calls[0][0], containerA);
  assert.equal(calls[0][1], initialA);

  const rootPrefixed = bindings["react.root.hydrate"](containerB, initialB, "card-b-", undefined);
  assert.deepEqual(calls[1], [containerB, initialB, { identifierPrefix: "card-b-" }]);

  const observed = [];
  let retired = false;
  const onRecoverable = (...args) => observed.push(args);
  Object.defineProperty(onRecoverable, VIR_CALLBACK_RETIRED, {
    get() { return retired; },
  });
  const rootGuarded = bindings["react.root.hydrate"](containerA, initialA, "card-a-", onRecoverable);
  assert.equal(calls[2].length, 3);
  assert.equal(calls[2][2].identifierPrefix, "card-a-");
  const wrappedError = calls[2][2].onRecoverableError;
  const exactError = { marker: "recoverable" };
  wrappedError(exactError, { componentStack: "ignored" });
  assert.equal(observed.length, 1);
  assert.deepEqual(observed[0], [exactError]);
  assert.equal(observed[0][0], exactError);

  // Retired callback blocks entry even before lifecycle disposal.
  retired = true;
  wrappedError({ marker: "after-trap" }, {});
  assert.equal(observed.length, 1);

  // Unmounting one root leaves the other roots live.
  bindings["react.root.unmount"](rootPlain);
  assert.deepEqual(unmountedRoots, [1]);
  assert.equal(hydrateLifecycle.debugResourceCounts().active, 2);

  // Lifecycle disposal unmounts remaining roots and detaches callbacks.
  const postDisposeCalls = [];
  const rootPost = bindings["react.root.hydrate"](containerB, initialB, undefined, e => postDisposeCalls.push(e));
  assert.ok(rootPost);
  const wrappedPost = calls[3][2].onRecoverableError;
  hydrateLifecycle.dispose();
  assert.deepEqual(unmountedRoots, [1, 2, 3, 4]);
  wrappedPost({ marker: "after-dispose" }, {});
  assert.equal(postDisposeCalls.length, 0);
  assert.ok(rootPrefixed && rootGuarded);
}

{
  // Throwing hydrateRoot detaches onRecoverableError and leaves nothing registered.
  const failingLifecycle = createHostLifecycle();
  let captured = null;
  const bindings = createReactRootHostBindings(
    failingLifecycle,
    () => ({ render() {}, unmount() {} }),
    (_container, _node, options) => {
      captured = options.onRecoverableError;
      throw new Error("hydrate failed");
    },
  );
  let called = 0;
  assert.throws(
    () => bindings["react.root.hydrate"]({}, {}, "x-", () => { called++; }),
    /hydrate failed/,
  );
  assert.equal(failingLifecycle.debugResourceCounts().active, 0);
  captured({ marker: "late" });
  assert.equal(called, 0);
  failingLifecycle.dispose();
}

{
  // Aborting a host call transaction unmounts the hydrated root and detaches onRecoverableError.
  const rollbackLifecycle = createHostLifecycle();
  let unmounts = 0;
  let captured = null;
  let called = 0;
  const bindings = createReactRootHostBindings(
    rollbackLifecycle,
    () => ({ render() {}, unmount() {} }),
    (_container, _node, options) => {
      captured = options.onRecoverableError;
      return { render() {}, unmount() { unmounts++; } };
    },
  );
  const tx = beginHostCallTransaction();
  bindings["react.root.hydrate"]({}, {}, "rb-", () => { called++; });
  assert.equal(rollbackLifecycle.debugResourceCounts().active, 1);
  abortHostCallTransaction(tx);
  assert.equal(unmounts, 1);
  assert.equal(rollbackLifecycle.debugResourceCounts().active, 0);
  captured({ marker: "after-rollback" });
  assert.equal(called, 0);
  rollbackLifecycle.dispose();
}

{
  // A hydrated root whose first unmount throws stays registered so disposal retries it.
  const retryHydrateLifecycle = createHostLifecycle();
  let unmounts = 0;
  const bindings = createReactRootHostBindings(
    retryHydrateLifecycle,
    () => ({ render() {}, unmount() {} }),
    () => ({
      render() {},
      unmount() {
        unmounts++;
        if (unmounts === 1) throw new Error("hydrate unmount failed");
      },
    }),
  );
  const root = bindings["react.root.hydrate"]({}, {}, "retry-", undefined);
  assert.throws(() => bindings["react.root.unmount"](root), /hydrate unmount failed/);
  assert.equal(retryHydrateLifecycle.debugResourceCounts().active, 1);
  retryHydrateLifecycle.dispose();
  assert.equal(unmounts, 2);
  assert.equal(retryHydrateLifecycle.debugResourceCounts().active, 0);
}
console.log("raw React host binding smoke ok");
