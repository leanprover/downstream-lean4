/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import test from "node:test";
import { createJsCollectionHostBindings } from "../../web/src/host/vir-js-collection-bindings.js";
import { VirRuntime } from "../../web/src/runtime/core.js";
import { arrayBoundary, nativeDescriptor } from "../support/interface-fixtures.mjs";

test("literal construction defines own data properties; ordinary assignment and push stay native", () => {
  const b = createJsCollectionHostBindings();
  const prototype = {};
  let calls = 0;
  Object.defineProperty(prototype, "field", { set() { calls++; }, configurable: true });
  const object = Object.create(prototype);
  b["js.object.set"](object, "field", "assigned");
  assert.equal(calls, 1);
  assert.equal(Object.hasOwn(object, "field"), false);
  b["js.construction.field"](object, "field", "first");
  b["js.construction.field"](object, "field", "last");
  assert.equal(calls, 1);
  assert.deepEqual(Object.getOwnPropertyDescriptor(object, "field"), {
    value: "last", writable: true, enumerable: true, configurable: true,
  });
  const arrayPrototype = Object.create(Array.prototype);
  Object.defineProperty(arrayPrototype, "0", { set() { calls++; }, configurable: true });
  const assigned = Object.setPrototypeOf([], arrayPrototype);
  b["js.array.push"](assigned, "assigned");
  assert.equal(calls, 2);
  assert.equal(Object.hasOwn(assigned, "0"), false);
  const array = Object.setPrototypeOf([], arrayPrototype);
  array.push = () => { throw new Error("literal must not call push"); };
  b["js.construction.element"](array, "first");
  b["js.construction.element"](array, "second");
  assert.equal(calls, 2);
  assert.equal(array.length, 2);
  assert.equal(array[0], "first");
  assert.equal(array[1], "second");
  assert.throws(() => b["js.construction.field"](Object.freeze({}), "field", "x"), TypeError);
  assert.throws(() => b["js.construction.element"](Object.freeze([]), "x"), TypeError);
});

test("JSX children keep the exact lifted array", () => {
  const bindings = createJsCollectionHostBindings();
  const array = [undefined, null, {}];
  assert.equal(bindings["js.construction.arrayFromValues"](array), array,
    "the structural lift already created the native array");
});

const literal = (layout, values, present = 0) =>
  createJsCollectionHostBindings()["js.construction.objectFromLayout"]({
    fst: JSON.stringify(layout), snd: { fst: values, snd: present },
  });

test("object literals define own data properties in source order", () => {
  const value = {};
  const object = literal([["title"], ["2"], ["data-x"]], [value, undefined, null]);
  assert.equal(Object.getPrototypeOf(object), Object.prototype);
  assert.deepEqual(Object.entries(object), [["2", undefined], ["title", value], ["data-x", null]]);
  assert.deepEqual(Object.getOwnPropertyDescriptor(object, "title"), {
    value, writable: true, enumerable: true, configurable: true,
  });
  assert.notEqual(literal([["title"]], [value]), literal([["title"]], [value]));
  const own = literal([["__proto__"], ["name"]], [value, undefined]);
  assert.equal(Object.getPrototypeOf(own), Object.prototype);
  assert.deepEqual(Object.getOwnPropertyDescriptor(own, "__proto__"), {
    value, writable: true, enumerable: true, configurable: true,
  });
  assert.equal(Object.hasOwn(own, "name"), true);
});

test("object literals leave out absent optional properties", () => {
  const layout = [["a", 0], ["b"], ["c", 1], ["e", 31]];
  assert.deepEqual(literal(layout, ["b"]), { b: "b" });
  assert.deepEqual(literal(layout, ["b", "c"], 0b10), { b: "b", c: "c" });
  // Bit 31 is set whether the number arrives signed or unsigned.
  assert.deepEqual(literal(layout, ["b", "e"], 2 ** 31), { b: "b", e: "e" });
  assert.deepEqual(literal(layout, ["b", "e"], -(2 ** 31)), { b: "b", e: "e" });
});

test("object literals do not consult a mutable array iterator", () => {
  const iterate = Array.prototype[Symbol.iterator];
  let props;
  try {
    Array.prototype[Symbol.iterator] = function* () {
      if (this[0] === "expected" || this[0]?.[0] === "title") return;
      yield* iterate.call(this);
    };
    props = literal([["title"]], ["expected"]);
  } finally {
    Array.prototype[Symbol.iterator] = iterate;
  }
  assert.equal(props.title, "expected",
    "compiler-owned fields must be visited by index, as object literals do not use array iteration");
});

test("structural array lifting creates dense own elements and releases borrowed fields on failure", () => {
  const released = [];
  const pointers = new Map([[1, [11, 12, 13]]]);
  const runtime = Object.create(VirRuntime.prototype);
  runtime.exports = {
    vir_obj_array_size: pointer => pointers.get(pointer).length,
    vir_obj_array_get: (pointer, index) => pointers.get(pointer)[index],
    vir_obj_dec: pointer => Object.defineProperty(released, released.length, {
      __proto__: null, value: pointer, writable: true, enumerable: true, configurable: true,
    }),
  };
  const type = arrayBoundary(nativeDescriptor("string"), { tag: "string" });
  const originalLift = runtime.readObjectString;
  const previous = Object.getOwnPropertyDescriptor(Array.prototype, "0");
  const { length: previousLength } = Array.prototype;
  let setterCalls = 0;
  try {
    Object.defineProperty(Array.prototype, "0", {
      configurable: true, set() { setterCalls++; },
    });
    runtime.readObjectString = (pointer) => pointer;
    const values = VirRuntime.prototype.liftObjectValue.call(runtime, type, 1, "test");
    assert.deepEqual(values, [11, 12, 13]);
    assert.equal(setterCalls, 0);
    assert.equal(values.length, 3);
    for (let index = 0; index < 3; index++) {
      assert.deepEqual(Object.getOwnPropertyDescriptor(values, String(index)), {
        value: 11 + index, writable: true, enumerable: true, configurable: true,
      });
    }
    assert.deepEqual(released, [11, 12, 13]);
    const sentinel = new Error("structural lift failed");
    runtime.readObjectString = (pointer) => {
      if (pointer === 12) throw sentinel;
      return pointer;
    };
    assert.throws(() => VirRuntime.prototype.liftObjectValue.call(runtime, type, 1, "test"),
      error => error === sentinel);
    assert.deepEqual(released, [11, 12, 13, 11, 12],
      "the failing field is released once; later fields are not read");
    const defineProperty = Object.defineProperty;
    const definitionFailure = new Error("structural array definition failed");
    runtime.readObjectString = (pointer) => pointer;
    try {
      // Index 0 is inherited here, so storing it takes the defineProperty path.
      Object.defineProperty = (target, name, descriptor) => {
        if (target !== released && Array.isArray(target) && name === 0 && descriptor.value === 11)
          throw definitionFailure;
        return defineProperty(target, name, descriptor);
      };
      assert.throws(() => VirRuntime.prototype.liftObjectValue.call(runtime, type, 1, "test"),
        error => error === definitionFailure);
    } finally {
      Object.defineProperty = defineProperty;
    }
    assert.deepEqual(released, [11, 12, 13, 11, 12, 11],
      "the failed definition releases its borrowed element once; later elements are not read");
    assert.equal(setterCalls, 0);
  } finally {
    runtime.readObjectString = originalLift;
    if (previous) Object.defineProperty(Array.prototype, "0", previous);
    else delete Array.prototype["0"];
    Array.prototype.length = previousLength;
  }
});

test("typed collection providers preserve native values, identity and index absence", () => {
  const bindings = createJsCollectionHostBindings();
  const array = bindings["js.array.empty"]();
  const item = {};
  assert.equal(bindings["js.array.push"](array, item), 1);
  assert.equal(bindings["js.array.item"](array, 0), item);
  assert.equal(bindings["js.array.item"](array, 1), undefined);
  const sparse = new Array(1);
  assert.equal(bindings["js.array.item"](sparse, 0), undefined);
  const callback = () => {};
  const tuple = [item, callback];
  assert.equal(bindings["js.tuple2.first"](tuple), item);
  assert.equal(bindings["js.tuple2.second"](tuple), callback);
  assert.deepEqual(tuple, [item, callback]);
  const ternary = (value, index, source) => [value, index, source];
  assert.equal(bindings["js.value.function.ternary"](ternary), ternary);
});

test("Array.map provider delegates directly to the native callback and result semantics", () => {
  const map = createJsCollectionHostBindings()["js.array.map"];
  class Mapped extends Array {}
  class Source extends Array {
    static get [Symbol.species]() { return Mapped; }
  }
  const source = new Source(2);
  source[1] = "present";
  const calls = [];
  const mapped = map(source, (value, index, callbackSource) => {
    calls.push([value, index, callbackSource]);
    callbackSource.push("added after initial length");
    return `${index}:${value}`;
  });
  assert.ok(mapped instanceof Mapped, "native ArraySpeciesCreate chooses the result");
  assert.equal(mapped.length, 2);
  assert.equal(0 in mapped, false, "native holes remain holes");
  assert.equal(mapped[1], "1:present");
  assert.deepEqual(calls, [["present", 1, source]], "native map supplies index and source and snapshots length");

  const error = new Error("native callback identity");
  assert.throws(() => map(["value"], () => { throw error; }), (caught) => caught === error);
  const callback = () => {};
  const result = [];
  const receiver = { map(fn) {
    assert.equal(this, receiver);
    assert.equal(fn, callback);
    assert.equal(arguments.length, 1);
    return result;
  } };
  assert.equal(map(receiver, callback), result, "no wrapper changes receiver, callback or result identity");
});
