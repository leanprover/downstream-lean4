/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { identityBindings, methodBindings, propertyGetters } from "./vir-js-value-bindings.js";

// Literal lowering needs own data properties, not assignment through inherited
// setters. This uses the mutable JS Object.defineProperty function, not the
// unobservable ECMA-262 CreateDataPropertyOrThrow abstract operation: a caller
// that replaces the function can observe or interrupt construction.
// A null-prototype descriptor cannot inherit getter/setter descriptor fields.
// A name that the object neither has nor inherits has no setter, so assignment
// does the same and is much faster.
function defineLiteralProperty(object, name, value) {
  if (!(name in object)) {
    object[name] = value;
    return;
  }
  Object.defineProperty(object, name, {
    __proto__: null, value, writable: true, enumerable: true, configurable: true,
  });
}

// JSX compiler lowering only. Structural argument lifting creates the fresh
// dense native array after all child actions; publishing it makes no copy.
// A lifting failure can therefore follow effects from later children than in
// the former per-child construction path.
function arrayFromLiteralValues(values) {
  return values;
}

// Takes layout, values and present bits. `layout` is JSON for [name] or
// [name, slot] entries, in source order. An entry with a slot is present only
// when that bit of `present` is set, and `values` holds the present values
// alone. Names never change, so `literalLayouts` keeps each parsed layout for as
// long as the runtime. Do not use for...of: a replaced Array.prototype iterator
// must not omit or reorder properties that a JavaScript literal would define.
function objectFromLiteralLayout(literalLayouts, { fst: layout, snd: { fst: values, snd: present } }) {
  let entries = literalLayouts.get(layout);
  if (entries === undefined) literalLayouts.set(layout, entries = JSON.parse(layout));
  const object = {};
  let next = 0;
  for (let index = 0; index < entries.length; index++) {
    const entry = entries[index];
    if (entry.length > 1 && (present >>> entry[1] & 1) === 0) continue;
    defineLiteralProperty(object, entry[0], values[next++]);
  }
  return object;
}

function spreadProperties(object, source) {
  const copy = { ...source };
  const names = Reflect.ownKeys(copy);
  // As above, without an array iterator.
  for (let index = 0; index < names.length; index++) {
    defineLiteralProperty(object, names[index], copy[names[index]]);
  }
  return undefined;
}

function typedArrayFromBytes(Constructor, bytes) {
  if (bytes.byteLength % Constructor.BYTES_PER_ELEMENT !== 0) {
    throw new RangeError("byte length must be a multiple of the typed-array element size");
  }
  // ByteArray lifting already supplies a private copy. A subview needs a
  // buffer containing exactly the visible bytes.
  const buffer = bytes.byteOffset === 0 && bytes.byteLength === bytes.buffer.byteLength
    ? bytes.buffer
    : bytes.slice().buffer;
  return new Constructor(buffer);
}

function typedArrayBytes(value) {
  return new Uint8Array(value.buffer, value.byteOffset, value.byteLength);
}

const JS_COLLECTION_BINDINGS = Object.freeze({
  "js.arrayBuffer.create": (length) => new ArrayBuffer(length),
  "js.arrayBuffer.ofBytes": (bytes) => bytes.slice().buffer,
  "js.arrayBuffer.toBytes": (buffer) => new Uint8Array(buffer),
  "js.float32Array.create": (length) => new Float32Array(length),
  "js.float32Array.ofBytes": (bytes) => typedArrayFromBytes(Float32Array, bytes),
  "js.float32Array.toBytes": typedArrayBytes,
  "js.float32Array.ofArray": (values) => Float32Array.from(values),
  "js.float32Array.toArray": (value) => Array.from(value),
  "js.uint16Array.create": (length) => new Uint16Array(length),
  "js.uint16Array.ofBytes": (bytes) => typedArrayFromBytes(Uint16Array, bytes),
  "js.uint16Array.toBytes": typedArrayBytes,
  "js.uint16Array.ofArray": (values) => Uint16Array.from(values),
  "js.uint16Array.toArray": (value) => Array.from(value),
  "js.uint32Array.create": (length) => new Uint32Array(length),
  "js.uint32Array.ofBytes": (bytes) => typedArrayFromBytes(Uint32Array, bytes),
  "js.uint32Array.toBytes": typedArrayBytes,
  "js.uint32Array.ofArray": (values) => Uint32Array.from(values),
  "js.uint32Array.toArray": (value) => Array.from(value),
  "js.uint8Array.create": (length) => new Uint8Array(length),
  "js.uint8Array.ofBytes": (bytes) => typedArrayFromBytes(Uint8Array, bytes),
  "js.uint8Array.toBytes": typedArrayBytes,
  "js.uint8ClampedArray.create": (length) => new Uint8ClampedArray(length),
  "js.uint8ClampedArray.ofBytes": (bytes) => typedArrayFromBytes(Uint8ClampedArray, bytes),
  "js.uint8ClampedArray.toBytes": typedArrayBytes,
  "js.typeof": (value) => typeof value,
  "js.json.parse": (text) => JSON.parse(text),
  "js.json.stringify": (value) => JSON.stringify(value),
  "js.date.now": () => Date.now(),
  "js.object.callMethod": (receiver, key, args) => Reflect.apply(receiver[key], receiver, args),
  "js.object.keys": (object) => Object.keys(object),
  "js.object.hasOwn": (object, key) => Object.hasOwn(object, key),
  "js.object.empty": () => ({}),
  "js.construction.field": defineLiteralProperty,
  "js.construction.element": (array, value) => defineLiteralProperty(array, array.length, value),
  "js.construction.arrayFromValues": arrayFromLiteralValues,
  "js.construction.spread": spreadProperties,
  "js.object.set": (object, name, value) => {
    object[name] = value;
    return undefined;
  },
  "js.object.get": (object, name) => object[name],
  ...identityBindings("js.value.function", [
    "unary", "nullary", "nullaryVoid", "binary", "ternary", "binaryVoid", "ternaryVoid",
    "unaryVoid",
  ]),
  "js.function.call": (fn, argument) => fn(argument),
  "js.function.callVoid": (fn, argument) => {
    fn(argument);
    return undefined;
  },
  "js.function.call0": (fn) => fn(),
  "js.function.call0Void": (fn) => {
    fn();
    return undefined;
  },
  "js.function.call2": (fn, first, second) => fn(first, second),
  "js.function.call2Void": (fn, first, second) => {
    fn(first, second);
    return undefined;
  },
  "js.function.call3": (fn, first, second, third) => fn(first, second, third),
  "js.function.call3Void": (fn, first, second, third) => {
    fn(first, second, third);
    return undefined;
  },
  "js.promise.resolve": (value) => Promise.resolve(value),
  "js.promise.reject": (reason) => Promise.reject(reason),
  "js.promise.all": (values) => Promise.all(values),
  ...methodBindings("js.promise", {
    catchPromise: [1, "catch"], thenValue: [1, "then"], thenPromise: [1, "then"],
    thenVoid: [1, "then"], thenValueWithRejection: [2, "then"],
    thenVoidWithRejection: [2, "then"], catchValue: [1, "catch"],
  }),
  "js.array.isArray": (value) => Array.isArray(value),
  "js.array.empty": () => [],
  ...identityBindings("js.array", ["ofFloats"]),
  ...methodBindings("js.array", {
    push: 1, map: 1, filter: 1, find: 1, some: 1, every: 1, forEach: 1, join: 1,
  }),
  ...propertyGetters("js.array", { length: "length" }),
  "js.array.item": (array, index) => array[index],
  "js.tuple2.first": (tuple) => tuple[0],
  "js.tuple2.second": (tuple) => tuple[1],
  ...propertyGetters("js.nodeList", { length: "length" }),
  ...methodBindings("js.nodeList", { item: 1 }),
  "js.nodeList.toArray": (nodeList) => Array.from(nodeList),
});

export function createJsCollectionHostBindings() {
  const literalLayouts = new Map();
  return {
    ...JS_COLLECTION_BINDINGS,
    "js.construction.objectFromLayout": (literal) => objectFromLiteralLayout(literalLayouts, literal),
  };
}
