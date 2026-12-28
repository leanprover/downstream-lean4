/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import test from "node:test";
import { VirRuntime } from "../../web/src/runtime/core.js";
import { validateInterfaceType } from "../../web/src/runtime/interface-manifest.js";
import {
  arrayBoundary,
  boundary,
  nativeDescriptor,
  nativeField,
  objectBoundary,
  objectConstructor,
  primitiveBoundary,
} from "../support/interface-fixtures.mjs";

test("runtime operations are non-enumerable methods on one prototype", () => {
  const prototype = VirRuntime.prototype;
  assert.equal(Object.getPrototypeOf(prototype), Object.prototype);
  for (const method of [
    "call", "dispose", "makeLeanObjectHandleResource", "makeObjectUint64",
    "nativeValueCodec", "liftObjectFunction", "makeObjectExpr",
  ]) {
    const { value, enumerable, configurable, writable } =
      Object.getOwnPropertyDescriptor(prototype, method);
    assert.equal(typeof value, "function", method);
    assert.equal(enumerable, false, method);
    assert.equal(configurable, true, method);
    assert.equal(writable, true, method);
  }
});

test("admitted nested callbacks remain result-only", () => {
  const nat = primitiveBoundary("nat", "bigint");
  const callback = boundary(
    nativeDescriptor("leanObject", {}, {
      signature: { args: [nat.native], result: nat.native, effect: "pure" },
    }),
    { tag: "function", args: [nat.value], result: nat.value },
  );
  const nestedArray = arrayBoundary(callback.native, callback.value);
  const nested = validateInterfaceType(objectBoundary(
    "Callbacks",
    [objectConstructor("Callbacks.mk", {
      objectFieldCount: 1,
      usizeFieldCount: 0,
      scalarByteSize: 0,
    }, [nativeField("values", nestedArray.native, { tag: "object", index: 0 })])],
    {
      tag: "record",
      fields: [{ key: "values", path: [0], value: nestedArray.value }],
    },
  ));
  assert.equal(VirRuntime.prototype.objectArgumentSupported(nested), false);
  assert.equal(VirRuntime.prototype.objectResultSupported(nested), true);
});
