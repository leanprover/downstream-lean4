/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import test from "node:test";
import { encodePackageContract } from "../../web/src/runtime/package-contract.js";
import { BinaryWriter } from "../../web/src/runtime/vir-codec.js";
import { primitiveBoundary } from "../support/interface-fixtures.mjs";

test("the writer rejects non-strings before reserving space", () => {
  const writer = new BinaryWriter();
  writer.u8(42);
  for (const value of [false, 0, null, undefined, { get length() { assert.fail("read length"); } }]) {
    assert.throws(() => writer.string(value), TypeError);
  }
  writer.string("a");
  assert.deepEqual(writer.take(), Uint8Array.of(42, 1, 0, 0, 0, 97));
});

test("the call contract preserves UTF-8 byte lengths and little-endian fields across growth", () => {
  const nameKey = "s61/";
  const target = "a".repeat(220) + "数".repeat(500) + "🌠";
  const bytes = encodePackageContract({
    exports: [{ nameKey, args: [], result: primitiveBoundary("nat", "bigint"), effect: "pure" }],
    hostImports: [{ nameKey, target, arity: 0x12345678, erasedPrefixArgs: 0x100, effect: "runtime" }],
  });
  const expected = Buffer.concat([
    Buffer.from([1, 0, 0, 0, 4, 0, 0, 0]), Buffer.from(nameKey),
    Buffer.from([0, 0, 0, 0, 0, 0]),
    Buffer.from([1, 0, 0, 0, 4, 0, 0, 0]), Buffer.from(nameKey),
    Buffer.from([0xbc, 0x06, 0, 0]), Buffer.from(target), // 1724 UTF-8 bytes
    Buffer.from([0x78, 0x56, 0x34, 0x12, 0, 1, 0, 0, 2]),
  ]);
  assert.deepEqual(Buffer.from(bytes), expected);
});
