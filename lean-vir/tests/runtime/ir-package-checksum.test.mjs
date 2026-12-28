/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import test from "node:test";
import { irPackageManifestChecksum } from "../../web/src/runtime/ir-package.js";

function referenceChecksum(bytes) {
  let hash = 14695981039346656037n;
  for (const byte of bytes) {
    hash = BigInt.asUintN(64, (hash ^ BigInt(byte)) * 1099511628211n);
  }
  return hash;
}

test("IR package manifest checksum matches FNV-1a-64 vectors", () => {
  const encoder = new TextEncoder();
  for (const [input, expected] of [
    ["", 0xcbf29ce484222325n],
    ["a", 0xaf63dc4c8601ec8cn],
    ["hello", 0xa430d84680aabd0bn],
    ["foobar", 0x85944171f73967e8n],
  ]) {
    assert.equal(irPackageManifestChecksum(encoder.encode(input)), expected, input);
  }
});

test("IR package manifest checksum matches the reference on binary byte views", () => {
  let state = 0x23456789;
  const bytes = Uint8Array.from({ length: 65_536 }, () => {
    state = (Math.imul(state, 1_664_525) + 1_013_904_223) >>> 0;
    return state >>> 24;
  });
  for (const view of [
    Uint8Array.from({ length: 256 }, (_, byte) => byte),
    bytes,
    bytes.subarray(17, 18),
    bytes.subarray(17, 17),
    bytes.subarray(53, 4099),
    Buffer.from(bytes.buffer, 9, 14),
  ]) {
    assert.equal(irPackageManifestChecksum(view), referenceChecksum(view),
      `byte offset ${view.byteOffset}, length ${view.byteLength}`);
  }
});
