/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import assert from "node:assert/strict";
import test from "node:test";
import { runInNewContext } from "node:vm";
import { VirRuntime } from "../../web/src/runtime/core.js";
import { validateBoundaryInterface } from "../../web/src/runtime/value-interfaces.js";

const pair = validateBoundaryInterface({
  native: { type: { tag: "floatArray" } },
  value: { tag: "float64Array" },
});

test("float array lifting copies from unaligned Wasm storage into transferable buffers", () => {
  const memory = new WebAssembly.Memory({ initial: 1 });
  const ptr = 13;
  const word = 0x7ff800000000003bn;
  new DataView(memory.buffer).setBigUint64(ptr, word, true);
  const runtime = new VirRuntime({
    memory,
    vir_obj_float_array_data: () => ptr,
    vir_obj_float_array_size: () => 1,
    vir_obj_byte_array_data: () => 41,
    vir_obj_byte_array_size: () => 2,
  });
  const bytePair = validateBoundaryInterface({
    native: { type: { tag: "byteArray" } }, value: { tag: "bytes" },
  });
  new Uint8Array(memory.buffer, 41, 2).set([7, 9]);
  try {
    for (const [type, TypedArray, expected] of [
      [pair, Float64Array, [NaN]],
      [bytePair, Uint8Array, [7, 9]],
    ]) {
      const first = runtime.liftObjectValue(type, 1, "result");
      const second = runtime.liftObjectValue(type, 1, "result");
      assert.ok(first instanceof TypedArray);
      assert.ok(first.buffer instanceof ArrayBuffer);
      assert.equal(first.byteOffset, 0);
      assert.equal(first.byteLength, first.buffer.byteLength);
      assert.notEqual(first.buffer, memory.buffer);
      assert.notEqual(first.buffer, second.buffer);
      const moved = structuredClone(first, { transfer: [first.buffer] });
      assert.throws(() => new Uint8Array(first.buffer), TypeError);
      assert.deepEqual([...moved], expected);
      assert.deepEqual([...second], expected);
      if (TypedArray === Float64Array) assert.equal(new BigUint64Array(moved.buffer)[0], word);
    }
    assert.equal(new DataView(memory.buffer).getBigUint64(ptr, true), word);
  } finally { runtime.dispose(); }
});

test("float array lowering validates views and releases the temporary allocation", () => {
  const memory = new WebAssembly.Memory({ initial: 1 });
  const frees = [], calls = [];
  let grow = false, fail = false, allocations = 0;
  const trap = new WebAssembly.RuntimeError("constructor trapped");
  let trapping = false;
  const runtime = new VirRuntime({
    memory,
    vir_alloc_bytes(size) {
      allocations++;
      assert.equal(size, 8);
      if (grow) memory.grow(1);
      return 13;
    },
    vir_obj_float_array(ptr, length) {
      calls.push([ptr, length]);
      if (length === 1) assert.equal(new DataView(memory.buffer).getBigUint64(ptr, true), 0x8000000000000000n);
      if (trapping) throw trap;
      return fail ? 0 : 7;
    },
    vir_free_bytes: ptr => frees.push(ptr),
  });
  try {
    const lower = input => runtime.makeObjectValue(pair, input, "argument");
    const detached = new Float64Array(0);
    structuredClone(detached, { transfer: [detached.buffer] });
    for (const invalid of [[-0], Float32Array.of(-0), { [Symbol.toStringTag]: "Float64Array" }])
      assert.throws(() => lower(invalid), /must be a Float64Array/);
    assert.throws(() => lower(detached), /attached buffer/);
    assert.equal(allocations, 0);
    assert.equal(lower(new Float64Array(0)), 7);
    assert.equal(allocations, 0);
    assert.equal(lower(runInNewContext("Float64Array.of(-0)")), 7);

    const wasmView = new Float64Array(memory.buffer, 64, 1);
    wasmView[0] = -0;
    grow = true;
    assert.equal(lower(wasmView), 7);
    assert.equal(wasmView.byteLength, 0);
    grow = false;
    fail = true;
    assert.throws(() => lower(Float64Array.of(-0)), /could not be lowered to a Lean FloatArray/);
    assert.deepEqual(calls, [[0, 0], [13, 1], [13, 1], [13, 1]]);
    assert.deepEqual(frees, [13, 13, 13]);

    trapping = true;
    assert.throws(() => lower(Float64Array.of(-0)), error => error === trap);
    assert.equal(runtime.failure, trap);
    assert.deepEqual(frees, [13, 13, 13], "cleanup does not reenter a retired Wasm instance");
  } finally { runtime.dispose(); }
});

test("byte array lowering validates foreign views and owns the allocation before copying", () => {
  const memory = new WebAssembly.Memory({ initial: 1 });
  const allocations = [], frees = [];
  let grow = false, detach;
  const runtime = new VirRuntime({
    memory,
    vir_alloc_bytes(size) {
      allocations.push(size);
      if (grow) memory.grow(1);
      if (detach !== undefined) structuredClone(detach, { transfer: [detach.buffer] });
      return 13;
    },
    vir_obj_byte_array(ptr, size) {
      assert.equal(size, 1);
      assert.equal(new Uint8Array(memory.buffer)[ptr], 19);
      return 5;
    },
    vir_free_bytes: ptr => frees.push(ptr),
  });
  const bytePair = validateBoundaryInterface({
    native: { type: { tag: "byteArray" } }, value: { tag: "bytes" },
  });
  const lower = input => runtime.makeObjectValue(bytePair, input, "argument");
  try {
    const detached = new Uint8Array(1);
    structuredClone(detached, { transfer: [detached.buffer] });
    assert.throws(() => lower(detached), /attached buffer/);
    assert.throws(() => lower(new Uint8ClampedArray(1)), /must be a Uint8Array/);
    assert.deepEqual(allocations, []);

    assert.equal(lower(runInNewContext("Uint8Array.of(19)")), 5);
    const borrowed = new Uint8Array(memory.buffer, 64, 1);
    borrowed[0] = 19;
    grow = true;
    assert.equal(lower(borrowed), 5);
    assert.equal(borrowed.byteLength, 0);

    grow = false;
    detach = Uint8Array.of(19);
    assert.throws(() => lower(detach), TypeError);
    assert.deepEqual(allocations, [1, 1, 1]);
    assert.deepEqual(frees, [13, 13, 13]);
    assert.equal(runtime.failure, null);
  } finally { runtime.dispose(); }
});
