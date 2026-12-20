/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */
import assert from "node:assert/strict";
import test from "node:test";
import { ConstructorScratch } from "../../web/src/runtime/constructor-scratch.js";
import { VirRuntime } from "../../web/src/runtime/core.js";
import { VirHostState } from "../../web/src/runtime/host-state.js";
import { boundary, nativeDescriptor, nativeField, objectBoundary, objectConstructor } from "../support/interface-fixtures.mjs";

test("signed Wasm i32 offsets address the upper half of linear memory", () => {
  // This reservation is virtual; only the few bytes under test are touched.
  const ptr = 0x80000020;
  const signed = ptr | 0;
  const memory = { buffer: new ArrayBuffer(ptr + 64) };
  const state = new VirHostState();
  const runtime = new VirRuntime({
    memory,
    vir_alloc_bytes: () => signed,
    vir_free_bytes: () => {},
    vir_obj_tag: () => 0,
    vir_obj_is_scalar: () => 0,
    vir_obj_ctor_scalar_data: () => signed,
    vir_obj_ctor(tag, address, count) {
      assert.deepEqual([tag, address, count], [0, ptr, 1]);
      assert.equal(new DataView(memory.buffer, ptr, 4).getUint32(0, true), 71);
      return 42;
    },
    vir_last_trap_message: () => signed,
    vir_last_trap_message_size: () => 4,
    trap() { throw new WebAssembly.RuntimeError("unreachable"); },
  }, { hostState: state });
  try {
    const bytes = new TextEncoder().encode("trap");
    assert.equal(runtime.allocBytes(bytes), ptr);
    assert.equal(runtime.readWasmString(signed, 4), "trap");
    assert.deepEqual(runtime.readWasmBytes(signed, 4), bytes);
    runtime.writePointerArray(signed, [37]);
    assert.deepEqual(state.readObjectArgv(signed, 1), [37]);
    const word = boundary(nativeDescriptor("unsigned", { width: 32 }), { tag: "number" });
    const record = objectBoundary("Word", [objectConstructor("Word.mk", {
      objectFieldCount: 0, usizeFieldCount: 0, scalarByteSize: 4,
    }, [nativeField("value", word.native, { tag: "scalar", size: 4, offset: 0 })])],
    { tag: "record", fields: [{ key: "value", path: [0], value: word.value }] });
    assert.deepEqual(runtime.liftObjectValue(record, 42, "word"), { value: 37 });

    const scratch = new ConstructorScratch(runtime);
    try { assert.equal(scratch.createObjects(0, [71], "word"), 42); }
    finally { scratch.dispose(); }

    runtime.allocBytes(bytes);
    assert.throws(() => runtime.exports.trap(), /Lean runtime error: trap/);
  } finally { runtime.dispose(); }
});
