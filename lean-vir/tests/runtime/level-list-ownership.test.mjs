/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
import assert from "node:assert/strict";
import test from "node:test";
import { VirRuntime } from "../../web/src/runtime/core.js";

test("a hole in Expr universe levels rejects and releases the lowered prefix", () => {
  const released = [];
  const runtime = Object.create(VirRuntime.prototype);
  runtime.exports = { vir_obj_dec: obj => released.push(obj) };
  runtime.makeObjectLevel = () => 42;
  runtime.makeObjectListFromOwnedElements = () => assert.fail("sparse levels reached the list builder");
  const levels = [{ kind: "zero" }];
  levels.length = 2;
  assert.throws(() => runtime.makeObjectLevelList(levels, "levels"), /levels\[1\] is missing/);
  assert.deepEqual(released, [42]);
});

for (const failAt of [0, 1, 2]) {
  test(`specialized level-list scratch preserves transfer on ${failAt ? `failure ${failAt}` : "success and growth"}`, () => {
    const memory = new WebAssembly.Memory({ initial: 1 });
    const owned = new Map([[20, []], [30, []], [40, []]]);
    const allocations = [], freed = [], released = [];
    let calls = 0, next = 100;
    const release = obj => {
      if (obj === 1) return;
      assert.ok(owned.has(obj), `object ${obj} is released once`);
      const children = owned.get(obj);
      owned.delete(obj); released.push(obj);
      for (const child of children) release(child);
    };
    const runtime = Object.create(VirRuntime.prototype);
    runtime.exports = {
      memory,
      vir_obj_scalar: () => 1,
      vir_alloc_bytes: size => { allocations.push(size); return 64; },
      vir_free_bytes: ptr => freed.push(ptr),
      vir_obj_dec: release,
      vir_obj_ctor(tag, ptr, count) {
        assert.equal(tag, 1); assert.equal(count, 2);
        const view = new DataView(memory.buffer);
        const children = [view.getUint32(ptr, true), view.getUint32(ptr + 4, true)];
        calls++;
        if (calls === failAt) return 0;
        const result = next++;
        owned.set(result, children);
        if (calls === 1) memory.grow(1);
        return result;
      },
    };
    const elements = [20, 30, 40];
    let result = 0;
    try {
      if (failAt) assert.throws(() => runtime.makeObjectListFromOwnedElements(elements, "levels"), /could not be lowered/);
      else {
        result = runtime.makeObjectListFromOwnedElements(elements, "levels");
        assert.deepEqual(elements, []);
        assert.deepEqual(released, [], "success transfers every input into the result");
      }
    } finally {
      runtime.releaseOwnedObjects(elements);
      if (result) release(result);
    }
    assert.deepEqual(allocations, [8], "one pointer buffer belongs to this loop");
    assert.deepEqual(freed, [64]);
    assert.equal(owned.size, 0);
    assert.deepEqual(released.filter(obj => obj < 100).sort(), [20, 30, 40]);
  });
}

test("a rejected Expr releases every child reference it took", () => {
  const counts = new Map();
  let next = 100, rejectName = false;
  const add = (obj, delta) => {
    assert.ok(counts.get(obj) > 0, `object ${obj} is live`);
    counts.set(obj, counts.get(obj) + delta);
  };
  const create = (...children) => {
    for (const child of children) add(child, -1);
    counts.set(++next, 1);
    return next;
  };
  const runtime = Object.create(VirRuntime.prototype);
  runtime.exports = {
    vir_obj_inc: obj => add(obj, 1),
    vir_obj_dec: obj => add(obj, -1),
    vir_obj_expr_app: (fn, arg) => create(fn, arg),
    vir_obj_expr_let: (_name, _length, type, value, body) => rejectName ? 0 : create(type, value, body),
  };
  runtime.makeObjectDecimal = () => create();
  runtime.withWasmString = (text, _label, callback) => callback(64, text.length);
  const leaf = { kind: "bvar", index: 0 };
  // The third read, for construction, gives a child that was never lowered.
  const unstable = (expr, key) => {
    let reads = 0;
    return Object.defineProperty(expr, key, { get: () => ++reads < 3 ? leaf : { ...leaf } });
  };
  const letExpr = () => ({ kind: "let", name: "x", type: leaf, value: leaf, body: leaf });
  const lower = expr => runtime.makeObjectExpr(expr, "expr");
  const balanced = () => assert.ok([...counts.values()].every(count => count === 0), "every reference is released");

  for (const expr of [
    unstable({ kind: "app", fn: leaf }, "arg"),
    unstable(letExpr(), "value"),
    unstable(letExpr(), "body"),
  ]) {
    assert.throws(() => lower(expr), /changed while it was read/);
    balanced();
  }
  rejectName = true;
  assert.throws(() => lower(letExpr()), /not a dotted Lean name/);
  balanced();
  rejectName = false;
  for (const expr of [letExpr(), { kind: "app", fn: leaf, arg: leaf }]) {
    const result = lower(expr);
    assert.equal(counts.get(result), 1);
    runtime.exports.vir_obj_dec(result);
  }
});
