/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { createVirRuntimeFactory } from "../../web/src/vir-runtime-node.js";
import { generateIrPackage } from "./shared.mjs";

const source = fileURLToPath(new URL("../../fixtures/runtime/CastTypedRpcValues.lean", import.meta.url));
const directory = await mkdtemp(join(tmpdir(), "vir-cast-typed-rpc-"));
try {
  const path = join(directory, "document.irpkg");
  await generateIrPackage("CastTypedRpcValues", source, path, "marked");
  const bytes = await readFile(path);
  const envelopePath = join(directory, "envelope.json");
  execFileSync("lake", ["env", "lean", "--run", source, envelopePath], { encoding: "utf8" });
  const envelope = await readFile(envelopePath, "utf8");
  const { result: reply, block } = JSON.parse(envelope);
  assert.equal(typeof reply, "object");
  assert.equal(reply.precise, "-900719925474099312345");
  assert.deepEqual(reply.choice, { kind: "some", value: { kind: "none" } });

  for (const profile of ["vir-upstream.wasm", "vir-upstream.dev.wasm"]) {
    const factory = createVirRuntimeFactory({
      wasmBytes: await readFile(new URL(`../../web/public/${profile}`, import.meta.url)),
    });
    const createRuntime = () => factory.createRuntime({ irPackageSet: [bytes] });
    const runtime = await createRuntime();
    let callback;
    try {
      const call = (name, ...args) => runtime.call(`CastTypedRpcValues.${name}`, ...args);
      assert.equal(runtime.interfaceManifest.hostImports.filter(
        entry => entry.target === "js.jsonSafeV1.decode").length, 7);
      assert.equal(call("check", reply), "ok");
      assert.equal(call("checkNat", "900719925474099312345"), true);
      assert.equal(call("checkNat", 42), false);
      const state = call("newModel");
      assert.equal(call("retained", state), "empty");
      callback = call("handler", state);
      const parse = JSON.parse;
      JSON.parse = () => assert.fail("the typed callback receives a parsed RPC reply");
      try { assert.equal(callback(reply), "ok"); }
      finally { JSON.parse = parse; }
      assert.equal(call("retainedOptional", null), "absent");
      assert.equal(call("retainedOptional", state), "ok");

      const roots = runtime.exports.vir_resource_roots_active();
      function expectShapeError(value, error) {
        assert.match(callback(value), error);
        assert.equal(runtime.exports.vir_resource_roots_active(), roots);
        assert.deepEqual(runtime.hostState.callFrames, []);
        assert.equal(runtime.failure, null);
        assert.equal(call("retained", state), "ok");
      }
      expectShapeError(null, /error: .*must be a record/);
      expectShapeError(envelope, /error: .*must be a record/);
      expectShapeError({ ...reply, title: 42 }, /error: .*must be a string/);
      expectShapeError({ ...reply, bytes: [256] }, /error: .*integer in 0\.\.255/);
      expectShapeError({ ...reply, precise: "-01" }, /error: .*canonical/);
      expectShapeError({ ...reply, sections: [{ kind: "other" }] }, /error: .*unknown variant/);
      expectShapeError({
        ...reply,
        entries: [...reply.entries, { fst: { kind: "anonymous" }, snd: "reject" }],
      }, /error: .*anonymous key/);
      assert.equal(callback(reply), "ok", "a later valid reply recovers");
      assert.equal(callback({ ...reply, choice: { kind: "none" } }), "different");
      runtime.exports.memory.grow(1);
      assert.equal(callback(reply), "ok");

      const failure = new Error("reply getter failed");
      const accessor = { ...reply, get title() { throw failure; } };
      assert.throws(() => callback(accessor), error => error === failure);

      const separate = await createRuntime();
      try {
        for (const nested of [runtime, separate]) {
          let nestedError;
          const nestedAccessor = {
            ...reply,
            get title() {
              try { return nested.call("CastTypedRpcValues.onlyString", 42); }
              catch (error) { nestedError = error; throw error; }
            },
          };
          assert.throws(() => callback(nestedAccessor), error => error === nestedError);
          assert.match(nestedError.message, /must be a string/);
          assert.equal(runtime.exports.vir_resource_roots_active(), roots);
          assert.equal(runtime.failure, null);
          assert.equal(nested.failure, null);
          assert.equal(callback(reply), "ok");
        }
      } finally { separate.dispose(); }

      const readItem = [];
      const item = index => ({ get count() {
        readItem.push(index);
        return String(index);
      } });
      const items = [item(1), item(2)];
      const batch = [item(3), item(4)];
      const lazyJson = { get hello() { readItem.push("json"); return true; } };
      const raw = Promise.resolve("raw Js.Any");
      const projection = { items, batch, json: lazyJson, raw, optional: { kind: "some", value: items[0] } };
      const projected = call("project", projection);
      assert.equal(projected.kind, "ok");
      assert.strictEqual(projected.value.items[0], items[0]);
      assert.strictEqual(projected.value.items[1], items[1]);
      assert.strictEqual(projected.value.batch, batch);
      assert.strictEqual(projected.value.json, lazyJson);
      assert.strictEqual(projected.value.raw, raw);
      assert.strictEqual(projected.value.optional.value, items[0]);
      assert.deepEqual(readItem, [], "the projection does not inspect any deferred value");
      assert.strictEqual(call("rawItem", projected.value.items[1]), items[1]);
      assert.deepEqual(call("readItem", projected.value.items[1]), { kind: "ok", value: 2n });
      assert.deepEqual(readItem, [2], "only the selected element was read");
      assert.deepEqual(call("readBatch", projected.value.batch), { kind: "ok", value: [3n, 4n] });
      assert.deepEqual(call("readLazyJson", projected.value.json), { kind: "ok", value: { hello: true } });
      assert.deepEqual(readItem, [2, 3, 4, "json"]);
      assert.equal(call("project", { ...projection, raw: undefined }).value.raw, undefined);
      const { raw: _raw, ...missing } = projection;
      assert.match(call("project", missing).value, /raw is missing/);
      const { json: _json, ...missingLazy } = projection;
      assert.match(call("project", missingLazy).value, /json is missing/);
      assert.throws(() => runtime.callWith({ argumentRepresentation: "json-safe-v1" },
        "CastTypedRpcValues.readItem", items[0]), /unsupported by json-safe-v1/);
      assert.throws(() => runtime.callWith({ resultRepresentation: "json-safe-v1" },
        "CastTypedRpcValues.project", projection), /unsupported by json-safe-v1/);
      assert.throws(() => runtime.callWith({ resultRepresentation: "json-safe-v1" },
        "CastTypedRpcValues.rawItem", items[0]), /unsupported by json-safe-v1/);
      assert.deepEqual(readItem, [2, 3, 4, "json"]);

      assert.equal(Object.getPrototypeOf(block.fields.data), Object.prototype);
      assert.equal(Object.hasOwn(block.fields.data, "__proto__"), true);
      assert.deepEqual(call("readBlock", block), { kind: "ok", value: block });
      assert.deepEqual(runtime.callWith({
        argumentRepresentation: "json-safe-v1", resultRepresentation: "json-safe-v1",
      }, "CastTypedRpcValues.blockIdentity", block), block);

      const shared = Object.assign(Object.create(null), { safe: "\ufeffλ🦀" });
      const lossless = {
        null: null, true: true, false: false, negative: -9007199254740991,
        fraction: -3.141592653589793, large: 1.275e24, tiny: 5e-324,
        shared: [shared, shared], arr: [], obj: {},
      };
      Object.defineProperty(lossless, "__proto__", { value: [true, null], enumerable: true });
      const expected = { ...lossless, shared: [{ safe: shared.safe }, { safe: shared.safe }] };
      assert.deepEqual(call("jsonIdentity", lossless), expected);
      // Keys that Object.prototype also has must become own data properties.
      const inherited = call("jsonIdentity", JSON.parse('{"constructor":1,"toString":2,"__proto__":3,"plain":4}'));
      assert.deepEqual(Object.getOwnPropertyDescriptors(inherited), Object.getOwnPropertyDescriptors(
        JSON.parse('{"constructor":1,"toString":2,"__proto__":3,"plain":4}')));
      assert.equal(Object.getPrototypeOf(inherited), Object.prototype);
      for (const text of ["", "\0a", "é", "λ🦀", "\ufeffx", "a".repeat(5000), "é🦀".repeat(3000)])
        assert.equal(call("onlyString", text), text);
      assert.equal(call("onlyString", "a\ud800b"), "a\ufffdb");
      assert.equal(call("jsonIdentity", -0), 0);
      for (const [value, decimal] of [
        [-0, "0/0"], [-123, "-123/0"], [-12.345, "-12345/3"],
        [1.25e+25, "12500000000000000000000000/0"], [3.125e-20, "3125/23"], [5e-324, "5/324"],
      ]) assert.equal(call("observeNumber", value), decimal);
      assert.throws(() => call("jsonOverflow"), /outside the finite JSON number range/);

      const cyclicArray = [true];
      cyclicArray.push(cyclicArray);
      const cyclicObj = { a: 12 };
      cyclicObj.b = cyclicObj;
      for (const bad of [NaN, Infinity, -Infinity, undefined, 7n, Symbol(), () => {},
        new Date(0), new Map(), /abc/, [, true], cyclicArray, cyclicObj, "\ud800"]) {
        const result = call("readLazyJson", { first: ["allocated", { a: 5 }], bad });
        assert.equal(result.kind, "error");
        assert.equal(runtime.exports.vir_resource_roots_active(), roots);
        assert.deepEqual(runtime.hostState.callFrames, []);
      }

      const jsonGetterError = new Error("nested JSON reply getter failed");
      assert.throws(() => call("readLazyJson", { a: [5, "ok"], b: { get field() {
        throw jsonGetterError;
      } } }), error => error === jsonGetterError);
      assert.equal(runtime.exports.vir_resource_roots_active(), roots);

      // Inject an allocator failure after the real bridge allocated the list
      // elements, before it transfers them to the Lean array.
      const allocate = runtime.allocByteLength;
      const exhausted = new Error("injected JSON pointer-array allocation failure");
      runtime.allocByteLength = function (size, label) {
        if (label.startsWith("JSON-safe decoder result") && label.endsWith(" pointer array")) throw exhausted;
        return allocate.call(this, size, label);
      };
      try {
        assert.throws(() => call("readLazyJson", ["first", 3, null]), error => error === exhausted);
      } finally { runtime.allocByteLength = allocate; }
      assert.equal(runtime.exports.vir_resource_roots_active(), roots);
      assert.deepEqual(call("readLazyJson", { finally: "recovered" }),
        { kind: "ok", value: { finally: "recovered" } });
      assert.equal(runtime.failure, null);
    } finally { runtime.dispose(); }
    assert.throws(() => callback(reply), /disposed|fresh runtime/);
    assert.equal(runtime.exports.vir_resource_roots_active(), 0);

    // Trip the real guarded Wasm boundary as the adapter helper enters.
    const failed = await createRuntime();
    try {
      const state = failed.call("CastTypedRpcValues.newModel");
      const handler = failed.call("CastTypedRpcValues.handler", state);
      const adapter = failed.interfaceManifest.codecOperations.find(
        entry => entry.entry.endsWith(".decodeStore"));
      assert.ok(adapter, "the admitted adapter helper is present");
      const invoke = failed.callResolvedObjects;
      failed.callResolvedObjects = function (entry, ...args) {
        if (entry === adapter) this.exports.vir_obj_nat(0xfffffff0, 32);
        return invoke.call(this, entry, ...args);
      };
      assert.throws(() => handler(reply), WebAssembly.RuntimeError);
      assert.ok(failed.failure instanceof WebAssembly.RuntimeError);
      assert.throws(() => handler(reply), /fresh runtime/);
    } finally { failed.dispose(); }
    console.log(`structured native RPC to retained Lean decoder passed (${profile})`);
  }
} finally { await rm(directory, { recursive: true, force: true }); }
