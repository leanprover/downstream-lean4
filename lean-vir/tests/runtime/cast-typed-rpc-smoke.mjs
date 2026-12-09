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
  const { result: reply } = JSON.parse(envelope);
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
        entry => entry.target === "js.jsonSafeV1.decode").length, 2);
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
        assert.equal(runtime.hostState.callError, null);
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
    } finally { runtime.dispose(); }
    assert.throws(() => callback(reply), /disposed|fresh runtime/);
    assert.equal(runtime.exports.vir_resource_roots_active(), 0);

    // Trip the real guarded Wasm boundary as the private adapter helper enters.
    const failed = await createRuntime();
    try {
      const state = failed.call("CastTypedRpcValues.newModel");
      const handler = failed.call("CastTypedRpcValues.handler", state);
      const adapter = failed.interfaceManifest.codecOperations.find(
        entry => entry.entry.endsWith(".decodeStore"));
      assert.ok(adapter, "the admitted private adapter helper is present");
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
