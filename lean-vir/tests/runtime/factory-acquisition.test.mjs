/* Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. */
import assert from "node:assert/strict";
import test from "node:test";
import * as browser from "../../web/src/vir-runtime.js";
import * as node from "../../web/src/vir-runtime-node.js";
import { VirRuntime } from "../../web/src/runtime/core.js";
import { createVirRuntimeFactory as createNeutralFactory, VirRuntimeFactory } from "../../web/src/runtime/factory.js";

const { createVirRuntimeFactory } = browser;

// A real Wasm module exporting one page of memory, sufficient for an unloaded
// runtime. No package, compiler, or mocked WebAssembly implementation is needed.
const wasmBytes = Uint8Array.of(
  0, 97, 115, 109, 1, 0, 0, 0,
  5, 3, 1, 0, 1,
  7, 10, 1, 6, 109, 101, 109, 111, 114, 121, 2, 0,
);

function deferred() {
  let resolve, reject;
  const promise = new Promise((yes, no) => { resolve = yes; reject = no; });
  return { promise, resolve, reject };
}

test("overlapping runtimes share acquisition and compilation, not memory", async () => {
  const bytes = deferred();
  let fetches = 0;
  const factory = createVirRuntimeFactory({
    wasmUrl: "runtime.wasm",
    fetchBytes: () => { fetches++; return bytes.promise; },
    defaultHostBindings: () => ({}),
  });
  const first = factory.createRuntime();
  const second = factory.createRuntime();
  bytes.resolve(wasmBytes);
  const [a, b] = await Promise.all([first, second]);
  try {
    assert.equal(fetches, 1);
    assert.equal(a.module, b.module);
    assert.equal(await factory.module(), a.module);
    assert.notEqual(a.exports.memory, b.exports.memory);
    new Uint8Array(a.exports.memory.buffer)[0] = 37;
    assert.equal(new Uint8Array(b.exports.memory.buffer)[0], 0);
    a.dispose();
    b.requireLiveRuntime();
  } finally {
    a.dispose();
    b.dispose();
  }
});

test("overlapping acquisition failure is shared and a later request retries", async () => {
  const bytes = deferred();
  const failure = new Error("fetch failed");
  let fetches = 0;
  const factory = createVirRuntimeFactory({
    wasmUrl: "runtime.wasm",
    fetchBytes: () => ++fetches === 1 ? bytes.promise : wasmBytes,
  });
  const first = assert.rejects(factory.module(), error => error === failure);
  const second = assert.rejects(factory.module(), error => error === failure);
  // Allow the shared fetch operation to start before failing it.
  await Promise.resolve();
  bytes.reject(failure);
  await Promise.all([first, second]);
  assert.equal(fetches, 1);
  const [a, b] = await Promise.all([factory.module(), factory.module()]);
  assert.equal(fetches, 2);
  assert.equal(a, b);
  assert.equal(await factory.module(), a);
});

test("synchronously throwing fetch can retry", async () => {
  const failure = new Error("synchronous fetch failure");
  let fetches = 0;
  const factory = createVirRuntimeFactory({
    wasmUrl: "runtime.wasm",
    fetchBytes: () => {
      if (++fetches === 1) throw failure;
      return wasmBytes;
    },
  });
  await assert.rejects(factory.module(), error => error === failure);
  assert.ok(await factory.module() instanceof WebAssembly.Module);
  assert.equal(fetches, 2);
});

test("explicit bytes and precompiled modules never fetch", async () => {
  const fetchBytes = () => { throw new Error("unexpected fetch"); };
  const bytesFactory = createVirRuntimeFactory({ wasmBytes, fetchBytes });
  const [a, b] = await Promise.all([bytesFactory.module(), bytesFactory.module()]);
  assert.equal(a, b);
  const moduleFactory = createVirRuntimeFactory({ wasmModule: a, fetchBytes });
  assert.equal(await moduleFactory.module(), a);
});

test("factory awaits one async compile and retains only the compiled module", async t => {
  const pending = deferred();
  const module = new WebAssembly.Module(wasmBytes);
  const compile = t.mock.method(WebAssembly, "compile", () => pending.promise);
  const factory = createVirRuntimeFactory({ wasmBytes });
  const first = factory.module(), second = factory.module();
  await Promise.resolve();
  assert.equal(compile.mock.callCount(), 1);
  assert.equal(factory.wasmModule, null);
  pending.resolve(module);
  assert.deepEqual(await Promise.all([first, second]), [module, module]);
  assert.equal(factory.wasmBytes, null);
});

for (const [label, api] of [["browser", browser], ["Node", node]]) {
  test(`${label} factory constructor preserves explicit null instead of installing defaults`, async () => {
    for (const create of [options => new api.VirRuntimeFactory(options), api.createVirRuntimeFactory]) {
      const withDefaults = await create({ wasmBytes }).createRuntime();
      const withoutDefaults = await create({ wasmBytes, defaultHostBindings: null }).createRuntime();
      try {
        assert.equal(typeof withDefaults.hostState.defaultBindings["browser.console.log"], "function");
        assert.deepEqual(withoutDefaults.hostState.defaultBindings, {});
        assert.equal(withoutDefaults.hostState.ownsDefaultHostBindings, false);
      } finally {
        withDefaults.dispose();
        withoutDefaults.dispose();
      }
    }
  });
}

test("failed compilation retains supplied bytes and can retry after repair", async () => {
  const mutableBytes = Uint8Array.from(wasmBytes);
  mutableBytes[0] = 1;
  const factory = createVirRuntimeFactory({ wasmBytes: mutableBytes });
  await assert.rejects(factory.module(), WebAssembly.CompileError);
  mutableBytes[0] = 0;
  assert.ok(await factory.module() instanceof WebAssembly.Module);
});

test("failed compilation of fetched bytes retries acquisition", async () => {
  let fetches = 0;
  const factory = createVirRuntimeFactory({
    wasmUrl: "runtime.wasm",
    fetchBytes: () => ++fetches === 1 ? Uint8Array.of(0) : wasmBytes,
  });
  await assert.rejects(factory.module(), WebAssembly.CompileError);
  const [a, b] = await Promise.all([factory.module(), factory.module()]);
  assert.equal(fetches, 2);
  assert.equal(a, b);
});

test("the neutral factory directly creates a flat managed runtime", async () => {
  const factory = createNeutralFactory({ wasmBytes });
  assert.equal(Object.getPrototypeOf(VirRuntimeFactory.prototype), Object.prototype);
  assert.equal(Object.getPrototypeOf(factory), VirRuntimeFactory.prototype);
  const runtime = await factory.createRuntime();
  try {
    assert.equal(Object.getPrototypeOf(runtime), VirRuntime.prototype);
    assert.deepEqual(runtime.hostState.defaultBindings, {});
  } finally {
    runtime.dispose();
  }
});
