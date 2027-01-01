/* Copyright (c) 2026 Lean FRO LLC. All rights reserved. */
import assert from "node:assert/strict";
import { getEventListeners } from "node:events";
import test from "node:test";

import { acquireRuntimeWasm, loadAssetBytes, loadWasmModule } from "../../web/app/vir-infoview-wasm.js";
import { prepareRuntime } from "../../web/src/vir-runtime.js";
import { descriptorContentId, sha256Hex } from "../../web/src/resources/descriptor.js";
import { VIR_COMPATIBILITY_VERSION } from "../../web/src/runtime/versions.js";

function wasmReturning(value) {
  return Uint8Array.of(
    0, 97, 115, 109, 1, 0, 0, 0, 1, 5, 1, 96, 0, 1, 127, 3, 2, 1, 0,
    7, 5, 1, 1, 102, 0, 0, 10, 6, 1, 4, 0, 65, value, 11,
  );
}

async function makeEmbeddedReply(wasmBytes) {
  const wasmSha256 = await sha256Hex(wasmBytes);
  const runtimeJs = new TextEncoder().encode("export default {};");
  const runtimeJsSha = await sha256Hex(runtimeJs);
  const descriptor = {
    schemaVersion: 2,
    logicalId: "runtime-test",
    kind: "runtime",
    compatibility: {
      leanRevision: "rev-test",
      virVersion: VIR_COMPATIBILITY_VERSION,
    },
    files: [
      {
        path: "vir-runtime.js",
        mediaType: "text/javascript",
        byteLength: runtimeJs.byteLength,
        sha256: runtimeJsSha,
      },
      {
        path: "vir-upstream.wasm",
        mediaType: "application/wasm",
        byteLength: wasmBytes.byteLength,
        sha256: wasmSha256,
      },
    ],
    fileEntries: [
      { role: "runtimeModule", path: "vir-runtime.js" },
      { role: "wasm", path: "vir-upstream.wasm" },
    ],
  };
  const contentId = await descriptorContentId(descriptor);
  return {
    contentId,
    descriptor,
    wasmBase64: Buffer.from(wasmBytes).toString("base64"),
    wasmBytes,
    wasmSha256,
  };
}

test("acquireRuntimeWasm validates options fail-closed", async () => {
  const session = { async call() { throw new Error("should not call"); } };
  const validId = "a".repeat(64);

  for (const bad of [undefined, null, [], "x", 42]) {
    await assert.rejects(acquireRuntimeWasm(bad), TypeError);
  }
  await assert.rejects(
    acquireRuntimeWasm({ rpcSession: session, expectedContentId: validId }),
    TypeError,
    "unknown option keys (such as expectedContentId typo) must fail closed",
  );
  for (const badSession of [undefined, null, {}, { call: 123 }]) {
    await assert.rejects(acquireRuntimeWasm({ rpcSession: badSession }), TypeError);
  }
  for (const badPath of [null, false, 123, {}]) {
    await assert.rejects(
      acquireRuntimeWasm({ rpcSession: session, wasmPath: badPath }),
      /wasmPath must be a string/,
    );
  }
  for (const badId of ["", "abc", "A".repeat(64), "z".repeat(64), 123, null]) {
    await assert.rejects(
      acquireRuntimeWasm({ rpcSession: session, expectedRuntimeContentId: badId }),
      TypeError,
    );
  }
  await assert.rejects(
    acquireRuntimeWasm({
      rpcSession: session,
      wasmPath: "web/public/vir-upstream.wasm",
      expectedRuntimeContentId: validId,
    }),
    /cannot combine expectedRuntimeContentId with explicit wasmPath/,
  );
  await assert.rejects(
    acquireRuntimeWasm({ rpcSession: session, signal: {} }),
    /AbortSignal/,
  );
});

test("a synchronous transport throw releases the pin and listener before retry", async () => {
  const pack = await makeEmbeddedReply(wasmReturning(30));
  const error = new Error("session closed");
  let calls = 0;
  const rpc = {
    call() {
      if (++calls === 1) throw error;
      return pack;
    },
  };
  const { signal } = new AbortController();
  await assert.rejects(pinned(rpc, pack, signal), { cause: error });
  assert.equal(getEventListeners(signal, "abort").length, 0);
  const retry = await acquireRuntimeWasm({
    rpcSession: rpc, wasmPath: "", expectedRuntimeContentId: pack.contentId, signal,
  });
  assert.equal(calls, 2);
  assert.deepEqual(retry.wasmBytes, pack.wasmBytes);
});

test("a matching pin still requires a compatible runtime with a Wasm payload", async () => {
  const pack = await makeEmbeddedReply(wasmReturning(11));
  const program = structuredClone(pack.descriptor);
  program.kind = "program";
  program.fileEntries = [{ role: "programSet", path: program.files[0].path }];
  const incompatible = structuredClone(pack.descriptor);
  incompatible.compatibility.virVersion++;
  const wrongMedia = structuredClone(pack.descriptor);
  wrongMedia.files.find(file => file.path === "vir-upstream.wasm").mediaType = "application/json";
  for (const [descriptor, expected] of [
    [program, /Expected VIR runtime bundle/],
    [incompatible, /unsupported resource runtime compatibility/],
    [wrongMedia, /Expected VIR Wasm payload/],
  ]) {
    const reply = { ...pack, descriptor, contentId: await descriptorContentId(descriptor) };
    await assert.rejects(pinned({ call: () => reply }, reply), expected);
  }
});

test("each failed pinned read releases its listener and admits a fresh retry", async () => {
  const good = await makeEmbeddedReply(wasmReturning(31));
  const other = await makeEmbeddedReply(wasmReturning(32));
  const rpc = heldSession();
  const { signal } = new AbortController();
  for (const [reply, expected] of [
    [new Error("transient RPC error"), /readRuntime failed/],
    [null, /readRuntime response must be an object/],
    [{ ...good, contentId: "0".repeat(64) }, /CONTENT_ID_MISMATCH/],
    [{ ...good, wasmBase64: other.wasmBase64 }, /resource integrity mismatch/],
    [other, /content ID mismatch/],
  ]) {
    const next = pinned(rpc, good, signal);
    const call = rpc.calls.at(-1);
    if (reply instanceof Error) call.reject(reply);
    else call.resolve(reply);
    await assert.rejects(next, expected);
    assert.equal(getEventListeners(signal, "abort").length, 0);
  }
  const retry = pinned(rpc, good, signal);
  rpc.calls.at(-1).resolve(good);
  assert.deepEqual((await retry).wasmBytes, good.wasmBytes);
});

function heldSession() {
  const calls = [];
  return {
    calls,
    call(method, params, { abortSignal }) {
      const { promise, resolve, reject } = Promise.withResolvers();
      calls.push({ method, params, abortSignal, resolve, reject });
      return promise;
    },
  };
}

function pinned(rpcSession, pack, signal) {
  return acquireRuntimeWasm({ rpcSession, expectedRuntimeContentId: pack.contentId, signal });
}

for (const path of ["", "widget.wasm"]) {
  const source = path ? "readAsset" : "readRuntime";
  const reply = pack => path ? { path, dataBase64: pack.wasmBase64 } : pack;

  test(`${source}: a replacement on the same position reads fresh bytes even while an old read is pending`, async () => {
    const a = await makeEmbeddedReply(wasmReturning(1));
    const b = await makeEmbeddedReply(wasmReturning(2));
    const rpc = heldSession();
    const first = loadWasmModule(rpc, path);
    const replacement = loadWasmModule(rpc, path);
    assert.equal(rpc.calls.length, 2);
    assert.equal(rpc.calls[0].method, `Lean.Vir.Infoview.${source}`);
    assert.deepEqual(rpc.calls[0].params, path ? { path } : {});
    rpc.calls[1].resolve(reply(b));
    const current = await replacement;
    assert.equal(new WebAssembly.Instance(current).exports.f(), 2);
    rpc.calls[0].resolve(reply(a));
    assert.equal(new WebAssembly.Instance(await first).exports.f(), 1);

    const stale = loadWasmModule(rpc, path);
    const retry = loadWasmModule(rpc, path);
    assert.equal(rpc.calls.length, 4);
    rpc.calls[2].reject(new Error("superseded"));
    await assert.rejects(stale, /superseded|readRuntime failed/);
    rpc.calls[3].resolve(reply(b));
    assert.equal(await retry, current, "equal bytes still reuse compilation");
  });

  test(`${source}: independent unpinned consumers can abort even if the RPC ignores cancellation`, async () => {
    const rpcSession = heldSession();
    const ctrl = new AbortController();
    const options = { rpcSession, wasmPath: path };
    const first = acquireRuntimeWasm({ ...options, signal: ctrl.signal });
    const peer = acquireRuntimeWasm({ ...options, signal: new AbortController().signal });
    assert.equal(rpcSession.calls.length, 2);
    ctrl.abort("closed");
    await assert.rejects(first, { name: "AbortError", cause: "closed" });
    assert.ok(rpcSession.calls[0].abortSignal.aborted);
    assert.ok(!rpcSession.calls[1].abortSignal.aborted);
    rpcSession.calls[0].reject(new Error("late rejection"));
    const pack = await makeEmbeddedReply(wasmReturning(3));
    rpcSession.calls[1].resolve(reply(pack));
    const result = await peer;
    assert.deepEqual(result.wasmBytes, pack.wasmBytes);
    assert.equal(result.wasmSha256, pack.wasmSha256);
    assert.equal(result.source, path ? "asset" : "runtime");
    assert.equal(result.wasmPath, path || null);
    assert.equal(result.contentId, path ? null : pack.contentId);
    assert.deepEqual(result.compatibility, path ? null : pack.descriptor.compatibility);
    if (path) assert.equal(result.runtimeManifest, null);
  });
}

test("loadAssetBytes rejects invalid paths and prior cancellation before dispatch", async () => {
  let calls = 0;
  const rpc = {
    call(_method, { path }) {
      calls++;
      return { path, dataBase64: "AQ==" };
    },
  };
  for (const path of [undefined, null, "", 42]) {
    await assert.rejects(loadAssetBytes(rpc, path), TypeError);
  }
  await assert.rejects(loadAssetBytes(rpc, "app.wasm", AbortSignal.abort()), { name: "AbortError" });
  assert.equal(calls, 0);
});

test("assets require a matching path and an independent manifest to prepare", async () => {
  const pack = await makeEmbeddedReply(wasmReturning(3));
  const wasmPath = "app.wasm";
  let path = "other.wasm";
  const rpcSession = { call: async () => ({ path, dataBase64: "AQID" }) };
  await assert.rejects(acquireRuntimeWasm({ rpcSession, wasmPath }), /path mismatch/);
  path = wasmPath;
  const asset = await acquireRuntimeWasm({ rpcSession, wasmPath });
  assert.deepEqual(asset.wasmBytes, Uint8Array.of(1, 2, 3));
  await assert.rejects(prepareRuntime({
    wasmBytes: asset.wasmBytes,
    runtimeManifest: { contentId: pack.contentId, descriptor: pack.descriptor },
    expectedRuntimeContentId: pack.contentId,
  }), { phase: "integrity" });
});

test("concurrent module loads compile shared bytes without cloning them", async t => {
  const pack = await makeEmbeddedReply(wasmReturning(12));
  const rpc = heldSession();
  const clone = t.mock.method(globalThis, "structuredClone");
  const load = () => loadWasmModule(rpc, "", pack.contentId);
  const modules = Promise.all([load(), load()]);
  assert.equal(rpc.calls.length, 1);
  rpc.calls[0].resolve(pack);
  const [first, second] = await modules;
  assert.equal(first, second);
  assert.equal(new WebAssembly.Instance(first).exports.f(), 12);
  assert.equal(clone.mock.callCount(), 0);
});

test("only concurrent peers with the same session and pin share, with independently transferable results", async () => {
  const a = await makeEmbeddedReply(wasmReturning(7));
  const b = await makeEmbeddedReply(wasmReturning(8));
  const rpc = heldSession();
  const other = heldSession();
  const callers = [
    pinned(rpc, a), pinned(rpc, a), pinned(rpc, b), pinned(other, a),
    loadWasmModule(rpc), loadWasmModule(rpc, "", a.contentId),
  ];
  assert.equal(rpc.calls.length, 3);
  assert.equal(other.calls.length, 1);
  rpc.calls[0].resolve(a);
  rpc.calls[1].resolve(b);
  rpc.calls[2].resolve(b);
  other.calls[0].resolve(a);
  const [first, peer, changed, separate, shell, sharedModule] = await Promise.all(callers);
  assert.equal(changed.contentId, b.contentId);
  assert.equal(separate.contentId, a.contentId);
  assert.equal(new WebAssembly.Instance(shell).exports.f(), 8);
  assert.equal(first.wasmBytes.byteOffset, 0);
  assert.equal(first.wasmBytes.buffer.byteLength, first.wasmBytes.byteLength);
  const workerBytes = structuredClone(first.wasmBytes, { transfer: [first.wasmBytes.buffer] });
  assert.equal(first.wasmBytes.byteLength, 0);
  assert.deepEqual(workerBytes, a.wasmBytes);
  assert.equal(new WebAssembly.Instance(sharedModule).exports.f(), 7);
  first.runtimeManifest.descriptor.logicalId = "changed";
  assert.deepEqual(peer.wasmBytes, a.wasmBytes);
  const runtime = await prepareRuntime({
    wasmBytes: peer.wasmBytes,
    runtimeManifest: peer.runtimeManifest,
    expectedRuntimeContentId: a.contentId,
  });
  assert.equal(new WebAssembly.Instance(runtime.share().module).exports.f(), 7);

  const again = pinned(rpc, a);
  assert.equal(rpc.calls.length, 4, "a completed pin is not a cache entry");
  rpc.calls[3].resolve(b);
  await assert.rejects(again, /content ID mismatch/);
});

test("a pinned retry rejoins a live peer after one caller cancels", async () => {
  const pack = await makeEmbeddedReply(wasmReturning(9));
  const rpc = heldSession();
  const a = new AbortController();
  const b = new AbortController();
  const first = pinned(rpc, pack, a.signal);
  const peer = pinned(rpc, pack, b.signal);
  a.abort("stop");
  await assert.rejects(first, { name: "AbortError", cause: "stop" });
  assert.equal(rpc.calls[0].abortSignal.aborted, false);
  const rejoined = pinned(rpc, pack, new AbortController().signal);
  assert.equal(rpc.calls.length, 1);
  rpc.calls[0].resolve(pack);
  assert.equal((await peer).contentId, pack.contentId);
  assert.equal((await rejoined).contentId, pack.contentId);
  assert.equal(getEventListeners(b.signal, "abort").length, 0);
  await assert.rejects(pinned(rpc, pack, a.signal), { name: "AbortError" });
  assert.equal(rpc.calls.length, 1);
});

test("a retry inside the last abort handler survives a late transport failure", async () => {
  const pack = await makeEmbeddedReply(wasmReturning(12));
  const rpc = heldSession();
  const a = new AbortController();
  const b = new AbortController();
  const retired = [pinned(rpc, pack, a.signal), pinned(rpc, pack, b.signal)];
  const original = rpc.calls[0];
  let retry;
  original.abortSignal.addEventListener("abort", () => {
    retry = pinned(rpc, pack);
  }, { once: true });
  a.abort();
  assert.equal(original.abortSignal.aborted, false);
  b.abort();
  assert.equal(original.abortSignal.aborted, true);
  assert.equal(rpc.calls.length, 2, "the cancelled request must be forgotten before dispatching abort");
  original.reject(new Error("late"));
  for (const promise of retired) await assert.rejects(promise, { name: "AbortError" });
  const joined = pinned(rpc, pack);
  assert.equal(rpc.calls.length, 2);
  rpc.calls[1].resolve(pack);
  await Promise.all([retry, joined]);
});

test("the first consumer owns the request before synchronous host reentry or abort", async () => {
  const pack = await makeEmbeddedReply(wasmReturning(10));
  const ctrl = new AbortController();
  let nested, calls = 0;
  const session = {
    call() {
      if (++calls === 1) nested = pinned(session, pack);
      return pack;
    },
  };
  const first = await pinned(session, pack);
  assert.equal((await nested).contentId, first.contentId);
  assert.equal(calls, 1);
  let transport;
  const cancel = {
    call(_method, _params, { abortSignal }) {
      transport = abortSignal;
      ctrl.abort("during dispatch");
      return pack;
    },
  };
  await assert.rejects(pinned(cancel, pack, ctrl.signal), { name: "AbortError", cause: "during dispatch" });
  assert.ok(transport.aborted);
});
