/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { assertResourceCompatibility } from "../src/resources/compatibility.js";
import {
  runtimeWasmFile, sha256Hex, validateEnvelope, verifyResourceFile,
} from "../src/resources/descriptor.js";

const wasmModuleCache = new Map();
// One generated shell normally serves a single pack. Keep only the last
// verified identity. Mutable runtimes and transferable bytes stay per caller.
let lastVerifiedRuntime;
const pendingBySession = new WeakMap();
const HEX64_RE = /^[0-9a-f]{64}$/;
const ACQUIRE_RUNTIME_WASM_KEYS = new Set([
  "rpcSession",
  "wasmPath",
  "expectedRuntimeContentId",
  "signal",
]);

function abortError(reason) {
  const error = new Error("VIR runtime Wasm acquisition aborted", { cause: reason });
  error.name = "AbortError";
  return error;
}

function normalizeWasmPath(path) {
  if (path === undefined || path === "") return "";
  if (typeof path !== "string") {
    throw new TypeError("VIR widget wasmPath must be a string. Omit it to use the embedded runtime.");
  }
  return path;
}

function validateAcquireRuntimeWasmOptions(options) {
  if (
    options === null ||
    typeof options !== "object" ||
    Array.isArray(options) ||
    Reflect.ownKeys(options).some(key => !ACQUIRE_RUNTIME_WASM_KEYS.has(key))
  ) {
    throw new TypeError(
      "acquireRuntimeWasm expects { rpcSession, wasmPath?, expectedRuntimeContentId?, signal? }",
    );
  }
  const { rpcSession, wasmPath, expectedRuntimeContentId, signal } = options;
  if (
    rpcSession === null ||
    (typeof rpcSession !== "object" && typeof rpcSession !== "function") ||
    typeof rpcSession.call !== "function"
  ) {
    throw new TypeError("acquireRuntimeWasm requires an rpcSession with a call method");
  }
  const path = normalizeWasmPath(wasmPath);
  if (expectedRuntimeContentId !== undefined) {
    if (typeof expectedRuntimeContentId !== "string" || !HEX64_RE.test(expectedRuntimeContentId)) {
      throw new TypeError("acquireRuntimeWasm expectedRuntimeContentId must be a 64-character lowercase hex SHA-256");
    }
    if (path !== "") {
      throw new TypeError(
        "acquireRuntimeWasm cannot combine expectedRuntimeContentId with explicit wasmPath " +
        "(readAsset returns raw Wasm bytes without a runtime manifest)",
      );
    }
  }
  if (signal !== undefined && !(signal instanceof AbortSignal)) {
    throw new TypeError("signal must be an AbortSignal");
  }
  return { rpcSession, path, expectedRuntimeContentId, signal };
}

export function decodeBase64Bytes(base64, label = "base64") {
  if (typeof base64 !== "string" || base64.length === 0) {
    throw new Error(`VIR widget ${label} must be a non-empty string`);
  }
  const binary = globalThis.atob(base64);
  const bytes = new Uint8Array(binary.length);
  for (let i = 0; i < binary.length; i += 1) {
    bytes[i] = binary.charCodeAt(i);
  }
  return bytes;
}

export async function loadAssetBytes(rpcSession, path, signal) {
  if (typeof path !== "string" || path.length === 0) {
    throw new TypeError("VIR asset path must be a non-empty string");
  }
  signal?.throwIfAborted();
  const response = await rpcSession.call("Lean.Vir.Infoview.readAsset", { path }, { abortSignal: signal });
  signal?.throwIfAborted();
  if (response?.path !== path) {
    throw new Error(`VIR asset response path mismatch: expected ${path}, got ${response?.path}`);
  }
  return decodeBase64Bytes(response.dataBase64, `asset ${path} dataBase64`);
}

async function readWasm({ rpcSession, path, expectedRuntimeContentId }, signal) {
  if (path !== "") {
    const wasmBytes = await loadAssetBytes(rpcSession, path, signal);
    return { wasmBytes, wasmSha256: await sha256Hex(wasmBytes), runtimeManifest: null };
  }

  let reply;
  try {
    reply = await rpcSession.call("Lean.Vir.Infoview.readRuntime", {}, { abortSignal: signal });
  } catch (cause) {
    throw new Error(
      "VIR widget has no wasmPath and Lean.Vir.Infoview.readRuntime failed. " +
      "Import Vir.Infoview and restart the Lean server, or set wasmPath.",
      { cause },
    );
  }
  signal?.throwIfAborted();
  if (reply === null || typeof reply !== "object" || Array.isArray(reply)) {
    throw new Error("VIR readRuntime response must be an object");
  }
  const { contentId, descriptor, wasmBase64 } = reply;
  const runtimeManifest = await validateEnvelope({ contentId, descriptor });
  signal?.throwIfAborted();
  if (expectedRuntimeContentId !== undefined && contentId !== expectedRuntimeContentId) {
    throw new Error(`VIR runtime content ID mismatch: expected ${expectedRuntimeContentId}, got ${contentId}`);
  }
  const manifest = runtimeManifest.descriptor;
  if (manifest.kind !== "runtime") throw new Error("Expected VIR runtime bundle");
  assertResourceCompatibility(manifest.compatibility);
  const file = runtimeWasmFile(manifest);
  const wasmBytes = decodeBase64Bytes(wasmBase64, "wasmBase64");
  await verifyResourceFile(wasmBytes, file);
  return { wasmBytes, wasmSha256: file.sha256, runtimeManifest };
}

// Only a caller-supplied identity can name a pending read across refreshes.
// Infoview retains position sessions for the lifetime of a file. Never keep
// completed buffers here, even on a WeakMap keyed by the session.
function subscribe(request) {
  const { rpcSession, expectedRuntimeContentId: id, signal } = request;
  let pending = id === undefined ? undefined : pendingBySession.get(rpcSession);
  if (id !== undefined && !pending) {
    pending = new Map();
    pendingBySession.set(rpcSession, pending);
  }
  const existing = pending?.get(id);
  const read = existing ?? { controller: new AbortController(), consumers: new Set() };
  const { controller, consumers } = read;

  function forget() {
    if (pending?.get(id) !== read) return;
    pending.delete(id);
    if (!pending.size) pendingBySession.delete(rpcSession);
  }

  const result = new Promise((resolve, reject) => {
    const consumer = { resolve, reject, signal, onAbort };
    function onAbort() {
      consumers.delete(consumer);
      reject(abortError(signal.reason));
      if (!consumers.size) {
        forget();
        controller.abort(signal.reason);
      }
    }
    consumers.add(consumer);
    signal?.addEventListener("abort", onAbort, { once: true });
  });

  if (!existing) {
    // Register the first consumer before the host can reenter or abort.
    pending?.set(id, read);
    function finish(deliver) {
      forget();
      for (const consumer of consumers) {
        consumer.signal?.removeEventListener("abort", consumer.onAbort);
        deliver(consumer);
      }
      consumers.clear();
    }
    readWasm(request, controller.signal).then(
      value => {
        // A sole consumer can take ownership. Module loaders only read.
        const shared = consumers.size > 1;
        finish(consumer => consumer.resolve({ value, shared }));
      },
      error => finish(consumer => consumer.reject(error)),
    );
  }
  return result;
}

async function acquireValidatedWasm(request) {
  const { signal, expectedRuntimeContentId } = request;
  if (signal?.aborted) throw abortError(signal.reason);
  if (expectedRuntimeContentId !== undefined || signal) return subscribe(request);
  return { value: await readWasm(request), shared: false };
}

/**
 * Read verified embedded Wasm, or raw project asset bytes and their digest.
 * Each caller owns its transferable buffer. The last cancellation signals the RPC.
 */
export async function acquireRuntimeWasm(options) {
  const request = validateAcquireRuntimeWasmOptions(options);
  const { value, shared } = await acquireValidatedWasm(request);
  if (request.signal?.aborted) throw abortError(request.signal.reason);
  // Only callers receiving the bytes can transfer them or mutate the manifest.
  const { wasmBytes, wasmSha256, runtimeManifest } = shared ? structuredClone(value) : value;
  return Object.freeze({
    source: runtimeManifest ? "runtime" : "asset",
    wasmPath: request.path || null,
    wasmBytes,
    wasmSha256,
    runtimeManifest,
    contentId: runtimeManifest?.contentId ?? null,
    compatibility: runtimeManifest && Object.freeze({ ...runtimeManifest.descriptor.compatibility }),
  });
}

export async function loadWasmModule(rpcSession, path, expectedRuntimeContentId) {
  const request = validateAcquireRuntimeWasmOptions({
    rpcSession, wasmPath: path, expectedRuntimeContentId,
  });
  // Unpinned workers and project files can change under the same name.
  if (expectedRuntimeContentId !== undefined && lastVerifiedRuntime?.contentId === expectedRuntimeContentId) {
    return lastVerifiedRuntime.module;
  }
  const { value } = await acquireValidatedWasm(request);
  const { wasmBytes, wasmSha256 } = value;
  let module = wasmModuleCache.get(wasmSha256);
  if (module === undefined) {
    module = WebAssembly.compile(wasmBytes);
    wasmModuleCache.set(wasmSha256, module);
    module.catch(() => {
      if (wasmModuleCache.get(wasmSha256) === module) {
        wasmModuleCache.delete(wasmSha256);
      }
    });
  }
  const compiled = await module;
  if (expectedRuntimeContentId !== undefined)
    lastVerifiedRuntime = { contentId: expectedRuntimeContentId, module: compiled };
  return compiled;
}
