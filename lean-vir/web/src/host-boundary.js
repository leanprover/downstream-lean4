/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import {
  collectCleanupError,
  throwCollectedErrors,
} from "./runtime/cleanup.js";

export const VIR_HOST_DISPOSE = Symbol.for("lean-vir.hostDispose");

export function disposeHostBindings(bindings) {
  const disposer = bindings?.[VIR_HOST_DISPOSE];
  if (typeof disposer === "function") disposer.call(bindings);
}

export function isPromiseLike(value) {
  return (
    value !== null &&
    (typeof value === "object" || typeof value === "function") &&
    typeof value.then === "function"
  );
}

// A synchronous API must report its contract error even when a native Promise
// rejects later. The intrinsic checks the brand across realms without calling
// an arbitrary thenable's application code.
export function observeUnexpectedPromise(value) {
  try {
    void Promise.prototype.then.call(value, undefined, () => {});
  } catch {
    // Preserve the synchronous boundary error if observation fails.
  }
}

let externrefTableSupport = null;

export function hasExternrefTableSupport() {
  if (externrefTableSupport !== null) return externrefTableSupport;
  try {
    const table = new WebAssembly.Table({ element: "externref", initial: 1 });
    const values = [null, undefined, "externref", 3n, Object.freeze({})];
    table.grow(values.length - 1, null);
    values.forEach((value, index) => table.set(index, value));
    externrefTableSupport = values.every((value, index) =>
      Object.is(table.get(index), value),
    );
  } catch {
    externrefTableSupport = false;
  }
  return externrefTableSupport;
}

export function requireExternrefTableSupport() {
  if (!hasExternrefTableSupport()) {
    throw new Error(
      "Lean VIR JavaScript values require WebAssembly externref support",
    );
  }
}

// An SDK provider can run in a different bundle from the Wasm runtime.
// Expose only a liveness bit, never the callback cell or its runtime.
export const VIR_CALLBACK_RETIRED = Symbol.for("lean-vir.callbackRetired");

export function callbackRetired(callback) {
  try {
    const descriptor = Object.getOwnPropertyDescriptor(callback, VIR_CALLBACK_RETIRED);
    return descriptor?.get?.call(callback) === true;
  } catch {
    // A native callable proxy may reject property access. Invoke it normally.
    return false;
  }
}

// The runtime and a renderer may bundle separate copies of the same SDK.
// Synchronous calls nest across those copies. Each signal and document must
// also have one owner list in this realm. Provider lifecycles stay independent.
const contextKey = Symbol.for("lean-vir.hostContext.v1");
let context;

export function hostContext() {
  if (context) return context;
  if (!Object.hasOwn(globalThis, contextKey)) {
    Object.defineProperty(globalThis, contextKey, {
      value: Object.freeze({
        transactions: [],
        signalResources: new WeakMap(),
        dismissLayers: new WeakMap(),
      }),
    });
  }
  context = globalThis[contextKey];
  return context;
}

export function beginHostCallTransaction() {
  const transaction = { rollbacks: [], active: true };
  hostContext().transactions.push(transaction);
  return transaction;
}

export function registerHostCallRollback(rollback) {
  if (typeof rollback !== "function") {
    throw new Error("host call rollback must be a function");
  }
  const transaction = hostContext().transactions.at(-1);
  if (transaction === undefined || !transaction.active) return false;
  transaction.rollbacks.push(rollback);
  return true;
}

export function commitHostCallTransaction(transaction) {
  closeHostCallTransaction(transaction);
  transaction.rollbacks.length = 0;
  return undefined;
}

export function abortHostCallTransaction(transaction) {
  closeHostCallTransaction(transaction);
  const errors = [];
  for (const rollback of transaction.rollbacks.reverse()) {
    collectCleanupError(errors, rollback);
  }
  transaction.rollbacks.length = 0;
  throwCollectedErrors(errors, "host call rollback failed");
  return undefined;
}

function closeHostCallTransaction(transaction) {
  const { transactions } = hostContext();
  if (transactions.at(-1) !== transaction || !transaction?.active) {
    throw new Error("host call transactions must close in stack order");
  }
  transaction.active = false;
  transactions.pop();
}
