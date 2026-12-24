/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import assert from "node:assert/strict";
import test from "node:test";
import { createVirImports } from "../../web/src/vir-runtime.js";

// One imported function, memory or externref global, re-exported as call. Exercises
// WebAssembly linking without requiring generated VIR artifacts.
function importModule(namespace, name, kind = "function") {
  const string = (text) => [text.length, ...new TextEncoder().encode(text)];
  const section = (id, bytes) => [id, bytes.length, ...bytes];
  const descriptor = kind === "memory" ? [2, 0, 1]
    : kind === "global" ? [3, 0x6f, 0] : [0, 0];
  return new WebAssembly.Module(Uint8Array.from([
    0, 97, 115, 109, 1, 0, 0, 0,
    ...section(1, [1, 0x60, 0, 1, 0x7f]),
    ...section(2, [1, ...string(namespace), ...string(name),
      ...descriptor]),
    ...section(7, [1, ...string("call"), descriptor[0], 0]),
  ]));
}

test("unrecognized imports fail before an instance is created", () => {
  for (const [namespace, name] of [
    ["extension", "new_operation"],
    ["env", "new_operation"],
    ["wasi_snapshot_preview1", "path_open"],
    ["__proto__", "constructor"],
    ["env", "toString"],
  ]) {
    assert.throws(
      () => createVirImports(importModule(namespace, name)),
      (error) => error.message.includes(`${namespace}.${name}`) &&
        error.message.includes("explicit imports override"),
    );
  }
});

test("explicit overrides satisfy custom functions and memories", () => {
  const module = importModule("extension", "new_operation");
  const imports = createVirImports(module, { extension: { new_operation: () => 42 } });
  assert.equal(new WebAssembly.Instance(module, imports).exports.call(), 42);
  const memoryModule = importModule("extension", "heap", "memory");
  assert.throws(() => createVirImports(memoryModule), /extension.heap \(memory\)/);
  const memory = new WebAssembly.Memory({ initial: 1 });
  assert.equal(new WebAssembly.Instance(memoryModule,
    createVirImports(memoryModule, { extension: { heap: memory } })).exports.call, memory);
});

test("explicit undefined externref globals are present imports", () => {
  const module = importModule("extension", "value", "global");
  const overrides = { extension: { value: undefined } };
  assert.equal(new WebAssembly.Instance(module, overrides).exports.call.value, undefined);
  const imports = createVirImports(module, overrides);
  assert.equal(Object.hasOwn(imports.extension, "value"), true);
  assert.equal(new WebAssembly.Instance(module, imports).exports.call.value, undefined);
  for (const missing of [{}, { extension: {} }]) {
    assert.throws(() => createVirImports(module, missing), /extension.value \(global\)/);
  }
});

test("the engine rejects explicitly supplied invalid function values", () => {
  const module = importModule("extension", "operation");
  for (const operation of [undefined, null, 42]) {
    const imports = createVirImports(module, { extension: { operation } });
    assert.throws(() => new WebAssembly.Instance(module, imports), WebAssembly.LinkError);
  }
});

test("WASI defaults report unavailable services rather than false success", () => {
  for (const [name, expected] of [
    ["args_get", 52], ["args_sizes_get", 52],
    ["poll_oneoff", 52],
    ["fd_close", 8], ["fd_fdstat_get", 8], ["fd_prestat_get", 8],
    ["fd_prestat_dir_name", 8], ["fd_read", 8], ["fd_seek", 8],
    ["sched_yield", 0],
  ]) {
    const module = importModule("wasi_snapshot_preview1", name);
    assert.equal(new WebAssembly.Instance(module, createVirImports(module)).exports.call(), expected, name);
  }
  const module = importModule("wasi_snapshot_preview1", "proc_exit");
  assert.throws(() => createVirImports(module).wasi_snapshot_preview1.proc_exit(7), /WASI proc_exit\(7\)/);
});

test("WASI reports an empty environment", () => {
  const memory = new WebAssembly.Memory({ initial: 1 });
  const view = new DataView(memory.buffer);
  view.setUint32(8, 7, true);
  view.setUint32(12, 7, true);
  const module = importModule("wasi_snapshot_preview1", "environ_sizes_get");
  const sizes = createVirImports(module, {}, { exports: { memory } }).wasi_snapshot_preview1.environ_sizes_get;
  assert.equal(sizes(8, 12), 0);
  assert.deepEqual([view.getUint32(8, true), view.getUint32(12, true)], [0, 0]);
});

test("WASI stderr reaches console.error by line and internal panics reach the caller", (t) => {
  const module = new WebAssembly.Module(new Uint8Array([
    0, 97, 115, 109, 1, 0, 0, 0,
    1, 4, 1, 96, 0, 0, // type 0: () -> ()
    2, 70, 2, // two function imports
    22, ...new TextEncoder().encode("wasi_snapshot_preview1"), 8, ...new TextEncoder().encode("fd_write"), 0, 0,
    22, ...new TextEncoder().encode("wasi_snapshot_preview1"), 9, ...new TextEncoder().encode("proc_exit"), 0, 0,
  ]));
  const memory = new WebAssembly.Memory({ initial: 1 });
  const wasi = createVirImports(module, {}, { exports: { memory } }).wasi_snapshot_preview1;
  const error = t.mock.method(console, "error", () => {});
  const printed = () => error.mock.calls.map((call) => call.arguments[0]);
  const write = (bytes, fd = 2) => {
    const view = new DataView(memory.buffer);
    view.setUint32(0, 64, true);
    view.setUint32(4, bytes.length, true);
    new Uint8Array(memory.buffer, 64).set(bytes);
    const status = wasi.fd_write(fd, 0, 1, 16);
    if (status === 0) assert.equal(view.getUint32(16, true), bytes.length);
    return status;
  };
  const text = new TextEncoder().encode("PANIC é\nnext");
  assert.equal(write(text, 1), 8, "only stderr is available");
  assert.equal(write(text.subarray(0, 7)), 0, "a write can split a UTF-8 sequence");
  assert.deepEqual(printed(), []);
  write(text.subarray(7));
  assert.deepEqual(printed(), ["PANIC é"]);
  write(new TextEncoder().encode(" line\n"));
  assert.deepEqual(printed(), ["PANIC é", "next line"]);
  assert.throws(() => wasi.proc_exit(7), /^Error: WASI proc_exit\(7\)$/);

  write(new TextEncoder().encode("INTERNAL PANIC: out of memory\n"));
  assert.equal(printed().at(-1), "INTERNAL PANIC: out of memory");
  assert.throws(() => wasi.proc_exit(1), (thrown) =>
    thrown.message === "Lean runtime error: out of memory" && thrown.cause.message === "WASI proc_exit(1)");

  write(new TextEncoder().encode("PANIC: first\nINTERNAL PANIC: not an exit\nlast\n"));
  assert.deepEqual(printed().slice(-3), ["PANIC: first", "INTERNAL PANIC: not an exit", "last"]);
  assert.throws(() => wasi.proc_exit(7), /^Error: WASI proc_exit\(7\)$/, "only the final line explains an exit");
});

test("WASI clock writes only valid monotonic timestamps to the current memory", (t) => {
  const module = importModule("wasi_snapshot_preview1", "clock_time_get");
  const memory = new WebAssembly.Memory({ initial: 1 });
  const hostState = { exports: { memory } };
  const clock = createVirImports(module, {}, hostState).wasi_snapshot_preview1.clock_time_get;
  const view = new DataView(memory.buffer);
  const ptr = memory.buffer.byteLength - 8;
  view.setBigUint64(ptr, 99n, true);

  // This binary64 is exactly 10^10 + 2^-19 ms. Scaling with a Number
  // rounds up to 10^16 + 2 ns. The truncated exact result is 10^16 + 1 ns.
  const now = t.mock.method(globalThis.performance, "now", () => 10_000_000_000.000002);
  assert.equal(clock(0, 0n, ptr), 52); // REALTIME
  assert.equal(clock(2, 0n, ptr), 52); // PROCESS_CPUTIME_ID
  assert.equal(clock(1, 0n, ptr + 1), 21);
  assert.equal(clock(1, 0n, -1), 21);
  assert.equal(view.getBigUint64(ptr, true), 99n);
  assert.equal(now.mock.callCount(), 0);
  assert.equal(createVirImports(module).wasi_snapshot_preview1.clock_time_get(1, 0n, ptr), 21);

  now.mock.mockImplementation(() => 2 ** 45);
  assert.equal(clock(1, 0n, ptr), 61);
  assert.equal(view.getBigUint64(ptr, true), 99n);
  now.mock.mockImplementation(() => 10_000_000_000.000002);
  assert.equal(clock(1, 0n, ptr), 0);
  assert.equal(view.getBigUint64(ptr, true), 10_000_000_000_000_001n);

  memory.grow(1);
  const grownPtr = memory.buffer.byteLength - 9;
  const grownView = new DataView(memory.buffer);
  now.mock.mockImplementation(() => 1.5);
  assert.equal(clock(1, 0n, grownPtr), 0);
  assert.equal(grownView.getBigUint64(grownPtr, true), 10_000_000_000_000_001n);
  const otherClock = createVirImports(module, {}, hostState).wasi_snapshot_preview1.clock_time_get;
  assert.equal(otherClock(1, 0n, grownPtr), 0);
  assert.equal(grownView.getBigUint64(grownPtr, true), 1_500_000n);
});

test("WASI overrides take precedence over unavailable defaults", () => {
  const module = importModule("wasi_snapshot_preview1", "fd_write");
  const imports = createVirImports(module, { wasi_snapshot_preview1: { fd_write: () => 19 } });
  assert.equal(new WebAssembly.Instance(module, imports).exports.call(), 19);
});

test("hostless linking remains available but VIR hooks require host state", () => {
  for (const name of ["vir_js_call_objects", "vir_js_uncaught"]) {
    const module = importModule("env", name);
    const instance = new WebAssembly.Instance(module, createVirImports(module));
    assert.throws(() => instance.exports.call(), /without an attached host state/);
  }
});

test("attached host hooks retire on uncaught faults and record disposal errors", () => {
  const error = new Error("host failure");
  let retired;
  const module = importModule("env", "vir_js_call_objects");
  const faultImports = createVirImports(module, {}, {
    callObjects() { throw error; },
    retireWithFault(value) { retired = value; return value; },
  });
  assert.throws(() => new WebAssembly.Instance(module, faultImports).exports.call(), e => e === error);
  assert.equal(retired, error);

  let recorded;
  const disposedImports = createVirImports(module, {}, {
    disposed: true,
    callObjects() { throw error; },
    recordUncaughtValue(value) { recorded = value; },
  });
  assert.equal(new WebAssembly.Instance(module, disposedImports).exports.call(), 0);
  assert.equal(recorded, error);
});
