/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { VirHostState } from "./host-state.js";
import { VirRuntime } from "./core.js";
import { admitOwnedPackageSet } from "./ir-package.js";
import { collectCleanupError, throwCollectedErrors, throwWithCleanup } from "./cleanup.js";
import { disposeHostBindings } from "../host-boundary.js";

// The caller owns module acquisition. Each invocation owns its new host state
// until it can hand off a fully initialized runtime.
export function instantiateRuntimeModule(module, host) {
  const ownsDefaultHostBindings =
    typeof host.defaultHostBindings === "function";
  const defaultHostBindings = ownsDefaultHostBindings
    ? host.defaultHostBindings()
    : (host.defaultHostBindings ?? {});
  let hostState = null;
  try {
    hostState = new VirHostState({
      hostBindings: host.hostBindings,
      defaultHostBindings,
      ownsDefaultHostBindings,
      requireHostBindings: host.requireHostBindings,
    });
    const imports =
      typeof host.imports === "function"
        ? host.imports(module, hostState)
        : createVirImports(module, host.imports ?? {}, hostState);
    const instance = new WebAssembly.Instance(module, imports);
    hostState.attach(instance.exports);
    // The reactor's C++ global constructors run exactly once, before any
    // other export. Constructor failure cannot expose a runtime; clean up
    // its fresh provider.
    instance.exports._initialize?.();
    return new VirRuntime(instance.exports, {
      module,
      hostState,
    });
  } catch (error) {
    const errors = [error];
    if (hostState !== null) {
      collectCleanupError(errors, () => hostState.dispose());
    } else if (ownsDefaultHostBindings) {
      collectCleanupError(errors, () =>
        disposeHostBindings(defaultHostBindings),
      );
    }
    throwCollectedErrors(
      errors,
      "VirRuntime instantiation failed during cleanup",
    );
  }
}

// A fresh instance belongs to this operation until installation succeeds.
// Deferred loads on caller-owned instances have different rollback semantics.
export function installInitialPackageSet(runtime, { packages, packageInfo, root }) {
  try {
    runtime.installIrPackageSetBytes(packages, packageInfo, root);
    return runtime;
  } catch (error) {
    throwWithCleanup(error, () => runtime.dispose(), "VirRuntime creation failed during cleanup");
  }
}

// The widget owns the decoded RPC bytes exclusively. Validate before acquiring
// a host, then install those exact bytes without another copy or fetch.
export function createRuntimeFromPackage(module, packageBytes, host) {
  const packageSet = admitOwnedPackageSet([packageBytes]);
  return installInitialPackageSet(instantiateRuntimeModule(module, host), packageSet);
}

export function createVirImports(module, overrides = {}, hostState = null) {
  const imports = Object.create(null);
  const specs = WebAssembly.Module.imports(module);
  const wasiProcess = createWasiProcess(hostState);

  for (const spec of specs) {
    imports[spec.module] ??= Object.create(null);
    if (spec.kind === "function") {
      const defaults = Object.hasOwn(VIR_DEFAULT_IMPORTS, spec.module)
        ? VIR_DEFAULT_IMPORTS[spec.module]
        : null;
      const isWasi = spec.module === "wasi_snapshot_preview1";
      if (isWasi && spec.name === "clock_time_get") {
        imports[spec.module][spec.name] = createWasiMonotonicClock(hostState);
      } else if (isWasi && Object.hasOwn(wasiProcess, spec.name)) {
        imports[spec.module][spec.name] = wasiProcess[spec.name];
      } else if (defaults && Object.hasOwn(defaults, spec.name)) {
        imports[spec.module][spec.name] = defaults[spec.name];
      }
    }
  }

  for (const [moduleName, moduleImports] of Object.entries(overrides)) {
    imports[moduleName] = {
      ...(imports[moduleName] ?? {}),
      ...moduleImports,
    };
  }

  if (hostState !== null) {
    imports.env ??= {};
    imports.env.vir_js_uncaught = (handle) => {
      if (!hostState.disposed) {
        hostState.recordUncaughtValue(hostState.exports.vir_obj_resource_externref(handle));
      }
    };
    imports.env.vir_js_call_objects = (slot, argvPtr, argc, exceptionPtr) => {
      const runtime = hostState.runtime;
      try {
        const value = hostState.callObjects(slot, argvPtr, argc, exceptionPtr);
        if (runtime?.failure != null) throw runtime.failure;
        return value;
      } catch (error) {
        // A terminal fault must unwind the Wasm stack immediately so no outer
        // Lean handler or JS caller can resume a compromised instance.
        if (runtime?.failure != null) throw runtime.failure;
        // Explicit disposal during a host call is not a runtime fault: record
        // the primary error for this call frame and let Lean unwind.
        if (hostState.disposed) {
          hostState.recordUncaughtValue(error);
          return 0;
        }
        throw hostState.retireWithFault(error);
      }
    };
  }

  for (const spec of specs) {
    // Presence is distinct from validity: undefined is a valid externref
    // global. Let WebAssembly.Instance validate explicitly supplied values.
    if (!Object.hasOwn(imports[spec.module], spec.name)) {
      throw new Error(
        `Unsupported WebAssembly import ${spec.module}.${spec.name} (${spec.kind}); ` +
          "supply an explicit imports override",
      );
    }
  }
  return imports;
}

function requireHostState() {
  throw new Error(
    "Vir JavaScript host import called without an attached host state",
  );
}

// These are the imports linked by the release/development reactor and native
// extensions. For unsupported WASI services, return a Preview 1 errno without
// writing success outputs or throwing through a Lean frame. Embedders can
// override these defaults.
const wasiUnavailable = () => 52; // __WASI_ERRNO_NOSYS
const wasiBadDescriptor = () => 8; // __WASI_ERRNO_BADF
const VIR_DEFAULT_IMPORTS = Object.freeze({
  env: Object.freeze({
    vir_js_call_objects: requireHostState,
    vir_js_uncaught: requireHostState,
  }),
  wasi_snapshot_preview1: Object.freeze({
    args_get: wasiUnavailable,
    args_sizes_get: wasiUnavailable,
    fd_close: wasiBadDescriptor,
    fd_fdstat_get: wasiBadDescriptor,
    fd_prestat_get: wasiBadDescriptor,
    fd_prestat_dir_name: wasiBadDescriptor,
    fd_read: wasiBadDescriptor,
    fd_seek: wasiBadDescriptor,
    poll_oneoff: wasiUnavailable,
    sched_yield: () => 0,
  }),
});

// Lean's panic path reads the environment, writes to stderr and, for internal
// panics, exits. An unavailable environment would make wasi-libc exit first, so
// report an empty one.
const INTERNAL_PANIC_PREFIX = "INTERNAL PANIC: ";

function createWasiProcess(hostState) {
  const decoder = new TextDecoder();
  let pendingLine = "";
  let internalPanic = null;

  const reportLine = (line) => {
    // An internal panic exits right after its message, so proc_exit can carry
    // that text to the caller. Any later line means it was ordinary output.
    internalPanic = line.startsWith(INTERNAL_PANIC_PREFIX)
      ? line.slice(INTERNAL_PANIC_PREFIX.length)
      : null;
    try {
      console.error(line);
    } catch {}
  };

  return {
    environ_get: () => 0,
    environ_sizes_get(countPtr, sizePtr) {
      const buffer = hostState?.exports?.memory?.buffer;
      if (!buffer) return 21; // __WASI_ERRNO_FAULT
      const view = new DataView(buffer);
      view.setUint32(countPtr >>> 0, 0, true);
      view.setUint32(sizePtr >>> 0, 0, true);
      return 0;
    },
    fd_write(fd, iovsPtr, iovsLength, writtenPtr) {
      if (fd !== 2) return wasiBadDescriptor();
      const buffer = hostState?.exports?.memory?.buffer;
      if (!buffer) return 21; // __WASI_ERRNO_FAULT
      const view = new DataView(buffer);
      let written = 0;
      for (let i = 0; i < iovsLength; i++) {
        const iov = (iovsPtr >>> 0) + 8 * i;
        const length = view.getUint32(iov + 4, true);
        const bytes = new Uint8Array(buffer, view.getUint32(iov, true), length);
        pendingLine += decoder.decode(bytes, { stream: true });
        written += length;
      }
      view.setUint32(writtenPtr >>> 0, written, true);
      const lines = pendingLine.split("\n");
      pendingLine = lines.pop();
      lines.forEach(reportLine);
      return 0;
    },
    proc_exit(code) {
      const exit = new Error(`WASI proc_exit(${code})`);
      throw internalPanic === null
        ? exit
        : new Error(`Lean runtime error: ${internalPanic}`, { cause: exit });
    },
  };
}

function createWasiMonotonicClock(hostState) {
  const sample = new DataView(new ArrayBuffer(8));
  let highWater = 0n;

  return (clockId, _precision, outPtr) => {
    // __WASI_CLOCKID_MONOTONIC is the only supported clock.
    if (clockId !== 1) return wasiUnavailable();
    const buffer = hostState?.exports?.memory?.buffer;
    const ptr = outPtr >>> 0;
    if (!buffer || ptr > buffer.byteLength - 8) return 21; // __WASI_ERRNO_FAULT

    const ms = globalThis.performance.now();
    if (!Number.isFinite(ms) || ms < 0) return 28; // __WASI_ERRNO_INVAL

    // Scale the binary64 significand before shifting to integer nanoseconds.
    // A Number multiplication can round before the truncation, especially
    // once the result exceeds 2^53.
    sample.setFloat64(0, ms);
    const bits = sample.getBigUint64(0);
    const exponent = (bits >> 52n) & 0x7ffn;
    const fraction = bits & ((1n << 52n) - 1n);
    const significand = exponent === 0n ? fraction : (1n << 52n) | fraction;
    const shift = exponent === 0n ? -1074n : exponent - 1075n;
    const nanos = (significand * 1_000_000n) << shift;
    if (nanos >= (1n << 64n)) return 61; // __WASI_ERRNO_OVERFLOW

    if (nanos > highWater) highWater = nanos;
    new DataView(buffer).setBigUint64(ptr, highWater, true);
    return 0;
  };
}
