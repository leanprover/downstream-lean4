/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { asBytes } from "./vir-codec.js";
import { VirHostState } from "./host-state.js";
import { VirRuntime } from "./core.js";
import { fetchIrPackageSet, resolvePackageSetInput } from "./factory-core.js";
import { collectCleanupError, throwCollectedErrors } from "./cleanup.js";
import { disposeHostBindings } from "../host-boundary.js";

export {
  hasExternrefTableSupport,
  requireExternrefTableSupport,
} from "../host-boundary.js";
export { VIR_HOST_DISPOSE } from "../host-boundary.js";
export { IR_PACKAGE_SET_FORMAT, IR_PACKAGE_SET_VERSION } from "./factory-core.js";
export {
  PACKAGE_TARGET_MODE,
  formatPackageTarget,
  packageTargetModeLabel,
} from "./package-targets.js";

export const VIR_WASM_RELEASE_FILE = "vir-upstream.wasm";
export const VIR_WASM_DEV_FILE = "vir-upstream.dev.wasm";

function rejectUnknownOptions(options, label) {
  const names = Object.keys(options);
  if (names.length !== 0) {
    throw new TypeError(
      `${label} received unknown option${names.length === 1 ? "" : "s"}: ${names.join(", ")}`,
    );
  }
}

export async function fetchBytes(path, init = { cache: "no-store" }) {
  const response = await fetch(path, init);
  if (!response.ok) {
    const status = response.statusText
      ? `${response.status} ${response.statusText}`
      : String(response.status);
    throw new Error(`failed to load ${path}: HTTP ${status}`);
  }
  return new Uint8Array(await response.arrayBuffer());
}

export function debugWasmUrlFor(wasmUrl = VIR_WASM_RELEASE_FILE) {
  const value = wasmUrl instanceof URL ? wasmUrl.href : String(wasmUrl);
  const match = /(\.wasm)([?#].*)?$/.exec(value);
  if (match === null) {
    throw new Error(
      "debugWasm requires a .wasm wasmUrl or an explicit wasmDebugUrl",
    );
  }
  return `${value.slice(0, match.index)}.dev.wasm${match[2] ?? ""}`;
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

export class VirRuntimeFactory {
  #modulePromise = null;

  constructor(options = {}) {
    const {
      wasmBytes = null,
      wasmModule = null,
      wasmUrl = null,
      wasmDebugUrl = null,
      debugWasm = false,
      fetchBytes: loadBytes = fetchBytes,
      imports = null,
      hostBindings = null,
      defaultHostBindings = null,
      requireHostBindings = false,
      ...unknownOptions
    } = options;
    rejectUnknownOptions(unknownOptions, "VirRuntimeFactory");
    this.wasmBytes = wasmModule === null ? wasmBytes : null;
    this.wasmModule = wasmModule;
    this.debugWasm = debugWasm;
    this.wasmUrl = selectWasmUrl({ wasmUrl, wasmDebugUrl, debugWasm });
    this.fetchBytes = loadBytes;
    this.imports = imports;
    this.hostBindings = hostBindings;
    this.defaultHostBindings = defaultHostBindings;
    this.requireHostBindings = requireHostBindings;
  }

  async module() {
    if (this.wasmModule !== null) {
      return this.wasmModule;
    }
    if (this.#modulePromise === null) {
      // Publish the pending operation before invoking a supplied fetcher so all
      // overlapping callers share both acquisition and compilation.
      const pending = Promise.resolve().then(async () => {
        let bytes = this.wasmBytes;
        if (bytes === null) {
          if (this.wasmUrl === null) {
            throw new Error("wasmUrl, wasmBytes, or wasmModule is required");
          }
          bytes = await this.fetchBytes(this.wasmUrl);
        }
        const module = await WebAssembly.compile(asBytes(bytes, "wasmBytes"));
        // Keep only the compiled module after success. A failed compilation
        // leaves supplied bytes available and does not cache fetched bytes.
        this.wasmBytes = null;
        this.wasmModule = module;
        return module;
      });
      this.#modulePromise = pending;
      pending.catch(() => {
        if (this.#modulePromise === pending) this.#modulePromise = null;
      });
    }
    return this.#modulePromise;
  }

  async instantiate() {
    const module = await this.module();
    return this.instantiateModule(module);
  }

  instantiateModule(module) {
    const ownsDefaultHostBindings =
      typeof this.defaultHostBindings === "function";
    const defaultHostBindings = ownsDefaultHostBindings
      ? this.defaultHostBindings()
      : (this.defaultHostBindings ?? {});
    let hostState = null;
    try {
      hostState = new VirHostState({
        hostBindings: this.hostBindings,
        defaultHostBindings,
        ownsDefaultHostBindings,
        requireHostBindings: this.requireHostBindings,
      });
      const imports =
        typeof this.imports === "function"
          ? this.imports(module, hostState)
          : createVirImports(module, this.imports ?? {}, hostState);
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

  async createRuntime(options = {}) {
    const { irPackageSet = null, ...unknownOptions } = options;
    rejectUnknownOptions(unknownOptions, "VirRuntimeFactory.createRuntime");
    const packageSet =
      irPackageSet === null
        ? null
        : await resolvePackageSetInput(this, irPackageSet);
    const runtime = await this.instantiate();
    try {
      if (packageSet !== null) {
        // The factory owns this snapshot and already validated every member.
        // Install directly on the fresh runtime; raw/deferred public loads
        // still enter through loadIrPackageSetBytes and validate their input.
        runtime.installIrPackageSetBytes(packageSet.bytes, packageSet.info, packageSet.root);
      }
      return runtime;
    } catch (error) {
      const errors = [error];
      collectCleanupError(errors, () => runtime.dispose());
      throwCollectedErrors(errors, "VirRuntime creation failed during cleanup");
    }
  }

  fetchIrPackageSet(descriptorUrl) {
    return fetchIrPackageSet(this, descriptorUrl);
  }
}

export function createVirRuntimeFactory(options = {}) {
  return new VirRuntimeFactory(options);
}

function selectWasmUrl({ wasmUrl, wasmDebugUrl, debugWasm }) {
  if (debugWasm) {
    return wasmDebugUrl ?? debugWasmUrlFor(wasmUrl ?? VIR_WASM_RELEASE_FILE);
  }
  return wasmUrl ?? VIR_WASM_RELEASE_FILE;
}
