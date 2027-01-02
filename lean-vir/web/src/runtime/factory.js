/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { hostKeys, snapshotHostOptions } from "./host-state.js";
import { asBytes } from "./vir-codec.js";
import { fetchIrPackageSet, resolvePackageSetInput } from "./factory-core.js";
import { installInitialPackageSet, instantiateRuntimeModule } from "./instance.js";

export { createVirImports } from "./instance.js";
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

// Both SDK entry points use the same host selection as resource loaders.
// Preserve the factory's existing validation of enumerable transport options.
export function snapshotFactoryOptions(options, defaults, omit) {
  const snapshot = snapshotHostOptions(options, defaults);
  for (const key of Object.keys(options)) {
    if (key !== omit && !hostKeys.includes(key)) snapshot[key] = options[key];
  }
  return snapshot;
}

export async function createRuntime(options, defaults) {
  // A package belongs to a single runtime, never to the reusable factory.
  const { irPackageSet } = options;
  const factoryOptions = snapshotFactoryOptions(options, defaults, "irPackageSet");
  return new VirRuntimeFactory(factoryOptions).createRuntime({ irPackageSet });
}

export class VirRuntimeFactory {
  #modulePromise = null;
  #wasmBase;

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
    // Capture the document base now, but resolve only if we actually fetch.
    // A custom transport owns the interpretation of its string paths.
    if (loadBytes === fetchBytes && typeof this.wasmUrl === "string")
      this.#wasmBase = globalThis.document?.baseURI;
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
          const url = this.#wasmBase ? new URL(this.wasmUrl, this.#wasmBase) : this.wasmUrl;
          bytes = await this.fetchBytes(url);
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
    return instantiateRuntimeModule(module, this);
  }

  async createRuntime(options = {}) {
    const { irPackageSet = null, ...unknownOptions } = options;
    rejectUnknownOptions(unknownOptions, "VirRuntimeFactory.createRuntime");
    const packageSet =
      irPackageSet === null
        ? null
        : await resolvePackageSetInput(this, irPackageSet);
    const runtime = await this.instantiate();
    return packageSet === null ? runtime : installInitialPackageSet(runtime, packageSet);
  }

  fetchIrPackageSet(descriptorUrl) {
    return fetchIrPackageSet(this, descriptorUrl);
  }
}

export function createVirRuntimeFactory(options = {}) {
  return new VirRuntimeFactory(options);
}

function selectWasmUrl({ wasmUrl, wasmDebugUrl, debugWasm }) {
  const release = wasmUrl ?? VIR_WASM_RELEASE_FILE;
  const selected = debugWasm ? wasmDebugUrl ?? debugWasmUrlFor(release) : release;
  return selected instanceof URL ? new URL(selected.href) : selected;
}
