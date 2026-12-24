/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { VirRuntimeFactory as RuntimeFactory } from "./runtime/factory.js";
import { prepareRuntime as prepare } from "./resources/prepared-runtime.js";
import {
  createCommonHostBindings,
  createConsoleHostBindings,
} from "./host/vir-common-host-bindings.js";

export {
  createVirImports,
  debugWasmUrlFor,
  fetchBytes,
  IR_PACKAGE_SET_FORMAT,
  IR_PACKAGE_SET_VERSION,
  PACKAGE_TARGET_MODE,
  VIR_HOST_DISPOSE,
  VIR_WASM_DEV_FILE,
  VIR_WASM_RELEASE_FILE,
  formatPackageTarget,
  packageTargetModeLabel,
} from "./runtime/factory.js";
export {
  hasExternrefTableSupport,
  requireExternrefTableSupport,
} from "./host-boundary.js";
export { LeanArgumentError, LeanError, ProgramCreationError } from "./runtime/errors.js";

function defaultNodeHostBindings() {
  return {
    ...createCommonHostBindings(),
    ...createConsoleHostBindings(),
  };
}

export class VirRuntimeFactory extends RuntimeFactory {
  constructor(options = {}) {
    super({
      ...options,
      defaultHostBindings: options.defaultHostBindings === undefined
        ? defaultNodeHostBindings
        : options.defaultHostBindings,
    });
  }
}

export function createVirRuntimeFactory(options = {}) {
  return new VirRuntimeFactory(options);
}

export function prepareRuntime(options = {}) {
  return prepare(options, defaultNodeHostBindings);
}

export async function createVirRuntime(options = {}) {
  const { irPackageSet = null, ...factoryOptions } = options;
  const factory = createVirRuntimeFactory(factoryOptions);
  return factory.createRuntime({ irPackageSet });
}
