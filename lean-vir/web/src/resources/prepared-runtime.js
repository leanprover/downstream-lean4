/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import { createVirRuntimeFactory } from "../runtime/factory.js";
import { asBytes, requireSha256, sha256Hex } from "../runtime/vir-codec.js";
import { validateEnvelope } from "./descriptor.js";
import { assertResourceCompatibility } from "./compatibility.js";
import { snapshotExpectedExports } from "./program-exports.js";
import { creationError, openOwnedProgram, readOwnedProgramRoot } from "./owned-program.js";

function preparationError(phase, cause, name = undefined) {
  return creationError(phase, cause, {}, name, "runtime preparation");
}

const PREPARED_RUNTIME_PROTOCOL = "lean-vir-prepared-runtime-v1";

// Capture only the verified compatibility and compiled module. Raw input copies
// and the envelope belong to preparation, not the reusable program creator.
function programCreator(factory, module, compatibility, runtimeContentId) {
  return Object.freeze({
    share() {
      return Object.freeze({
        protocol: PREPARED_RUNTIME_PROTOCOL,
        module,
        compatibility: Object.freeze({ ...compatibility }),
        runtimeContentId,
      });
    },
    async createProgram(options = {}) {
      if (
        options === null ||
        typeof options !== "object" ||
        Array.isArray(options) ||
        !Object.hasOwn(options, "irPackageSet") ||
        Reflect.ownKeys(options).some(
          (key) => !["irPackageSet", "expectedExports", "signal"].includes(key),
        )
      )
        throw new TypeError(
          "prepared runtime.createProgram expects irPackageSet and optional expectedExports/signal",
        );
      const { signal } = options;
      if (signal !== undefined && !(signal instanceof AbortSignal))
        throw new TypeError("signal must be an AbortSignal");
      if (signal?.aborted)
        throw creationError("program-validation", signal.reason, {}, "AbortError");
      let expected, packages;
      try {
        expected = snapshotExpectedExports(options.expectedExports);
        if (
          !Array.isArray(options.irPackageSet) ||
          options.irPackageSet.length === 0
        )
          throw new TypeError(
            "owned programs require a non-empty package byte array, dependencies first and root last",
          );
        // No await precedes either operation-input snapshot.
        packages = options.irPackageSet.map((bytes, index) =>
          Uint8Array.from(asBytes(bytes, `IR package-set member ${index + 1}`)),
        );
      } catch (cause) {
        throw creationError("program-validation", cause);
      }
      return openOwnedProgram({
        signal,
        expected,
        prepare: () => ({
          root: readOwnedProgramRoot(compatibility, packages),
          packages,
          instantiate: () => factory.instantiateModule(module),
        }),
      });
    },
  });
}

function preparedRuntimeCreator(module, compatibility, runtimeContentId, hostOptions, defaultHostBindings) {
  const runtimeCompatibility = Object.freeze({ ...compatibility });
  const factory = createVirRuntimeFactory({
    ...hostOptions,
    defaultHostBindings: hostOptions.defaultHostBindings === undefined
      ? defaultHostBindings
      : hostOptions.defaultHostBindings,
  });
  return programCreator(factory, module, runtimeCompatibility, runtimeContentId);
}

/** Verify selected runtime bytes and compile once, without creating an instance. */
export async function prepareRuntime(options = {}, defaultHostBindings = null) {
  if (
    options === null ||
    typeof options !== "object" ||
    Array.isArray(options) ||
    Reflect.ownKeys(options).some(
      (key) =>
        ![
          "wasmBytes",
          "runtimeManifest",
          "expectedRuntimeContentId",
          "preparedRuntime",
          "signal",
          "imports",
          "hostBindings",
          "defaultHostBindings",
          "requireHostBindings",
        ].includes(key),
    )
  )
    throw new TypeError(
      "prepareRuntime expects selected Wasm bytes, runtime envelope and content ID, or a preparedRuntime snapshot and content ID, with optional signal/host bindings",
    );
  const {
    wasmBytes,
    runtimeManifest,
    expectedRuntimeContentId,
    preparedRuntime: sharedRuntime,
    signal,
    ...hostOptions
  } = options;
  if (typeof expectedRuntimeContentId !== "string" || !/^[0-9a-f]{64}$/.test(expectedRuntimeContentId))
    throw new TypeError(
      "prepareRuntime requires expectedRuntimeContentId",
    );
  if (signal !== undefined && !(signal instanceof AbortSignal))
    throw new TypeError("signal must be an AbortSignal");

  if (sharedRuntime !== undefined) {
    if (wasmBytes !== undefined || runtimeManifest !== undefined)
      throw new TypeError("preparedRuntime cannot be combined with wasmBytes or runtimeManifest");
  } else {
    if (wasmBytes == null || runtimeManifest === undefined)
      throw new TypeError(
        "prepareRuntime requires wasmBytes, runtimeManifest and expectedRuntimeContentId",
      );
    if (!(wasmBytes instanceof ArrayBuffer) && !ArrayBuffer.isView(wasmBytes))
      throw new TypeError("wasmBytes must be an ArrayBuffer or ArrayBuffer view");
  }

  let phase = "runtime-creation";
  const checkAborted = () => {
    if (signal?.aborted)
      throw preparationError(phase, signal.reason, "AbortError");
  };
  checkAborted();
  try {
    if (sharedRuntime !== undefined) {
      phase = "integrity";
      const shared = sharedRuntime;
      const keys = shared && typeof shared === "object" && !Array.isArray(shared)
        ? Reflect.ownKeys(shared)
        : [];
      if (
        keys.length !== 4 ||
        !["protocol", "module", "compatibility", "runtimeContentId"].every((key) => keys.includes(key)) ||
        Object.getPrototypeOf(shared) !== Object.prototype ||
        Object.values(Object.getOwnPropertyDescriptors(shared)).some((descriptor) => !Object.hasOwn(descriptor, "value")) ||
        shared.protocol !== PREPARED_RUNTIME_PROTOCOL ||
        !(shared.module instanceof WebAssembly.Module) ||
        typeof shared.runtimeContentId !== "string" ||
        !/^[0-9a-f]{64}$/.test(shared.runtimeContentId)
      )
        throw new TypeError("preparedRuntime must be a SharedPreparedRuntime snapshot from PreparedRuntime.share()");
      if (shared.runtimeContentId !== expectedRuntimeContentId)
        throw new Error("prepared runtime does not match the selected runtime content identity");
      const compatibility = Object.freeze({ ...shared.compatibility });
      phase = "compatibility";
      assertResourceCompatibility(compatibility);
      phase = "runtime-creation";
      return preparedRuntimeCreator(
        shared.module, compatibility, shared.runtimeContentId, hostOptions, defaultHostBindings,
      );
    }

    requireSha256();
    phase = "integrity";
    // Snapshot all artifact inputs before the first await. The selected content
    // ID is independent from the received envelope, never inferred from it.
    const bytes = Uint8Array.from(asBytes(wasmBytes, "wasmBytes"));
    // Validation owns normalized metadata before its first await.
    const envelope = await validateEnvelope(runtimeManifest);
    checkAborted();
    if (envelope.contentId !== expectedRuntimeContentId)
      throw new Error(
        "runtime envelope does not match the selected runtime content identity",
      );
    phase = "runtime-manifest";
    if (envelope.descriptor.kind !== "runtime")
      throw new Error("incorrect resource bundle kind");
    phase = "compatibility";
    assertResourceCompatibility(envelope.descriptor.compatibility);
    phase = "integrity";
    const role = envelope.descriptor.fileEntries.find(
      (entry) => entry.role === "wasm",
    );
    const file = envelope.descriptor.files.find(
      (file) => file.path === role.path,
    );
    if (
      file.mediaType !== "application/wasm" ||
      file.byteLength !== bytes.byteLength ||
      (await sha256Hex(bytes)) !== file.sha256
    )
      throw new Error("runtime Wasm does not match its verified inventory");
    checkAborted();
    phase = "runtime-creation";
    const module = await WebAssembly.compile(bytes);
    checkAborted();
    return preparedRuntimeCreator(
      module, envelope.descriptor.compatibility, expectedRuntimeContentId, hostOptions, defaultHostBindings,
    );
  } catch (cause) {
    checkAborted();
    throw preparationError(phase, cause);
  }
}
