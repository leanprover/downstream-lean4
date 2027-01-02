/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
*/

import { snapshotPackageBytes } from "../runtime/ir-package.js";
import { hostKeys, snapshotHostOptions } from "../runtime/host-state.js";
import { instantiateRuntimeModule } from "../runtime/instance.js";
import { asBytes, requireSha256 } from "../runtime/vir-codec.js";
import { runtimeWasmFile, validateEnvelope, verifyResourceFile } from "./descriptor.js";
import { assertResourceCompatibility } from "./compatibility.js";
import { snapshotExpectedExports } from "./program-exports.js";
import { admitProgramPackages, creationError, openOwnedProgram } from "./owned-program.js";

function preparationError(phase, cause, name = undefined) {
  return creationError(phase, cause, {}, name, "runtime preparation");
}

const PREPARED_RUNTIME_PROTOCOL = "lean-vir-prepared-runtime-v1";

// Capture only the verified compatibility and compiled module. Raw input copies
// and the envelope belong to preparation, not the reusable program creator.
function preparedRuntimeCreator(module, compatibility, runtimeContentId, hostOptions) {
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
        const { irPackageSet } = options;
        if (!Array.isArray(irPackageSet) || irPackageSet.length === 0)
          throw new TypeError(
            "owned programs require a non-empty package byte array, dependencies first and root last",
          );
        // No await precedes either operation-input snapshot.
        packages = snapshotPackageBytes(irPackageSet);
      } catch (cause) {
        throw creationError("program-validation", cause);
      }
      return openOwnedProgram({
        signal,
        expected,
        prepare: () => ({
          packageSet: admitProgramPackages(compatibility.leanRevision, packages),
          instantiate: () => instantiateRuntimeModule(module, hostOptions),
        }),
      });
    },
  });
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
          ...hostKeys,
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
  } = options;
  const hostOptions = snapshotHostOptions(options, defaultHostBindings);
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
        shared.module, compatibility, shared.runtimeContentId, hostOptions,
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
    await verifyResourceFile(bytes, runtimeWasmFile(envelope.descriptor));
    checkAborted();
    phase = "runtime-creation";
    const module = await WebAssembly.compile(bytes);
    checkAborted();
    return preparedRuntimeCreator(
      module, Object.freeze({ ...envelope.descriptor.compatibility }), expectedRuntimeContentId, hostOptions,
    );
  } catch (cause) {
    checkAborted();
    throw preparationError(phase, cause);
  }
}
