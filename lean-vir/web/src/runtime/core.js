/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { validateInterfaceManifest } from "./interface-manifest.js";
import { validateIrPackageSetMembers } from "./ir-package.js";
import { encodePackageContract } from "./package-contract.js";
import { RuntimeCallTiming } from "./call-timing.js";
import {
  asError,
  collectCleanupError,
  throwCollectedErrors,
  throwWithCleanup,
} from "./cleanup.js";
import { objectCoreMethods } from "./object-core.js";
import { primitiveValueMethods } from "./primitive-values.js";
import { objectValueMethods } from "./object-values.js";
import { exprValueMethods } from "./expr-values.js";
import { objectArgumentSupported, objectResultSupported } from "./object-abi.js";
import { ConstructorScratch } from "./constructor-scratch.js";
import { BorrowedArrayInputs, compileNativeValueCodec, hasPackedArrayInput, withOwned } from "./native-value-codecs.js";
import { interfaceEffectRuntimeTag } from "./interface-effects.js";
import {
  RESOURCE_ROOT_EXPORTS,
  TRAP_DIAGNOSTIC_EXPORTS,
} from "./object-abi-exports.js";
import { asBytes } from "./vir-codec.js";
import { LeanArgumentError, LeanError } from "./errors.js";
import { takeValueConversionError } from "./primitive-value-normalizers.js";

const runtimeBoundaries = new WeakMap();
// These are Lean string values, not BOM-prefixed text files.
const textDecoder = new TextDecoder("utf-8", { ignoreBOM: true });

// A JavaScript throw can be any value, including undefined. A boxed frame
// distinguishes those values from an empty frame without coercing them.
function rethrowCallFrameOutcome(runtime, frame) {
  if (runtime.failure !== null) throw runtime.failure;
  const uncaught = frame?.uncaught;
  if (uncaught !== null && uncaught !== undefined) throw uncaught.value;
}

// A call reports failure as text. An effectful call that ran reports the error
// that Lean raised; a pure one cannot raise, so its text comes from the runtime.
function callError(message, effect) {
  return effect === "pure" ? new Error(message) : new LeanError(message);
}

// Name the caller's argument when its own conversion failed. Anything else, such
// as a value thrown by one of its getters, passes through unchanged.
function argumentError(error, name, index) {
  if (!takeValueConversionError(error)) return error;
  return new LeanArgumentError(error.message, name, index,
    error.cause === undefined ? undefined : { cause: error.cause });
}

// Runtime for one Wasm instance; applications construct it through the public
// factory, which always supplies hostState and owns instance setup/retirement.
// Omitted state/partial exports support focused ABI harness fixtures, not the
// factory's complete lifecycle contract for arbitrary constructor combinations.
export class VirRuntime {
  constructor(
    exports,
    { module = null, packageInfo = null, hostState = null } = {},
  ) {
    const boundary = guardWasmExports(exports, hostState);
    runtimeBoundaries.set(this, boundary);
    // A failed instance cannot run Lean callbacks again. Stop the timers,
    // frames and other activity scheduled through bindings this runtime owns.
    if (typeof hostState?.disposeOwnedHostBindings === "function") {
      boundary.subscribe(() => {
        try {
          hostState.disposeOwnedHostBindings();
        } catch (error) {
          hostState.recordFinalizerError(error);
        }
      });
    }
    this.exports = boundary.exports;
    this.module = module;
    this.hostState = hostState;
    this.packageInfo = packageInfo;
    this.interfaceManifest = null;
    this.packageMetadata = null;
    this.entriesByName = Object.create(null);
    this.entryCallCache = new WeakMap();
    this.startupState = "pending";
    this.startupError = null;
    this.disposed = false;
    this.disposing = false;
    this.hostState?.attachRuntime(this, (error) => boundary.fail(error));
    this.hostState?.attach(this.exports);

    if (!this.exports.memory) {
      throw new Error("WASM memory export is missing");
    }
    if (
      typeof this.exports.vir_package_interface_manifest_size === "function" &&
      this.exports.vir_package_interface_manifest_size() !== 0
    ) {
      this.interfaceManifest = this.readPackageManifest();
      this.hostState?.setManifest(this.interfaceManifest);
      this.packageMetadata = this.interfaceManifest.metadata;
      this.rebuildManifestExports();
    }
  }

  targetPointerBytes() {
    return this.exports.vir_upstream_target_pointer_bytes?.() ?? null;
  }

  packageDeclCount() {
    return this.exports.vir_package_decl_count?.() ?? null;
  }

  lastPackageError() {
    const len = this.exports.vir_last_package_error_size?.() ?? 0;
    return len === 0
      ? ""
      : this.readWasmString(this.exports.vir_last_package_error(), len);
  }

  loadIrPackageSetBytes(packages, packageSet = null) {
    this.requireLiveRuntime();
    if (this.hasPackageState()) {
      throw new Error(
        "VirRuntime already owns an IR package set; create a fresh runtime for another generation",
      );
    }
    const packageBytes = validateIrPackageSetMembers(packages, {
      members: packageSet?.members ?? null,
    }).bytes;
    return this.installIrPackageSetBytes(packageBytes, packageSet);
  }

  // Only private package snapshots can carry a preflight result. Deferred
  // public loads use caller-owned bytes and read the installed manifest afresh.
  installIrPackageSetBytes(packageBytes, packageSet = null, root = null) {
    this.requireLiveRuntime();
    if (this.hasPackageState()) {
      throw new Error(
        "VirRuntime already owns an IR package set; create a fresh runtime for another generation",
      );
    }
    this.requireFunction("vir_begin_ir_package_set");
    this.requireFunction("vir_append_ir_package");
    this.requireFunction("vir_prepare_ir_package_set");
    this.requireFunction("vir_finish_ir_package_set");
    this.requireFunction("vir_package_decl_count");
    this.requireFunction("vir_abort_ir_package_set");
    if (this.exports.vir_begin_ir_package_set() === 0) {
      const detail = this.lastPackageError();
      throw new Error(
        `IR package-set setup failed${detail ? `: ${detail}` : ""}`,
      );
    }

    let transactionOpen = true;
    let initializationStarted = false;
    try {
      let byteLength = 0;
      for (let index = 0; index < packageBytes.length; index += 1) {
        const bytes = packageBytes[index];
        byteLength += bytes.byteLength;
        const ptr = this.allocBytes(bytes);
        try {
          if (this.exports.vir_append_ir_package(ptr, bytes.byteLength) === 0) {
            const detail = this.lastPackageError();
            throw new Error(
              `IR package-set member ${index + 1} load failed${detail ? `: ${detail}` : ""}`,
            );
          }
        } finally {
          this.freeBytes(ptr);
        }
      }

      if (this.exports.vir_prepare_ir_package_set() === 0) {
        const detail = this.lastPackageError();
        throw new Error(
          `IR package-set validation failed${detail ? `: ${detail}` : ""}`,
        );
      }
      const interfaceManifest = this.readPackageManifest(root, packageBytes.at(-1));
      const hostState = this.hostState;
      hostState?.setManifest(interfaceManifest);
      hostState?.checkRequiredHostBindings();

      initializationStarted = true;
      const frame = hostState?.beginCallFrame() ?? null;
      // An initializer can dispose the runtime or throw a JS value via RuntimeM.run.
      let finished;
      try {
        try {
          finished = this.exports.vir_finish_ir_package_set();
        } catch (error) {
          rethrowCallFrameOutcome(this, frame);
          throw error;
        }
        rethrowCallFrameOutcome(this, frame);
      } finally {
        if (frame !== null) hostState.endCallFrame(frame);
      }
      this.requireLiveRuntime();
      if (finished === 0) {
        const detail = this.lastPackageError();
        throw new Error(
          `IR package-set finalization failed${detail ? `: ${detail}` : ""}`,
        );
      }
      transactionOpen = false;
      return this.finishPackageInstall({
        count: this.packageDeclCount(),
        byteLength,
        packageCount: packageBytes.length,
        interfaceManifest,
        packageSet,
      });
    } catch (error) {
      // Initializers can publish persistent values and opaque handles. Once
      // execution starts, failure cannot be rolled back into an empty instance.
      const reported = initializationStarted && !this.disposed
        ? runtimeBoundaries.get(this).fail(error)
        : error;
      const errors = [reported];
      if (transactionOpen && !initializationStarted) {
        collectCleanupError(errors, () =>
          this.exports.vir_abort_ir_package_set(),
        );
      }
      collectCleanupError(errors, () => this.clearPackageMetadata());
      throwCollectedErrors(errors, "IR package-set rollback failed");
    }
  }

  finishPackageInstall({
    count,
    byteLength,
    packageCount,
    interfaceManifest,
    packageSet,
  }) {
    this.interfaceManifest = interfaceManifest;
    this.packageMetadata = this.interfaceManifest.metadata;
    this.rebuildManifestExports();
    this.packageInfo = {
      count,
      byteLength,
      packageCount,
      interfaceExports: this.interfaceManifest.exports.length,
      hostImports: this.interfaceManifest.hostImports?.length ?? 0,
      metadata: this.packageMetadata,
      packageSet,
    };
    return this.packageInfo;
  }

  clearPackageMetadata() {
    this.packageInfo = null;
    this.interfaceManifest = null;
    this.hostState?.setManifest(null);
    this.packageMetadata = null;
    this.entriesByName = Object.create(null);
    this.entryCallCache = new WeakMap();
  }

  hasPackageState() {
    return (
      this.packageInfo !== null ||
      this.interfaceManifest !== null ||
      this.packageMetadata !== null ||
      (this.exports.vir_package_interface_manifest_size?.() ?? 0) !== 0 ||
      (this.packageDeclCount() ?? 0) !== 0
    );
  }

  readPackageManifest(root = null, rootBytes) {
    this.requireFunction("vir_package_interface_manifest");
    this.requireFunction("vir_package_interface_manifest_size");

    const len = this.exports.vir_package_interface_manifest_size();
    if (len === 0) {
      throw new Error(
        "IR package does not contain an embedded interface manifest",
      );
    }
    const manifestPtr = this.exports.vir_package_interface_manifest();
    this.requireFunction("vir_package_format_version");
    const packageFormatVersion = this.exports.vir_package_format_version();
    let validated;
    if (root === null) {
      validated = validateInterfaceManifest(JSON.parse(this.readWasmString(manifestPtr, len)), {
        packageFormatVersion,
      });
    } else {
      // Check the installed bytes, not just a checksum. The independent
      // binary call-table comparison below still runs before initializers.
      const installed = new Uint8Array(this.exports.memory.buffer, manifestPtr >>> 0, len);
      if (root.manifest.metadata.packageFormatVersion !== packageFormatVersion ||
          !matchesRootManifest(installed, rootBytes, root))
        throw new Error("installed IR package manifest does not match preflight");
      validated = root.manifest;
    }
    this.requireFunction("vir_validate_package_contract");
    const contract = encodePackageContract(validated);
    const ptr = this.allocBytes(contract);
    try {
      if (
        this.exports.vir_validate_package_contract(ptr, contract.length) === 0
      ) {
        throw new Error(this.lastPackageError());
      }
    } finally {
      this.freeBytes(ptr);
    }
    return freezeManifestTree(validated);
  }

  rebuildManifestExports() {
    this.entriesByName = Object.create(null);
    this.entryCallCache = new WeakMap();
    const entries = this.interfaceManifest?.exports ?? [];
    for (let exportIndex = 0; exportIndex < entries.length; exportIndex += 1) {
      const entry = entries[exportIndex];
      this.entriesByName[entry.entry] = entry;
      this.entryCallCache.set(entry, { exportIndex });
    }
  }

  findManifestEntry(name) {
    return typeof name === "string" ? (this.entriesByName[name] ?? null) : null;
  }

  call(name, ...args) {
    this.requireLiveRuntime();
    const entry = this.findManifestEntry(name);
    if (entry === null) {
      throw new Error(`interface entry not found: ${name}`);
    }
    return this.callEntry(entry, args);
  }

  callWith(options, name, ...args) {
    this.requireLiveRuntime();
    const entry = this.findManifestEntry(name);
    if (entry === null) {
      throw new Error(`interface entry not found: ${name}`);
    }
    if (options === null || typeof options !== "object" || Array.isArray(options) ||
        Reflect.ownKeys(options).some(key =>
          key !== "argumentRepresentation" && key !== "resultRepresentation")) {
      throw new TypeError("callWith options must contain only argumentRepresentation and resultRepresentation");
    }
    return this.callEntry(entry, args, null, options);
  }

  callTimed(name, ...args) {
    this.requireLiveRuntime();
    const timing = new RuntimeCallTiming();
    const entry = this.findManifestEntry(name);
    if (entry === null) {
      throw new Error(`interface entry not found: ${name}`);
    }
    const value = this.callEntry(entry, args, timing);
    return { value, timings: timing.finish() };
  }

  runStartupEntries() {
    this.requireLiveRuntime();
    if (this.interfaceManifest === null) {
      throw new Error(
        "cannot run VIR startup hooks before loading an IR package",
      );
    }
    // Host bindings can synchronously reenter this method. Let the outer
    // traversal finish each hook before proceeding to the next one.
    if (this.startupState === "running" || this.startupState === "complete")
      return;
    if (this.startupState === "failed") throw this.startupError;
    this.startupState = "running";
    try {
      for (const entry of this.interfaceManifest.exports) {
        if (entry.startup) {
          this.callEntry(entry, []);
        }
      }
      this.startupState = "complete";
    } catch (error) {
      // A failed hook may already have performed effects. Never resume it.
      this.startupState = "failed";
      this.startupError = error;
      throw error;
    }
  }

  // Internal selection seam. Arguments may arrive as a JSON-safe wire value
  // while the result remains an ordinary JS value or owned Lean reference.
  callEntry(entry, args, timing = null, {
    argumentRepresentation = "native", resultRepresentation = "native",
  } = {}) {
    this.requireLiveRuntime();
    if (args.length !== entry.args.length) {
      throw new Error(
        `${entry.entry} expects ${entry.args.length} arguments, got ${args.length}`,
      );
    }

    const cache = this.callCacheFor(entry);
    if (cache.objectCallSupported === undefined) {
      // Both the installed signature and this instance's Wasm export set are fixed.
      this.requireFunction("vir_resolve_call_export");
      cache.objectCallSupported = this.objectResultSupported(entry.result) &&
        entry.args.every((arg) => this.objectArgumentSupported(arg.type)) &&
        this.hasObjectValueExports();
    }
    if (!cache.objectCallSupported) {
      throw new Error(
        `object ABI does not support interface entry ${entry.entry}`,
      );
    }
    if (argumentRepresentation !== "native" && argumentRepresentation !== "json-safe-v1") {
      throw new Error(`unsupported value representation ${argumentRepresentation}`);
    }
    if (resultRepresentation !== "native" && resultRepresentation !== "json-safe-v1") {
      throw new Error(`unsupported value representation ${resultRepresentation}`);
    }
    const argumentOptions = { representation: argumentRepresentation };
    const resultOptions = { representation: resultRepresentation };
    if (argumentRepresentation !== "native" || resultRepresentation !== "native") {
      // Reject an unsupported selected domain before allocation or an effectful
      // call. Existing runtime-local pair caches retain the compiled plans.
      for (const arg of entry.args) this.nativeValueCodec(arg.type, argumentOptions);
      this.nativeValueCodec(entry.result, resultOptions);
    }
    const argObjs = [];
    let index = 0;
    try {
      const marshalStarted = timing?.beginPhase();
      try {
        if (argumentRepresentation === "native")
          argumentOptions.borrowedArrays = this.captureArrayArguments(entry.args, args, true);
        for (; index < entry.args.length; index++) {
          const arg = entry.args[index];
          argObjs.push(
            this.makeObjectValue(
              arg.type,
              args[index],
              `${entry.entry} argument ${arg.name}`,
              argumentOptions,
            ),
          );
        }
      } catch (error) {
        throw argumentError(error, entry.args[index]?.name, index);
      } finally {
        if (timing !== null) timing.endMarshal(marshalStarted);
      }
      return this.callResolvedObjects(
        entry,
        cache,
        argObjs,
        (resultObj) =>
          this.liftObjectValue(
            entry.result,
            resultObj,
            `${entry.entry} result`,
            resultOptions,
          ),
        timing,
      );
    } finally {
      this.releaseOwnedObjects(argObjs);
    }
  }

  callResolvedObjects(entry, cache, argObjs, liftResult, timing = null) {
    // Argument conversion can run a getter that disposes the runtime.
    this.requireLiveRuntime();
    const callSlot = this.resolveCallSlot(entry, cache);
    const hostState = this.hostState;
    let argvPtr = 0;
    let resultObj = 0;
    let decodeStarted;
    const frame = hostState?.beginCallFrame() ?? null;
    try {
      if (argObjs.length !== 0) {
        const marshalStarted = timing?.beginPhase();
        try {
          argvPtr = this.allocByteLength(
            argObjs.length * 4,
            `${entry.entry} argv pointer array`,
          );
          this.writePointerArray(argvPtr, argObjs);
        } finally {
          if (timing !== null) timing.endMarshal(marshalStarted);
        }
      }

      try {
        const argc = argObjs.length;
        // Wasm consumes these references even when execution traps.
        argObjs.length = 0;
        if (timing === null) {
          resultObj = this.exports.vir_call_resolved_objects(
            callSlot,
            argvPtr,
            argc,
          );
        } else {
          hostState?.beginCallTiming(timing);
          const executeStarted = timing.beginPhase();
          try {
            resultObj = this.exports.vir_call_resolved_objects(
              callSlot,
              argvPtr,
              argc,
            );
          } finally {
            try {
              timing.endExecute(executeStarted);
            } finally {
              hostState?.endCallTiming(timing);
            }
          }
        }
      } catch (error) {
        rethrowCallFrameOutcome(this, frame);
        throw error;
      }

      decodeStarted = timing?.beginPhase();
      rethrowCallFrameOutcome(this, frame);
      this.requireLiveRuntime();
      if (resultObj === 0) {
        // A caught reentrant call can leave its diagnostic behind even when
        // this call succeeds. The ABI signals failure with a null result.
        const message = typeof this.exports.vir_call_error_size === "function"
          ? this.lastCallError()
          : `object call failed: ${entry.entry}`;
        throw callError(message, entry.effect);
      }
      return liftResult(resultObj);
    } finally {
      if (frame !== null) hostState.endCallFrame(frame);
      if (!this.disposed && argvPtr !== 0) {
        this.freeBytes(argvPtr);
      }
      if (!this.disposed && resultObj !== 0) {
        this.exports.vir_obj_dec(resultObj);
      }
      if (timing !== null && decodeStarted !== undefined) {
        timing.endDecode(decodeStarted);
      }
    }
  }

  callClosure(cell, args) {
    this.requireLiveRuntime();
    const hostState = this.hostState;
    this.requireLiveLeanObjectCell(cell, "callback");
    this.requireFunction("vir_closure_apply_objects");
    const type = cell.callType;
    const signature = type.native.metadata.signature;
    this.callbackValueInterfaces ??= new WeakMap();
    let plan = this.callbackValueInterfaces.get(type);
    if (plan === undefined) {
      // Stable pairs let the existing runtime-local codec cache bind each
      // signature position once, independent of the number of invocations.
      plan = {
        effect: interfaceEffectRuntimeTag(signature.effect),
        args: signature.args.map((native, index) =>
          Object.freeze({ native, value: type.value.args[index] })),
        result: Object.freeze({ native: signature.result, value: type.value.result }),
      };
      if (!plan.args.every(arg => this.objectArgumentSupported(arg)) ||
          !this.objectResultSupported(plan.result))
        throw new Error("object ABI does not support callback signature");
      this.callbackValueInterfaces.set(type, plan);
    }
    const fnArgs = plan.args;
    return withOwned(this, argObjs => {
      let argvPtr = 0;
      let resultObj = 0;
      const frame = hostState?.beginCallFrame() ?? null;
      try {
        const options = { borrowedArrays: this.captureArrayArguments(fnArgs, args) };
        // Match JS formal parameters: ignore extras, read absent values as
        // undefined, and convert each declared argument normally.
        fnArgs.forEach((arg, index) => {
          try {
            argObjs.push(
              this.makeObjectValue(arg, args[index], `callback argument ${index + 1}`, options),
            );
          } catch (error) {
            throw argumentError(error, null, index);
          }
        });
        if (this.failure !== null) this.requireLiveRuntime();
        this.requireLiveLeanObjectCell(cell, "callback");
        this.requireLiveRuntime();
        if (argObjs.length !== 0) {
          argvPtr = this.allocByteLength(
            argObjs.length * 4, "callback argv pointer array",
          );
          this.writePointerArray(argvPtr, argObjs);
        }
        try {
          const argc = argObjs.length;
          // The consuming ABI owns arguments from entry, including traps.
          argObjs.length = 0;
          resultObj = this.exports.vir_closure_apply_objects(
            cell.object, plan.effect, argvPtr, argc,
          );
        } catch (error) {
          rethrowCallFrameOutcome(this, frame);
          throw error;
        }
        rethrowCallFrameOutcome(this, frame);
        this.requireLiveRuntime();
        if (resultObj === 0) {
          const message = typeof this.exports.vir_closure_call_error_size === "function"
            ? this.lastClosureCallError()
            : "closure call failed";
          throw callError(message, signature.effect);
        }
        return this.liftObjectValue(
          plan.result, resultObj, "callback result",
        );
      } finally {
        if (frame !== null) hostState.endCallFrame(frame);
        if (!this.disposed && argvPtr !== 0) this.freeBytes(argvPtr);
        if (!this.disposed && resultObj !== 0) this.exports.vir_obj_dec(resultObj);
      }
    });
  }

  lastClosureCallError() {
    const len = this.exports.vir_closure_call_error_size?.() ?? 0;
    return len === 0
      ? ""
      : this.readWasmString(this.exports.vir_closure_call_error(), len);
  }

  objectArgumentSupported(type) {
    return objectArgumentSupported(type);
  }
  objectResultSupported(type) {
    return objectResultSupported(type);
  }
  nativeValueCodec(type, { representation = "native" } = {}) {
    const cache = representation === "native" ? (this.nativeValueCodecs ??= new WeakMap())
      : representation === "json-safe-v1" ? (this.jsonSafeValueCodecs ??= new WeakMap())
      : representation === "json-safe-v1-decode" ? (this.jsonSafeDecoderCodecs ??= new WeakMap())
      : null;
    if (cache === null)
      throw new Error(`unsupported value representation ${representation}`);
    let codec = cache.get(type);
    if (codec === undefined) {
      codec = compileNativeValueCodec(this, type, { representation });
      cache.set(type, codec);
    }
    return codec;
  }

  captureArrayArguments(params, args, named = false) {
    let inputs;
    for (let i = 0; i < params.length; i++) {
      const pair = named ? params[i].type : params[i];
      if (!hasPackedArrayInput(pair.native)) continue;
      inputs ??= new BorrowedArrayInputs(this.exports.memory.buffer);
      inputs.visit(this.nativeValueCodec(pair), args[i]);
    }
    if (inputs !== undefined) this.requireLiveRuntime();
    return inputs?.snapshots ?? null;
  }

  makeObjectValue(type, value, label, options) {
    const scratch = new ConstructorScratch(this);
    scratch.mismatchScope = options?.mismatchScope;
    let object;
    try {
      const codec = this.nativeValueCodec(type, options);
      scratch.borrowedArrays = options?.borrowedArrays;
      if (scratch.borrowedArrays === undefined && codec.capture !== undefined) {
        const inputs = new BorrowedArrayInputs(this.exports.memory.buffer);
        inputs.visit(codec, value);
        this.requireLiveRuntime();
        scratch.borrowedArrays = inputs.snapshots;
      }
      object = codec.lower(value, label, scratch);
    } catch (error) {
      throwWithCleanup(error, () => scratch.dispose(), "value conversion and scratch cleanup failed");
    }
    try {
      scratch.dispose();
    } catch (error) {
      throwWithCleanup(error, () => this.releaseOwnedObjects([object]), "value result cleanup failed");
    }
    return object;
  }

  liftObjectValue(type, obj, label, options) {
    return this.nativeValueCodec(type, options).lift(obj, label);
  }

  callCacheFor(entry) {
    let cache = this.entryCallCache.get(entry);
    if (cache === undefined) {
      let exportIndex = this.interfaceManifest?.exports?.indexOf(entry) ?? -1;
      if (exportIndex < 0) {
        const operationIndex = this.interfaceManifest?.codecOperations?.indexOf(entry) ?? -1;
        if (operationIndex >= 0) exportIndex = this.interfaceManifest.exports.length + operationIndex;
      }
      if (exportIndex < 0) {
        throw new Error("interface entry does not belong to this runtime");
      }
      cache = { exportIndex };
      this.entryCallCache.set(entry, cache);
    }
    return cache;
  }

  resolveCallSlot(entry, cache) {
    if (cache.callSlot !== undefined) {
      return cache.callSlot;
    }
    const callSlot =
      this.exports.vir_resolve_call_export(cache.exportIndex) >>> 0;
    if (callSlot === 0) {
      throw new Error(
        this.lastCallError() || `call entry not found: ${entry.entry}`,
      );
    }
    cache.callSlot = callSlot;
    return callSlot;
  }

  lastCallError() {
    const len = this.exports.vir_call_error_size?.() ?? 0;
    return len === 0
      ? ""
      : this.readWasmString(this.exports.vir_call_error(), len);
  }

  allocBytes(bytes) {
    const view = asBytes(bytes, "bytes");
    const ptr = this.allocByteLength(view.byteLength, "bytes");
    new Uint8Array(this.exports.memory.buffer, ptr, view.byteLength).set(view);
    return ptr;
  }

  allocByteLength(byteLength, label) {
    this.requireFunction("vir_alloc_bytes");
    if (!Number.isInteger(byteLength) || byteLength < 0) {
      throw new Error(`${label} byte length must be a non-negative integer`);
    }
    const ptr = this.exports.vir_alloc_bytes(byteLength) >>> 0;
    if (ptr === 0 && byteLength !== 0) {
      throw new Error(`${label} allocation failed`);
    }
    return ptr;
  }

  writePointerArray(ptr, values) {
    const view = new DataView(
      this.exports.memory.buffer,
      ptr >>> 0,
      values.length * 4,
    );
    for (let index = 0; index < values.length; index++) {
      view.setUint32(index * 4, values[index], true);
    }
  }

  freeBytes(ptr) {
    this.exports.vir_free_bytes?.(ptr);
  }

  readWasmString(ptr, len) {
    return textDecoder.decode(
      new Uint8Array(this.exports.memory.buffer, ptr >>> 0, len),
    );
  }

  readWasmBytes(ptr, len) {
    return new Uint8Array(this.exports.memory.buffer, ptr >>> 0, len).slice();
  }

  requireFunction(name) {
    if (typeof this.exports[name] !== "function") {
      throw new Error(`${name} export is missing`);
    }
  }

  requireLiveRuntime() {
    if (this.disposed) {
      throw new Error("VirRuntime has been disposed");
    }
    if (this.failure !== null) {
      throw new Error(
        "VirRuntime failed during Wasm execution; create a fresh runtime",
        { cause: this.failure },
      );
    }
  }

  retireWithFault(error) {
    return runtimeBoundaries.get(this).fail(error);
  }

  rootResourceObject(value, message, options) {
    if (this.disposed) this.requireLiveRuntime();
    const handle = this.exports.vir_obj_resource(value);
    if (handle !== 0) return handle;
    // Preserve explicit disposal if the runtime was disposed during rooting.
    this.requireLiveRuntime();
    const fault = options === undefined ? new Error(message) : new Error(message, options);
    throw this.retireWithFault(fault);
  }

  get failure() {
    return runtimeBoundaries.get(this)?.failure ?? null;
  }

  onFailure(listener) {
    if (typeof listener !== "function")
      throw new TypeError("failure listener must be a function");
    return runtimeBoundaries.get(this).subscribe(listener);
  }

  dispose() {
    if (this.disposed || this.disposing) return;
    this.disposing = true;
    try {
      this.hostState?.dispose();
    } finally {
      this.markDisposed();
    }
  }

  markDisposed() {
    this.disposed = true;
    this.disposing = false;
    this.hostState = null;
  }
}

// Install conversion methods once with the same descriptors as class methods.
for (const methods of [objectCoreMethods, primitiveValueMethods, objectValueMethods, exprValueMethods]) {
  for (const [name, value] of Object.entries(methods)) {
    Object.defineProperty(VirRuntime.prototype, name, { value, writable: true, configurable: true });
  }
}

// Trap recovery cannot safely call into the abandoned interpreter/allocator.
// Keep JS cleanup idempotent, but leave Wasm allocations to instance GC.
const abandonedCleanupExports = new Set([
  "vir_obj_dec",
  "vir_free_bytes",
  "vir_abort_ir_package_set",
]);

// These operations touch only the externref table, fixed root-manager globals
// and fixed trap-diagnostic storage. They do not enter the abandoned Lean heap
// or interpreter.
const retirementSafeExports = new Set([
  ...RESOURCE_ROOT_EXPORTS,
  ...TRAP_DIAGNOSTIC_EXPORTS,
]);

// The shim records a C++ exception's text before trapping, because the module
// has no Wasm exception handling to unwind it.
function readTrapMessage(exports) {
  try {
    const size = exports.vir_last_trap_message_size?.() ?? 0;
    if (size === 0) return null;
    const ptr = exports.vir_last_trap_message() >>> 0;
    return textDecoder.decode(new Uint8Array(exports.memory.buffer, ptr, size));
  } catch {
    return null;
  }
}

function guardWasmExports(exports, hostState) {
  const listeners = new Set();
  const schedule = (subscription) => {
    if (subscription.pending) return;
    subscription.pending = true;
    queueMicrotask(() => {
      if (!listeners.delete(subscription)) return;
      try {
        subscription.listener(boundary.failure);
      } catch (error) {
        // Notifications cannot replace the original failure or escape as an
        // unhandled microtask exception. Applications own listener diagnostics.
        try {
          console.error("VIR failure listener threw", error);
        } catch {}
      }
    });
  };
  const boundary = {
    failure: null,
    exports: Object.create(null),
    fail(error) {
      if (boundary.failure !== null) return boundary.failure;
      // Commit abandonment before touching the thrown value or host diagnostics.
      boundary.failure = new Error("Wasm invocation failed", { cause: error });
      let hostFault = null;
      try {
        hostFault = hostState?.takePendingFault?.() ?? null;
      } catch {}
      // A JavaScript host exception explains a trap it caused; otherwise use
      // the Lean runtime's own exception text when it raised one.
      const trapMessage = hostFault === null ? readTrapMessage(exports) : null;
      boundary.failure = trapMessage === null
        ? asError(hostFault === null ? error : hostFault.value, "Wasm invocation failed")
        : new Error(`Lean runtime error: ${trapMessage}`, { cause: error });
      for (const subscription of listeners) schedule(subscription);
      return boundary.failure;
    },
    subscribe(listener) {
      const subscription = { listener, pending: false };
      listeners.add(subscription);
      if (boundary.failure !== null) schedule(subscription);
      return () => {
        listeners.delete(subscription);
      };
    },
  };
  for (const [name, value] of Object.entries(exports)) {
    boundary.exports[name] =
      typeof value !== "function"
        ? value
        : (...args) => {
            if (boundary.failure !== null && !retirementSafeExports.has(name)) {
              if (abandonedCleanupExports.has(name)) return 0;
              throw new Error(
                "VirRuntime failed during Wasm execution; create a fresh runtime",
                { cause: boundary.failure },
              );
            }
            try {
              const result = value(...args);
              // A host binding may have caught a nested fatal call. It cannot revive
              // the shared instance by returning an apparently successful result.
              if (boundary.failure !== null && !retirementSafeExports.has(name))
                throw boundary.failure;
              return result;
            } catch (error) {
              // Explicit disposal during a host call can trigger a pure-import
              // abort trap while Lean unwinds; do not turn disposal into a fault.
              if (hostState?.disposed && boundary.failure === null) throw error;
              throw boundary.fail(error);
            }
          };
  }
  return boundary;
}

function matchesRootManifest(installed, bytes, { offset, length }) {
  if (length !== installed.length) return false;
  for (let i = 0; i < length; i++) {
    if (installed[i] !== bytes[offset + i]) return false;
  }
  return true;
}

// Only private JSON and worker clones reach here. Prepared assets can reuse a
// previously frozen tree, while call slots and codec caches stay per instance.
function freezeManifestTree(manifest) {
  // Parsed objects start unfrozen, so freezing also marks shared nodes as visited.
  const pending = [manifest];
  while (pending.length !== 0) {
    const value = pending.pop();
    if (value === null || typeof value !== "object" || Object.isFrozen(value)) continue;
    Object.freeze(value);
    for (const child of Object.values(value)) pending.push(child);
  }
  return manifest;
}
