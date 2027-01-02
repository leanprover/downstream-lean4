/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import {
  abortHostCallTransaction,
  beginHostCallTransaction,
  commitHostCallTransaction,
  disposeHostBindings,
  isPromiseLike,
  observeUnexpectedPromise,
} from "../host-boundary.js";
import {
  asError,
  collectCleanupError,
  throwCollectedErrors,
  throwWithCleanup,
} from "./cleanup.js";
import { HOST_IMPORT_BOUNDARY } from "./interface-manifest.js";
import { isValueConversionError, takeValueConversionError } from "./primitive-value-normalizers.js";
import { formatBoundaryInterface, isImmediateHostScalar } from "./value-interfaces.js";

const MAX_FINALIZER_ERRORS = 16;
const MAX_FINALIZER_ERROR_MESSAGE_LENGTH = 2048;
const UNPRINTABLE_FINALIZER_ERROR = "Error: <unprintable finalizer error>";

function formatFinalizerError(error) {
  let name = "Error";
  let message;
  try {
    if (error !== null && (typeof error === "object" || typeof error === "function")) {
      const candidateName = error.name;
      if (typeof candidateName === "string" && candidateName !== "") name = candidateName;
      const candidateMessage = error.message;
      if (typeof candidateMessage === "string") message = candidateMessage;
    }
    if (message === undefined) message = String(error);
    return `${name}: ${message}`.slice(0, MAX_FINALIZER_ERROR_MESSAGE_LENGTH);
  } catch {
    return UNPRINTABLE_FINALIZER_ERROR;
  }
}

/** Host targets implemented directly by the object-handle dispatcher. */
export const RUNTIME_INTRINSIC_HOST_TARGETS = Object.freeze({
  leanRef: "js.leanRef",
  leanRefValue: "js.leanRef.value",
});

// Each use is emitted for a closed type by the compiler.
const JSON_SAFE_DECODER = "js.jsonSafeV1.decode";

export const hostKeys = Object.freeze(["hostBindings", "defaultHostBindings", "requireHostBindings", "imports"]);

// Snapshot own options before acquisition. An explicit null disables the provider.
export function snapshotHostOptions(options, defaultHostBindings) {
  const host = Object.create(null);
  for (const key of hostKeys) {
    if (Object.hasOwn(options, key)) host[key] = options[key];
  }
  if (host.defaultHostBindings === undefined)
    host.defaultHostBindings = defaultHostBindings;
  return host;
}

export class VirHostState {
  constructor({
    hostBindings = null,
    defaultHostBindings = null,
    ownsDefaultHostBindings = false,
    requireHostBindings = false,
  } = {}) {
    this.exports = null;
    this.manifest = null;
    this.hostImportPlans = [];
    this.userBindings = hostBindings;
    this.defaultBindings = defaultHostBindings;
    this.ownsDefaultHostBindings = ownsDefaultHostBindings;
    this.requireHostBindings = requireHostBindings;
    this.ownedHostBindingsDisposed = false;
    this.runtime = null;
    this.retireRuntime = null;
    this.leanObjectHandleCells = new Set();
    this.leanObjectHandleTrackingClosed = false;
    this.pendingFault = null;
    this.callFrames = [];
    this.callTimings = [];
    this.finalizerErrorMessages = [];
    this.droppedFinalizerErrors = 0;
    this.disposed = false;
    this.disposing = false;
  }

  attach(exports) {
    this.exports = exports;
  }

  attachRuntime(runtime, retireRuntime = null) {
    this.runtime = runtime;
    this.retireRuntime = retireRuntime;
  }

  setManifest(manifest) {
    if (manifest === this.manifest) return;
    this.hostImportPlans = (manifest?.hostImports ?? []).map(entry => {
      const explicitConversion = entry.boundary === HOST_IMPORT_BOUNDARY.EXPLICIT_CONVERSION;
      return {
        entry,
        liftWithObject: entry.args.map(arg => explicitConversion || isImmediateHostScalar(arg.type)),
        lowerWithObject: explicitConversion || isImmediateHostScalar(entry.result),
        allowsPromise: ["promise", "any"].includes(entry.result.native.metadata?.jsKind),
      };
    });
    this.manifest = manifest;
  }

  // Lookup happens at each call, so this can only report what is absent now.
  checkRequiredHostBindings() {
    if (!this.requireHostBindings) return;
    const missing = new Set();
    for (const { entry } of this.hostImportPlans) {
      if (entry.boundary === HOST_IMPORT_BOUNDARY.OBJECT_HANDLE ||
          entry.target === JSON_SAFE_DECODER) continue;
      const binding = lookupHostBinding(entry.target, this.userBindings, this.defaultBindings);
      // A getter or Map method of the application can retire this runtime.
      this.requireActiveCall();
      if (typeof binding !== "function") missing.add(entry.target);
    }
    if (missing.size !== 0) {
      throw new TypeError(
        `Vir host import binding${missing.size === 1 ? "" : "s"} not found: ${[...missing].join(", ")}`,
      );
    }
  }

  beginCallFrame() {
    const frame = { uncaught: null };
    this.callFrames.push(frame);
    return frame;
  }

  endCallFrame(frame) {
    if (this.callFrames.pop() !== frame) {
      throw new Error("Vir host call frame stack is inconsistent");
    }
  }

  recordUncaughtValue(value) {
    const frame = this.callFrames.at(-1);
    if (frame !== undefined && frame.uncaught === null) {
      frame.uncaught = { value };
    }
  }

  retireWithFault(error) {
    if (this.pendingFault === null) {
      this.pendingFault = { value: error };
    }
    if (typeof this.retireRuntime === "function") {
      return this.retireRuntime(this.pendingFault.value);
    }
    return asError(this.pendingFault.value, "Wasm invocation failed");
  }

  takePendingFault() {
    const fault = this.pendingFault;
    this.pendingFault = null;
    return fault;
  }

  beginCallTiming(timing) {
    this.callTimings.push(timing);
  }

  endCallTiming(timing) {
    if (this.callTimings.pop() !== timing) {
      throw new Error("Vir host call timing stack is inconsistent");
    }
  }

  resourceRootCounts() {
    if (this.exports === null) return { active: 0, capacity: 0, reusable: 0 };
    return {
      active: this.exports.vir_resource_roots_active(),
      capacity: this.exports.vir_resource_roots_capacity(),
      reusable: this.exports.vir_resource_roots_reusable(),
    };
  }

  recordFinalizerError(error) {
    if (this.finalizerErrorMessages.length >= MAX_FINALIZER_ERRORS) {
      this.droppedFinalizerErrors++;
      return;
    }
    this.finalizerErrorMessages.push(formatFinalizerError(error));
  }

  takeFinalizerErrors() {
    const messages = this.finalizerErrorMessages.splice(0);
    const dropped = this.droppedFinalizerErrors;
    this.droppedFinalizerErrors = 0;
    if (dropped !== 0) {
      messages.push(
        `${dropped} additional finalizer error${dropped === 1 ? " was" : "s were"} discarded`,
      );
    }
    return messages.map((message) => new Error(message));
  }

  // Owned default bindings schedule timers, frames and other activity that
  // invokes Lean callbacks. Dispose them once, on runtime failure or disposal.
  disposeOwnedHostBindings() {
    if (!this.ownsDefaultHostBindings || this.ownedHostBindingsDisposed) return;
    this.ownedHostBindingsDisposed = true;
    disposeHostBindings(this.defaultBindings);
  }

  clearResourceRoots() {
    // Small hostless modules used by the raw boundary may have no resource ABI.
    this.exports?.vir_resource_roots_clear?.();
  }

  callObjects(slot, argvPtr, argc, exceptionPtr) {
    const timing = this.callTimings[this.callTimings.length - 1] ?? null;
    if (timing === null) return this.callObjectsImpl(slot, argvPtr, argc, exceptionPtr);
    const started = timing.beginHost();
    try {
      return this.callObjectsImpl(slot, argvPtr, argc, exceptionPtr);
    } finally {
      timing.endHost(started);
    }
  }

  requireActiveCall() {
    if (this.disposed) throw new Error("Vir host state has been disposed");
    const failure = this.runtime?.failure;
    if (failure != null) throw failure;
  }

  callObjectsImpl(slot, argvPtr, argc, exceptionPtr) {
    this.requireActiveCall();
    if (this.exports === null) {
      throw new Error(
        "Vir host import called before WASM exports were attached",
      );
    }
    if (this.runtime === null) {
      throw new Error("Vir host import called before runtime was attached");
    }
    const runtime = this.runtime;
    // WebAssembly presents i32 imports as signed JS numbers.
    const index = slot >>> 0;
    const plan = this.hostImportPlans[index];
    if (plan === undefined) {
      throw new Error(`Vir host import slot ${index} is not registered`);
    }
    const { entry, liftWithObject, lowerWithObject, allowsPromise } = plan;
    const deliverException = (error) => {
      // A host result that does not convert is the binding's error, even when
      // this call runs inside the conversion of a caller's argument.
      takeValueConversionError(error);
      // Pure imports (no exception slot), disposed runtimes, and failed
      // runtimes cannot deliver a catchable value back to Lean.
      if (!exceptionPtr || this.disposed) throw error;
      this.requireActiveCall();
      const handle = runtime.rootResourceObject(
        error,
        "Vir resource root table exhausted while rooting JavaScript exception",
        { cause: error },
      );
      new DataView(this.exports.memory.buffer).setUint32(exceptionPtr >>> 0, handle, true);
      return 0;
    };

    if (entry.boundary === HOST_IMPORT_BOUNDARY.OBJECT_HANDLE) {
      try {
        return this.callObjectHandle(entry, argvPtr, argc);
      } catch (error) {
        return deliverException(error);
      }
    }
    if (entry.target === JSON_SAFE_DECODER) {
      try {
        return this.callJsonSafeDecoder(entry, argvPtr, argc);
      } catch (error) {
        return deliverException(error);
      }
    }

    let binding;
    let args;
    try {
      binding = lookupHostBinding(
        entry.target,
        this.userBindings,
        this.defaultBindings,
      );
      if (typeof binding !== "function") {
        throw new TypeError(`Vir host import binding not found: ${entry.target}`);
      }
      args = this.readObjectArgv(argvPtr, argc);
      if (args.length !== entry.args.length) {
        throw new TypeError(
          `Vir host import ${entry.target} expects ${entry.args.length} arguments, got ${args.length}`,
        );
      }
      // Lifted callbacks own their closure roots through JS reachability, even if
      // this call fails. Explicit host effects still use transactional rollback.
      for (let i = 0; i < args.length; i++) {
        const { name, type } = entry.args[i];
        const label = `${entry.target} argument ${name}`;
        args[i] = liftWithObject[i]
          ? runtime.liftObjectValue(type, args[i], label)
          : runtime.liftJsObjectValue(type, args[i], label);
      }
      this.requireActiveCall();
    } catch (error) {
      return deliverException(error);
    }

    const transaction = beginHostCallTransaction();
    try {
      const value = binding(...args);
      this.requireActiveCall();
      const unexpectedPromise = !allowsPromise && isPromiseLike(value);
      // Looking up a thenable's `then` can itself enter application code.
      this.requireActiveCall();
      if (unexpectedPromise) {
        observeUnexpectedPromise(value);
        throw new TypeError(
          `Vir host import ${entry.target} returned a Promise where ${formatBoundaryInterface(entry.result)} requires a synchronously lowered value`,
        );
      }
      const resultLabel = `${entry.target} result`;
      const resultObject = lowerWithObject
        ? runtime.makeObjectValue(entry.result, value, resultLabel)
        : runtime.makeJsObjectValue(entry.result, value, resultLabel);
      this.requireActiveCall();
      commitHostCallTransaction(transaction);
      return resultObject;
    } catch (error) {
      const errors = [error];
      collectCleanupError(errors, () => abortHostCallTransaction(transaction));
      if (errors.length > 1) {
        const fault = new AggregateError(
          errors,
          `Vir host import ${entry.target} failed during transactional rollback`,
        );
        throw this.retireWithFault(fault);
      }
      return deliverException(error);
    }
  }

  callJsonSafeDecoder(entry, argvPtr, argc) {
    const runtime = this.runtime;
    const requireLive = () => {
      this.requireActiveCall();
      runtime.requireLiveRuntime();
    };
    requireLive();
    if (argc !== 1) throw new Error("invalid generated JSON-safe decoder signature");
    const options = { representation: "json-safe-v1-decode" };
    this.validatedJsonSafeDecoders ??= new WeakSet();
    if (!this.validatedJsonSafeDecoders.has(entry)) {
      requireJsonSafeDecoderSignature(entry);
      runtime.nativeValueCodec(entry.result, options);
      this.validatedJsonSafeDecoders.add(entry);
    }
    const [arg] = this.readObjectArgv(argvPtr, argc);
    const value = runtime.liftJsObjectValue(entry.args[0].type, arg, "JSON-safe decoder input");
    // A reply getter can start another conversion. Its errors belong to that call.
    const mismatchScope = {};
    const lower = (outcome, loweringOptions = options) =>
      runtime.makeObjectValue(entry.result, outcome, "JSON-safe decoder result", loweringOptions);
    requireLive();
    let result;
    try {
      result = lower({ kind: "ok", value }, { ...options, mismatchScope });
    } catch (error) {
      requireLive();
      if (!isValueConversionError(error, mismatchScope)) throw error;
      result = lower({ kind: "error", value: error.message });
    }
    try {
      requireLive();
    } catch (error) {
      throwWithCleanup(error, () => runtime.releaseOwnedObjects([result]), "JSON-safe decoder result release failed");
    }
    return result;
  }

  callObjectHandle(entry, argvPtr, argc) {
    const argObjects = this.readObjectArgv(argvPtr, argc);
    if (argObjects.length !== entry.args.length) {
      throw new Error(
        `Vir host import ${entry.target} expects ${entry.args.length} arguments, got ${argObjects.length}`,
      );
    }
    if (
      entry.target === RUNTIME_INTRINSIC_HOST_TARGETS.leanRef &&
      entry.args.length === 1 &&
      isLeanObjectDescriptor(entry.args[0]?.type) &&
      isLeanRefDescriptor(entry.result)
    ) {
      const resource = this.runtime.makeLeanObjectHandleResource(
        argObjects[0],
        `${entry.target} argument ${entry.args[0].name}`,
      );
      const cell = this.runtime.leanObjectHandleCell(
        resource,
        `${entry.target} result`,
      );
      try {
        return this.runtime.makeJsObjectValue(
          entry.result,
          resource,
          `${entry.target} result`,
        );
      } catch (error) {
        throwWithCleanup(
          error,
          () => this.runtime.releaseLeanObjectHandleCell(cell),
          `${entry.target} failed during result cleanup`,
        );
      }
    }
    if (
      entry.target === RUNTIME_INTRINSIC_HOST_TARGETS.leanRefValue &&
      entry.args.length === 1 &&
      isLeanRefDescriptor(entry.args[0]?.type) &&
      isLeanObjectDescriptor(entry.result)
    ) {
      const resource = this.runtime.liftJsObjectValue(
        entry.args[0].type,
        argObjects[0],
        `${entry.target} argument ${entry.args[0].name}`,
      );
      return this.runtime.retainLeanObjectHandleValue(
        resource,
        `${entry.target} argument ${entry.args[0].name}`,
      );
    }
    throw new Error(
      `Vir host import ${entry.target} has unsupported objectHandle signature`,
    );
  }

  trackLeanObjectHandleCell(cell) {
    const isCallback = cell.callType != null;
    if (
      this.disposed ||
      this.runtime === null ||
      this.leanObjectHandleTrackingClosed ||
      (this.disposing && !isCallback)
    ) {
      throw new Error(
        "cannot track a Lean object handle in an inactive host state",
      );
    }
    cell.onRelease = () => {
      this.leanObjectHandleCells.delete(cell);
    };
    this.leanObjectHandleCells.add(cell);
    return cell;
  }

  readObjectArgv(argvPtr, argc) {
    if (argvPtr === 0 && argc !== 0) {
      throw new Error("Vir host import object argv pointer is null");
    }
    const view = new DataView(this.exports.memory.buffer, argvPtr >>> 0, argc * 4);
    const args = new Array(argc);
    for (let i = 0; i < argc; i++) args[i] = view.getUint32(i * 4, true);
    return args;
  }

  dispose() {
    if (this.disposed || this.disposing) return;
    this.disposing = true;
    const errors = [];
    try {
      this.pendingFault = null;

      collectCleanupError(errors, () => this.disposeOwnedHostBindings());

      collectCleanupError(errors, () => this.releaseLeanObjectHandleCells());
      collectCleanupError(errors, () => this.clearResourceRoots());
      errors.push(...this.takeFinalizerErrors());
    } finally {
      this.disposed = true;
      this.disposing = false;
      this.runtime = null;
      this.retireRuntime = null;
      this.exports = null;
      this.userBindings = null;
      this.defaultBindings = null;
    }
    throwCollectedErrors(errors, "Vir host state disposal failed");
  }

  releaseLeanObjectHandleCells() {
    // Providers may synchronously convert callbacks while cleaning up. Close
    // acquisition before the final snapshot so every accepted cell is retired.
    this.leanObjectHandleTrackingClosed = true;
    const errors = [];
    for (const cell of Array.from(this.leanObjectHandleCells)) {
      collectCleanupError(errors, () =>
        this.runtime.releaseLeanObjectHandleCell(cell),
      );
    }
    this.leanObjectHandleCells.clear();
    throwCollectedErrors(errors, "Lean object handle release failed");
  }
}

// The admitted result plans construct both outcomes and own the ABI layout.
function requireJsonSafeDecoderSignature(entry) {
  const input = entry.args[0]?.type;
  const outcome = entry.result.value;
  const cases = outcome.tag === "variant" ? outcome.cases : [];
  const error = cases.find(candidate => candidate.kind === "error");
  const ok = cases.find(candidate => candidate.kind === "ok");
  if (entry.boundary !== HOST_IMPORT_BOUNDARY.EXPLICIT_CONVERSION || entry.effect !== "runtime" ||
      entry.args.length !== 1 || input.native.type.tag !== "resource" ||
      input.native.metadata.jsKind !== "any" || input.value.tag !== "jsReference" ||
      cases.length !== 2 || ok?.payload !== "value" ||
      error?.payload !== "value" || error.value.tag !== "string")
    throw new Error("invalid generated JSON-safe decoder signature");
}

function isLeanObjectDescriptor(type) {
  return (
    type?.native?.type?.tag === "leanObject" &&
    type?.value?.tag === "leanReference"
  );
}

function isLeanRefDescriptor(type) {
  return type?.native?.metadata?.jsKind === "leanRef";
}

function lookupHostBinding(target, userBindings, defaultBindings) {
  const userBinding = lookupHostBindingIn(target, userBindings);
  if (typeof userBinding === "function") {
    return userBinding;
  }
  return lookupHostBindingIn(target, defaultBindings);
}

function lookupHostBindingIn(target, bindings) {
  if (bindings === null || bindings === undefined) {
    return undefined;
  }
  if (bindings instanceof Map && bindings.has(target)) {
    return bindings.get(target);
  }
  if (typeof bindings === "object" && Object.hasOwn(bindings, target)) {
    return bindings[target];
  }
  return undefined;
}
