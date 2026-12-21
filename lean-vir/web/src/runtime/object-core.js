/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { VIR_CALLBACK_RETIRED } from "../host-boundary.js";
import { ValueConversionError } from "./primitive-value-normalizers.js";

import {
  directJsArgumentSupported,
  directJsResultSupported,
} from "./js-value-support.js";
import { OBJECT_VALUE_EXPORTS } from "./object-abi-exports.js";
import {
  collectCleanupError,
  throwCollectedErrors,
  throwWithCleanup,
} from "./cleanup.js";
const textEncoder = new TextEncoder();

// JSL objects and converted callbacks retain one Lean value through the same
// out-of-band cell. JavaScript reachability controls its lifetime; calling
// metadata does not introduce a separate owner.
const leanObjectHandleStates = new WeakMap();
const leanObjectHandleFinalizer =
  typeof FinalizationRegistry === "function"
    ? new FinalizationRegistry((weakCell) => {
        const cell = weakCell.deref();
        if (cell === undefined) return;
        const hostState = cell.runtime?.hostState;
        try {
          releaseLeanObjectHandleCell(cell, true);
        } catch (error) {
          try {
            hostState?.recordFinalizerError(error);
          } catch {
            // Finalization must never surface through the host job queue.
          }
        }
      })
    : null;

function normalizeObjectPointer(value, label) {
  // Wasm i32 exports return signed numbers; pointer-array reads are unsigned.
  if (!Number.isInteger(value) || value < -0x80000000 || value > 0xffffffff) {
    throw new Error(`${label} must be a live Lean object pointer`);
  }
  const object = value >>> 0;
  if (object === 0) {
    throw new Error(`${label} must be a live Lean object pointer`);
  }
  return object;
}

function releaseLeanObjectHandleCell(cell, fromFinalizer = false) {
  const onRelease = cell?.onRelease;
  if (cell !== null && cell !== undefined) {
    cell.onRelease = null;
  }
  if (cell?.live !== true) {
    if (typeof onRelease === "function") onRelease();
    return false;
  }
  const runtime = cell.runtime;
  const object = cell.object;
  cell.live = false;
  cell.runtime = null;
  cell.object = 0;
  cell.callType = null;
  if (!fromFinalizer) {
    leanObjectHandleFinalizer?.unregister(cell);
  }
  const errors = [];
  collectCleanupError(errors, () => runtime.exports.vir_obj_dec(object));
  if (typeof onRelease === "function") collectCleanupError(errors, onRelease);
  throwCollectedErrors(errors, "Lean object handle release failed");
  return true;
}

// A single shared getter avoids a second closure or owner per callback.
// Failure is synchronous even when host cleanup is queued for a later microtask.
const callbackRetirement = {
  get() {
    const cell = leanObjectHandleStates.get(this);
    if (!cell) return false;
    return !cell.live || cell.runtime.disposing || cell.runtime.disposed ||
      cell.runtime.failure != null;
  },
};

function attachLeanObjectHandle(cell, target) {
  if (cell?.live !== true) {
    throw new Error("cannot create a released Lean object handle");
  }
  leanObjectHandleStates.set(target, cell);
  if (typeof target === "function") {
    Object.defineProperty(target, VIR_CALLBACK_RETIRED, callbackRetirement);
  }
  // Weakening the entire cleanup record also avoids rooting the generation
  // through cell.onRelease. The live target and host tracking set still own it.
  leanObjectHandleFinalizer?.register(target, new WeakRef(cell), cell);
  return target;
}

function requireLiveLeanObjectCell(cell, runtime, label) {
  if (cell?.runtime !== runtime || cell.live !== true) {
    throw new Error(`${label} must be a live Lean object handle resource`);
  }
  normalizeObjectPointer(cell.object, label);
  return cell;
}

function requireLeanObjectHandle(resource, runtime, label) {
  const cell = leanObjectHandleStates.get(resource);
  if (cell?.callType !== null) {
    throw new Error(`${label} must be a live Lean object handle resource`);
  }
  return requireLiveLeanObjectCell(cell, runtime, label);
}

export function requireString(value, label, scope) {
  if (typeof value !== "string") {
    throw new ValueConversionError(`${label} must be a string`, scope);
  }
  return value;
}

export const objectCoreMethods = {
  hasObjectValueExports() {
    return ["vir_call_resolved_objects", ...OBJECT_VALUE_EXPORTS].every(
      (name) => typeof this.exports[name] === "function",
    );
  },

  makeJsObjectValue(type, value, label) {
    if (!directJsResultSupported(type)) {
      throw new Error(`${label} has unsupported direct JavaScript result type`);
    }
    return this.makeObjectValue(type, value, label);
  },

  makeObjectScalar(value, label) {
    const argObj = this.exports.vir_obj_scalar(value);
    if (argObj === 0) {
      throw new Error(`${label} could not be lowered to a Lean scalar object`);
    }
    return argObj;
  },

  makeObjectDecimal(constructorName, decimal, label, scratch) {
    return this.withWasmUtf8(decimal, (inputPtr, inputLen) => {
      const argObj = this.exports[constructorName](inputPtr, inputLen);
      if (argObj === 0) {
        throw new Error(`${label} could not be lowered to a Lean object`);
      }
      return argObj;
    }, scratch);
  },

  withWasmString(value, label, callback, scratch) {
    return this.withWasmUtf8(requireString(value, label, scratch?.mismatchScope), callback, scratch);
  },

  withWasmUtf8(text, callback, scratch) {
    if (scratch !== undefined) return scratch.withUtf8(text, callback);
    const bytes = textEncoder.encode(text);
    const inputPtr = this.allocBytes(bytes);
    try {
      return callback(inputPtr, bytes.byteLength);
    } finally {
      this.freeBytes(inputPtr);
    }
  },

  makeObjectResource(value, label) {
    const argObj = this.exports.vir_obj_resource(value);
    if (argObj === 0) {
      throw new Error(
        `${label} could not be lowered to a Lean host resource object`,
      );
    }
    return argObj;
  },

  makeLeanObjectHandleTarget(obj, label, callType, makeTarget) {
    const object = normalizeObjectPointer(obj, label);
    this.exports.vir_obj_inc(object);
    const cell = { runtime: this, object, live: true, onRelease: null, callType };
    try {
      if (typeof this.hostState?.trackLeanObjectHandleCell !== "function") {
        throw new Error(`${label} requires deterministic Lean object handle tracking`);
      }
      this.hostState.trackLeanObjectHandleCell(cell);
      return attachLeanObjectHandle(cell, makeTarget(cell));
    } catch (error) {
      throwWithCleanup(
        error, () => releaseLeanObjectHandleCell(cell),
        "Lean object handle creation failed",
      );
    }
  },

  makeLeanObjectHandleResource(obj, label) {
    return this.makeLeanObjectHandleTarget(obj, label, null, () => ({}));
  },

  requireLiveLeanObjectCell(cell, label) {
    return requireLiveLeanObjectCell(cell, this, label);
  },

  leanCallbackCell(callback, label) {
    const cell = leanObjectHandleStates.get(callback);
    if (typeof callback !== "function" || cell?.callType == null) {
      throw new Error(`${label} must be a live Lean callback`);
    }
    return requireLiveLeanObjectCell(cell, this, label);
  },

  leanObjectHandleCell(resource, label) {
    return requireLeanObjectHandle(resource, this, label);
  },

  releaseLeanObjectHandleCell(cell) {
    return releaseLeanObjectHandleCell(cell);
  },

  releaseOwnedObjects(objects) {
    for (const obj of objects) {
      if (this.disposed) break;
      if (obj !== 0) {
        this.exports.vir_obj_dec(obj);
      }
    }
    objects.length = 0;
  },

  readObjectString(obj) {
    return this.readWasmString(
      this.exports.vir_obj_string_data(obj),
      this.exports.vir_obj_string_size(obj),
    );
  },

  readObjectDecimal(obj, decimalName) {
    const data = this.exports[decimalName](obj);
    const len = this.exports.vir_obj_decimal_size();
    return this.readWasmString(data, len);
  },

  readObjectScalar(obj, label) {
    if (this.exports.vir_obj_is_scalar(obj) === 0) {
      throw new Error(`${label} is not a Lean scalar object`);
    }
    return this.exports.vir_obj_scalar_value(obj) >>> 0;
  },

  liftJsObjectValue(type, obj, label) {
    if (!directJsArgumentSupported(type)) {
      throw new Error(
        `${label} has unsupported direct JavaScript argument type`,
      );
    }
    return this.liftObjectValue(type, obj, label);
  },

  liftObjectResource(obj, label) {
    if (this.exports.vir_obj_resource_is_valid(obj) !== 0) {
      return this.exports.vir_obj_resource_externref(obj);
    }
    throw new Error(`${label} did not lift to a live host resource`);
  },

  retainLeanObjectHandleValue(resource, label) {
    const cell = requireLeanObjectHandle(resource, this, label);
    const object = normalizeObjectPointer(cell.object, label);
    this.exports.vir_obj_inc(object);
    return object;
  },
};
