/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { interfaceEffectRuntimeTag } from "./interface-effects.js";
import {
  objectArgumentSupported,
  objectResultSupported,
} from "./object-abi.js";
import { ConstructorScratch } from "./constructor-scratch.js";
import { compileNativeValueCodec, withOwned } from "./native-value-codecs.js";
import { installExprValueMethods } from "./expr-values.js";
import { throwWithCleanup } from "./cleanup.js";

// A callback must capture only its cell, not a construction method's context
// containing the runtime: retired targets must allow that generation to collect.
function makeLeanCallback(cell) {
  return function virCallback(...args) {
    if (!cell.live) throw new Error("Vir callback belongs to a disposed runtime");
    return cell.runtime.callClosure(cell, args);
  };
}

// Add structural, syntax and automatic callable conversion to the same managed
// runtime. Primitive conversions and opaque Js/JSL ownership stay inherited.
export function withObjectValues(Base) {
  class ObjectValueRuntime extends Base {
    callClosure(cell, args) {
      this.requireLiveRuntime();
      const hostState = this.hostState;
      if (hostState?.callError) throw hostState.callError;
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
        try {
          // Match JS formal parameters: ignore extras, read absent values as
          // undefined, and convert each declared argument normally.
          fnArgs.forEach((arg, index) => {
            argObjs.push(
              this.makeObjectValue(arg, args[index], `callback argument ${index + 1}`),
            );
          });
          if (hostState?.callError) throw hostState.callError;
          this.requireLiveLeanObjectCell(cell, "callback");
          const effect = interfaceEffectRuntimeTag(signature.effect);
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
              cell.object, effect, argvPtr, argc,
            );
          } catch (error) {
            throw hostState?.takeCallError() ?? error;
          }
          const hostError = hostState?.takeCallError();
          if (hostError) throw hostError;
          this.requireLiveRuntime();
          if (resultObj === 0) {
            throw new Error(this.lastClosureCallError() || "closure call failed");
          }
          return this.liftObjectValue(
            plan.result, resultObj, "callback result",
          );
        } finally {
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

    ownedObjectField(obj, index, label) {
      const field = this.exports.vir_obj_field(obj, index);
      if (field === 0) {
        throw new Error(`${label} field ${index} is unavailable`);
      }
      return field;
    }

    withOwnedObjectField(obj, index, label, callback) {
      const field = this.ownedObjectField(obj, index, label);
      try {
        return callback(field);
      } finally {
        this.exports.vir_obj_dec(field);
      }
    }

    withOwnedObjectFields(obj, indexes, label, callback) {
      const fields = [];
      try {
        for (const index of indexes) {
          fields.push(this.ownedObjectField(obj, index, label));
        }
        return callback(fields);
      } finally {
        this.releaseOwnedObjects(fields);
      }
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

    makeObjectValue(type, value, label, options) {
      const scratch = new ConstructorScratch(this);
      scratch.mismatchScope = options?.mismatchScope;
      let object;
      try {
        object = this.nativeValueCodec(type, options).lower(value, label, scratch);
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

    makeObjectArrayFromOwnedElements(elementObjs, label) {
      let valuesPtr = 0;
      try {
        if (elementObjs.length !== 0) {
          valuesPtr = this.allocByteLength(
            elementObjs.length * 4,
            `${label} pointer array`,
          );
          this.writePointerArray(valuesPtr, elementObjs);
        }
        const sequenceObj = this.exports.vir_obj_array(
          valuesPtr,
          elementObjs.length,
        );
        if (sequenceObj === 0) {
          throw new Error(
            `${label} could not be lowered to a Lean array object`,
          );
        }
        elementObjs.length = 0;
        return sequenceObj;
      } finally {
        if (valuesPtr !== 0) {
          this.freeBytes(valuesPtr);
        }
      }
    }

    liftObjectFunction(type, obj, label) {
      return this.makeLeanObjectHandleTarget(obj, label, type, makeLeanCallback);
    }

    liftObjectConstructorList(obj, label, liftElement, { nilTag, consTag, headIndex, tailIndex }) {
      const values = [];
      let cursor = obj;
      let ownsCursor = false;
      try {
        while (true) {
          if (this.exports.vir_obj_is_scalar(cursor) !== 0) {
            const tag = this.exports.vir_obj_scalar_value(cursor) >>> 0;
            if (tag !== nilTag) {
              throw new Error(
                `${label} has unsupported Lean.List scalar tag ${tag}`,
              );
            }
            return values;
          }
          const tag = this.exports.vir_obj_tag(cursor);
          if (tag !== consTag) {
            throw new Error(
              `${label} has unsupported Lean.List constructor tag ${tag}`,
            );
          }
          const index = values.length;
          const head = this.ownedObjectField(cursor, headIndex, `${label}[${index}]`);
          try {
            values.push(liftElement(head, index));
          } finally {
            this.exports.vir_obj_dec(head);
          }

          let tail = this.ownedObjectField(
            cursor,
            tailIndex,
            `${label} tail after index ${index}`,
          );
          try {
            if (ownsCursor) {
              this.exports.vir_obj_dec(cursor);
            }
            cursor = tail;
            ownsCursor = true;
            tail = 0;
          } finally {
            if (tail !== 0) {
              this.exports.vir_obj_dec(tail);
            }
          }
        }
      } finally {
        if (ownsCursor) {
          this.exports.vir_obj_dec(cursor);
        }
      }
    }
  }
  installExprValueMethods(ObjectValueRuntime.prototype);
  return ObjectValueRuntime;
}
