/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { normalizeUint32 } from "./vir-codec.js";
import {
  requireTypedArrayBytes,
  normalizeBoundedUnsignedBigInt,
  normalizeDecimal,
  normalizeFloat,
  normalizeInteger,
  ValueConversionError,
} from "./primitive-value-normalizers.js";

const MAX_UINT64 = 0xffffffffffffffffn;
const MAX_WASM32_USIZE = 0xffffffffn;
const MAX_WASM32_SCALAR_NAT = 0x7fffffffn;

const float64Bytes = Float64Array.BYTES_PER_ELEMENT;
const nativeLittleEndian = new Uint8Array(Uint16Array.of(1).buffer)[0] === 1;

function swapFloat64Bytes(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  for (let offset = 0; offset < view.byteLength; offset += float64Bytes)
    view.setBigUint64(offset, view.getBigUint64(offset, true), false);
}

function lowerPackedArray(runtime, bytes, label, type, constructor, width) {
  if (bytes.byteLength > 0xffffffff)
    throw new RangeError(`${label} ${type} is too large for wasm32`);
  if (bytes.buffer === runtime.exports.memory.buffer) bytes = bytes.slice();
  const length = bytes.byteLength / width;
  const ptr = length === 0 ? 0 : runtime.allocByteLength(bytes.byteLength, label);
  try {
    if (ptr !== 0) {
      const destination = new Uint8Array(runtime.exports.memory.buffer, ptr, length * width);
      destination.set(bytes);
      if (width === float64Bytes && !nativeLittleEndian) swapFloat64Bytes(destination);
    }
    const obj = runtime.exports[constructor](ptr, length);
    if (obj === 0) throw new Error(`${label} could not be lowered to a Lean ${type} object`);
    return obj;
  } finally {
    if (ptr !== 0) runtime.freeBytes(ptr);
  }
}

export const primitiveValueMethods = {
  readObjectNat(obj) {
    if (this.targetPointerBytes() === 4 && this.exports.vir_obj_is_scalar(obj) !== 0)
      return BigInt(this.exports.vir_obj_scalar_value(obj) >>> 0);
    return BigInt(this.readObjectDecimal(obj, "vir_obj_nat_decimal"));
  },

  makeObjectByteArray(value, label, scratch) {
    const bytes = requireTypedArrayBytes(value, "Uint8Array", label, scratch?.borrowedArrays);
    return lowerPackedArray(this, bytes, label, "ByteArray", "vir_obj_byte_array", 1);
  },

  makeObjectFloatArray(value, label, scratch) {
    const bytes = requireTypedArrayBytes(value, "Float64Array", label, scratch?.borrowedArrays);
    return lowerPackedArray(this, bytes, label, "FloatArray", "vir_obj_float_array", float64Bytes);
  },

  makeObjectString(value, label, scratch) {
    return this.withWasmString(value, label, (inputPtr, inputLen) => {
      const argObj = this.exports.vir_obj_string(inputPtr, inputLen);
      if (argObj === 0) {
        throw new Error(
          `${label} could not be lowered to a Lean string object`,
        );
      }
      return argObj;
    }, scratch);
  },

  makeObjectUint32(value, label) {
    const argObj = this.exports.vir_obj_uint32(normalizeUint32(value, label));
    if (argObj === 0) {
      throw new Error(`${label} could not be lowered to a Lean UInt32 object`);
    }
    return argObj;
  },

  makeObjectUint64(value, label, scope) {
    const argObj = this.exports.vir_obj_uint64_scalar(
      normalizeBoundedUnsignedBigInt(value, label, MAX_UINT64, "UInt64", scope),
    );
    if (argObj === 0) {
      throw new Error(`${label} could not be lowered to a Lean UInt64 object`);
    }
    return argObj;
  },

  requireWasm32USize() {
    if (this.targetPointerBytes() !== 4) {
      throw new Error("direct USize transport requires a wasm32 runtime");
    }
  },

  makeObjectUSize(value, label) {
    this.requireWasm32USize();
    const argObj = this.exports.vir_obj_usize_scalar(
      Number(
        normalizeBoundedUnsignedBigInt(value, label, MAX_WASM32_USIZE, "USize"),
      ),
    );
    if (argObj === 0) {
      throw new Error(`${label} could not be lowered to a Lean USize object`);
    }
    return argObj;
  },

  makeObjectFloat(value, label) {
    const argObj = this.exports.vir_obj_float(normalizeFloat(value, label));
    if (argObj === 0) {
      throw new Error(`${label} could not be lowered to a Lean Float object`);
    }
    return argObj;
  },

  makeObjectFloat32(value, label) {
    const argObj = this.exports.vir_obj_float32(
      Math.fround(normalizeFloat(value, label)),
    );
    if (argObj === 0) {
      throw new Error(`${label} could not be lowered to a Lean Float32 object`);
    }
    return argObj;
  },

  readObjectByteArray(obj) {
    return this.readWasmBytes(
      this.exports.vir_obj_byte_array_data(obj),
      this.exports.vir_obj_byte_array_size(obj),
    );
  },

  readObjectFloatArray(obj) {
    const data = this.exports.vir_obj_float_array_data(obj);
    const size = this.exports.vir_obj_float_array_size(obj) >>> 0;
    const bytes = this.readWasmBytes(data, size * float64Bytes);
    if (!nativeLittleEndian) swapFloat64Bytes(bytes);
    return new Float64Array(bytes.buffer);
  },

  readBoundedObjectScalar(obj, label, max) {
    const value = this.readObjectScalar(obj, label);
    if (value > max) {
      throw new Error(`${label} scalar value ${value} exceeds ${max}`);
    }
    return value;
  },
};

// Scalar operations and exact resource/reference passage belong to the managed
// composition too. Structural traversal remains in optional object conversion.
export function compilePrimitiveValueCodec(runtime, native, view, { jsonSafe = false } = {}) {
  if (native.ref !== undefined) return null;
  const type = native.type, codec = {};
  switch (type.tag) {
    case "nat":
    case "int": {
      const signed = type.tag === "int";
      codec.lower = (value, label, scratch) => {
        if (jsonSafe) {
          requireCanonicalDecimal(value, label, signed, scratch?.mismatchScope);
          return runtime.makeObjectDecimal(signed ? "vir_obj_int" : "vir_obj_nat", value, label, scratch);
        }
        // Use the native scalar operation for exactly representable wasm32 Nats.
        // Heap naturals and textual inputs keep arbitrary-precision conversion.
        if (!signed && runtime.targetPointerBytes() === 4 && (
          (typeof value === "bigint" && value >= 0n && value <= MAX_WASM32_SCALAR_NAT) ||
          (Number.isInteger(value) && value >= 0 && value <= Number(MAX_WASM32_SCALAR_NAT))))
          return runtime.makeObjectScalar(Number(value), label);
        return runtime.makeObjectDecimal(signed ? "vir_obj_int" : "vir_obj_nat",
          normalizeDecimal(value, label, { signed }), label, scratch);
      };
      if (jsonSafe) codec.lift = obj => {
        if (!signed && runtime.targetPointerBytes() === 4 && runtime.exports.vir_obj_is_scalar(obj) !== 0)
          return String(runtime.exports.vir_obj_scalar_value(obj) >>> 0);
        return runtime.readObjectDecimal(obj, signed ? "vir_obj_int_decimal" : "vir_obj_nat_decimal");
      };
      else codec.lift = obj => signed ? BigInt(runtime.readObjectDecimal(obj, "vir_obj_int_decimal")) : runtime.readObjectNat(obj);
      break;
    }
    case "string":
      codec.lower = (value, label, scratch) => runtime.makeObjectString(value, label, scratch);
      codec.lift = obj => runtime.readObjectString(obj);
      break;
    case "byteArray":
      codec.lower = (value, label, scratch) =>
        runtime.makeObjectByteArray(jsonSafe ? jsonBytes(value, label, scratch?.mismatchScope) : value, label, scratch);
      codec.lift = obj => jsonSafe ? Array.from(runtime.readObjectByteArray(obj)) : runtime.readObjectByteArray(obj);
      break;
    case "floatArray":
      codec.lower = (value, label, scratch) => runtime.makeObjectFloatArray(value, label, scratch);
      codec.lift = obj => runtime.readObjectFloatArray(obj);
      break;
    case "resource":
      codec.lower = (value, label) => runtime.makeObjectResource(value, label);
      codec.lift = (obj, label) => runtime.liftObjectResource(obj, label);
      break;
    case "unsigned": {
      const width = type.width;
      if (width === "usize") runtime.requireWasm32USize();
      if (width === 8 || width === 16) {
        codec.lower = (value, label, scratch) => runtime.makeObjectScalar(
          normalizeInteger(value, label, 0, 2 ** width - 1, scratch?.mismatchScope), label);
        codec.lift = (obj, label) => runtime.readBoundedObjectScalar(obj, label, 2 ** width - 1);
      } else {
        const suffix = width === "usize" ? "USize" : `Uint${width}`;
        codec.lower = (value, label, scratch) => runtime[`makeObject${suffix}`](value, label, scratch?.mismatchScope);
        codec.lift = obj => width === 64 ? BigInt.asUintN(64, runtime.exports.vir_obj_uint64_value(obj))
          : runtime.exports[width === "usize" ? "vir_obj_usize_value" : "vir_obj_uint32_value"](obj) >>> 0;
      }
      // Packed scalar storage uses the same validation as an object boundary.
      if (jsonSafe) {
        const lower = codec.lower;
        codec.lower = (value, label, scratch) => {
          const scope = scratch?.mismatchScope;
          if (width === 64) requireCanonicalDecimal(value, label, false, scope);
          else normalizeInteger(value, label, 0, width === "usize" ? 0xffffffff : 2 ** width - 1, scope);
          return lower(value, label, scratch);
        };
        if (width === 64) codec.lift = obj => BigInt.asUintN(64, runtime.exports.vir_obj_uint64_value(obj)).toString();
      }
      codec.scalar = unsignedScalar(width === "usize" ? 32 : width, jsonSafe);
      if (width === "usize") codec.usize = {
        write(value, label, scope) {
          if (jsonSafe) normalizeInteger(value, label, 0, 0xffffffff, scope);
          return normalizeBoundedUnsignedBigInt(value, label, MAX_WASM32_USIZE, "USize");
        },
        read: value => value,
      };
      break;
    }
    case "float": {
      const single = type.width === 32;
      codec.lower = (value, label) => single ? runtime.makeObjectFloat32(value, label)
        : runtime.makeObjectFloat(value, label);
      codec.lift = obj => single ? Math.fround(runtime.exports.vir_obj_float32_value(obj))
        : runtime.exports.vir_obj_float_value(obj);
      codec.scalar = {
        write(bytes, offset, _size, value, label) {
          if (typeof value !== "number") throw new TypeError(`${label} must be a number`);
          bytes[single ? "setFloat32" : "setFloat64"](offset, value, true);
        },
        read: (bytes, offset) => bytes[single ? "getFloat32" : "getFloat64"](offset, true),
      };
      break;
    }
    case "leanObject": {
      if (view.tag === "leanReference") {
        codec.lower = (value, label) => runtime.retainLeanObjectHandleValue(value, label);
        codec.lift = (obj, label) => runtime.makeLeanObjectHandleResource(obj, label);
      } else if (["unit", "boolean", "enum"].includes(view.tag)) {
        const constructors = native.metadata.constructors;
        const scalar = immediateView(constructors, view, jsonSafe);
        const objects = constructors.map((_ctor, index) => runtime.makeObjectScalar(index, "immediate constructor binding"));
        const ordinals = new Map(objects.map((obj, index) => [obj, index]));
        codec.lower = (value, label, scratch) => objects[scalar.encode(value, label, scratch?.mismatchScope)];
        codec.lift = (obj, label) => {
          const index = ordinals.get(obj);
          if (index === undefined) throw new Error(`${label} constructor is out of range`);
          return scalar.decode(index, label);
        };
        codec.scalar = {
          write: (bytes, offset, size, value, label, scope) =>
            writeOrdinal(bytes, offset, size, scalar.encode(value, label, scope)),
          read: (bytes, offset, size, label) => scalar.decode(readOrdinal(bytes, offset, size), label),
        };
      } else return null;
      break;
    }
    default: return null;
  }
  return Object.freeze(codec);
}

function immediateView(constructors, view, jsonSafe) {
  const count = constructors.length;
  let encode, decode;
  if (view.tag === "unit") {
    encode = (value, label, scope) => {
      if (value !== null && (jsonSafe || value !== undefined))
        throw new ValueConversionError(`${label} must be Unit${jsonSafe ? " (null)" : ""}`, scope);
      return 0;
    };
    decode = () => jsonSafe ? null : undefined;
  } else if (view.tag === "boolean") {
    const no = view.false, yes = view.true;
    encode = (value, label, scope) => {
      if (typeof value !== "boolean") throw new ValueConversionError(`${label} must be a boolean`, scope);
      return value ? yes : no;
    };
    decode = value => value === yes;
  } else {
    const names = [...view.cases], ordinals = new Map(names.map((name, index) => [name, index]));
    encode = (value, label, scope) => {
      const index = ordinals.get(value);
      if (index === undefined) throw new ValueConversionError(`${label} has unknown enum value`, scope);
      return index;
    };
    decode = value => names[value];
  }
  return { encode, decode(index, label) {
    if (!Number.isInteger(index) || index < 0 || index >= count) throw new Error(`${label} constructor is out of range`);
    return decode(index);
  } };
}

function unsignedScalar(width, jsonSafe) {
  const max = width === 64 ? 0xffffffffffffffffn : 2 ** width - 1;
  return {
    write(bytes, offset, _size, value, label, scope) {
      if (width === 64) {
        if (jsonSafe) requireCanonicalDecimal(value, label, false, scope);
        const n = normalizeBoundedUnsignedBigInt(value, label, max, "UInt64", scope);
        bytes.setBigUint64(offset, n, true);
      } else bytes[`setUint${width}`](offset, normalizeInteger(value, label, 0, max, scope), true);
    },
    read(bytes, offset) {
      const value = bytes[width === 64 ? "getBigUint64" : `getUint${width}`](offset, true);
      return jsonSafe && width === 64 ? value.toString() : value;
    },
  };
}
function requireCanonicalDecimal(value, label, signed, scope) {
  const pattern = signed ? /^(?:0|-?[1-9][0-9]*)$/ : /^(?:0|[1-9][0-9]*)$/;
  // JS's $ anchor also matches before a final line terminator.
  if (typeof value !== "string" || !pattern.test(value) || value.trim() !== value)
    throw new ValueConversionError(`${label} must be a canonical ${signed ? "signed" : "unsigned"} decimal string`, scope);
}
function jsonBytes(value, label, scope) {
  if (!Array.isArray(value)) throw new ValueConversionError(`${label} must be a byte array`, scope);
  const bytes = new Uint8Array(value.length);
  for (let index = 0; index < value.length; index++)
    bytes[index] = normalizeInteger(value[index], `${label}[${index}]`, 0, 255, scope);
  return bytes;
}
function writeOrdinal(bytes, offset, size, value) {
  if (size === 8) bytes.setBigUint64(offset, BigInt(value), true);
  else bytes[`setUint${size * 8}`](offset, value, true);
}
function readOrdinal(bytes, offset, size) {
  return size === 8 ? Number(bytes.getBigUint64(offset, true)) : bytes[`getUint${size * 8}`](offset, true);
}
