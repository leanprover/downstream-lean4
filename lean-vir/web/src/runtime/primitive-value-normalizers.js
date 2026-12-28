/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// Every conversion error is recorded, with the lowering operation that performed
// a recoverable check. WeakMap lookup does not inspect a thrown value's prototype
// or properties.
const errorScopes = new WeakMap();
export class ValueConversionError extends TypeError {
  constructor(message, scope, options) {
    super(message, options);
    errorScopes.set(this, scope);
  }
}

export function isValueConversionError(error, scope) {
  return scope !== undefined && errorScopes.get(error) === scope;
}

// Forget a conversion error when it leaves the conversion that raised it, so an
// enclosing conversion cannot mistake it for its own. Returns whether it was one.
export function takeValueConversionError(error) {
  return errorScopes.delete(error);
}

export function normalizeDecimal(value, label, { signed }) {
  return String(normalizeIntegerInput(value, label, { signed }));
}

function normalizeIntegerInput(value, label, { signed }, scope) {
  if (typeof value === "bigint") {
    if (!signed && value < 0n) throw new ValueConversionError(`${label} must be non-negative`, scope);
    return value;
  }
  if (typeof value === "number") {
    if (!Number.isSafeInteger(value))
      throw new ValueConversionError(`${label} must be a safe integer or decimal string`, scope);
    if (!signed && value < 0) throw new ValueConversionError(`${label} must be non-negative`, scope);
    return value;
  }
  if (typeof value === "string") {
    const decimal = value.trim();
    const pattern = signed ? /^-?\d+$/ : /^\d+$/;
    if (!pattern.test(decimal))
      throw new ValueConversionError(`${label} must be a decimal string`, scope);
    return decimal;
  }
  throw new ValueConversionError(`${label} must be an integer, BigInt, or decimal string`, scope);
}

export function normalizeBoundedUnsignedDecimal(value, label, max, typeName) {
  const decimal = normalizeDecimal(value, label, { signed: false });
  requireUnsignedBound(BigInt(decimal), label, max, typeName);
  return decimal;
}

export function normalizeBoundedUnsignedBigInt(value, label, max, typeName, scope) {
  const normalized = BigInt(
    normalizeIntegerInput(value, label, { signed: false }, scope),
  );
  return requireUnsignedBound(normalized, label, max, typeName, scope);
}

function requireUnsignedBound(value, label, max, typeName, scope) {
  if (value > max) {
    throw new ValueConversionError(`${label} is out of range for ${typeName}`, scope);
  }
  return value;
}

export function normalizeFloat(value, label) {
  if (typeof value !== "number") {
    throw new ValueConversionError(`${label} must be a number`);
  }
  return value;
}

export function normalizeInteger(value, label, min, max, scope) {
  if (!Number.isInteger(value) || value < min || value > max) {
    throw new ValueConversionError(`${label} must be an integer in ${min}..${max}`, scope);
  }
  return value;
}

const typedArrayPrototype = Object.getPrototypeOf(Uint8Array.prototype);
const typedArrayAccessors = Object.getOwnPropertyDescriptors(typedArrayPrototype);

export function typedArrayBytes(value) {
  // Validate detached and out-of-bounds typed arrays without reading elements.
  typedArrayPrototype.values.call(value);
  return new Uint8Array(
    typedArrayAccessors.buffer.get.call(value),
    typedArrayAccessors.byteOffset.get.call(value),
    typedArrayAccessors.byteLength.get.call(value),
  );
}

export function requireTypedArrayBytes(value, brand, label, captured) {
  if (typedArrayAccessors[Symbol.toStringTag].get.call(value) !== brand)
    throw new ValueConversionError(`${label} must be a ${brand}`);
  const snapshot = captured?.get(value);
  if (snapshot !== undefined) return snapshot;
  try {
    return typedArrayBytes(value);
  } catch (cause) {
    throw new ValueConversionError(
      `${label} must be an in-bounds ${brand} with an attached buffer`, undefined, { cause });
  }
}
