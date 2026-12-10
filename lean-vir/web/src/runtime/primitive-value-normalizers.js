/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// A recoverable check records the lowering operation that performed it.
// WeakMap lookup does not inspect a thrown value's prototype or properties.
const errorScopes = new WeakMap();
export class ValueConversionError extends Error {
  constructor(message, scope) {
    super(message);
    if (scope !== undefined) errorScopes.set(this, scope);
  }
}

export function isValueConversionError(error, scope) {
  return scope !== undefined && errorScopes.get(error) === scope;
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
    throw new Error(`${label} must be a number`);
  }
  return value;
}

export function normalizeInteger(value, label, min, max, scope) {
  if (!Number.isInteger(value) || value < min || value > max) {
    throw new ValueConversionError(`${label} must be an integer in ${min}..${max}`, scope);
  }
  return value;
}

export function requireByteArrayBytes(values) {
  if (!(values instanceof Uint8Array)) {
    throw new Error("byte array values must be a Uint8Array");
  }
  return values;
}
