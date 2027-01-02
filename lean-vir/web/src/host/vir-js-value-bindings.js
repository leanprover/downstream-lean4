/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

// Shared by the passive providers. Each binding evaluates the member on the
// actual receiver, so native accessors and exceptions keep their behavior.
export function propertyGetters(prefix, members) {
  return Object.fromEntries(Object.entries(members).map(([target, property]) =>
    [`${prefix}.${target}`, receiver => receiver[property]]));
}

export function propertySetters(prefix, members) {
  return Object.fromEntries(Object.entries(members).map(([target, property]) =>
    [`${prefix}.${target}`, (receiver, value) => { receiver[property] = value; }]));
}

// Each wrapper always passes exactly the declared arguments, including any
// omitted values as undefined. Forward even the return from a native void method.
const forwardMethod = {
  0: method => receiver => receiver[method](),
  1: method => (receiver, a) => receiver[method](a),
  2: method => (receiver, a, b) => receiver[method](a, b),
  3: method => (receiver, a, b, c) => receiver[method](a, b, c),
  4: method => (receiver, a, b, c, d) => receiver[method](a, b, c, d),
  5: method => (receiver, a, b, c, d, e) => receiver[method](a, b, c, d, e),
  6: method => (receiver, a, b, c, d, e, f) => receiver[method](a, b, c, d, e, f),
  7: method => (receiver, a, b, c, d, e, f, g) => receiver[method](a, b, c, d, e, f, g),
  8: method => (receiver, a, b, c, d, e, f, g, h) => receiver[method](a, b, c, d, e, f, g, h),
  9: method => (receiver, a, b, c, d, e, f, g, h, i) => receiver[method](a, b, c, d, e, f, g, h, i),
};

export function methodBindings(prefix, members) {
  // Use [arity, method] when the binding target has a different name.
  return Object.fromEntries(Object.entries(members).map(([target, spec]) => {
    const [arity, method] = Array.isArray(spec) ? spec : [spec, target];
    return [`${prefix}.${target}`, forwardMethod[arity](method)];
  }));
}

export function identityBindings(prefix, names) {
  return Object.fromEntries(names.map(name => [`${prefix}.${name}`, value => value]));
}

const JS_VALUE_BINDINGS = Object.freeze({
  "js.string": value => jsStringValue(value),
  "js.string.literal": jsStringValue,
  "js.string.value": jsStringPayload,
  "js.nat": jsNatValue,
  "js.nat.value": jsNatPayload,
  "js.bool": jsBoolValue,
  "js.bool.value": jsBoolPayload,
  "js.float": jsFloatValue,
  "js.float.value": jsFloatPayload,
  "js.string.owned": jsStringValue,
  ...propertyGetters("js.string", { length: "length" }),
  ...methodBindings("js.string", {
    concat: 1, slice: 2, includes: 1, startsWith: 1, endsWith: 1,
    trim: 0, toLowerCase: 0, toUpperCase: 0,
    indexOf: 1, lastIndexOf: 1, split: 1, replace: 2, replaceAll: 2,
  }),
  "js.encodeURIComponent": value => encodeURIComponent(value),
  "js.decodeURIComponent": value => decodeURIComponent(value),
  "js.error.isError": isError,
  "js.error.create": message => new Error(message),
  "js.error.nameOf": errorNameOf,
  "js.error.messageOf": errorMessageOf,
  ...methodBindings("js.number", { toString: 1 }),
  ...methodBindings("js.nat", { toString: 1 }),
  "js.string.equal": (left, right) => left === right,
  "js.string.interpolate": (prefix, value) => `${prefix}${value}`,
  "js.nat.add": (left, right) => left + right,
  "js.nat.mul": (left, right) => left * right,
  "js.nat.equal": (left, right) => left === right,
  "js.nat.lt": (left, right) => left < right,
  "js.nat.le": (left, right) => left <= right,
  "js.number.add": (left, right) => left + right,
  "js.number.sub": (left, right) => left - right,
  "js.number.mul": (left, right) => left * right,
  "js.number.div": (left, right) => left / right,
  "js.number.rem": (left, right) => left % right,
  "js.number.neg": (value) => -value,
  "js.number.equal": (left, right) => left === right,
  "js.number.lt": (left, right) => left < right,
  "js.number.le": (left, right) => left <= right,
  "js.number.isNaN": (value) => Number.isNaN(value),
  "js.number.isFinite": (value) => Number.isFinite(value),
  "js.number.isInteger": (value) => Number.isInteger(value),
  "js.boolean.not": (value) => !value,
  "js.boolean.equal": (left, right) => left === right,
  "js.string.isString": (value) => typeof value === "string",
  "js.number.isNumber": (value) => typeof value === "number",
  "js.boolean.isBoolean": (value) => typeof value === "boolean",
  "js.function.isFunction": (value) => typeof value === "function",
  "js.number.fromAny": (value) => {
    if (typeof value !== "number") throw new TypeError("js.number.fromAny expects a primitive JavaScript number");
    return value;
  },
  "js.boolean.fromAny": (value) => {
    if (typeof value !== "boolean") throw new TypeError("js.boolean.fromAny expects a primitive JavaScript boolean");
    return value;
  },
  "js.string.fromAny": (value) => {
    if (typeof value !== "string") {
      throw new TypeError("js.string.fromAny expects a primitive JavaScript string");
    }
    return value;
  },
  "js.undefined": () => undefined,
  "js.undefinedOr.isUndefined": (value) => value === undefined,
  "js.undefinedOr.value": (value) => {
    if (value === undefined) {
      throw new TypeError("js.undefinedOr.value expects a defined value");
    }
    return value;
  },
  "js.nullable.null": () => null,
});

const nativeIsError = typeof Error.isError === "function" ? Error.isError : null;

// Error.isError checks the native Error brand across realms. Engines without it
// fall back to Object.prototype.toString, which Symbol.toStringTag can spoof.
// A DOMException is an Error with its own tag.
function isError(value) {
  if (nativeIsError !== null) return nativeIsError(value);
  if (value === null || (typeof value !== "object" && typeof value !== "function")) return false;
  try {
    const tag = Object.prototype.toString.call(value);
    return tag === "[object Error]" || tag === "[object DOMException]";
  } catch {
    return false;
  }
}

// Reading a thrown value's fields must not throw again: a missing, non-string or
// throwing `name` gives null.
function errorNameOf(value) {
  if (value === null || value === undefined) return null;
  try {
    const name = value.name;
    return typeof name === "string" ? name : null;
  } catch {
    return null;
  }
}

// A string `message` when there is one, otherwise String(value), as a template
// literal would show it. Values that String rejects fall back to their tag.
function errorMessageOf(value) {
  if (value !== null && (typeof value === "object" || typeof value === "function")) {
    try {
      const message = value.message;
      if (typeof message === "string") return message;
    } catch {
      // Fall through to the string form.
    }
  }
  try {
    return String(value);
  } catch {
    try {
      return Object.prototype.toString.call(value);
    } catch {
      return "[object Object]";
    }
  }
}

export function createJsValueHostBindings() {
  return { ...JS_VALUE_BINDINGS };
}

function jsStringValue(value) {
  if (typeof value !== "string") {
    throw new Error("js.string expects a string");
  }
  return value;
}

function jsStringPayload(value) {
  if (typeof value !== "string") {
    throw new Error("js.string.value expects a JS string");
  }
  return value;
}

function jsNatValue(value) {
  if (
    typeof value !== "string" &&
    typeof value !== "number" &&
    typeof value !== "bigint"
  ) {
    throw new Error("js.nat expects a natural number");
  }
  const text = String(value);
  if (!/^(0|[1-9][0-9]*)$/.test(text)) {
    throw new Error("js.nat expects a natural number");
  }
  return BigInt(text);
}

function jsNatPayload(value) {
  if (typeof value !== "bigint" || value < 0n) {
    throw new Error("js.nat.value expects a JS natural number");
  }
  return value;
}

function jsBoolValue(value) {
  if (typeof value !== "boolean") {
    throw new Error("js.bool expects a boolean");
  }
  return value;
}

function jsBoolPayload(value) {
  if (typeof value !== "boolean") {
    throw new Error("js.bool.value expects a JS boolean");
  }
  return value;
}

function jsFloatValue(value) {
  if (typeof value !== "number") {
    throw new Error("js.float expects a number");
  }
  return value;
}

function jsFloatPayload(value) {
  if (typeof value !== "number") {
    throw new Error("js.float.value expects a JS number");
  }
  return value;
}
