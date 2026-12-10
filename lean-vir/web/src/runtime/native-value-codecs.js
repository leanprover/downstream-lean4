/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { compileConstructorValueInterface } from "./constructor-value-interface.js";
import { compilePrimitiveValueCodec } from "./primitive-values.js";
import { objectArgumentSupported, objectResultSupported } from "./object-abi.js";
import { normalizeBoundedUnsignedBigInt, ValueConversionError } from "./primitive-value-normalizers.js";

function withOwned(runtime, use) {
  const owned = [];
  try { return use(owned); }
  finally { runtime.releaseOwnedObjects(owned); }
}

// Precondition: immutable admitted compiler facts and a supported selected view.
// Bind those facts to the selected JS representation.
// Plans reuse managed allocation/ownership and construct values directly.
// No intermediate normalized tree or second descriptor interpretation is needed.
export function compileNativeValueCodec(runtime, pair, { representation = "native" } = {}) {
  if (representation !== "native" && representation !== "json-safe-v1" && representation !== "json-safe-v1-decode")
    throw new Error(`unsupported value representation ${representation}`);
  const jsonSafe = representation !== "native";
  const jsonSafeDecoder = representation === "json-safe-v1-decode";
  if (jsonSafe) {
    requireJsonSafeDomain(pair.native, pair.value, "interface", jsonSafeDecoder);
    if (!objectArgumentSupported(pair) || !objectResultSupported(pair))
      throw new Error("interface has unsupported packed conversion for json-safe-v1");
  }
  return compileValueCodec(runtime, pair.native, pair.value, [], jsonSafe);
}

// Internal helper protocol. The generated wire codec handles values directly;
// typed Lean helpers receive/return owned opaque objects through the same bridge.
// Registration validates source/wire types; admission validates these call facts.
export function compileLibraryValueAdapter(runtime, { decode, encode }, wireCodec) {
  runtime.requireLiveRuntime();
  const decodeCache = runtime.callCacheFor(decode);
  const encodeCache = runtime.callCacheFor(encode);
  // Precondition: helper protocols and wire facts have been admitted.

  return Object.freeze({
    lower(value, label, scratch) {
      runtime.requireLiveRuntime();
      return withOwned(runtime, owned => {
        owned.push(wireCodec.lower(value, label, scratch));
        return runtime.callResolvedObjects(decode, decodeCache, owned, result => {
          const tag = runtime.exports.vir_obj_tag(result);
          if (tag !== 0 && tag !== 1)
            throw new Error(`${label}: adapter returned an invalid Except constructor`);
          const payload = runtime.ownedObjectField(result, 0, label);
          if (tag === 1) return payload; // Acquired ref survives outer Except cleanup.
          try { throw new ValueConversionError(`${label}: ${runtime.readObjectString(payload)}`, scratch?.mismatchScope); }
          finally { runtime.exports.vir_obj_dec(payload); }
        });
      });
    },
    lift(obj, label) {
      runtime.requireLiveRuntime();
      return withOwned(runtime, owned => {
        // The enclosing converter owns obj. Give the consuming helper its own ref.
        runtime.exports.vir_obj_inc(obj);
        owned.push(obj);
        return runtime.callResolvedObjects(encode, encodeCache, owned,
          result => wireCodec.lift(result, label));
      });
    },
  });
}

// Private construction operation over already lowered, owned fields. The
// package's typed pure helper computes runtime-only fields; no JS graph rebuild.
export function compileLibraryConstructor(runtime, entry) {
  runtime.requireLiveRuntime();
  const cache = runtime.callCacheFor(entry);
  return (owned, label) => {
    runtime.requireLiveRuntime();
    if (owned.length !== entry.args.length)
      throw new Error(`${label}: constructor operation argument count disagrees`);
    return runtime.callResolvedObjects(entry, cache, owned, result => {
      runtime.exports.vir_obj_inc(result);
      return result; // Retained result survives the call's result cleanup.
    });
  };
}

function constructorOperation(runtime, ctor) {
  if (ctor.operation === undefined) return undefined;
  runtime.nativeConstructorOperations ??= new WeakMap();
  let operation = runtime.nativeConstructorOperations.get(ctor);
  if (operation === undefined) {
    const entry = runtime.interfaceManifest?.codecOperations?.find(entry => entry.nameKey === ctor.operation);
    if (entry === undefined) throw new Error(`${ctor.name} requires its constructor operation`);
    operation = compileLibraryConstructor(runtime, entry);
    runtime.nativeConstructorOperations.set(ctor, operation);
  }
  return operation;
}

// The compiler checks the shallow Json, JsonNumber, and Prod layouts.
// Object-map payloads go through typed Lean operations, which own TreeMap.Raw.
function compileJsonCodec(runtime, operations) {
  const { exports } = runtime;
  const entry = role => runtime.interfaceManifest.codecOperations.find(
    entry => entry.nameKey === operations[role]);
  const makeObject = compileLibraryConstructor(runtime, entry("object"));
  const inspectObject = entry("entries"), objectCache = runtime.callCacheFor(inspectObject);
  const tags = { null: 0, bool: 1, num: 2, str: 3, arr: 4, obj: 5 };

  function inspect(entry, cache, obj, read) {
    runtime.requireLiveRuntime();
    return withOwned(runtime, owned => {
      exports.vir_obj_inc(obj);
      owned.push(obj);
      return runtime.callResolvedObjects(entry, cache, owned, read);
    });
  }

  function lowerString(value, label, scratch) {
    if (/[\uD800-\uDFFF]/u.test(value))
      throw new ValueConversionError(`${label} contains an unpaired UTF-16 surrogate`, scratch?.mismatchScope);
    return runtime.makeObjectString(value, label, scratch);
  }

  function lower(value, label, scratch, active) {
    const mismatch = message => new ValueConversionError(`${label} ${message}`, scratch?.mismatchScope);
    if (value === null) return runtime.makeObjectScalar(tags.null, label);
    switch (typeof value) {
      case "boolean":
        return scratch.create(tags.bool, {
          objectFields: [], usizeFields: [], scalarBytes: Uint8Array.of(Number(value)),
        }, label);
      case "number": {
        if (!Number.isFinite(value)) throw mismatch("must be a finite JSON number");
        const [mantissa, exponent] = jsonNumberParts(value);
        return withOwned(runtime, payload => {
          payload.push(withOwned(runtime, fields => {
            fields.push(runtime.makeObjectDecimal("vir_obj_int", mantissa, label, scratch));
            fields.push(runtime.makeObjectScalar(exponent, label));
            return scratch.createObjects(0, fields, label);
          }));
          return scratch.createObjects(tags.num, payload, label);
        });
      }
      case "string":
        return withOwned(runtime, owned => {
          owned.push(lowerString(value, label, scratch));
          return scratch.createObjects(tags.str, owned, label);
        });
      case "object":
        break;
      default:
        throw mismatch("must be a JSON value");
    }

    if (active.has(value)) throw mismatch("contains a cyclic JSON value");
    active.add(value);
    try {
      return withOwned(runtime, payload => {
        if (Array.isArray(value)) {
          payload.push(withOwned(runtime, elements => {
            const length = value.length;
            for (let i = 0; i < length; i++) {
              const childLabel = `${label}[${i}]`;
              if (!Object.hasOwn(value, i))
                throw new ValueConversionError(`${childLabel} must be a JSON value`, scratch?.mismatchScope);
              elements.push(lower(value[i], childLabel, scratch, active));
            }
            return runtime.makeObjectArrayFromOwnedElements(elements, label);
          }));
          return scratch.createObjects(tags.arr, payload, label);
        }
        const proto = Object.getPrototypeOf(value);
        if (proto !== Object.prototype && proto !== null) throw mismatch("must be a plain JSON object");
        payload.push(withOwned(runtime, entries => {
          for (const key of Object.keys(value)) {
            const childLabel = `${label}.${key}`;
            entries.push(withOwned(runtime, fields => {
              fields.push(lowerString(key, childLabel, scratch));
              fields.push(lower(value[key], childLabel, scratch, active));
              return scratch.createObjects(0, fields, childLabel);
            }));
          }
          return runtime.makeObjectArrayFromOwnedElements(entries, label);
        }));
        return makeObject(payload, label);
      });
    } finally { active.delete(value); }
  }

  function visitArray(obj, label, visit) {
    const size = exports.vir_obj_array_size(obj);
    for (let i = 0; i < size; i++) {
      const childLabel = `${label}[${i}]`;
      const child = exports.vir_obj_array_get(obj, i);
      if (child === 0) throw new Error(`${childLabel} is unavailable`);
      try { visit(child, childLabel, i); }
      finally { exports.vir_obj_dec(child); }
    }
  }

  function lift(obj, label) {
    if (exports.vir_obj_is_scalar(obj)) {
      if (exports.vir_obj_scalar_value(obj) === tags.null) return null;
      throw new Error(`${label} has an invalid immediate JSON constructor`);
    }
    switch (exports.vir_obj_tag(obj)) {
      case tags.bool: {
        const ptr = exports.vir_obj_ctor_scalar_data(obj, 0) >>> 0;
        if (ptr === 0) throw new Error(`${label} has no Boolean field`);
        const value = new DataView(exports.memory.buffer).getUint8(ptr);
        if (value > 1) throw new Error(`${label} has an invalid Boolean field`);
        return value === 1;
      }
      case tags.num:
        return runtime.withOwnedObjectField(obj, 0, label, num =>
          runtime.withOwnedObjectFields(num, [0, 1], label, ([mantissa, exponent]) => {
            const value = Number(`${runtime.readObjectDecimal(mantissa, "vir_obj_int_decimal")}e-${runtime.readObjectNat(exponent)}`);
            if (!Number.isFinite(value)) throw new Error(`${label} is outside the finite JSON number range`);
            return value;
          }));
      case tags.str:
        return runtime.withOwnedObjectField(obj, 0, label, field => runtime.readObjectString(field));
      case tags.arr:
        return runtime.withOwnedObjectField(obj, 0, label, array => {
          const values = [];
          visitArray(array, label, (child, path, i) => own(values, i, lift(child, path)));
          return values;
        });
      case tags.obj:
        return inspect(inspectObject, objectCache, obj, array => {
          const value = {};
          visitArray(array, label, (pair, path) => {
            runtime.withOwnedObjectFields(pair, [0, 1], path, ([key, child]) => {
              const name = runtime.readObjectString(key);
              own(value, name, lift(child, `${label}.${name}`));
            });
          });
          return value;
        });
      default:
        throw new Error(`${label} has an invalid JSON constructor`);
    }
  }

  return { lower: (value, label, scratch) => lower(value, label, scratch, new Set()), lift };
}

function jsonNumberParts(value) {
  const text = String(value);
  if (Number.isSafeInteger(value)) return [text, 0];
  const [digits, power = "0"] = text.split("e");
  const [integer, fractional = ""] = digits.split(".");
  const exponent = fractional.length - Number(power);
  const mantissa = BigInt(integer + fractional).toString();
  return [mantissa + "0".repeat(Math.max(0, -exponent)), Math.max(0, exponent)];
}

// This checks profile eligibility, not descriptor grammar (already admitted).
// Reject the complete domain before binding, rather than only visited values.
function requireJsonSafeDomain(native, view, label, jsonSafeDecoder) {
  function valueDomain(value, path) {
    if ((!jsonSafeDecoder && value.tag === "jsReference") ||
        ["leanReference", "function", "expr"].includes(value.tag))
      throw new Error(`${path}: ${value.tag} is unsupported by json-safe-v1`);
    if (value.element) valueDomain(value.element, `${path}[]`);
    if (value.wire) valueDomain(value.wire, `${path}.wire`);
    for (const entry of value.fields ?? []) valueDomain(entry.value, `${path}.${entry.key}`);
    for (const entry of value.cases ?? []) {
      if (typeof entry === "string") continue;
      if (entry.value) valueDomain(entry.value, `${path}.${entry.kind}.value`);
      for (const field of entry.fields ?? []) valueDomain(field.value, `${path}.${entry.kind}.${field.key}`);
    }
  }
  function nativeDomain(type, path) {
    if (type.ref !== undefined) return;
    if (jsonSafeDecoder && type.type.tag === "resource" && type.metadata.jsKind === "any" &&
        ["Lean.Vir.Js.Any", "Lean.Vir.Js.Lazy"].includes(type.metadata.declaration)) return;
    if (["float", "resource"].includes(type.type.tag))
      throw new Error(`${path}: ${type.type.tag} is unsupported by json-safe-v1`);
    if (type.metadata?.arrayElement) nativeDomain(type.metadata.arrayElement, `${path}[]`);
    if (type.metadata?.adapter) nativeDomain(type.metadata.adapter.wire, `${path}.wire`);
    for (const ctor of type.metadata?.constructors ?? [])
      for (const field of ctor.fields) nativeDomain(field.type, `${path}.${ctor.name}.${field.name}`);
  }
  valueDomain(view, label);
  nativeDomain(native, label);
}

function compileValueCodec(runtime, native, view, bindings = [], jsonSafe = false) {
  if ("ref" in native) {
    return bindings[native.ref];
  }
  const primitive = compilePrimitiveValueCodec(runtime, native, view, { jsonSafe });
  if (primitive !== null) return primitive;
  const type = native.type;
  const codec = {};
  const compile = (type, value, scope = bindings) =>
    compileValueCodec(runtime, type, value, scope, jsonSafe);
  switch (type.tag) {
    case "leanObject": {
      if (view.tag === "adapted") {
        const adapter = native.metadata.adapter;
        const entries = runtime.interfaceManifest?.codecOperations ?? [];
        const decode = entries.find(entry => entry.nameKey === adapter.decode);
        const encode = entries.find(entry => entry.nameKey === adapter.encode);
        if (decode === undefined || encode === undefined)
          throw new Error("library adapter requires its decode/encode operations");
        const wire = compile(adapter.wire, view.wire, []);
        return compileLibraryValueAdapter(runtime, { decode, encode }, wire);
      }
      if (view.tag === "expr") {
        codec.lower = (value, label) => runtime.makeObjectExpr(value, label);
        codec.lift = (obj, label) => runtime.liftObjectExpr(obj, label);
        break;
      }
      if (view.tag === "json") return compileJsonCodec(runtime, native.metadata.jsonOperations);
      if (view.tag === "function") {
        const callType = Object.freeze({ native, value: view });
        codec.lower = (_value, label) => { throw new Error(`${label} cannot be a JavaScript function at this boundary`); };
        codec.lift = (obj, label) => runtime.liftObjectFunction(callType, obj, label);
        break;
      }
      if (view.tag === "sequence" && view.chain === undefined) {
        const elementType = native.metadata.arrayElement;
        const element = compile(elementType, view.element);
        codec.lower = (value, label, scratch) => {
          requireArray(value, label, scratch?.mismatchScope);
          const objects = [];
          try {
            for (let i = 0; i < value.length; i++) objects.push(element.lower(value[i], `${label}[${i}]`, scratch));
            return runtime.makeObjectArrayFromOwnedElements(objects, label);
          } finally { runtime.releaseOwnedObjects(objects); }
        };
        codec.lift = (obj, label) => {
          const values = [], size = runtime.exports.vir_obj_array_size(obj);
          for (let i = 0; i < size; i++) {
            const child = runtime.exports.vir_obj_array_get(obj, i);
            if (child === 0) throw new Error(`${label}[${i}] is unavailable`);
            try { own(values, i, element.lift(child, `${label}[${i}]`)); }
            finally { runtime.exports.vir_obj_dec(child); }
          }
          return values;
        };
        break;
      }
      const constructors = native.metadata.constructors;
      const scope = [codec, ...bindings];
      if (view.tag === "sequence") {
        Object.assign(codec, compileChain(runtime, constructors, view, scope, compile));
      } else if (view.tag === "variant") {
        const shape = compileConstructorValueInterface(view);
        const identity = constructors.length === 1 && constructors[0].representation === "identity";
        const plans = constructors.map((ctor, index) => {
          const entry = view.cases[index];
          const mappings = entry.payload === "none" ? [] : entry.payload === "value"
            ? [{ path: [0], value: entry.value }] : entry.fields;
          return constructorKernel(runtime, ctor, mappings, scope, compile,
            entry.payload === "value" ? () => value => value : key => value => value[key],
            entry.payload === "value", shape.cases[index].wrap);
        });
        codec.lower = (value, label, scratch) => {
          const mismatchScope = scratch?.mismatchScope;
          const index = shape.select(value, label, mismatchScope);
          const payload = shape.cases[index].read(value, label, mismatchScope);
          return plans[index].lower(index, payload, label, scratch);
        };
        codec.lift = (obj, label) => {
          const index = identity ? 0 : runtime.exports.vir_obj_tag(obj);
          if (!Number.isInteger(index) || index < 0 || index >= plans.length)
            throw new Error(`${label} constructor is out of range`);
          return plans[index].lift(obj, label);
        };
        if (identity) preservePackedOperations(codec, plans[0], (value, label, mismatchScope) => {
          shape.select(value, label, mismatchScope);
          return shape.cases[0].read(value, label, mismatchScope);
        });
      } else if (view.tag === "record") {
        const fieldKeys = view.fields.map(field => field.key);
        const keys = new Set(fieldKeys);
        const ctor = constructorKernel(runtime, constructors[0], view.fields, scope, compile,
          key => value => value[key], false, value => value);
        codec.lower = (value, label, scratch) => {
          requireRecord(value, keys, label, scratch?.mismatchScope);
          return ctor.lower(0, value, label, scratch);
        };
        codec.lift = (obj, label) => ctor.lift(obj, label);
        preservePackedOperations(codec, ctor, (value, label, mismatchScope) => {
          requireRecord(value, keys, label, mismatchScope);
          return value;
        });
      } else throw new Error(`unsupported constructor view ${view.tag}`);
      break;
    }
    default: throw new Error(`unsupported native type ${type.tag}`);
  }
  return Object.freeze(codec);
}

function constructorKernel(runtime, ctor, mappings, scope, compile, reader, single, build) {
  const groups = new Map();
  for (const mapping of mappings) {
    const index = mapping.path[0];
    let group = groups.get(index);
    if (group === undefined) { group = []; groups.set(index, group); }
    group.push(mapping);
  }
  const fields = ctor.fields.map((field, index) => {
    const group = groups.get(index);
    if (group.length === 1 && group[0].path.length === 1) {
      const mapping = group[0];
      return { field, codec: checkedFieldCodec(compile(field.type, mapping.value, scope), mapping.check),
        read: reader(mapping.key), key: mapping.key, keys: [mapping.key], nested: false };
    }
    const nested = group.map(mapping => ({ ...mapping, path: mapping.path.slice(1) }));
    return { field, codec: compile(field.type, { tag: "record", fields: nested }, scope),
      read: value => Object.fromEntries(group.map(mapping => [mapping.key, reader(mapping.key)(value)])),
      keys: group.map(mapping => mapping.key), nested: true };
  });
  // Prepare writable own fields once; __proto__ never invokes an inherited setter.
  const outputTemplate = single ? null
    : Object.freeze(Object.fromEntries(mappings.map(entry => [entry.key, undefined])));
  function append(output, entry, value) {
    if (entry.nested) for (const key of entry.keys) output[key] = value[key];
    else output[entry.key] = value;
  }
  if (ctor.representation === "immediate") return {
    lower: (index, _value, label) => runtime.makeObjectScalar(index, label),
    lift: () => build(undefined),
  };
  if (ctor.representation === "identity") {
    const entry = fields[0];
    function rebuild(value) {
      if (single) return build(value);
      const output = { ...outputTemplate }; append(output, entry, value); return build(output);
    }
    const result = {
      lower: (_index, value, label, scratch) => entry.codec.lower(entry.read(value), label, scratch),
      lift: (obj, label) => rebuild(entry.codec.lift(obj, label)),
    };
    if (entry.codec.scalar) result.scalar = {
      write: (bytes, offset, size, value, label, mismatchScope) =>
        entry.codec.scalar.write(bytes, offset, size, entry.read(value), label, mismatchScope),
      read: (bytes, offset, size, label) => rebuild(entry.codec.scalar.read(bytes, offset, size, label)),
    };
    if (entry.codec.usize) result.usize = {
      write: (value, label, mismatchScope) => entry.codec.usize.write(entry.read(value), label, mismatchScope),
      read: value => rebuild(entry.codec.usize.read(value)),
    };
    return result;
  }
  const storage = ctor.storage, objectOnly = storage.usizeFieldCount === 0 && storage.scalarByteSize === 0;
  // Admission requires the operation; binding reuses its consuming call plan.
  // Weak keys are this runtime's descriptors, not global type names.
  const construct = constructorOperation(runtime, ctor);
  const lowerConstructed = construct === undefined ? undefined : (_index, value, label, scratch) => {
    const owned = [];
    try {
      // Helpers take logical arguments in source order, each boxed by its codec.
      // Physical storage (including computed fields) belongs to the helper.
      for (const entry of fields)
        owned.push(entry.codec.lower(entry.read(value), `${label}.${entry.field.name}`, scratch));
      return construct(owned, label);
    } finally { runtime.releaseOwnedObjects(owned); }
  };
  // Physical slots are admitted facts. Bind the common small object layouts
  // once instead of branching on every field's location at every value.
  const objectFields = objectOnly ? [...fields].sort((a, b) => a.field.location.index - b.field.location.index) : null;
  const lowerObjectField = (entry, value, label, scratch) => entry.codec.lower(
    entry.read(value), `${label}.${entry.field.name}`, scratch);
  let lowerObjects;
  if (objectOnly && objectFields.length === storage.objectFieldCount) {
    if (objectFields.length === 1) {
      const first = objectFields[0];
      lowerObjects = (index, value, label, scratch) => {
        const objects = [0];
        try {
          objects[0] = lowerObjectField(first, value, label, scratch);
          return scratch.createObjects(index, objects, label);
        } finally { runtime.releaseOwnedObjects(objects); }
      };
    } else if (objectFields.length === 2) {
      const [first, second] = objectFields;
      lowerObjects = (index, value, label, scratch) => {
        const objects = [0, 0];
        try {
          objects[0] = lowerObjectField(first, value, label, scratch);
          objects[1] = lowerObjectField(second, value, label, scratch);
          return scratch.createObjects(index, objects, label);
        } finally { runtime.releaseOwnedObjects(objects); }
      };
    }
  }
  function liftField({ field, codec }, obj, label) {
    const at = field.location;
    if (at.tag === "object") {
      const child = runtime.ownedObjectField(obj, at.index, label);
      try { return codec.lift(child, label); }
      finally { runtime.exports.vir_obj_dec(child); }
    }
    const ptr = runtime.exports.vir_obj_ctor_scalar_data(obj, at.tag === "usize" ? 0 : storage.usizeFieldCount) >>> 0;
    if (ptr === 0) throw new Error(`${label} scalar field is unavailable`);
    if (at.tag === "usize") return codec.usize.read(new DataView(runtime.exports.memory.buffer, ptr, storage.usizeFieldCount * 4).getUint32(at.index * 4, true));
    return codec.scalar.read(new DataView(runtime.exports.memory.buffer, ptr, storage.scalarByteSize), at.offset, at.size, label);
  }
  let liftObjects;
  if (lowerObjects !== undefined) {
    // These readers contain the bound codec and physical slot, with no location
    // interpretation in the hot path. Each acquired child is still released.
    const readers = fields.map(entry => {
      const { field, codec } = entry;
      const index = field.location.index, name = field.name;
      return { ...entry, lift(obj, label) {
        const fieldLabel = `${label}.${name}`;
        const child = runtime.ownedObjectField(obj, index, fieldLabel);
        try { return codec.lift(child, fieldLabel); }
        finally { runtime.exports.vir_obj_dec(child); }
      } };
    });
    if (single) {
      const first = readers[0];
      liftObjects = (obj, label) => build(first.lift(obj, label));
    } else if (readers.length === 1) {
      const first = readers[0];
      liftObjects = (obj, label) => {
        const output = { ...outputTemplate };
        append(output, first, first.lift(obj, label)); return build(output);
      };
    } else {
      const [first, second] = readers;
      liftObjects = (obj, label) => {
        const output = { ...outputTemplate };
        append(output, first, first.lift(obj, label));
        append(output, second, second.lift(obj, label)); return build(output);
      };
    }
  }
  return {
    lower: lowerConstructed ?? lowerObjects ?? ((index, value, label, scratch) => {
      const objects = Array(storage.objectFieldCount).fill(0);
      const usize = objectOnly ? null : Array(storage.usizeFieldCount).fill(0n);
      const bytes = objectOnly ? null : new Uint8Array(storage.scalarByteSize);
      const scalars = objectOnly ? null : new DataView(bytes.buffer);
      const mismatchScope = scratch?.mismatchScope;
      try {
        for (const entry of fields) {
          const at = entry.field.location, child = entry.read(value);
          const fieldLabel = `${label}.${entry.field.name}`;
          if (at.tag === "object") objects[at.index] = entry.codec.lower(child, fieldLabel, scratch);
          else if (at.tag === "usize") usize[at.index] = entry.codec.usize.write(child, fieldLabel, mismatchScope);
          else entry.codec.scalar.write(scalars, at.offset, at.size, child, fieldLabel, mismatchScope);
        }
        return objectOnly ? scratch.createObjects(index, objects, label)
          : scratch.create(index, { objectFields: objects, usizeFields: usize, scalarBytes: bytes }, label);
      } finally { runtime.releaseOwnedObjects(objects); }
    }),
    lift: liftObjects ?? (single ? (obj, label) => build(liftField(fields[0], obj, label))
      : (obj, label) => {
          const output = { ...outputTemplate };
          for (const entry of fields)
            append(output, entry, liftField(entry, obj, `${label}.${entry.field.name}`));
          return build(output);
        }),
  };
}

function preservePackedOperations(target, source, read) {
  if (source.scalar) target.scalar = {
    write: (bytes, offset, size, value, label, scope) =>
      source.scalar.write(bytes, offset, size, read(value, label, scope), label, scope),
    read: source.scalar.read,
  };
  if (source.usize) target.usize = {
    write: (value, label, scope) => source.usize.write(read(value, label, scope), label, scope),
    read: source.usize.read,
  };
}

function checkedFieldCodec(codec, check) {
  if (check === undefined) return codec;
  const max = check.tag === "natLt" ? BigInt(check.bound) - 1n : null;
  function validate(value, label, scope) {
    if (check.tag === "unicodeScalar") {
      if (!Number.isInteger(value) || value < 0 || value >= 0x110000 || (value >= 0xd800 && value <= 0xdfff))
        throw new ValueConversionError(`${label} must be a Unicode scalar value`, scope);
    } else normalizeBoundedUnsignedBigInt(value, label, max, `Fin ${check.bound}`, scope);
    return value;
  }
  const result = {
    lower: (value, label, scratch) => codec.lower(validate(value, label, scratch?.mismatchScope), label, scratch),
    lift: (obj, label) => validate(codec.lift(obj, label), label),
  };
  if (codec.scalar) result.scalar = {
    write: (bytes, offset, size, value, label, scope) =>
      codec.scalar.write(bytes, offset, size, validate(value, label, scope), label, scope),
    read: (bytes, offset, size, label) => validate(codec.scalar.read(bytes, offset, size, label), label),
  };
  return Object.freeze(result);
}

function compileChain(runtime, constructors, view, scope, compile) {
  const { nil, cons, head, tail } = view.chain;
  const cell = constructors[cons];
  const construct = constructorOperation(runtime, cell);
  const element = compile(cell.fields[head].type, view.element, scope);
  const headIndex = cell.fields[head].location.index, tailIndex = cell.fields[tail].location.index;
  return {
    lower(value, label, scratch) {
      requireArray(value, label, scratch?.mismatchScope);
      let cursor = runtime.makeObjectScalar(nil, label);
      try {
        for (let i = value.length - 1; i >= 0; i--) {
          const objects = [0, 0];
          try {
            objects[construct === undefined ? headIndex : head] = element.lower(value[i], `${label}[${i}]`, scratch);
            objects[construct === undefined ? tailIndex : tail] = cursor; cursor = 0;
            cursor = construct === undefined ? scratch.createObjects(cons, objects, label) : construct(objects, label);
          } finally { runtime.releaseOwnedObjects(objects); }
        }
        const result = cursor; cursor = 0; return result;
      } finally { if (cursor !== 0) runtime.exports.vir_obj_dec(cursor); }
    },
    lift: (obj, label) => runtime.liftObjectConstructorList(obj, label,
      (child, index) => element.lift(child, `${label}[${index}]`),
      { nilTag: nil, consTag: cons, headIndex, tailIndex }),
  };
}

function requireArray(value, label, scope) {
  if (!Array.isArray(value)) throw new ValueConversionError(`${label} must be an array`, scope);
}
function requireRecord(value, keys, label, scope) {
  if (value === null || typeof value !== "object" || Array.isArray(value))
    throw new ValueConversionError(`${label} must be a record`, scope);
  for (const key of Object.keys(value))
    if (!keys.has(key)) throw new ValueConversionError(`${label}.${key} is unexpected`, scope);
  for (const key of keys)
    if (!Object.hasOwn(value, key)) throw new ValueConversionError(`${label}.${key} is missing`, scope);
}
function own(target, key, value) {
  Object.defineProperty(target, key, { value, writable: true, enumerable: true, configurable: true });
}
