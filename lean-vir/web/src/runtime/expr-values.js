/*
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
*/

import { ConstructorScratch } from "./constructor-scratch.js";
import {
  normalizeBoundedUnsignedDecimal,
  normalizeDecimal,
  ValueConversionError,
} from "./primitive-value-normalizers.js";
import { requireString } from "./object-core.js";

// The pinned kernel stores index + 1 in a 20-bit loose-bound-variable range.
const MAX_EXPR_BVAR_INDEX = 1048574n;

export const exprValueMethods = {
  // `construct` gives 0 only for a name that the pinned Lean grammar rejects.
  withObjectName(name, label, construct) {
    return this.withWasmString(encodeObjectName(name, label), label, (namePtr, nameLen) => {
      const obj = construct(namePtr, nameLen);
      if (obj === 0) {
        throw new ValueConversionError(
          `${label} is not a dotted Lean name; use an array of components for other names`,
        );
      }
      return obj;
    });
  },

  makeObjectStringConstructor(
    constructorName,
    value,
    stringLabel,
    objectLabel,
  ) {
    return this.withWasmString(
      requireString(value, stringLabel),
      stringLabel,
      (inputPtr, inputLen) => {
        const obj = this.exports[constructorName](inputPtr, inputLen);
        if (obj === 0) {
          throw new Error(
            `${objectLabel} could not be lowered to a Lean object`,
          );
        }
        return obj;
      },
    );
  },

  // Lower iteratively, memoized on JS object identity: a shared subterm
  // becomes one shared Lean object, and depth is not bounded by the JS stack.
  makeObjectExpr(value, label) {
    const built = new Map();
    const visiting = new Set();
    const stack = [value];
    try {
      while (stack.length !== 0) {
        const node = stack[stack.length - 1];
        if (built.has(node)) {
          stack.pop();
          continue;
        }
        const pending = exprChildren(node, label).filter((child) => !built.has(child));
        if (pending.length !== 0) {
          if (visiting.has(node)) {
            throw new ValueConversionError(`${label} contains a cyclic Lean.Expr value`);
          }
          visiting.add(node);
          for (let index = pending.length - 1; index >= 0; index--) stack.push(pending[index]);
          continue;
        }
        stack.pop();
        visiting.delete(node);
        built.set(node, this.makeObjectExprNode(node, label, (child) => {
          const obj = built.get(child);
          if (obj === undefined) {
            throw new ValueConversionError(`${label} changed while it was read`);
          }
          this.exports.vir_obj_inc(obj);
          return obj;
        }));
      }
      const result = built.get(value);
      this.exports.vir_obj_inc(result);
      return result;
    } finally {
      this.releaseOwnedObjects([...built.values()]);
    }
  },

  // `take` returns a fresh reference to an already lowered child. Every
  // reference taken here is either consumed by a constructor or released.
  makeObjectExprNode(expr, label, take) {
    const construct = (children, call) => {
      const objects = [];
      try {
        for (const child of children) objects.push(take(child));
        const obj = call(objects);
        if (obj !== 0) objects.length = 0;
        return obj;
      } finally {
        this.releaseOwnedObjects(objects);
      }
    };
    const kind = requireKind(expr, label, "Lean.Expr");
    switch (kind) {
      case "bvar":
        return this.makeObjectDecimal(
          "vir_obj_expr_bvar",
          normalizeBoundedUnsignedDecimal(
            expr.index,
            `${label}.index`,
            MAX_EXPR_BVAR_INDEX,
            "Lean.Expr.bvar (maximum index 1048574)",
          ),
          label,
        );
      case "fvar":
      case "mvar":
        return this.withObjectName(expr.name, `${label}.name`,
          this.exports[kind === "fvar" ? "vir_obj_expr_fvar" : "vir_obj_expr_mvar"]);
      case "sort": {
        let level = this.makeObjectLevel(expr.level, `${label}.level`);
        try {
          const obj = this.exports.vir_obj_expr_sort(level);
          if (obj === 0)
            throw new Error(`${label} could not be lowered to a Lean.Expr sort object`);
          level = 0;
          return obj;
        } finally {
          this.releaseOwnedObjects([level]);
        }
      }
      case "const": {
        let levels = this.makeObjectLevelList(expr.levels, `${label}.levels`);
        try {
          const obj = this.withObjectName(expr.name, `${label}.name`, (namePtr, nameLen) =>
            this.exports.vir_obj_expr_const(namePtr, nameLen, levels));
          levels = 0;
          return obj;
        } finally {
          this.releaseOwnedObjects([levels]);
        }
      }
      case "app": {
        const obj = construct([expr.fn, expr.arg],
          ([fn, arg]) => this.exports.vir_obj_expr_app(fn, arg));
        if (obj === 0) throw new Error(`${label} could not be lowered to a Lean.Expr app object`);
        return obj;
      }
      case "lam":
      case "forall": {
        const binderInfo = normalizeBinderInfo(expr.binderInfo ?? "default", `${label}.binderInfo`);
        const constructorName = kind === "lam" ? "vir_obj_expr_lambda" : "vir_obj_expr_forall";
        return this.withObjectName(expr.name, `${label}.name`, (namePtr, nameLen) =>
          construct([expr.type, expr.body], ([type, body]) =>
            this.exports[constructorName](namePtr, nameLen, type, body, binderInfo)));
      }
      case "let":
        return this.withObjectName(expr.name, `${label}.name`, (namePtr, nameLen) =>
          construct([expr.type, expr.value, expr.body], ([type, value, body]) =>
            this.exports.vir_obj_expr_let(namePtr, nameLen, type, value, body, expr.nondep ? 1 : 0)));
      case "lit": {
        let literal = this.makeObjectLiteral(expr.literal, `${label}.literal`);
        try {
          const obj = this.exports.vir_obj_expr_lit(literal);
          if (obj === 0)
            throw new Error(`${label} could not be lowered to a Lean.Expr literal object`);
          literal = 0;
          return obj;
        } finally {
          this.releaseOwnedObjects([literal]);
        }
      }
      case "mdata":
        // Metadata inputs lower to their inner expression.
        return take(expr.expr);
      case "proj": {
        const index = normalizeDecimal(expr.index, `${label}.index`, { signed: false });
        return this.withObjectName(expr.typeName, `${label}.typeName`, (typeNamePtr, typeNameLen) =>
          this.withWasmString(index, `${label}.index`, (indexPtr, indexLen) =>
            construct([expr.struct], ([structure]) =>
              this.exports.vir_obj_expr_proj(typeNamePtr, typeNameLen, indexPtr, indexLen, structure))));
      }
      default:
        throw new ValueConversionError(`${label} has unsupported Lean.Expr kind ${kind}`);
    }
  },

  makeObjectLevel(value, label) {
    const level = value;
    const kind = requireKind(level, label, "Lean.Level");
    switch (kind) {
      case "zero": {
        const obj = this.exports.vir_obj_level_zero();
        if (obj === 0)
          throw new Error(
            `${label} could not be lowered to a Lean.Level zero object`,
          );
        return obj;
      }
      case "succ": {
        let child = this.makeObjectLevel(level.of, `${label}.of`);
        try {
          const obj = this.exports.vir_obj_level_succ(child);
          if (obj === 0)
            throw new Error(
              `${label} could not be lowered to a Lean.Level succ object`,
            );
          child = 0;
          return obj;
        } finally {
          this.releaseOwnedObjects([child]);
        }
      }
      case "max":
      case "imax":
        return this.makeObjectLevelBinary(
          kind === "max" ? "vir_obj_level_max" : "vir_obj_level_imax",
          level.left,
          `${label}.left`,
          level.right,
          `${label}.right`,
          label,
        );
      case "param":
      case "mvar":
        return this.withObjectName(level.name, `${label}.name`,
          this.exports[kind === "param" ? "vir_obj_level_param" : "vir_obj_level_mvar"]);
      default:
        throw new ValueConversionError(
          `${label} has unsupported Lean.Level kind ${kind}`,
        );
    }
  },

  makeObjectLevelList(levels, label) {
    if (!Array.isArray(levels)) throw new ValueConversionError(`${label} must be an array`);
    const levelObjs = [];
    try {
      for (let index = 0; index < levels.length; index++) {
        if (!Object.hasOwn(levels, index)) throw new ValueConversionError(`${label}[${index}] is missing`);
        levelObjs.push(this.makeObjectLevel(levels[index], `${label}[${index}]`));
      }
      return this.makeObjectListFromOwnedElements(levelObjs, label);
    } finally {
      this.releaseOwnedObjects(levelObjs);
    }
  },

  makeObjectLiteral(value, label) {
    const literal = value;
    const kind = requireKind(literal, label, "Lean.Literal");
    switch (kind) {
      case "nat":
        return this.makeObjectDecimal(
          "vir_obj_literal_nat",
          normalizeDecimal(literal.value, `${label}.value`, {
            signed: false,
          }),
          label,
        );
      case "string":
        return this.makeObjectStringConstructor(
          "vir_obj_literal_string",
          literal.value,
          `${label}.value`,
          label,
        );
      default:
        throw new ValueConversionError(
          `${label} has unsupported Lean.Literal kind ${kind}`,
        );
    }
  },

  makeObjectLevelBinary(
    constructorName,
    leftValue,
    leftLabel,
    rightValue,
    rightLabel,
    objectLabel,
  ) {
    let left = this.makeObjectLevel(leftValue, leftLabel);
    let right = 0;
    try {
      right = this.makeObjectLevel(rightValue, rightLabel);
      const obj = this.exports[constructorName](left, right);
      if (obj === 0)
        throw new Error(
          `${objectLabel} could not be lowered to a Lean.Level object`,
        );
      left = 0;
      right = 0;
      return obj;
    } finally {
      this.releaseOwnedObjects([left, right]);
    }
  },

  makeObjectListFromOwnedElements(elementObjs, label) {
    const scratch = new ConstructorScratch(this);
    let tail = 0;
    try {
      tail = this.makeObjectScalar(0, `${label}.nil`);
      for (let index = elementObjs.length - 1; index >= 0; index--) {
        const fields = [elementObjs[index], tail];
        const cons = scratch.createObjects(
          1,
          fields,
          `${label}[${index}]`,
        );
        elementObjs[index] = 0;
        tail = cons;
      }
      elementObjs.length = 0;
      const list = tail;
      tail = 0;
      return list;
    } finally {
      try { if (tail !== 0) this.exports.vir_obj_dec(tail); }
      finally { scratch.dispose(); }
    }
  },

  // Dotted text when the Name has that spelling; otherwise its components.
  readObjectName(obj) {
    const data = this.exports.vir_obj_name_string(obj);
    if (data !== 0 && data !== null) {
      return requireObjectName(
        this.readWasmString(data, this.exports.vir_obj_name_string_size()),
        "Lean.Name result",
        Error,
      );
    }
    const key = this.exports.vir_obj_name_key?.(obj) ?? 0;
    if (key === 0 || key === null) {
      throw new Error("Lean.Name result could not be read");
    }
    return decodeNameKey(this.readWasmString(key, this.exports.vir_obj_name_string_size()));
  },

  // Lift iteratively, memoized on the Lean object: a shared subterm becomes
  // one shared JS object, and depth is not bounded by the JS stack. The
  // caller's reference keeps every reached object alive during the lift.
  liftObjectExpr(obj, label) {
    const lifted = new Map();
    const childrenOf = new Map();
    const levels = new Map();
    const owned = [];
    const field = (ptr, index) => {
      const child = this.ownedObjectField(ptr, index, label);
      owned.push(child);
      return child;
    };
    try {
      const stack = [obj >>> 0];
      while (stack.length !== 0) {
        const ptr = stack[stack.length - 1];
        if (lifted.has(ptr)) {
          stack.pop();
          continue;
        }
        const kind = this.exports.vir_obj_tag(ptr);
        let children = childrenOf.get(ptr);
        if (children === undefined) {
          const indexes = EXPR_CHILD_FIELDS[kind];
          if (indexes === undefined) {
            throw new Error(`${label} has unsupported Lean.Expr result kind ${kind}`);
          }
          children = indexes.map((index) => field(ptr, index) >>> 0);
          childrenOf.set(ptr, children);
          const pending = children.filter((child) => !lifted.has(child));
          if (pending.length !== 0) {
            for (let index = pending.length - 1; index >= 0; index--) stack.push(pending[index]);
            continue;
          }
        }
        stack.pop();
        lifted.set(ptr, this.liftObjectExprNode(ptr, kind, children.map((child) => lifted.get(child)),
          field, levels, label));
      }
      return lifted.get(obj >>> 0);
    } finally {
      this.releaseOwnedObjects(owned);
    }
  },

  liftObjectExprNode(ptr, kind, children, field, levels, label) {
    const level = (index) => {
      const child = field(ptr, index) >>> 0;
      if (!levels.has(child)) levels.set(child, this.liftObjectLevel(child, `${label}.level`));
      return levels.get(child);
    };
    const name = (index) => this.readObjectName(field(ptr, index));
    switch (kind) {
      case 0:
        return { kind: "bvar", index: this.readObjectNat(field(ptr, 0)) };
      case 1:
        return { kind: "fvar", name: name(0) };
      case 2:
        return { kind: "mvar", name: name(0) };
      case 3:
        return { kind: "sort", level: level(0) };
      case 4:
        return {
          kind: "const",
          name: name(0),
          levels: this.liftObjectLevelList(field(ptr, 1), `${label}.levels`),
        };
      case 5:
        return { kind: "app", fn: children[0], arg: children[1] };
      case 6:
      case 7:
        return {
          kind: kind === 6 ? "lam" : "forall",
          name: name(0),
          type: children[0],
          body: children[1],
          binderInfo: decodeBinderInfo(this.exports.vir_obj_expr_scalar_u8(ptr, 3)),
        };
      case 8:
        return {
          kind: "let",
          name: name(0),
          type: children[0],
          value: children[1],
          body: children[2],
          nondep: this.exports.vir_obj_expr_scalar_u8(ptr, 4) !== 0,
        };
      case 9:
        return { kind: "lit", literal: this.liftObjectLiteral(field(ptr, 0), `${label}.literal`) };
      case 10:
        return { kind: "mdata", expr: children[0] };
      case 11:
        return {
          kind: "proj",
          typeName: name(0),
          index: this.readObjectNat(field(ptr, 1)),
          struct: children[0],
        };
    }
  },

  liftObjectLevel(obj, label) {
    if (this.exports.vir_obj_is_scalar(obj) !== 0) {
      return { kind: "zero" };
    }
    const kind = this.exports.vir_obj_tag(obj);
    switch (kind) {
      case 0:
        return { kind: "zero" };
      case 1:
        return this.withOwnedObjectField(obj, 0, label, (child) => ({
          kind: "succ",
          of: this.liftObjectLevel(child, `${label}.of`),
        }));
      case 2:
      case 3:
        return this.withOwnedObjectFields(
          obj,
          [0, 1],
          label,
          ([left, right]) => ({
            kind: kind === 2 ? "max" : "imax",
            left: this.liftObjectLevel(left, `${label}.left`),
            right: this.liftObjectLevel(right, `${label}.right`),
          }),
        );
      case 4:
      case 5:
        return this.withOwnedObjectField(obj, 0, label, (name) => ({
          kind: kind === 4 ? "param" : "mvar",
          name: this.readObjectName(name),
        }));
      default:
        throw new Error(
          `${label} has unsupported Lean.Level result kind ${kind}`,
        );
    }
  },

  liftObjectLevelList(obj, label) {
    return this.liftObjectConstructorList(obj, label, (head, index) =>
      this.liftObjectLevel(head, `${label}[${index}]`),
      { nilTag: 0, consTag: 1, headIndex: 0, tailIndex: 1 },
    );
  },

  liftObjectLiteral(obj, label) {
    const kind = this.exports.vir_obj_tag(obj);
    if (kind !== 0 && kind !== 1)
      throw new Error(`${label} has unsupported Lean.Literal result kind ${kind}`);
    return this.withOwnedObjectField(obj, 0, label, (value) => kind === 0
      ? { kind: "nat", value: this.readObjectNat(value) }
      : { kind: "string", value: this.readObjectString(value) });
  },
};

// Lean.Expr constructor tag -> object fields holding Expr children.
const EXPR_CHILD_FIELDS = Object.freeze([
  [], [], [], [], [], [0, 1], [1, 2], [1, 2], [1, 2, 3], [], [1], [2],
]);

function isRecordLike(value) {
  return value !== null && typeof value === "object" && !Array.isArray(value);
}

// A tag that is not a string must not be converted to text for the message.
function requireKind(value, label, typeName) {
  const kind = value?.kind;
  if (typeof kind !== "string") throw new ValueConversionError(`${label} must specify a ${typeName} kind`);
  return kind;
}

function exprChildren(expr, label) {
  if (!isRecordLike(expr)) throw new ValueConversionError(`${label} must be a Lean.Expr object`);
  const kind = requireKind(expr, label, "Lean.Expr");
  let children;
  switch (kind) {
    case "app": children = [expr.fn, expr.arg]; break;
    case "lam":
    case "forall": children = [expr.type, expr.body]; break;
    case "let": children = [expr.type, expr.value, expr.body]; break;
    case "mdata": children = [expr.expr]; break;
    case "proj": children = [expr.struct]; break;
    case "bvar": case "fvar": case "mvar": case "sort": case "const": case "lit": return [];
    default: throw new ValueConversionError(`${label} has unsupported Lean.Expr kind ${kind}`);
  }
  for (const child of children) {
    if (!isRecordLike(child)) throw new ValueConversionError(`${label} ${kind} child must be a Lean.Expr object`);
  }
  return children;
}

const nameKeyEncoder = new TextEncoder();
// U+FEFF is Name data, including at the start of each component.
const nameKeyDecoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });

// Text for the Name-taking Wasm constructors: dotted text as is, or the
// canonical structural key (Vir.nameKey) for an array of components.
function encodeObjectName(value, label) {
  if (typeof value === "string") {
    if (value.includes("/")) {
      throw new ValueConversionError(`${label} cannot contain '/' in dotted text; use an array of components`);
    }
    return requireObjectName(value, label);
  }
  if (!Array.isArray(value)) {
    throw new ValueConversionError(`${label} must be a dotted name string or an array of name components`);
  }
  let key = "";
  for (let index = 0; index < value.length; index++) {
    const component = Object.hasOwn(value, index) ? value[index] : undefined;
    if (typeof component === "string") {
      if (/[\uD800-\uDFFF]/u.test(component)) {
        throw new ValueConversionError(`${label}[${index}] must contain well-formed Unicode`);
      }
      key += "s";
      for (const byte of nameKeyEncoder.encode(component)) key += byte.toString(16).padStart(2, "0");
    } else if ((typeof component === "bigint" && component >= 0n) ||
        (Number.isSafeInteger(component) && component >= 0)) {
      key += `n${component}`;
    } else {
      throw new ValueConversionError(`${label}[${index}] must be a string or a non-negative integer`);
    }
    key += "/";
  }
  return key;
}

function decodeNameKey(key) {
  if (!key.endsWith("/") && key !== "") throw new Error("Lean.Name result key is malformed");
  return key === "" ? [] : key.slice(0, -1).split("/").map((part) => {
    if (part.startsWith("n")) return BigInt(part.slice(1));
    const bytes = part.slice(1).match(/../g) ?? [];
    return nameKeyDecoder.decode(Uint8Array.from(bytes, (byte) => parseInt(byte, 16)));
  });
}

const binderInfos = ["default", "implicit", "strictImplicit", "instImplicit"];

function normalizeBinderInfo(value, label) {
  if (Number.isInteger(value) && value >= 0 && value < binderInfos.length) return value;
  const index = binderInfos.indexOf(value);
  if (index !== -1) return index;
  throw new ValueConversionError(`${label} must be default, implicit, strictImplicit, or instImplicit`);
}

function decodeBinderInfo(value) {
  return binderInfos[value] ?? String(value);
}

// Names in arguments and in results have the same spelling rules, but only a bad
// argument is a conversion error.
function requireObjectName(text, label, ErrorType = ValueConversionError) {
  // TextEncoder replaces lone surrogates; reject them before crossing the ABI.
  if (/[\uD800-\uDFFF]/u.test(text)) {
    throw new ErrorType(`${label} must contain well-formed Unicode`);
  }
  // The empty spelling is retained for compatibility with the existing
  // anonymous Name construction; Name.toString emits the explicit spelling.
  if (text === "" || text === "[anonymous]") {
    return text;
  }
  const components = text.split(".");
  for (const component of components) {
    if (component.length === 0) {
      throw new ErrorType(
        `${label} must use non-empty dotted identifier components; use an array of components for other names`,
      );
    }
    if (/^[0-9]+$/.test(component)) {
      throw new ErrorType(`${label} cannot contain numeric components in dotted text; use an array such as ["_uniq", 12n]`);
    }
    if (component.includes("«") || component.includes("»")) {
      throw new ErrorType(`${label} cannot contain escaped components in dotted text; use an array of components`);
    }
  }
  // The Wasm constructor/getter uses the pinned Lean identifier predicates.
  // Do not approximate that grammar with JavaScript's Unicode ID properties.
  return text;
}
