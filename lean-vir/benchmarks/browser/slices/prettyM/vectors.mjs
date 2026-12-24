import assert from "node:assert/strict";
import { createHash } from "node:crypto";

export function sha256Bytes(bytes) {
  return createHash("sha256").update(bytes).digest("hex");
}

export function sha256Text(text) {
  return sha256Bytes(Buffer.from(text, "utf8"));
}

const CANONICAL_NAT_DECIMAL = /^(?:0|[1-9][0-9]*)$/;
const CANONICAL_INT_DECIMAL = /^(?:0|-?[1-9][0-9]*)$/;

export function normalizeGroupBehavior(behavior) {
  if (behavior === undefined || behavior === null || behavior === 0 || behavior === "allOrNone") {
    return "allOrNone";
  }
  if (behavior === 1 || behavior === "fill") {
    return "fill";
  }
  throw new Error(`unsupported Std.Format group behavior: ${JSON.stringify(behavior)}`);
}

export function normalizeNonNegativeInt(value, fieldName, { defaultValue = undefined } = {}) {
  if (value === undefined || value === null) {
    if (defaultValue !== undefined) return defaultValue;
    throw new Error(`missing required Std.Format request field: ${fieldName}`);
  }
  if (typeof value === "bigint") {
    if (value < 0n) throw new Error(`${fieldName} must be non-negative, got ${value}`);
    return value;
  }
  if (typeof value === "number") {
    if (!Number.isSafeInteger(value) || value < 0) {
      throw new Error(`unsafe or negative Std.Format ${fieldName}: ${JSON.stringify(value)}`);
    }
    return BigInt(value);
  }
  if (typeof value === "string") {
    if (!CANONICAL_NAT_DECIMAL.test(value)) {
      throw new Error(`invalid canonical decimal for Std.Format ${fieldName}: ${JSON.stringify(value)}`);
    }
    return BigInt(value);
  }
  throw new Error(`invalid Std.Format request ${fieldName}: ${JSON.stringify(value)}`);
}

export function normalizeSignedInt(value, fieldName) {
  if (typeof value === "bigint") {
    return value;
  }
  if (typeof value === "number") {
    if (!Number.isSafeInteger(value)) {
      throw new Error(`unsafe Std.Format ${fieldName}: ${JSON.stringify(value)}`);
    }
    return BigInt(value);
  }
  if (typeof value === "string") {
    if (!CANONICAL_INT_DECIMAL.test(value)) {
      throw new Error(`invalid canonical signed decimal for Std.Format ${fieldName}: ${JSON.stringify(value)}`);
    }
    return BigInt(value);
  }
  throw new Error(`invalid Std.Format ${fieldName}: ${JSON.stringify(value)}`);
}

export function normalizePrettyRequest(request) {
  assert.ok(request && typeof request === "object", "prettyM request must be an object");
  assert.ok(request.format && typeof request.format === "object", "prettyM request.format must be an object");
  return {
    virFormat: toVirStdFormat(request.format),
    width: normalizeNonNegativeInt(request.width, "width"),
    indent: normalizeNonNegativeInt(request.indent, "indent", { defaultValue: 0n }),
    column: normalizeNonNegativeInt(request.column, "column", { defaultValue: 0n }),
  };
}

/**
 * Convert a compact `Std.Format` JSON AST (matching FIR's
 * `fir-vir.prettyM-node-parity-vectors/v1`) into VIR's JS value encoding.
 */
export function toVirStdFormat(node) {
  switch (node.kind) {
    case "nil":
      return { kind: "nil" };
    case "line":
      return { kind: "line" };
    case "align":
      return { kind: "align", value: Boolean(node.force) };
    case "text":
      return { kind: "text", value: node.text };
    case "nest":
      return {
        kind: "nest",
        fields: {
          indent: normalizeSignedInt(node.indent, "nest.indent"),
          f: toVirStdFormat(node.body),
        },
      };
    case "append":
      return {
        kind: "append",
        fields: { arg1: toVirStdFormat(node.left), arg2: toVirStdFormat(node.right) },
      };
    case "group":
      return {
        kind: "group",
        fields: {
          arg1: toVirStdFormat(node.body),
          behavior: normalizeGroupBehavior(node.behavior),
        },
      };
    case "tag":
      return {
        kind: "tag",
        fields: {
          arg1: normalizeNonNegativeInt(node.tag, "tag.tag"),
          arg2: toVirStdFormat(node.body),
        },
      };
    default:
      throw new Error(`unsupported Std.Format node kind: ${node.kind}`);
  }
}

export function normalizeVirTrace(raw) {
  assert.ok(raw && typeof raw === "object", "VIR trace result must be an object");
  assert.equal(typeof raw.text, "string", "trace.text must be a string");
  assert.ok(Array.isArray(raw.eventsRev), "trace.eventsRev must be an Array");
  const events = [...raw.eventsRev].reverse().map((ev) => ({
    kind: Number(ev.kind),
    text: ev.text,
    value: BigInt(ev.value).toString(),
  }));
  return { text: raw.text, events };
}

/**
 * Canonical 5-vector `Std.Format.prettyM` corpus conforming to
 * `fir-vir.prettyM-node-parity-vectors/v1`, independently verified against
 * the standalone native-Lean oracle (`VirSlicePrettyM.NativeOracle`).
 */
export const CANONICAL_VECTORS = Object.freeze([
  {
    name: "styled-unicode-coverage",
    request: {
      format: {
        kind: "append",
        left: {
          kind: "append",
          left: {
            kind: "append",
            left: { kind: "nil" },
            right: {
              kind: "tag",
              tag: 7,
              body: {
                kind: "group",
                body: {
                  kind: "append",
                  left: {
                    kind: "append",
                    left: { kind: "text", text: "α" },
                    right: { kind: "line" },
                  },
                  right: { kind: "text", text: "β" },
                },
                behavior: "allOrNone",
              },
            },
          },
          right: { kind: "line" },
        },
        right: {
          kind: "nest",
          indent: 2,
          body: {
            kind: "append",
            left: {
              kind: "append",
              left: {
                kind: "append",
                left: { kind: "text", text: "." },
                right: { kind: "align", force: false },
              },
              right: { kind: "text", text: "γ" },
            },
            right: {
              kind: "append",
              left: { kind: "line" },
              right: { kind: "text", text: "δ\nε" },
            },
          },
        },
      },
      width: 80,
      indent: 0,
      column: 0,
    },
    expectedTextSha256: "70463e08385313c4bde63bc642c60bfedf67ac3a1d5b4d929995279dccb8388e",
    expectedEventCount: 22,
    expectedTrace: {
      text: "α β\n. γ\n  δ\n  ε",
      events: [
        { kind: 3, text: "", value: "0" },
        { kind: 2, text: "", value: "7" },
        { kind: 0, text: "α", value: "0" },
        { kind: 3, text: "", value: "0" },
        { kind: 0, text: " ", value: "0" },
        { kind: 3, text: "", value: "0" },
        { kind: 0, text: "β", value: "0" },
        { kind: 3, text: "", value: "1" },
        { kind: 1, text: "", value: "0" },
        { kind: 3, text: "", value: "0" },
        { kind: 0, text: ".", value: "0" },
        { kind: 3, text: "", value: "0" },
        { kind: 0, text: " ", value: "0" },
        { kind: 3, text: "", value: "0" },
        { kind: 0, text: "γ", value: "0" },
        { kind: 3, text: "", value: "0" },
        { kind: 1, text: "", value: "2" },
        { kind: 3, text: "", value: "0" },
        { kind: 0, text: "δ", value: "0" },
        { kind: 1, text: "", value: "2" },
        { kind: 0, text: "ε", value: "0" },
        { kind: 3, text: "", value: "0" },
      ],
    },
  },
  {
    name: "narrow-all-or-none-group",
    request: {
      format: {
        kind: "group",
        body: {
          kind: "append",
          left: { kind: "text", text: "left" },
          right: {
            kind: "append",
            left: { kind: "line" },
            right: { kind: "text", text: "right" },
          },
        },
        behavior: "allOrNone",
      },
      width: 5,
      indent: 1,
      column: 0,
    },
    expectedTextSha256: "d225f5730d7d17c32e91a6fbdc195d945dc0787e42c8d2910c6fd9de506746e0",
    expectedEventCount: 6,
    expectedTrace: {
      text: "left\n right",
      events: [
        { kind: 0, text: "left", value: "0" },
        { kind: 3, text: "", value: "0" },
        { kind: 1, text: "", value: "1" },
        { kind: 3, text: "", value: "0" },
        { kind: 0, text: "right", value: "0" },
        { kind: 3, text: "", value: "0" },
      ],
    },
  },
  {
    name: "fill-group-width-6",
    request: {
      format: {
        kind: "group",
        body: {
          kind: "append",
          left: { kind: "text", text: "a" },
          right: {
            kind: "append",
            left: { kind: "line" },
            right: {
              kind: "append",
              left: { kind: "text", text: "bb" },
              right: {
                kind: "append",
                left: { kind: "line" },
                right: { kind: "text", text: "ccc" },
              },
            },
          },
        },
        behavior: "fill",
      },
      width: 6,
      indent: 0,
      column: 0,
    },
    expectedTextSha256: "680677e365ba13571c5708bdd86a6a3a9d00f52615412d844be2d88b965de187",
    expectedEventCount: 10,
    expectedTrace: {
      text: "a bb\nccc",
      events: [
        { kind: 0, text: "a", value: "0" },
        { kind: 3, text: "", value: "0" },
        { kind: 0, text: " ", value: "0" },
        { kind: 3, text: "", value: "0" },
        { kind: 0, text: "bb", value: "0" },
        { kind: 3, text: "", value: "0" },
        { kind: 1, text: "", value: "0" },
        { kind: 3, text: "", value: "0" },
        { kind: 0, text: "ccc", value: "0" },
        { kind: 3, text: "", value: "0" },
      ],
    },
  },
  {
    name: "nested-tags-align-true",
    request: {
      format: {
        kind: "tag",
        tag: 1,
        body: {
          kind: "append",
          left: { kind: "text", text: "hdr:" },
          right: { kind: "align", force: true },
        },
      },
      width: 20,
      indent: 2,
      column: 3,
    },
    expectedTextSha256: "03180e11125269cbddfac0b1a1042486cd7694d45f5878d93be31a0a41e20586",
    expectedEventCount: 5,
    expectedTrace: {
      text: "hdr:\n  ",
      events: [
        { kind: 2, text: "", value: "1" },
        { kind: 0, text: "hdr:", value: "0" },
        { kind: 3, text: "", value: "0" },
        { kind: 1, text: "", value: "2" },
        { kind: 3, text: "", value: "1" },
      ],
    },
  },
  {
    name: "negative-nest-unicode",
    request: {
      format: {
        kind: "nest",
        indent: -4,
        body: {
          kind: "append",
          left: { kind: "text", text: "λ₁" },
          right: {
            kind: "append",
            left: { kind: "line" },
            right: { kind: "text", text: "λ₂" },
          },
        },
      },
      width: 10,
      indent: 6,
      column: 0,
    },
    expectedTextSha256: "7186a9262ca22d70d721f874728c0f0fd0c53f6fc80ae89f1c2d5a805bb99f48",
    expectedEventCount: 6,
    expectedTrace: {
      text: "λ₁\n  λ₂",
      events: [
        { kind: 0, text: "λ₁", value: "0" },
        { kind: 3, text: "", value: "0" },
        { kind: 1, text: "", value: "2" },
        { kind: 3, text: "", value: "0" },
        { kind: 0, text: "λ₂", value: "0" },
        { kind: 3, text: "", value: "0" },
      ],
    },
  },
]);
