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

function validateEventKind(raw, ctx, { allowBigInt = true } = {}) {
  if (typeof raw === "number") {
    assert.ok(
      Number.isSafeInteger(raw) && raw >= 0 && raw <= 3,
      `${ctx}: event.kind must be integer 0..3, got ${raw}`,
    );
    return raw;
  }
  if (allowBigInt && typeof raw === "bigint") {
    assert.ok(raw >= 0n && raw <= 3n, `${ctx}: event.kind must be 0n..3n, got ${raw}n`);
    return Number(raw);
  }
  throw new Error(`${ctx}: invalid event.kind carrier (${typeof raw})`);
}

function validateEventText(raw, ctx) {
  if (typeof raw !== "string") {
    throw new Error(`${ctx}: event.text must be a string, got ${typeof raw}`);
  }
  return raw;
}

function validateEventValue(
  raw,
  ctx,
  { allowBigInt = true, allowNumber = true, allowString = false } = {},
) {
  if (allowBigInt && typeof raw === "bigint") {
    assert.ok(raw >= 0n, `${ctx}: event.value must be non-negative, got ${raw}n`);
    return raw.toString();
  }
  if (allowNumber && typeof raw === "number") {
    assert.ok(
      Number.isSafeInteger(raw) && raw >= 0,
      `${ctx}: event.value must be a safe non-negative integer, got ${raw}`,
    );
    return BigInt(raw).toString();
  }
  if (allowString && typeof raw === "string") {
    assert.ok(
      CANONICAL_NAT_DECIMAL.test(raw),
      `${ctx}: event.value must be a canonical Nat decimal string, got ${JSON.stringify(raw)}`,
    );
    return raw;
  }
  throw new Error(`${ctx}: invalid event.value carrier (${typeof raw})`);
}

function validateEventObject(ev, ctx, carrierOpts) {
  assert.ok(ev && typeof ev === "object" && !Array.isArray(ev), `${ctx}: event must be an object`);
  const kind = validateEventKind(ev.kind, ctx, carrierOpts);
  const text = validateEventText(ev.text, ctx);
  const value = validateEventValue(ev.value, ctx, carrierOpts);
  if (kind === 0 && value !== "0") {
    throw new Error(`${ctx}: output event (kind=0) must have value "0", got ${value}`);
  }
  if (kind !== 0 && text !== "") {
    throw new Error(`${ctx}: numeric event (kind=${kind}) must have empty text`);
  }
  return { kind, text, value };
}

export function normalizeVirTrace(raw, context = "prettyM(vir)") {
  assert.ok(raw && typeof raw === "object" && !Array.isArray(raw), `${context}: trace must be an object`);
  assert.equal(typeof raw.text, "string", `${context}: trace.text must be a string`);
  assert.ok(Array.isArray(raw.eventsRev), `${context}: trace.eventsRev must be an Array`);
  const reversed = [...raw.eventsRev].reverse();
  const events = reversed.map((ev, i) =>
    validateEventObject(ev, `${context}.events[${i}]`, {
      allowBigInt: true,
      allowNumber: true,
      allowString: false,
    }),
  );
  return { text: raw.text, events };
}

export function normalizeTrace(
  raw,
  {
    context = "prettyM",
    allowBigInt = true,
    allowNumber = true,
    allowString = true,
  } = {},
) {
  assert.ok(raw && typeof raw === "object" && !Array.isArray(raw), `${context}: trace must be an object`);
  assert.equal(typeof raw.text, "string", `${context}: trace.text must be a string`);
  assert.ok(Array.isArray(raw.events), `${context}: trace.events must be an Array`);
  const events = raw.events.map((ev, i) =>
    validateEventObject(ev, `${context}.events[${i}]`, {
      allowBigInt,
      allowNumber,
      allowString,
    }),
  );
  return { text: raw.text, events };
}

/**
 * Deterministic UTF-8 byte serialization of a validated, normalized `PrettyTrace`
 * (`{ text, events }`) used for cross-backend byte-exact parity, SHA-256
 * digests, and `hillclimb run --stdout-bytes` / `--out-bytes`.
 */
export function canonicalTraceBytes(trace, opts = {}) {
  const norm = normalizeTrace(trace, opts);
  return Buffer.from(JSON.stringify(norm), "utf8");
}

export function verifyPrettyMTraceStructure(trace, context = "prettyM", carrierOpts = {}) {
  return normalizeTrace(trace, { context, ...carrierOpts });
}

export function countFormatNodes(node) {
  let count = 0;
  const stack = [node];
  while (stack.length > 0) {
    const cur = stack.pop();
    count += 1;
    if (cur.kind === "append") {
      stack.push(cur.left, cur.right);
    } else if (cur.kind === "nest" || cur.kind === "group" || cur.kind === "tag") {
      stack.push(cur.body);
    }
  }
  return count;
}

function makeTokenText(idx) {
  const words = ["alpha", "beta", "gamma", "λx", "def", "match", "⊢", "expr", "αβ", "node"];
  return `${words[idx % words.length]}_${idx}`;
}

function makeBalancedAppend(items, separator = { kind: "line" }) {
  if (items.length === 0) return { kind: "nil" };
  if (items.length === 1) return items[0];
  let level = items;
  while (level.length > 1) {
    const next = [];
    for (let i = 0; i < level.length; i += 2) {
      if (i + 1 < level.length) {
        next.push({
          kind: "append",
          left: level[i],
          right: separator
            ? { kind: "append", left: separator, right: level[i + 1] }
            : level[i + 1],
        });
      } else {
        next.push(level[i]);
      }
    }
    level = next;
  }
  return level[0];
}

export const MAX_PRETTY_M_DEEP_DEPTH = 256;

/**
 * Deterministic parametric `Std.Format` request generator for scalability
 * sweeps and compiler hill-climbing:
 * - `nested`: balanced tree of styled `group(allOrNone)` + `nest(2)` + `tag`
 *             blocks with `leaves` leaf tokens (exercises layout backtracking,
 *             UTF-8 string appends, and tag push/pop).
 * - `fill`:   `group(fill)` paragraph of `leaves` styled tokens separated by
 *             `line` (exercises incremental fill-line breaking).
 * - `deep`:   iteratively constructed right-nested `nest`/`tag`/`group` chain
 *             of depth `leaves` (capped at `MAX_PRETTY_M_DEEP_DEPTH = 256` so
 *             JSON serialization and Wasm/native recursion stacks stay bounded).
 */
export function makePrettyMBenchmarkRequest(kind, leaves, width = 80) {
  assert.ok(Number.isInteger(leaves) && leaves >= 1, `leaves must be >= 1, got ${leaves}`);
  assert.ok(Number.isInteger(width) && width >= 1, `width must be >= 1, got ${width}`);
  if (kind === "deep" && leaves > MAX_PRETTY_M_DEEP_DEPTH) {
    throw new Error(
      `prettyM deep depth ${leaves} exceeds safe limit ${MAX_PRETTY_M_DEEP_DEPTH} (use <= ${MAX_PRETTY_M_DEEP_DEPTH} so JSON/Wasm stacks stay bounded)`,
    );
  }
  let format;
  if (kind === "nested") {
    const buildSubtree = (start, len, depth) => {
      if (len === 1) {
        return {
          kind: "tag",
          tag: (start % 7) + 1,
          body: { kind: "text", text: makeTokenText(start) },
        };
      }
      const mid = Math.floor(len / 2);
      const left = buildSubtree(start, mid, depth + 1);
      const right = buildSubtree(start + mid, len - mid, depth + 1);
      const pair = {
        kind: "append",
        left,
        right: { kind: "append", left: { kind: "line" }, right },
      };
      const nested =
        depth % 2 === 0 ? { kind: "nest", indent: 2, body: pair } : pair;
      return {
        kind: "group",
        behavior: "allOrNone",
        body:
          depth % 3 === 0
            ? { kind: "tag", tag: (depth % 5) + 10, body: nested }
            : nested,
      };
    };
    format = buildSubtree(0, leaves, 0);
  } else if (kind === "fill") {
    const items = [];
    for (let i = 0; i < leaves; i += 1) {
      const tok = { kind: "text", text: makeTokenText(i) };
      items.push(i % 4 === 0 ? { kind: "tag", tag: (i % 5) + 1, body: tok } : tok);
    }
    format = {
      kind: "group",
      behavior: "fill",
      body: makeBalancedAppend(items, { kind: "line" }),
    };
  } else if (kind === "deep") {
    let cur = { kind: "text", text: "leaf" };
    for (let i = leaves - 1; i >= 0; i -= 1) {
      const body = {
        kind: "append",
        left: { kind: "text", text: `d${i}:` },
        right: { kind: "append", left: { kind: "line" }, right: cur },
      };
      const wrapped =
        i % 2 === 0
          ? { kind: "nest", indent: 1, body }
          : { kind: "tag", tag: (i % 7) + 1, body };
      cur =
        i % 3 === 0
          ? { kind: "group", behavior: "allOrNone", body: wrapped }
          : wrapped;
    }
    format = cur;
  } else {
    throw new Error(`unknown prettyM kind "${kind}"; expected nested|fill|deep`);
  }
  return { format, width, indent: 0, column: 0 };
}

export function parsePrettyMCaseSpec(spec) {
  const canonical = CANONICAL_VECTORS.find((v) => v.name === spec);
  if (canonical) {
    return {
      id: canonical.name,
      kind: "canonical",
      size: countFormatNodes(canonical.request.format),
      width: Number(canonical.request.width),
      request: canonical.request,
      expectedTrace: canonical.expectedTrace,
    };
  }
  const match = spec.match(/^(nested|fill|deep)-(\d+)@W(\d+)$/);
  if (!match) {
    throw new Error(
      `invalid prettyM --case "${spec}"; expected "<nested|fill|deep>-<N>@W<width>" (e.g. nested-256@W80) or a canonical vector name`,
    );
  }
  const kind = match[1];
  const leaves = Number(match[2]);
  const width = Number(match[3]);
  if (!Number.isSafeInteger(leaves) || leaves < 1) {
    throw new Error(`invalid prettyM leaves ${leaves} in "${spec}"`);
  }
  if (!Number.isSafeInteger(width) || width < 1) {
    throw new Error(`invalid prettyM width ${width} in "${spec}"`);
  }
  const request = makePrettyMBenchmarkRequest(kind, leaves, width);
  return {
    id: spec,
    kind,
    size: leaves,
    width,
    request,
    expectedTrace: null,
  };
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
