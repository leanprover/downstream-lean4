# JavaScript ↔ Lean Value Conversion

This reference specifies the native JavaScript value shapes used by
`program.call`, `vir.call`, `vir.callTimed`, and `vir.callWith` (with default
`"native"` representation). For wire-safe JSON encoding, use
`callWith({ argumentRepresentation: "json-safe-v1", resultRepresentation: "json-safe-v1" }, name, ...args)`
(either key may be omitted to keep `"native"`; see
[JSON_SAFE_CODECS.md](../guides/JSON_SAFE_CODECS.md)).

Automatic conversion of primitives, `ByteArray`, `FloatArray`, `Array` of
supported elements, exact JS views, `JSL` handles, and Lean callbacks is
**supported**; automatic conversion of records, enums, custom inductives,
`Option`/`Prod`/`Sum`/`Except`, `Lean.Json`, and `Lean.Expr` is **experimental**
([SUPPORT.md](../SUPPORT.md)).

## Implemented interface types

| Lean type | JS representation (native codec) | Notes |
| --- | --- | --- |
| `Unit` | `undefined` | — |
| `Bool` | `boolean` | — |
| `String` | `string` | Copied between JS UTF-16 and Lean UTF-8. Lean strings cannot hold unpaired surrogates, so each one becomes U+FFFD. |
| `Char` | Single-scalar `string` | Validated as a Unicode scalar value (`unicodeScalar`). |
| `UInt8`, `UInt16`, `UInt32` | `number` | Exact unsigned range validated on input. |
| `USize` | `number` (wasm32 `0..2³²−1`) | Always follows Wasm target width, regardless of host pointer width. Inputs accept safe integer `number`, `bigint`, or decimal `string`. |
| `Nat`, `Int`, `UInt64` | `bigint` (results always `bigint`) | Inputs accept safe integer `number`, `bigint`, or decimal `string` (`Int` allows negative; `UInt64` is `0..2⁶⁴−1`). Plain `JSON.stringify` rejects `bigint`—use a replacer or `json-safe-v1`. |
| `Fin n` (literal bound `n`) | `bigint` (`0..n−1`) | Checked against the literal bound (`natLt`). |
| `Float`, `Float32` | `number` | `Float32` narrows to binary32 on input (including overflow to `±Infinity` / underflow to `±0`). Preserves `NaN`, infinities, and `-0`. |
| `ByteArray` | `Uint8Array` | Standalone transferable `ArrayBuffer` on lift (see below). |
| `FloatArray` | `Float64Array` | Requires attached view; preserves bit patterns (`NaN`, `±Infinity`, `-0`); outside `json-safe-v1`. |
| `Array α`, `List α` | `Array` | Dense fresh JS array on lift (see sequence rules below). |
| `Option α` | `{ kind: "none" }` \| `{ kind: "some", value }` | Bare values, `null`, and `undefined` are **rejected**; `some` requires own `value` property even for `undefined`. Use `Js.Nullable` / `Js.UndefinedOr` for JS null/undefined. |
| `α × β` (`Prod`) | `{ fst, snd }` | Both fields required as own properties. |
| `Sum α β`, `Except ε α` | `{ kind, value }` | Uses manifest constructor `kind` spellings (`inl`/`inr`, `error`/`ok`). |
| Nullary inductive enum | `string` | Uses manifest constructor spellings in constructor order. |
| Non-indexed structure | Plain object keyed by Lean field names | Inherited parent fields are flattened; all fields required (including `Option` fields). |
| Non-indexed custom inductive | `{ kind }` (0-ary), `{ kind, value }` (1-ary), `{ kind, fields: { ... } }` (n-ary) | Canonical constructor shapes only (`optParam` fields are explicit when stored at runtime). |
| `Lean.Json` | Plain JSON JS values | Cross-realm plain objects (`Object.prototype` or `null`), arrays, strings, finite numbers, booleans, `null`. |
| `Lean.Expr` / `Lean.Level` | Tagged objects (`{ kind: "const", ... }`) | Specialized constructor adapter (see `Lean.Expr` rules below). |
| Closed library adapters | Adapted wire representation | Defined via `Vir.Interface.registerClosedLibraryAdapter` (`adapted`). |
| Nominal `@[vir_js_interface]` views & `Js α` | Exact JS value | Passed directly via `externref` handle table without copying. |
| `JSL α` & Lean callbacks | Opaque JS object / callable JS function | Runtime-local foreign-ownership carriers ([HOST_BINDINGS.md](HOST_BINDINGS.md#lean-backed-javascript-values)). |

Top-level `Float`, `Float32`, `UInt64`, and compiler-erased single-field
wrappers over them automatically use generated `_boxed` declarations.
Constructor fields stored in spill chains are rejected at package generation.

## Unpaired surrogates in JavaScript strings

JavaScript strings can contain unpaired UTF-16 surrogates. If you pass
`"a\uD800b"` to a Lean function, the parameter type determines what happens.

- `Js.String` preserves the original JavaScript string.
- `String` replaces the unpaired surrogate with U+FFFD, giving `"a\uFFFDb"`.
- `Lean.Json` rejects the string before the function runs.

[lean262](https://github.com/formal-js/lean262) models ECMAScript in Lean.
Its [UTF-16 functions](https://github.com/formal-js/lean262/blob/c602ec6c36a189d5cc63a0dcea79be8392fbb7e7/Ecma262/Text.lean)
give an independent way to check which surrogates VIR should replace.
The model does not cover the DOM or VIR's JS/Wasm bridge.

## Binary arrays and worker transfer

- **Safe Wasm-memory snapshots on input:** When lowering `ByteArray` or
  `FloatArray` inputs (directly or inside structures), VIR copies any view
  backed by its own Wasm linear memory before lowering can trigger memory
  growth.
- **Zero-copy worker transfer on output:** Every lifted `Uint8Array` or
  `Float64Array` (even empty) owns a fresh, standalone, non-shared `ArrayBuffer`
  starting at offset `0` and spanning the entire buffer. Transfer directly via
  `postMessage({ values }, [values.buffer])`; detaching the view leaves Wasm
  memory and other results usable. (Exact JS resource views retain their
  original buffers.)

## Sequences, records, and custom inductives

- **Sequences (`Array` / `List`):** Lifted results are fresh dense JS arrays.
  Inputs are read by numeric index (holes, inherited numeric properties, and
  getters participate; a hole supplies `undefined`, which fails for `Nat`).
  `Array` lowers forward; `List` lowers backward to build its tail; both lift
  forward. Sparse slots and prototypes are not preserved.
- **Own properties & unknown keys:** Structure fields and constructor payloads
  must be own properties (`kind` itself may be inherited). Unknown enumerable
  string keys are rejected (symbols and non-enumerable extras are ignored).
  Lifted objects use writable own data properties.
- **Example (`Tree Nat` with `leaf (value : Nat)` and `branch (left right : Tree Nat)`):**

```js
{
  kind: "branch",
  fields: {
    left: { kind: "leaf", value: 4n },
    right: { kind: "leaf", value: 5n },
  },
}
```

- **Finite trees only:** Generic recursive structural conversion expects finite
  trees and does not handle cycles, preserve arbitrary graph sharing, or
  guarantee arbitrary-depth JS stack safety.

## `Lean.Expr` and `Lean.Level`

`Lean.Expr` crosses as tagged objects (`const`, `app`, `bvar`, `fvar`, `mvar`,
`sort`, `lam`, `forall`, `let`, `lit`, `proj`, `mdata`), and `Lean.Level` as
`zero`, `succ`, `max`, `imax`, `param`, `mvar`.

- **`bvar` bound:** `0..1048574` (pinned 20-bit `index + 1` kernel range;
  larger indices reject before Wasm execution; `Nat` literals and projection
  indices remain arbitrary-precision `bigint`).
- **DAG sharing & immutability:** `Expr` traversal is iterative and preserves
  node sharing in both directions (lowering rejects cycles). **Treat lifted
  `Expr` values as immutable**—mutating a shared subterm mutates every
  occurrence. Nested `Level` values convert recursively without sharing.
- **Metadata loss:** `mdata` inputs lower their inner expression; lifted
  `mdata` preserves the wrapper without the metadata payload. Use opaque `JSL`
  handles if lossless `Lean.Expr` retention is required.
- **Names:** Either dotted text (`"Nat.add"`, `"café"`, `"αβ₁"`) or an array of
  string / nonnegative `bigint` (or safe-integer) components (`["_uniq", 12n]`;
  `[]`, `""`, or `"[anonymous]"` for anonymous). Dotted text rejects numeric,
  empty, escaped, or slash-bearing components—use array form (`["A", "B.C"]`,
  `["A", "B/C"]`) for embedded dots/slashes. Unsupported spellings fail
  conversion rather than normalizing.

See [NATIVE_VALUE_INTERFACES.md](NATIVE_VALUE_INTERFACES.md) for the underlying
descriptor design and [OBJECT_ABI.md](OBJECT_ABI.md#fixed-width-integers) for
Wasm scalar transport.
