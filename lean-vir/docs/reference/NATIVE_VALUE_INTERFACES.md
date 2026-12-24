# Native descriptors and JavaScript value interfaces

[IRPKG_FORMAT.md](IRPKG_FORMAT.md#interface-descriptors) is authoritative for
manifest encoding and admission, with compact field definitions in
[native-value-interfaces.d.ts](../../web/src/native-value-interfaces.d.ts). This document explains
the design choices (it is not a public API for handwriting descriptors).

## Compiler facts and value representations

The compiler emits one closed `{ native, value }` pair per boundary type:
- `native` captures Lean primitive operations, object/constructor layouts,
  array elements, or callable signatures.
- `value` selects the JS representation and spelling using logical field paths
  without duplicating field types or physical locations.

The runtime compiles admitted pairs into cached codecs. `callWith` reuses the
same constructor mappings and storage facts to switch between default native JS
values ([JS_VALUES.md](JS_VALUES.md)) and
[json-safe-v1](../guides/JSON_SAFE_CODECS.md). `Option`, `Prod`, `Sum`,
`Except`, records, and custom inductives share one constructor kernel; `Array`
uses native array ops; `List` uses an iterative sequence codec over generic
nil/cons constructors.

## Tagged Option

`Option α` always uses `{ kind: "none" }` or `{ kind: "some", value }` across
calls, callbacks, and record fields. A nullable/bare-payload mapping collapses
distinct Lean values:

| Lean value | Retired nullable JS value | Ambiguously re-lowered as |
| --- | --- | --- |
| `none : Option (Option Nat)` | `null` | `none` |
| `some none : Option (Option Nat)` | `null` | `none` |
| `some () : Option Unit` | `undefined` | `none` |
| `some null : Option Js.Any` | `null` | `none` |
| `some undefined : Option Js.Any` | `undefined` | `none` |

- `some` requires an own `value` property (including for `undefined`); all
  structure fields are required (pass `{ kind: "none" }` for absent `Option`
  fields); retired bare/`null`/`undefined` Option inputs are rejected.
- Use `Js.Nullable` and `Js.UndefinedOr` for JS nullable/optional APIs.
- Default `Nat`/`Int`/`UInt64` outputs use `bigint` (canonical decimal strings
  in `json-safe-v1`); see [JS_VALUES.md](JS_VALUES.md).

## Recursion and local sharing

Every constructor table binds a lexical scope: `{ ref: depth }` references an
enclosing constructor description, and `{ tag: "recursive" }` reuses its codec.
Arrays are transparent to lexical depth; callable positions start fresh closed
roots (an enclosing aggregate reference cannot escape into a callback).

Package-local `interfaces` indices intern only complete closed pairs (never
open fragments), compared by full conversion encoding (instantiated fields,
layouts, and mappings—not general Lean type equality). Admission resolves
indices once into shared deeply frozen objects.

## Admission, capability, and ownership

- **Admission vs capability:** Manifest admission verifies grammar, storage
  bounds, lexical scopes, and mapping consistency once. Optional structural
  codecs may still reject a physically valid layout (e.g. flattened mappings
  crossing packed identity-wrapper storage) without blocking supported sibling
  exports.
- **Runtime checks & safety:** Each call still validates JS value shapes,
  numeric ranges, tags, and handle liveness; failed lowering releases partial
  Lean objects; scratch buffers refresh typed views after Wasm memory growth.
- **Limits:** Generic structural conversion expects finite trees (no cycle
  handling, arbitrary graph identity, or unbounded JS stack depth); `Lean.Expr`
  view drops metadata; closed library adapters own their own semantic
  invariants and inverse laws. See
  [benchmarks/NATIVE_CODECS.md](../../benchmarks/NATIVE_CODECS.md) for codec
  cost analysis and [IRPKG_FORMAT.md](IRPKG_FORMAT.md#validation-and-trust-limits)
  for trust boundaries.
