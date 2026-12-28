# JSON-safe generated value codecs

*Experimental* ([SUPPORT.md](../SUPPORT.md)). The `json-safe-v1` wire
representation reuses the compiler-owned native descriptors, constructor
layouts, recursive scopes, and value mappings used by `call`, changing only the
leaves that ordinary JSON cannot preserve. Ordinary `call` invocations retain
their native JS values. Use matching runtime and SDK assets
([IRPKG_FORMAT.md](../reference/IRPKG_FORMAT.md),
[RESOURCE_BUNDLES.md](../reference/RESOURCE_BUNDLES.md)).

## Encode in Lean, construct typed values in VIR

Import the generators at meta time and their pure support at runtime:

```lean
module
public import Vir.Package.JsonSafeWriter
public import Vir.Package.JsonSafeReader
meta import Vir.Compiler.Interface.JsonSafeWriter
meta import Vir.Compiler.Interface.JsonSafeReader
public meta import Vir.Attributes
public section

namespace Preview
structure Document where
  title : String
  count : Nat
  bytes : ByteArray

run_elab Vir.Interface.JsonSafeWriter.generate `Preview.encode (Lean.mkConst ``Document)
run_elab Vir.Interface.JsonSafeReader.generate `Preview.decode (Lean.mkConst ``Document)

@[vir_export] def accept (document : Document) : Nat := document.count
end Preview
```

Pass the full target name to each generator even inside a namespace.
`Preview.encode : Document → String` traverses the typed value directly on the
native server without a `Lean.Json` graph or `ToJson` instance (numeric
formatting is fixed by the codec, not `ToString`). On the JS client, parse once
and call with `callWith` (available on both `runtime` and `createProgram`):

```js
const document = JSON.parse(response.result);
const count = runtime.callWith(
  { argumentRepresentation: "json-safe-v1" },
  "Preview.accept",
  document,
); // bigint (result uses default "native" representation)
```

`argumentRepresentation` (applies to all arguments) and `resultRepresentation`
default to `"native"`. Reference results must stay `"native"`. Selected domains
are validated before lowering or invocation even on empty collections.

## Read published JSON in native Lean

`Preview.decode : Lean.Json → Except String Document` parses `Lean.Json`
directly on the native server (e.g. `Lean.Json.parse text >>= Preview.decode`
with `Lean.Data.Json.Parser`; no JS/Wasm or `FromJson` needed).

- Shares the exact closed-type, constructor, computed-field (`Lean.Name` hash),
  and library-adapter plan with both writers. Checks `Char` scalar validity and
  `Fin` bounds before constructing proofs.
- **Invariants:** A private constructor alone does **not** enforce hidden
  invariants during decoding—register a closed library adapter below.
- **Exact keys:** Rejects extra/missing keys (e.g. `{"kind":"none","value":null}`
  is invalid) and returns the first error with a JSON path such as
  `$.records[1].snd.kind`. `Lean.Json` fields pass through unchanged.

## Wire values

Records, variants, tagged `Option`s, enums, booleans, and sequences keep their
compiler-selected shapes ([JS_VALUES.md](../reference/JS_VALUES.md)); only
these leaves change:

| Lean value | JSON-safe value |
| --- | --- |
| `Nat`, `Int`, `UInt64` | Canonical decimal `string` (no whitespace, `+`, exponent, leading zeros, or `-0`; only `Int` allows `-`) |
| `UInt8`, `UInt16`, `UInt32` | Integer `number` in range |
| `Unit` | `null` |
| `ByteArray` | Array of integers in `0..255` |
| `String` | `string` |
| `Lean.Json` | Native JSON tree in both representations |

Example: `{ kind: "none" }`, `{ kind: "some", value: { kind: "none" } }`, and
`{ kind: "some", value: null }` (`some ()`) all remain distinct through JSON.

**Excluded from `json-safe-v1`:** `Float`, `FloatArray`, native-server `USize`
(the browser host codec accepts wasm32 `USize` numbers), handles/callbacks,
`Lean.Expr`, records with inherited subobjects, and mutual inductives.

## Validated library construction

Computed constructor operations (such as `Lean.Name`'s cached hash) are emitted
as private pure call-table entries. Library authors can register custom closed
rules via `Vir.Interface.registerClosedLibraryAdapter` from
`Vir.Compiler.Interface.LibraryAdapters`:

```lean
-- Both helpers must be compiled safe, monomorphic definitions.
-- decode : Wire → Except String Source
-- encode : Source → Wire
run_meta do
  Vir.Interface.registerClosedLibraryAdapter
    (Lean.mkConst ``Source) (Lean.mkConst ``Wire) ``decode ``encode
```

- Persistent across imports for the exact closed `Type 0` object-backed type
  (applies to both native and `json-safe-v1` calls). Cannot replace primitives,
  handles, callbacks, or fixed codecs (`Array`, `List`, `Option`, `Prod`,
  `Except`, `Char`, `Fin`, `Lean.Json`).
- Both helpers must be public safe definitions (use public wrappers over
  private internals). Conflicting imported rules fail regardless of import
  order; identical rules deduplicate; recursive adapter wire cycles are
  rejected.
- **Library ownership:** Map adapters should use public insert/iterate APIs to
  preserve ordering/balance invariants. VIR checks helper types and ABI, not
  encode/decode round-trip inversion.
- `Char` (rejects surrogates and `≥ 0x110000`) and literal-bound `Fin n`
  (`0..n−1`) are validated explicitly despite proof erasure.

## Structured `Lean.Json` replies and Lean-side `Js.decode?`

When JSON is already parsed by the host (`RpcSession.callWithOptions` or
`fetch().then(r => r.json())`), derive `Vir.ToJsonSafe` on the server
(`public import Vir.Package.JsonSafe` +
`meta import Vir.Compiler.Interface.JsonSafeDeriving`), return `Vir.toJsonSafe`,
and derive `Js.FromJsonSafe` in the browser (`public import Vir.Js`) to decode
`Js.Any` inside `RuntimeM` via `Js.decode?` (wire mismatches return
`Except.error`; operational errors propagate through `RuntimeM`). See
[Infoview structured replies](INFOVIEW.md#structured-typed-replies) and
[Data boundaries](DATA_BOUNDARIES.md#sharing-types-across-the-lsp-widget-boundary).

- `Vir.Package.JsonSafe` provides built-in `Vir.ToJsonSafe` instances for all
  supported wire primitives plus `Array`, `List`, `Option`, `Prod`, and
  `Except`. By contrast, `Js.FromJsonSafe` only ships built-in `Array` and
  `List` combinators, so concrete browser target types (including `Item` inside
  `Js.Lazy Item`) must derive `Js.FromJsonSafe` or use
  `Vir.Interface.JsonSafeDecoder.generate`.
- Supports non-mutual single-inductive recursion and requires distinct wire
  keys within each record/constructor payload. Named codecs:
  `Vir.Interface.JsonSafeWriter.generateJson` (server) and
  `Vir.Interface.JsonSafeDecoder.generate` (browser).
- **`Lean.Json` fields:** Accept `null`, booleans, finite numbers, Unicode
  strings, dense arrays (including cross-realm), and plain objects whose
  prototype is the runtime realm's `Object.prototype` or `null` (preserving own
  `"__proto__"` keys; cross-realm objects from another iframe must be copied or
  given a `null` prototype). Cycles and unpaired surrogates fail. Numbers round
  through JS `Number` precision—use typed `Nat`/`Int` fields for exact integers.

### Deferred client fields

A browser-only client projection can declare `Js.Lazy Item`,
`Js.Lazy (Array Item)`, `Array (Js.Lazy Item)`, or `Js.Any` with
`deriving Js.FromJsonSafe` to retain the exact JS value and decode on demand
via `item.decode?` (or `item.toAny`). Required fields must still be present;
the server writer derives from the full pure type; retained handles stay local
to the current runtime.

## Qualification

Maintained checks: `npm run test:interface`, `npm run test:writer:native`,
`node tests/runtime/library-adapter-imports-smoke.mjs`, and
`node tests/runtime/cast-typed-rpc-smoke.mjs` (requires built Wasm in
`web/public/`; see [HARNESS.md](../HARNESS.md#smallest-useful-check)).
