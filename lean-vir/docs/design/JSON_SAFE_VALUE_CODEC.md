# JSON-safe generated value codecs

The JSON-safe representation reuses the compiler-owned native descriptors,
constructor layouts, recursive scopes and value mappings used by `call`.
It changes the leaves that ordinary JSON cannot preserve. It is an explicit
application boundary: ordinary calls retain their native JavaScript values.

This implementation is experimental. It uses manifest 17 and resource
compatibility 24. Applications need a matching published runtime and SDK
for the standard resource workflow.

## Encode in Lean, construct typed values in VIR

Import the generator as a meta dependency and its pure support as a runtime
dependency. Generate a named typed writer from a closed source type:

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

Pass the full target name to each generator, even inside a namespace.
In this example, passing `encode` alone would create a writer at the root.
Codecs in different namespaces can share a short name. Each calls its own
traversal helpers.

`Preview.encode : Document → String` can run on the native server. It traverses
the typed value directly and builds JSON text without a `Lean.Json` graph or a
`ToJson` instance. The generator shares the normal classifier and selected
constructor shapes; it does not infer a wire schema from JSON instances.
Generated traversal helpers are private and are not application exports.
Their types are closed using the classifier's permitted reductions, including
inside container type arguments; unresolved field dependencies fail before
helper emission. Numeric formatting is fixed by
the codec implementation and does not use application `ToString` instances.

The existing JSON-RPC String envelope can carry this text unchanged. On the
client, parse it once and select JSON-safe arguments on the normal typed call:

```js
const document = JSON.parse(response.result);
const count = runtime.callWith(
  { argumentRepresentation: "json-safe-v1" },
  "Preview.accept",
  document,
); // bigint, because the result uses the default native representation
```

`createProgram` returns a facade with the same `callWith` method and its usual
root-export restriction. Options contain only `argumentRepresentation` and
`resultRepresentation`. Both default to `"native"`; the argument setting applies
to all arguments. Select `resultRepresentation: "json-safe-v1"` when the returned
JS value must itself be JSON-safe. A reference result must keep `"native"`.
The native profile is the ordinary JavaScript representation: BigInt integers,
undefined Unit, Uint8Array bytes and instance-bound references.

The complete selected domains are checked before argument construction or
invocation, even when the actual collection is empty. Conversion then uses the
existing consuming call ABI, rollback on lowering failure and handle lifetimes.
Each runtime caches plans by admitted immutable pair identity and conversion
policy. Conversion follows the normal constructor plan directly.

## Read published JSON in native Lean

The example above generates `Preview.decode : Lean.Json → Except String Document`.
After importing `Lean.Data.Json.Parser`, read a file with
`Lean.Json.parse text >>= Preview.decode`. A server that already has a
`Lean.Json` value can pass it directly. This path requires no JS runtime,
Wasm assets or `Lean.FromJson` instance. For a live `Js.Any` in a widget,
use `Js.decode?` instead.

The native reader and both writers share one plan for closed types, field
names, recursive constructors and registered library adapters. The reader
constructs Lean values using their constructors, including private constructors
and computed fields such as the cached hash of a `Lean.Name`. It checks
`Char` scalar validity and `Fin` bounds before constructing their proofs.
A private constructor alone does not enforce invariants during decoding.
If a type relies on hidden invariants, register a library adapter that checks
them before constructing a value. The reader decodes the adapter’s wire type
first and propagates any error returned by its decoder.

Like the JavaScript decoder, the native reader requires exactly the declared
keys for each record and constructor. For example, `{"kind":"none","value":null}`
is invalid because `none` has no payload. An unknown
constructor, a malformed field or a failed adapter returns the first error
with a path such as `$.records[1].snd.kind`. A missing key points to that
key. An input of the wrong shape points to the containing value itself.
A `Lean.Json` field passes through unchanged. Check application invariants
such as uniqueness of record keys after decoding.

## Wire values

Records, variants, tagged Options, enums, booleans and sequences keep their
compiler-selected shape. Only the following leaves change:

| Lean value | JSON-safe value |
| --- | --- |
| Nat, Int, UInt64 | Canonical decimal String |
| UInt8/16/32 | Integer Number in range |
| Unit | Exactly `null` |
| ByteArray | Array of integer Numbers in 0..255 |
| String | String |
| Lean.Json | Native JSON tree in both representations |

Canonical decimals have no whitespace, plus sign, exponent, leading zeros or
negative zero. Only Int accepts a negative sign. Large integers never pass
through Number. Byte conversion uses the native leaf buffer directly; it does
not materialize a complete BigInt/undefined/Uint8Array graph.

For example, these constructor distinctions survive ordinary JSON:

```js
{ kind: "none" }
{ kind: "some", value: { kind: "none" } }
{ kind: "some", value: null } // some ()
```

The host codec supports wasm32 USize Numbers. The pure Lean writer excludes
USize because a native-server value needs an explicit checked wasm32 range rule.
Floats, `FloatArray`, opaque references, callbacks and specialized Expr views are excluded
from the JSON-safe domain. The browser decoder also accepts the passthrough
fields described below. The pure codecs require records without inherited
subobjects. Unsupported domains fail generation or binding. Ordinary native
calls keep their existing scope.

## Validated library construction

Some types require more than filling their stored fields. The compiler retains
recognized computed constructor operations, including Name's cached hash, as
private pure call-table entries. Construction invokes those operations through
the existing owned-object ABI instead of copying a raw representation with
missing invariants. These entries cannot be called through the application
export map.

Library authors can register a closed construction rule using
`Vir.Interface.registerClosedLibraryAdapter` from
`Vir.Compiler.Interface.LibraryAdapters`:

```lean
-- Both helpers must be compiled safe, monomorphic definitions.
-- decode : Wire → Except String Source
-- encode : Source → Wire
run_meta do
  Vir.Interface.registerClosedLibraryAdapter
    (Lean.mkConst ``Source) (Lean.mkConst ``Wire) ``decode ``encode
```

Registration is persistent across imports and selects the exact closed source
type. Both helpers must be public definitions visible to importing modules.
Use public wrappers when the implementation should remain private. Source and
wire must be object-backed Type-0 domains. Rules cannot replace primitive,
resource, reference or callable boundaries, or the fixed codecs for
`Array`, `List`, `Option`, `Prod`, `Except`, `Char`, `Fin`, and `Lean.Json`.
The rule applies to that closed type throughout the compiled boundary, in both
native and JSON-safe calls.
Function-type aliases and implicit helper arguments retain their validated
contract; generated helper calls supply the argument explicitly.
Conflicting imported rules fail when the source type is classified or registered;
identical repeated rules are accepted. Import order never selects a winner.
Recursive adapter wire domains are currently rejected; each wire domain starts
a fresh closed recursive scope, while the active adapter path is retained to
detect cycles across multiple rules.

A map rule should use the library's public insertion and iteration operations.
That establishes ordering, balance and size rather than accepting unchecked raw
tree nodes. The application/library owns the rule's semantic choices, including
key validity and duplicate handling. VIR checks helper types and the emitted
private ABI; it does not prove that encode and decode are inverse functions.

The current producer also recognizes Char and literal-bound Fin fields. Explicit
mapping checks preserve Unicode scalar validity and exact natural bounds despite
proof erasure. Char permits NUL, astral scalars and noncharacters, but rejects
surrogates and values at or above 0x110000. Fin100 accepts exactly 0..99. These
checks apply to native and JSON-safe conversion, including packed fields.
Arbitrary proof-bearing domains remain unsupported; erased storage is not a
proof of a value invariant.

## Structured `Lean.Json` replies and Lean-side `Js.decode?`

When the transport already frames and parses JSON (such as Infoview's
`RpcSession.callWithOptions` or `fetch().then(r => r.json())`), use
`Vir.toJsonSafe` on the server and derive `Js.FromJsonSafe` in the client.
Inside `RuntimeM`,
`Js.decode? (α := T) reply` materializes the already-parsed `Js.Any` value
without JSON-in-JSON escaping or Wasm JSON parsing: wire/adapter mismatches
return `Except.error`, while operational errors propagate through `RuntimeM`.
See [Infoview structured replies](../guides/INFOVIEW.md#structured-typed-replies)
for the complete server/client snippet and
[Data boundaries](../guides/DATA_BOUNDARIES.md#sharing-types-across-the-lsp-widget-boundary)
for the current symmetry scope.

Writer generation requires distinct wire keys within a record or constructor
payload. The generated writer and browser decoder support recursion within
a single inductive definition. Use non-mutual types in shared widget protocols.

Import `Vir.Package.JsonSafe` for built-in writers for Unit, Bool, String,
Char, Nat, Int, UInt8, UInt16, UInt32, UInt64, ByteArray, Fin, and Lean.Json.
Built-in Array, List, Option, Prod, and Except writers compose the instances
for their type arguments. With a writer instance for `Item`,
`Vir.toJsonSafe #[item1, item2]` and `Vir.toJsonSafe (some item)` work directly.

Use `meta import Vir.Compiler.Interface.JsonSafeDeriving` at native deriving
sites (ordinary `import` in files without `module`). Import `Vir.Js` for
browser deriving.

For named codecs, use `JsonSafeWriter.generateJson` on the server and
`JsonSafeDecoder.generate` in the browser. The streaming writer
`JsonSafeWriter.generate` follows declaration order for object keys. Compare
its parsed JSON with the structured writer output, since `Lean.Json.compress`
sorts object keys.

A `Lean.Json` field uses ordinary JSON values in both `call` and `callWith`.
The structured writer inserts the field directly. The text writer compresses
it as JSON. Lowering accepts null, booleans, finite numbers, Unicode strings,
dense arrays (including cross-realm arrays), and plain objects whose prototype
is the runtime realm's `Object.prototype` or `null` (cross-realm objects from
another iframe must be copied into the runtime realm or given a `null`
prototype). Own enumerable string keys, including
`"__proto__"`, are preserved. Cycles, unpaired UTF-16 surrogates, and values
outside that domain yield conversion errors. Each finite JS number becomes
the exact Lean decimal denoted by its shortest JS spelling. Both signs of zero
use a zero mantissa and exponent. Lifting a Lean decimal rounds to a JS Number and
rejects overflow. Use a typed Nat or Int field to preserve integers beyond
the precision of JS Number over parsed JSON.

### Deferred client fields

A client-only projection can declare a field as `Js.Lazy Item` or
`Js.Lazy (Array Item)` to retain the exact JS value and defer all decoding of
that subtree. With `Array (Js.Lazy Item)`, the decoder reads the array and
retains each element without inspecting it. Call `item.decode?` inside
`RuntimeM` with a `Js.FromJsonSafe Item` instance when the value is needed,
or `item.toAny` to access the exact JS value. A `Js.Any` field also retains
its input verbatim. Required fields still have to be present.

Use passthrough fields in a browser projection with `deriving Js.FromJsonSafe`.
The pure writer and JSON-safe `callWith` reject handles. Derive the writer
on the full server type and the decoder on the client projection of the same
wire shape. Handles remain local to the current runtime.

## Qualification

Codec preparation resolves closed helper types, recursive owners,
and library adapters before emission; unsupported domains fail closed without
emitted declarations. Maintained checks (`npm run test:interface`,
`npm run test:writer:native`, `tests/runtime/library-adapter-imports-smoke.mjs`,
and `tests/runtime/cast-typed-rpc-smoke.mjs`) verify closed-helper preparation,
adapter conflict/cycle rejection, wire mismatches, recovery, and end-to-end
materialization on both Wasm profiles. Measure server encoding, payload size,
client parsing/construction, and rendering separately for each consumer.
