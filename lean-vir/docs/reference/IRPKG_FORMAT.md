# IR Package Format

`.irpkg` files are the local binary packages loaded by the WASM shim. The
format is internal to this repository. This reference owns the binary envelope,
embedded manifest and package-set descriptor. [Packages](../guides/PACKAGES.md) explains
generation and loading; [JS_API.md](../guides/JS_API.md#calls-and-manifest) owns caller
value shapes and [OBJECT_ABI.md](OBJECT_ABI.md) owns pointer layout/ownership.
The binary header is authoritative for the package format version; embedded
`metadata.packageFormatVersion` must match it.

## Package-set descriptor

A composable module build does not introduce another binary format. Its
`lean-vir-ir-package-set` version-2 JSON descriptor lists dependency `.irpkg`
members in the dependency-first order reconstructed from Lean's loaded module
graphs and the public root member last. Every listed member independently owns
its declarations and initializer metadata and uses the format documented
below; the root's embedded interface manifest is the public manifest for the
aggregate runtime.

The version-2 descriptor has this shape:

```json
{
  "format": "lean-vir-ir-package-set",
  "version": 2,
  "packages": [
    {
      "module": "MySlides.Support",
      "role": "dependency",
      "path": "Runtime.parts/0.irpkg",
      "byteLength": 12345,
      "sha256": "0000000000000000000000000000000000000000000000000000000000000000"
    },
    {
      "module": "MySlides.Runtime",
      "role": "root",
      "path": "Runtime.irpkg",
      "byteLength": 67890,
      "sha256": "1111111111111111111111111111111111111111111111111111111111111111"
    }
  ]
}
```

`packages` must be non-empty. Every entry has a non-empty, unique `module` and
`path`; every entry except the last has role `dependency`, and the last has
role `root`. Each positive `byteLength` and lowercase `sha256` binds that entry
to its exact package bytes. Paths are normalized, same-directory-relative
paths: absolute URLs, parent traversal, query strings, fragments, backslashes,
and percent escapes are rejected. The loader validates the complete structure
before fetching members, then verifies every length and digest before loading
the set. Before Wasm instantiation, it also parses each member and requires the
embedded `metadata.packageSetMember` module and role to match the corresponding
descriptor entry. Raw byte-array loads enforce the same embedded identity and
dependency-first/root-last order.

JavaScript treats `module` as an opaque identity emitted by Lean's
`Name.toString`; it does not attempt to duplicate Lean's Unicode and quoted-name
parser. Module identities are never converted into package paths.

Dependency shard filenames are ordinal identities (`0.irpkg`, `1.irpkg`, ...),
while the descriptor carries the Lean module identity. This keeps filesystem
escaping out of module names and makes bytes reproducible across checkout
locations. Each member manifest also records `metadata.packageSetMember` with
its module and `dependency` or `root` role. Dependency members have no public
targets. A compiled-module root has the stable target `{ "module": ..., "mode":
"markedModule" }`. Other compiled-module target modes are rejected for these
roots. Live snapshot roots use `marked` with document provenance; neither path
supports a source-loader fallback. All members in a set must record the same
package/manifest versions and exact Lean version, toolchain, and git hash.

See [Packages](../guides/PACKAGES.md#build-a-module-package-set) for producing/publishing
a module set and [the JavaScript API](../guides/JS_API.md#module-package-sets) for loading
one.

Package format 14 keeps a fixed little-endian envelope for section lookup and
version checks. The binary tables and declaration payloads use shortest-form
unsigned LEB128 for counts, lengths, indices and IR integer operands. Each
u32 varint is bounded to five bytes and each u64 varint to ten bytes. Tags
and booleans occupy one byte. All current IR integer operands are nonnegative,
so the wire schema has no signed field requiring SLEB128.

## Header

| Field             | Encoding | Meaning                                                    |
| ----------------- | -------- | ---------------------------------------------------------- |
| magic             | string   | Must be `lean-vir-ir-package`.                             |
| package format    | u32      | Currently `14`.                                            |
| declaration count | u32      | Number of declaration entries in the declarations section. |
| section count     | u32      | Number of section directory entries.                       |

The envelope magic and manifest text use a fixed little-endian u32 byte
length followed by UTF-8 bytes. Other binary string values use table indices.

## Section Directory

Each section directory entry is:

| Field       | Encoding | Meaning                                             |
| ----------- | -------- | --------------------------------------------------- |
| kind        | u32      | Stable section kind.                                |
| offset      | u32      | Absolute byte offset from the start of the package. |
| byte length | u32      | Payload byte length.                                |

The loader requires exactly one of each current section kind:

| Kind | Name                | Payload                                                             |
| ---: | ------------------- | ------------------------------------------------------------------- |
|    1 | `declarations`      | Encoded Lean IR declaration entries. The count lives in the header. |
|    2 | `initGlobals`       | Encoded array of initializer global mappings.                       |
|    3 | `hostImports`       | Encoded array of package-owned host import metadata.                |
|    4 | `exportSummaries`   | Encoded array of direct export call summaries.                      |
|    5 | `interfaceManifest` | FNV-1a-64 checksum followed by the encoded JSON interface manifest. |
|    6 | `strings`           | Count and length-prefixed UTF-8 entries.                            |
|    7 | `names`             | Count and prefix-linked Name nodes.                                |

The manifest payload starts with the checksum's low and high halves as two
little-endian `u32` values, followed by the usual length-prefixed UTF-8 string.
The checksum covers that string's exact UTF-8 bytes.

The directory requires known, unique section kinds whose bounded,
non-overlapping payloads begin after the complete header and directory.
Each section decoder also rejects trailing bytes. The runtime separately validates
the manifest checksum, embedded schema, and package-set identities. The checksum
detects corruption of the manifest bytes, not agreement with other sections;
it is not an authenticity boundary because an IR package already contains
executable code.

## Interning and declaration records

The string table has zero-based indices. Each entry is a ULEB128 u32 byte
length followed by that many UTF-8 bytes. Length delimiting preserves
embedded zero bytes. The table covers binary Name components, IR string
literals, wide natural values and host-import target strings. The manifest
remains independent JSON so JavaScript can read it without decoding the IR.

Name index zero denotes the implicit anonymous root. The name table count
excludes that root. Each explicit node stores a string or numeral tag, an
earlier Name index for the parent, and either a string index or an encoded
natural. A natural, including an IR numeral literal, uses ULEB128 u64 for
its value plus one. Zero marks an interned canonical decimal string for a
value of at least `2^64 - 1`. The encoder assigns indices in encounter order
and stores each prefix before any child that uses it. No table is shared
between package-set members.

Each declaration record stores a Name index, a Boolean and optional boxed
base Name index, its declaration tag, and a ULEB128 u32 payload length.
The payload starts with its IR parameter array and result type. A function
continues with its body; an extern ends after the result type. The declaration
section contains exactly the number of records in the envelope.

## Call effects

The host record stores name and target indices, arity, erased prefix count
and a one-byte effect. An export summary stores its name index, effect,
argument count and boxed-boundary flag.

| Tag | Manifest effect | World arguments | Error payload |
| --- | --- | --- | --- |
| 0 | `pure` | 0 | None |
| 1 | `io` | 1 | `IO.Error` |
| 2 | `runtime`, `dom`, `react` | 1 | `RuntimeFailure` |

The loader checks each top-level tag against the manifest before
initialization. Unknown tags fail decoding. For a closure, the signature
in the manifest supplies its effect just as it supplies argument and result
types. The runtime validates the label and caches the tag in the call plan.
The closure ABI rejects unknown tags. Correctness of a valid signature
with respect to the IR relies on the supported compiler.

## Load and first lookup

Wasm validates the directory, table encodings and references, declaration
headers and exact payload bounds, extern signatures, and initializer,
host-import and export-summary records during append. Preparation still
checks aggregate declaration indices, native availability, host wrappers and
call slots. The manifest agreement check still precedes initializers.

The runtime owns a copy of the encoded declaration section for each member.
It decodes an interpreted declaration's signature and body on its first
lookup and caches the resulting Lean declaration until package reset.
Untouched function payloads incur no IR AST construction. Body-level errors
such as an invalid type, tag, frame identifier, table reference or trailing
byte are detected at that lookup. A malformed reached function raises a
diagnostic naming the declaration and retires the Wasm instance through
the interpreter's ordinary exception path. This includes lookups made by
initializers. Structural errors found before initialization still fail the
transaction and allow a fresh installation in the same instance.

## Manifest and binary agreement

The export-summary array order is the structural call identity used by
`vir_resolve_call_export`. JavaScript resolves all public keys for a manifest
export to that export's array index, so escaped dots and string-versus-numeric
name components are never recovered by parsing `Name.toString` output. The
runtime also calls `vir_validate_package_contract` between prepare and finish:
one transient binary projection of the validated manifest is compared with the
decoded call tables. It checks ordered export names, argument counts, IO and
boxed-boundary flags, and ordered host-import names, targets, arities,
erased-prefix counts and IO flags. Manifest 10 compares canonical structural
name keys. The current loader does not accept older manifest schemas or
display-name fallback contracts.
The contract compares structural keys rather than reparsing display names.
Recomputing a manifest checksum
cannot bypass this comparison. Detailed interface types and effect labels are
not independently stored in those tables and remain producer-owned metadata;
this check does not authenticate a package or prove its IR implements its types.

## IR tags and decoded ownership

Decoded Lean objects are runtime-owned, not views into the package bytes.
Package IR constructor helpers consume owned child references, and the decoded
package owner releases the complete graph both when a later section fails and
when the package state is cleared.

Package `Name` tags and IR declaration payload tag values live in
`Vir/Package/IRTags.lean`. The mapping in
`scripts/native/ir-codec-tags.mjs` generates
`build/generated/wasm/package/package_ir_tags.h`. Name indices are shared by the
declaration, initializer-global, host-import, and export-summary sections; the
other generated tag groups are specific to IR declarations.

These assignments are part of the format-14 wire contract; incompatible changes
require a new `packageFormatVersion`. IR type tags `10` and `11` remain reserved
for unsupported `Lean.IR.IRType.struct` and `Lean.IR.IRType.union` cases.
After editing the Lean constants or enum mapping, run `npm run generate:ir-codec-tags`, then
`npm run check:ir-codec-tags`.

Shared tags do not eliminate field-order or object-layout coupling: the Lean
encoder and native decoder must agree on both. The decoder's constructors and
reference-counting behavior must also match the pinned upstream IR layouts.

The native decoder reconstructs `DeclInfo` frame bounds from every variable and
join-point identifier in a declaration's parameters and body, including nested
alternatives and join-point parameters. Identifiers are positive, one-based
indices. Bounds reset for each declaration and are not duplicated in the wire
format; the interpreter receives `sorryDep? = none`, `maxJp` and `maxVar` in the
pinned compiler's field order.

## Embedded manifest

The generator embeds the manifest and its complete interface-pair table in section 5. Its
[`Manifest.Encode`](../../Vir/GeneratePackage/Manifest/Encode.lean) encoder emits:

| Record | Fields |
| --- | --- |
| Manifest | `version`, `artifact: "lean-vir-ir-package"`, `metadata`, required `interfaces`, `exports`, optional private `codecOperations`, `hostImports`, `diagnostics`. |
| Metadata | `generator`, `packageFormatVersion`, `manifestVersion`, `leanVersion`, `leanToolchain`, `leanGithash`, `targets`, optional `packageSetMember: { module, role }`. |
| Target | Exactly one origin field: compiled `module` or live-snapshot `source`; plus `mode`, `roots`, `resolvedRoots`. Source is document provenance, not a source-loading request. |
| Export | full Lean call key `entry`, structural `nameKey`, diagnostic `source`, `args`, `result` interface index, `effect`, Boolean `startup`. Each argument is `{ name, type: <interface index> }`. |
| Host import | `slot`, display `name`, structural `nameKey`, `source`, JS `target`, `boundary`, IR `arity`, `erasedPrefixArgs`, `args: [{ name, type: <interface index> }]`, `result` interface index, `effect`. |
| Diagnostic | `name`, `source`, `reason`. |

Interface indices are package-local u32 positions in `interfaces`. Admission
resolves them to complete pairs in the runtime manifest; see
[interface descriptors](#interface-descriptors) for that distinction.

Every export carries an explicit Boolean `startup` field. Volatile generation
time is omitted from embedded metadata; only the adjacent Markdown report
records wall-clock generation time.

Version 11 retires export `id`, export `jsName`, and the `exportsByName` runtime
facade. Each full Lean `entry` is the sole public call key; provider identifiers
retain their meanings. Manifest 12 places constructor spellings in the selected
value interface rather than on native constructor metadata.

Version 10 retired the dedicated numeric List/Option/Prod categories. Option
and List use compiler-derived generic constructor layouts, Prod uses a generic
structure layout, and `{ ref: depth }` carries a lexical reference through
aggregate scopes. Version 12 represents native layout and selected JavaScript
mapping as a `{ native, value }` pair. Version 9 added `nameKey` to exports and
host imports. It is the machine identity
compared with the independently decoded binary Name. The full Lean `entry`
selects the public callable; native dispatch uses its structural identity.
Host import `name` is diagnostic display text. The runtime independently checks arity, effect,
boxed-boundary requirements and host targets.

`Vir.nameKey` defines root-to-leaf component encoding: a string component is
`s` followed by lowercase hexadecimal UTF-8 bytes and `/`; a numeral component
is `n` followed by canonical decimal digits and `/`. Anonymous is the empty key;
an empty string component is `s/`. Thus string `"1"` (`s31/`) and numeral `1`
(`n1/`) differ, as do a dotted component and multiple components. Both the key and the binary
name table support arbitrary natural numerals. Native registry lookup uses
the same key.

JavaScript validates the key grammar and UTF-8 before it sends the contract to
Wasm. The pinned Wasm decoder derives the canonical key from its decoded Lean
`Name`; the contract succeeds only when those structural identities agree.
These checks use structural keys rather than parsing display names.

Manifest 17 is the only supported schema. The current SDK contract is runtime
ABI 5 with package format 14, so regenerate `.irpkg` members and descriptors
with the manifest-17 generator and install the matching JavaScript and Wasm SDK
artifacts together when the generator or runtime revision changes.
See the [version definitions](../../Vir/Package/Format.lean) in Lean.

The modes are `explicit`, `packageOnly`, `all`, `marked` and `markedModule`.
`explicit`/`packageOnly` require nonempty `roots`; other modes require `[]`.
`roots` and `resolvedRoots` contain unique normalized names. Compiled marked
selection uses `markedModule` and requires `module`; live marked selection
uses `marked` with `source`. These are the only accepted target spellings.

`effect` is one of `pure`, `runtime`, `io`, `dom` or `react`, preserving
source-level classification for tooling. Binary export/host summaries carry
the corresponding [call effects](#call-effects). Nested closures use
their own signature effects. These effects are synchronous.

### Host import boundaries

Host slots are zero-based u32 indices in package-member append order. Each
import supports up to 15 JavaScript value arguments. IR arity also counts
leading erased type and proof arguments and the final IO world argument.
`erasedPrefixArgs` records the leading erased arguments. During preparation,
the loader checks these counts and replaces each host extern with an IR wrapper
that calls a fixed dispatcher with the global slot and the value arguments.
Use an explicit `Unit` argument or an effectful result for a declaration
that would otherwise have zero IR parameters. Boundary labels are:

| Boundary | Accepted interface |
| --- | --- |
| `hostResource` | Top-level `Unit`, `Bool`, `Float` and `Js`/nullable resources. Callback parameters and results use the same value types. |
| `explicitConversion` | A named `@[vir_js_explicit_conversion]` operation between exactly one `Js` resource and one ordinary supported Lean value. |
| `objectHandle` | The `js.leanRef` / `js.leanRef.value` boundary for opaque retained Lean objects. |

Host attributes and generation share typed signature/boundary validation;
generation checks each host import's value and IR arity. See
[the generator](GENERATE_PACKAGE.md#shared-interface-analysis) for that split
and [host bindings](HOST_BINDINGS.md) for authoring and lifetime rules.

## Interface descriptors

This is the authoritative current manifest contract. The compact
[TypeScript grammar](../design/native-value-interfaces.ts) spells its field types;
[design rationale](../design/NATIVE_VALUE_INTERFACES.md) explains the representation
and sharing decisions without defining another format.

The manifest stores complete `{ native, value }` pairs once in the required
`interfaces` array. Exported and imported arguments retain their parameter names
as `{ name, type: <index> }`; an entry result is an index. Indices are package-local
nonnegative u32 positions in that array. A package with no callable surface can
have an empty table. The compiler derives native facts and a default mapping together.
Native field types and storage live in compiler metadata. The value interface
selects a JavaScript representation and refers to those fields without
duplicating their types or physical layout.

This reference specifies admitted shapes, including metadata used by the
experimental structural converter. Official support follows the
[support scope](../SUPPORT.md); accepting a descriptor does not extend that
promise. Pair validation happens at manifest admission. Optional conversion
binds admitted pairs into cached codecs; ordinary calls and opaque reference
passage do not require structural conversion.

Admission validates each table entry as a closed pair, then resolves callable
indices to those pair objects. Runtime-facing manifests omit the table and have
resolved argument/result pairs. Multiple uses share immutable descriptor identity
and the per-runtime codec cache. The wire input remains unchanged; no expanded
descriptor copy is made for each use. Inline callable-root pairs are rejected.

Table entries contain no references to other table entries. Nested `{ ref: depth }`
values refer exclusively to enclosing constructor scopes inside that pair.
Moving an entire closed pair preserves those depths; nested open fragments are
not extracted or interned. Expected signatures compare resolved complete shapes,
independently of local table numbering and parameter display names.

The sharing key is the complete conversion encoding, not declaration name or
Lean type equality. Instantiated fields, layouts and selected mappings participate;
phantom/erased parameters may yield equal encodings. This does not make package
indices usable as nominal types, declarations or runtime values.

```text
BoundaryInterface = { native: NativeDescriptor, value: ValueInterface }
DescriptorRef     = NativeDescriptor | { ref: depth }
NativeDescriptor  = { type: NativeType, metadata?: CompilerMetadata }
```

`depth` is a nonnegative lexical reference into enclosing constructor metadata.
It is not a native type, JavaScript value or declaration-name lookup. Recursive
value positions use `{ tag: "recursive" }` and bind to the corresponding
native reference.

Admission additionally requires:

- Counts, table indices, field positions and lexical depths are u32 values.
  Constructor and field names are nonempty and unique within their tables.
- Stored object/usize slots are in range, unique and fully covered. Scalar
  locations have sizes 1/2/4/8, stay within storage and do not overlap; compiler
  padding is permitted. Packed types match their physical widths after following
  erased identity wrappers. Valid storage does not establish codec capability.
- Constructor, array and callable metadata forms are mutually exclusive.
  Every constructor table introduces one lexical owner; arrays preserve the
  enclosing scope and callable signature positions start fresh closed roots.
- Record paths cross single-constructor objects, cover every native field and
  do not overlap. Variant/enum mappings cover constructor order, have unique
  spellings and match payload arity. Linked sequences have an immediate nil,
  an object cons with two object fields, and a recursive tail at depth 0.
- Native/value, metadata, constructor, layout and mapping records reject unknown
  keys. Outer manifest/provenance/callable/argument/target records permit extra
  keys except expressly retired export aliases; those keys add no runtime behavior.

The compiler selects the mappings and the runtime freezes admitted pairs before
caching plans. The binder consumes these facts; actual values and conversion
capabilities are checked separately. Input own-property and numeric coercion
rules belong to the [JS API](../guides/JS_API.md#calls-and-manifest).

### Generated-codec metadata

The record-field grammar includes optional record-field `check`
rules (`unicodeScalar` and `natLt` with a canonical decimal natural `bound`),
object-constructor `operation` references, and a fourth exclusive Lean-object
metadata form: `adapter: { wire, decode, encode }`. Its selected value interface
is `{ tag: "adapted", wire: <ValueInterface> }`. The adapter's wire descriptor
starts a fresh closed recursive scope.

The exclusive `jsonOperations: { object, entries }` form
requires declaration `Lean.Json`. It selects two distinct codec operations
for object-map construction and iteration and the `{ tag: "json" }` view.
Each consumes one opaque argument and returns an opaque Lean object.

Operation references are canonical `nameKey` strings selecting pure, non-startup
entries in the optional manifest `codecOperations` array. That array uses the
same callable records and package-local interface indices as `exports`, but
does not expose application calls. Admission checks the operation references,
arity and opaque-object ABI. Computed constructors consume opaque arguments and
return an opaque object; library decoders return the admitted `Except String`
object protocol, and encoders return an opaque wire object.

This SDK uses manifest 17 and resource compatibility 24. Packages with a different
format version fail the version check. Rebuild applications with the matching
SDK and deploy its runtime alongside the regenerated packages.
The [JSON-safe contract](../design/JSON_SAFE_VALUE_CODEC.md) describes the value
representation, generator and current limits. Value validation and helper ABI
agreement do not prove application invariants or codec inverse laws.

### Native types and compiler metadata

`native.type` selects a core operation and ownership class. It does not have
separate categories for records, arrays, enums, products, options, lists,
tagged unions, functions or expressions; those are Lean objects with compiler
facts where an optional codec needs them.

| Native type tag | Additional type field | Meaning |
| --- | --- | --- |
| `nat`, `int`, `string` | — | Native integer and text operations. |
| `byteArray`, `floatArray` | — | Packed byte or binary64 array operations. |
| `unsigned` | `width`: `8`, `16`, `32`, `64`, or `"usize"` | Native unsigned integer operation. |
| `float` | `width`: `32` or `64` | Native floating-point operation. |
| `leanObject` | — | Lean-owned object; layout metadata is optional. |
| `resource` | — | JavaScript-rooted resource with its distinct release policy. |

JavaScript resources require `metadata.jsKind`. Other compiler metadata is
optional. `declaration` identifies or labels the Lean
type; `constructors` describes object layouts; `arrayElement` identifies a
compiler-confirmed native Lean array element; and `signature` describes a
callable. A signature contains native `args`, native `result` and `effect`.
Constructor, array, signature, adapter, and JSON operation facts are mutually
exclusive and require `leanObject`. Declaration identity may also accompany
primitives and resources.
Native fields and array elements hold `DescriptorRef` values. Callable
argument/result positions start closed NativeDescriptor roots, with no reference
to an enclosing aggregate. None of these facts contain JavaScript mappings.

### Constructor and field layouts

Each constructor's array position is its runtime ordinal. A constructor record
does not duplicate an ordinal or a JavaScript spelling:

| Representation | Fields | Additional data |
| --- | --- | --- |
| `immediate` | Empty array | No runtime fields; the table position is the ordinal. |
| `object` | Stored fields | `storage` counts and each field's `location`. |
| `identity` | One native field | Compiler-confirmed one-field wrapper without object-layout counts. |

`storage` contains `objectFieldCount`, `usizeFieldCount` and `scalarByteSize`.
Native fields contain `name` and `type: DescriptorRef`; stored fields also
contain a physical location:

```text
{ tag: "object", index }
{ tag: "usize", index }
{ tag: "scalar", size, offset }
```

The `index` addresses the corresponding object or usize buffer. Scalar `size`
and `offset` locate bytes within the constructor's scalar storage. These are
compiler-owned facts; consumers do not reconstruct allocation sizes from the
subset or order of visible fields. A structure's inherited parent stays a
native field with its own type, storage and location. The selected value
interface can expose inherited members as flattened JavaScript keys using
logical field paths.

### Value interfaces

`value.tag` describes the JavaScript representation emitted by the compiler.
Constructor spellings and field keys live here, not on the native constructor
table. The public runtime consumes the emitted pair; it has no alternate-view
selector. Each pair admits only its specified spelling and shape.

| Value tag | Selected JavaScript shape |
| --- | --- |
| `bigint`, `number` | BigInt or Number mapping, as determined by the native type. |
| `string`, `bytes`, `unit` | String, `Uint8Array`, or the unit mapping (`undefined`). |
| `float64Array` | Native `Float64Array` mapping for `FloatArray`. |
| `boolean` | `false` and `true` constructor ordinals. |
| `enum` | `cases` string spellings in native constructor order. |
| `record` | `fields: [{ key, path, value }]` mappings into one native constructor. |
| `variant` | `cases: [{ kind, payload, ... }]` spellings and constructor payload mappings. |
| `sequence` | An element mapping and optional linked `chain`; arrays and linked lists lift to JavaScript arrays. |
| `recursive` | Reuse the mapping bound to the referenced native descriptor. |
| `jsReference`, `leanReference` | Exact JavaScript resource and opaque Lean-object views. |
| `function` | Per-argument mappings and a result mapping, paired with native signature metadata. |
| `expr` | The explicit structural `Lean.Expr` representation. |
| `json` | A JSON value tree, paired with the dedicated `Lean.Json` metadata. |

A record or named variant field mapping has a JavaScript `key`, a logical
`path`, and a nested `value` interface. Path components index declaration-order
native fields. A path can cross inherited parent fields; these logical indices
are independent of the physical `location.index` values used to access Lean
storage. Value mappings refer to the native fields without copying their types
or layouts.

Each `variant.cases` entry aligns by position with one native constructor and
contains a JavaScript `kind` plus one payload form: `none`, `value`, or named
`fields`. Enum `cases` similarly align by position with immediate constructors.
There is no second numeric `tag` field in either table: the array position is
the native ordinal, while `kind` or the enum string is the selected JS spelling.

`sequence` lifts to a dense JavaScript array and lowers indexed Array inputs.
Input holes are read as undefined unless an inherited numeric property supplies
a value; the selected element codec must accept the value. See the
[JS input rules](../guides/JS_API.md#calls-and-manifest).
For a native Array, `metadata.arrayElement`
supplies its element descriptor. A linked traversal instead selects `nil`,
`cons`, `head` and `tail` positions through its `chain`; the codec reads their
physical layout from native metadata. The native type remains `leanObject` in
both cases. Callback `signature.args` and `signature.result` are native
descriptor references with an effect label. A `function` value interface
separately selects each argument and result mapping.

For example, the native layout and the JS view for an Option-like type are
separate parts of the same pair:

```json
{
  "native": {
    "type": { "tag": "leanObject" },
    "metadata": {
      "declaration": "Option",
      "constructors": [
        { "name": "Option.none", "representation": "immediate", "fields": [] },
        {
          "name": "Option.some",
          "representation": "object",
          "storage": { "objectFieldCount": 1, "usizeFieldCount": 0, "scalarByteSize": 0 },
          "fields": [
            {
              "name": "val",
              "type": { "type": { "tag": "nat" } },
              "location": { "tag": "object", "index": 0 }
            }
          ]
        }
      ]
    }
  },
  "value": {
    "tag": "variant",
    "cases": [
      { "kind": "none", "payload": "none" },
      { "kind": "some", "payload": "value", "value": { "tag": "bigint" } }
    ]
  }
}
```

Constructor positions supply ordinals; the `kind` strings provide the JS
spellings. The selected tagged Option mapping preserves `none`, `some none`
and `some ()` as distinct values. See the
[JavaScript value reference](../guides/JS_API.md#calls-and-manifest) for
application-facing shapes.

Top-level `Float`, `Float32`, `UInt64` and trivial wrappers over them require a
compiler-generated `_boxed` declaration for wasm32 calls. Generation includes
that companion or fails with an explicit diagnostic; it does not emit a partial
package. `Nat`, `Int`, and `UInt64` results use bigint at the JS boundary, while
wasm32 `USize` results use Number;
the [JS value reference](../guides/JS_API.md#calls-and-manifest) owns concrete shapes.

### Resources and callbacks

JavaScript values use the resource descriptor and stay in the externref lane.
The required `jsKind` selects dispatch independently of `declaration`.

| Kind | Source view and dispatch |
| --- | --- |
| `value` | `Js α` and ordinary nominal views. A host result must be synchronous and cannot be a Promise or thenable. |
| `promise` | `Js.Promise α`. The host result crosses directly without awaiting it or inspecting `then`. |
| `any` | `Js.Any`. The exact host result crosses directly, including any Promise or thenable. |
| `leanRef` | `JSL α`. The Lean-reference intrinsics require this kind on their JavaScript side. |

`Js.Nullable` and `Js.UndefinedOr` inherit `promise` or `any` from the
contained view, including through nested wrappers. A `leanRef` resource
requires a direct `JSL` view. Transparent aliases of the `LeanRef.Handle`
marker inside `Js` have the same kind as `JSL`.

Containers such as `Js.Array Js.String` describe exact native values.
Their view parameters are Lean types and add no runtime resource fields.
Nominal browser views carry their declaration in the resource descriptor.
The `Element` view crosses as the exact JavaScript element.

`leanObject` serves `Lean.Vir.LeanRef.toJSL` / `fromJSL`. Its `JSL α` handle
retains an opaque Lean value and stays distinct from JavaScript-shaped `Js α`.
Function views lift returned Lean closures and host-import callback arguments.
Invocation uses their native signature and effect; each callback owns a retained
handle, while callbacks of the same type reuse runtime-local codecs. Ordinary
export argument conversion does not lower JavaScript functions into Lean
closures. The `hostResource` import boundary further restricts callback arguments
and results to `Unit`, `Bool`, `Float` and resources. Closure identity
is instance-owned state, not a serialized descriptor field. Pointer calls and
callback rooting are specified in
[OBJECT_ABI.md](OBJECT_ABI.md) and
[UPSTREAM_BOUNDARY.md](UPSTREAM_BOUNDARY.md#host-imports-and-reentrant-callbacks).

## Validation and trust limits

The [supported-input review assumptions](../development/REVIEW_ASSUMPTIONS.md)
apply: cooperative users/developers and trusted generated packages. Unsupported
artifact manipulation has undefined behavior, not a promised rejection contract.

Before exposing entries, JavaScript validates export argument/result pairs,
host pairs and metadata. It rejects incompatible native/value mappings,
malformed recursive references, invalid constructor and field mappings,
inconsistent storage descriptions, and duplicate export names. Generation
additionally rejects cross-target declaration collisions; selecting the same
export through multiple targets is deduplicated by its Lean declaration name.

The mandatory [manifest/binary comparison](#manifest-and-binary-agreement)
already rejects disagreements in ordered export and host-call metadata at load
time. It does not prove detailed descriptor layouts or actual Lean declarations
implement the declared types. Package-owned call summaries validate argument
counts, effects and boxed-boundary requirements; full lowering/lifting metadata
remains producer-owned.

Packages remain trusted executable artifacts. Checksums detect corruption and
the Wasm sandbox prevents native memory escape, but neither authenticates a
package or makes arbitrary remote packages safe. Hostile or malformed packages
can trap the interpreter, exhaust CPU/Wasm memory, make a tab unresponsive or
provide metadata inconsistent with actual IR layouts. Independent Wasm-side
layout validation and general size/depth/execution limits are not provided.

The current artifact is core `wasm32-wasip1` with embedded JSON and the owned
object-pointer `vir_call_resolved_objects` ABI. The descriptor-bearing named
call and resolved value-byte lanes are removed. The checked-in
[WIT interface](../../interfaces/lean-vir.wit) is a proposed byte-payload interface,
not this ABI or an implemented component-model boundary.

## Inspecting

Follow [package inspection](../guides/PACKAGES.md#inspect-a-package). Text output prints
byte length, format, declaration count and section directory before the manifest
summary. JSON exposes section data under `package.sections`, with each section's
`kind`, `name`, `offset` and `byteLength`.
