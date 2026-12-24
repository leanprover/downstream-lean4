# IR Package Format

Normative wire specification for format-**14** `.irpkg` binaries, embedded
manifest **17**, and `lean-vir-ir-package-set` version-**2** descriptors.
See [PACKAGE_TOOLING.md](PACKAGE_TOOLING.md) for generation/inspection commands,
[JS_VALUES.md](JS_VALUES.md) for caller JS shapes,
[OBJECT_ABI.md](OBJECT_ABI.md) for object ownership, and
[GENERATE_PACKAGE.md](GENERATE_PACKAGE.md#version-changes) for version constants.

## Package-set descriptor

A version-2 `lean-vir-ir-package-set` JSON descriptor lists dependency `.irpkg`
members in dependency-first order with the public root last:

```json
{
  "format": "lean-vir-ir-package-set",
  "version": 2,
  "packages": [
    { "module": "MySlides.Support", "role": "dependency", "path": "Runtime.parts/0.irpkg", "byteLength": 12345, "sha256": "<64-hex>" },
    { "module": "MySlides.Runtime", "role": "root", "path": "Runtime.irpkg", "byteLength": 67890, "sha256": "<64-hex>" }
  ]
}
```

- `packages` is non-empty with unique non-empty `module` (opaque Lean
  `Name.toString` identity; never converted to paths) and normalized
  same-directory-relative `path` (rejects absolute URLs, `..`, `?`, `#`, `\`,
  `%`). Only the last entry has `role: "root"`.
- Before Wasm instantiation, the loader verifies every `byteLength`/`sha256`,
  binds each member's embedded `metadata.packageSetMember` `{ module, role }`
  to the descriptor, enforces dependency-first/root-last order, and requires
  matching package/manifest versions and Lean version/toolchain/githash across
  all members. Compiled-module roots use `mode: "markedModule"`; live snapshot
  roots use `mode: "marked"`.

## Binary envelope and section directory

Format 14 uses a little-endian header (`magic: "lean-vir-ir-package"`,
`format: u32 = 14`, `declCount: u32`, `sectionCount: u32`) with fixed `u32`
length-prefixed UTF-8 for envelope strings and shortest-form ULEB128 (u32 ≤ 5 B,
u64 ≤ 10 B) for tables and IR operands. Each directory entry is
`(kind: u32, offset: u32, byteLength: u32)` with unique, bounded,
non-overlapping payloads and no trailing bytes:

| Kind | Name | Payload |
| ---: | --- | --- |
| 1 | `declarations` | Encoded Lean IR declarations (count in header). |
| 2 | `initGlobals` | Initializer global mappings. |
| 3 | `hostImports` | Package-owned host-import metadata. |
| 4 | `exportSummaries` | Direct export call summaries. |
| 5 | `interfaceManifest` | FNV-1a-64 checksum (low/high `u32`) + `u32`-prefixed UTF-8 JSON manifest. |
| 6 | `strings` | Zero-based ULEB128 length-prefixed UTF-8 table (preserves embedded NUL). |
| 7 | `names` | Prefix-linked `Name` nodes (index `0` = implicit anonymous root; naturals use `ULEB128(n+1)` with `0` marking an interned decimal string for `≥ 2⁶⁴−1`). |

Each declaration record stores `(nameIdx, hasBoxed, boxedBaseIdx?, tag, payloadLen)`
followed by IR params, result type, and (for functions) body.

## Call effects

| Tag | Manifest effect | World args | Error payload |
| ---: | --- | ---: | --- |
| 0 | `pure` | 0 | None |
| 2 | `runtime`, `dom`, `react` | 1 | `Lean.Vir.Error` (`.lean String`, `.js` handle) |

Tag 1 is Lean's `IO`, which the Wasm runtime uses only for module initializers.
Packages cannot declare it.

The loader checks every top-level tag against the manifest before
initialization; closures take their effect from their validated manifest
signature.

## Load, lazy decode, and binary agreement

During append, Wasm validates the directory, tables, declaration headers/bounds,
extern signatures, and metadata sections; function bodies decode lazily on first
lookup and cache until reset (a malformed reached body diagnoses the declaration
and traps/retires the instance).

### Manifest and binary agreement

`vir_resolve_call_export` resolves exports by zero-based array index in
`exportSummaries`. Between prepare and finish, `vir_validate_package_contract`
compares a transient binary projection of the manifest against decoded call
tables (ordered structural `nameKey`, arg counts, call effects, boxed-boundary
flags, and host-import targets/arities/erased-prefix counts). Recomputing a
manifest checksum cannot bypass this check.

`Vir.nameKey` encodes Lean `Name`s root-to-leaf: string component →
`s<lowercase-hex-utf8>/`, numeral → `n<decimal>/`, anonymous → `""` (`s31/` vs
`n1/` remain distinct).

## IR tags and decoded ownership

Decoded IR objects are runtime-owned (consuming-child builders; released on
failure or package clear). Wire tags live in `Vir/Package/IRTags.lean` and map
to `build/generated/wasm/package/package_ir_tags.h` via
`scripts/native/ir-codec-tags.mjs` (`npm run generate:ir-codec-tags`,
`npm run check:ir-codec-tags`). IR type tags `10` (`struct`) and `11` (`union`)
and literal tag `2` (`byteArray`) remain reserved/unsupported. Literal tags `3`
(`float`, fixed little-endian `u64` IEEE-754 bits) and `4` (`float32`, fixed
little-endian `u32` IEEE-754 bits) encode Lean float literals on toolchains
that emit them (Lean `nightly-2026-12-23`+); older runtimes built without
interpreter float-literal support reject them explicitly at decode time. The
native decoder reconstructs 1-based `maxVar`
and `maxJp` frame bounds per declaration (`sorryDep? = none`).

## Embedded manifest (v17)

| Record | Fields |
| --- | --- |
| Manifest | `version: 17`, `artifact: "lean-vir-ir-package"`, `metadata`, `interfaces`, `exports`, optional private `codecOperations`, `hostImports`, `diagnostics` |
| Metadata | `generator`, `packageFormatVersion: 14`, `manifestVersion: 17`, `leanVersion`, `leanToolchain`, `leanGithash`, `targets`, optional `packageSetMember: { module, role }` (no wall-clock timestamp) |
| Target | Exactly one of `module` (compiled) or `source` (live snapshot provenance), plus `mode` (`explicit` \| `packageOnly` \| `all` \| `marked` \| `markedModule`), `roots`, `resolvedRoots` |
| Export | `entry` (sole public call key), `nameKey`, `source`, `args: [{ name, type: <idx> }]`, `result: <idx>`, `effect`, `startup: boolean` |
| Host import | `slot`, `name`, `nameKey`, `source`, `target`, `boundary`, `arity`, `erasedPrefixArgs`, `args`, `result`, `effect` |
| Diagnostic | `name`, `source`, `reason` |

### Host import boundaries

Host slots are 0-based `u32` indices in append order (max **15** JS value args;
`erasedPrefixArgs` + world token are separate IR parameters; use explicit `Unit`
or an effectful result to avoid zero-arity pure externs):

| Boundary | Accepted interface |
| --- | --- |
| `hostResource` | `Unit`, `Bool`, `Float`, `Js`/nullable views, and callbacks over those same types |
| `explicitConversion` | Named `@[vir_js_explicit_conversion]` between one `Js` resource and one supported Lean value |
| `objectHandle` | `js.leanRef` / `js.leanRef.value` for opaque `JSL` objects |

## Interface descriptors

Compact TypeScript grammar: [native-value-interfaces.d.ts](../../web/src/native-value-interfaces.d.ts);
design rationale: [NATIVE_VALUE_INTERFACES.md](NATIVE_VALUE_INTERFACES.md).

`interfaces` stores complete closed `{ native, value }` pairs once; callable
entries reference them by `u32` index (resolved at admission into deeply frozen
shared objects; inline callable-root pairs are rejected):

```text
BoundaryInterface = { native: NativeDescriptor, value: ValueInterface }
DescriptorRef     = NativeDescriptor | { ref: depth }
NativeDescriptor  = { type: NativeType, metadata?: CompilerMetadata }
```

- **Lexical recursion:** `{ ref: depth }` references enclosing constructor
  scopes within that same closed pair (`{ tag: "recursive" }` binds to it);
  arrays preserve depth; callable positions and `adapter.wire` start fresh
  closed roots.
- **Admission checks:** Unique nonempty constructor/field names; valid `u32`
  indices/depths; non-overlapping object/usize/scalar (`size ∈ {1,2,4,8}`)
  storage; mutually exclusive `constructors` / `arrayElement` / `signature` /
  `adapter` / `jsonOperations` on `leanObject`; unknown keys rejected on
  descriptor/metadata/layout/mapping records.

### Native types and compiler metadata

| `native.type.tag` | Extra field | Meaning |
| --- | --- | --- |
| `nat`, `int`, `string`, `byteArray`, `floatArray` | — | Core native primitive/buffer codecs |
| `unsigned` | `width`: `8 \| 16 \| 32 \| 64 \| "usize"` | Unsigned integer codec |
| `float` | `width`: `32 \| 64` | IEEE-754 float codec |
| `leanObject` | — | Lean object (optional exclusive `constructors` / `arrayElement` / `signature` / `adapter` / `jsonOperations`) |
| `resource` | — | JS-rooted `externref` (requires `metadata.jsKind`) |

- **Generated-codec metadata:** Record fields may carry `check` (`unicodeScalar`
  or `natLt` with decimal `bound`). `adapter: { wire, decode, encode }` pairs
  with `{ tag: "adapted", wire }`. `jsonOperations: { object, entries }`
  (for `Lean.Json`) pairs with `{ tag: "json" }`. Operation refs are canonical
  `nameKey` strings pointing to pure non-startup entries in `codecOperations`
  ([JSON_SAFE_CODECS.md](../guides/JSON_SAFE_CODECS.md)).

### Constructor and field layouts

Array position is the runtime ordinal:

| `representation` | Fields | Additional data |
| --- | --- | --- |
| `immediate` | `[]` | Immediate scalar ordinal |
| `object` | Stored fields (`location`: `{ tag: "object"\|"usize", index }` or `{ tag: "scalar", size, offset }`) | `storage: { objectFieldCount, usizeFieldCount, scalarByteSize }`, optional `operation` (`nameKey` in `codecOperations` for computed constructors like `Lean.Name`) |
| `identity` | One native field | Erased one-field wrapper (no object storage counts) |

### Value interfaces

| `value.tag` | Selected JS shape |
| --- | --- |
| `bigint`, `number`, `string`, `bytes`, `unit`, `float64Array` | Scalar / buffer mappings ([JS_VALUES.md](JS_VALUES.md)) |
| `boolean` | `false`/`true` ordinals |
| `enum` | `cases` string spellings in constructor order |
| `record` | `fields: [{ key, path, value, check? }]` (logical paths can traverse inherited parent fields) |
| `variant` | `cases: [{ kind, payload: "none"\|"value"\|"fields", ... }]` aligned by constructor ordinal |
| `sequence` | Element mapping + optional linked `chain` (`nil`/`cons`/`head`/`tail`) |
| `recursive` | Reuses enclosing constructor codec bound to `{ ref: depth }` |
| `adapted` | `{ tag: "adapted", wire }` paired with `metadata.adapter` |
| `jsReference`, `leanReference` | Exact JS resource (`externref`) / opaque `JSL` object |
| `function` | Per-arg and result mappings paired with `metadata.signature` |
| `expr`, `json` | Structural `Lean.Expr` / `Lean.Json` representations |

### Resources (`metadata.jsKind`)

| `jsKind` | Source view and host dispatch |
| --- | --- |
| `value` | `Js α` and ordinary nominal views (synchronous only; Promises rejected) |
| `promise` | `Js.Promise α` (exact Promise crosses unawaited without `.then` inspection) |
| `any` | `Js.Any` and `Js.Lazy α` (any value including Promises/thenables crosses verbatim) |
| `leanRef` | `JSL α` (required by `LeanRef.toJSL`/`fromJSL`) |

`Js.Nullable` and `Js.UndefinedOr` inherit `promise` or `any` from their inner view.

## Validation and trust limits

Under [REVIEW_ASSUMPTIONS.md](../development/REVIEW_ASSUMPTIONS.md), `.irpkg`
files are trusted compiler outputs. Manifest/binary checks verify metadata
agreement and checksums detect corruption, but neither authenticates a remote
package nor proves IR type/layout soundness or CPU/memory bounds. The checked-in
[`interfaces/lean-vir.wit`](../../interfaces/lean-vir.wit) is a proposed
component-model draft, not this Wasm ABI.

Inspect packages with `npm run inspect:irpkg -- [--json] <file.irpkg>`
([PACKAGE_TOOLING.md](PACKAGE_TOOLING.md#inspect-a-package)).
