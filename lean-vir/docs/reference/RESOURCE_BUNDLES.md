# Resource bundles

This reference specifies the portable bundle values, pack framing, acquisition
tools, publication inventory, and browser loader contract behind the
[application workflow](../guides/APPLICATION_SETUP.md). For Lake facet
plumbing and caching, see [BUILD_ARCHITECTURE.md](BUILD_ARCHITECTURE.md).

## Portable values

Under VIR's [review assumptions](../development/REVIEW_ASSUMPTIONS.md), bundle
validation diagnoses build, compatibility, and byte-integrity failures—it is not
adversarial admission or a Lean kernel-soundness certificate.

- `Vir.Resources` provides pure types and validation (`file?`, `entryPath?`,
  `Bundle.validate`, `ResourceSet.validate`, `ResourceSet.bundles`) with no I/O
  and no runtime carrier dependency.
- `Bundle.validate` checks schema, portable paths, exact inventory, required
  roles, byte lengths, SHA-256, and descriptor identity (without executing JS or
  inspecting IR).
- **Portable path rules:** Rejects case-folded duplicate filenames,
  file/directory collisions, and inconsistent directory prefix casing
  (`Assets/a.js` + `assets/b.js` → `DIRECTORY_CASE_CONFLICT`). The root envelope
  name `bundle.json` is reserved case-insensitively as both filename and
  top-level directory prefix (nested `assets/bundle.json` is permitted).
- `ResourceSet.validate` requires equal `leanRevision` and `virVersion` across
  bundles and rejects conflicting payloads under one logical ID. Program
  compatibility excludes the runtime content hash so compatible JS repackaging
  does not force program rebuilds.

### Compatibility versus content identity

[`vir-resources/compatibility.json`](../../vir-resources/compatibility.json)
records the two compatibility fields:

- `leanRevision`: `Lean.githash` (the Lean source commit, not a binary hash).
- `virVersion`: combined contract for the client JS API (`createProgram` /
  `call` / `callWith` / `status` / `dispose`), runtime ABI, and accepted program
  formats (`Vir.Package.Format`), checked in Lean and JS by
  `npm run check:package-abi`. Advance `virVersion` on any breaking change;
  compatible fixes retain it.

Content identity is separate: SHA-256 (FIPS 180-4 via pure-Lean `Vir.Hash`) of
`"vir-resource-bundle-v2\n"` followed by canonical UTF-8 JSON from
`encodeDescriptor` (all fields present, sorted keys, files sorted by path,
entries sorted by role, lowercase `\u00xx` controls, other Unicode scalars
preserved). Descriptor schema is `2`; pack framing is `v1`.

## Internal v1 pack format

1. 8-byte magic: `56 49 52 52 45 53 00 01` (hex).
2. 4-byte little-endian descriptor byte length.
3. Canonical UTF-8 descriptor JSON bytes.
4. Payload bytes in descriptor path order.

Decode rejects truncation, trailing bytes, duplicate/unknown JSON fields,
noncanonical number/string encodings, unsafe paths, and integrity mismatches.
Limits: 4,096 files or roles, 4,096 UTF-8 bytes per metadata string/path,
4 MiB descriptor, 512 MiB total payload. Version fields must be positive
JS-safe integers.

### Validation boundaries

`Vir.Resources.Program.Checked` has a private constructor: `Program.read`
admits a persisted pack via bounded regular-file read + `Pack.decode`, whereas
trusted generation builds `Checked` directly from emission without reparsing.

| Boundary | Establishes | Does not establish |
| --- | --- | --- |
| `Bundle.validate` / `Pack.decode` | Portable schema/inventory, lengths, SHA-256, descriptor ID, canonical framing | Lean IR validity, callable ABI, or behavior |
| `Bundle.programMembers` on a verified program | Ordered IR files, root last, with package-set paths, lengths and digests matched to the inventory | Fresh payload hashes, embedded interface ownership or executable IR validity |
| `Program.read` on a compiled artifact | Pack integrity, ordered inventory, requested root, checksummed interface JSON, member ownership and pinned compiler/interface versions | Full interface type grammar or executable-IR admission |
| Browser `readIrPackageInfo` / `validateIrPackageSetMembers` | Unique non-overlapping sections, interface ABI grammar, package-set consistency | Executable IR body behavior |
| `createProgram` + Wasm loader | Verified resource admission, root export/signature binding, IR decoding, runtime installation | Kernel soundness or formatter semantics |

## Reading embedded members

Import `Vir.Resources.Members` to read generated bundles in memory. The module
has no compiler, build-tool or runtime carrier dependency.

```lean
import Vir.Resources.Members
open Vir.Resources

def widgetInputs (runtime program : Bundle) :
    Except String (RuntimePayload × Array File) := do
  return (← runtime.runtimePayload, ← program.programMembers)
```

- `programMembers` reads the `programSet` role at `program.irpkg-set.json`.
  It returns the original files in package-set order, with `parts/<i>.irpkg`
  dependencies before the single `program.irpkg` root. The root module must
  match the program's logical ID. The set itself and any report are omitted.
  Missing members, malformed sets, duplicate owners and length or digest
  disagreements with the inventory return an error.
- `runtimePayload` returns the content ID, descriptor as `Lean.Json` and the
  `wasm` role's file. At build time the [data module](../../Vir/Infoview/RuntimeData.lean)
  embeds only the content ID, descriptor JSON and Base64 Wasm for the
  [Infoview runtime RPC](../../Vir/Infoview/Runtime.lean). The caller decides when to request
  bytes and how to encode them for transport. Use `contentId` for identity
  because reserializing the structural JSON can change the canonical bytes
  used for hashing.

Use bundles from embedding or `Pack.decode`. For hand-built bundles, run
`Bundle.validate` first. Both accessors rely on the verified inventory so
repeated requests avoid hashing the payloads again. The host still checks
runtime compatibility and admits executable IR.

## Low-level embedding (`include_vir_bundle`)

Application users use `include_vir_assets` ([application setup](../guides/APPLICATION_SETUP.md)).
The lower-level `include_vir_bundle "prepared.virres"` (`public import Vir.Resources.Embed`)
reads an already-prepared regular file relative to the Lean source (enforcing
the pack limit during read, never downloading or running Lake) and embeds typed
descriptor constructors plus checked Z85 binary literals (`Vir.BinaryLiteral`,
adapted from Apache-2.0 `VersoUtil.BinFiles` with no Verso dependency). Parser
and file-read dependencies stay meta-only; compiled carriers never reopen the
pack.

## Native acquisition and staging (`vir_resource_pack`)

`vir_resource_pack` is internal build plumbing below Lake's `virRuntimePack`
target ([BUILD_ARCHITECTURE.md](BUILD_ARCHITECTURE.md#runtime-acquisition-is-a-separate-branch)):

```text
vir_resource_pack pack DESCRIPTOR ROOT OUT
vir_resource_pack acquire COMPAT CONTENT_ID SOURCE CACHE STAGE [--offline]
vir_resource_pack runtime-plan OWNERROOT
vir_resource_pack acquire-runtime IDENTITY_KIND EXPECTED SOURCE CACHE STAGE [--offline]
vir_resource_pack stage COMPAT PACK OUT
```

- `pack` checks member integrity and the native tool's Lean revision (not full
  runtime qualification); `acquire`, `acquire-runtime`, and `stage` enforce the
  complete compatibility profile.
- Default acquisition derives `v<Lean version>/runtime-REV.virres` (logical ID
  `lean-vir/runtime/REV`) from the owning VIR Git commit. There is no fallback
  to an older same-Lean runtime or an implicit Wasm source build. Unreleased
  commits, dirty trees, and source archives require an explicit
  `VIR_RUNTIME_PACK=/abs/path/to/candidate.virres`.
- HTTPS uses `Lake.download` (`curl`) for public anonymous downloads; URL
  userinfo is rejected even on cache hits. Pack reads are bounded after
  download. Valid cache or staging satisfies `--offline`.
- Installation writes to a fresh sibling `.vir-resource-*` directory and
  atomically renames, never truncating warm/hardlinked destinations and
  rejecting symlink ancestors or nonregular leaves.
- For public releases, publish immutable `runtime-REV.virres` on the matching
  Lean-aligned release and verify anonymous default acquisition before
  advertising it.

## Runtime production

Maintainer-only command (never run by client apps):

```sh
node scripts/resources/pack-runtime.mjs RELEASE_WASM BUILD_IDENTITY NEW_OUTPUT_DIR
```

`npm run package:runtime` writes `build/artifacts/runtime/` by minimizing the
JS import closure (preserving legal comments and public properties), bundling
Wasm and notices, verifying compiler/profile metadata, and emitting a
native-validated pack plus provenance. Tagged releases publish it as
`runtime-REV.virres` (reusing identical bytes and rejecting replacement).

## Site publication (`forSite`)

`resources.forSite outputPrefix` validates and deduplicates the `ResourceSet`
with zero I/O, returning `Except ResourceError SiteFiles`:

- `files`: `<contentId>/bundle.json` and runtime files, plus one
  `<contentId>.virres` per unique program.
- `runtimeModule` and `runtimeManifest`: loader paths for the runtime.
- `programPacks`: loader paths matching the original program list.

`outputPrefix` is a portable relative directory spelling (`""` selects the
root; `bundle.json` is allowed as an output prefix). File enumeration order and
outer-envelope JSON formatting are not part of the contract. Your host owns
write atomicity, path conflicts, and stale-file cleanup.

## Browser facade (`resource-program.js`)

The runtime's `runtimeModule` exports `createProgram` and `prepareProgramAssets`:

```js
const { prepareProgramAssets, createProgram } = await import(runtimeModuleUrl.href);
const program = await createProgram({ runtimeManifestUrl, programPackUrl });
try {
  const result = program.call("My.Program.pretty", requestJson);
} finally {
  program.dispose();
}
```

### Accepted options

- **URL route (`createProgram` / `prepareProgramAssets`):**
  - `runtimeManifestUrl`, `programPackUrl`: explicit same-origin HTTP(S) `URL`
    objects with no credentials, query string, or fragment.
- **Prepared route (`createProgram` only; mutually exclusive with URL options):**
  - `prepared`: frozen handle returned by `prepareProgramAssets(...)` (reusable
    in the same realm) or a fresh one-shot `MessagePort` from `prepared.share()`
    (consumed and closed even on cancellation; accept only from a trusted owner).
- **Optional on `createProgram`:**
  - `expectedExports?: Readonly<Record<string, { args: readonly BoundaryInterface[]; result: BoundaryInterface; effect: Effect }>>`
    (types in [native-value-interfaces.d.ts](../../web/src/native-value-interfaces.d.ts))
  - `signal?: AbortSignal`
  - `onProgress?: (event: { phase: string; loaded: number | null; total: number | null }) => void`
    (also accepted by `prepareProgramAssets`; see
    [progress phases](../guides/APPLICATION_SETUP.md#show-loading-progress))
  - `hostBindings`, `defaultHostBindings` (omit for browser defaults; `null` to
    disable), `requireHostBindings` (`true` to reject a program with missing
    bindings), and `imports` ([JS host bindings](JS_RUNTIME_API.md#host-bindings))

### Admission and integrity rules

When the program descriptor arrives before the rest of the pack, the loader
can start fetching the runtime module and Wasm as soon as the verified runtime
manifest and the canonical program descriptor pass compatibility checks.
This uses the prefix of the same response, without a separate range request.
The first failure stops outstanding downloads and determines the reported
error. For example, a pack with an incompatible descriptor and a corrupt
payload can fail during `compatibility` before the payload arrives. If the
whole pack is already buffered, `integrity` can fail first. Compilation
waits for verification of both bundles.

- Requires WebCrypto SHA-256 in a secure context (HTTPS or loopback/localhost;
  remote plain HTTP is rejected before fetching).
- The browser URL loader requires distinct files for the `runtimeModule`
  and `wasm` roles. The module URL must match the executing module
  (`import.meta.url`). The loader checks
  the module's HTTP response for `text/javascript` or `application/javascript`
  (optional parameters allowed), regardless of the inventory spelling.
  Wasm requires `application/wasm` in both the inventory and the response.
  Packs may use `application/octet-stream`. Redirects are rejected
  (`redirect: "error"`, `credentials: "omit"`, browser default cache policy).
  Lengths and SHA-256 cover decoded payload bytes after HTTP content-encoding.
- Verifies pack framing, exact length, duplicate keys, compatibility, runtime
  JS/Wasm bytes, and every program member's SHA-256; gives the interpreter an
  in-memory reader over verified bytes only. Runtime notices stay in the
  published inventory (and content ID) but are not downloaded at startup.
- `expectedExports` is validated and privately copied before async work. Each
  key must match an actual root export's ordered argument types, result, and
  effect (ignoring JSON key order and parameter display names; additional root
  exports remain callable). Mismatches reject in `program-validation` with zero
  runtime creations. Supply expectations from an independent reviewed source,
  not from the loaded program.
- Each `createProgram` creates independent Lean state, never auto-runs
  `@[vir_startup]` hooks, and returns the runtime's
  [documented JS values](JS_VALUES.md). The ESM
  bootstrap itself is trusted; checks guard Lean execution integrity, not
  malicious whole-site replacement.

### Browser lifecycle

- **`program.status`:** read-only `"active"`, `"failed"`, or `"disposed"`.
  Ordinary Lean errors and unknown declaration names keep `"active"`; an
  escaping Wasm trap retires the instance (`"failed"`). **Failed is not
  disposed:** call `dispose()` before creating a replacement and never
  auto-replay a failed effectful call.
- **`program.dispose()`:** idempotent; detaches facade references before
  cleanup and transitions to `"disposed"` even if cleanup throws. Report
  cleanup errors without reviving the instance.
- **`signal`:** cancels **pending creation only** (pre-abort starts no I/O;
  late settlement disposes the unused instance at most once; abort after
  handoff neither disposes the program nor interrupts calls).
- **Error contract:** Creation errors are `ProgramCreationError`s
  ([error classes](JS_RUNTIME_API.md#errors-and-recovery)). They carry `phase` (`runtime-manifest`,
  `program-pack`, `resource-fetch`, `integrity`, `compatibility`,
  `program-validation`, or `runtime-creation`), safe `context`, and original
  `cause` (primary messages never stringify raw payloads, URLs, or arbitrary
  causes). `name` is `ProgramCreationError`, except that cancellation is named `AbortError` (signal reason as `cause`); the
  120 s URL acquisition deadline is named `TimeoutError`. Primary
  classification is fixed before cleanup.
- **SDK `prepareRuntime`:** uses the same phase names (`runtime preparation
  failed during PHASE`; invalid call shapes/selectors throw `TypeError`):
  wrong envelope kind → `runtime-manifest`; envelope, content-ID, or Wasm
  inventory mismatch → `integrity`; unsupported compatibility/profile →
  `compatibility`; missing WebCrypto SHA-256 or Wasm compilation failure →
  `runtime-creation`.
- **`cleanupError`:** if provider or instance cleanup also fails during
  creation, an own read-only `cleanupError` property preserves the raw
  thrown value (even `undefined`/`null`). Check `Object.hasOwn(err, "cleanupError")`
  even when suppressing `AbortError`.

Hosts own mount ordering and overlapping-load invalidation; see
[RESOURCE_LIFETIME.md](RESOURCE_LIFETIME.md#overlapping-loads).
