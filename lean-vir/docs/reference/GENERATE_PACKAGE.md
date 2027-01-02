# Package Generator

VIR packages compiled Lean modules or live editor snapshots through one
declaration index, closure collector, interface validator, and emitter.
Non-module files and source-file package loading are unsupported. See
[PACKAGE_TOOLING.md](PACKAGE_TOOLING.md) for commands/facets and
[IRPKG_FORMAT.md](IRPKG_FORMAT.md) for wire schemas.

## Entry points and selection

[`tools/GeneratePackage.lean`](../../tools/GeneratePackage.lean) builds to
`.lake/build/bin/vir_irpkg` and invokes `Vir.GeneratePackage.run`. Each target
pairs a `PackageTargetOrigin` (compiled module or live snapshot) with a
`TargetMode`:

| CLI arguments | Selection |
| --- | --- |
| `--target-module <module> <root>...` | Export explicit roots (including selected imported declarations). |
| `--package-module <module> <root>...` | Include roots without exporting them. |
| `--target-all-module <module>` | Export all public definitions owned by `<module>`. |
| `--target-marked-module <module>` | Export `<module>`'s `@[vir_export]` / `@[vir_startup]` entries (excluding dependency markers). |

Lake's `:vir` facet supplies internal `--module-set-output` shard paths with
`markedModule`; live snapshots use `marked`.

## Input contract

### Compiled modules

Lake owns compilation. `loadDeclIndex` loads compiled artifacts via
`CachedImports` (adapting Lean's `importModulesCore` at exported level with
interpretation IR; [pinned upstream source](https://github.com/leanprover/lean4/blob/f0762daa887268d43a6198ba4c4eed7f8e3ad59b/src/Lean/Environment.lean#L2527))
and `finalizeImport` without re-running `#eval` or frontend elaboration.

- Optional `--setup <setup.json>` supplies Lake's `ModuleSetup.importArts` map
  so cache-only hits work without conventional search-path `.olean`/`.ir` files.
- `CompiledImportCache` shares immutable compiled artifact groups across
  targets in one invocation while giving each target an isolated environment
  (compacted regions must not be explicitly freed because extension closures
  may reference them). Update and re-verify `CachedImports` on Lean upgrades.
- Local `attribute [-vir_export]` does not retract compiled marker additions
  ([Application setup](../guides/APPLICATION_SETUP.md#2-mark-exported-declarations)).

### Live snapshots

Infoview widgets analyze their defining snapshot once at `vir_proof_widget`
elaboration and emit retained bytes on demand
([INFOVIEW.md](../guides/INFOVIEW.md#package-identity-and-live-editing)).
`prepareSnapshotInput` requires `module` (even for unsaved files), assigns
snapshot-local IR to `env.mainModule` as already loaded (so owner lookup never
reopens disk artifacts over unsaved edits), and never runs a frontend or global
initializers during RPC tasks.

## Implementation ownership

| Boundary | Source owners |
| --- | --- |
| Targets & acquisition | `Vir/GeneratePackage/{Basic,Inputs}.lean`, `Vir/Compiler/CachedImports.lean` |
| Names & closure | `Vir/Package/Name.lean`, `Vir/Compiler/IRDependencies.lean`, `Vir/GeneratePackage/Closure.lean`, `Vir/ExternFallback.lean` |
| Native & host metadata | `Vir/Compiler/{NativeExterns,HostMetadata}.lean`, `Vir/Host.lean`, [scripts/native/README.md](../../scripts/native/README.md) |
| Interface policy & classification | `Vir/Compiler/Interface/{Model,Encode}.lean`, `Vir/Compiler/Interface/Classify/`, `Vir/Compiler/{InterfaceValidation,ExportValidation,HostValidation}.lean`, `Vir/Attributes.lean`, `Vir/GeneratePackage/Interface/Collect.lean` |
| Encoding & output | `Vir/Package/{Format,IRTags,Json}.lean`, `Vir/GeneratePackage/{Manifest,Manifest/Encode,Emit,Report,Run}.lean` |

## Pipeline & shared interface analysis

1. **Acquire:** `loadDeclIndex` / `prepareSnapshotInput` capture environments,
   owned names, and markers (rejecting cross-target name collisions).
2. **Collect closure:** `Closure.collectClosure` resolves roots and `_boxed`
   companions, loading opaque owning modules on demand and installing
   `vir_extern_fallback` adapters. Selection is declaration-driven (unreferenced
   imports are not included solely for `initialize` side effects).
3. **Validate & classify:** `Vir.Interface.analyzeExportInterface` and
   `Vir.Compiler.HostValidation` run one typed classifier shared between
   attributes and packaging (reusing attribute-captured signatures for hidden
   private host imports). Classification tries the source type first, unfolds
   reducible abbreviations on mismatch, and allows bounded (32-step) head beta
   reduction and projections from closed record constructors (no free/loose/meta
   variables; no general dependent-type evaluation).
4. **Emit:** `Emit.emitPackage` writes bytes only when closure and manifest
   diagnostics are clean; `Run.runModuleSet` partitions by owning module in
   dependency-first order (excluding meta-only edges), keeping exports and
   aggregate host imports on the root only.

## Version changes

[`Vir/Package/Format.lean`](../../Vir/Package/Format.lean) and
[`scripts/packages/package-versions.mjs`](../../scripts/packages/package-versions.mjs)
own all contract versions (verified across Lean/Lake/C++/JS by
`npm run check:package-abi`):

| Lean (`Format.lean`) | JS / JSON | Current | Bump when |
| --- | --- | ---: | --- |
| `currentPackageFormatVersion` | `packageFormatVersion` | `14` | Binary `.irpkg` encoding or decoder contract breaks |
| `currentInterfaceManifestVersion` | `manifestVersion` | `17` | Embedded manifest fields, descriptors, or semantics break |
| `currentPackageSetVersion` | `IR_PACKAGE_SET_VERSION` | `2` | `.irpkg-set.json` descriptor shape/semantics break |
| `currentRuntimeAbiVersion` | `runtimeAbiVersion` | `5` | SDK/Wasm host ABI or JS runtime contract breaks |
| `currentVirCompatibilityVersion` | `virVersion` (`compatibility.json`) | `27` | Combined resource contract breaks |

Name and IR wire tags live in `Vir/Package/IRTags.lean`
(`npm run generate:ir-codec-tags` / `check:ir-codec-tags`;
[IRPKG_FORMAT.md](IRPKG_FORMAT.md#ir-tags-and-decoded-ownership)).

## Troubleshooting

Closure blockers include a root-to-blocker path after `via` (and missing native
entries list each input environment's resolution failure):

| Diagnostic section | What to check |
| --- | --- |
| `Missing IR Declarations` | Module identity, imports, explicit roots, or missing compiled body in owning module. |
| `Missing Native Extern Registrations` | Use `vir_extern_fallback`, a [client-native manifest](CLIENT_NATIVE_EXTERNS.md), or update `NativeExterns`, run `npm run check:native-wrappers` and rebuild the runtime. |
| `Unsupported Init Globals` | Reached init-backed global lacks an initializer function in loaded inputs. |
| `Package Diagnostics` | Unsupported interface types/layouts or declaration-name collisions. |
| Boxed boundary diagnostics | Top-level `Float`, `Float32`, `UInt64`, or trivial wrappers require compiler-generated `_boxed` companions on wasm32. |

See [HARNESS.md](../HARNESS.md#package-and-fixture-work) for generator tests.
