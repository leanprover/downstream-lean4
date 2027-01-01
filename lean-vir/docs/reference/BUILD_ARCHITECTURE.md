# Build architecture

This reference explains the Lake facets, caching, and runtime acquisition
plumbing behind [application setup](../guides/APPLICATION_SETUP.md). Ordinary
applications declare `+Program.Module:virResourcePack` in `needs` and embed
`include_vir_assets`—they do not run these internal steps directly.

## Resource preparation pipeline

Program generation and runtime acquisition are independent Lake branches that
meet in `ResourceSet`:

```text
registered program + transitive imports ── full compiled artifacts ──┐
marked module + compatibility + native producer tools ───────────────┤
                                                                     ↓
                                                           virResourcePack
                                                                     ↓
                                                       cached program .virres
                                                                     ↓
                                                    prepared Lean search-path input
                                                                     ↓
                                                   compiled client resource value ──┐
                                                                                    ↓
VIR source revision + vir_resource_pack ── virRuntimePack ── runtime carrier
                                                                                    ↓
                                                                     ResourceSet / publisher
```

Implemented in [lakefile.lean](../../lakefile.lean):

1. **Select:** Lake resolves `+Program.Module:virResourcePack` (including
   dependency-owned modules), compatibility metadata, and native producer tools.
2. **Cycle check:** Fetches source-only `transImports` before compiled
   artifacts and rejects any program that belongs to, or imports, its own
   resource carrier library.
3. **Shared `virProgram` facet:** Fetches `exportInfo` and `allArts` (including
   private data and `.ir`) with `allArtsTrace` for the root and transitive
   imports, using Lake's returned artifact locations rather than hardcoded paths.
4. **Trace & emit:** Traces semantic module identity, tool/Lean identity,
   compatibility, and full implementation/location traces. On cache miss,
   `vir_program` invokes `Vir.GeneratePackage.runModuleSet` once;
   `vir_resource_program` consumes that verified result, drops the private
   report, and caches the portable `.virres` pack (with the generated root
   interface as sole callable inventory).
5. **Preflight & stage:** Before Lake touches owned outputs, setup, trace, or
   hash files, preflight rejects symlink ancestors and nonregular leaves (setup
   replacement preserves existing hardlinks). On both hits and misses, Lake
   validates/repairs `vir-assets/<Module>.virres` under the producer's
   `leanLibDir` and preserves semantic + prepared traces.
6. **Embed:** `include_vir_assets (modules := #[Module])` (`Vir.Resources.Assets`)
   locates prepared packs on Lean's search path, validates them, and embeds
   owned `ResourceSet` values with no subprocesses or downloads.

### Runtime acquisition is a separate branch

Three libraries depend directly on the same `virRuntimePack` target.
`VirResourceRuntime` embeds the complete bundle for resource applications.
`VirInfoview` embeds the widget JavaScript and its umbrella imports the RPC.
`VirInfoviewRuntime` prepares just the RPC fields in `Vir.Infoview.RuntimeData`,
so handler edits can reuse the encoded Wasm. Shell-only and RPC-only imports
can each build independently of the complete bundle carrier.

The target uses `vir_resource_pack` to resolve either the owning VIR
Git commit (`v<Lean version>/runtime-REV.virres`) or an explicit
`VIR_RUNTIME_PACK` candidate:

1. Check verified cache, then verified stage.
2. Otherwise read the configured local pack or fetch the anonymous HTTPS URL.
3. Validate complete pack, compatibility profile, and checksums before atomic
   installation (never truncating warm/hardlinked destinations; never falling
   back to an older runtime or a Wasm source build).

## Shared core, separate public contracts

`virResourcePack` and loose `+Module:vir` both sit on internal `virProgram`
(neither fetches the other):

| Boundary | Loose package facet (`:vir`) | Resource facet (`:virResourcePack`) |
| --- | --- | --- |
| Compilation & generation | Shared `virProgram` → `vir_program` → `runModuleSet` | Same job after carrier-cycle checks (`vir_resource_program`) |
| Output | Loose `.irpkg-set.json`, root/shards, diagnostic report | One portable `.virres` pack with embedded root manifest |
| Runtime | Independent `:virSdk` installs an SDK directory | Independent `virRuntimePack` supplies a compiled runtime carrier |
| `VIR_NATIVE_EXTERN_MANIFEST` | Supported (explicitly traced) | **Rejected** before cache lookup (even if empty); resource runtimes are locked bundles |

- `Vir.NativePayload` shares bounded reads, digest verification, and atomic
  publication between SDK install and resource acquisition while keeping domain
  validators and auth separate.
- Repository npm scripts resolve registered modules via `lake run virPrepare`
  (`build:lean-lib` is simply `lake build Vir`). External temporary test
  projects supply their own compilation environment to the standalone generator.
- Experimental live editor snapshots carry authoritative in-memory environments
  and never reuse disk artifacts over unsaved edits ([Infoview](../guides/INFOVIEW.md)).

## Retained entry points

| Entry point | Owner / callers |
| --- | --- |
| `include_vir_assets` + `+Module:virResourcePack` | Supported application workflow ([application setup](../guides/APPLICATION_SETUP.md)). |
| `include_vir_bundle "relative/path"` | Low-level prepared-input primitive used by VIR's runtime carrier and reader tests. |
| `+Module:vir` and `:virSdk` | Loose compiler output & SDK install for lower-level hosts and tests ([package tooling](PACKAGE_TOOLING.md)). |
| `virProgram`, `vir_program`, `vir_resource_program`, `virPrepare`, `vir_resource_pack` | Internal Lake plumbing and native tools (not client configuration APIs). |
| `prepare:irpkg`, `generate:package`, `build:sdk-artifact`, `build:site` | Repository demos, fixtures, benchmarks, and releases ([scripts/packages/README.md](../../scripts/packages/README.md), [HARNESS.md](../HARNESS.md)). |
| `vir_proof_widget` / editor snapshots | Experimental live Infoview widgets ([INFOVIEW.md](../guides/INFOVIEW.md)). |

See [GENERATE_PACKAGE.md](GENERATE_PACKAGE.md) for generator CLI selection modes.
