# Package tooling and SDK installation

Ordinary browser applications follow [Application setup](../guides/APPLICATION_SETUP.md)
(library-owned `virResourcePack` + `include_vir_assets`) and do **not** run
these commands. This reference covers the lower-level `:vir` loose package
facet, `:virSdk` SDK installer, local `.virpkg.json` generation, package
inspection, and the `/dev.html` development runner.

For `@[vir_export]`, `@[vir_startup]`, and `vir_extern_fallback` authoring
rules, see [Application setup](../guides/APPLICATION_SETUP.md#2-mark-exported-declarations).

## Build a module package set (`:vir`)

```bash
lake build +MySlides.Runtime:vir
```

Requires a `module` source and Lake's compiled `.ir` artifact. Writes loose
format-14 members and a package-set descriptor under `.lake/build/vir/module-sets/`:

```text
MySlides/Runtime.irpkg-set.json
MySlides/Runtime.irpkg
MySlides/Runtime.parts/0.irpkg
MySlides/Runtime.report.md
```

Reached dependency modules precede the root in dependency order (excluding
meta-only edges). Each member owns its declarations and initializers; only the
root owns exports, summaries, native externs, and aggregate host imports.
Keep `initialize` blocks host-independent: package generation also runs them
natively on the build machine, and stops if one throws. Acquire JS-only
resources in a reached `@[vir_startup]` hook.

Declare the facet as a build dependency on consuming executables:

```lean
lean_exe my_slides where
  root := `Main
  needs := #[`+MySlides.Runtime:vir]
```

Current contract versions: package format **14**, manifest **17**, runtime ABI
**5**, resource compatibility **26** ([IRPKG_FORMAT.md](IRPKG_FORMAT.md),
[BUILD_ARCHITECTURE.md](BUILD_ARCHITECTURE.md)).

### Rebuilds and output ownership

- Shares the internal cached `virProgram` result with `virResourcePack` (keyed
  by full transitive implementation/location traces, compiler/producer identity,
  marked-root selection, and `VIR_NATIVE_EXTERN_MANIFEST`).
- Works with Lake cache-only hits (no conventional `.olean`/`.ir` files needed)
  and repairs missing/corrupted loose members from the cached program without
  rerunning IR analysis. Non-module inputs fail and invalidate stale outputs.
- Manifests omit wall-clock timestamps and checkout paths for deterministic
  output bytes across directories (only `.report.md` keeps a timestamp).

## Install the browser SDK (`:virSdk`)

Installs the SDK archive (`js/` module tree + release/debug Wasm + notices) for
custom hosts using [JS_RUNTIME_API.md](JS_RUNTIME_API.md) under
`.lake/build/vir/sdk/`:

```bash
lake build :virSdk
```

- Selects the GitHub release tag matching `lean-toolchain` (e.g. `v4.37.1`) and
  verifies that the SDK manifest matches the owning VIR Git commit, SDK
  version, runtime ABI, and every payload SHA-256 (a same-Lean SDK from another
  VIR commit is rejected).
- Overrides: `VIR_SDK_TAG=<tag>`, `VIR_SDK_COMMIT=<rev>` (downloads unexpired
  `lean-vir-sdk` Actions artifact; requires `GITHUB_TOKEN` or `gh`), or
  `VIR_SDK_ARCHIVE=/path/to/lean-vir-sdk.tar.gz` (offline).
- Publish the complete `js/` tree, selected Wasm, notices, descriptor, and
  referenced `.irpkg` files preserving relative layout:

```js
import { createVirRuntime } from "./vir/sdk/js/vir-runtime.js";

const vir = await createVirRuntime({
  wasmUrl: "./vir/sdk/wasm/vir-upstream.wasm",
  irPackageSet: "./vir/module-sets/MySlides/Runtime.irpkg-set.json",
});
vir.runStartupEntries();
```

See [SlidesCanvas.lean](../../examples/SlidesCanvas.lean) (`lake build +SlidesCanvas:vir`)
and [BROWSER.md](../guides/BROWSER.md) for a canvas/animation example.

## Generate a local package (`prepare:irpkg`)

Inside this repository's Lake workspace, register the `module` in `lakefile.lean`
and select it via a version-2 `.virpkg.json` config (e.g.
[examples/fib.virpkg.json](../../examples/fib.virpkg.json) or
[examples/quickstart.virpkg.json](../../examples/quickstart.virpkg.json)):

```json
{
  "version": 2,
  "module": "Fib",
  "package": "web/public/local-fib.irpkg",
  "report": "build/generated/local-fib.report.md",
  "roots": ["fib"]
}
```

```bash
npm run prepare:irpkg -- examples/fib.virpkg.json
npm run prepare:irpkg -- examples/quickstart.virpkg.json examples/fib.virpkg.json
```

- `roots`: nonempty array selects exact exports; omission or `[]` exports all
  public definitions of the module (unsupported exports fail with report
  diagnostics).
- `package` defaults to `build/generated/<last module component>.irpkg`
  (repository-relative; quoted module names require an explicit path); `report`
  replaces `.irpkg` with `.report.md`. Batches reuse one generator and reject
  colliding destinations.
- Rejects version-1 source configs, unknown fields, and `includeAll`.

## Inspect a package

```bash
npm run inspect:irpkg -- build/generated/local.irpkg
npm run inspect:irpkg -- --json build/generated/local.irpkg
```

Reads the embedded manifest directly (envelope, sections, metadata, exports,
host imports, types, diagnostics; see [IRPKG_FORMAT.md](IRPKG_FORMAT.md)).

## Load the development runner (`/dev.html`)

Run `npm run dev` and open `/dev.html` (or deep-link, e.g.
`/dev.html?package=local-quickstart.irpkg&entry=QuickstartApp.Program.total`
after `npm run prepare:irpkg -- examples/quickstart.virpkg.json`). Accepts
presets, uploaded `.irpkg` files, or served `.irpkg` / `.irpkg-set.json` URLs
and generates input controls from the embedded manifest. After a fatal Wasm
trap, use **Reload runtime** to start a fresh instance without re-running the
failing call.
