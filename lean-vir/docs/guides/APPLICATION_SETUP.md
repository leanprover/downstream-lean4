# Use VIR in an application

This guide covers the supported Lake workflow for packaging and running Lean
code in a browser application—whether you author the UI in Lean with minimal
JavaScript bootstrap glue or call exported Lean functions from JavaScript. The
[Quickstart](../../examples/tutorials/quickstart/README.md) is the complete
runnable project referenced below.

## 1. Pin VIR and Lean

Pin `lean_vir` in `lakefile.lean` to a published release commit and match its
[lean-toolchain](../../examples/tutorials/quickstart/lean-toolchain) (Lean
`v4.37.1`):

```lean
require lean_vir from git "https://github.com/leanprover/lean-vir.git" @
  "f40862f2cfb6352280bdbee272dadaeb213c310f"
```

Default runtime acquisition downloads the matching prebuilt interpreter via
`curl` for clean Git commits with published runtime assets. For unreleased
commits or local edits, see [Test a VIR pull request](#test-a-vir-pull-request-in-your-application).

## 2. Mark exported declarations

In a `module` file ([Program.lean](../../examples/tutorials/quickstart/QuickstartApp/Program.lean)),
mark public entry points with `@[vir_export]`:

```lean
module
meta import Vir.Attributes

@[vir_export]
public def QuickstartApp.Program.greet (name : String) : String :=
  "Hello, " ++ name
```

- **`@[vir_export]`** exposes a pure, `RuntimeM α`, `DomM α` or `ReactM α`
  declaration to `program.call("<Full.Decl.Name>", ...)` (all calls run
  synchronously from JS). Lean's `IO` is rejected, because it does not run in
  the browser ([JS_EXCEPTIONS.md](JS_EXCEPTIONS.md#runtimem-is-not-io)).
- **`@[vir_startup]`** also exports a zero-argument `Unit` (or supported-effect
  `Unit`) hook with `startup: true` in the manifest. Under `createProgram`,
  startup hooks are ordinary callables invoked via `program.call(...)` (the
  lower-level SDK runtime also provides `vir.runStartupEntries()`).
- **Validation:** Both markers require a `module` source, a public executable
  declaration, and no erased/implicit/instance binders or unsupported closure
  dependencies.
  Registered JavaScript views (`Element`, `Js.Nullable Element`, etc.) appear
  directly—do not wrap them in an extra `Js`.
- **Visibility & removal:** Only markers in the requested module are exported
  (dependency markers are not re-exported), and an exportless build fails.
  `attribute [-vir_export]` / `[-vir_startup]` affects only the local
  elaboration environment; remove the original annotation and rebuild to change
  a compiled package's interface.
- **Porting `@[extern]` definitions:** With `meta import Vir.ExternFallback`,
  declare `vir_extern_fallback Target.fn1, Target.fn2` before the marked entry
  point to use an imported `@[extern] def`'s transparent Lean body instead of a
  native extern in this package. It rejects opaque/bodyless, non-extern,
  duplicate, and directly recursive targets and does not alter Lean's native
  compiler.

### What values can cross `@[vir_export]`

| Category | Support | Examples |
| --- | --- | --- |
| Core interop | **Supported** | Primitives (`Bool`, `Nat`, `Int`, `UInt*`, `USize`, `Float`, `Float32`, `Char`, `String`, `Unit`), `ByteArray`, `FloatArray`, `Array` of supported elements, exact JS views (`Js.*`), opaque Lean state (`JSL α`), and Lean callbacks (`Js.Function*`). |
| Structural & wire | **Experimental** | Records, enums, custom inductives, `Option`, `Prod`, `Sum`/`Except`, `Lean.Json`, `Lean.Expr`, and `callWith({ argumentRepresentation: "json-safe-v1" }, name, ...args)` (or `resultRepresentation`). |

See [Data boundaries](DATA_BOUNDARIES.md) to pick a boundary representation and
[JS values reference](../reference/JS_VALUES.md) for exact JS value shapes.

## 3. Embed assets in a separate resource library

Create or reuse a resource library separate from your program library so
building the program does not depend on its own assets. In
[Resources.lean](../../examples/tutorials/quickstart/QuickstartApp/Resources.lean):

```lean
module
public import Vir.Resources.Assets

public def QuickstartApp.Resources.resources : Vir.Resources.ResourceSet :=
  include_vir_assets (modules := #[QuickstartApp.Program])
```

`include_vir_assets` reads prepared assets into an ordinary Lean value; it does
not run builds or downloads itself. Only root entrypoint modules belong in
`modules := #[...]` (and `needs` below)—imported helper modules are bundled
automatically into each root module's `.virres` program pack.

## 4. Add the Lake prerequisite

In [lakefile.lean](../../examples/tutorials/quickstart/lakefile.lean), register
both libraries and add `needs` on the resource library:

```lean
lean_lib QuickstartProgram where
  roots := #[`QuickstartApp.Program]

lean_lib QuickstartResources where
  roots := #[`QuickstartApp.Resources]
  needs := #[`+QuickstartApp.Program:virResourcePack]
```

In your own app, replace `QuickstartApp` with the app's name. When the program grows, name
its other modules under the program module, such as `MyApp.Program.Store`. Lake then finds
them without another entry. A module with any other name, such as `MyApp.Store`, must be
added to the `roots` of the program's library. Otherwise Lean reports that its `.olean`
object file does not exist. A program that calls the module from `#eval` needs
`meta import MyApp.Program.Store` as well as its ordinary `import`.

Do not add modules under the name `QuickstartApp.Program` itself. VIR versions before #426,
such as the one this tutorial pins, claim that name, so Lake looks for your module in VIR.

Keep the `needs` entry (it triggers preparation before compiling the resource
module), and ensure the program module never imports the resource module that
embeds it. For a dependency-owned program, qualify only the Lake key
(`@producer/+Program.Module:virResourcePack`); keep the semantic module name
unqualified inside `include_vir_assets`.

Run the full example from `examples/tutorials/quickstart/` with
`lake exe publish _site` and any static HTTP server; see
[Quickstart](../../examples/tutorials/quickstart/README.md).

## Publish with the application's writer

[Main.lean](../../examples/tutorials/quickstart/Main.lean) imports
`Vir.Resources`, calls `resources.forSite "lib/vir"`, writes `site.files`, and
records `site.runtimeModule`, `site.runtimeManifest`, and `site.programPacks[0]!`
as `programPack` in `app.json`. Each runtime uses a directory containing its ESM
loader and Wasm; each program uses a single `.virres` file containing its package
set and members.

- `forSite` performs no I/O. Your host owns path conflicts, stale files, and
  write atomicity (the Quickstart writer is intentionally non-transactional).
- Program generation is independent of runtime acquisition. A missing runtime
  is always an error—Lake never falls back to building Wasm from source.
- For unreleased VIR commits, local edits, or source archives, pass a prebuilt
  matching `.virres` runtime via `VIR_RUNTIME_PACK=/abs/path/to/runtime.virres`.
  Lake verifies its planned content ID against cache, stage, and bytes;
  replacing the file mid-build cannot change the selected identity. See
  [runtime production](../reference/RESOURCE_BUNDLES.md#runtime-production).

Static frontend files can be embedded via Lean's `include_str` and tracked with
an `input_dir` dependency so JS/HTML edits rebuild the publisher without
regenerating the Lean program.

## Initialize once and call Lean

[main.js](../../examples/tutorials/quickstart/web/main.js) loads `app.json`,
resolves paths relative to it, imports `site.runtimeModule`, creates the
program, and calls Lean:

```js
const configUrl = new URL("./app.json", import.meta.url);
const response = await fetch(configUrl);
if (!response.ok) throw new Error(`HTTP ${response.status}`);
const config = await response.json();

const runtimeModuleUrl = new URL(config.runtimeModule, configUrl).href;
const runtimeManifestUrl = new URL(config.runtimeManifest, configUrl);
const programPackUrl = new URL(config.programPack, configUrl);

const { createProgram } = await import(runtimeModuleUrl);
const program = await createProgram({ runtimeManifestUrl, programPackUrl });
try {
  const greeting = program.call("QuickstartApp.Program.greet", "world");
} finally {
  program.dispose();
}
```

- `runtimeManifestUrl` and `programPackUrl` must be same-origin `http:`/`https:`
  `URL` instances without `?query` or `#fragment` (whereas `import(...)` takes a
  URL string).
- The returned `program` exposes `status` (`"active"`, `"failed"`, or
  `"disposed"`), `call(name, ...args)`, `callWith(options, name, ...args)` (see
  [JSON-safe codecs](JSON_SAFE_CODECS.md)), and idempotent `dispose()`.
- Each `createProgram` call creates independent Lean state; dispose finite
  programs when done and do not automatically replay failed calls.
- Surface `error.cause` diagnostics alongside the error message while keeping
  the original error object in the console.
- Published output directories are relocatable (including under nested URLs) on
  any server serving JavaScript, JSON, and Wasm content types.
- For Lean-authored browser applications, keep JavaScript to initialization,
  host configuration, and lifecycle management: invoke your Lean mount entry
  with `program.call(...)` (including entries marked `@[vir_startup]`, which
  `createProgram` does not run automatically), and retain `program` while the
  UI is active instead of disposing immediately. See the experimental
  [Browser](BROWSER.md) and [React](REACT.md) guides; React additionally
  requires [explicit host binding configuration](../reference/JS_RUNTIME_API.md#host-bindings)
  (`reactHostBindings` and matching `react`/`react-dom`). Editor widgets use
  the separate experimental [Infoview workflow](INFOVIEW.md).
- For custom `@[vir_js]` imports, declare them in Lean
  ([packages and host imports](LEAN_VIR_LIBRARY.md#packages-and-host-imports))
  and pass `hostBindings` (plus optional `defaultHostBindings` and `imports`)
  to `createProgram` ([runtime host configuration](../reference/JS_RUNTIME_API.md#host-bindings)).
- `createProgram` is the browser asset loader for the primary Lake workflow.
  For Node.js or custom JS/TS hosts that drive VIR directly, use the lower-level
  SDK entry points in [JS_RUNTIME_API.md](../reference/JS_RUNTIME_API.md).

For advanced lifecycle control (cancellation, `expectedExports`, overlapping
loads), see [resource lifecycle](../reference/RESOURCE_LIFETIME.md). For opaque Lean state,
see [opaque Lean state](OPAQUE_LEAN_STATE.md). For Lake internals and retained
contributor tools, see [build architecture](../reference/BUILD_ARCHITECTURE.md).

### Show loading progress

Pass `onProgress` to `createProgram` or `prepareProgramAssets`. It receives
`{ phase, loaded, total }`:

| Phase | Meaning |
| --- | --- |
| `runtime-manifest`, `program-pack` | Cumulative decoded bytes received for each concurrent download. |
| `runtime-payloads` | Combined decoded bytes of the runtime JS and Wasm (total from verified inventory). |
| `program-validation`, `compile`, `instantiate` | Start of validation, Wasm compilation, or instantiation (`loaded` and `total` are `null`). |

Track each phase separately because `program-pack` and `runtime-payloads`
events can interleave once the loader checks both descriptors. `total` is `null`
when decoded length is unknown (for example, compressed responses without an
inventory size). Non-streaming platforms report bytes once the response
completes. Callback errors are ignored and return values are not awaited; use
`signal` to cancel.

### Prepare once for interaction or workers

Import `prepareProgramAssets` and `createProgram` from the `site.runtimeModule`
URL (for example `<prefix>/<contentId>/runtime.js`). Prepare during idle time,
then instantiate when needed:

```js
const prepared = await prepareProgramAssets({ runtimeManifestUrl, programPackUrl });
const program = await createProgram({ prepared, onProgress });
```

In the same realm, reuse `prepared` for any number of independent programs
(`createProgram({ prepared })` skips the `compile` phase because
`prepareProgramAssets` already compiled the `WebAssembly.Module`). To pass the
prepared assets to an application-owned worker, mint a fresh one-shot port:

```js
const port = prepared.share();
worker.postMessage({ prepared: port }, [port]);
```

In the worker, import `createProgram` from the same `site.runtimeModule` URL and
pass `{ prepared: port }`. The loader consumes and closes the port even if
cancelled. Accept ports only from the trusted owner that prepared the assets.
The first `share()` compacts verified member bytes; each worker receives a
structured clone of those bytes plus the compiled `WebAssembly.Module` and
instantiates independent Lean state. Dispose each program when finished.

## Test a VIR pull request in your application

Pin your `lean_vir` dependency to the exact PR commit with its matching Lean
toolchain, download the `lean-vir-runtime` artifact from that commit's CI run,
and build with `VIR_RUNTIME_PACK`:

```bash
runtime_dir=$(mktemp -d /tmp/vir-runtime.XXXXXX)
gh run download "$VIR_CI_RUN_ID" --repo leanprover/lean-vir \
  --name lean-vir-runtime --dir "$runtime_dir"
packs=("$runtime_dir"/*.virres)
test "${#packs[@]}" -eq 1 && test -f "${packs[0]}" &&
  VIR_RUNTIME_PACK="${packs[0]}" lake build
```

Once a release publishes the runtime for the landed commit, verify default
acquisition in a fresh checkout with an empty Lake build cache:

```bash
env -u VIR_RUNTIME_PACK lake build
```

Worker or SDK hosts testing the same PR commit should download the matching
`lean-vir-sdk` artifact from that same CI run (`prepareRuntime` requires SDK
JS and Wasm from the exact same commit; see
[SDK installation](../reference/PACKAGE_TOOLING.md#install-the-browser-sdk-virsdk)).
