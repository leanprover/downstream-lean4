# Use VIR in an application

After adding `lean_vir` to your project, integration has three parts: mark the
functions to export, include their assets in a resource library, and tell Lake
to prepare those assets. The [Quickstart](../../examples/tutorials/quickstart/README.md)
is the complete runnable project used below.

## 1. Mark the functions JavaScript may call

In the [program module](../../examples/tutorials/quickstart/QuickstartApp/Program.lean),
use `@[vir_export]` on public entry points:

```lean
module
meta import Vir.Attributes

@[vir_export]
public def QuickstartApp.Program.greet (name : String) : String :=
  "Hello, " ++ name
```

One program can export several functions. The program module selects what Lake
builds; the full declaration name selects what JavaScript calls.

## 2. Include the assets in a resource library

Use an existing asset library or create one. Keep it separate from the library
containing your program, so building the program does not depend on its own
generated assets. Its [resource module](../../examples/tutorials/quickstart/QuickstartApp/Resources.lean)
contains:

```lean
module
public import Vir.Resources.Assets

public def QuickstartApp.Resources.resources : Vir.Resources.ResourceSet :=
  include_vir_assets (modules := #[QuickstartApp.Program])
```

This is an ordinary Lean value containing the selected program and its matching
precompiled interpreter. The include expression reads prepared assets; it does
not run a build or download them.

## 3. Add the Lake prerequisite

In [lakefile.lean](../../examples/tutorials/quickstart/lakefile.lean), register the
program and resource modules and add `needs` to the resource library:

```lean
lean_lib QuickstartProgram where
  roots := #[`QuickstartApp.Program]

lean_lib QuickstartResources where
  roots := #[`QuickstartApp.Resources]
  needs := #[`+QuickstartApp.Program:virResourcePack]
```

If the libraries already exist, add the prerequisite to the resource library's
configuration. Lake prepares the program before that library compiles. Keep the
`needs` entry: it requests the build, while the include expression uses its result.
The program must not import the resource module that embeds it.

For a dependency-owned program, qualify only the Lake key, such as
`@producer/+Program.Module:virResourcePack`. The literal include uses the full
semantic module name without that package qualifier. Custom source/build roots
and quoted module names need no authored generated paths.

## Run the complete example

The Quickstart includes the dependency, publisher and browser page. From the
repository root:

```bash
cd examples/tutorials/quickstart
lake exe publish _site
python3 -m http.server --directory _site 8000
```

Open <http://localhost:8000/> to see **Hello, world**. You can copy out the
authored example with its VIR v4.37.0-rc2 release pin and matching
[toolchain](../../examples/tutorials/quickstart/lean-toolchain). Lean/Elan, Git
and `curl` are build prerequisites. Python is only the example HTTP server.
No npm, WASI SDK, supplied pack or repository website build is needed.

## Publish with the application's writer

[Main.lean](../../examples/tutorials/quickstart/Main.lean) calls
`resources.forSite "lib/vir"`, writes the returned `files`, and records the
returned loader paths in `app.json`. The Quickstart reads its program path from
`site.programPacks` and passes it as `programPackUrl`. The runtime
uses a directory containing its ESM module and Wasm. Each program uses a single
`.virres` file containing its package set and all its members. Existing asset
writers can write the returned inventory directly.

`forSite` performs no I/O. The host owns other-asset conflicts, stale files and
publication failure; the simple example writer is not transactional. Program
generation remains independent of acquiring the precompiled interpreter.
Missing acquisition is an error, never an implicit Wasm source build.
Default acquisition requires a clean Git dependency whose exact VIR commit has
published runtime assets. For an unreleased revision, local edits or a source
archive, set `VIR_RUNTIME_PACK` to an explicitly built matching `.virres` file
before running Lake. Its planned content ID is checked against cache, stage and
downloaded bytes; replacing that file after planning cannot change the selected
identity. See [runtime production](../reference/RESOURCE_BUNDLES.md#runtime-production).

The page/JavaScript are embedded with Lean's standard `include_str`. An ordinary
Lake input-directory dependency tracks those files, so frontend edits rebuild
the publisher without regenerating the Lean program.

## Test a VIR pull request in your application

Pin your application's VIR dependency to the exact PR commit and use its Lean
toolchain. Download the `lean-vir-runtime` artifact from the VIR CI run for that
commit. From the application's root, set `VIR_CI_RUN_ID` to that run's numeric
ID and run the following in Bash.

```bash
runtime_dir=$(mktemp -d /tmp/vir-runtime.XXXXXX)
gh run download "$VIR_CI_RUN_ID" --repo leanprover/lean-vir \
  --name lean-vir-runtime --dir "$runtime_dir"
packs=("$runtime_dir"/*.virres)
test "${#packs[@]}" -eq 1 && test -f "${packs[0]}" &&
  VIR_RUNTIME_PACK="${packs[0]}" lake build
```

`VIR_RUNTIME_PACK` points to the downloaded pack by absolute path. Lake
validates the pack during the build. The published site includes its runtime
assets and can be served independently of the pack file.

After the release publishes a runtime for the landed VIR commit, pin that
commit and check default acquisition separately in a fresh application
checkout with an empty Lake build cache.

```bash
env -u VIR_RUNTIME_PACK lake build
```

## Initialize once and call Lean

[main.js](../../examples/tutorials/quickstart/web/main.js) reads the generated
configuration beside itself, resolves its paths relative to that configuration,
imports the selected runtime and calls:

```js
program.call("QuickstartApp.Program.greet", "world");
```

It displays module-import, creation or call failures, including the diagnostic
in `error.cause` when present. The browser console receives the original error
object. The page disposes the finite program without retrying initialization
or replaying a failed call. The whole published directory
can move or be hosted under a nested URL with JavaScript, JSON and Wasm content
types.

VIR generates the interface from the root's `@[vir_export]` and `@[vir_startup]`
declarations. Startup hooks are callable, not automatically executed. Separate
creations have independent Lean state. For two-way interop, `Vir.Js` provides
exact JavaScript values, Lean-backed handles and callbacks. Applications with
`@[vir_js]` imports can supply `hostBindings` to `createProgram`. The
`defaultHostBindings` and `imports` options follow the
[runtime host configuration](JS_API.md#host-bindings).
[Optional contracts/lifecycle](RESOURCE_LIFETIME.md)
and [opaque Lean state](OPAQUE_LEAN_STATE.md) document capabilities beyond this
first call; they are not additional application setup steps.

[Build internals](BUILD_WORKFLOWS.md) account for retained developer tooling.
DOM/React/editor integrations remain [experimental](../SUPPORT.md).

### Show loading progress

Pass `onProgress` to `createProgram` or `prepareProgramAssets`. The callback
receives `{ phase, loaded, total }`.

| Phase | Meaning |
| --- | --- |
| `runtime-manifest`, `program-pack` | Decoded bytes received for each response. These downloads run concurrently. |
| `runtime-payloads` | Combined decoded bytes of the runtime's JavaScript and Wasm. The verified inventory supplies the total. |
| `program-validation`, `compile`, `instantiate` | Start of validation, Wasm compilation or instance creation and installation. Both byte fields are `null`. |

During a download, `loaded` is cumulative for its phase. `total` is `null`
when the decoded length is unknown, including compressed responses without an
inventory size. When the platform cannot stream a response, the callback
reports the bytes together after reading it. The loader ignores callback
errors and does not await its return value. Use `signal` to cancel.

### Prepare once for interaction or workers

Import `prepareProgramAssets` and `createProgram` from the generated
`runtime.js`. Start preparation during idle time, then pass the returned
handle when the application needs a program.

```js
const prepared = await prepareProgramAssets({ runtimeManifestUrl, programPackUrl });
const program = await createProgram({ prepared, onProgress });
```

In the same realm, reuse that handle for any number of independent programs.
For each application-owned worker, send a fresh one-shot port.

```js
const port = prepared.share();
worker.postMessage({ prepared: port }, [port]);
```

In the worker, import `createProgram` from the same runtime URL and pass the
received `prepared` port. The loader consumes and closes the accepted port
even if creation is cancelled. Accept a port only from the trusted owner that
prepared the assets. The first `share()` compacts the verified package members.
Each worker receives a structured clone of those member bytes and the compiled
`WebAssembly.Module`. Each creation
instantiates and installs its own program, with independent Lean state and host
configuration. Dispose each program when finished.
