# JavaScript Runtime API

This reference documents the lower-level JS/TS SDK runtime API
(`web/src/vir-runtime.js` and `web/src/vir-runtime-node.js`) for Node.js,
custom JS hosts, minimal interop glue, and direct package-set loading. For
VIR's primary Lean-first browser workflow ([SUPPORT.md](../SUPPORT.md)), start
with [Application setup](../guides/APPLICATION_SETUP.md) (`createProgram`),
[Data boundaries](../guides/DATA_BOUNDARIES.md), and the Lean UI guides
([Browser](../guides/BROWSER.md), [React](../guides/REACT.md),
[Infoview](../guides/INFOVIEW.md)).

Core runtime loading, object ownership, and minimal two-way interop are
**supported**; default browser DOM/React/Infoview providers and automatic
record/inductive conversion remain **experimental** ([SUPPORT.md](../SUPPORT.md)).

## Entry points and distribution

| Distribution | Entry module | Interface |
| --- | --- | --- |
| Library-prepared app resources | Bundle's `site.runtimeModule` (`runtime.js`) | `createProgram` → `{ status, call, callWith, dispose }`; `prepareProgramAssets` → `{ share }` prepared handle passed into `createProgram` ([RESOURCE_BUNDLES.md](RESOURCE_BUNDLES.md#browser-facade-resource-programjs)) |
| SDK archive (`lake build :virSdk`) | `js/vir-runtime.js` / `js/vir-runtime-node.js` | `prepareRuntime` (owned programs from bytes and worker handoff via `PreparedRuntime.share()`; [RESOURCE_LIFETIME.md](RESOURCE_LIFETIME.md#owned-programs-from-in-memory-bytes)), `createVirRuntime`, `createVirRuntimeFactory`, `VirRuntimeFactory` |
| Host-binding factories | `js/vir-host-bindings.js`, `js/vir-react-host-bindings.js` | Built-in browser & React 19 provider factories (`vir-react-host-bindings.js` imports `react`, `react-dom`, `react-dom/client`) |

Checkout / mapped-package specifiers (private npm package; not on npmjs):
`lean-vir`, `lean-vir/vir-runtime-node`, `lean-vir/host-bindings`, and
`lean-vir/react-host-bindings`. Treat nested `runtime/`, `resources/`, `host/`,
and `react/` files as revision-locked internals (see
[DEVELOPER_GUIDE.md](../DEVELOPER_GUIDE.md#managed-runtime-composition)).

Always construct managed runtimes through `createVirRuntime`,
`createVirRuntimeFactory`, `VirRuntimeFactory`, `prepareRuntime`, or
`createProgram`—every managed instance has an attached `VirHostState`. Direct
construction of `runtime/core.js` is an internal test harness operation only.

### TypeScript

The SDK ships a `.d.ts` file beside each entry module. TypeScript 5.0 or later
finds them without further setup. JavaScript users can ignore them, and VIR
never needs a TypeScript compiler.

Calls return `unknown` unless you describe the exports you use:

```ts
import { createVirRuntime } from "./js/vir-runtime.js";

interface GreeterExports {
  "Greeter.greet": (name: string) => string;
  "Greeter.count": () => bigint;
}

const vir = await createVirRuntime<GreeterExports>({ wasmUrl, irPackageSet });
const text = vir.call("Greeter.greet", "Ada"); // string
```

VIR does not compare this interface with the loaded program. Take the types from
[JS_VALUES.md](JS_VALUES.md), or pass `expectedExports` to check Lean signatures
when a program is created.

A resource bundle's `runtime.js` is imported by URL, so name its type at the
import. The SDK's `js/resource-program.d.ts` describes it:

```ts
type Loader = typeof import("./js/resource-program.js");
const { createProgram }: Loader = await import(runtimeModuleUrl);
const program = await createProgram<GreeterExports>({ runtimeManifestUrl, programPackUrl });
```

If you depend on the `lean-vir` package instead of the SDK archive, use
`typeof import("lean-vir/resource-program")`. That entry has types only.

Node projects that set `lib` need `"DOM"` in it, which is where TypeScript keeps
the `WebAssembly` types, unless they use `skipLibCheck`.

### Matching runtime assets

**Always deploy JS runtime modules and Wasm binaries from the same VIR revision
and build.** Refresh your build setup, SDK/runtime, deployed assets, and
browser caches together after updating VIR. See the [contract versions](GENERATE_PACKAGE.md#version-changes).
Mixing revisions is unsupported and has undefined behavior even if
instantiation succeeds or ABI numbers match. Retired interfaces are removed
without compatibility adapters ([API change policy](../../CONTRIBUTING.md#api-changes)).

## Wasm artifact selection

SDK archives ship two profiles under `wasm/`:
- `vir-upstream.wasm` — stripped release build (default).
- `vir-upstream.dev.wasm` — optimized, unstripped companion for debugging/CPU
  profiling (not `-O0`).

Set `debugWasm: true` (derives `*.dev.wasm` from `wasmUrl`) or pass
`wasmDebugUrl` on SDK factory calls. (Resource bundles ship only release
`runtime.wasm` and have no `debugWasm` option.)

The default browser transport uses the document base at factory construction,
even when it fetches Wasm later. Custom `fetchBytes` functions receive string
paths as supplied. Even a wrapper such as `url => fetchBytes(url)` resolves
a relative path when the wrapper runs. To keep the original selection across
navigation, pass `wasmUrl: new URL("vir-upstream.wasm", document.baseURI)`.

## Host bindings

Browser and Node entry points read `imports`, `hostBindings`,
`defaultHostBindings` and `requireHostBindings` once from own properties,
including non-enumerable ones. They ignore inherited host options and retain
references to the supplied bindings.

Omit `defaultHostBindings` or pass `undefined` for platform defaults. The
browser supplies JS, DOM and Infoview bindings. Node supplies environment-neutral
JS and console bindings. Pass `null` to disable defaults. Explicit `hostBindings`
take precedence. The application owns preconstructed binding maps. VIR owns
and disposes each fresh provider returned by a `defaultHostBindings` function.

By default, a missing binding throws a `TypeError` only when Lean calls it. Pass
`requireHostBindings: true` to find missing bindings when the program is
installed, before any Lean code runs. The error lists every missing target:

```text
Vir host import bindings not found: app.greetHost, react.useState
```

The check covers all imports in the program's manifest, so it also reports
targets that the program never calls. It sees only the binding maps, as they are
at installation. Leave it off if your `imports` function replaces
`env.vir_js_call_objects` to serve other targets. `createProgram` rejects with a
`ProgramCreationError` whose `cause` is that `TypeError`.

Enable browser React 19 roots by composing the factory explicitly (passing a
preconstructed React map is rejected so disposal reaches every React root):

```js
import { createVirRuntimeFactory } from "lean-vir";
import { createBrowserHostBindings } from "lean-vir/host-bindings";
import { createBrowserReactHostBindings } from "lean-vir/react-host-bindings";

const factory = createVirRuntimeFactory({
  wasmUrl: "vir-upstream.wasm",
  defaultHostBindings: () =>
    createBrowserHostBindings({
      reactHostBindings: createBrowserReactHostBindings,
    }),
});
```

Native children of a VIR error boundary can import `useBoundarySignal` and
`useCommittedEffect` from `lean-vir/react-host-bindings`. See the
[React guide](../guides/REACT.md#error-boundaries-and-shared-boundary-signal-uireacterrorboundary)
for per-setup cancellation and stale reply checks.

Signal-taking Lean effects also need `browser.abortSignal.setup`, supplied by
`createBrowserHostBindings` above. Combining only React and event bindings
omits setup and timers. [Unmount owned roots](../guides/REACT.md#closing-a-program)
before disposal so returned Lean cleanups run while their interpreter is live.

When composing individual binding groups with active registrations, share one
`createHostLifecycle()` from `lean-vir/host-bindings`. See
[HOST_BINDINGS.md](HOST_BINDINGS.md) for the complete target map, custom
bindings, callback lifetime, rollback, and UI cleanup vs disposal rules.

## Module package sets

Load a Lake `:vir` descriptor URL, a `fetchIrPackageSet` result, or a non-empty
dependency-first/root-last array of `.irpkg` member bytes (a single `.irpkg` is
a one-member set; see `/runtime-example.html` for a live browser sample):

```js
import { createVirRuntimeFactory } from "lean-vir";

const factory = createVirRuntimeFactory({ wasmUrl: "vir-upstream.wasm" });
const packageSet = await factory.fetchIrPackageSet(
  "ModuleSetFixture/Root.irpkg-set.json",
);
let vir = await factory.createRuntime({ irPackageSet: packageSet });
console.log(vir.call("ModuleSetFixture.Root.answer"));
```

- `fetchIrPackageSet(url)` validates the descriptor, fetches members in
  parallel, and verifies byte lengths and SHA-256 digests (`fetchBytes` factory
  option overrides transport). Member paths resolve against the descriptor
  URL selected when loading starts. Later page navigation or reuse of the
  input `URL` cannot move those requests. Compare returned URLs by `href`.
- `createRuntime` snapshots caller-supplied member bytes and validates all
  members, dependency-first/root-last order, and toolchain/format agreement
  **before** instantiating Wasm.
- Calling `factory.createRuntime()` without `irPackageSet` lets you install one
  package set later via `vir.loadIrPackageSetBytes(members)`. Each runtime owns
  at most one package generation (a second installation throws).
- Entry points also export `IR_PACKAGE_SET_FORMAT`, `IR_PACKAGE_SET_VERSION`,
  and `PACKAGE_TARGET_MODE` for inspection tooling.

## Runtime generations

Reuse one compiled `WebAssembly.Module` across fresh instances via
`createVirRuntimeFactory({ wasmUrl })` or `{ wasmModule }`:

```js
// nextMembers: dependency-first/root-last Uint8Array[] or a fetchIrPackageSet() result
const next = await factory.createRuntime({ irPackageSet: nextMembers });
const previous = vir;
vir = next;
previous.dispose();
```

If creating `next` fails, `vir` stays usable. Select the new generation before
disposing the old one so cleanup errors propagate while you hold `next`.
Disposal is terminal and idempotent; unmount React UI before hard `dispose()`
([UI cleanup vs disposal](HOST_BINDINGS.md#ui-cleanup-versus-runtime-disposal)).

## Calls and manifest

See [JS_VALUES.md](JS_VALUES.md) for all JS ↔ Lean value conversion rules.

- `vir.call(entry, ...args)` — calls an export by full Lean declaration name
  (`Duplicate.entry` and `Duplicate_entry` are distinct).
- `vir.callWith(options, entry, ...args)` — sets `argumentRepresentation` and
  `resultRepresentation` (`"native"` default or `"json-safe-v1"`). Validates
  selected domains before lowering or invoking
  ([JSON_SAFE_CODECS.md](../guides/JSON_SAFE_CODECS.md)).
- `vir.callTimed(entry, ...args)` — returns `{ value, timings }` with
  `{ marshalMs, executeMs, decodeMs, hostMs, totalMs }`:
  - `marshalMs`: argument lowering + `argv` buffer construction.
  - `executeMs`: synchronous `vir_call_resolved_objects` (includes nested `hostMs`).
  - `decodeMs`: error check, result lifting, and cleanup.
  - `totalMs`: independent wall time around the whole call (phases are not
    strictly additive; failed calls throw without returning timings; plain
    `call` does not read the clock).
- `vir.runStartupEntries()` — invokes zero-arg `startup: true` exports in
  manifest order once per runtime. Repeated calls after success are no-ops;
  failure stops the sequence without rolling back prior effects, and later
  calls fail without retrying. Synchronous reentry does not recurse.
- `vir.interfaceManifest` — resolved, deeply frozen manifest (wire `interfaces`
  table resolved to shared objects; use `structuredClone(...)` if editing for
  inspection).
- `vir.packageMetadata` — `vir.interfaceManifest.metadata` (no wall-clock
  generation timestamp).
- `vir.packageInfo` — `{ count, byteLength, packageCount, interfaceExports, hostImports, metadata, packageSet }`.

## WASI and low-level imports

The default WASI Preview 1 import table provides `CLOCK_MONOTONIC` via
`performance.now()` (non-decreasing per instance; other clocks return `ENOSYS`),
succeeds on `sched_yield`, reports an empty environment, sends stderr lines to
`console.error`, throws on `proc_exit`, returns `NOSYS`/`BADF` for args, poll and
other fd operations, and rejects unknown imports before instantiation.

Object-style `imports` options override the default table; a custom `imports`
function must call `createVirImports(module, overrides, hostState)` (or install
`env.vir_js_call_objects` and `env.vir_js_uncaught` when required). Raw Wasm
instances must call `_initialize()` once before any other export.

## Errors and recovery

Three exported error classes mark the failures that callers handle differently:

| Class | Thrown when | Fields |
| --- | --- | --- |
| `LeanError` | Lean code raises an error and does not catch it. | `message` |
| `LeanArgumentError` (a `TypeError`) | An argument does not fit its Lean type. The function that it was passed to did not run. | `argument`: Lean parameter name (`arg1` and so on when it has none), `null` for a callback argument; `index`: position from 0 |
| `ProgramCreationError` | `prepareRuntime`, `prepareProgramAssets` or `createProgram` fails after accepting its options. | `phase`, `context`, `cause`, optional `cleanupError` ([error contract](RESOURCE_BUNDLES.md#browser-lifecycle)) |

```js
import { LeanArgumentError, LeanError } from "./js/vir-runtime.js";

try {
  show(vir.call("Greeter.greet", input));
} catch (error) {
  if (vir.failure !== null) throw error; // Retired: create a new runtime.
  if (error instanceof LeanError) showMessage(error.message);
  else if (error instanceof LeanArgumentError) markInvalid(error.argument);
  else throw error;
}
```

The class says where an error started, not what state the runtime is in. Host
code can call Lean again, and an error from that inner call can reach the outer
caller unchanged. Lean code in the outer call may then have run already, and the
error retires the runtime if it escapes a pure host import. Check
`runtime.failure`, or `program.status` for an owned program, before you go on.
A call with the wrong number of arguments throws a plain `Error`.

A resource bundle's `runtime.js` exports the same classes. Every SDK copy and
bundle has its own, so `instanceof` fails for an error from another copy.
Compare `error?.name` there, since a thrown value can be `null`:
`"LeanError"`, `"LeanArgumentError"` or `"ProgramCreationError"`. Cancelled
creation is named `"AbortError"`, and an expired deadline `"TimeoutError"`.

Other failures have no class of their own. For a retired runtime, check
`runtime.failure` or `program.status`: the first fatal error can be any value
that host code threw. A host binding whose result does not convert raises a
plain `TypeError`, because the caller's arguments were fine.

- **Catchable errors:** Every synchronous throw from a `RuntimeM`/`DomM`/`ReactM`
  host binding (built-in, custom, wrapped, or overridden) and host lookup,
  arity, conversion, or unexpected-Promise failures reach Lean's `catch` as
  `Lean.Vir.Error.js` after VIR rolls back its transaction
  ([JS_EXCEPTIONS.md](../guides/JS_EXCEPTIONS.md)). Uncaught `.js` values leave
  exports, callbacks, and startup hooks as the exact thrown JavaScript value
  (`Object.is` identity, uninspected—whatever value was thrown, including
  `Error`, cross-realm `Error`, `DOMException`, primitives, `null`, `undefined`,
  ordinary `Proxy` objects, and values React throws to suspend); uncaught
  `.lean message` errors throw a `LeanError` with that message. Neither retires
  the runtime by itself.
- **Lean panics:** `panic!` and failed `xs[i]!` accesses report their message
  through `console.error` and continue with the type's default value, as in
  native Lean. Internal runtime panics (such as reading an empty `ST.Ref`) are
  also reported there, and retire the instance with `Lean runtime error: <message>`.
- **Fatal retirement:** A failed transactional rollback (`AggregateError`),
  resource-root table exhaustion, a pure host-import throw, an escaping Wasm
  trap, or any failure **after** package initializers start permanently retires
  the runtime (create a fresh instance from the factory). A terminal fault
  cannot be cleared or swallowed across synchronous re-entry. Errors before
  initializers run may retry on an empty runtime. Disposing during argument
  conversion rejects before entering Lean.
- **`runtime.failure`:** Read-only `Error | null` (retains the first fatal
  error; Wasm-side traps start with `"Lean runtime error:"` with the trap as
  `cause`). Cannot be reset.
- **`runtime.onFailure(listener)`:** Returns an idempotent unsubscribe
  function; delivers the first fatal failure once in a microtask (including if
  already failed). Listener throws log to `console.error` and never mask the
  original failure.
- **Post-failure cleanup:** Fatal failure disposes runtime-owned fresh host
  providers in a microtask (use `onFailure` to clean up app-owned maps or DOM
  listeners). `dispose()` remains idempotent after failure and clears Wasm
  resource roots via the post-trap-safe export without re-entering Lean heap
  cleanup ([OBJECT_ABI.md](OBJECT_ABI.md#post-trap-resource-root-invariants)).
  If background cleanup fails, `dispose()` reports bounded diagnostics.
  A value that cannot be formatted gets a fallback message. The first fatal
  error stays in `runtime.failure`. Keep the runtime's `exports` facade intact.

## Limits and trust boundary

- Loads descriptor-ordered format-14 `.irpkg` sets (never `.olean` or raw `.ir`).
- Host imports are synchronous, capped at **15** JS value arguments (erased
  parameters and world tokens are separate), and never await Promises
  (suspending Lean on a Promise requires a future JSPI boundary).
- `.irpkg` bytes and embedded manifests are trusted generated artifacts
  ([REVIEW_ASSUMPTIONS.md](../development/REVIEW_ASSUMPTIONS.md),
  [IRPKG_FORMAT.md](IRPKG_FORMAT.md#validation-and-trust-limits)).
- For local package generation and `/dev.html`, see
  [PACKAGE_TOOLING.md](PACKAGE_TOOLING.md).
