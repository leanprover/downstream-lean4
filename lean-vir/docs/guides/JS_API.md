# JavaScript Runtime API

The [support scope](../SUPPORT.md) covers runtime loading, object ownership and
minimal two-way interop. This reference also describes experimental DOM/UI
providers and automatic conversion of records and custom inductives. The default
browser entry includes experimental providers; using that entry does not expand
official support.

`web/src/vir-runtime.js` loads `vir-upstream.wasm`, loads a non-empty set of
manifest-bearing `.irpkg` members, and exposes their aggregate Lean declarations
through a generic JavaScript call API without requiring callers to manage WASM
memory. A focused `.irpkg` is loaded as a one-member set.

Applications use `createProgram` with a library-prepared runtime manifest and
program pack; start with [application setup](EMBEDDED_RESOURCES.md) and
[data boundaries](DATA_BOUNDARIES.md) to choose between in-memory handles,
native calls, and `json-safe-v1` wire codecs.
This page documents the underlying runtime API for contributors and existing
hosts. [Direct runtime calls](CALL_LEAN_FROM_JS.md) is a repository development
example, not another application workflow.

## Entry points and distribution

The resource loader and the SDK expose different interfaces to the same
interpreter:

| Distribution | JavaScript entry | Available interface |
| --- | --- | --- |
| Library-prepared application resources | The runtime bundle's `runtime.js` | `createProgram` opens URLs or a prepared handle and returns `status`, `call`, `callWith` and `dispose`. `prepareProgramAssets` verifies and compiles reusable assets. |
| SDK archive for custom hosts and existing integrations | `js/vir-runtime.js` or `js/vir-runtime-node.js` | `prepareRuntime` for owned programs; `createVirRuntime` and `createVirRuntimeFactory` for direct call, host-binding and object APIs. |

SDK `prepareRuntime` verifies selected in-memory runtime bytes and returns a
reusable program creator. It additionally needs a matching resource runtime
bundle's envelope and independently expected content ID;
see [in-memory program admission](RESOURCE_LIFETIME.md#owned-programs-from-in-memory-bytes).

The resource entry accepts `onProgress` for downloads and startup phases.
Call `createProgram({ runtimeManifestUrl, programPackUrl })` for one load,
or pass `{ prepared }` from `prepareProgramAssets` for reuse in the same realm
or through a one-shot port to a trusted worker. See the [progress and preparation guide](EMBEDDED_RESOURCES.md#show-loading-progress).

Both resource `createProgram` and SDK `prepareRuntime` accept `hostBindings`,
`defaultHostBindings`, and `imports` while keeping each owned program's runtime
private. These options configure instantiation. The URL loader still verifies
the acquired resources before creating the instance. Hosts needing
the direct runtime/object APIs use the low-level SDK factory with a matching
Wasm and package set. See
[SDK acquisition](PACKAGES.md#install-the-browser-sdk) for its prerequisites.
Official support still follows the [support scope](../SUPPORT.md) within each
interface; experimental providers remain experimental in either distribution.

### Imports from the checkout or SDK

The module is also exposed through this checkout's package entry point. The
repository npm package is private; the specifiers below assume a local package
or a host-configured mapping, not an `npm install lean-vir` distribution. Prepared
application assets use the loader described in the application guide.

```js
import { createVirRuntime, VIR_HOST_DISPOSE } from "lean-vir";
```

Node tests and command-line tools can import the environment-neutral wrapper:

```js
import {
  createVirRuntime,
} from "lean-vir/vir-runtime-node";
```

It does not emulate a DOM or React. Packages with browser imports must run in a
browser or receive an explicit external `hostBindings` implementation.

Custom hosts can import the built-in binding factories directly:

```js
import {
  createBrowserDocumentHostBindings,
  createBrowserElementHostBindings,
  createHostLifecycle,
} from "lean-vir/host-bindings";
```

Browser apps that render `Lean.Vir.React.Node` import the React binding factory
from the separate React entry point:

```js
import { createBrowserReactHostBindings } from "lean-vir/react-host-bindings";
```

When composing groups that create active registrations, pass the same
`createHostLifecycle()` so their owner can terminate them together. Return the
composed map from a per-runtime `defaultHostBindings` function to transfer its
cleanup to VIR; an application that supplies a preconstructed map owns its cleanup.
Passive JavaScript values need no shared store.

## WASM Artifact Selection

SDK archives ship two interpreter artifacts under `wasm/`:

- `vir-upstream.wasm`: stripped release artifact, used by default.
- `vir-upstream.dev.wasm`: optimized, unstripped companion artifact for
  debugging. It is not an `-O0` build.

The application resource pack contains its selected release interpreter as
`runtime.wasm`. Its `createProgram` loader has no `debugWasm` option; the debug
selection below belongs to the SDK API.

Hosts that serve both SDK files beside each other can opt into the debug
artifact by setting `debugWasm: true`:

```js
const vir = await createVirRuntime({
  wasmUrl: "vir-upstream.wasm",
  debugWasm: true,
  irPackageSet: [await fetchBytes("fixtures-basic.irpkg")],
});
```

When `debugWasm` is true, the runtime derives `*.dev.wasm` from `wasmUrl`.
Pass `wasmDebugUrl` when the debug artifact lives at a different URL. If no
`wasmUrl` is supplied, the factory defaults to `vir-upstream.wasm`.

### Matching runtime assets

**Use JavaScript runtime modules and Wasm binaries from the same VIR
revision/build. Users must refresh their build setup after updating VIR.**
Rebuild or acquire the matching SDK/runtime, rerun the application's normal
build to refresh its deployed assets, and replace the JavaScript modules and
both Wasm profiles together. Refresh stale browser/deployment caches so they
serve that same build. VIR contributors should follow the
[repository setup and artifact commands](../HARNESS.md).

The resource loader expects compatibility 24 for both runtime and program
bundles.

Mixing old JavaScript with new Wasm, or the reverse, is unsupported and has
undefined behavior. Instantiation may succeed without establishing compatible
execution or disposal. An unchanged runtime ABI version number does not make
different revisions interchangeable. VIR provides no compatibility guarantee or
adapter for mixed runtime revisions; refreshing the build and deployed assets is
the user's responsibility. Retired interfaces are removed under the
[API change policy](../../CONTRIBUTING.md#api-changes).

## Runtime Module Map

The browser app, Node wrapper and SDK share the same managed runtime.

| Public entry | Role |
| --- | --- |
| `vir-runtime.js` | Browser runtime factories with default host providers. |
| `vir-runtime-node.js` | Node runtime factories with environment-neutral value and console providers. |
| `vir-host-bindings.js` | Common and browser host binding factories. |
| `vir-react-host-bindings.js` | React 19 bindings. Imports `react`, `react-dom` and `react-dom/client`. |

See the [managed runtime composition](../development/MANAGED_RUNTIME_COMPOSITION.md)
for the canonical internal module map and ownership boundaries.

Application code normally imports only `lean-vir`, `lean-vir/vir-runtime-node`,
`lean-vir/host-bindings`, or `lean-vir/react-host-bindings`. React browser
bindings are intentionally exported only from
`lean-vir/react-host-bindings`, keeping `lean-vir/host-bindings` free of React
and `react-dom/client` dependencies.
The SDK archive also contains the nested `runtime/`, `host/`, and `react/`
modules because those public entry files use relative imports. Treat those
nested modules as revision-locked internals unless this document explicitly
names an entry point above.

Create managed runtimes through `createVirRuntime`, `createVirRuntimeFactory`,
or the public `VirRuntimeFactory`. All these paths attach an internal host state,
including in Node or when binding maps are null/empty. Direct construction of
`runtime/core.js`'s `VirRuntime` is an internal harness operation, not a supported
application creation API; its optional fields permit focused ABI test fixtures,
not arbitrary combinations with the full factory lifecycle contract.

## Host Bindings

The browser runtime installs the built-in JavaScript value, browser and Infoview
host bindings by default. The complete target map, factory list, custom binding
rules, and cleanup behavior are documented in the
[host bindings reference](../reference/HOST_BINDINGS.md#active-resources).

For both browser and Node entry points, omitting `defaultHostBindings` selects
the platform defaults. Set `defaultHostBindings: null` to disable those defaults
while keeping any explicit `hostBindings`.

Preconstructed `hostBindings` and `defaultHostBindings` maps are application-owned.
A `defaultHostBindings` function transfers ownership of each fresh provider and
its cleanup scope to VIR. Use a map for shared services and a builder for
per-runtime providers; the browser and Node entry points accept both forms.

The experimental `Vir.Browser` layout and DOM bindings pass native browser
objects through the bridge. `ResizeObserver.create` accepts a native callback
with the entries array and observer as its two arguments. Call
`ResizeObserver.disconnect` and remove registered event listeners while their
owner is live. Event registration uses the browser's default options.
`HTMLElement.getHidden` preserves both booleans and the native `"until-found"`
string. `Fetch.fetch`, `Response.text`, and `Response.json` return native
promises. `Response.json` leaves the result shape erased for the caller to check.

To enable browser React roots while keeping non-React imports free
of React dependencies, compose the React binding group explicitly:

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

The `reactHostBindings` option is deliberately a factory. The browser host
passes its own lifecycle to that factory so runtime disposal reaches every
React root; preconstructed binding maps are rejected.

## Browser Usage

```js
import { createVirRuntime, fetchBytes } from "./src/vir-runtime.js";

const createForMember = async (path) =>
  createVirRuntime({
    wasmUrl: "vir-upstream.wasm",
    irPackageSet: [await fetchBytes(path)],
  });

const vir = await createForMember("fixtures-basic.irpkg");
const hostVir = await createForMember("demo-host.irpkg");
const prettyVir = await createForMember("pretty-printer.irpkg");
const leanVir = await createForMember("fixtures-lean.irpkg");

console.log(vir.call("fib", 12));
console.log(vir.call("SortDemo.demo"));
console.log(vir.call("SortDemo.demoFromArray", [4, 1, 3, 2]));
console.log(vir.call("Vir.Fixtures.Basic.stringUtf8RoundtripScore", "Aé∀Z"));
console.log(vir.call("Vir.Fixtures.Basic.byteArrayInputScore", Uint8Array.of(65, 66, 67)));
console.log(hostVir.call("HostInterop.titleHandshake", "browser handshake"));
console.log(
  prettyVir.call(
    "Vir.Fixtures.FormatPretty.formatPrettyCaseAtWidth",
    "list",
    12,
  ),
);
console.log(
  leanVir.call("Vir.Fixtures.ExprPrinter.exprKindScore", {
    kind: "bvar",
    index: 4,
  }),
);
```

There is also a minimal browser page at `/runtime-example.html` that imports the
runtime directly and prints sample calls.

## Module Package Sets

Lake's `:vir` facet writes a package-set descriptor whose members are
ordered dependencies first and public root last. Load it directly by URL:

```js
const vir = await createVirRuntime({
  wasmUrl: "vir-upstream.wasm",
  irPackageSet: "ModuleSetFixture/Root.irpkg-set.json",
});

console.log(vir.packageInfo.packageCount);
console.log(vir.call("ModuleSetFixture.Root.answer"));
```

`irPackageSet` accepts a descriptor URL, the structured value returned by
`fetchIrPackageSet`, or a non-empty array of member bytes in descriptor order.
`factory.createRuntime()` may also omit `irPackageSet`; in that case,
`vir.loadIrPackageSetBytes(members)` installs the first package set after the
Wasm module has been compiled. A runtime owns at most one package generation.
Calling the method after a successful installation throws before changing the
installed generation; create another runtime from the same factory instead.
`packageInfo.count` is the aggregate declaration count; `packageInfo.byteLength`
is the sum of all members.

To separate transport from runtime creation, use the factory fetch API:

```js
const factory = createVirRuntimeFactory({ wasmUrl: "vir-upstream.wasm" });
const packageSet = await factory.fetchIrPackageSet(
  "ModuleSetFixture/Root.irpkg-set.json",
);
const vir = await factory.createRuntime({ irPackageSet: packageSet });
```

`fetchIrPackageSet` validates the descriptor, resolves normalized relative
member paths, fetches them in parallel, and verifies every declared byte length
and SHA-256. Runtime creation then parses every member before Wasm instantiation,
binds its embedded `packageSetMember` module and role to the descriptor entry,
requires dependency-first/root-last order, and rejects mixed Lean toolchain or
format identities. It returns `{ format, version, descriptorUrl, members }`; each
member preserves its `module`, `role`, resolved `url`, integrity metadata, and
`bytes`. Passing that structured value as `irPackageSet` keeps transport
identity in `vir.packageInfo.packageSet`; runtime metadata omits the member
bytes. Passing a byte array is the low-level form for hosts that intentionally
manage descriptor transport themselves; embedded member identities, order, and
toolchain consistency are still validated, and `packageInfo.packageSet` is
`null`. A custom `fetchBytes` factory option can
provide filesystem, cache, or authenticated transport semantics.

The runtime validates or fetches `irPackageSet` before instantiating Wasm. An
invalid descriptor object, empty byte array, or failed member integrity check
therefore cannot allocate a throwaway interpreter instance.
Runtime creation snapshots caller-provided member bytes before asynchronous
verification and Wasm acquisition. Later mutations to the supplied arrays do
not change the package being installed.

The browser and Node runtime entry points also export
`IR_PACKAGE_SET_FORMAT`, `IR_PACKAGE_SET_VERSION`, `PACKAGE_TARGET_MODE`, and
the package-target label/format helpers for tooling that inspects or presents
these contracts. Applications that only consume Lake-generated sets do not
need to use these constants directly.

## Reusing The Compiled Module

Use a factory when creating multiple fresh interpreter instances from the same
WASM module:

```js
import { createVirRuntimeFactory, fetchBytes } from "./src/vir-runtime.js";

const factory = createVirRuntimeFactory({ wasmUrl: "vir-upstream.wasm" });
const packageMemberBytes = await fetchBytes("fixtures-basic.irpkg");

const first = await factory.createRuntime({
  irPackageSet: [packageMemberBytes],
});
const second = await factory.createRuntime({
  irPackageSet: [packageMemberBytes],
});
```

## Runtime Generations

Use a factory to create a fresh runtime for each package generation. The
compiled `WebAssembly.Module` is reused, while interpreter state, callbacks,
handles, runtime-created host resources and package-local caches remain
generation-local:

```js
const factory = createVirRuntimeFactory({ wasmUrl: "vir-upstream.wasm" });
let vir = await factory.createRuntime({
  irPackageSet: firstPackageMembers,
});

const next = await factory.createRuntime({
  irPackageSet: secondPackageMembers,
});
const previous = vir;
vir = next;
previous.dispose();
console.log(vir.call("SecondPackage.entry"));
```

An SDK host that already owns a matching compiled module can supply
`createVirRuntimeFactory({ wasmModule })`. The factory instantiates it using
the same host configuration and runtime lifecycle as its byte and URL inputs.

If creation of `next` fails, the existing `vir` remains usable because it has
not been disposed. Dispose a generation only when its callbacks, handles and
runtime-owned host resources should become invalid. Select the new generation
before disposing the previous one, so a cleanup error propagates while the caller
still owns `vir`. User-supplied binding maps shared by multiple runtimes retain
application ownership: VIR does not dispose supplied maps when runtimes shut down.

## Calls And Manifest

- `vir.interfaceManifest` is the admitted, resolved package manifest. The wire
  format's package-local `interfaces` table and integer callable references are
  resolved to shared pair objects; the runtime-facing manifest omits that table.
  The runtime freezes this internally owned descriptor graph on
  installation so cached export, layout, and normalization plans cannot drift.
  Use `structuredClone(vir.interfaceManifest)` for editable inspection data.
  Cloning preserves sharing within the graph. Clone a chosen pair separately
  before replacing it if an edit should affect only one argument/result position.
  This does not freeze application values passed through host bindings.
- `vir.packageMetadata` is `vir.interfaceManifest.metadata`, including the
  package format version, Lean toolchain, source targets, and resolved roots.
  Wall-clock generation time is intentionally confined to diagnostic reports.
- `vir.call(entry, ...args)` accepts the full Lean declaration name from the
  manifest's `entry` field, for example `vir.call("SortDemo.demo")`.
  `Duplicate.entry` and `Duplicate_entry` are distinct callable declarations.
- `vir.callTimed(entry, ...args)` performs the same call and returns
  `{ value, timings }` for opt-in phase attribution.
- `vir.callWith(options, entry, ...args)` explicitly selects `argumentRepresentation`
  and `resultRepresentation`, each `"native"` (the default) or `"json-safe-v1"`.
  The argument choice applies to every argument in that call. The resource-program
  facade exposes the same method and restricts it to the root program's exports.
  JSON-safe arguments can return ordinary values or owned references by leaving
  the result choice at its default. The selected domains are checked before any
  lowering or invocation; an unsupported domain throws without invoking the entry.
  See the [JSON-safe contract](../design/JSON_SAFE_VALUE_CODEC.md) for the generated
  Lean writer, precise encodings and current generation limits.
- Callable identity uses the full `entry`. Provider IDs identify native providers,
  and structural `nameKey` records Lean names without relying on display spelling.
  Constructor JavaScript spellings live in the selected value interface;
  constructor metadata describes the compiled representation. See the
  [manifest contract](../reference/IRPKG_FORMAT.md#interface-descriptors).
- `vir.runStartupEntries()` invokes zero-argument exports whose manifest entry
  has `startup: true`, in manifest order, once per runtime. After success,
  repeated calls do nothing. Failure stops the sequence and throws the error;
  later startup calls report failure without invoking any hooks. Effects already
  performed are not rolled back. Ordinary exported calls can still return
  recoverable errors; a fatal host failure or Wasm trap retires the runtime.
  Synchronous reentry from a host callback leaves the active startup traversal
  in charge; it does not invoke hooks recursively.
- `vir.interfaceManifest.exports[].startup` distinguishes `@[vir_startup]`
  hooks from ordinary `@[vir_export]` calls.
- `vir.packageInfo.interfaceExports` reports the number of generated exports.
- `vir.packageInfo.hostImports` reports the number of JavaScript host imports.
- `vir.packageInfo.packageCount` reports the package-set member count.

`callTimed` reports successful synchronous calls with this stable timing shape:

```js
const { value, timings } = vir.callTimed("MyPackage.render", input);

console.log(value);
console.log(timings);
// {
//   marshalMs: 0.12,
//   executeMs: 1.84,
//   decodeMs: 0.31,
//   hostMs: 0.27,
//   totalMs: 2.34,
// }
```

The phase boundaries are runtime-internal:

- `marshalMs` measures descriptor-guided argument lowering plus construction of
  the object-pointer `argv` array in Wasm memory.
- `executeMs` measures precisely the synchronous
  `vir_call_resolved_objects(...)` export invocation. JavaScript host imports
  reached by the interpreter therefore remain inside this phase.
- `decodeMs` begins after that export returns and includes host/runtime error
  checks, result lifting and copying, temporary `argv` release, and result
  object release.
- `hostMs` is nested attribution for synchronous application host imports
  handled by `vir_js_call_objects`. It is part of `executeMs`, not a fourth
  sequential phase, and does not include later asynchronous work or rendering.
- `totalMs` is measured independently around the complete public call, from
  name lookup through cleanup. Manifest checks, cached-plan lookup, call-slot
  resolution, and instrumentation overhead can therefore appear only in the
  difference between `totalMs` and the sequential phases.

The timing fields are not generally additive. `hostMs` overlaps `executeMs`,
and `totalMs` is an independent wall measurement rather than the sum of the
other fields. Across repeated samples, each phase median is also computed
independently, so phase medians need not sum to the median `totalMs`.

The method throws the same errors as `call`; failed calls do not return a
partial timing report. Ordinary `call` does not read the clock. Application projection, JSON conversion, DOM/render work,
and reporting UI remain consumer-owned and should be timed outside this API.
This is a JavaScript runtime API addition; it requires no Wasm ABI, `.irpkg`
package-format, or Lean toolchain version change.

The types below describe what the current marshaller accepts. Automatic array
conversion is supported when its element representation is supported, such as
`Array Nat`. Automatic conversion of records and custom inductives remains
experimental even when package generation accepts its descriptor. See
[choosing a representation](LEAN_VIR_LIBRARY.md#choose-a-boundary-representation)
for minimal reference interop.

Compiler-erased single-field wrappers can occupy scalar or USize storage inside
an enclosing record. Their converters retain the wrapped field's scalar/USize
operations and reconstruct the selected wrapper shape. Flattened mappings that
cross packed wrappers remain unsupported; supported sibling exports stay callable.

Constructor fields stored in spill chains are rejected during interface
generation with a specific diagnostic. The current schema describes inline
object, usize and scalar storage only.

Implemented interface types are `Unit`, `Nat`, `Int`, `Bool`, `String`, `Float`,
`Float32`, `UInt8`, `UInt16`, `UInt32`, `UInt64`, `USize`, `ByteArray`, `FloatArray`,
recursive `Array α`, `List α`, `Option α`, `α × β`, `Sum α β`, and `Except ε α`
shapes over accepted types, non-indexed user-defined structures including
parameterized instances, nullary inductive enums, non-indexed custom inductives
with nullary or runtime-payload constructors, opaque host resources, and
`Lean.Expr`. Nominal `@[vir_js_interface]` views (such as `Js.String`,
`Js.Any`, `Lean.Vir.Browser.Element`, and `Lean.Vir.React.Root`) and `Lean.Vir.Js α`
pass exact JavaScript handles directly at the boundary. See
[Data boundaries](DATA_BOUNDARIES.md) to choose between native calls, opaque
`Js`/`JSL` handles ([Keep application state in Lean](OPAQUE_LEAN_STATE.md)), and
explicit `json-safe-v1` wire codecs ([JSON-safe contract](../design/JSON_SAFE_VALUE_CODEC.md)).

Export calls from JavaScript use descriptor-guided object lowering; see
[Lean to JavaScript host imports](#lean-to-javascript-host-imports) for
supported host signatures, `JSL α` handles, callbacks, and explicit conversions.
Exported Lean entrypoints and host imports may be pure or use a
recognized synchronous effect. JavaScript resource/runtime APIs use
`Lean.Vir.RuntimeM α`; DOM and React-root imports use
`Lean.Vir.Browser.DomM α`; React render-construction imports use
`Lean.Vir.React.ReactM α`. Effect failures currently surface as call failures.
The JSON manifest records those as `effect: "pure"`, `"runtime"`, `"io"`,
`"dom"`, or `"react"` for tooling and documentation. The wasm call payload
still lowers them to pure versus effectful execution.

`Nat`, `Int`, `UInt64`, and `USize` inputs accept a safe integer JavaScript
number, `BigInt`, or decimal string. Only `Int` accepts negative values.
`UInt64` inputs must be in `0..2^64 - 1`; `USize` inputs must be in
`0..2^32 - 1` for the supported wasm32 runtime. `USize` follows the Wasm
execution target, regardless of the JavaScript host's pointer width.
`Nat`, `Int`, and `UInt64` results are JavaScript `bigint`, including zero and
small values. `USize` results are Numbers: the supported wasm32 type's entire
range is exact in JavaScript. `UInt8`, `UInt16`, and `UInt32` also return Numbers.
The result type depends on the Lean type, never the value. This mapping applies
to ordinary calls, callback results, explicit object conversions and numeric
fields nested in structures, inductives and collections.
See the [fixed-width ABI](../reference/OBJECT_ABI.md#fixed-width-integers)
for the underlying transport and low-level exports.

Arithmetic uses native JavaScript values:

```js
const result = vir.call("fib", 12); // 144n
console.log(result + 1n); // 145n
```

Plain `JSON.stringify` rejects bigint, including inside records and arrays.
Choose an explicit wire format when serializing results; for example, preserve
exact integers as decimal strings:

```js
const json = JSON.stringify({ result }, (_key, value) =>
  typeof value === "bigint" ? value.toString() : value);
// {"result":"144"}
```

`JSON.parse` then returns strings for those fields. A caller with the result
schema can recover `BigInt(parsed.result)`; ordinary text fields stay strings.
The runtime returns values directly and does not serialize call results.

`ByteArray` uses `Uint8Array` and `FloatArray` uses `Float64Array` in both
directions of the native codec. `FloatArray` receives the bits from the input
view, including NaN payloads, infinities and negative zero. It requires an
attached `Float64Array` and is outside the `json-safe-v1` domain.
For native inputs, VIR copies typed-array views of its own Wasm memory before
lowering can grow memory. This includes views passed directly or in own data
properties of structural inputs. An accessor that returns a view into Wasm
memory should create it when read, or return a caller-owned copy.

Each lifted `ByteArray` or `FloatArray` owns its own standalone, non-shared
`ArrayBuffer`, including for empty arrays. The view starts at offset zero
and spans the entire buffer. In a worker, use
`postMessage({ values }, [values.buffer])` to transfer it directly.
Transferring detaches the sender's view and leaves Wasm memory and other
lifted values usable. This guarantee applies to native codec results from
Lean arrays. Exact JavaScript resource views retain their original buffers.

`Float` and `Float32` values are JavaScript numbers. Top-level `Float`, `Float32`,
`UInt64`, and trivial wrappers over them use generated Lean `_boxed`
declarations automatically.

`Float32` arguments narrow to binary32 before Lean receives them, including
overflow to infinity and underflow to signed zero; results are returned as
JavaScript numbers representing those binary32 values. `Float.toBits` returns
`UInt64` as `BigInt`, while `Float32.toBits` returns `UInt32` as a number.
Number transport does not imply that every upstream math operation is available:
the native catalog and matching runtime must support it. See
[native floating-point math](../reference/UPSTREAM_BOUNDARY.md#native-floating-point-math).

`Lean.Vir.JsValue.ofFloat` and `Lean.Vir.JsValue.toFloat` also accept every
JavaScript number and preserve NaN, infinities, and signed zero across the
opaque `Lean.Vir.Js Float` resource boundary.

Nullary inductive enums use the selected string spelling in both directions.
For example, the Lean constructor `Example.Color.red` can have the JavaScript
value `"red"`. The manifest's `value` interface lists enum spellings in native
constructor order; tagged-union and custom-inductive `kind` strings are selected
there as well. Constructor `name` identifies the Lean declaration, while its
position in the native constructor table is the ordinal. Neither is a JavaScript
value alias. See the
[descriptor format](../reference/IRPKG_FORMAT.md#interface-descriptors).

Options use `{ kind: "none" }` and `{ kind: "some", value }` in both directions,
for every element type. `some` requires its own `value` field, including when the
payload is `undefined`. For example, `some none : Option (Option Nat)` lifts to
`{ kind: "some", value: { kind: "none" } }`, and `some () : Option Unit` lifts to
`{ kind: "some", value: undefined }`. The payload follows its normal type's
representation; the outer tag preserves its presence. Bare values, `null`, and
`undefined` are not Option inputs. Structure fields are required, including
Option fields; supply `{ kind: "none" }` explicitly to select absence.
`Js.Nullable` and `Js.UndefinedOr` retain their exact JavaScript values.
See the [Option representation decision](../design/OPTION_VALUES.md).

The optional converter compiles admitted compiler layouts into cached JavaScript
codecs. Option uses the ordinary zero/one-field constructor codec and Prod uses
the ordinary record codec. List has an iterative adapter over its generic nil/cons
layout. These types use the same native `leanObject` tag as other Lean-owned
objects; their constructor layouts and selected `variant`, `record`, or
`sequence` views provide the structural conversion facts. Recursive descriptor
references identify their lexical constructor scope, including through nested
container owners. The managed foundation still owns calls and references.

Products use
`{ fst, snd }` in both directions. Arrays and lists use JavaScript arrays,
`ByteArray` uses `Uint8Array`, `FloatArray` uses `Float64Array`, scalar floats
use JavaScript numbers, and `Sum`/`Except`
values use `{ kind, value }`. Sum and Except are classified and converted through
the same constructor descriptors as other inductives.
Constructor spellings and payload forms match in both directions; numeric input
coercions follow the rules above. Non-indexed custom inductives use
canonical constructor objects only: nullary constructors accept and return
`{ kind }`, single-field constructors accept and return `{ kind, value }`,
and multi-field constructors accept and return `{ kind, fields }`.
Constructor fields whose Lean type is `optParam α default` use the same
JavaScript representation as `α`; they are still explicit fields in the
canonical constructor object when the runtime constructor stores them.
For a recursive `Tree Nat` with constructors
`leaf (value : Nat)` and `branch (left right : Tree Nat)`, a lifted value is:

```js
{
  kind: "branch",
  fields: {
    left: { kind: "leaf", value: 4n },
    right: { kind: "leaf", value: 5n },
  },
}
```

For a custom inductive with a nullary constructor and a recursive single-field
constructor, use `{ kind: "null" }` and `{ kind: "array", value: [...] }`.
Tagged unions use their canonical `{ kind, value }` representation in both
directions; alternate tag fields and single-constructor-key objects are not
accepted.

Array/List results are fresh dense arrays. Inputs are read by numeric index;
holes, inherited numeric properties and getters participate. Each element must
be accepted by its codec: a hole can supply undefined to Unit but fails for Nat.
Array lowering visits indices forward; List lowering visits them backward to
construct its owned tail. Both lift forward. Use ordinary data arrays when read
order should not affect a value. Conversion does not preserve sparse slots or
accessor/prototype behavior.

Structure fields and constructor payloads must be own properties. The `kind`
property itself may be inherited. Unknown enumerable string keys reject; symbols
and non-enumerable extras are outside that check. Results use writable own data
properties. Recursive structural conversion expects finite trees and does not
promise cycle handling, graph-sharing preservation or arbitrary-depth stack safety.

Non-indexed structures, including parameterized instances like `Box Nat` and
`Tagged (Array String)`, are accepted and returned as objects keyed by their
Lean field names; inherited parent fields are accepted and returned as flattened
object keys. A direct recursive structure such as
`{ label : String, next : Option Chain }` uses a normal nested record:

```js
{
  label: "root",
  next: { kind: "some", value: { label: "leaf", next: { kind: "none" } } },
}
```

Direct `Bool`, `UInt*`, `USize`, and enum fields, including single-field
wrappers such as `Box UInt32`, use the same JS values as standalone
arguments/results. These shapes can be nested, for example `Option (Array Nat)`,
`List (Nat × String)`, `Except String (Option (Sum Nat Nat))`, a structure
containing another structure, and `Array Lean.Expr`.

Lean declarations use the real `Lean.Expr` type directly. At the JavaScript
boundary, `Lean.Expr` values use structural objects such as
`{ kind: "const", name: "Nat", levels: [] }`,
`{ kind: "app", fn, arg }`, or `{ kind: "bvar", index: 0 }`. Level values use
the same shape with `kind` values `zero`, `succ`, `max`, `imax`, `param`, and
`mvar`. Resolved calls lower these values through the object ABI into real Lean
expression objects. Metadata expression inputs are accepted by lowering their
inner expression; metadata results preserve a structural `mdata` wrapper but omit
the metadata payload. This specialized adapter does not preserve every Lean.Expr
distinction through a round trip. Use opaque references when retaining the exact
expression is required.

Bound-variable indices must be in `0..1048574`: the pinned kernel stores
`index + 1` in a 20-bit range. Larger indices reject before Wasm execution.
This limit does not restrict arbitrary-precision Nat literals or projection indices.
Expr results use bigint for these Nat-valued indices and literals, following
the same mapping as other Nat results.

Structural conversion preserves sharing between Expr constructor nodes in both
directions: a subterm reached twice from a Lean result is one JS object, and a JS
Expr object used twice lowers to one Lean object. Traversal of those nodes is
iterative, so long application spines do not exhaust the JavaScript stack. Treat
lifted values as immutable, because mutating a shared subterm changes every
occurrence. Lowering rejects cycles between Expr nodes. Nested Level values keep
their existing recursive conversion: they do not preserve object identity and
remain subject to JavaScript stack depth limits.

Names inside these structural expression and level values are either dotted
text or an array of components. Results use dotted text whenever the name has
that spelling, and an array otherwise: each component is a string or a
non-negative `bigint`, so a free variable reads as `["_uniq", 12n]` and a private
name keeps its numeric component. Inputs accept either form; array components
may also be non-negative safe integers, and an empty array is the anonymous name.
Dotted text uses a restricted spelling: non-empty Lean identifier components
separated by single dots.
Unicode components accepted by the pinned Lean identifier predicates are
supported, such as `café` and `αβ₁`; these predicates differ from JavaScript's
Unicode identifier grammar. JavaScript checks well-formed Unicode and rejects
numeric, empty, escaped and slash-bearing components in dotted text. Use
`["A", "B.C"]` for an embedded dot or `["A", "B/C"]` for an embedded slash.
The Wasm constructors and getters apply the pinned Lean identifier predicates
to the remaining dotted components. Unsupported spellings fail conversion
instead of being normalized into a different `Lean.Name`; ordinary conversion
failures leave the runtime usable.
The empty string and `[anonymous]` are retained as explicit spellings for the
anonymous name. Package and manifest names have their separate structural
identity contract; this restriction applies only to the specialized Expr and
Level adapter.

Package loading validates the embedded interface manifest before any generated
entry is exposed. Malformed native/value pairs, incompatible value mappings,
invalid recursive references, incomplete field or constructor mappings, and
duplicate export names are reported as package-load errors.
Native/value pairs and their layout/mapping records reject unknown keys. Outer
manifest, provenance and callable records currently permit additional keys;
those keys have no conversion meaning and do not define custom codecs. See the
[format reference](../reference/IRPKG_FORMAT.md#interface-descriptors).

## Lean To JavaScript Host Imports

Lean sources can call synchronous JavaScript functions through declarations
marked with `@[vir_js "..."]`. See `docs/guides/LEAN_VIR_LIBRARY.md` for the
Lean-side API reference. The host-import boundary is deliberately narrower than
the exported-call boundary: custom `@[vir_js]` declarations should use
`Unit`, immediate Lean `Bool` and `Float`, `Lean.Vir.Js α` resources,
`Lean.Vir.Js.Nullable α` resources for
JavaScript `null`, and callback arguments whose own arguments/results are
`Unit`, `Bool`, `Float` or resources. `Bool` maps to a JavaScript boolean and `Float` to a
number, including signed zero, infinities and NaN. Use `Js.String` for ordinary
string arguments and results. Explicit conversion targets such as
`js.string.value` and `js.nat.value` use the corresponding Lean value codecs.

Import one of the provided modules:

```lean
import Vir.Browser

def titleRoundtrip (title : String) : Lean.Vir.Browser.DomM String := do
  let document ← Lean.Vir.Browser.Document.current
  Lean.Vir.Browser.Document.setTitle document (← Lean.Vir.JsValue.ofString title)
  Lean.Vir.JsValue.toString (← Lean.Vir.Browser.Document.getTitle document)
```

### Reuse property names and small indices

`js%{...}` is convenient for one-off objects, but its literal property names
are converted each time the object is built. For repeated prop construction,
convert each name once and retain the key in the owning scope.

```lean
let key ← Lean.Vir.Js.Object.Key.fromString "key"
let classNameKey ← Lean.Vir.Js.Object.Key.fromString "className"
let className ← "token".toJs
let indices ← Lean.Vir.Js.Number.IndexTable.create 16
for i in [:count] do
  let props ← Lean.Vir.Js.Object.empty
  let index : Fin 16 := ⟨i % 16, Nat.mod_lt _ (by decide)⟩
  key.set props (indices.get index)
  classNameKey.set props className
```

`Key.fromString` makes the Lean-to-JavaScript string conversion explicit and
stores the resulting native property key. `Key.ofJs` wraps an existing
`Js.String` without converting it. `Key.set` defines an own writable,
enumerable, configurable data property using the same semantics as
`Js.Construction.field`. This bypasses inherited setters.
`Js.Object.set` remains ordinary JavaScript assignment.

`IndexTable.create n` converts the native numbers zero through `n - 1`
once and returns a table owned by that caller. Its `UInt32` size keeps every
index in JavaScript's exact integer range. Reuse entries only within that
runtime's scope. `get` requires a `Fin n`, while
`get?` accepts a `Nat` and reports out-of-range indices as `none`.

`Document.title` is exposed as the faithful `getTitle`/`setTitle` property
pair with an explicit `Document` receiver. `Document.current` separately
retrieves the host-global document as an exact JavaScript value. Applications
choose where to place conversions or other policy; the binding layer does not
hide global receiver selection inside the upstream operation.

The full Lean-side declaration list is maintained in
`docs/guides/LEAN_VIR_LIBRARY.md`. The JavaScript target map, custom binding examples,
and resource lifetime rules are maintained in `docs/reference/HOST_BINDINGS.md`.

The built-in `js.*` and `browser.*` targets do not require a
`hostBindings` option:

```js
const vir = await createVirRuntime({
  wasmUrl: "vir-upstream.wasm",
  irPackageSet: [await fetchBytes("demo-host.irpkg")],
});

console.log(vir.call("HostInterop.titleHandshake", "browser handshake"));
```

Browser React root, native Node construction, component, and hook targets are
provided by `lean-vir/react-host-bindings`.
Use the `defaultHostBindings` composition shown above when a browser package
calls `Lean.Vir.React.Root.*`, `Lean.Vir.React.Node.*`, or
`Lean.Vir.React.Hooks.*`. `Document.current` requires `globalThis.document` in
the browser host. The Node wrapper does not provide document, event, or React
operations. Supply an external host explicitly when a non-browser environment
can implement them.

The entry points select their default providers; acquisition and instantiation
share an environment-neutral factory. Importing the Node entry does not load
DOM, timer, animation, Infoview or React providers.

Custom target bindings are passed through `hostBindings`; user bindings
override defaults. Bindings receive the exact JavaScript values and return a
value matching the manifest host boundary mode. `Js.Nullable` is the actual
value or `null`; it is not a wrapper. Explicit conversion imports receive or
return decoded scalar values for that named converter. Host imports are
synchronous; returning a
`Promise` is an error unless the declared result is an exact `Js` resource, in
which case the native Promise object crosses synchronously without being
awaited. Object-style `imports` factory options are treated as
overrides on top of the generated import table. If you provide a custom
`imports` function to `createVirRuntimeFactory`, call
`createVirImports(module, overrides, hostState)` or otherwise install
both `env.vir_js_call_objects` and `env.vir_js_uncaught` when required by
the module. Resource root/get/release operations are local to Wasm.

The default import table recognizes the VIR hooks and the Preview 1 imports
linked by the shipped reactor. In a managed runtime, `clock_time_get` serves
`CLOCK_MONOTONIC` from the host's `performance.now()` at the host timer's
resolution. Reads are non-decreasing within an instance. Other clock IDs
return `ENOSYS`.

WASI process argument, environment, file descriptor, and polling calls return
`NOSYS` or `BADF`. The `sched_yield` call succeeds and `proc_exit` throws. Supply
explicit overrides when an extension needs additional services. The runtime
rejects any other unresolved import by name before instantiation. Low-level
`createVirImports` can link a module without an attached host state, but invoking
its host-dispatch hook throws.
This linking utility does not provide managed runtime construction or disposal;
use the factory for that lifecycle. A raw instance must call the reactor's
`_initialize` export once, before any other export, to run its C++ global
constructors.

Custom imports can be declared directly:

```lean
import Vir.Js

@[vir_js "demo.bumpNat"]
opaque jsBumpNat (n : @& Lean.Vir.Js Nat) : Lean.Vir.RuntimeM (Lean.Vir.Js Nat)

def bumpFromJs (n : Nat) : Lean.Vir.RuntimeM Nat := do
  let input ← Lean.Vir.JsValue.ofNat n
  let output ← jsBumpNat input
  Lean.Vir.JsValue.toNat output
```

Bind custom targets when constructing the runtime. User bindings override the
default `js.*`, `browser.*`, and `react.*` bindings:

```js
const vir = await createVirRuntime({
  wasmUrl: "vir-upstream.wasm",
  irPackageSet: [await fetchBytes("custom.irpkg")],
  hostBindings: {
    "demo.bumpNat": (n) => n + 1n,
  },
});

console.log(vir.call("bumpFromJs", 41)); // 42n
```

For callback ownership, failed-call rollback and exception propagation, see
[HOST_BINDINGS.md](../reference/HOST_BINDINGS.md#active-resources).

## Closure And Resource Lifetime

Ordinary JavaScript results follow JS reachability. Converted Lean callbacks and
JSL values retain their original runtime; `vir.dispose()` invalidates those values
and attempts all runtime-owned cleanup. Disposal is terminal even if cleanup
throws, and subsequent disposal is a no-op.

Unmount owned React UI before explicitly disposing its runtime, so effect cleanup
can still enter Lean. Normal infoview shell unmount instead releases UI ownership
without hard disposal. The full rules, including failure teardown and collection
limits, live in [HOST_BINDINGS.md](../reference/HOST_BINDINGS.md#ui-cleanup-versus-runtime-disposal).

Each runtime generation is a separate operation. Disposal invalidates that
generation's callbacks and handles; it does not transfer them to another
runtime.

## Trust Boundary

The current `.irpkg` loader is intended for generated project artifacts and
local developer experiments. It treats the package bytes and the embedded
interface manifest as trusted inputs: the manifest describes the Lean
declarations, runtime layouts, and JavaScript-callable ABI that the WASM shim
uses when it builds Lean objects and decodes results.

The browser's WASM sandbox still contains the loaded code, but it does not make
malformed or hostile packages a supported public input format. A bad package may
trap the interpreter, exhaust the small demo memory budget, hang the current
tab, or produce invalid results if its manifest lies about declaration types or
runtime layouts. The hosted `/dev.html` runner is therefore a convenience tool
for trusted packages, not a hardened service for arbitrary third-party
packages.

Package-provider lookup and ordered binary/manifest export and host-import
checks already run at loading. They check metadata agreement, not whether
declared types and layouts describe the actual Lean objects. Supporting
untrusted input still requires layout validation, package-size and
descriptor-depth limits, and a recoverable execution context.

## Generate A Local Package

Follow [Packages](PACKAGES.md#generate-a-local-package) for module registration,
root selection, configuration, inspection and the development runner. Supply
the resulting bytes or descriptor URL through `irPackageSet`, as described in
[Module Package Sets](#module-package-sets).

## Errors and recovery

Ordinary Lean IO errors report their message and leave the runtime reusable.
Only the built-in JSON parser (`js.json.parse`) and URI component decoder
(`js.decodeURIComponent`) allow [typed Lean handlers](../design/JS_EXCEPTIONS.md)
to catch synchronous throws after successful rollback. Replacing or wrapping
either function loses this behavior. The opt-in mechanism is internal.
For [custom bindings](../design/JS_EXCEPTIONS.md#handling-expected-failures-in-custom-bindings),
return expected failures as explicit values and rethrow unexpected errors.

Uncaught JavaScript throws reach the owning JavaScript invocation. VIR
preserves same-realm Error identity and wraps other values with the raw
value as `cause`, without coercing objects. Cleanup aggregation preserves
raw values until the owning boundary has committed quarantine or retirement.

If another effectful binding throws, catch the failure around `runtime.call`
or the callback invocation in JavaScript. Even if Lean catches the internal
`IO.Error`, further host calls stay blocked for that invocation and the JS
caller still receives the failure. A later pure import in that invocation
traps and retires the instance. An independent call can proceed if the
runtime remains live and healthy.

A failed **pure** host import or an exception escaping Wasm execution makes the
runtime unusable. Synchronous calls, callbacks, startup and package installation
then throw; asynchronous factory creation rejects. Create a fresh runtime from
the factory to recover. Catching a nested fatal callback in a host binding does
not let the outer Lean call continue. Other runtime instances remain usable.

`runtime.failure` is a read-only `Error | null` diagnostic. It is `null` while
the runtime is healthy or after a recoverable effect failure; after a fatal
host/Wasm failure it retains the original error when available. When the Lean
runtime itself raised the trap, for example with an unknown declaration, a
missing native implementation or exhausted stack space, the failure is an
`Error` whose message starts with `Lean runtime error:` and whose `cause` is the
Wasm trap. Guarded runtime
methods still throw after the failure, so inspect this property for diagnostics
and create a fresh runtime for continued execution. Failure state is private and
cannot be reset through a public boundary object.

`runtime.onFailure(listener)` returns an idempotent unsubscribe function. The
listener receives the first failure once, in a microtask after the active call
stack. Subscribing to an already failed runtime also schedules notification;
unsubscribing before delivery cancels it. Listener exceptions are reported to
`console.error` and cannot replace the original failure. Unsubscribe when an
integration releases its runtime. Notification reports retirement even when the
caller catches the exception locally; it does not perform recovery.

If a getter disposes the runtime during argument conversion, named calls and
callbacks reject before entering the Lean body.

Package initialization has a stricter lifetime boundary. Decode, preparation
and manifest failures before initializers run may be retried on an empty
runtime. Any failure after initialization begins requires a fresh instance,
including ordinary Lean IO errors: initialization can publish persistent values
and opaque handles before failing. Disposal during an initializer also rejects
installation before publishing package metadata. The factory can reuse its
compiled Wasm module while creating a fresh instance.

A failure also disposes runtime-owned fresh host providers, in a microtask after
the failing call returns, so their timers and animation frames stop invoking the
retired runtime's callbacks. Supplied binding maps and DOM event listeners stay
application-owned; remove listeners or dispose supplied services on failure with
`runtime.onFailure`.

`dispose()` remains idempotent after failure. It disposes runtime-owned fresh host
providers if the failure has not already done so, invalidates callbacks/handles, and terminally clears the Wasm-owned
resource table through a narrow operation that does not enter the interpreter
or inspect Lean heap objects. All ordinary execution and Lean heap cleanup stay
blocked in a failed instance.
Traps do not unwind the interpreter's C++ frames: its remaining allocations are
reclaimed with the Wasm instance when no references retain it. Keep the
runtime-owned `exports` facade intact; replacing it bypasses these guards.

## Current Limits

The browser loads descriptor-ordered sets of format-14 `.irpkg` members. A
focused package is represented as a one-member set. It does not load `.olean` or
Lean's raw `.ir` format in the browser. Unsupported requested
exports fail during package generation instead of being omitted silently.
A failed first installation leaves the deferred runtime without a package;
failed creation exposes no runtime to the caller. A failed new-generation
creation leaves an already-owned runtime unchanged.
JavaScript host imports execute synchronously. Each import accepts up to 15
JavaScript value arguments. Erased parameters and the IO world token occupy
separate IR parameters. Native
Promises may cross as `Js.Promise α` or `Js.Any` values and be observed with ordinary Promise
continuations. Those operations accept exact `Js.Function1` values; turning a
Lean closure into one is an explicit `Js.Function.ofLean` conversion.
Suspending a Lean call on a Promise still needs a later JSPI-shaped boundary.
