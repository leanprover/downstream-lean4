# Host Bindings

Explicit host imports and `Js`/`JSL`/callback ownership are within VIR's
official [support scope](../SUPPORT.md). DOM, React, and Infoview providers
described here remain experimental even when installed by the default browser
entry.

This reference owns the JavaScript side of `@[vir_js "..."]` host imports,
foreign-value lifetime, rollback transactions, and runtime disposal. See
[LEAN_VIR_LIBRARY.md](../guides/LEAN_VIR_LIBRARY.md) for core Lean APIs and
[JS_RUNTIME_API.md](JS_RUNTIME_API.md) for runtime construction options.

## Semantic fidelity

Host bindings receive and return exact JavaScript values (`Object.is` identity
preserved; no alias or ownership-lease wrappers). VIR does not add purity,
hook-ordering, or dependency-completeness guarantees beyond React/JS.

- **`js.construction.*` & JSX batching:** Object/array literals and JSX define
  own writable/enumerable/configurable data properties via
  `Object.defineProperty` (avoiding inherited setters; note that replacing
  global `Object.defineProperty` can observe this, unlike native JS literals).
  JSX batches construction—running all attribute actions before defining props,
  then all child actions before filling the child array—so a property-definition
  failure can happen after later actions have already run (`@props={props}`
  bypasses props construction). `Js.Object.set` and `Js.Array.push` retain
  ordinary JS assignment/push semantics.

## Lean boundary types

Ordinary `@[vir_js "..."]` imports accept up to **15** JS value arguments
(leading erased type/proof/proposition-typeclass parameters and the final IO
world token are stripped by a generated IR wrapper; proofs precede runtime
arguments):

| Lean type | JavaScript value |
| --- | --- |
| `Lean.Vir.Js α` / nominal `@[vir_js_interface]` views | Exact JS value (unwrapped) |
| `Lean.Vir.Js.Nullable α` / `Js.UndefinedOr α` | Exact value or `null` / `undefined` |
| `Lean.Vir.JSL α` | Ordinary JS object backed by one Lean root |
| `Lean.Vir.Js.Function0`–`Function3` (`*Void`) | Exact JS function (extra JS args ignored; missing args arrive as `undefined`) |
| Lean function argument | Ordinary JS function backed by one retained Lean closure |
| `Unit`, `Bool`, `Float` | `undefined`, boolean, number (preserves `-0`, `±Infinity`, `NaN`) |

- **`@[vir_js_interface]` views:** Nonrecursive `Type` structures erased to a
  single `JsHandle` or registered parent view (no typeclasses, proof fields, or
  constructor overrides). `JsHandleView.unsafeFromHandle` performs no runtime
  brand check—narrow untrusted values with `x.as? View` / `Js.cast?` /
  `Js.String.fromAny` (throws `TypeError` on non-primitive strings; never
  coerces).
- **Explicit conversions:** `@[vir_js_explicit_conversion "..."]` permits a
  named converter between one `Js` resource and one supported Lean value.
- **Synchronous-only & exceptions:** Return a `Promise` only at a `Js.Promise`
  or `Js.Any` boundary (returning a Promise for a scalar/value boundary throws
  and observes the discarded Promise's rejection). Only built-in `js.json.parse`
  and `js.decodeURIComponent` allow `catch e : Js.Exception` in Lean; for custom
  bindings, return an explicit supported value for expected failures and let
  unexpected throws propagate ([JS_EXCEPTIONS.md](../guides/JS_EXCEPTIONS.md#handling-expected-failures-in-custom-bindings)).
  Other effectful host throws block further host calls for that invocation and
  rethrow to JS; pure import throws trap and retire the runtime.

## Interpreter transport

Exact JS values cross the Wasm boundary via an unexported Wasm `externref`
table owned by the module (`exact JS value ↔ table slot ↔ 32-bit root ID in
Lean external object`). Separate per-slot liveness metadata handles `null` and
`undefined`. Dropping the Lean external object releases its slot without
entering JS; disposal terminally clears the table
([OBJECT_ABI.md](OBJECT_ABI.md#post-trap-resource-root-invariants)).

Ordinary JS graphs (props, arrays, React elements, closures) use native JS
reachability—VIR maintains no parallel alias ledger.

## Lean-backed JavaScript values

`JSL` objects and converted Lean callbacks share one private `WeakMap`
ownership cell per target (native JS functions acquire no Lean lifetime):

- **Callback retirement bit:** Converted callbacks expose a non-enumerable,
  non-configurable getter keyed by `Symbol.for("lean-vir.callbackRetired")` so
  matching providers can check retirement synchronously across bundles (if
  absent on a foreign wrapper, guards fall back to signal-only checks and
  calling a retired callback still throws before entering Lean). Guard direct
  Lean callbacks with `Js.Function.unlessAborted` before adding wrappers.
- **Retention & disposal:** A live `JSL` or callback retains its original
  runtime generation. GC finalization is best-effort via a weak global
  `FinalizationRegistry` record kept alive by the generation's tracking set
  (wholly unreachable generations can collect; mixed Lean/JS cycles inside a
  still-owned runtime are not collected). Explicit healthy `dispose()` runs
  runtime-owned provider cleanup first (closing `JSL` acquisition immediately
  and callback acquisition before the final sweep), then deterministically
  releases all remaining roots and detaches cells—so holding a dead `JSL` or
  callback carrier alone no longer retains the old Wasm instance or generation.
  Calling a disposed callback throws before entering Lean (rejecting Promise
  chains).
- **After fatal trap:** Native Lean heap cleanup is quarantined; disposal
  invalidates carriers and runs the post-trap-safe table clear while abandoned
  Lean heap objects are reclaimed with the Wasm instance
  ([OBJECT_ABI.md](OBJECT_ABI.md#ownership)). Finalizer diagnostics store
  bounded text only.
- **App-owned services:** Timers, DOM listeners, Promise chains, and
  preconstructed binding maps stay caller-owned even after runtime disposal.

## UI cleanup versus runtime disposal

Unmount owned React UI while Lean cleanup callbacks are still callable:

| Operation | Effect on generation |
| --- | --- |
| Normal Infoview unmount or generation refresh | React unmounts UI and shell drops references; surviving callbacks/`JSL` stay usable in their original generation to run stale guards. |
| Fatal runtime failure before/during cleanup | Shell disposes failed generation and invalidates its callbacks/`JSL`. |
| Explicit `dispose()` | Invalidates callbacks/`JSL` and runs all runtime-owned cleanup. |
| New generation from factory | Fresh instance reusing compiled Wasm; existing callbacks/`JSL` stay bound to their original generation. |

The Infoview shell transfers fresh runtimes during its
[publication layout effect](../guides/INFOVIEW.md#publication-and-recovery).
Failed loads, factory/manifest validation errors, and unpublished candidates
always hard-dispose. Normal UI cleanup does not cancel app-owned timers or
DOM listeners.

## Active resources

`HostLifecycle` tracks only activities with an explicit termination operation:
timeouts/intervals, animation frames, `Browser.AbortSignal.setup` controllers,
`Hooks.useDismiss` document layers (shared listeners detach when the last layer
removes), React roots, and Infoview hover observers/viewport listeners.

- **Registration & teardown order:** Timers/frames detach before invoking user
  code or platform cancel; `Root.unmount` detaches only *after* platform
  unmount succeeds so failed unmounts remain eligible for teardown.
- **Ownership rule (builder vs map):** A function-valued
  `defaultHostBindings: () => ...` must return a fresh map with an independent
  `HostLifecycle` and transfers ownership to VIR (`[VIR_HOST_DISPOSE]()` runs
  once on disposal, failed creation, or fatal failure microtask).
  Preconstructed `hostBindings` / `defaultHostBindings` maps stay
  application-owned (`bindings[VIR_HOST_DISPOSE]()` is the caller's
  responsibility; VIR never disposes shared maps).
- **`AbortSignal.setup`:** Preparing creates only a function; each invocation
  registers cleanup with its lifecycle before running user code. Signals hold
  guards weakly; an unrelated binding cannot roll back a committed setup.
- **Transactional publication:** Before each host call, VIR opens a private
  transaction that commits only after result lowering succeeds. If the binding
  throws, returns an illegal Promise, or lowering fails, newly created active
  resources roll back. (Converted callbacks follow JS reachability—not per-call
  revocation—while temporary Lean refs still release.)
- **Error aggregation on disposal:** Disposal attempts all cleanup steps even
  if one throws; a single error rethrows directly, multiple errors throw
  `AggregateError` in cleanup order. Disposal is terminal and idempotent, and a
  disposed `HostLifecycle` rejects new registrations.

## Browser, React, and custom targets

- **Browser groups (`lean-vir/host-bindings`):** DOM/event/style/navigation
  bindings (`browser.document.*`, `browser.element.*`, `browser.event.*`,
  `browser.domTokenList.*`, `browser.cssStyleDeclaration.*`,
  `browser.htmlInputElement.*`, `browser.history.*`, `browser.location.*`,
  `browser.url.*`, `browser.window.*`), generated `browser.<view>.cast`
  (cross-frame native brand checks returning exact value or `null`), graphics
  (`browser.htmlCanvasElement.*`, `browser.canvas2d.*`,
  `browser.canvasGradient.*`, `browser.imageData.*`, `browser.path2D.*`,
  `browser.webgl2.*`), async/lifecycle (`browser.timer.*`,
  `browser.animation.*`, `browser.abortSignal.*`, `browser.fetch.*`), and
  `infoview.*`. Faithful bindings own short names; explicit conversion helpers
  (`CanvasStyle.ofString`, `EventListener.ofLean`) stay separate.
- **React (`lean-vir/react-host-bindings`):** Passed to
  `createBrowserHostBindings({ reactHostBindings })` as a factory (never a
  preconstructed map) so React roots share the browser host's `HostLifecycle`
  ([REACT.md](../guides/REACT.md)).
- **Node (`lean-vir/vir-runtime-node`):** Environment-neutral JS value and
  console bindings only (no DOM/React).

### Custom targets

Declare the import in Lean and supply the exact JS function in `hostBindings`
(user bindings override built-ins; synchronous execution; Promise return valid
only for exact `Js.Promise`/`Js.Any` results):

```lean
@[vir_js "demo.bumpNat"]
opaque jsBumpNat (n : @& Lean.Vir.Js Nat) :
  Lean.Vir.RuntimeM (Lean.Vir.Js Nat)
```

```js
const vir = await createVirRuntime({
  wasmBytes,
  irPackageSet: [packageBytes],
  hostBindings: { "demo.bumpNat": (n) => n + 1n },
});
```

Validation suites: [HARNESS.md](../HARNESS.md#runtime-browser-and-analysis-work),
[generation GC](../HARNESS.md#generation-gc-and-mocked-shell-lifetime), and
[Infoview RPC checks](../HARNESS.md#infoview-rpc-and-lifetime-checks).
