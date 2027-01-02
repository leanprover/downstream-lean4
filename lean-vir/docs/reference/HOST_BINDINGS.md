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

- **`js.construction.*` & JSX batching:** Object/array literals and JSX define own
  writable/enumerable/configurable data properties. The host assigns a name that the new
  object does not have yet, and uses `Object.defineProperty` for one that it has or
  inherits, which avoids inherited setters. An object literal runs its values in source
  order, and uses one call for each run of properties: `...base` and every 32 properties
  start a new one. The names are constants that the host decodes once. `...base` reads
  each own enumerable property of `base` once, as JavaScript spread does.
  JSX batches construction—running all attribute actions before defining props,
  then all child actions before filling the child array—so a property-definition
  failure can happen after later actions have already run (`@props={props}`
  bypasses props construction). `Js.Object.set` and `Js.Array.push` retain
  ordinary JS assignment/push semantics.

## Lean boundary types

Ordinary `@[vir_js "..."]` imports accept up to **15** JS value arguments
(leading erased type/proof/proposition-typeclass parameters and the final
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
  brand check—narrow unchecked values with `x.as? View` / `Js.cast?` /
  `Js.String.fromAny` (throws `TypeError` on non-primitive strings; never
  coerces).
- **Explicit conversions:** `@[vir_js_explicit_conversion "..."]` permits a
  named converter between one `Js` resource and one supported Lean value.
- **Synchronous-only & exceptions:** Return a `Promise` only at a `Js.Promise`
  or `Js.Any` boundary (returning a Promise for a scalar/value boundary throws
  a catchable `TypeError` and observes the discarded Promise's rejection). Every
  synchronous throw from a `RuntimeM`/`DomM`/`ReactM` binding reaches Lean's
  `catch` as `.js value` after VIR rolls back its transaction
  ([JS_EXCEPTIONS.md](../guides/JS_EXCEPTIONS.md#which-failures-are-catchable)).
  Uncaught `.js` values leave exports with exact JS identity. Failed rollback,
  resource-root exhaustion, and pure-import throws retire the runtime.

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
- **App-owned services** include raw JS timers, DOM listeners registered
  without a signal, Promise chains and preconstructed binding maps. Runtime
  disposal leaves them in the caller's hands.

## UI cleanup versus runtime disposal

The owner of a healthy program [unmounts its React roots](../guides/REACT.md#closing-a-program)
before calling `dispose()`. Keep the provider active through unmount, including
any pending effect setup. A component cleanup can run during replay, hiding,
or before its children clean up. Only the owner can decide to end the program.

`dispose()` is synchronous, terminal and idempotent. It cannot wait for
React to finish a commit. Call it directly for unpublished candidates or
programs without live UI. A fatal failure blocks Lean callbacks immediately.
Host cleanup has no guarantee of running Lean code after a failure.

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

`HostLifecycle` tracks activities with explicit cleanup. Each provider owns
its timers, animation frames, React roots and abortable setups. If a renderer
and runtime bundle separate copies of the [same SDK build](JS_RUNTIME_API.md#matching-runtime-assets),
keep both in one JavaScript realm. They share the synchronous host call stack,
one cleanup list per signal and one dismissal stack per document.

- **Registration and teardown order** follow the resource's contract.
  One-shot timers and frames detach before delivery. Explicit cancellation
  detaches before calling the platform. React roots detach after a successful
  unmount so a failed unmount remains eligible for teardown.
- **Ownership rule (builder vs map):** A function-valued
  `defaultHostBindings: () => ...` must return a fresh map with an independent
  `HostLifecycle` and transfers ownership to VIR (`[VIR_HOST_DISPOSE]()` runs
  once on disposal, failed creation, or fatal failure microtask).
  Preconstructed `hostBindings` / `defaultHostBindings` maps stay
  application-owned (`bindings[VIR_HOST_DISPOSE]()` is the caller's
  responsibility; VIR never disposes shared maps).
- [Returned Lean cleanups](../guides/REACT.md#effect-cleanup) use native React
  setup and release callbacks. Signal-taking effects and cancellable standalone
  mounts use `Browser.AbortSignal.setup`. Preparing the function acquires
  nothing. Each invocation registers a fresh controller before running user
  code. A retired direct Lean setup is skipped. Setup failure, the returned
  cleanup or provider disposal aborts that invocation once.
- **Native cancellation** stops listeners registered with the signal. For
  resources without a native signal option, the first acquisition creates a
  cleanup list. After abort, the owner drains it in reverse acquisition order.
  This includes disconnecting observers, clearing popup delays, restoring styles,
  attributes and refs, and removing dismissal layers. The last layer in a
  document detaches the shared listeners.
- **Subscriptions** acquire the listener and its native unsubscribe function
  in one host call. [`signal.subscribe`](../guides/BROWSER.md#native-subscriptions)
  guards delivery before calling the source. The source owns partial setup
  until it returns a function. On abort or host rollback, VIR detaches the
  listener before calling unsubscribe once per registration. If abort happens
  during setup, VIR calls unsubscribe immediately on return. The cleanup must
  run entirely in JavaScript, even if the runtime has retired. A Promise from
  either operation is a contract error. VIR does not await a late cleanup.
  Aborting the signal preserves the current call. Explicitly disposing the
  runtime during a call still interrupts it with a disposal error. A source
  that receives that error from its listener must undo its partial setup.
- **Replacement** of an interaction's DOM nodes aborts its old attachment.
  If setup of the new attachment throws, its listeners and DOM changes are
  unwound immediately, even while the parent stays mounted. Manual cleanup
  runs synchronously and reports failures to the caller. Replaceable
  attachments and guarded callbacks or manual cleanup on application-supplied
  signals require native `AbortSignal.any`. For a signal
  from an application controller or `AbortSignal.any`, manual releases run as
  native abort event listeners.
  The platform reports exceptions from those listeners.
- **Callback retirement** is checked before entering direct Lean callbacks
  for popup delays, geometry tracking and dismissal. Guard
  [queued callbacks](../guides/REACT.md#cancellation) before wrapping them.
  Weak keys keep the signal from retaining settled handlers.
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
  `browser.url.*`, `browser.window.*`), generated `browser.<view>.hasBrand`
  (cross-frame native Boolean predicates so Lean reuses the original handle
  directly), graphics
  (`browser.htmlCanvasElement.*`, `browser.canvas2d.*`,
  `browser.canvasGradient.*`, `browser.imageData.*`, `browser.path2D.*`,
  `browser.webgl2.*`), async/lifecycle (`browser.timer.*`,
  `browser.animation.*`, `browser.abortSignal.*`, `browser.fetch`, `browser.response.*`,
  `browser.headers.*`, `browser.formData.*`, `browser.urlSearchParams.*`, `browser.blob.*`), and
  `infoview.*`. Faithful bindings own short names; explicit conversion helpers
  (`EventListener.ofLean`) stay separate.
  `browser.domException.*` reads the `name` and `message` of a caught
  `DOMException` ([JS_EXCEPTIONS.md](../guides/JS_EXCEPTIONS.md#dom-exceptions)).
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

#### Passing an omitted optional parameter

Generated bindings leave out optional JavaScript parameters unless the binding
configuration forwards them, and each binding's documentation names what it
leaves out, for example "Leaves out the optional `options?: FocusOptions`".
Until VIR ships a binding that passes the parameter, declare a target for the
call you need:

```lean
js_object ContextOptions where
  alpha? : Bool

@[vir_js "app.getContext2D"]
opaque getContext2DWith (canvas : @& Lean.Vir.Browser.HTMLCanvasElement) (options : @& ContextOptions) :
    Lean.Vir.Browser.DomM (Lean.Vir.Js.Nullable Lean.Vir.Browser.CanvasRenderingContext2D)
```

```js
hostBindings: { "app.getContext2D": (canvas, options) => canvas.getContext("2d", options) },
```

Call it with `getContext2DWith canvas (← js%{ alpha := false })`. Declare an
import that returns a JavaScript value as an effect, such as `RuntimeM` or
`DomM`. Lean may run a pure import once and share its result.

Validation suites: [HARNESS.md](../HARNESS.md#runtime-browser-and-analysis-work),
[generation GC](../HARNESS.md#generation-gc-and-mocked-shell-lifetime), and
[Infoview RPC checks](../HARNESS.md#infoview-rpc-and-lifetime-checks).
