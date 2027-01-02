# Experimental React and JSX

React, DOM mounting, hooks, and ProofWidgets HTML/JSX are experimental
conveniences outside VIR's official [support scope](../SUPPORT.md).

VIR targets **React 19** (tested against React 19.2, including `Activity` and
`Suspense`; use matching `react` and `react-dom` versions). Start here for
component authoring; see [Infoview](INFOVIEW.md) for editor mounting and RPC,
and [HOST_BINDINGS.md](../reference/HOST_BINDINGS.md) for foreign-value
lifetime rules.

After `open Lean.Vir`, use `React.Hooks.useState` for React state and
`UI.React.useDismiss` for VIR's popup behavior. Import `Vir.React` for the
bindings alone. Import `Vir.UI.React` for the bindings and the UI helpers,
including [`Vir.UI`](BROWSER.md#opt-in-ui-helpers).

### Migrating existing hooks

Replace `import Vir.React.Interactions` with `import Vir.UI.React`. If you
previously relied on `import Vir` or `import Vir.React`, add `import Vir.UI.React`.
Change the prefix from `Hooks` to `UI.React` for `useDismiss`, `useFloating`,
`useRovingFocus`, `useLeanRef` and `useBrowserLayoutEffect`. Calls to React
hooks such as `React.Hooks.useEffect` stay the same.

## Values and construction

`Node` is an actual React node, `ElementType` a native tag or component,
`Props` an ordinary JS object, and `Js.Array Node` a native JS array. There is
no VIR node graph or props protocol; `React.createElement` receives those values
directly.

```lean
import Vir.React

open Lean.Vir.React
open scoped Lean.Vir.Js

def greeting (name : String) : ReactM Node := do
  let props ← Lean.Vir.Js.Object.empty
  Lean.Vir.Js.Object.set props (← js#"className") (← js#"greeting")
  let text ← (s!"Hello, {name}").toJs
  let children ← Lean.Vir.Js.Array.empty
  let _ ← Lean.Vir.Js.Array.push children (← Node.text text)
  Node.createElement (← ElementType.tag (← js#"section")) props children
```

- `Node.createElement` and `Node.fragment` take exact props and a native child
  array (spread into React's variadic child arguments).
- `ElementType.tag` and `Node.text` reuse exact `Js.String` handles without
  decoding. Use `js#"text"` for literals and `← text.toJs` for computed Lean
  strings. `value.length` returns UTF-16 code units as `Float` (test emptiness
  with `(← value.length) == 0`).
- `ElementType.fromComponent?` preserves function components and React's `memo`,
  `forwardRef`, and `lazy` wrappers; it returns `none` for tags, elements, or
  other values.

### Lean HTML and JSX

Importing `Vir.ProofWidgets.Jsx` enables `jsx%{...}` for native construction;
`js%{...}`, `js#[...]`, and `js#"..."` require `open scoped Lean.Vir.Js`:

```lean
import Vir.ProofWidgets.Jsx
open Lean.Vir Lean.Vir.React
open scoped Lean.Vir.Js

def greeting (name : Js.String) : ReactM Node := do
  let style ← js%{ "color" := js#"red" }
  jsx%{<section className="greeting" style={style}>Hello, {name}</section>}

def item (key text : String) : ReactM Node := do
  let label ← text.toJs
  jsx%{<span key={← key.toJs} title={label}>{label}</span>}
```

- **Evaluation & own-property semantics:** `js%{ ... }`, `js#[ ... ]`, and
  `jsx%{ ... }` define own data properties in source order (last duplicate wins)
  without invoking inherited setters. Literal `__proto__` keys are rejected
  (explicit `Js.Object.set` keeps ordinary JS assignment). JSX batches
  construction—evaluating all attribute actions before defining props, then all
  child actions before filling the child array—so a property-definition failure
  can occur after more actions than per-field construction
  ([semantic fidelity](../reference/HOST_BINDINGS.md#semantic-fidelity)).
- **Explicit conversion:** `js#"..."` inserts its conversion automatically in
  object fields, array literals, and JSX attributes, whereas `key.toJs` needs an
  explicit `←`. Bare Lean strings are never converted implicitly (use `Html.text`
  or `.toJs`). Events take native functions (`Js.Function.ofLeanVoid`).
- **Components, `@props`, and typed schemas:** Pass an already-typed props
  object as the sole attribute with `<Component @props={props}/>` (exact-object
  passing, not copy/spread). `{...props}` and `{...items}` spreads are rejected.
  For compile-time prop checks, declare a flat structure of JS value fields
  (nominal views directly, e.g. `content : React.Node`) and read fields with
  `js_field%`:

```lean
structure LabelProps where
  title : Js.String

def Label : RuntimeM (FunctionComponent (Js LabelProps)) :=
  FunctionComponent.ofLean fun props => do
    Node.text (← js_field% props "title")
```

  Tag optional fields with `attribute [js_optional] LabelProps.title` (omission
  writes no property; `js_field%` returns `Js.UndefinedOr Js.String`; a field
  typed `Js.UndefinedOr` without `[js_optional]` remains required). Generic,
  dependent, and inherited schemas—and schema fields named `key`, `children`, or
  `__proto__`—are unsupported. Pass `key={id}` separately (native
  string/number/bigint, optionally null/undefined; consumed by React as element
  metadata and not readable via `js_field%`). **Schemas are static contracts
  only:** `js_field%` performs one native property read and does not validate
  untrusted external/RPC data. Lowercase tags and `FunctionComponent Props`
  accept untyped native properties.
- **Valid child & render shapes (`Node.Shape`):** `Html` is a deferred
  `ReactM Node`. Supported shapes are `Node`, `Js.String`, `Js Float`, `Js Nat`,
  `Js Bool`, `Js.Undefined`, and recursively `Js.Array` / `Js.Nullable` /
  `Js.UndefinedOr` of these (`null`/`undefined`/booleans render nothing; native
  arrays occupy one child slot without flattening; Lean arrays, `Js.Any`,
  Promises, and arbitrary iterables are excluded). `Root.render` accepts any
  `[JsHandleView α] [Node.Shape α]` (no extra `Js` wrapper), and
  `Node.createElement`/`fragment`/`functionComponent` accept `Js.Array α` with
  `[Node.Shape α]` (erased zero-cost casts; use `Node.ofJs` when an explicit
  `Node` is needed).
- **Native list rendering:** Map native arrays directly with `Js.Array.map` and
  `Js.Function.ofLean3` (or unary callbacks via the `Array.map`-specific
  coercion; specify `(β := Node)` if inference needs it). `Array.map` skips
  sparse holes, propagates exceptions, and does not construct a Lean array:

```lean
def labels (values : Js.Array Js.String) : ReactM Node := do
  let render ← Js.Function.ofLean3 fun (label : Js.String) (_ : Js Float)
      (_ : Js.Array Js.String) =>
    jsx%{<span key={label}>{label}</span>}
  jsx%{<div>{values.map render}</div>}
```

### JSX text and tags

Each `jsx%{...}` has one root element and can end a `do` block directly.
Only literal whitespace and HTML comments may surround the root. Character
references such as `&#32;` belong inside the element.
JSX uses [Lean's HTML grammar](https://github.com/leanprover/lean4/blob/v4.38.0-rc2/src/Lean/Data/Html/Syntax.lean)
and builds React nodes directly. Tag names must match exactly, including case.
Use `<input disabled/>` for a void element. A bare attribute passes JavaScript
`true`. A component such as `<Input>label</Input>` may take children.

- Text keeps spaces and tabs on a line. In `<b>x</b> <i>y</i>`, the space
  is a separate React child. Indentation around line breaks disappears and
  nonempty lines of text join with one space. HTML comments add no child.
- Text and quoted attributes decode HTML references once. Write `A &amp; B`
  for `A & B`. For a literal `&amp;`, use an expression such as
  `jsx%{<span title={js#"&amp;"}>{Html.text "&amp;"}</span>}` with
  `open Lean.Vir.ProofWidgets`.
- The same rules apply inside `<pre>`. To preserve exact whitespace, pass a
  string as a child, for example `jsx%{<pre>{Html.text "\n\tline  one"}</pre>}`.

See
[ProofWidgetsHtml.lean](../../fixtures/ProofWidgetsHtml.lean) and
[ProofWidgetsJsxSubset.lean](../../fixtures/ProofWidgetsJsxSubset.lean). This
native facade is distinct from upstream's
[serialized `ProofWidgets.Html` protocol](INFOVIEW.md#optional-serialized-html).

## Components and roots

`ReactM` is a transparent alias for `RuntimeM`, not a purity boundary.
`FunctionComponent.ofLean` converts a Lean render function directly into a
native JS function component—**construct it once and reuse it** to preserve
React component identity (creating a new function remounts the subtree).

To attach Lean-owned state to component props, box it explicitly with
`LeanRef.toJSL`, wrap with `Props.WithData.make`, and read via
`Props.WithData.data` + `LeanRef.fromJSL` (`WithData.children` returns the exact
React `Node`). Native panel props and ordinary components need no `WithData`.

`Root.create` / `Root.createWithPrefix` wrap `ReactDOMClient.createRoot`, and
`Root.hydrate` wraps `ReactDOMClient.hydrateRoot` with optional
`identifierPrefix` and `onRecoverableError : Lean.Vir.Error → DomM Unit`
(preserving the original JavaScript error value via `error.toJs`, omitting
React's `errorInfo`, and suppressing callback entry once the callback or
lifecycle retires). All three register the root for runtime teardown (with
rollback on publication failure; rollback or disposal calls `root.unmount()`,
which clears server-rendered markup). Calling `Root.hydrate` requires a host
whose `react-dom/client` exports `hydrateRoot` (existing hosts without
`hydrateRoot` keep working when hydration is unused), and unmounting a root
before hydration completes can deliver React's early-update error to
`onRecoverableError`. Retain and reuse the returned root for updates.
`Root.unmount` invokes the native unmount before removing registration so a
failed unmount remains eligible for runtime cleanup
([active resources](../reference/HOST_BINDINGS.md#active-resources)).

### Closing a program

If your page owns the React root and the VIR program, **unmount React while
Lean and the browser services are still live**. React can run a pending setup
during unmount, as well as the cleanup functions. Stop new work first. Close
all roots using this program before disposing it. For one root, outside a
React commit or Lean call, the order is

```js
try {
  root.unmount()
} finally {
  program.dispose()
}
```

If a ref, effect or Lean callback requests shutdown, let the owner perform
both steps after that call returns. For instance, schedule the block above
in a microtask and wait for it before reusing the container. A call to
`root.render(null)` only schedules a render. A delay alone cannot tell you
when that render has committed. See [the browser demo](../../web/app/react-tamagotchi.js).

A child component owns only its effects. React may replay them or disconnect
and reconnect a hidden subtree. Leave the program with its owner, including
in [Infoview](INFOVIEW.md#publication-and-recovery). A fatal interpreter
failure ends the ability to run Lean cleanup. See
[host ownership](../reference/HOST_BINDINGS.md#ui-cleanup-versus-runtime-disposal).

## Hooks, refs, and events

Hooks forward exact JS values to React. Purity, hook ordering, dependency
completeness, and Strict Mode replay safety remain application responsibilities.

- **`Hooks.useState`:** Uses initializer-first inference (`Initial.Accepts`):
  explicit `(α := S)` or contextual types win; otherwise state is inferred only
  from `Initial.ofValue`, `Initial S`, or `Js.Function0 S`. **To store a
  function**, return it from an initializer or updater (`Js.Function.ofLean0
  (pure handler)`): `Initial.ofValue handler` and type annotations do **not**
  stop React from calling a function as an initializer or updater.
- **Tuple binding:** Use `js#let (value, setter) ← Hooks.useState ...` (or `:=`
  for an existing tuple) in `open scoped Lean.Vir.Js` for direct indexed
  `Tuple2.first`/`second` projection without allocating a Lean pair or invoking
  JS iterators. Use `SetStateAction.ofValue` / `ofUpdater` and
  `Js.Function.callVoid` to invoke setters.
- Pass a Lean `do` block to `React.Hooks.useEffect` or
  `UI.React.useBrowserLayoutEffect`.
  Return [cleanup](#effect-cleanup) and choose [dependencies](#hook-dependencies)
  to control when setup repeats.
  `React.Hooks.useEffect` retains the native `EffectCallback` form and the Lean
  cleanup form. Its `AbortSignal → DomM Unit` overload is a VIR adapter to the
  same official React hook, and React receives a native cleanup function or
  `undefined`.
  `UI.React.useBrowserLayoutEffect` is a VIR helper over the existing effect
  protocol. It chooses React's `useLayoutEffect` in a browser and `useEffect`
  without a document. It adds no upstream hook binding.
- **Refs & events:** Refs are native `{ current }` objects (`Ref.get`/`Ref.set`).
  Event handlers receive `React.SyntheticEvent` (`nativeEvent`,
  `nativeEventInDom`, `target`, `currentTarget`, `defaultPrevented`,
  `preventDefault`, `stopPropagation`, `getKey : Js.UndefinedOr Js.String`).
  Read `currentTarget` synchronously during dispatch—React may clear it after
  the handler returns. Narrow `target` explicitly before element access; use
  `Browser.KeyboardEvent` for `isComposing`, modifiers, and `repeat`.

### Hook dependencies

Use `deps#[...]` to build a native `DependencyList` from JS values of different
types. For example, restart a timer when its callback changes.

```lean
import Vir.React

open Lean.Vir
open scoped Lean.Vir.React

def useTicker (tick : Js.Function0 Unit) : React.ReactM Unit := do
  React.Hooks.useEffect (deps := ← deps#[tick]) do
    let id ← Browser.Timer.setInterval tick.callVoid 1000
    return Browser.Timer.clearInterval id
```

| Intent | Lean setup (either form) | Native setup `EffectCallback` |
| --- | --- | --- |
| Run after every commit | Omit `deps` | `(← Js.UndefinedOr.undefined)` |
| No reactive inputs | `(deps := ← deps#[])` | `(.ofJs (← deps#[]))` |
| Follow an existing array `xs` | `(deps := xs)` | `(.ofJs xs)` |

Lean selects the hook by the setup type. A Lean body can take an optional
array. A native setup receives the usual React call with no arguments and
returns `undefined` or a cleanup function. Pass its dependencies explicitly,
as in `React.Hooks.useEffect setup (.ofJs (← deps#[x, y]))`. All forms pass the
exact array to React. `React.Hooks.useMemo calculate (← deps#[x, y])` and
`React.Hooks.useCallback callback (← deps#[x, y])` require an array.

Use `open Lean.Vir` for qualified names and `open scoped Lean.Vir.React` for
`deps#[...]`. Opening `Lean.Vir.React` also enables this notation. Selectively
opening an overloaded name with `open Lean.Vir.React.Hooks (useEffect)` is
ambiguous. To select an overload explicitly, use `React.Hooks.Cleanup.useEffect`
for returned cleanup, `React.Hooks.Dom.useEffect` for a signal, or
`React.Hooks.Native.useEffect` for a native callback. The same three namespaces
under `UI.React` provide `useBrowserLayoutEffect` after `import Vir.UI.React`.
If Lean lists several overloads for a `do` block ending in a `DomM Unit` action,
add `return none` when there is nothing to release.

Each time you build the array, Lean evaluates each entry once from left
to right. Objects and functions keep their JS identity. Convert Lean data
explicitly, as in `deps#[anchor, ← JsValue.ofBool active]`. A Lean action has
no JS identity. Use its reactive inputs as dependencies. Wrapping the same
Lean value with `LeanRef.toJSL` on each render creates a new JS identity.
Using it as a dependency repeats the effect. Keep the array length constant
and leave the array unchanged while React retains it. Strict Mode can replay
setup even with an empty array.

### Keyboard and popup interactions

Import `Vir.UI.React`, then call the interaction helpers
unconditionally in the same order on every render. These helpers use the
current window and document for focus, dismissal and positioning. Keep the
anchor and popup in that document.
Use `React.createPortal` to render into an unclipped container such as `document.body`.

```lean
import Vir.UI.React

open Lean.Vir Lean.Vir.React
open scoped Lean.Vir.Js

def usePicker (group anchor popup : Ref (Js.Nullable Browser.Element))
    (active : Bool) (close : Browser.DomM Unit) : ReactM Unit := do
  UI.React.useRovingFocus group (← js#":scope > [data-item]")
  let popupPressed ← React.Hooks.useRef (← JsValue.ofBool false)
  UI.React.useDismiss anchor popup active close (pressState := some popupPressed)
  UI.React.useFloating anchor popup active close
```

- **`UI.React.useRovingFocus`** manages one Tab stop across matching direct children
  (Left/Right/Home/End; skips modified keys and nested controls). Let the hook
  own `tabindex` while mounted; re-render the owner when the item set changes.
- **`UI.React.useDismiss`** handles Escape, outside presses, and outside focus changes
  (installed in the layout phase so Tab-opened popups immediately catch Escape).
  Only the most recently activated layer handles Escape; outside press/focus
  dismisses layers top-down until a containing layer is reached. Pass
  `(consumeEscape := true)` when a pointer preview should claim Escape without
  moving focus; pass a per-popup `pressState` ref so parent blur handlers do not
  close during popup text selection. Set `active` to `false` on close and `true`
  on reopen to re-register layer order.
- **`UI.React.useFloating`** positions, flips, and clamps the popup within the viewport
  on scroll/resize with pointer-gap grace. Pass `(pointerOpened := true)` for
  pointer previews (checks early exit and ignores trigger focus; keyboard mode
  keeps trigger focus holding the popup open). Drags ending outside preserve
  selected text. The hook owns inline positioning, size limits, and overflow
  while active—set size limits before opening.
  When Suspense hides the component calling `UI.React.useFloating`, the helper
  cancels pending pointer leave and stops watching geometry. Your component keeps
  the open state. On reveal, the hook reads the current refs after commit
  and resumes tracking if the popup is still active.

All three hooks skip DOM work during SSR. Replaceable attachments require
[native `AbortSignal.any`](../reference/HOST_BINDINGS.md#active-resources).
Unmounting or disposing the owning browser provider releases the hooks'
listeners, observers, and timers.
See [ReactPortalPrefix.lean](../../fixtures/runtime/ReactPortalPrefix.lean) and [react-interactions-entry.js](../../tests/browser/react-interactions-entry.js).

### Effect cleanup

Return an action from the setup block as in [the timer example](#hook-dependencies).
React runs it before setting up changed dependencies and when it removes
the effect. For work before paint, use `UI.React.useBrowserLayoutEffect`.

The block has type `DomM (Option (DomM Unit))`. Lean wraps an action in
`some` when you return it. For a nested cleanup block, write `return some do ...`
so Lean can infer the inner monad. Write `return none` when there is nothing
to release. Each setup must finish synchronously. If it throws before returning,
React never receives a cleanup. Release partial work where it was acquired.
See [which failures are catchable](JS_EXCEPTIONS.md#which-failures-are-catchable)
before relying on `finally` to make further browser calls.

Use `fun signal => do ...` when resources support cancellation or a queued
callback could outlive the effect. Each invocation receives a fresh native
`AbortSignal`, including during Strict Mode replay.

```lean
import Vir.UI.React

open Lean.Vir Lean.Vir.Browser Lean.Vir.React

def usePlacement (anchor popup : Element) (position : DomM Unit) : ReactM Unit :=
  UI.React.useBrowserLayoutEffect fun signal => do
    position
    UI.observeGeometry anchor popup position signal
```

`UI.observeGeometry` watches both elements and listens for resize and captured
scroll events in the anchor's window. Use elements in the same window. If
you have refs, read the current nodes inside setup, as in
[Hover.lean](../../examples/VirNativeInfoview/Hover.lean).

Pass the same signal to each resource that should stop together.

- `target.addEventListener "click" (signal := signal) fun ev => ...` lets the
  browser remove the listener on abort. To remove one yourself, use a
  [listener object](BROWSER.md).
- For a [native subscription](BROWSER.md#native-subscriptions) that returns
  an unsubscribe function, use `signal.subscribe source fun value => ...`.
  Include the source and the listener's reactive inputs in the dependencies.
- For a [one-shot timer](BROWSER.md), `signal.delay? action ms` cancels the
  pending action on abort. It returns `none` if already aborted.
- For [async work](#cancellation), pass the signal to the request and guard
  queued continuations. Use `AbortSignal.any` to combine lifetimes, for
  example when replacing a popup without unmounting its owner.

React cleanup, a setup exception or disposal of the owning provider aborts the
signal once. Cleanup runs in JavaScript even if Lean has retired. Work started
without the signal keeps its own lifetime. With a
[shared binding map](../reference/HOST_BINDINGS.md#active-resources), the
application owns provider disposal. Unmount each UI before retiring its runtime.

### Per-component Lean state (`UI.React.useLeanRef`)

`RuntimeRef.new` allocates a fresh mutable Lean cell every time it runs. Inside
a React component or custom hook, calling `RuntimeRef.new` at render time gives
each render an independent cell — useful only for single-render or single-effect
scratch state.

When you need mutable Lean state that persists across renders of one mounted
component instance (such as a click counter, cached Lean structure, or
latest-commit flag), use `UI.React.useLeanRef initial : ReactM (RuntimeRef α)`
instead of wiring `React.Hooks.useRef` and `LeanRef.toJSL`/`fromJSL` by hand. Read
and write the ref inside event handlers or effects, not during render — use
`React.Hooks.useState` for values that affect rendered output:

```lean
import Vir.UI.React

open Lean.Vir

def useClicks (initial : Nat) : React.ReactM (Unit → RuntimeM Nat) := do
  let count ← UI.React.useLeanRef initial
  return fun _ => do
    count.modify (· + 1)
    count.get
```

`UI.React.useLeanRef` keeps one stable `RuntimeRef` per mounted component instance
across re-renders, Strict Mode replay, and `<Suspense>` hide/reveal (initially
suspended render attempts that React discards before committing may reallocate
cleanly), and starts fresh if the component unmounts and remounts.

### Error boundaries and shared boundary signal (`UI.React.errorBoundary`)

Use `UI.React.errorBoundary` to catch subtree render errors with recovery UI,
failure-scoped retry, `Object.is` `resetKey` rotation, a per-mount
`Browser.AbortSignal`, and an optional SSR/hydration gate:

```lean
import Vir.UI.React
import Vir.ProofWidgets.Jsx

open Lean.Vir Lean.Vir.React

def viewWithBoundary (content : React.Node) (pageKey : Js.Any) : ReactM React.Node :=
  UI.React.errorBoundary content
    (resetKey := some pageKey)
    (staticFallback := some (React.Node.ofJs <$> Js.UndefinedOr.undefined (α := React.Node)))
    fun _err retry => do
      let onRetry ← Js.Function.ofLeanVoid fun (_ : SyntheticEvent) => retry.toRuntime
      jsx%{<div role="alert"><button onClick={onRetry}>Retry</button></div>}
```

React catches failures in descendants. Build a child component if its render
can throw. Work that the parent performs while constructing `content` runs
before this boundary exists. The recovery and static renderers each run in a
separate function component. Follow the Rules of Hooks in each, and return a
distinct component when switching between layouts with different hooks.

- **Read the shared signal** in Lean with
  `UI.React.useBoundarySignal : ReactM (Option Browser.AbortSignal)` or from
  native JavaScript React children with `useBoundarySignal()` exported by
  `lean-vir/react-host-bindings`. Both observe the exact same signal (`none` /
  `null` outside a boundary). Strict Mode replay, Suspense and Activity
  hide/reveal preserve the signal. Pass it to `UI.React.useCommittedEffect`
  to stop an individual request on Activity hide and restart it on reveal.
- **Removal and replacement** close VIR delivery guards on the boundary signal
  during commit, before replacement layout effects. A caught error, committed
  key change or host disposal aborts the signal synchronously. Ordinary
  removal aborts during passive cleanup. An already-hidden Activity has no
  passive cleanup left, so native abort listeners run in the next microtask.
  For queued Lean work use `DomM.onSettled` with the signal. A native check
  of `signal.aborted` alone misses the interval before abort.
- **Retry** resets the boundary only while the same failure is current. A
  stale `retry` cannot clear a newer failure.
- **`onError`** is an optional handler of type `Lean.Vir.Error → Js.String → Browser.DomM Unit`
  receiving the thrown value (preserving exact JS identity via `err.toJs`) and
  React's `componentStack` after the boundary signal aborts. Ordinary
  exceptions thrown by `onError` are logged without crashing the fallback UI.
- **For SSR and hydration**, omit `staticFallback`
  (`none`) to render `children` directly on both server and client. Pass
  `some renderStatic` (including an empty node such as
  `Node.ofJs <$> Js.UndefinedOr.undefined (α := React.Node)`) to render `renderStatic` during SSR
  and React 19 hydration (including deferred `<Suspense>` hydration) before
  switching to `children` on the client.
- **Fatal runtime errors** bypass recovery. If a Wasm trap retires the runtime
  or the host lifecycle has ended, the boundary skips `onError` and rethrows
  the original error to the outer host.

Native React children can use VIR's `useCommittedEffect` from the same
module as `useBoundarySignal`. Pass the boundary signal explicitly to link
the task to its parent. Outside a boundary the parent is `null` and React
still owns the task. Pass stable functions as `publish` and `report`, for
example state setters or callbacks created with `useCallback`. An inline
callback that updates state can restart the request on every render.

```js
import { useBoundarySignal, useCommittedEffect } from "lean-vir/react-host-bindings";

function usePreview(url, publish, report) {
  const parent = useBoundarySignal();
  useCommittedEffect((signal, isCurrent) => {
    async function request() {
      const response = await fetch(url, { signal });
      if (!response.ok) throw new Error(response.statusText);
      return response.text();
    }
    void request().then(
      text => { if (isCurrent()) publish(text); },
      error => { if (isCurrent()) report(error); },
    );
  }, [url, publish, report], parent);
}
```

Setup runs synchronously during React's passive effect. Start async work
inside it and use the signal for cleanup. Setup returns neither a promise
nor a cleanup function. A setup exception aborts its signal and propagates
to React. Changing the parent or any dependency starts a fresh task.
Omitting the dependency list restarts the task on every commit.

Strict Mode can run setup twice with the same parent. Each setup receives
a fresh signal. The signal cancels work, while `isCurrent()` checks whether
the result still belongs to this task. If publication queues more work,
check again where that work applies the result.

### Layout vs. passive effects under Suspense

In React 19, hiding a subtree under `<Suspense>` tears down **layout effects**
(`UI.React.useBrowserLayoutEffect`) immediately while leaving **passive effects**
(`React.Hooks.useEffect`) mounted until unmount (rerunning whenever their dependencies
change):

- Use `UI.React.useBrowserLayoutEffect` as the lifetime owner for resources that
  must stop while the component is hidden — especially timers, viewport or
  resize observers, and inline positioning on portaled elements outside the
  hidden subtree.
- Use `React.Hooks.useEffect` for state that should survive a hide/reveal without
  rebuilding (such as roving `tabindex` stops).
- React attaches DOM `ref`s during the layout pass in tree order. A component
  that renders *before* a sibling holding a target `ref` cannot observe that
  sibling's `ref.current` inside `UI.React.useBrowserLayoutEffect` on initial mount;
  read cross-sibling refs in a passive `useEffect` (after layout refs commit).

### Committed-attempt async effects (`UI.React.useCommittedEffect`)

When an async effect must survive `<Suspense>` hide/reveal **and** retire its
identity before any replacement component's layout effect can observe a stale
reply (even when selection or dependencies stay identical), use
`UI.React.useCommittedEffect`:

```lean
import Vir.UI.React

open Lean.Vir Lean.Vir.Browser Lean.Vir.React

def usePreviewRequest (selection : Js.Any) (selectionSignal : AbortSignal)
    (fetchPage : AbortSignal → DomM (Js.Promise Js.Any))
    (onReply : Js.Any → DomM Unit) (onError : Lean.Vir.Error → DomM Unit) :
    ReactM Unit := do
  UI.React.useCommittedEffect
    (deps := ← deps#[selection])
    (signal := some selectionSignal)
    fun signal isCurrent => do
      let promise ←
        try fetchPage signal
        catch
          | .js reason => Js.Promise.reject reason
          | err => throw err
      let _ ← DomM.onSettled promise
        (fun reply => do if ← isCurrent then onReply reply)
        (fun err => do if ← isCurrent then onError err)
        (signal := some signal)
```

This example discards the returned promise because it assumes `onReply` and
`onError` cannot throw. If either can throw, [attach `DomM.onRejected`](#cancellation)
to that promise with the same signal.

Include every input that changes the request in `deps`. A re-render of the
same instance with unchanged dependencies and external signal keeps its
attempt. Check `isCurrent` where a result is published, including inside
a delayed state updater. A reply can be stale before passive cleanup aborts
the signal.

- **Insertion-phase identity, passive abort:** VIR tracks the committed attempt
  token in a native `React.useInsertionEffect` ref (never entering Wasm or
  aborting during insertion) and starts/aborts the per-setup `AbortSignal` in
  `React.useEffect` (skipped on SSR).
- **Escaping `isCurrent` & StrictMode safety:** `isCurrent : DomM Bool` can
  escape into async callbacks and queued React state updaters. Each setup
  owns its own `AbortController`, so a Strict Mode replay can never make an
  earlier setup current again. Pass the per-setup
  `signal` to `DomM.onSettled` to guard both promise branches before Lean entry.

If a request can throw before returning its promise, catch the JS value
at the request call as above. Returning a rejected promise lets the same
signal guard both failure paths. Leave unexpected setup errors to React.

When migrating from resource compatibility 26, remove `onSetupError`.
Reporting an error during setup could queue an update for an already
superseded request. Keep expected failures in the guarded request path.
For unexpected failures, React receives the original exception after
cleanup, including when a parent cancelled the task during setup. If cleanup
triggered by the throw also fails, an `AggregateError` preserves both errors
with the setup error first. Errors from an earlier abort listener are reported
separately by the host. Use an error boundary to contain a failure within a
subtree. Without one, an uncaught error can unmount the root.

## Implemented calls and gaps

Exact upstream React signatures live in
[Vir/React/Generated.lean](../../Vir/React/Generated.lean) and
[Vir/React/Core.lean](../../Vir/React/Core.lean) (baseline:
[React 19.2](https://react.dev/reference/react)). VIR-specific UI helpers are
provided by the opt-in `Vir.UI` modules.

| React API | Lean surface |
| --- | --- |
| `createElement` / `Fragment` | `Node.createElement` / `Node.fragment` (exact type, props, `Js.Array` children) |
| Function component | `FunctionComponent.ofLean` (construct once); external components via `ElementType` |
| `createRoot` / `hydrateRoot` / `render` / `unmount` | `Root.create`, `Root.createWithPrefix` (`identifierPrefix`), `Root.hydrate` (`identifierPrefix`, guarded `onRecoverableError`), `Root.render`, `Root.unmount` |
| `createPortal` | `createPortal children container` (default key; keeps React parent & lifetime) |
| `useState` | `React.Hooks.useState` (initializer-first inference; no-arg overload omitted) |
| `useReducer` / `dispatch` | `React.Hooks.useReducer`, `React.Hooks.useReducerWithInit` (single action); invoke via `Js.Function.callVoid` |
| `useRef` | `React.Hooks.useRef`, `Ref.get`, `Ref.set` |
| `useEffect` | `React.Hooks.useEffect` |
| `useLayoutEffect` | No direct binding. `UI.React.useBrowserLayoutEffect` uses it in browsers and falls back to `useEffect` without a document. |
| `useInsertionEffect` | No direct binding. `UI.React.useCommittedEffect` uses it internally (pure JS ref identity only) paired with a passive per-setup `AbortSignal`. Error boundaries use it to close delivery before cleanup. |
| `useMemo` / `useCallback` | `React.Hooks.useMemo`, `React.Hooks.useCallback` (preserves `Js.Function0`–`Function3` via `Js.Function.Shape`) |
| `useContext` | `React.Hooks.useContext` (consumer only; context creation/provider bindings omitted) |
| `useId` | `React.Hooks.useId : ReactM Js.String` (accessibility IDs only; use stable data IDs for list keys and `Root.createWithPrefix` for multi-root isolation) |

## Cancellation

Start requests in a passive effect. Signal-taking Lean setups use
`EffectCallback.ofLean` internally. You can also call it to construct a
native setup separately. For an existing JavaScript function `start` that
takes a signal, use the underlying adapter with native dependencies:

```lean
React.Hooks.useEffect (← Browser.AbortSignal.setup start) deps
```

Each invocation (including Strict Mode replays) passes a fresh native
`AbortSignal` to `start` and returns native cleanup that aborts on replacement,
unmount, or setup failure (no work runs during SSR).

**Guard queued unary void callbacks with `Js.Function.unlessAborted` before
adding any JS wrapper or decorator.** Wrapping first hides the synchronous
runtime-retirement check (needed for callbacks already queued ahead of a fatal
Wasm trap). Never copy private callback metadata.

In `Browser.DomM`, handle the request and its callbacks separately when they
have different failure policies:

```lean
let handled ← DomM.onSettled pending onReply onRequestError (signal := signal)
discard <| DomM.onRejected handled onHandlerError (signal := signal)
```

`onRequestError` sees only a rejection of `pending`. If either handler throws,
`onHandlerError` receives the original reason as a `Lean.Vir.Error`. Success
skips the second callback entirely. If recovery itself throws, the returned
promise rejects. Discard it only when recovery cannot fail.

For one failure policy, [InfoviewRequest.lean](../../examples/InfoviewRequest.lean)
uses a guarded `thenVoid` followed by `DomM.onRejected`. This catches both
transport rejections and exceptions from the reply handler.

Pass the same signal to each step. `onSettled` accepts an optional signal.
`onRejected` requires it because the owner can abort between a handler
throwing and recovery running in the next microtask. After abort or runtime
retirement, guarded callbacks return `undefined` without entering Lean.
Use `Js.Promise.catch` for unguarded recovery. Pass the signal to the
transport separately to request cancellation.

- **React timing:** A new view can commit before passive cleanup runs. Tag
  results with an immutable request identity and reject mismatches inside pure
  state updaters; recheck freshness after calls that can reenter React. Beware
  tracking identity via `UI.React.useBrowserLayoutEffect`. Suspense can run layout
  cleanup while leaving the request alive, so clearing identity there can drop a
  reply delivered while hidden (and starting requests in layout effects blocks
  paint). Combine document-level invalidation signals via
  `Browser.AbortSignal.any` where supported.
- **Runtime lifetime:** A retained Lean callback keeps a healthy runtime alive,
  but disposal or a fatal Wasm trap blocks entry. Direct `unlessAborted` guards
  skip synchronously on trap; native cleanup and host-binding disposal still
  abort outstanding setups without entering Lean.

## Host implementation and validation

`lean-vir/react-host-bindings` (`web/src/react/`) delegates directly to official
React 19 and ReactDOM (no custom reconciler; Node installs no DOM/React). See
[OBJECT_ABI.md](../reference/OBJECT_ABI.md#externref-and-foreign-values) for
Wasm transport, [browser smoke checks](../HARNESS.md#browser-smoke) for React
matrix validation, and [Infoview RPC checks](../HARNESS.md#infoview-rpc-and-lifetime-checks)
for real-server acceptance.
