# Experimental React and JSX

React, DOM mounting, hooks, and ProofWidgets HTML/JSX are experimental
conveniences outside VIR's official [support scope](../SUPPORT.md).

VIR targets **React 19** (tested against React 19.2, including `Activity` and
`Suspense`; use matching `react` and `react-dom` versions). Start here for
component authoring; see [Infoview](INFOVIEW.md) for editor mounting and RPC,
and [HOST_BINDINGS.md](../reference/HOST_BINDINGS.md) for foreign-value
lifetime rules.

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

Each `jsx%{...}` has one root element and can end a `do` block directly. See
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

`Root.create` / `Root.createWithPrefix` wrap `ReactDOMClient.createRoot` and
register the root for runtime teardown (with rollback on publication failure).
Retain and reuse the returned root for updates. `Root.unmount` invokes the
native unmount before removing registration so a failed unmount remains eligible
for runtime cleanup ([active resources](../reference/HOST_BINDINGS.md#active-resources)).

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
- **`Hooks.useEffect` & `DependencyList`:** Setup returns `undefined` or a
  zero-arg cleanup (`Js.Function.ofLean0Void`, widened via `Js.UndefinedOr.ofJs`).
  Pass `Js.UndefinedOr.undefined` to run after every commit or
  `Js.UndefinedOr.ofJs (js#[Js.erase x, ...])` for exact dependencies. **Never
  mutate a `DependencyList` while React retains it.** Use `DomM.toRuntime` for a
  zero-cost view of `DomM` inside `RuntimeM` callbacks.
- **Refs & events:** Refs are native `{ current }` objects (`Ref.get`/`Ref.set`).
  Event handlers receive `React.SyntheticEvent` (`nativeEvent`,
  `nativeEventInDom`, `target`, `currentTarget`, `defaultPrevented`,
  `preventDefault`, `stopPropagation`, `getKey : Js.UndefinedOr Js.String`).
  Read `currentTarget` synchronously during dispatch—React may clear it after
  the handler returns. Narrow `target` explicitly before element access; use
  `Browser.KeyboardEvent` for `isComposing`, modifiers, and `repeat`.

### Keyboard and popup interactions

Import `Vir.React` and call the interaction hooks unconditionally in the same
order on every render; render popups with `React.createPortal` into an unclipped
container such as `document.body`:

```lean
open Lean.Vir Lean.Vir.React
open scoped Lean.Vir.Js

def usePicker (group anchor popup : Ref (Js.Nullable Browser.Element))
    (active : Bool) (close : Browser.DomM Unit) : ReactM Unit := do
  Hooks.useRovingFocus group (← js#":scope > [data-item]")
  let popupPressed ← Hooks.useRef (← JsValue.ofBool false)
  Hooks.useDismiss anchor popup active close (pressState := some popupPressed)
  Hooks.useFloating anchor popup active close
```

- **`useRovingFocus`:** Manages one Tab stop across matching direct children
  (Left/Right/Home/End; skips modified keys and nested controls). Let the hook
  own `tabindex` while mounted; re-render the owner when the item set changes.
- **`useDismiss`:** Handles Escape, outside presses, and outside focus changes
  (installed in the layout phase so Tab-opened popups immediately catch Escape).
  Only the most recently activated layer handles Escape; outside press/focus
  dismisses layers top-down until a containing layer is reached. Pass
  `(consumeEscape := true)` when a pointer preview should claim Escape without
  moving focus; pass a per-popup `pressState` ref so parent blur handlers do not
  close during popup text selection. Set `active` to `false` on close and `true`
  on reopen to re-register layer order.
- **`useFloating`:** Positions, flips, and clamps the popup within the viewport
  on scroll/resize with pointer-gap grace. Pass `(pointerOpened := true)` for
  pointer previews (checks early exit and ignores trigger focus; keyboard mode
  keeps trigger focus holding the popup open). Drags ending outside preserve
  selected text. The hook owns inline positioning, size limits, and overflow
  while active—set size limits before opening.

All three hooks perform no DOM work during SSR and release listeners, observers,
and timers on unmount. See [ReactPortalPrefix.lean](../../fixtures/runtime/ReactPortalPrefix.lean)
and [react-interactions-entry.js](../../tests/browser/react-interactions-entry.js).

## Implemented calls and gaps

Exact signatures live in [Vir/React/Generated.lean](../../Vir/React/Generated.lean)
and [Vir/React/Core.lean](../../Vir/React/Core.lean) (baseline:
[React 19.2](https://react.dev/reference/react)).

| React API | Lean surface |
| --- | --- |
| `createElement` / `Fragment` | `Node.createElement` / `Node.fragment` (exact type, props, `Js.Array` children) |
| Function component | `FunctionComponent.ofLean` (construct once); external components via `ElementType` |
| `createRoot` / `render` / `unmount` | `Root.create`, `Root.createWithPrefix` (`identifierPrefix`), `Root.render`, `Root.unmount` (no hydration or root error callbacks) |
| `createPortal` | `createPortal children container` (default key; keeps React parent & lifetime) |
| `useState` | `Hooks.useState` (initializer-first inference; no-arg overload omitted) |
| `useReducer` / `dispatch` | `Hooks.useReducer`, `Hooks.useReducerWithInit` (single action); invoke via `Js.Function.callVoid` |
| `useRef` | `Hooks.useRef`, `Ref.get`, `Ref.set` |
| `useEffect` / `useLayoutEffect` | `Hooks.useEffect`, `Hooks.useBrowserLayoutEffect` (falls back to passive effect without `document`) |
| `useMemo` / `useCallback` | `Hooks.useMemo`, `Hooks.useCallback` (preserves `Js.Function0`–`Function3` via `Js.Function.Shape`) |
| `useContext` | `Hooks.useContext` (consumer only; context creation/provider bindings omitted) |
| `useId` | `Hooks.useId : ReactM Js.String` (accessibility IDs only; use stable data IDs for list keys and `Root.createWithPrefix` for multi-root isolation) |

## Cancellation

Start async requests in a passive effect using `Browser.AbortSignal.setup`:

```lean
Hooks.useEffect (← Browser.AbortSignal.setup start) deps
```

Each invocation (including Strict Mode replays) passes a fresh native
`AbortSignal` to `start` and returns native cleanup that aborts on replacement,
unmount, or setup failure (no work runs during SSR).

**Guard every direct Lean callback with `Js.Function.unlessAborted` before
adding any JS wrapper or decorator.** Wrapping first hides the synchronous
runtime-retirement check (needed for callbacks already queued ahead of a fatal
Wasm trap). Never copy private callback metadata.

Use the two-step Promise chain (as in [InfoviewRequest.lean](../../examples/InfoviewRequest.lean))
so `onError` catches both transport rejections and exceptions thrown by `onReply`:

```lean
let handled ← Js.Promise.thenVoid pending (← Js.Function.unlessAborted signal onReply)
Js.Promise.thenVoidWithRejection handled
  (← Js.Function.unlessAborted signal ignore)
  (← Js.Function.unlessAborted signal onError)
```

Passing `onError` alongside `onReply` in a single `then` catches only input
Promise rejections (appropriate when only transport failure should trigger the
error path, such as clipboard writes). After abort, a guarded callback drops its
Lean reference and returns `undefined` (fulfilling a skipped rejection branch).
Pass the `AbortSignal` to the transport separately to request cancellation.

- **React timing:** A new view can commit before passive cleanup runs. Tag
  results with an immutable request identity and reject mismatches inside pure
  state updaters; recheck freshness after calls that can reenter React. Beware
  tracking identity via `useBrowserLayoutEffect`: Suspense can run layout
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
