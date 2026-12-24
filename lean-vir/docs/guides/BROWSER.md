# Experimental Browser, DOM, Canvas, and WebGL2

`Vir.Browser` provides experimental browser bindings outside VIR's official
[support scope](../SUPPORT.md). It requires a browser host (the Node wrapper
supplies environment-neutral `Vir.Js` and console operations only). For core
`Vir.Js` / `RuntimeM` interop, see [LEAN_VIR_LIBRARY.md](LEAN_VIR_LIBRARY.md).

## `DomM` and minimal example

DOM operations run in `DomM` (`RuntimeM` lifts automatically into `DomM`, and
`@[vir_export]` / `@[vir_startup]` accept `DomM` results directly). Import
`Vir.Browser`, open `Lean.Vir.Browser`, and `open scoped Lean.Vir.Js` for
`js#"..."` string literals:

```lean
module
public import Vir.Browser
meta import Vir.Attributes
public section

open Lean.Vir Lean.Vir.Browser
open scoped Lean.Vir.Js

@[vir_startup]
def mountCanvas : DomM Unit := do
  let doc ← Document.current
  let some canvas ← (← doc.querySelector (← js#"#plot")).as? HTMLCanvasElement | return
  let some ctx := Js.Nullable.toOption (← canvas.getContext2D) | return
  ctx.fillRect 0.0 0.0 120.0 60.0
  let onClick ← EventListener.ofLean fun event => do
    if let some _ ← Event.targetOption event then
      ctx.clearRect 0.0 0.0 120.0 60.0
  canvas.addEventListener (← js#"click") onClick
```

See [examples/SlidesCanvas.lean](../../examples/SlidesCanvas.lean) for a full
animation loop example.

## DOM receivers, casts, and events

Browser operations take explicit JS receivers (`Document.current`,
`Window.current`, and `Console.current` obtain host globals; convert Lean
strings explicitly via `js#"..."` or `← text.toJs`). Primary inheritance chains
support dot notation and coercion (e.g. `HTMLCanvasElement` → `Element` →
`DOMNode`).

- **Checked downcasts:** Narrow any `Js.ObjectRef` view with
  `x.as? View` (e.g. `target.as? Element`, `event.as? KeyboardEvent`,
  `event.as? PointerEvent`, `event.as? WheelEvent`,
  `element.as? ElementCSSInlineStyle`, `element.as? HTMLAnchorElement`), or
  narrow `Js.Any` with `Js.cast?`. For a nullable target,
  `(← event.getTarget).as? HTMLInputElement` gives `none` for null or a
  different kind of target. `Event.targetOption` and `Event.currentTargetOption`
  narrow to `Element`. `Event.inputElement?` tries the event target only when
  `currentTargetOption` gives `none`.
  Casts check the view's native brand (including cross-frame objects) and
  preserve exact JS identity.
- **Union types:** A parameter typed `A | B` in TypeScript takes an `A` or a
  `B` directly, as in `ctx.setFillStyle gradient`. Narrow a union you read back
  with `as?`, as in `(← ctx.getFillStyle).as? Js.String`. The target needs a
  native check, which `CanvasGradient`, `CanvasPattern` and `DOMNode` do not
  have. `as? Element` works. `replaceChildren` takes
  an array of nodes, of strings, or of both: `el.replaceChildren (← js#[link])`.
  To mix them, give the array its type first:
  ```lean
  let children : Js.Array NodeOrText ← js#[text, link]
  el.replaceChildren children
  ```
  Unlike in TypeScript, a `Js.Array HTMLElement` is not a `Js.Array NodeOrText`.
  A string pushed through the second type would be read back as an element.
- **Nullable numbers:** A `number | null` getter returns
  `Js.Nullable (Js Float)`. Read it with
  `← (← input.getSelectionStart).toFloat?`, which gives an `Option Float`.
- **Input selection** uses [UTF-16 code unit offsets](https://html.spec.whatwg.org/multipage/form-control-infrastructure.html#textFieldSelection).
  In `a😀bc`, `input.setSelectionRange 1 3` selects the emoji.
  For a caret at the beginning, `getSelectionStart` and `getSelectionEnd`
  both give `some 0` after conversion. A checkbox gives `none` for both
  and throws an `InvalidStateError` DOMException on selection writes.
- **Event listeners** can use a native signal. Wrap a Lean handler with
  `EventListener.ofLean` and pass the result to
  `target.addEventListener event listener (signal := signal)`. The browser
  removes the exact listener on abort. Native duplicate registration rules
  still apply. Without a signal, call `target.removeEventListener` with the
  same target, event name, listener and capture flag (default `false`).
- **Timers** take a callback and a delay in milliseconds. Keep the handle
  from `Timer.setTimeout action delay` or `Timer.setInterval action delay`
  and release it with `Timer.clearTimeout` or `Timer.clearInterval`. In a
  [React effect](REACT.md#hook-dependencies), return the release action.
  To share a cancellation signal, VIR provides `signal.delay? action ms`.
  It returns `none` if already aborted. Otherwise it returns `some timer`
  and cancels the timeout on abort. Use `Timer.clearTimeout timer` to cancel
  just that timer while keeping the signal live.
- **Observers** can share a signal with event listeners. Use
  `anchor.observeGeometry popup update signal` to follow two elements.
  With `DomM.observeResize`, retain the returned observer and
  call `disconnect` yourself. `Animation.requestAnimationFrame` passes the
  browser timestamp as `Float`. Cancel the returned handle with
  `Animation.cancelAnimationFrame`.
- **Cancellation** follows the signal's owner. For a controller you create with
  `AbortController.create`, use `getSignal` and call `abort` yourself. Dropping
  its handle or disposing VIR leaves that controller active. For
  [React effects](REACT.md#effect-cleanup), `Hooks.useEffect fun signal => do ...`
  ties the signal to React cleanup and provider disposal. Standalone mounts can
  use `Browser.AbortSignal.setup`. Combine signals with `AbortSignal.any` and
  [guard queued callbacks](REACT.md#cancellation).
- **DOM Promise helpers:** `DomM.thenValue`, `thenPromise`, `thenVoid`,
  `catchPromise`, and `onSettled` attach `DomM` continuations to native
  Promises (`DomM.domCallback` / `DomM.domAction` build raw native callbacks).
- **Parsing & URLs:** `DOMParser.create` + `parseFromString source mime`
  (both `Js.String`, e.g. `text/html` or `application/xml`) returns a native
  `Document`. `URL.createAbsolute url` and `URL.create relative base` construct
  native `URL` objects (`URL.setHash` uses browser fragment encoding).

### Native subscriptions

If a library takes a listener and returns an unsubscribe function, pass that
source to `signal.subscribe`. A `Subscribe α` is the native function
`(listener: (value: α) => void) => () => void`. The listener receives the
original JS value. For APIs with a native signal option, pass the signal directly.

```lean
import Vir.React
open Lean.Vir Lean.Vir.Browser Lean.Vir.React

def useMessages (source : Subscribe Js.String) (output : Element) : ReactM Unit := do
  Hooks.useEffect (deps := ← deps#[source, output]) fun signal =>
    signal.subscribe source fun message => output.setTextContent (.ofJs message)
```

For a method returning a disposable object, bind the receiver and adapt the
result in JavaScript. Keep the adapter stable while its source stays the same.

```js
const subscribe = listener => {
  const subscription = messages.onMessage(listener);
  return () => subscription.dispose();
};
```

The source can deliver immediately. An already aborted signal skips setup.
If a delivery closes the owner during setup, VIR stops further deliveries
and unsubscribes as soon as the source returns. The source must unwind any
partial setup if it throws, including when the listener throws. Both setup
and unsubscribe must be synchronous. Cleanup must work after the Lean
runtime retires. See [host ownership](../reference/HOST_BINDINGS.md#active-resources).

## Navigation

- `Window.getHistory` exposes `History.pushState`, `replaceState` (exact JS
  state, unused title `Js.String`, and `Js.Nullable Js.String` URL—pass native
  null to keep the current URL), `back`, `forward`, and `go`. Listen for
  `"popstate"` on `Window`, narrow via `event.as? PopStateEvent`, and read
  `getState`.
- `Location` exposes live URL parts as `Js.String` (`setHash`, `setHref`,
  `assign`, `replace`). `DOMNode.getBaseURI` reads any node's base URI. Narrow
  anchors with `element.as? HTMLAnchorElement` to read/update `href` and `hash`.

## SVG, Canvas 2D, Typed Arrays, and WebGL2

- **SVG:** Create elements with `Document.createElementNS`, narrow with
  `element.as? SVGSVGElement` or `element.as? SVGGraphicsElement`, and read
  viewBox (`SVGSVGElement.getViewBox` → `SVGAnimatedRect.getBaseVal`, stays
  live) or bounding box (`SVGGraphicsElement.getBBox`) `SVGRect` coordinates
  via `SVGRect.getX`, `getY`, `getWidth`, and `getHeight`.
- **Canvas 2D:** Acquire a nullable context with
  `HTMLCanvasElement.getContext2D` (`Js.Nullable.toOption`). Pass a string,
  gradient or pattern as a style, as in `ctx.setFillStyle gradient` or
  `ctx.setFillStyle (← js#"#2563eb")`, and any image, video or canvas as an
  image source, as in `ctx.drawImage canvas 0 0`. Drawing
  operations take positional numbers and booleans; use `drawImage`,
  `drawImageScaled`, or `drawImageRegion` for the three image overloads, and
  `setLineDash` with `Js.Array (Js Float)`.
- **Typed arrays & `ArrayBuffer`:** `Js.Float32Array.ofArray` (applies binary32
  rounding), `Js.Uint16Array`, and `Js.Uint32Array` accept Lean arrays;
  constructors like `Js.Float32Array.create` take a `Float` length. All typed
  arrays and `Js.ArrayBuffer` support bulk `ofBytes` / `toBytes` (host byte
  order; requires whole elements).
- **WebGL2:** `HTMLCanvasElement.getContextWebGL2` returns a nullable context
  (`Js.Nullable.toOption`). Constants (e.g. `WebGL2RenderingContext.TRIANGLES`)
  are `Float`. Typed arrays coerce to `Js.ArrayBufferView` for `bufferData` and
  `readPixels` (mutates destination; copy to Lean with `toBytes`). **Explicitly
  delete GPU objects** using WebGL delete calls—dropping Lean handles releases
  only VIR's JS reference.

For active-resource cleanup and disposal rules, see
[HOST_BINDINGS.md](../reference/HOST_BINDINGS.md#active-resources).
For exact generated signatures, see `Vir/Browser/Generated/*.lean` (or run
`npm run generate:binding-explorer`).
