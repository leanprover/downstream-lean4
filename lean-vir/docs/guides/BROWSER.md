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
  let some el := Js.Nullable.toOption (← doc.querySelector (← js#"#plot")) | return
  let some canvas ← el.as? HTMLCanvasElement | return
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

- **Checked downcasts:** Narrow any unwrapped `Js.ObjectRef` view with
  `x.as? View` (e.g. `target.as? Element`, `event.as? KeyboardEvent`,
  `event.as? PointerEvent`, `event.as? WheelEvent`,
  `element.as? ElementCSSInlineStyle`, `element.as? HTMLAnchorElement`), or
  narrow `Js.Any` with `Js.cast?`. For nullable event targets, unwrap with
  `Js.Nullable.toOption` first or use `Event.targetOption`,
  `Event.currentTargetOption`, or `Event.inputElement?`. Casts check the view's
  native brand (including cross-frame objects) and preserve exact JS identity.
- **Event listeners:** Wrap a Lean handler once with
  `EventListener.ofLean : (Event → DomM Unit) → RuntimeM EventListener`, then
  register and remove with `target.addEventListener event listener` and
  `target.removeEventListener event listener` (default `capture := false`; pass
  the exact receiver, event name, capture flag, and `EventListener` identity
  when removing).
- **Timers, animation & observers:** `Timer.setTimeout`, `Timer.setInterval`,
  `Timer.clearTimeout`, and `Timer.clearInterval` manage native timers;
  `Animation.requestAnimationFrame` passes the browser timestamp as `Float` and
  returns a handle cancelled via `Animation.cancelAnimationFrame` (cancellation
  consumes the handle). `DomM.observeResize` registers one element with a DOM
  callback—retain the returned observer and call `disconnect` on cleanup.
- **AbortController & AbortSignal:** `AbortController.create`, `getSignal`, and
  `abort` expose native abort primitives. Dropping a handle or disposing VIR
  does **not** abort the controller. For React effects and guarded unary-void
  Promise callbacks, use `Browser.AbortSignal.setup`, `Browser.AbortSignal.any`,
  and `Js.Function.unlessAborted` ([REACT.md](REACT.md#cancellation)).
- **DOM Promise helpers:** `DomM.thenValue`, `thenPromise`, `thenVoid`,
  `catchPromise`, and `onSettled` attach `DomM` continuations to native
  Promises (`DomM.domCallback` / `DomM.domAction` build raw native callbacks).
- **Parsing & URLs:** `DOMParser.create` + `parseFromString source mime`
  (both `Js.String`, e.g. `text/html` or `application/xml`) returns a native
  `Document`. `URL.createAbsolute url` and `URL.create relative base` construct
  native `URL` objects (`URL.setHash` uses browser fragment encoding).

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
  `HTMLCanvasElement.getContext2D` (`Js.Nullable.toOption`). Convert styles and
  image sources explicitly via `CanvasStyle.ofString`/`ofJsString`/
  `ofGradient`/`ofPattern` and `CanvasImageSource.ofCanvas`/`ofImage`. Drawing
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
