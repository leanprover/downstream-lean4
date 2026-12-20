# Experimental Browser, DOM, Canvas, and WebGL2

`Vir.Browser` provides experimental browser bindings outside VIR's official
[support scope](../SUPPORT.md). It requires a browser host (the Node wrapper
supplies environment-neutral `Vir.Js` and console operations only). For core
`Vir.Js` / `RuntimeM` interop, see [LEAN_VIR_LIBRARY.md](LEAN_VIR_LIBRARY.md).

## DOM receivers, casts, and events

Browser operations take explicit JS receivers (`Document.current` and
`Console.current` obtain host globals; convert Lean strings explicitly via
`js#"..."` or `← text.toJs`). Primary inheritance chains support dot notation
and coercion (e.g. `HTMLCanvasElement` → `Element` → `DOMNode`).

- **Checked downcasts:** Narrow any view with `x.as? View` (e.g.
  `target.as? Element`, `event.as? KeyboardEvent`, `event.as? PointerEvent`,
  `event.as? WheelEvent`, `element.as? ElementCSSInlineStyle`,
  `element.as? HTMLAnchorElement`), or narrow `Js.Any` with `Js.cast?`. Casts
  check the view's native brand (including cross-frame objects) and preserve
  exact JS identity.
- **Event listeners:** Register and remove with `target.addEventListener event
  listener` and `target.removeEventListener event listener` (default
  `capture := false`; pass the exact receiver, event name, capture flag, and
  listener function identity when removing).
- **Timers, animation & observers:** `Animation.requestAnimationFrame` passes
  the browser timestamp as `Float` and returns a frame token.
  `DomM.observeResize` registers one element with a DOM callback—retain the
  returned observer and call `disconnect` on cleanup.
- **AbortController & AbortSignal:** `AbortController.create`, `getSignal`, and
  `abort` expose native abort primitives. Dropping a handle or disposing VIR
  does **not** abort the controller. For React effects and guarded Promise
  callbacks, use `Browser.AbortSignal.setup`, `Browser.AbortSignal.any`, and
  `Js.Function.unlessAborted` ([REACT.md](REACT.md#cancellation)).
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
  viewBox (base value stays live) or bounding box `SVGRect` coordinates via
  `SVGRect.getX`, `getY`, `getWidth`, and `getHeight`.
- **Canvas 2D:** Positional numbers and booleans; use `drawImage`,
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
