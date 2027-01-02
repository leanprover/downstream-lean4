# Experimental Browser, DOM, Canvas, and WebGL2

`Vir.Browser` provides experimental browser bindings outside VIR's official
[support scope](../SUPPORT.md). It requires a browser host (the Node wrapper
supplies environment-neutral `Vir.Js` and console operations only). For core
`Vir.Js` / `RuntimeM` interop, see [LEAN_VIR_LIBRARY.md](LEAN_VIR_LIBRARY.md).

Import [`Vir.UI`](#opt-in-ui-helpers) separately for popup dismissal and
geometry tracking.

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
  let some canvas ← (← doc.querySelector "#plot").as? HTMLCanvasElement | return
  let some ctx := Js.Nullable.toOption (← canvas.getContext2D) | return
  ctx.fillRect 0.0 0.0 120.0 60.0
  canvas.addEventListener "click" fun event => do
    if let some _ ← (← event.getTarget).as? HTMLCanvasElement then
      ctx.clearRect 0.0 0.0 120.0 60.0
```

See [examples/SlidesCanvas.lean](../../examples/SlidesCanvas.lean) for a full
animation loop example.

## Opt-in UI helpers

Add `import Vir.UI` and `open Lean.Vir` when you need dismiss-layer or paired
geometry helpers. Register a layer with `UI.addDismissLayer doc signal ...`.
For geometry tracking, replace
`anchor.observeGeometry popup update signal` with
`UI.observeGeometry anchor popup update signal`. Match dismiss reasons through
`UI.DismissReason` and remove a layer with `UI.DismissLayer.remove layer`.
The React popup hook is `UI.React.useDismiss` from `Vir.UI.React`, which imports
both `Vir.React` and `Vir.UI`.

## DOM receivers, casts, and events

Browser operations take explicit JS receivers (`Document.current`,
`Window.current`, and `Console.current` obtain host globals; convert Lean
strings explicitly via `js#"..."` or `← text.toJs`). Primary inheritance chains
support dot notation and coercion (e.g. `HTMLCanvasElement` → `Element` →
`DOMNode`).

- **Checked downcasts:** Narrow any `Js.ObjectRef` view with
  `x.as? View` (e.g. `target.as? Element`, `event.as? KeyboardEvent`,
  `event.as? PointerEvent`, `event.as? WheelEvent`,
  `element.as? ElementCSSInlineStyle`, `element.as? HTMLAnchorElement`,
  `element.as? HTMLSelectElement`, `element.as? HTMLOptionElement`), or
  narrow `Js.Any` with `Js.cast?`. For a nullable target,
  `(← event.getTarget).as? HTMLInputElement` gives `none` for null or a
  different kind of target. `Event.inputElement?` tries the event target only when
  the current target is not an element.
  Casts check the view's native brand (including cross-frame objects) and
  preserve exact JS identity.
- **Elements by tag name:** `doc.createElement "canvas"` gives an
  `HTMLCanvasElement`, as TypeScript's `HTMLElementTagNameMap` does. A tag
  without its own view gives `HTMLElement`, and an unknown tag gives `Element`.
  `querySelector`, `querySelectorAll` and `closest` type a bare tag name in the same
  way, including SVG tags. For any other selector, name the
  type: `doc.querySelector ".new-todo" (as := HTMLInputElement)` is TypeScript's
  `querySelector<HTMLInputElement>(".new-todo")`. Without a name it gives an `Element`.
  `doc.createElementNS "http://www.w3.org/2000/svg" "image"` gives an
  `SVGImageElement`, and a name without its own view gives an `SVGElement`. To name
  the namespace, use `abbrev svgNS := "http://www.w3.org/2000/svg"`. With `def`, Lean
  does not see the literal and gives an `Element`.
  All of them take a Lean `String`, or a `Js.String` that you want to reuse.
  A `Js.String` gives an `Element` unless you name the type. The type must be an element.
  Loop over the matches with `for img in ← root.querySelectorAll "img" do ...`. `for` also
  works on a `Js.Array` and on the `DOMRectList` from `getClientRects`.
  VIR checks the requested type at runtime. For example, `querySelector "a"` throws
  a `TypeError` on an SVG link. To handle either kind of link, use
  `(← root.querySelector "a" (as := Element)).as? HTMLAnchorElement`.
  A typed `querySelectorAll` checks every match before returning the list.
  Use `(as := Element)` to skip that traversal when you only need the count.
  `Js.Nullable` and `Js.NodeList` are invariant in their element type: if a tag
  has its own view (such as `"select"` or `"option"`), a bare query returns that
  specific view (`Js.Nullable HTMLSelectElement`, `Js.NodeList HTMLOptionElement`)
  and will not widen automatically to `HTMLElement`. Prefer inferred types, or pass
  `(as := HTMLElement)` when a helper expects `Js.Nullable HTMLElement` or
  `Js.NodeList HTMLElement`.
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
- **Event listeners** take a Lean function whose argument is typed by the event
  name, as TypeScript's event maps do:
  ```lean
  input.addEventListener "keydown" (signal := signal) fun ev => do
    if (← JsValue.toString (← ev.getKey)) == "Enter" then ev.preventDefault
  ```
  The browser removes the listener when the signal aborts, or after its first event with
  `(once := true)`. `(passive := true)` and `(capture := true)` work as in JavaScript.
  Pass `(passive := false)` to call `preventDefault` in a `wheel` or touch listener on
  the window or the page body. A literal name gives the
  event type that TypeScript declares, or its closest base class with a native
  check. For example, `drop` gives a `MouseEvent`, since `DragEvent` has no Lean view
  yet. A name with no such class gives an `Event`, and so does a name that is not in
  the maps, computed at runtime, or a `Js.String`.
  `click`, `auxclick` and `contextmenu` give a `MouseEvent`, since browsers do not
  all deliver a `PointerEvent`. `input`, `error` and `abort` give an `Event`,
  since some targets, such as a checkbox or a failed image, deliver a plain one.
  VIR checks the event before it calls your function. An event of another type, such as
  `new Event("click")` from a script, does not run the function, and the browser
  reports a `TypeError`.
  The function may ask for a base type instead. A function that takes an `Event`
  skips the check. Without an annotation, passing `ev` to a function on `Event`
  also makes `ev` an `Event`. Annotate it to keep the event's own type:
  ```lean
  input.addEventListener "keydown" fun (ev : KeyboardEvent) => do
    logEvent ev  -- logEvent : Event → DomM Unit
    let _ ← ev.getKey
  ```
- **Your own listener helpers:** Ask for `EventName name event`, and a listener passed to
  your helper gets the type that belongs to the name, as `K extends keyof HTMLElementEventMap`
  gives in TypeScript:
  ```lean
  def onEach {σ event : Type} (elements : Array HTMLElement) (name : σ) [EventName name event]
      (listener : event → DomM Unit) : DomM Unit := do
    for element in elements do element.addEventListener name listener

  onEach buttons "keydown" fun ev => do
    discard <| ev.getKey  -- ev : KeyboardEvent
  ```
  With `(name : String)` and no `EventName`, `ev` is only an `Event`.
- **Listener objects:** To remove a listener without a signal, create it with
  `EventListener.ofLean`. Then pass it to `addEventListenerHandle` and
  `removeEventListener` with the same target, event name and capture flag
  (default `false`). Native duplicate registration rules apply.
- **Your own events:** Create a target with `EventTarget.create`, or use an element.
  A `CustomEvent` carries a JavaScript value:
  ```lean
  let event ← CustomEvent.create js#"todo-added" (detail := title)
  discard <| target.dispatchEvent event
  ```
  Its listener receives an `Event`. Narrow it to read the value. For a listener owned
  by a component, pass its abort signal so unmounting removes the listener.
  ```lean
  target.addEventListener "todo-added" (signal := signal) fun ev => do
    let some ev ← ev.as? CustomEvent | return
    let some title ← (← ev.getDetail).as? Js.String | return
    render title
  ```
  `Event.create` makes a plain event, such as `Event.create js#"change" (bubbles := true)`.
- **Classes, dataset and markup:** `classList.toggle name (force := isDone)` adds or
  removes a class. `(← element.getDataset).get js#"itemId"` reads the `data-item-id`
  attribute, and `set` and `delete` change it.
  `list.insertAdjacentHTML .beforeend html` parses HTML, so escape any text that comes
  from a user or a server.
- **Scrolling and layout size:** `element.scrollIntoView (← js%{ block := .nearest })`
  scrolls only as far as needed. It starts the scroll and does not wait for a smooth one
  to finish. `element.focus (← js%{ preventScroll := true })` focuses without scrolling. For an `HTMLElement`,
  `getOffsetHeight` and `getOffsetWidth` give the layout size in whole CSS pixels,
  borders included. It ignores transforms, unlike `getBoundingClientRect`, and is 0
  when the element is not displayed.
- **Storage:** `(← Window.current).getLocalStorage` and `getSessionStorage` hold strings.
  `Js.JSON.stringify` and `Js.JSON.parse` convert JavaScript values:
  ```lean
  let storage ← (← Window.current).getLocalStorage
  storage.setItem js#"todos" (← Js.JSON.stringify todos)
  let some text := (← storage.getItem js#"todos").toOption | return
  ```
  `setItem` throws a `QuotaExceededError` when the storage is full, and
  `getLocalStorage` throws a `SecurityError` if the browser blocks storage.
  `Js.JSON.stringify` throws an `Error` for a value without JSON text, such as `undefined`
  or a function. `Js.JSON.stringify?` returns `undefined` there, as JavaScript does.
- **Clock:** `(← Performance.current).now` gives the milliseconds since the page
  started, for measuring durations. `Js.Date.now` gives the milliseconds since 1970, for
  time stamps.
- **Timers** take a callback and a delay in milliseconds. Keep the handle
  from `Timer.setTimeout action delay` or `Timer.setInterval action delay`
  and release it with `Timer.clearTimeout` or `Timer.clearInterval`. In a
  [React effect](REACT.md#hook-dependencies), return the release action.
  To share a cancellation signal, VIR provides `signal.delay? action ms`.
  It returns `none` if already aborted. Otherwise it returns `some timer`
  and cancels the timeout on abort. Use `Timer.clearTimeout timer` to cancel
  just that timer while keeping the signal live.
- **Observers** can share a signal with event listeners. With `import Vir.UI`,
  use `UI.observeGeometry anchor popup update signal` to follow two elements.
  With `DomM.observeResize`, retain the returned observer and
  call `disconnect` yourself. `Animation.requestAnimationFrame` passes the
  browser timestamp as `Float`. Cancel the returned handle with
  `Animation.cancelAnimationFrame`.
- **Cancellation** follows the signal's owner. For a controller you create with
  `AbortController.create`, use `getSignal` and call `abort` yourself. Dropping
  its handle or disposing VIR leaves that controller active. For
  [React effects](REACT.md#effect-cleanup), `React.Hooks.useEffect fun signal => do ...`
  ties the signal to React cleanup and provider disposal. Standalone mounts can
  use `Browser.AbortSignal.setup`. Combine signals with `AbortSignal.any` and
  [guard queued callbacks](REACT.md#cancellation).
- **Dismiss layers:** With `import Vir.UI`,
  `UI.addDismissLayer doc signal fun reason => ...` registers
  a layer on the document's shared dismiss stack (the same per-document stack
  used by `UI.React.useDismiss` and portals, so modals, panels, and popovers
  compose without duplicate document listeners or DOM attribute probing).
  Unhandled, non-repeat, non-composing `Escape` events go only to the topmost
  active layer through `onEscape` (default `fun _ => pure true`); `focusin` and
  `pointerdown` events walk from the topmost layer downward through `onOutside`
  (default `fun _ => pure false`). The walk skips layers removed by a callback
  and stops when a layer stays open or a new one opens on top. Keep `onEscape`
  and `onOutside` as decision predicates. Returning `true` removes the layer
  synchronously before invoking `onDismiss` with `UI.DismissReason.escape event`
  or `UI.DismissReason.outside event` (at most once, skipped if `signal` aborted
  or `UI.DismissLayer.remove layer` ran during the predicate). The stack ignores
  synchronous `focusin` during Escape focus restoration. Moving focus during
  outside dismissal can dismiss another layer in a separate `focusin` event.
  Call `layer.remove` or abort `signal` to unregister without invoking `onDismiss`.
  An already aborted `signal` skips registration.
- **Requests:** `fetch` takes an options object, as in JavaScript:
  ```lean
  let headers ← Headers.create
  headers.set js#"Content-Type" js#"application/json"
  let response ← fetch js#"/api/items" (← js%{
    method := .post, body := ← text.toJs, headers, credentials := .include, signal })
  let data ← response.then fun r => do
    if !(← r.getOk) then throw (.new "Request failed")
    r.json
  ```
  The URL is a `Js.String` or a `URL`. The body is a `Js.String`, `FormData`,
  `URLSearchParams`, a `Blob`, or a JavaScript buffer. Copying Lean text or
  bytes to JavaScript takes time, so `fetch` never does it for you. Write
  `← text.toJs` or `← Js.Uint8Array.ofBytes bytes`. Lean checks the names of the
  options and choices such as `.post` and `.include`, and editors complete them.
  JavaScript gets exactly the options you write. For another HTTP method, pass a
  `Js.String`, as in `method := js#"PROPFIND"`. An `Option` such as
  `signal := signal?` writes no property for `none`. The type of the object is `RequestInit`, so a function can
  take or return one, and `js%{ ...base, method := .put }` changes a copy. For an
  option that `RequestInit` lacks, declare
  `js_object MyInit extends RequestInit where duplex? : Js.String`. As in
  JavaScript, the promise resolves for any HTTP status, so check `getOk`.
  To send a form, find it with `root.querySelector "form"` and pass
  `body := ← FormData.ofForm form`, which includes its files. Create empty
  native containers with `Headers.create`, `URLSearchParams.create`, and
  `FormData.create` (matching JavaScript's zero-argument constructors) and add
  entries with `append` or `set` (or parse a query string with
  `URLSearchParams.parse`). Build a `Blob` from native JavaScript parts with
  `Blob.create (← js#[part1, part2]) (type := js#"text/csv")` (for mixed
  part types, annotate `let parts : Js.Array BlobPart ← js#[text, blob]`),
  or convert Lean data explicitly with `Blob.ofString text (type := js#"text/csv")`
  and `Blob.ofBytes bytes`. Invalid header names or values throw a `TypeError`
  synchronously in `Headers.append` and `Headers.set` (wrap dynamic header
  updates in `try`), whereas network or invalid-request errors reject the
  promise returned by `fetch`. To add more form fields, first write
  `let data ← FormData.ofForm form`. `data.append` and `data.set` take a
  `Js.String` or a `Blob`. To name the file, use
  `data.appendFile name blob filename` or `data.setFile`.
- **Responses:** read a header with `(← response.getHeaders).get js#"content-type"`,
  which is null if the header is missing. As in JavaScript, changing these headers
  throws a `TypeError`. Read the body with `text`, `json`, `blob`,
  `arrayBuffer` or `bytes`, and convert the last two with `toBytes`. As in
  JavaScript, a body can be read only once, so `clone` the response first to read
  it again:
  ```lean
  let bytes ← response.then fun r => r.arrayBuffer
  discard <| bytes.then fun buffer => do save (← buffer.toBytes)
  ```
- **Promises:** use `promise.then fun value => ...` and
  `promise.catch fun e => ...` with [ordinary Lean callbacks](LEAN_VIR_LIBRARY.md#native-promises).
  `DomM.onSettled` is `promise.then(f, g)`, where `g` does not see errors from
  `f`. Pass `(signal := signal)` to guard both callbacks with
  `AbortSignal.unlessAborted` before entering Lean; when aborted or once the
  runtime is disposed, neither callback runs and the returned promise fulfills
  with `undefined`. To [handle exceptions from either callback](REACT.md#cancellation),
  pass the returned promise and the same signal to `DomM.onRejected`.
  `DomM.domCallback` and `DomM.domAction` build raw native callbacks.
- **Parsing & URLs:** `DOMParser.create` + `parseFromString source mime`
  (both `Js.String`, e.g. `text/html` or `application/xml`) returns a native
  `Document`. `URL.createAbsolute url` and `URL.create relative base` construct
  native `URL` objects (`URL.setHash` uses browser fragment encoding).

### Optional arguments

Optional JavaScript parameters are optional in Lean too. Leave them out, or pass
them by position or name:

```lean
ctx.fill
ctx.fill .evenodd
let url ← canvas.toDataURL js#"image/jpeg" (quality := some 0.8)
worker.postMessage message (transfer := buffers)
```

They have type `Option T`. A variable of type `T` works as it is. Write `some`
before a number or a calculation, as in `some 0.8` or `some (percent / 100)`.

JavaScript receives a call that ends at the last argument you pass, so `ctx.fill`
calls `fill()`. If you skip an earlier argument, it is `undefined`, as in TypeScript:
`canvas.toDataURL (quality := some 0.8)` calls `toDataURL(undefined, 0.8)`.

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
  state, unused title `Js.String`, and an optional `Js.String` URL that defaults
  to the current one), `back`, `forward`, and `go`. A `"popstate"`
  listener on `Window` receives a `PopStateEvent`, whose `getState` reads the state.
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
  `ctx.setFillStyle js#"#2563eb"`, and any image, video or canvas as an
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
