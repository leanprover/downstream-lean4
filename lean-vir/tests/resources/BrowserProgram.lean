/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

meta import Vir.Attributes
public import Vir.Browser
public import Vir.Browser.Workers
public import fixtures.FormatPretty

open Lean.Vir Lean.Vir.Browser
open scoped Lean.Vir.Js

@[vir_js "test.resources.hostLabel"]
public opaque Vir.Resources.Test.hostLabel : RuntimeM Js.String

@[vir_export]
public def Vir.Resources.Test.readHostLabel : RuntimeM Js.String :=
  Vir.Resources.Test.hostLabel

@[vir_export]
public def Vir.Resources.Test.readDocument : DomM (Document) :=
  Document.current

@[vir_export]
public def Vir.Resources.Test.prettyScore : Nat :=
  Vir.Fixtures.FormatPretty.formatPrettyScore

@[vir_export]
public def Vir.Resources.Test.leanError : RuntimeM Unit :=
  throw (.new "resource recoverable error")

private def mandelbrotShade (cx cy : Float) (maxIterations : Nat) : UInt8 := Id.run do
  let mut zx := 0.0
  let mut zy := 0.0
  let mut iterations := 0
  for _ in [:maxIterations] do
    if zx * zx + zy * zy > 4.0 then break
    let nextX := zx * zx - zy * zy + cx
    zy := 2.0 * zx * zy + cy
    zx := nextX
    iterations := iterations + 1
  return ((iterations * 255) / maxIterations).toUInt8

private def mandelbrotBytes (width height maxIterations : Nat) : ByteArray := Id.run do
  let mut pixels := ByteArray.emptyWithCapacity (width * height * 4)
  for y in [:height] do
    for x in [:width] do
      let cx := (x.toFloat / width.toFloat) * 3.2 - 2.2
      let cy := (y.toFloat / height.toFloat) * 2.2 - 1.1
      let shade := mandelbrotShade cx cy maxIterations
      pixels := pixels.push shade
      pixels := pixels.push (shade * 2)
      pixels := pixels.push (255 - shade)
      pixels := pixels.push 255
  return pixels

@[vir_export]
public def Vir.Resources.Test.mandelbrotTile : DomM Js.ArrayBuffer := do
  Js.ArrayBuffer.ofBytes (mandelbrotBytes 24 16 48)

@[vir_export]
public def Vir.Resources.Test.mandelbrotTileLarge : DomM Js.ArrayBuffer := do
  Js.ArrayBuffer.ofBytes (mandelbrotBytes 256 192 256)

/-- Starts a module worker with a prepared-program port. The worker computes the
Mandelbrot tile in Lean and transfers its pixel buffer back. -/
@[vir_export]
public def Vir.Resources.Test.startPreparedMandelbrotWorker (url : @& Js.String)
    (prepared : @& MessagePort) (jobId : Float) (hold large : Bool) : DomM Worker := do
  let worker ← Worker.createModule url
  let payload ← js%{
    "kind" := js#"prepared",
    "jobId" := ← JsValue.ofFloat jobId,
    "hold" := ← JsValue.ofBool hold,
    "large" := ← JsValue.ofBool large,
    "prepared" := prepared
  }
  let transfer : TransferList ← js#[prepared]
  Worker.postMessage worker payload (transfer := transfer)
  return worker

@[vir_export]
public def Vir.Resources.Test.releaseTile (worker : @& Worker) : DomM Unit := do
  Worker.postMessage worker (← js#"release")

@[vir_export]
public def Vir.Resources.Test.stopWorker (worker : @& Worker) : DomM Unit :=
  Worker.terminate worker

@[vir_export]
public def Vir.Resources.Test.captureMessageData (target : @& EventTarget)
    (capture : @& Js.Object) : DomM Unit := do
  target.addEventListener "message" fun (event : MessageEvent) => do
    capture.set (← js#"last") (← MessageEvent.getData event)

@[vir_export]
public def Vir.Resources.Test.closePort (port : @& MessagePort) : DomM Unit :=
  MessagePort.close port

@[vir_export]
public def Vir.Resources.Test.workerErrorMessage (event : @& Event) : DomM (Js.Nullable Js.String) := do
  let some error ← event.as? ErrorEvent | Js.Nullable.null
  return Js.Nullable.ofJs (← ErrorEvent.getMessage error)

@[vir_export]
public def Vir.Resources.Test.postDuplicateTransfer (port : @& MessagePort)
    (buffer : @& Js.ArrayBuffer) : DomM Unit := do
  let transfer : TransferList ← js#[buffer, buffer]
  MessagePort.postMessage port buffer (transfer := transfer)

@[vir_export]
public def Vir.Resources.Test.startPixelPortRoundTrip (buffer : @& Js.ArrayBuffer) :
    DomM Js.Object := do
  let channel ← MessageChannel.create
  let port1 ← MessageChannel.getPort1 channel
  let port2 ← MessageChannel.getPort2 channel
  let capture ← Js.Object.empty
  captureMessageData port2 capture
  MessagePort.start port2
  MessagePort.postMessage port1 (← js#"plain-message")
  let payload ← js%{ "pixels" := buffer }
  let transfer : TransferList ← js#[buffer]
  MessagePort.postMessage port1 payload (transfer := transfer)
  js%{
    "port1" := port1,
    "port2" := port2,
    "sourceBuffer" := buffer,
    "capture" := capture
  }

-- Startup markers remain callable exports, not an automatic creation action.
@[vir_startup]
public def Vir.Resources.Test.manualStartup : RuntimeM Unit :=
  throw (.new "startup requires an explicit call")

namespace Vir.Resources.Test

@[vir_export]
public def inspectLayout (element : @& Element) : DomM (Js.Array (Js Float)) := do
  let window ← Window.current
  let rect ← Element.getBoundingClientRect element
  Js.Array.ofFloats #[
    ← rect.getLeft, ← rect.getTop, ← rect.getRight, ← rect.getBottom,
    ← rect.getWidth, ← rect.getHeight, ← rect.getX, ← rect.getY,
    ← Window.getInnerWidth window, ← Window.getInnerHeight window,
    ← Window.getScrollX window, ← Window.getScrollY window
  ]

@[vir_export]
public def inspectDOM (parent : @& HTMLElement) (child : @& HTMLElement) :
    DomM (Js.Array Js.Any) := do
  let doc ← Document.current
  let element := parent
  let childElement := child
  let id ← JsValue.ofString "vir-priority-child"
  let className ← JsValue.ofString "vir-priority-parent"
  let selector ← JsValue.ofString ".vir-priority-parent"
  let marker ← JsValue.ofString "data-marker"
  let color ← JsValue.ofString "color"
  let tokens ← Element.getClassList element
  let style ← Window.getComputedStyle (← Window.current) element
  let removed ← (← parent.getStyle).removeProperty color
  let matched ← Element.matchesSelector element selector
  let closest ← Element.closest childElement selector
  let contains ← parent.contains child
  let clone ← Element.cloneNode element true
  let found ← Document.getElementById doc id
  let attributeNames ← element.getAttributeNames
  let hadAttribute ← Element.hasAttribute element marker
  Element.removeAttribute element marker
  HTMLElement.focus child
  let focused ← Document.getActiveElement doc
  HTMLElement.blur child
  let blurred ← Document.getActiveElement doc
  HTMLElement.setHidden parent (← HiddenState.untilFound)
  let hidden ← HTMLElement.getHidden parent
  HTMLElement.setHidden parent (← JsValue.ofBool false)
  let hostHash ← Location.getHash (← Window.getLocation (← Window.current))
  Js.Array.ofArray #[
    Js.erase (← Document.getBody doc), Js.erase (← Document.getDocumentElement doc),
    Js.erase found, Js.erase focused, Js.erase blurred,
    Js.erase (← JsValue.ofBool matched), Js.erase closest, Js.erase (← JsValue.ofBool contains), Js.erase clone,
    Js.erase (← Element.getParentElement childElement), Js.erase (← JsValue.ofBool (← DOMTokenList.contains tokens className)),
    Js.erase (← CSSStyleDeclaration.getPropertyValue style color), Js.erase removed,
    Js.erase (← JsValue.ofBool hadAttribute), Js.erase (← JsValue.ofBool (← Element.hasAttribute element marker)),
    Js.erase hidden, Js.erase (← HTMLElement.getDataset parent), Js.erase hostHash,
    Js.erase (← Js.Nullable.ofOption (← element.as? HTMLElement)), Js.erase attributeNames
  ]

@[vir_export]
public def narrowInputElement (element : Element) : DomM (Js.Nullable HTMLInputElement) := do
  match ← element.as? HTMLInputElement with
  | none => Js.Nullable.null
  | some input => pure (Js.Nullable.ofJs input)

@[vir_export]
public def replaceContent (element : @& Element) (child : @& Element) : DomM Unit :=
  do
    let text ← JsValue.ofString "VIR"
    let children : Js.Array NodeOrText ← js#[text, child]
    Element.replaceChildren element children

/-- Replaces the content with an array of nodes, then of strings, then with nothing. -/
@[vir_export]
public def replaceContentByType (element : @& Element) (nodes : @& Js.Array HTMLElement)
    (texts : @& Js.Array Js.String) : DomM (Js.Array Js.Any) := do
  element.replaceChildren nodes
  let first ← element.getTextContent
  element.replaceChildren texts
  let second ← element.getTextContent
  element.replaceChildren (← js#[])
  js#[first, second, (← element.getTextContent)]

/-- Reads typed elements by tag, and reports the error for each wrong element. -/
@[vir_export]
public def typedElements (root : @& Element) (xml : @& Document) : DomM (Js.Array Js.Any) := do
  let doc ← Document.current
  let canvas ← doc.createElement "canvas"
  canvas.setWidth 7
  let custom ← doc.createElement "vir-custom"
  let found : Js.Nullable HTMLCanvasElement ← root.querySelector "canvas"
  let svg : Js.Nullable SVGSVGElement ← root.querySelector "svg"
  let missing : Js.Nullable HTMLVideoElement ← root.querySelector "video"
  let some inner := found.toOption | throw (.new "no canvas")
  let closest : Js.Nullable HTMLElement ← inner.closest "section"
  let failure (action : DomM Unit) : DomM Js.Any := do
    try action; return (← "no error".toJs)
    catch e =>
      let .js value := e | throw e
      return value
  let link ← failure (discard <| root.querySelector "a")
  let foreign ← failure (discard <| xml.createElement "canvas")
  let untyped ← xml.createElement (← "canvas".toJs)
  js#[canvas, custom, found, svg, missing,
    closest, link, foreign, untyped]

/-- Reads typed lists, creates typed elements in a namespace and reads the clock. -/
@[vir_export]
public def typedQueries (root : @& Element) : DomM (Js.Array Js.Any) := do
  let doc ← Document.current
  let failure {α} (action : DomM α) : DomM Js.Any := do
    try discard action; return (← "no error".toJs)
    catch e => return ← e.toJs
  let images : Js.NodeList HTMLImageElement ← root.querySelectorAll "img"
  let plain : Js.NodeList Element ← root.querySelectorAll (← js#"a")
  let every : Js.NodeList HTMLCanvasElement ← doc.querySelectorAll "canvas"
  let some last := (← images.item 1).toOption | throw (.new "no image")
  let html : HTMLElement := last
  let image : SVGImageElement ← doc.createElementNS "http://www.w3.org/2000/svg" "image"
  let svgOther : SVGElement ← doc.createElementNS "http://www.w3.org/2000/svg" "vir-other"
  let paragraph : HTMLElement ← doc.createElementNS "http://www.w3.org/1999/xhtml" "p"
  let none : Element ← doc.createElementNS (← Js.Nullable.null) "plain"
  let math : Element ← doc.createElementNS "http://www.w3.org/1998/Math/MathML" (← js#"mi")
  js#[images, plain, every, html,
    ← failure (root.querySelectorAll "a"), ← failure (root.querySelectorAll "a["),
    image, svgOther, paragraph, none, math,
    ← failure (doc.createElementNS "http://www.w3.org/2000/svg" "a b"),
    (← JsValue.ofFloat (← (← Performance.current).now))]

/-- Loops over JavaScript lists, for comparison with `for...of`. -/
@[vir_export]
public def loopLists (root : @& Element) (live : Js.NodeList DOMNode) (values : Js.Array Js.Any) :
    DomM (Js.Array Js.Any) := do
  let seen : Js.Array Js.Any ← Js.Array.empty
  for image in ← root.querySelectorAll "img" do
    if ← image.hasAttribute (← js#"skip") then continue
    discard <| seen.push image
  for node in live do
    discard <| seen.push node
    if (← live.length) < 6 then
      discard <| root.appendChild (← (← Document.current).createElement "i")
  for value in values do
    if ← Js.strictEqual value root then break
    discard <| seen.push value
    if (← values.length) < 6 then discard <| values.push value
  -- No `break` here, so this loop reaches the entries it adds.
  for value in values do
    discard <| seen.push value
    if (← values.length) < 8 then discard <| values.push value
  for rect in ← root.getClientRects do
    discard <| seen.push (← JsValue.ofFloat (← rect.getWidth))
  return seen

/-- Removes nodes from a live list during the loop, which skips every other node. -/
@[vir_export]
public def drainList (root : @& Element) (live : Js.NodeList DOMNode) : DomM (Js.Array DOMNode) := do
  let seen : Js.Array DOMNode ← Js.Array.empty
  for node in live do
    discard <| seen.push node
    discard <| root.removeChild node
  return seen

/-- Gives the caught JavaScript error, or null. -/
def thrownBy (action : DomM Unit) : DomM Js.Any := do
  try action catch e => return ← e.toJs
  return (← (Js.Nullable.null : RuntimeM (Js.Nullable Js.Any)))

/-- Check explicit views on a single element and on every member of a list. -/
@[vir_export]
public def appSelectors (root : Element) : DomM Js.Object := do
  js%{
    "field" := ← root.querySelector ".field" (as := HTMLInputElement),
    "noField" := ← root.querySelector (← js#".none") (as := HTMLInputElement),
    "items" := ← root.querySelectorAll "[data-item-id]" (as := HTMLElement),
    "wrongField" := ← thrownBy (do discard <| root.querySelector ".field" (as := HTMLAnchorElement)),
    "wrongList" := ← thrownBy (do discard <| root.querySelectorAll ".mixed *" (as := HTMLInputElement)),
    "nativeField" := ← root.querySelector (← js#".field") (as := HTMLInputElement),
    "plainItems" := ← root.querySelectorAll "p" (as := Element)
  }

@[vir_export]
public def appMarkup (root : Element) : DomM Js.Object := do
  root.insertAdjacentHTML .afterbegin (← js#"<i>first</i>")
  root.insertAdjacentHTML .beforeend (← js#"<i>last</i>")
  let some item := (← root.querySelector "p").toOption | throw (.new "missing test paragraph")
  let classes ← item.getClassList
  let opened ← classes.toggle (← js#"open")
  let forcedOn ← classes.toggle (← js#"open") (force := true)
  let forcedOff ← classes.toggle (← js#"open") (force := false)
  let stillOff ← classes.toggle (← js#"done") (force := false)
  let dataset ← item.getDataset
  let itemId ← dataset.get (← js#"itemId")
  let inherited ← dataset.get (← js#"toString")
  dataset.set (← js#"toString") (← js#"own")
  let ownEntry ← dataset.get (← js#"toString")
  dataset.delete (← js#"toString")
  dataset.set (← js#"itemId") (← js#"8")
  dataset.set (← js#"newName") (← js#"x")
  dataset.delete (← js#"old")
  js%{
    "opened" := ← JsValue.ofBool opened,
    "forcedOn" := ← JsValue.ofBool forcedOn,
    "forcedOff" := ← JsValue.ofBool forcedOff,
    "stillOff" := ← JsValue.ofBool stillOff,
    "itemId" := itemId,
    "inherited" := inherited,
    "ownEntry" := ownEntry,
    "badEntry" := ← thrownBy (do dataset.set (← js#"item-id") (← js#"invalid"))
  }

@[vir_export]
public def appStorage (key : Js.String) : DomM Js.Object := do
  let storage ← (← Window.current).getLocalStorage
  let emptyItem ← storage.getItem key
  storage.setItem key (← Js.JSON.stringify (← js%{"at" := js#"é", "list" := ← js#[key]}))
  let savedItem ← storage.getItem key
  storage.removeItem key
  let session ← (← Window.current).getSessionStorage
  session.clear
  session.setItem key key
  js%{
    "emptyItem" := emptyItem,
    "savedItem" := savedItem,
    "removedItem" := ← storage.getItem key,
    "sessionLength" := ← JsValue.ofFloat (← session.getLength),
    "firstKey" := ← session.key 0,
    "secondKey" := ← session.key 1,
    "clock" := ← JsValue.ofFloat (← Js.Date.now)
  }

@[vir_export]
public def appJson (cycle noText : Js.Any) : DomM Js.Object := do
  let missing ← (Js.UndefinedOr.undefined : RuntimeM (Js.UndefinedOr Js.Any))
  js%{
    "undefinedJson" := ← thrownBy (do discard <| Js.JSON.stringify missing),
    "noJson" := ← thrownBy (do discard <| Js.JSON.stringify noText),
    "cyclic" := ← thrownBy (do discard <| Js.JSON.stringify cycle),
    "exactNoJson" := ← Js.JSON.stringify? noText,
    "exactCyclic" := ← thrownBy (do discard <| Js.JSON.stringify? cycle)
  }

/-- Dispatches its own events, and reports what the listeners got. -/
@[vir_export]
public def customEvents (element : HTMLElement) (detail : Js.Any)
    (report : @& Js.Function1 Js.Any Unit) : DomM Unit := do
  let target ← EventTarget.create
  target.addEventListener "todo-added" fun ev => do
    let some ev ← ev.as? CustomEvent | return
    report.callVoid (← ev.getDetail)
    ev.preventDefault
  let send (event : Event) : DomM Unit := do
    report.callVoid (← JsValue.ofBool (← target.dispatchEvent event))
  send (← CustomEvent.create (← js#"todo-added") (detail := detail))
  send (← CustomEvent.create (← js#"todo-added") (cancelable := true))
  -- A plain event does not pass the cast.
  send (← Event.create (← js#"todo-added"))
  discard <| element.dispatchEvent (← Event.create (← js#"vir-plain") (bubbles := true))
  let event ← CustomEvent.create (← js#"vir-custom") (bubbles := true) (composed := true)
  discard <| element.dispatchEvent event
  report.callVoid event

/-- Listens with each option. -/
@[vir_export]
public def listenOptions (target : @& EventTarget) (signal : AbortSignal)
    (listener : @& EventListener) (report : @& Js.Function1 Js.Any Unit) : DomM Unit := do
  target.addEventListener "keydown" (once := true) fun ev => do
    Js.Function.callVoid report (← ev.getKey)
  target.addEventListener "wheel" (passive := true) fun ev => ev.preventDefault
  target.addEventListener "wheel" (passive := false) (capture := true) (signal := signal) fun ev => ev.preventDefault
  target.addEventListener "keyup" (once := true) (signal := signal) fun ev => do
    Js.Function.callVoid report (← ev.getKey)
  target.addEventListenerHandle "click" listener
  target.addEventListenerHandle "click" listener (once := true) (passive := true)

/-- Reports each typed event, then the plain event that a base type accepts. -/
@[vir_export]
public def listenTyped (target : @& EventTarget) (signal : AbortSignal)
    (report : @& Js.Function1 Js.Any Unit) : DomM Unit := do
  target.addEventListener "keydown" (signal := signal) fun ev => do
    Js.Function.callVoid report (← ev.getKey)
  target.addEventListener "click" (signal := signal) fun ev => do
    Js.Function.callVoid report (← JsValue.ofFloat (← ev.getClientX))
  target.addEventListener "pointerdown" (signal := signal) fun (ev : Event) => do
    Js.Function.callVoid report ev

@[vir_export]
public def addPriorityListeners (listener : @& EventListener) : DomM Unit := do
  let event ← JsValue.ofString "vir-priority"
  (← Window.current).addEventListenerHandle event listener
  (← Document.current).addEventListenerHandle event listener

@[vir_export]
public def removePriorityListeners (listener : @& EventListener) : DomM Unit := do
  let event ← JsValue.ofString "vir-priority"
  (← Window.current).removeEventListener event listener
  (← Document.current).removeEventListener event listener

@[vir_export]
public def observePrioritySize (element : @& Element) (notify : @& ResizeObserverCallback) :
    DomM (ResizeObserver) := do
  DomM.observeResize element fun entries observer =>
    Js.Function.call2Void notify entries observer

@[vir_export]
public def disconnectPrioritySize (observer : @& ResizeObserver) : DomM Unit :=
  ResizeObserver.disconnect observer

@[vir_export]
public def unobservePrioritySize (observer : ResizeObserver) (element : Element) : DomM Unit :=
  observer.unobserve element

@[vir_export]
public def inspectResizeEntry (entry : ResizeObserverEntry) : DomM (Js.Array Js.Any) := do
  let rect ← entry.getContentRect
  Js.Array.ofArray #[Js.erase (← entry.getTarget), Js.erase (← JsValue.ofFloat (← rect.getWidth))]

@[vir_export]
public def addCapture (target : EventTarget) (event : Js.String) (listener : EventListener) : DomM Unit :=
  target.addEventListenerHandle event listener true

@[vir_export]
public def removeCapture (target : EventTarget) (event : Js.String) (listener : EventListener) : DomM Unit :=
  target.removeEventListener event listener true

@[vir_export]
public def appendNominalChild (parent : Element) (child : HTMLDivElement) : DomM HTMLDivElement := do
  let appended : HTMLDivElement ← parent.appendChild child
  pure appended

@[vir_export]
public def moveNominalChild (parent : Element) (child : HTMLDivElement) (before : DOMNode) :
    DomM HTMLDivElement := do
  let removed : HTMLDivElement ← parent.removeChild child
  parent.insertBefore removed (Js.Nullable.ofJs before)

@[vir_export]
public def sameNode (left : HTMLElement) (right : DOMNode) : RuntimeM Bool :=
  Js.strictEqual left right

@[vir_export]
public def inspectNominalEvents (mouse focus : Event) : DomM (Js.Array Js.Any) := do
  let some mouse ← mouse.as? MouseEvent
    | Js.Array.empty
  let some focus ← focus.as? FocusEvent
    | Js.Array.empty
  Js.Array.ofArray #[
    Js.erase (← mouse.getRelatedTarget), Js.erase (← focus.getRelatedTarget),
    Js.erase (← JsValue.ofFloat (← mouse.getDetail)), Js.erase (← JsValue.ofFloat (← focus.getDetail)),
    Js.erase (← JsValue.ofFloat (← mouse.getClientX)), Js.erase (← JsValue.ofFloat (← mouse.getClientY))
  ]

@[vir_export]
public def inspectNominalGeometry (element : HTMLElement) (details : Element) :
    DomM (Js.Array Js.Any) := do
  let some details ← details.as? HTMLDetailsElement
    | Js.Array.empty
  let openBefore ← details.getOpen
  details.setOpen true
  element.setTabIndex 3
  let rects ← element.getClientRects
  let metrics ← Js.Array.ofFloats #[
    ← element.getTabIndex, ← element.getClientLeft, ← element.getClientTop,
    ← element.getScrollLeft, ← element.getScrollTop, ← rects.getLength
  ]
  Js.Array.ofArray #[
    Js.erase (← JsValue.ofBool openBefore), Js.erase (← JsValue.ofBool (← details.getOpen)),
    Js.erase (← JsValue.ofBool (← element.isConnected)), Js.erase (← element.getOffsetParent),
    Js.erase metrics, Js.erase (← rects.item 0)
  ]

@[vir_export]
public def parseMarkup (source mimeType : Js.String) : DomM Document := do
  let parser ← DOMParser.create
  parser.parseFromString source mimeType

@[vir_export]
public def inspectMarkup (doc : Document) (element : Element) (absolute hash : Js.String) :
    DomM (Js.Array Js.String) := do
  let url ← URL.createAbsolute absolute
  url.setHash hash
  let location ← (← Window.current).getLocation
  Js.Array.ofArray #[← doc.getBaseURI, ← element.getTagName, ← element.getOuterHTML,
    ← location.getHref, ← url.getHref]

@[vir_export]
public def logBrowserError (console : Console) (message : Js.String) : RuntimeM Unit :=
  console.error message

@[vir_export]
public def domPromisePipeline (element : Element) (value : Js.String) (reason : Js.Any) :
    DomM (Js.Promise Js.Undefined) := do
  let rejected : Js.Promise Js.String ← Js.Promise.reject reason
  let recovered ← rejected.catch fun error => do
    if ← Js.strictEqual (← error.toJs) reason then return value
    throw error
  let tag ← recovered.then fun text => do
    element.setAttribute (← js#"data-value") text
    element.getTagName
  let tag ← tag.then fun name => Js.Promise.resolve name
  tag.then fun name => do element.setAttribute (← js#"data-tag") name

/-- Each kind of `then` and `catch` callback, for comparison with JavaScript. -/
@[vir_export]
public def promiseCallbacks (text : Js.String) (reason : Js.Any)
    (seen : Js.Array Js.String) : DomM (Js.Array Js.Any) := do
  let promise ← Js.Promise.resolve text
  let rejected : Js.Promise Js.String ← Js.Promise.reject reason
  let optional : Js.Nullable (Js.Promise Js.String) := Js.Nullable.ofJs promise
  let absent : Js.Nullable (Js.Promise Js.String) ← Js.Nullable.ofOption none
  let record (label : String) : DomM Unit := do discard <| seen.push (← label.toJs)
  let entry {α} (promise : Js.Promise α) : Js.Any := promise
  Js.Array.ofArray #[
    -- A value, a promise, a chained promise, an optional promise and nothing.
    entry (← promise.then fun s => s.toUpperCase),
    entry (← promise.then fun _ => Js.Promise.resolve text),
    entry (← promise.then fun _ => do
      let inner ← Js.Promise.resolve text
      inner.then fun s => s.concat s),
    entry (← promise.then fun _ => return optional),
    entry (← promise.then fun _ => return absent),
    entry (← promise.then fun _ => record "nothing"),
    -- A rejection skips `then`. `catch` sees the same value and can rethrow it.
    entry (← rejected.then fun _ => record "not reached"),
    entry (← rejected.catch fun e => do record (← e.message); throw e),
    entry (← rejected.catch fun _ => return text),
    entry (← rejected.catch fun _ => Js.Promise.resolve text),
    -- A fulfilled promise skips `catch`. A thrown error rejects.
    entry (← promise.catch fun _ => do record "not reached"; return text),
    entry (← promise.then fun _ => do throw (.new "from then"); return text),
    entry (← (← promise.then fun _ => do throw (.new "caught"); return text).catch fun e => do
      (← e.message).toJs),
    -- `catch` returns nothing for a promise of nothing.
    entry (← (← promise.then fun _ => do throw (.new "logged"); return ()).catch fun e => do
      record (← e.message))
  ]

@[vir_export]
public def inspectURL (relative base : @& Js.String) : DomM (Js.Array Js.String) := do
  let url ← URL.create relative base
  Js.Array.ofArray #[← URL.getHref url, ← URL.getPathname url, ← URL.getSearch url, ← URL.getHash url]

def reply (request : DomM (Js.Promise Response)) : DomM (Js.Promise Js.Any) := do
  (← request).then fun response => do
    if !(← response.getOk) then throw (.new s!"HTTP {(← response.getStatus).toUInt32}")
    response.json

/-- Requests with each kind of URL, headers, body and option, for comparison with JavaScript. -/
@[vir_export]
public def fetchRequests (address : Js.String) (url : URL) (form : HTMLFormElement)
    (headers : Headers) (buffer : Js.ArrayBuffer) (view : Js.Uint8Array) (signal slow : AbortSignal) :
    DomM (Js.Array (Js.Promise Js.Any)) := do
  let jsonHeaders ← Headers.create
  jsonHeaders.append (← js#"Content-Type") (← js#"application/json")
  jsonHeaders.append (← js#"X-A") (← js#"1")
  jsonHeaders.append (← js#"X-A") (← js#"2")
  let pairHeaders ← Headers.create
  pairHeaders.append (← js#"X-A") (← js#"1")
  pairHeaders.append (← js#"X-A") (← js#"2")
  let params ← URLSearchParams.create
  params.append (← js#"q") (← js#"a b&c")
  params.append (← js#"q") (← js#"é")
  let listHeaders ← Headers.create
  listHeaders.append (← js#"X-A") (← js#"list")
  let data ← FormData.create
  data.append (← js#"k") (← js#"v")
  let files ← FormData.create
  let csv ← Blob.ofString "a,b" (type := ← js#"text/csv")
  files.append (← js#"k") (← js#"old")
  files.set (← js#"k") csv
  files.append (← js#"k") csv
  files.appendFile (← js#"k") csv (← js#"é.csv")
  files.append (← js#"other") (← js#"old")
  files.setFile (← js#"other") csv (← js#"b.csv")
  let empty : Option AbortSignal := none
  js#[
    ← reply <| fetch address,
    ← reply <| fetch address (method := .get) (integrity := ← js#""),
    ← reply <| fetch address (method := .delete) (signal := empty),
    ← reply <| fetch url (method := .post) (body := ← js#"{\"é\":1}")
      (headers := jsonHeaders) (signal := signal),
    ← reply <| fetch url (method := .post) (body := ← FormData.ofForm form),
    ← reply <| fetch url (method := .post) (body := data) (headers := headers),
    ← reply <| fetch url (method := .put) (body := params) (headers := pairHeaders),
    ← reply <| fetch url (method := .post) (body := ← Blob.ofString "é" (type := ← js#"text/csv")),
    ← reply <| fetch url (method := .post) (body := ← Blob.ofBytes ⟨#[1, 200]⟩),
    ← reply <| fetch url (method := .post) (body := ← Js.Uint8Array.ofBytes ⟨#[0, 255, 10]⟩),
    ← reply <| fetch url (method := .post) (body := address),
    ← reply <| fetch url (method := .post) (body := buffer),
    ← reply <| fetch url (method := .post) (body := view)
      (headers := listHeaders),
    ← reply <| fetch url (credentials := .omit) (cache := .noStore) (priority := .low),
    ← reply <| fetch url (credentials := .include) (mode := .sameOrigin) (cache := .reload)
      (redirect := .error) (keepalive := true) (priority := .high) (integrity := ← js#"sha256-AAAA"),
    ← reply <| fetch url (method := .post) (body := files),
    ← reply <| fetch url (referrer := ← js#""),
    ← reply <| fetch url (referrer := ← address.concat (← js#"/from")) (referrerPolicy := .unsafeUrl),
    ← reply <| fetch url (referrerPolicy := .noReferrer),
    -- Failures: a body on GET, an invalid method via fetchWithInit, an HTTP error and an abort.
    ← reply <| fetch url (body := ← js#"x"),
    ← reply <| Fetch.fetchWithInit url (← js%{"method" := js#"not valid"}),
    ← reply <| fetch (← address.concat (← js#"/missing")),
    ← reply <| fetch (← address.concat (← js#"/slow")) (signal := slow)
  ]

@[vir_export]
public def requestObjects (blob : Blob) : DomM (Js.Array Js.Any) := do
  let headers ← Headers.create
  headers.append (← js#"X-A") (← js#"1")
  headers.append (← js#"x-a") (← js#"2")
  headers.set (← js#"X-B") (← js#"b")
  headers.append (← js#"X-B") (← js#"c")
  headers.delete (← js#"X-C")
  let emptyParams ← URLSearchParams.create
  let params ← URLSearchParams.parse (← js#"?b=2&a=1&a=3")
  params.append (← js#"c") (← js#"é ")
  params.sort
  let data ← FormData.create
  data.set (← js#"k") (← js#"v")
  let nativeBlobParts : Js.Array BlobPart ← js#[js#"!", blob]
  let nativeBlob ← Blob.create nativeBlobParts
  let failed ← try
    headers.append (← js#"not valid") (← js#"1")
    pure false
  catch _ => pure true
  js#[(← headers.get (← js#"X-A")), (← headers.get (← js#"X-B")),
    (← headers.get (← js#"X-C")), (← JsValue.ofBool (← headers.has (← js#"x-b"))),
    (← params.toString), (← params.getAll (← js#"a")),
    (← params.get (← js#"none")), (← JsValue.ofFloat (← params.getSize)),
    (← JsValue.ofBool (← data.has (← js#"k"))), (← blob.getType),
    (← JsValue.ofFloat (← blob.getSize)), (← blob.text), (← JsValue.ofBool failed),
    (← JsValue.ofFloat (← emptyParams.getSize)), (← nativeBlob.getType),
    (← nativeBlob.text)]

/-- Reads one response in every way, for comparison with JavaScript. -/
@[vir_export]
public def readResponse (response : Response) : DomM (Js.Array Js.Any) := do
  let size (bytes : ByteArray) : RuntimeM Js.String := s!"{bytes.size} {bytes.toList}".toJs
  let copy ← response.clone
  let used ← response.clone
  discard <| used.text
  let failed ← try discard <| used.clone; pure "done" catch e => e.message
  let fixed ← try (← response.getHeaders).set (← js#"x-a") (← js#"1"); pure "done" catch e => e.message
  js#[(← (← response.getHeaders).get (← js#"x-reply")),
    (← (← response.getHeaders).get (← js#"x-none")),
    (← response.getUrl), (← JsValue.ofBool (← response.getRedirected)),
    (← response.getStatusText), (← response.getType),
    (← (← (← response.clone).arrayBuffer).then fun b => do size (← b.toBytes)),
    (← (← (← response.clone).bytes).then fun b => do size (← b.toBytes)),
    (← (← (← response.clone).blob).then fun b => b.getType),
    (← (← response.text).then fun _ => copy.text), (← failed.toJs),
    Js.erase (← fixed.toJs)]

@[vir_export]
public def fetchPriority (url : @& Js.String) (init : Js.Object) :
    DomM (Js.Promise (Response)) :=
  Fetch.fetchWithInit url init

@[vir_export]
public def inspectResponse (response : @& Response) : DomM (Js.Array Js.Any) := do
  Js.Array.ofArray #[Js.erase (← JsValue.ofBool (← Response.getOk response)), Js.erase (← JsValue.ofFloat (← Response.getStatus response))]

@[vir_export]
public def textResponse (response : @& Response) : DomM (Js.Promise Js.String) :=
  Response.text response

@[vir_export]
public def jsonResponse (response : @& Response) : DomM (Js.Promise Js.Any) :=
  Response.json response

@[vir_export]
public def numericBuffers (bytes : @& ByteArray) : RuntimeM (Js.Array Js.Any) := do
  let floats ← Js.Float32Array.ofArray #[1 / 3, -0.0, -2.5]
  let allocated ← Js.Float32Array.create 3
  let u16 ← Js.Uint16Array.ofArray #[0, 65535]
  let u32 ← Js.Uint32Array.ofArray #[0, 4294967295]
  let data ← Js.Uint8Array.ofBytes bytes
  let clamped ← Js.Uint8ClampedArray.ofBytes (← Js.Uint8Array.toBytes data)
  let buffer ← Js.ArrayBuffer.ofBytes (← Js.Uint8ClampedArray.toBytes clamped)
  let restored ← Js.Uint8Array.ofBytes (← Js.ArrayBuffer.toBytes buffer)
  let copiedFloats ← Js.Float32Array.ofArray (← Js.Float32Array.toArray floats)
  let copiedU16 ← Js.Uint16Array.ofArray (← Js.Uint16Array.toArray u16)
  let copiedU32 ← Js.Uint32Array.ofArray (← Js.Uint32Array.toArray u32)
  Js.Array.ofArray #[
    copiedFloats, copiedU16, copiedU32,
    data, clamped, buffer, restored, allocated
  ]

@[vir_export]
public def bufferViewBytes (value : @& Js.Uint16Array) : RuntimeM ByteArray :=
  Js.Uint16Array.toBytes value

@[vir_export]
public def inspectDrawingEvents (pointer wheel : @& Event) : DomM (Js.Array Js.Any) := do
  let some pointer ← pointer.as? PointerEvent
    | return ← Js.Array.empty
  let some wheel ← wheel.as? WheelEvent
    | return ← Js.Array.empty
  Js.Array.ofArray #[
    Js.erase (← JsValue.ofFloat (← pointer.getClientX)), Js.erase (← JsValue.ofFloat (← pointer.getClientY)),
    Js.erase (← JsValue.ofFloat (← PointerEvent.getButtons pointer)), Js.erase (← JsValue.ofFloat (← PointerEvent.getPointerId pointer)),
    Js.erase (← JsValue.ofFloat (← WheelEvent.getDeltaX wheel)), Js.erase (← JsValue.ofFloat (← WheelEvent.getDeltaY wheel)),
    Js.erase (← JsValue.ofBool (← WheelEvent.getCtrlKey wheel)), Js.erase (← JsValue.ofFloat (← Window.getDevicePixelRatio (← Window.current)))
  ]

@[vir_export]
public def canvasDrawing (canvas : @& HTMLCanvasElement) : DomM (Js.Array Js.Any) := do
  let some ctx := Js.Nullable.toOption (← HTMLCanvasElement.getContext2D canvas)
    | return ← Js.Array.empty
  let zero : Float := 0
  let one : Float := 1
  let two : Float := 2
  let red ← JsValue.ofString "#ff0000"
  let green ← JsValue.ofString "#00ff00"
  let gradient ← CanvasRenderingContext2D.createLinearGradient ctx zero zero one zero
  CanvasGradient.addColorStop gradient zero red
  CanvasGradient.addColorStop gradient one red
  CanvasRenderingContext2D.save ctx
  CanvasRenderingContext2D.setTransform ctx 1 0 0 1 1 0
  CanvasRenderingContext2D.scale ctx two one
  let path ← Path2D.create
  Path2D.rect path zero zero one one
  CanvasRenderingContext2D.clipPath ctx path .nonzero
  CanvasRenderingContext2D.setFillStyle ctx gradient
  CanvasRenderingContext2D.fillRect ctx zero zero two one
  CanvasRenderingContext2D.restore ctx
  let radial ← CanvasRenderingContext2D.createRadialGradient ctx 0 0 0 0 0 1
  CanvasGradient.addColorStop radial zero green
  CanvasGradient.addColorStop radial one green
  CanvasRenderingContext2D.setFillStyle ctx radial
  CanvasRenderingContext2D.beginPath ctx
  CanvasRenderingContext2D.roundRect ctx 0 0 1 1 zero
  CanvasRenderingContext2D.fill ctx
  let image ← CanvasRenderingContext2D.createImageData ctx one one
  CanvasRenderingContext2D.putImageData ctx image two one
  let pixels ← Js.Uint8ClampedArray.ofBytes (ByteArray.mk #[0, 0, 255, 255])
  let blueImage ← ImageData.create pixels one one
  CanvasRenderingContext2D.putImageData ctx blueImage zero one
  CanvasRenderingContext2D.drawImageRegion ctx canvas
    0 1 1 1 1 1 1 1
  let bytes ← CanvasRenderingContext2D.getImageData ctx zero zero (← HTMLCanvasElement.getWidth canvas) two
  let bytes ← ImageData.getRGBA8Data bytes
  let sourceCopy ← CanvasRenderingContext2D.getImageData ctx zero one one one
  let sourcePixels ← ImageData.getRGBA8Data sourceCopy
  let encoded ← HTMLCanvasElement.toDataURL canvas
  CanvasRenderingContext2D.beginPath ctx
  CanvasRenderingContext2D.moveTo ctx 0 0
  CanvasRenderingContext2D.bezierCurveTo ctx 0 0 2 0 2 0
  CanvasRenderingContext2D.lineTo ctx 2 2
  CanvasRenderingContext2D.lineTo ctx 0 2
  CanvasRenderingContext2D.closePath ctx
  CanvasRenderingContext2D.setFillStyle ctx (← "#ff0000".toJs)
  CanvasRenderingContext2D.fill ctx
  CanvasRenderingContext2D.beginPath ctx
  CanvasRenderingContext2D.ellipse ctx 1.5 0.5 0.45 0.45 0 0 7 false
  CanvasRenderingContext2D.setFillStyle ctx (← "#ffffff".toJs)
  CanvasRenderingContext2D.fill ctx
  let curves ← ImageData.getRGBA8Data (← CanvasRenderingContext2D.getImageData ctx 0 0 2 1)
  Js.Array.ofArray #[Js.erase bytes, Js.erase sourcePixels, Js.erase encoded, Js.erase curves]

/-- Calls functions with and without their optional arguments. -/
@[vir_export]
public def optionalArguments (ctx : @& CanvasRenderingContext2D) (canvas : @& HTMLCanvasElement)
    (plain custom : @& AbortController) (port : @& MessagePort) (buffer : @& Js.ArrayBuffer)
    (rule : Bool) : DomM Unit := do
  ctx.fill
  ctx.fill .evenodd
  ctx.fill (fillRule := if rule then .nonzero else none)
  let jpeg ← js#"image/jpeg"
  discard canvas.toDataURL
  discard <| canvas.toDataURL jpeg
  discard <| canvas.toDataURL jpeg (some 0.5)
  discard <| canvas.toDataURL (quality := some 0.5)
  plain.abort
  custom.abort (reason := jpeg)
  port.postMessage jpeg
  let transfer : TransferList ← js#[buffer]
  port.postMessage buffer (transfer := transfer)

/-- As `optionalArguments`, for the path, text, history, style and query functions. -/
@[vir_export]
public def moreOptionalArguments (ctx : @& CanvasRenderingContext2D) (path : @& Path2D)
    (history : @& History) (style : @& CSSStyleDeclaration) (params : @& URLSearchParams)
    (tokens : @& DOMTokenList) (input : @& HTMLInputElement) (window : @& Window)
    (element : @& Element) : DomM Unit := do
  ctx.arc 1 1 1 0 3
  ctx.arc 1 1 1 0 3 true
  ctx.ellipse 1 1 1 1 0 0 3
  ctx.ellipse 1 1 1 1 0 0 3 true
  ctx.roundRect 0 0 2 2
  ctx.roundRect 0 0 2 2 (some 0.5)
  ctx.clip
  ctx.clip .evenodd
  ctx.fillPath path
  ctx.fillPath path .evenodd
  ctx.clipPath path
  ctx.clipPath path .nonzero
  let a ← js#"a"
  ctx.strokeText a 0 1
  ctx.strokeText a 0 1 (maxWidth := some 9)
  let state := a
  history.pushState state a
  history.pushState state a (← js#"#pushed")
  history.replaceState state a
  history.replaceState state a (← js#"#replaced")
  history.go
  history.go (some (-1))
  let color ← js#"color"
  style.setProperty color (.ofJs (← js#"red"))
  style.setProperty color (.ofJs (← js#"blue")) (priority := ← js#"important")
  discard <| params.has a
  discard <| params.has a (← js#"2")
  params.delete a (← js#"2")
  params.delete a
  discard <| tokens.toggle a
  discard <| tokens.toggle a (force := true)
  discard <| tokens.toggle a (force := false)
  input.setSelectionRange 1 2
  input.setSelectionRange 1 2 (direction := ← js#"backward")
  discard <| window.getComputedStyle element
  discard <| window.getComputedStyle element (← js#"::before")

/-- Scrolls an element into view in each way that a program can ask for. -/
@[vir_export]
public def scrollBindings (step : Float) (element : @& HTMLElement) : DomM Unit := do
  if step == 0 then element.scrollIntoView
  else if step == 1 then element.scrollIntoView (block := .nearest)
  else if step == 2 then element.scrollIntoView (block := .end) (inline := .center) (behavior := .instant)

@[vir_export]
public def offsetHeight (element : @& HTMLElement) : DomM Float := element.getOffsetHeight

@[vir_export]
public def offsetWidth (element : @& HTMLElement) : DomM Float := element.getOffsetWidth

/-- Narrows elements to `HTMLSelectElement` and `HTMLOptionElement`, reads
option values/labels, and updates the selected value. -/
@[vir_export]
public def selectAndOptionBindings (selectEl optionEl inputEl : @& Element) :
    DomM (Js.Array Js.Any) := do
  let some select ← selectEl.as? HTMLSelectElement | return ← Js.Array.empty
  let selectNotInput := (← inputEl.as? HTMLSelectElement).isNone
  let selectNotOption := (← optionEl.as? HTMLSelectElement).isNone
  let some option ← optionEl.as? HTMLOptionElement | return ← Js.Array.empty
  let optionNotSelect := (← selectEl.as? HTMLOptionElement).isNone
  let optionNotInput := (← inputEl.as? HTMLOptionElement).isNone
  let before ← select.getValue
  select.setValue (← js#"tree")
  let after ← select.getValue
  let optValue ← option.getValue
  let optLabel ← option.getLabel
  let optionValues ← Js.Array.empty
  let optionLabels ← Js.Array.empty
  for opt in ← select.querySelectorAll "option" do
    discard <| optionValues.push (← opt.getValue)
    discard <| optionLabels.push (← opt.getLabel)
  js#[before, after, optValue, optLabel, optionValues, optionLabels,
    (← JsValue.ofBool selectNotInput), (← JsValue.ofBool selectNotOption),
    (← JsValue.ofBool optionNotSelect), (← JsValue.ofBool optionNotInput)]

/-- Narrows a union back to an arm, for a string, a gradient, a boolean and a literal. -/
@[vir_export]
public def unionNarrowing (canvas : @& HTMLCanvasElement) : DomM (Js.Array Js.Any) := do
  let some ctx := Js.Nullable.toOption (← canvas.getContext2D) | return ← Js.Array.empty
  let gradient ← ctx.createLinearGradient 0 0 1 0
  ctx.setFillStyle gradient
  let same ← ctx.getFillStyle
  let gradientText ← same.as? Js.String
  ctx.setFillStyle (← js#"#ff0000")
  let some color ← (← ctx.getFillStyle).as? Js.String | return ← Js.Array.empty
  let literal ← (← HiddenState.untilFound).as? (Js Bool)
  let hidden ← (← canvas.getHidden).as? (Js Bool)
  js#[gradient, same, (← JsValue.ofBool gradientText.isNone), color,
    (← JsValue.ofBool literal.isNone), (← JsValue.ofBool hidden.isSome)]

@[vir_export]
public def canvasImageOverloads (canvas stamp : @& HTMLCanvasElement) :
    DomM (Js.Nullable (Js.Uint8ClampedArray)) := do
  let some ctx := Js.Nullable.toOption (← HTMLCanvasElement.getContext2D canvas)
    | return ← Js.Nullable.null
  CanvasRenderingContext2D.drawImage ctx stamp 0 0
  CanvasRenderingContext2D.drawImageScaled ctx stamp 1 0 2 1
  CanvasRenderingContext2D.drawImageRegion ctx stamp 0 0 1 1 3 0 1 1
  ImageData.getRGBA8Data (← CanvasRenderingContext2D.getImageData ctx 0 0 4 1)

private def svgCoordinates (rect : SVGRect) : DomM (Js.Array (Js Float)) :=
  do Js.Array.ofFloats #[
    ← SVGRect.getX rect, ← SVGRect.getY rect, ← SVGRect.getWidth rect, ← SVGRect.getHeight rect
  ]

@[vir_export]
public def svgDrawing (mount : @& Element) : DomM (Js.Array Js.Any) := do
  let doc ← Document.current
  let ns := Js.Nullable.ofJs (← JsValue.ofString "http://www.w3.org/2000/svg")
  let svgElement ← Document.createElementNS doc ns (← JsValue.ofString "svg")
  let rectElement ← Document.createElementNS doc ns (← JsValue.ofString "rect")
  let some svg ← svgElement.as? SVGElement
    | return ← Js.Array.empty
  let some rect ← rectElement.as? SVGElement
    | return ← Js.Array.empty
  let some root ← svg.as? SVGSVGElement
    | return ← Js.Array.empty
  let some shape ← rect.as? SVGGraphicsElement
    | return ← Js.Array.empty
  let viewBoxAttr ← JsValue.ofString "viewBox"
  Element.setAttribute svgElement viewBoxAttr (← JsValue.ofString "1 4 20 30")
  Element.setAttribute rectElement (← JsValue.ofString "x") (← JsValue.ofString "2")
  Element.setAttribute rectElement (← JsValue.ofString "y") (← JsValue.ofString "3")
  Element.setAttribute rectElement (← JsValue.ofString "width") (← JsValue.ofString "5")
  Element.setAttribute rectElement (← JsValue.ofString "height") (← JsValue.ofString "7")
  Element.replaceChildren svgElement (← Js.Array.ofArray #[rectElement])
  Element.replaceChildren mount (← Js.Array.ofArray #[svgElement])
  let viewBox ← SVGAnimatedRect.getBaseVal (← SVGSVGElement.getViewBox root)
  let bbox ← SVGGraphicsElement.getBBox shape
  let original ← svgCoordinates viewBox
  let bounds ← svgCoordinates bbox
  Element.setAttribute svgElement viewBoxAttr (← JsValue.ofString "6 8 40 50")
  let updated ← svgCoordinates viewBox
  Js.Array.ofArray #[
    Js.erase svg, Js.erase rect, Js.erase viewBox,
    Js.erase original, Js.erase bounds, Js.erase updated
  ]

@[vir_export]
public def webglMatrixEnums : Array Float :=
  #[WebGL2RenderingContext.FLOAT_MAT2x3, WebGL2RenderingContext.FLOAT_MAT2x4,
    WebGL2RenderingContext.FLOAT_MAT3x2, WebGL2RenderingContext.FLOAT_MAT3x4,
    WebGL2RenderingContext.FLOAT_MAT4x2, WebGL2RenderingContext.FLOAT_MAT4x3]

private def drawingError (message : String) : DomM (Js.Array Js.Any) :=
  do Js.Array.ofArray #[Js.erase (← JsValue.ofString message)]

private def withWebGLObject [JsHandleView α] (label : String)
    (acquire : DomM (Js.Nullable α)) (release : Js.Nullable α → DomM Unit)
    (use : α → DomM (Js.Array Js.Any)) : DomM (Js.Array Js.Any) := do
  let handle ← acquire
  let some object := Js.Nullable.toOption handle
    | drawingError s!"WebGL allocation failed: {label}"
  tryFinally (use object) (release handle)

private def drawTriangle (canvas : HTMLCanvasElement) (gl : WebGL2RenderingContext)
    (vertex fragment : WebGLShader) (program : WebGLProgram) (buffer : WebGLBuffer)
    (vao : WebGLVertexArrayObject) : DomM (Js.Array Js.Any) := do
  WebGL2RenderingContext.shaderSource gl vertex (← JsValue.ofString
    "#version 300 es\nin vec2 position;\nuniform mat4 transform;\nvoid main() { gl_Position = transform * vec4(position, 0.0, 1.0); }")
  WebGL2RenderingContext.shaderSource gl fragment (← JsValue.ofString
    "#version 300 es\nprecision highp float;\nuniform vec4 paint;\nout vec4 color;\nvoid main() { color = paint; }")
  WebGL2RenderingContext.compileShader gl vertex
  WebGL2RenderingContext.compileShader gl fragment
  let compileStatus : Float := WebGL2RenderingContext.COMPILE_STATUS
  let vertexCompiled ← WebGL2RenderingContext.getShaderParameter gl vertex compileStatus
  let fragmentCompiled ← WebGL2RenderingContext.getShaderParameter gl fragment compileStatus
  WebGL2RenderingContext.attachShader gl program vertex
  WebGL2RenderingContext.attachShader gl program fragment
  WebGL2RenderingContext.linkProgram gl program
  let linked ← WebGL2RenderingContext.getProgramParameter gl program WebGL2RenderingContext.LINK_STATUS
  let logs ← Js.Array.ofArray #[
    ← WebGL2RenderingContext.getShaderInfoLog gl vertex,
    ← WebGL2RenderingContext.getShaderInfoLog gl fragment,
    ← WebGL2RenderingContext.getProgramInfoLog gl program
  ]
  WebGL2RenderingContext.useProgram gl (Js.Nullable.ofJs program)
  let target : Float := WebGL2RenderingContext.ARRAY_BUFFER
  WebGL2RenderingContext.bindVertexArray gl (Js.Nullable.ofJs vao)
  WebGL2RenderingContext.bindBuffer gl target (Js.Nullable.ofJs buffer)
  let points ← Js.Float32Array.ofArray #[-0.8, -0.8, 0.8, -0.8, 0, 0.8]
  WebGL2RenderingContext.bufferData gl target points WebGL2RenderingContext.STATIC_DRAW
  let position ← WebGL2RenderingContext.getAttribLocation gl program (← JsValue.ofString "position")
  let falseValue : Bool := false
  let zero : Float := 0
  let one : Float := 1
  WebGL2RenderingContext.enableVertexAttribArray gl position
  WebGL2RenderingContext.vertexAttribPointer gl position 2 WebGL2RenderingContext.FLOAT falseValue 0 0
  let transform ← WebGL2RenderingContext.getUniformLocation gl program (← JsValue.ofString "transform")
  let paint ← WebGL2RenderingContext.getUniformLocation gl program (← JsValue.ofString "paint")
  let matrix ← Js.Float32Array.ofArray #[1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]
  WebGL2RenderingContext.uniformMatrix4fv gl transform falseValue matrix
  WebGL2RenderingContext.uniform4f gl paint 1 0 0 1
  let width ← HTMLCanvasElement.getWidth canvas
  let height ← HTMLCanvasElement.getHeight canvas
  WebGL2RenderingContext.viewport gl zero zero width height
  WebGL2RenderingContext.clearColor gl zero zero one one
  WebGL2RenderingContext.clear gl WebGL2RenderingContext.COLOR_BUFFER_BIT
  WebGL2RenderingContext.drawArrays gl WebGL2RenderingContext.TRIANGLES zero 3
  let center ← Js.Uint8Array.create 4
  let corner ← Js.Uint8Array.create 4
  let format : Float := WebGL2RenderingContext.RGBA
  let pixelType : Float := WebGL2RenderingContext.UNSIGNED_BYTE
  WebGL2RenderingContext.readPixels gl 16 16 1 1 format pixelType center
  WebGL2RenderingContext.readPixels gl 0 31 1 1 format pixelType corner
  let error ← WebGL2RenderingContext.getError gl
  WebGL2RenderingContext.useProgram gl (← Js.Nullable.null)
  WebGL2RenderingContext.bindVertexArray gl (← Js.Nullable.null)
  WebGL2RenderingContext.bindBuffer gl target (← Js.Nullable.null)
  Js.Array.ofArray #[
    vertexCompiled, fragmentCompiled, linked, Js.erase logs, Js.erase (← JsValue.ofFloat error),
    Js.erase center, Js.erase corner
  ]

@[vir_export]
public def webglTriangle (canvas : @& HTMLCanvasElement) : DomM (Js.Array Js.Any) := do
  let some gl := Js.Nullable.toOption (← HTMLCanvasElement.getContextWebGL2 canvas)
    | drawingError "WebGL2 unavailable"
  let vertexKind : Float := WebGL2RenderingContext.VERTEX_SHADER
  let fragmentKind : Float := WebGL2RenderingContext.FRAGMENT_SHADER
  withWebGLObject "vertex shader" (WebGL2RenderingContext.createShader gl vertexKind)
      (WebGL2RenderingContext.deleteShader gl) fun vertex =>
    withWebGLObject "fragment shader" (WebGL2RenderingContext.createShader gl fragmentKind)
        (WebGL2RenderingContext.deleteShader gl) fun fragment =>
      withWebGLObject "program" (WebGL2RenderingContext.createProgram gl)
          (WebGL2RenderingContext.deleteProgram gl) fun program =>
        withWebGLObject "buffer" (WebGL2RenderingContext.createBuffer gl)
            (WebGL2RenderingContext.deleteBuffer gl) fun buffer =>
          withWebGLObject "vertex array" (WebGL2RenderingContext.createVertexArray gl)
              (WebGL2RenderingContext.deleteVertexArray gl) fun vao =>
            drawTriangle canvas gl vertex fragment program buffer vao

end Vir.Resources.Test
