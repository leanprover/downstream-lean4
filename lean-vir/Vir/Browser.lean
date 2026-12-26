/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Js
public import Vir.Browser.Generated
public import Vir.Browser.Fetch

public section

namespace Lean.Vir.Browser

/-- Use ordinary JavaScript predicates in DOM code, with DOM-specific casts taking precedence. -/
instance (priority := low) [JsHandleView α] [Js.Cast RuntimeM α] : Js.Cast DomM α where
  expected := Js.Cast.expected (m := RuntimeM) (target := α)
  check value := liftM (Js.Cast.check (m := RuntimeM) (target := α) value)

instance : Js.CallbackM DomM where
  toRuntime := DomM.toRuntime

namespace DomM

/-- Creates a native one-argument callback that runs a DOM action. -/
@[inline] def domCallback [JsHandleView α] (action : α → DomM Unit) :
    DomM (Js.Function1 α Unit) :=
  Js.Function.ofLeanVoid fun value => (action value).toRuntime

/-- Creates a native zero-argument callback that runs a DOM action. -/
@[inline] def domAction (action : DomM Unit) : DomM (Js.Function0 Unit) :=
  Js.Function.ofLean0Void action.toRuntime

/-- Runs one of two callbacks when the promise settles, as `promise.then(f, g)`
does in JavaScript. Unlike `then` followed by `catch`, `onRejected` does not see
errors thrown by `onFulfilled`. Pass a `signal` to guard both callbacks with
`AbortSignal.unlessAborted` before entering Lean; when aborted or once the
runtime is disposed, neither callback runs and the returned promise fulfills
with `undefined`. -/
@[inline] def onSettled [JsHandleView α] (promise : Js.Promise α)
    (onFulfilled : α → DomM Unit) (onRejected : Lean.Vir.Error → DomM Unit)
    (signal : Option AbortSignal := none) :
    DomM (Js.Promise Js.Undefined) := do
  let mut fulfilled ← domCallback onFulfilled
  let mut rejected ← domCallback fun reason => onRejected (.js reason)
  if let some signal := signal then
    fulfilled ← signal.unlessAborted fulfilled
    rejected ← signal.unlessAborted rejected
  promise.thenVoidWithRejection fulfilled rejected

/-- Observes one native element. The caller owns the returned observer and
disconnects it when observations are no longer needed. -/
@[inline] def observeResize (element : @& Element)
    (onResize : Js.Array ResizeObserverEntry → ResizeObserver → DomM Unit) :
    DomM ResizeObserver := do
  let callback ← Js.Function.ofLean2Void fun entries observer =>
    (onResize entries observer).toRuntime
  let observer ← ResizeObserver.create callback
  observer.observe element
  return observer

end DomM

/-- Listen until abort. The native source may notify immediately and must
return a synchronous native unsubscribe function that works after Lean retires.
An already aborted signal skips setup. If the signal aborts during setup,
VIR unsubscribes as soon as the source returns. Until then the source owns
partial setup. A synchronous throw from the source stops the Lean action
under the host exception policy in `docs/guides/JS_EXCEPTIONS.md`. -/
@[inline] def AbortSignal.subscribe [JsHandleView α] (signal : AbortSignal)
    (source : Subscribe α) (listener : α → DomM Unit) : DomM Unit :=
  Internal.subscribe signal source fun value => (listener value).toRuntime

/-- Schedule a one-shot timer that abort cancels. Return `none` without scheduling
if the signal has already aborted. Use `Timer.clearTimeout` on the returned
handle to cancel earlier. The delay is in milliseconds. -/
@[inline] def AbortSignal.delay? (signal : AbortSignal) (action : DomM Unit)
    (ms : Float) : DomM (Option Timeout) := do
  return Js.Nullable.toOption (← Internal.delayUntilAbort signal action ms)

namespace DOMNode

/-- Tests whether the parent is the child itself or contains it as a descendant. -/
@[inline] def contains [CoeOTC α DOMNode] (parent : @& DOMNode) (child : α) : DomM Bool :=
  containsNullable parent (Js.Nullable.ofJs (child : DOMNode))

/-- Appends the child and returns the same native value at its original subtype.
Throws a HierarchyRequestError DOMException for an invalid tree change. -/
@[inline] def appendChild [CoeOTC α DOMNode] (parent : DOMNode) (child : α) : DomM α := do
  discard <| Internal.appendChild parent child
  return child

/-- Removes the child and returns the same native value at its original subtype.
Throws a NotFoundError DOMException when the node is not a child. -/
@[inline] def removeChild [CoeOTC α DOMNode] (parent : DOMNode) (child : α) : DomM α := do
  discard <| Internal.removeChild parent child
  return child

/-- Inserts the child before the given node or at the end for native null.
Throws a HierarchyRequestError DOMException for an invalid tree change, or a
NotFoundError DOMException when the reference node is not a child. -/
@[inline] def insertBefore [CoeOTC α DOMNode] (parent : DOMNode) (child : α)
    (before : Js.Nullable DOMNode) : DomM α := do
  discard <| Internal.insertBefore parent child before
  return child

end DOMNode

/-- Narrows a value to the view its name promises, or throws a TypeError. -/
def Internal.narrow [JsHandleView view] [Js.Cast DomM view] (kind name : String)
    (value : Js.ObjectRef) : DomM view := do
  if let some result ← value.as? view then return result
  let expected := Js.Cast.expected (m := DomM) (target := view)
  let error ← Internal.typeError (← s!"the {name.quote} {kind} is not of type {expected}".toJs)
  throw (.js (Js.erase error))

/-- Narrows an element to the view its tag name promises. TypeScript trusts the
name, but an XML document or an SVG `<a>` can give an element of another type. -/
@[inline] def Internal.narrowTag [JsHandleView view] [Js.Cast DomM view] (tag : String)
    (element : Element) : DomM view :=
  Internal.narrow "element" tag element.toObjectRef

/-- The view `createElement` returns for a tag name. A name in `HTMLTag` gives its
own view, as `HTMLElementTagNameMap` does in TypeScript. Any other Lean or
JavaScript string gives an `Element`. -/
class TagName {σ : Type} (tag : σ) (view : outParam Type) where
  name : RuntimeM Js.String
  narrow : Element → DomM view

instance (priority := low) (tag : String) : TagName tag Element := ⟨tag.toJs, pure⟩
instance (tag : Js.String) : TagName tag Element := ⟨pure tag, pure⟩
instance (tag : String) [HTMLTag tag view] [JsHandleView view] [Js.Cast DomM view] :
    TagName tag view := ⟨tag.toJs, Internal.narrowTag tag⟩

/-- The view `querySelector`, `querySelectorAll` and `closest` return for a selector. A bare tag name
gives the view of its HTML element, or else of its SVG element. Any other
Lean or JavaScript string gives an `Element`. -/
class Selector {σ : Type} (selector : σ) (view : outParam Type) where
  text : RuntimeM Js.String
  narrow : Element → DomM view
  narrowAll : Js.NodeList Element → DomM (Js.NodeList view)

/-- Checks every element of a list, which keeps its identity. -/
def Internal.narrowTags [JsHandleView view] [Js.Cast DomM view] (tag : String)
    (elements : Js.NodeList Element) : DomM (Js.NodeList view) := do
  for element in elements do
    let _ : view ← Internal.narrowTag tag element
  return JsHandleView.unsafeCast elements

instance (priority := low) (selector : String) : Selector selector Element :=
  ⟨selector.toJs, pure, pure⟩
instance (selector : Js.String) : Selector selector Element := ⟨pure selector, pure, pure⟩
instance (priority := high) (tag : String) [HTMLTag tag view] [JsHandleView view]
    [Js.Cast DomM view] : Selector tag view :=
  ⟨tag.toJs, Internal.narrowTag tag, Internal.narrowTags tag⟩
instance (tag : String) [SVGTag tag view] [JsHandleView view] [Js.Cast DomM view] :
    Selector tag view := ⟨tag.toJs, Internal.narrowTag tag, Internal.narrowTags tag⟩

@[inline] private def narrowMatch [JsHandleView view] (narrow : Element → DomM view)
    (found : Js.Nullable Element) : DomM (Js.Nullable view) := do
  match found.toOption with
  | some element => return .ofJs (← narrow element)
  | none => return JsHandleView.unsafeCast found

/-- Creates an element, typed by its tag name: `doc.createElement "canvas"` gives
an `HTMLCanvasElement`. Throws an InvalidCharacterError DOMException for an
invalid tag name, or a TypeError if the element has another type, as in a
document that is not HTML. -/
def Document.createElement {σ : Type} (document : Document) (tag : σ) {view : Type}
    [tagName : TagName tag view] : DomM view := do
  tagName.narrow (← Internal.createElement document (← tagName.name))

/-- A namespace for `createElementNS`: a Lean or JavaScript string, or null. -/
class Internal.Namespace (σ : Type) where
  toJs : σ → RuntimeM (Js.Nullable Js.String)

instance : Internal.Namespace String := ⟨fun uri => return .ofJs (← uri.toJs)⟩
instance : Internal.Namespace Js.String := ⟨fun uri => return .ofJs uri⟩
instance : Internal.Namespace (Js.Nullable Js.String) := ⟨pure⟩

/-- The view `createElementNS` returns for a namespace and a tag name, as the
TypeScript overloads do: the view of an SVG tag, `SVGElement` for any other Lean
string in the SVG namespace, and `HTMLElement` in the HTML namespace. The namespace
must be a literal or an `abbrev`. Any other namespace, or a `Js.String` name, gives
an `Element`. -/
class ElementNS {σ τ : Type} (namespaceURI : σ) (tag : τ) (view : outParam Type) where
  uri : RuntimeM (Js.Nullable Js.String)
  name : RuntimeM Js.String
  narrow : Element → DomM view

instance (priority := low) [ns : Internal.Namespace σ] (uri : σ) (tag : String) :
    ElementNS uri tag Element := ⟨ns.toJs uri, tag.toJs, pure⟩
instance [ns : Internal.Namespace σ] (uri : σ) (tag : Js.String) :
    ElementNS uri tag Element := ⟨ns.toJs uri, pure tag, pure⟩
-- These two give `(← Js.Nullable.null)` its type.
@[default_instance] instance (uri : Js.Nullable Js.String) (tag : String) :
    ElementNS uri tag Element := ⟨pure uri, tag.toJs, pure⟩
@[default_instance] instance (uri : Js.Nullable Js.String) (tag : Js.String) :
    ElementNS uri tag Element := ⟨pure uri, pure tag, pure⟩
instance (tag : String) : ElementNS "http://www.w3.org/1999/xhtml" tag HTMLElement :=
  ⟨Internal.Namespace.toJs "http://www.w3.org/1999/xhtml", tag.toJs, Internal.narrowTag tag⟩
instance (tag : String) : ElementNS "http://www.w3.org/2000/svg" tag SVGElement :=
  ⟨Internal.Namespace.toJs "http://www.w3.org/2000/svg", tag.toJs, Internal.narrowTag tag⟩
instance (priority := high) (tag : String) [SVGTag tag view] [JsHandleView view]
    [Js.Cast DomM view] : ElementNS "http://www.w3.org/2000/svg" tag view :=
  ⟨Internal.Namespace.toJs "http://www.w3.org/2000/svg", tag.toJs, Internal.narrowTag tag⟩

/-- Creates an element in a namespace, typed by both names:
`doc.createElementNS "http://www.w3.org/2000/svg" "image"` gives an
`SVGImageElement`. Throws an InvalidCharacterError or NamespaceError DOMException
for an invalid tag name or namespace. -/
def Document.createElementNS {σ τ : Type} (document : Document) (namespaceURI : σ) (tag : τ)
    {view : Type} [names : ElementNS namespaceURI tag view] : DomM view := do
  names.narrow (← Internal.createElementNS document (← names.uri) (← names.name))

/-- Returns the first match or null, typed by a tag name: `doc.querySelector "canvas"`
gives a `Js.Nullable HTMLCanvasElement`. Throws a SyntaxError DOMException for an
invalid selector, or a TypeError if the match has another type, as an SVG `<a>` does. -/
def Document.querySelector {σ : Type} (document : Document) (selector : σ) {view : Type}
    [target : Selector selector view] [JsHandleView view] : DomM (Js.Nullable view) := do
  narrowMatch target.narrow (← Internal.querySelectorInDocument document (← target.text))

/-- Returns every match in document order, typed as in
`Document.querySelector`. VIR checks each element of a typed list, so use a
`Js.String` for a list with many elements that you only count or pass on. Throws a
SyntaxError DOMException for an invalid selector, or a TypeError if a match has
another type. -/
def Document.querySelectorAll {σ : Type} (document : Document) (selector : σ) {view : Type}
    [target : Selector selector view] : DomM (Js.NodeList view) := do
  target.narrowAll (← Internal.querySelectorAllInDocument document (← target.text))

/-- Returns the first descendant that matches or null, typed as in `Document.querySelector`. -/
def Element.querySelector {σ : Type} (element : Element) (selector : σ) {view : Type}
    [target : Selector selector view] [JsHandleView view] : DomM (Js.Nullable view) := do
  narrowMatch target.narrow (← Internal.querySelectorInElement element (← target.text))

/-- Returns every descendant that matches in document order, typed as in
`Document.querySelectorAll`. -/
def Element.querySelectorAll {σ : Type} (element : Element) (selector : σ) {view : Type}
    [target : Selector selector view] : DomM (Js.NodeList view) := do
  target.narrowAll (← Internal.querySelectorAllInElement element (← target.text))

/-- Returns the closest match among the element and its ancestors or null, typed
as in `Document.querySelector`. -/
def Element.closest {σ : Type} (element : Element) (selector : σ) {view : Type}
    [target : Selector selector view] [JsHandleView view] : DomM (Js.Nullable view) := do
  narrowMatch target.narrow (← Internal.closest element (← target.text))

/-- The event a listener receives for a name. A name in `EventMap` gives its own
view, as TypeScript's event maps do. Any other Lean or JavaScript string gives
an `Event`. -/
class EventName {σ : Type} (name : σ) (event : outParam Type) where
  text : RuntimeM Js.String
  narrow : Event → DomM event

instance (priority := low) (name : String) : EventName name Event := ⟨name.toJs, pure⟩
instance (name : Js.String) : EventName name Event := ⟨pure name, pure⟩
instance (name : String) [EventMap name event] [JsHandleView event] [Js.Cast DomM event] :
    EventName name event := ⟨name.toJs, fun event => Internal.narrow "event" name event.toObjectRef⟩

/-- What a listener for an `event` may take: the event itself, or a base type, as
in TypeScript. A listener that takes an `Event` skips the check. -/
class HandlerArg (event arg : Type) where
  fromEvent : (Event → DomM event) → Event → DomM arg

@[default_instance] instance : HandlerArg event event := ⟨id⟩
instance (priority := high) : HandlerArg event Event := ⟨fun _ => pure⟩
instance (priority := low) [JsHandleView event] [JsHandleView parent] [Js.Extends event parent]
    [base : HandlerArg parent arg] : HandlerArg event arg where
  fromEvent narrow := base.fromEvent fun event => return JsHandleView.unsafeCast (← narrow event)

/-- `for rect in rects do ...` is `for (const rect of rects)`. -/
@[inline] instance [Monad m] [MonadLiftT DomM m] : ForIn m DOMRectList DOMRect where
  forIn rects := Js.Internal.forEntries fun index => liftM (m := DomM) do
    return (← rects.item index).toOption

namespace EventTarget

open scoped Lean.Vir.Js

/-- Registers a listener object, which `removeEventListener` can take later. Use
`addEventListener` for a Lean function. Pass a native signal to have the browser
remove it on abort. As in JavaScript, repeating the same event, listener and capture
does not create a second registration or change its options. For `once` and
`passive`, see `addEventListener`. -/
@[inline] def addEventListenerHandle {σ : Type} (target : @& EventTarget) (name : σ)
    {event : Type} [eventName : EventName name event] (listener : @& EventListener)
    (capture : Bool := false) (signal : Option AbortSignal := none) (once : Bool := false)
    (passive : Option Bool := none) : DomM Unit := do
  let options ← Js.Object.empty
  options.set (← JsValue.ofString "capture") (← JsValue.ofBool capture)
  if let some signal := signal then options.set (← JsValue.ofString "signal") signal
  if once then options.set (← JsValue.ofString "once") (← JsValue.ofBool true)
  if let some passive := passive then
    options.set (← JsValue.ofString "passive") (← JsValue.ofBool passive)
  Internal.addEventListener target (← eventName.text) listener (Js.erase options)

/-- Listens with a Lean function, typed by the event name: in
`input.addEventListener "keydown" fun ev => ...`, `ev` is a `KeyboardEvent`.
The function may also take a base type such as `Event`. Without an annotation, a
body that passes `ev` to a function on `Event` makes `ev` an `Event`, so write
`fun (ev : KeyboardEvent) => ...` there. Pass a signal to stop
listening on abort: `el.addEventListener "click" (signal := signal) fun ev => ...`.
With `(once := true)` the browser removes the listener after its first event. With
`(passive := true)` the listener promises not to call `preventDefault`. Pass
`(passive := false)` to call it for `wheel` or touch events on the window or the
page body, where browsers assume a passive listener.
Unlike in JavaScript, passing the same function twice listens twice, because each
call makes a new listener. To avoid that, or to remove the listener by hand, make one with
`EventListener.ofLean` and use `addEventListenerHandle`.
An event of another type, such as `new Event("click")` from a script, throws a
`TypeError` that the browser reports, and the function does not run. -/
def addEventListener {σ : Type} (target : EventTarget) (name : σ) {event arg : Type}
    [eventName : EventName name event] [handler : HandlerArg event arg]
    (listener : arg → DomM Unit) (capture : Bool := false)
    (signal : Option AbortSignal := none) (once : Bool := false)
    (passive : Option Bool := none) : DomM Unit := do
  let mut callback ← DomM.domCallback fun event => do
    listener (← handler.fromEvent eventName.narrow event)
  if let some signal := signal then callback ← signal.unlessAborted callback
  target.addEventListenerHandle (← eventName.text) (JsHandleView.unsafeCast callback) capture signal
    once passive

/-- Removes the exact listener registered with the same event name and capture flag. -/
@[inline] def removeEventListener {σ : Type} (target : @& EventTarget) (name : σ)
    {event : Type} [eventName : EventName name event] (listener : @& EventListener)
    (capture : Bool := false) : DomM Unit := do
  Internal.removeEventListener target (← eventName.text) listener capture

end EventTarget

open scoped Lean.Vir.Js in
/-- Follow both elements and the anchor's window until cancellation.
The caller chooses when to position initially. An already aborted signal
skips observation without accessing either element. -/
def Element.observeGeometry (anchor popup : Element) (update : DomM Unit)
    (signal : AbortSignal) : DomM Unit := do
  if ← signal.aborted then return
  let view ← Internal.observeResizeUntilAbort signal (← js#[anchor, popup]) update
  view.addEventListener "resize" (signal := signal) fun _ => update
  view.addEventListener "scroll" (capture := true) (signal := signal) fun _ => update

namespace Event

/--
Returns the current input element for an input-like event.

This checks `currentTarget` first and falls back to `target` only when the
current target is not an element.
-/
def inputElement? (event : @& Event) : DomM (Option HTMLInputElement) := do
  match ← (← event.getCurrentTarget).as? Element with
  | some element => element.as? HTMLInputElement
  | none => (← event.getTarget).as? HTMLInputElement

end Event

end Lean.Vir.Browser

namespace Lean.Vir.Js.Function

export Lean.Vir.Browser.AbortSignal (unlessAborted)

end Lean.Vir.Js.Function
