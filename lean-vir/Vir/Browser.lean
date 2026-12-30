/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Js
public import Vir.Browser.Generated
public import Vir.Browser.Fetch
public import Vir.Browser.Workers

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

/-- Recover a rejected void promise while its owner is active. Apply this to
the result of `onSettled` to handle exceptions from either callback. Recovery
runs in a later microtask, so it requires its own check of the owner's signal.
Use `Js.Promise.catch` for unguarded recovery.

Fulfillment passes through without entering Lean. After abort or runtime
retirement, the native guard skips recovery and the chain fulfills with
`undefined`. Throwing from `recover` rejects the returned promise. -/
@[inline] def onRejected (promise : Js.Promise Js.Undefined)
    (recover : Lean.Vir.Error → DomM Unit) (signal : AbortSignal) :
    DomM (Js.Promise Js.Undefined) := do
  let handler ← domCallback fun reason => recover (.js reason)
  promise.catchVoid (← signal.unlessAborted handler)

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

/-- Narrows a value to the requested view. Only compute the name for a TypeError,
so a successful selector check never copies its JavaScript string into Lean. -/
def Internal.narrow [JsHandleView view] [Js.Cast DomM view] (kind : String) (name : DomM String)
    (value : Js.ObjectRef) : DomM view := do
  if let some result ← value.as? view then return result
  let expected := Js.Cast.expected (m := DomM) (target := view)
  let error ← Internal.typeError (← s!"the {(← name).quote} {kind} is not of type {expected}".toJs)
  throw (.js (Js.erase error))

/-- Narrows an element to the view its tag name promises. TypeScript trusts the
name, but an XML document or an SVG `<a>` can give an element of another type. -/
@[inline] def Internal.narrowTag [JsHandleView view] [Js.Cast DomM view] (tag : String)
    (element : Element) : DomM view :=
  Internal.narrow "element" (pure tag) element.toObjectRef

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

/-- The view that a selector gives when you do not name one with `(as := T)`. A bare tag name
gives the view of its HTML element, or else of its SVG element. Any other Lean or JavaScript
string gives an `Element`. -/
class Selector {σ : Type} (selector : σ) (view : outParam Type) where
  text : RuntimeM Js.String

instance (priority := low) (selector : String) : Selector selector Element := ⟨selector.toJs⟩
instance (selector : Js.String) : Selector selector Element := ⟨pure selector⟩
instance (priority := high) (tag : String) [HTMLTag tag view] : Selector tag view := ⟨tag.toJs⟩
instance (tag : String) [SVGTag tag view] : Selector tag view := ⟨tag.toJs⟩

/-- Evidence that a view is `Element` or extends it. -/
class Element.Subtype (_view : Type) : Prop where
  private mk ::

instance : Element.Subtype Element := ⟨⟩
instance [Js.Extends view parent] [Element.Subtype parent] : Element.Subtype view := ⟨⟩

/-- `Element`, or a view that extends it and has a native check. As in TypeScript,
only these can type the match of a selector. -/
class ElementView (view : Type) where
  /-- Checks a match. The selector's text is for the error message. -/
  narrow : Js.String → Element → DomM view
  /-- Checks every match, and keeps the identity of the list. -/
  narrowAll : Js.String → Js.NodeList Element → DomM (Js.NodeList view)

/-- Every match is an `Element`, so it needs no check. -/
instance (priority := high) : ElementView Element := ⟨fun _ => pure, fun _ => pure⟩
instance [Element.Subtype view] [JsHandleView view] [Js.Cast DomM view] : ElementView view where
  narrow text element := Internal.narrow "element" (JsValue.toString text) element.toObjectRef
  narrowAll text elements := do
    let label : DomM String := JsValue.toString text
    for element in elements do
      let _ : view ← Internal.narrow "element" label element.toObjectRef
    return JsHandleView.unsafeCast elements

@[inline] private def narrowMatch [JsHandleView view] [ElementView view] (text : Js.String)
    (found : Js.Nullable Element) : DomM (Js.Nullable view) := do
  match found.toOption with
  | some element => return .ofJs (← ElementView.narrow text element)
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
gives a `Js.Nullable HTMLCanvasElement`. For another selector, name the type:
`doc.querySelector ".new-todo" (as := HTMLInputElement)` is TypeScript's
`querySelector<HTMLInputElement>(".new-todo")`. Throws a SyntaxError DOMException for an
invalid selector, or a TypeError if the match has another type, as an SVG `<a>` does. -/
def Document.querySelector {σ : Type} (document : Document) (selector : σ) {inferred : Type}
    [target : Selector selector inferred] (as : Type := inferred) [ElementView as]
    [JsHandleView as] : DomM (Js.Nullable as) := do
  let text ← target.text
  narrowMatch text (← Internal.querySelectorInDocument document text)

/-- Returns every match in document order, typed as in
`Document.querySelector`. VIR checks each element of a typed list, so use a
`(as := Element)` for a list with many elements that you only count or pass on. Throws a
SyntaxError DOMException for an invalid selector, or a TypeError if a match has another type. -/
def Document.querySelectorAll {σ : Type} (document : Document) (selector : σ) {inferred : Type}
    [target : Selector selector inferred] (as : Type := inferred) [ElementView as] :
    DomM (Js.NodeList as) := do
  let text ← target.text
  ElementView.narrowAll text (← Internal.querySelectorAllInDocument document text)

/-- Returns the first descendant that matches or null, typed as in `Document.querySelector`. -/
def Element.querySelector {σ : Type} (element : Element) (selector : σ) {inferred : Type}
    [target : Selector selector inferred] (as : Type := inferred) [ElementView as]
    [JsHandleView as] : DomM (Js.Nullable as) := do
  let text ← target.text
  narrowMatch text (← Internal.querySelectorInElement element text)

/-- Returns every descendant that matches in document order, typed as in
`Document.querySelectorAll`. -/
def Element.querySelectorAll {σ : Type} (element : Element) (selector : σ) {inferred : Type}
    [target : Selector selector inferred] (as : Type := inferred) [ElementView as] :
    DomM (Js.NodeList as) := do
  let text ← target.text
  ElementView.narrowAll text (← Internal.querySelectorAllInElement element text)

/-- Returns the closest match among the element and its ancestors or null, typed
as in `Document.querySelector`. -/
def Element.closest {σ : Type} (element : Element) (selector : σ) {inferred : Type}
    [target : Selector selector inferred] (as : Type := inferred) [ElementView as]
    [JsHandleView as] : DomM (Js.Nullable as) := do
  let text ← target.text
  narrowMatch text (← Internal.closest element text)

/-- Parses HTML and inserts it beside or inside the element, as in
`list.insertAdjacentHTML .beforeend html`. Never pass text from a user or a server
without escaping it. Throws a NoModificationAllowedError DOMException for a position
beside an element that has no parent or is the root of a document, a SyntaxError DOMException for invalid markup
in an XML document, or a TypeError when Trusted Types enforcement rejects the string. -/
def Element.insertAdjacentHTML (element : Element) (position : InsertPosition)
    (html : Js.String) : DomM Unit := do
  Internal.insertAdjacentHTML element (← position.toString.toJs) html

/-- Starts scrolling the element's scrollable ancestors to bring it into view, and does not
wait for a smooth scroll to finish. The defaults are the browser's, so
`element.scrollIntoView` aligns the start of the element in the block direction, which is
its top edge in horizontal text. `(block := .nearest)` scrolls only as far as needed, and
not at all if the element is already in view. JavaScript receives only the options that
differ from the defaults. -/
def Element.scrollIntoView (element : Element) (block : ScrollLogicalPosition := .start)
    (inline : ScrollLogicalPosition := .nearest) (behavior : ScrollBehavior := .auto) :
    DomM Unit := do
  let options ← Js.Object.empty
  if block != .start then
    options.set (← JsValue.ofString "block") (← block.toString.toJs)
  if inline != .nearest then
    options.set (← JsValue.ofString "inline") (← inline.toString.toJs)
  if behavior != .auto then
    options.set (← JsValue.ofString "behavior") (← behavior.toString.toJs)
  Internal.scrollIntoView element options

/-- Writes an entry, as `element.dataset.itemId = value` does. Throws a SyntaxError
DOMException for a name with a hyphen before a lowercase letter, such as `item-id`, or an
InvalidCharacterError DOMException for a name that is not valid in an attribute. -/
def DOMStringMap.set (map : DOMStringMap) (name value : Js.String) : DomM Unit := do
  Js.Object.set map.toObject name value

/-- Removes an entry and its attribute, as `delete element.dataset.itemId` does. -/
def DOMStringMap.delete (map : DOMStringMap) (name : Js.String) : DomM Unit := do
  discard <| Internal.deleteDatasetEntry map name

@[inline] private def eventOptions (bubbles cancelable composed : Bool) : DomM Js.Object := do
  let options ← Js.Object.empty
  if bubbles then options.set (← JsValue.ofString "bubbles") (← JsValue.ofBool true)
  if cancelable then options.set (← JsValue.ofString "cancelable") (← JsValue.ofBool true)
  if composed then options.set (← JsValue.ofString "composed") (← JsValue.ofBool true)
  return options

/-- Creates an event to dispatch, as `new Event(name, { bubbles: true })` does:
`Event.create (← js#"change") (bubbles := true)`. -/
def Event.create (name : Js.String) (bubbles cancelable composed : Bool := false) :
    DomM Event := do
  Internal.createEvent name (← eventOptions bubbles cancelable composed)

/-- The value of a `CustomEvent`: any JavaScript value, passed on without a copy. -/
structure CustomEvent.Detail where
  private mk ::
  toJs : Js.Any

@[inline] def CustomEvent.Detail.ofJs [JsHandleView α] (value : α) : CustomEvent.Detail :=
  ⟨Js.erase value⟩

@[inline] instance [JsHandleView α] : CoeHead α CustomEvent.Detail := ⟨CustomEvent.Detail.ofJs⟩

/-- Creates an event that carries a JavaScript value, as `new CustomEvent(name, { detail })`
does. Without a `detail`, or with `undefined`, `getDetail` gives `null`.

```
let event ← CustomEvent.create (← js#"todo-added") (detail := title)
discard <| target.dispatchEvent event
```

A listener for a name of your own takes an `Event`. Narrow it to read the value:

```
target.addEventListener "todo-added" fun ev => do
  let some ev ← ev.as? CustomEvent | return
  let some title ← (← ev.getDetail).as? Js.String | return
```
-/
def CustomEvent.create (name : Js.String) (detail : Option CustomEvent.Detail := none)
    (bubbles cancelable composed : Bool := false) : DomM CustomEvent := do
  let options ← eventOptions bubbles cancelable composed
  if let some detail := detail then options.set (← JsValue.ofString "detail") detail.toJs
  Internal.createCustomEvent name options

/-- The event a listener receives for a name. A name in `EventMap` gives its own
view, as TypeScript's event maps do. Any other Lean or JavaScript string gives
an `Event`. -/
class EventName {σ : Type} (name : σ) (event : outParam Type) where
  text : RuntimeM Js.String
  narrow : Event → DomM event

instance (priority := low) (name : String) : EventName name Event := ⟨name.toJs, pure⟩
instance (name : Js.String) : EventName name Event := ⟨pure name, pure⟩
instance (name : String) [EventMap name event] [JsHandleView event] [Js.Cast DomM event] :
    EventName name event := ⟨name.toJs, fun event => Internal.narrow "event" (pure name) event.toObjectRef⟩

/-- What a listener for an `event` may take: the event itself, or a base type, as
in TypeScript. A listener that takes an `Event` skips the check. -/
class HandlerArg (event arg : Type) where
  fromEvent : (Event → DomM event) → Event → DomM arg

@[default_instance] instance : HandlerArg event event := ⟨id⟩
instance (priority := high) : HandlerArg event Event := ⟨fun _ => pure⟩
instance (priority := low) [JsHandleView event] [JsHandleView parent] [Js.Extends event parent]
    [base : HandlerArg parent arg] : HandlerArg event arg where
  fromEvent narrow := base.fromEvent fun event => return JsHandleView.unsafeCast (← narrow event)

/-- `for rect in rects do ...` is `for (const rect of rects)`. Unlike in JavaScript, a
custom `Symbol.iterator` is ignored. -/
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
