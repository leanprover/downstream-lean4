/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Js
public import Vir.Browser.Generated

public section

namespace Lean.Vir.Browser

/-- Use ordinary JavaScript predicates in DOM code, with DOM-specific casts taking precedence. -/
instance (priority := low) [JsHandleView α] [Js.Cast RuntimeM α] : Js.Cast DomM α where
  expected := Js.Cast.expected (m := RuntimeM) (target := α)
  check value := liftM (Js.Cast.check (m := RuntimeM) (target := α) value)

namespace DomM

/-- Creates a native one-argument callback that runs a DOM action. -/
@[inline] def domCallback [JsHandleView α] (action : α → DomM Unit) :
    DomM (Js.Function1 α Unit) :=
  Js.Function.ofLeanVoid fun value => (action value).toRuntime

/-- Creates a native zero-argument callback that runs a DOM action. -/
@[inline] def domAction (action : DomM Unit) : DomM (Js.Function0 Unit) :=
  Js.Function.ofLean0Void action.toRuntime

/-- Runs the selected DOM callback when the input Promise settles and returns the native chain. -/
@[inline] def onSettled [JsHandleView α] (promise : Js.Promise α)
    (onFulfilled : α → DomM Unit) (onRejected : Js.Any → DomM Unit) :
    DomM (Js.Promise Js.Undefined) := do
  promise.thenVoidWithRejection (← domCallback onFulfilled) (← domCallback onRejected)

/-- Runs a DOM action on fulfillment and resolves the native chain with its value. -/
@[inline] def thenValue [JsHandleView α] [JsHandleView β] (promise : Js.Promise α)
    (onFulfilled : α → DomM β) : DomM (Js.Promise β) := do
  promise.thenValue (← Js.Function.ofLean fun value => (onFulfilled value).toRuntime)

/-- Runs a DOM action on fulfillment and adopts its returned Promise. -/
@[inline] def thenPromise [JsHandleView α] (promise : Js.Promise α)
    (onFulfilled : α → DomM (Js.Promise β)) : DomM (Js.Promise β) := do
  promise.thenPromise (← Js.Function.ofLean fun value => (onFulfilled value).toRuntime)

/-- Runs a DOM action on fulfillment and resolves the chain with undefined. -/
@[inline] def thenVoid [JsHandleView α] (promise : Js.Promise α)
    (onFulfilled : α → DomM Unit) : DomM (Js.Promise Js.Undefined) := do
  promise.thenVoid (← domCallback onFulfilled)

/-- Handles the native rejection in a DOM action and adopts its returned Promise. -/
@[inline] def catchPromise (promise : Js.Promise α)
    (onRejected : Js.Any → DomM (Js.Promise α)) : DomM (Js.Promise α) := do
  promise.catchPromise (← Js.Function.ofLean fun reason => (onRejected reason).toRuntime)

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

namespace DOMNode

/-- Tests whether the parent is the child itself or contains it as a descendant. -/
@[inline] def contains [CoeOTC α DOMNode] (parent : @& DOMNode) (child : α) : DomM Bool :=
  containsNullable parent (Js.Nullable.ofJs (child : DOMNode))

/-- Appends the child and returns the same native value at its original subtype. -/
@[inline] def appendChild [CoeOTC α DOMNode] (parent : DOMNode) (child : α) : DomM α := do
  discard <| Internal.appendChild parent child
  return child

/-- Removes the child and returns the same native value at its original subtype. -/
@[inline] def removeChild [CoeOTC α DOMNode] (parent : DOMNode) (child : α) : DomM α := do
  discard <| Internal.removeChild parent child
  return child

/-- Inserts the child before the given node or at the end for native null. -/
@[inline] def insertBefore [CoeOTC α DOMNode] (parent : DOMNode) (child : α)
    (before : Js.Nullable DOMNode) : DomM α := do
  discard <| Internal.insertBefore parent child before
  return child

end DOMNode

namespace KeyboardEvent

/-- Checks whether an event is a keyboard event without changing its JavaScript identity. -/
def fromEvent
    (event : @& Event) :
    DomM (Option (KeyboardEvent)) := do
  return Lean.Vir.Js.Nullable.toOption (← fromEventNullable event)

end KeyboardEvent

/-- Narrows an event to `MouseEvent`, preserving its native identity. -/
@[inline] def MouseEvent.fromEvent (event : @& Event) : DomM (Option MouseEvent) := do
  return Js.Nullable.toOption (← MouseEvent.fromEventNullable event)

/-- Narrows an event to `FocusEvent`, preserving its native identity. -/
@[inline] def FocusEvent.fromEvent (event : @& Event) : DomM (Option FocusEvent) := do
  return Js.Nullable.toOption (← FocusEvent.fromEventNullable event)

/-- Narrows an event to `PointerEvent`, preserving its native identity. -/
@[inline] def PointerEvent.fromEvent (event : @& Event) : DomM (Option PointerEvent) := do
  return Js.Nullable.toOption (← PointerEvent.fromEventNullable event)

/-- Narrows an event to `WheelEvent`, preserving its native identity. -/
@[inline] def WheelEvent.fromEvent (event : @& Event) : DomM (Option WheelEvent) := do
  return Js.Nullable.toOption (← WheelEvent.fromEventNullable event)

/-- Narrows a window event to its exact native session history event. -/
@[inline] def PopStateEvent.fromEvent (event : @& Event) : DomM (Option PopStateEvent) := do
  return Js.Nullable.toOption (← PopStateEvent.fromEventNullable event)

/-- Narrows an element to `HTMLElement`, preserving its native identity. -/
@[inline] def HTMLElement.fromElement (element : @& Element) : DomM (Option HTMLElement) := do
  return Js.Nullable.toOption (← HTMLElement.fromElementNullable element)

/-- Narrows an element to `HTMLDetailsElement`, preserving its native identity. -/
@[inline] def HTMLDetailsElement.fromElement (element : @& Element) : DomM (Option HTMLDetailsElement) := do
  return Js.Nullable.toOption (← HTMLDetailsElement.fromElementNullable element)

/-- Narrows an element to `SVGElement`, preserving its native identity. -/
@[inline] def SVGElement.fromElement (element : @& Element) : DomM (Option SVGElement) := do
  return Js.Nullable.toOption (← SVGElement.fromElementNullable element)

/-- Narrows an SVG element to its native geometry interface. -/
@[inline] def SVGGraphicsElement.fromSVGElement (element : @& SVGElement) :
    DomM (Option SVGGraphicsElement) := do
  return Js.Nullable.toOption (← SVGGraphicsElement.fromSVGElementNullable element)

/-- Narrows an SVG element to the native root SVG interface. -/
@[inline] def SVGSVGElement.fromSVGElement (element : @& SVGElement) :
    DomM (Option SVGSVGElement) := do
  return Js.Nullable.toOption (← SVGSVGElement.fromSVGElementNullable element)

namespace EventTarget

/-- Registers the exact listener with the chosen capture flag. -/
@[inline] def addEventListener (target : @& EventTarget) (event : @& Js.String)
    (listener : @& EventListener) (capture : Bool := false) : DomM Unit :=
  Internal.addEventListener target event listener capture

/-- Removes the exact listener registered with the same event name and capture flag. -/
@[inline] def removeEventListener (target : @& EventTarget) (event : @& Js.String)
    (listener : @& EventListener) (capture : Bool := false) : DomM Unit :=
  Internal.removeEventListener target event listener capture

/-- Narrows an exact `EventTarget` to `Element` without changing its JavaScript identity. -/
def asElement
    (target : @& EventTarget) :
    DomM (Option (Element)) := do
  return Lean.Vir.Js.Nullable.toOption (← asElementNullable target)

end EventTarget

namespace Event

/--
Returns the event target as a DOM element when the target is an element.

The returned element follows ordinary JavaScript reachability. VIR likewise
does not invalidate the event after callback return; its practical validity
follows browser semantics.

Reference: [MDN `Event.target`](https://developer.mozilla.org/en-US/docs/Web/API/Event/target).
-/
def targetOption (event : @& Event) : DomM (Option (Element)) := do
  match Lean.Vir.Js.Nullable.toOption (← getTarget event) with
  | none => pure none
  | some target => EventTarget.asElement target

/--
Returns the current event target as a DOM element when the current target is an
element.

The returned element follows ordinary JavaScript reachability. The browser
normally exposes `currentTarget` only while its handler runs; VIR adds no
stronger event lifetime.

Reference: [MDN `Event.currentTarget`](https://developer.mozilla.org/en-US/docs/Web/API/Event/currentTarget).
-/
def currentTargetOption (event : @& Event) : DomM (Option (Element)) := do
  match Lean.Vir.Js.Nullable.toOption (← getCurrentTarget event) with
  | none => pure none
  | some target => EventTarget.asElement target

end Event

namespace ElementCSSInlineStyle

/--
Checks whether an element implements `ElementCSSInlineStyle` without changing
its JavaScript identity.
-/
def fromElement
    (element : @& Element) :
    DomM (Option (ElementCSSInlineStyle)) := do
  return Lean.Vir.Js.Nullable.toOption (← fromElementNullable element)

end ElementCSSInlineStyle

namespace Element

/-- Checks whether an erased JavaScript value is a browser `Element`. -/
def fromAny (value : @& Lean.Vir.Js.Any) : DomM (Option (Element)) := do
  return Lean.Vir.Js.Nullable.toOption (← fromAnyNullable value)

instance : Lean.Vir.Js.Cast DomM (Element) where
  expected := "Element"
  check := fromAny

end Element

/-- Narrows an element to an anchor, preserving its native identity. -/
@[inline] def HTMLAnchorElement.fromElement (element : @& Element) :
    DomM (Option HTMLAnchorElement) := do
  return Js.Nullable.toOption (← HTMLAnchorElement.fromElementNullable element)

instance : Lean.Vir.Js.Cast DomM HTMLAnchorElement where
  expected := "HTMLAnchorElement"
  check value := do
    let some element ← Element.fromAny value | return none
    HTMLAnchorElement.fromElement element

namespace HTMLInputElement

/--
Narrows a generic DOM element to an `HTMLInputElement` when possible.

In a browser this returns `some` exactly when the element is an
`HTMLInputElement`. Non-browser runtimes must supply an explicit DOM host.

Reference: [MDN `HTMLInputElement`](https://developer.mozilla.org/en-US/docs/Web/API/HTMLInputElement).
-/
def fromElement (element : @& Element) : DomM (Option (HTMLInputElement)) := do
  return Lean.Vir.Js.Nullable.toOption (← fromElementNullable element)

end HTMLInputElement

namespace HTMLCanvasElement

/-- Narrows a generic DOM element to an `HTMLCanvasElement`. -/
def fromElement
    (element : @& Element) :
    DomM (Option (HTMLCanvasElement)) := do
  return Lean.Vir.Js.Nullable.toOption (← fromElementNullable element)

end HTMLCanvasElement

namespace Event

/--
Returns the current input element for an input-like event.

This checks `currentTarget` first, then falls back to `target`, and narrows the
element with `HTMLInputElement.fromElement`.
-/
def inputElement? (event : @& Event) : DomM (Option (HTMLInputElement)) := do
  match ← currentTargetOption event with
  | some element => HTMLInputElement.fromElement element
  | none =>
      match ← targetOption event with
      | none => pure none
      | some element => HTMLInputElement.fromElement element

end Event

end Lean.Vir.Browser

namespace Lean.Vir.Js.Function

export Lean.Vir.Browser.AbortSignal (unlessAborted)

end Lean.Vir.Js.Function
