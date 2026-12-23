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

namespace EventTarget

open scoped Lean.Vir.Js

/-- Register the exact listener. Pass a native signal to have the browser remove
it on abort. As in JavaScript, repeating the same event, listener and capture
does not create a second registration or change its signal. -/
@[inline] def addEventListener (target : @& EventTarget) (event : @& Js.String)
    (listener : @& EventListener) (capture : Bool := false)
    (signal : Option AbortSignal := none) : DomM Unit := do
  let flag ← JsValue.ofBool capture
  let options ← match signal with
    | none => pure (Js.erase flag)
    | some signal => do
      pure (Js.erase (← js%{ "capture" := flag, "signal" := signal }))
  Internal.addEventListener target event listener options

/-- Removes the exact listener registered with the same event name and capture flag. -/
@[inline] def removeEventListener (target : @& EventTarget) (event : @& Js.String)
    (listener : @& EventListener) (capture : Bool := false) : DomM Unit :=
  Internal.removeEventListener target event listener capture

end EventTarget

/-- A direct Lean listener guarded against retirement before provider teardown.
The guarded function still implements the native one-argument EventListener ABI. -/
@[inline] def Internal.guardedListener (signal : AbortSignal) (action : Event → DomM Unit) :
    DomM EventListener := do
  let callback ← signal.unlessAborted (← DomM.domCallback action)
  return JsHandleView.unsafeCast callback

open scoped Lean.Vir.Js in
/-- Follow both elements and the anchor's window until cancellation.
The caller chooses when to position initially. An already aborted signal
skips observation without accessing either element. -/
def Element.observeGeometry (anchor popup : Element) (update : DomM Unit)
    (signal : AbortSignal) : DomM Unit := do
  if ← signal.aborted then return
  let view ← Internal.observeResizeUntilAbort signal (← js#[anchor, popup]) update
  let listener ← Internal.guardedListener signal fun _ => update
  view.toEventTarget.addEventListener (← js#"resize") listener (signal := signal)
  view.toEventTarget.addEventListener (← js#"scroll") listener true signal

namespace Event

/--
Returns the event target as a DOM element when the target is an element.

The returned element follows ordinary JavaScript reachability. VIR likewise
does not invalidate the event after callback return; its practical validity
follows browser semantics.

Reference: [MDN `Event.target`](https://developer.mozilla.org/en-US/docs/Web/API/Event/target).
-/
def targetOption (event : @& Event) : DomM (Option Element) := do
  let some target := Js.Nullable.toOption (← getTarget event) | return none
  target.as? Element

/--
Returns the current event target as a DOM element when the current target is an
element.

The returned element follows ordinary JavaScript reachability. The browser
normally exposes `currentTarget` only while its handler runs; VIR adds no
stronger event lifetime.

Reference: [MDN `Event.currentTarget`](https://developer.mozilla.org/en-US/docs/Web/API/Event/currentTarget).
-/
def currentTargetOption (event : @& Event) : DomM (Option Element) := do
  let some target := Js.Nullable.toOption (← getCurrentTarget event) | return none
  target.as? Element

/--
Returns the current input element for an input-like event.

This checks `currentTarget` first and falls back to `target` only when the
current target is not an element.
-/
def inputElement? (event : @& Event) : DomM (Option HTMLInputElement) := do
  match ← currentTargetOption event with
  | some element => element.as? HTMLInputElement
  | none =>
      let some element ← targetOption event | return none
      element.as? HTMLInputElement

end Event

end Lean.Vir.Browser

namespace Lean.Vir.Js.Function

export Lean.Vir.Browser.AbortSignal (unlessAborted)

end Lean.Vir.Js.Function
