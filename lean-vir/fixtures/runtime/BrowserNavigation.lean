/- Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. -/
module

public import Vir.UI
public meta import Vir.Attributes

public section

namespace Vir.Fixtures.BrowserNavigation

open Lean.Vir Lean.Vir.Browser
open scoped Lean.Vir.Js

@[vir_export] def writeHistory (push : Bool) (state : Js.Any) (url : Js.Nullable Js.String) :
    DomM Js.Any := do
  let history ← (← Window.current).getHistory
  let unused ← js#""
  if push then history.pushState state unused url.toOption
  else history.replaceState state unused url.toOption
  history.getState

@[vir_export] def historyLength : DomM Float := do
  (← (← Window.current).getHistory).getLength

@[vir_export] def go (delta : Float) : DomM Unit := do
  (← (← Window.current).getHistory).go delta

@[vir_export] def back : DomM Unit := do
  (← (← Window.current).getHistory).back

@[vir_export] def forward : DomM Unit := do
  (← (← Window.current).getHistory).forward

@[vir_export] def listenPopState (notify : Js.Function1 Js.Any Unit) : DomM EventListener := do
  let listener ← EventListener.ofLean fun event => do
    let some event ← event.as? PopStateEvent | return
    notify.callVoid (← event.getState)
  (← Window.current).addEventListenerHandle "popstate" listener
  return listener

inductive LocationWrite where
  | hash | href | assign | replace

@[vir_export] def writeLocation (mode : LocationWrite) (value : Js.String) : DomM Unit := do
  let location ← (← Window.current).getLocation
  match mode with
  | .hash => location.setHash value
  | .href => location.setHref value
  | .assign => location.assign value
  | .replace => location.replace value

@[vir_export] def locationParts : DomM (Js.Array Js.String) := do
  let location ← (← Window.current).getLocation
  Js.Array.ofArray #[← location.getHref, ← location.getHash, ← location.getPathname,
    ← location.getSearch, ← location.getOrigin, ← location.getHost, ← location.getHostname,
    ← location.getProtocol, ← location.getPort]

@[vir_export] def isAnchor (value : Js.Any) : DomM Bool := do
  return (← Js.cast? (target := HTMLAnchorElement) value).isSome

@[vir_export] def anchorParts (doc : Document) (element : Element) (href hash : Js.String) :
    DomM (Option (Js.Array Js.String)) := do
  let some anchor ← element.as? HTMLAnchorElement | return none
  anchor.setHref href
  anchor.setHash hash
  let base ← element.getBaseURI
  let url ← URL.create href base
  url.setHash hash
  return some (← Js.Array.ofArray #[← doc.getBaseURI, base,
    ← anchor.getHref, ← anchor.getHash, ← anchor.getPathname,
    ← anchor.getSearch, ← anchor.getOrigin, ← anchor.getHost, ← anchor.getHostname,
    ← anchor.getProtocol, ← anchor.getPort, ← url.getHref, ← url.getHash, ← url.getPathname,
    ← url.getSearch, ← url.getOrigin, ← url.getHost, ← url.getHostname, ← url.getProtocol, ← url.getPort])

@[vir_export] def firstIndex (text search : Js.String) : RuntimeM (Option Nat) :=
  text.indexOf search

@[vir_export] def lastIndex (text search : Js.String) : RuntimeM (Option Nat) :=
  text.lastIndexOf search

@[vir_export] def split (text separator : Js.String) : RuntimeM (Js.Array Js.String) :=
  text.split separator

@[vir_export] def replace (text search replacement : Js.String) :
    RuntimeM (Js.Array Js.String) := do
  Js.Array.ofArray #[← text.replace search replacement, ← text.replaceAll search replacement]

@[vir_export] def encode (text : Js.String) : RuntimeM Js.String :=
  Js.encodeURIComponent text

@[vir_export] def decode (text : Js.String) : RuntimeM Js.String :=
  Js.decodeURIComponent text

@[vir_export] def callMethod (receiver : Js.Any) (key : Js.String) (args : Js.Array Js.Any) :
    RuntimeM Js.Any :=
  Js.Object.callMethod receiver key args

@[vir_export] def onSettled (promise : Js.Promise Js.Any)
    (fulfilled rejected : Js.Function1 Js.Any Unit) : DomM (Js.Promise Js.Undefined) :=
  DomM.onSettled promise (fun value => fulfilled.callVoid value)
    (fun error => do rejected.callVoid (← error.toJs))

@[vir_export] def onSettledWithSignal (promise : Js.Promise Js.Any)
    (signal : AbortSignal)
    (fulfilled rejected : Js.Function1 Js.Any Unit) : DomM (Js.Promise Js.Undefined) :=
  DomM.onSettled promise (signal := signal)
    (fun value => fulfilled.callVoid value)
    (fun error => do rejected.callVoid (← error.toJs))

@[vir_export] def onSettledThrowing (promise : Js.Promise Js.Any)
    (signal : Option AbortSignal) (throwFromFulfilled : Bool)
    (thrown : Js.Any) (rejected : Js.Function1 Js.Any Unit) : DomM (Js.Promise Js.Undefined) :=
  DomM.onSettled promise (signal := signal)
    (fun _ => if throwFromFulfilled then throw (.js thrown) else pure ())
    (fun error => do
      rejected.callVoid (← error.toJs)
      if !throwFromFulfilled then throw (.js thrown))

@[vir_export] def onRejected (handled : Js.Promise Js.Undefined)
    (signal : AbortSignal) (recover : Js.Function1 Js.Any Unit) : DomM (Js.Promise Js.Undefined) :=
  DomM.onRejected handled (fun error => do recover.callVoid (← error.toJs)) (signal := signal)

@[vir_export] def makeAction (callback : Js.Function0 Unit) : DomM (Js.Function0 Unit) :=
  DomM.domAction (Js.Function.call0Void callback)

@[vir_export] def addEscapeLayer (signal : AbortSignal) (preventDefault : Bool)
    (allowEscape : Bool) (onDismiss : Js.Function1 Js.String Unit) : DomM (Js.Function0 Unit) := do
  let doc ← Document.current
  let layer ← UI.addDismissLayer doc signal (fun
      | .escape event => do
        if preventDefault then event.preventDefault
        onDismiss.callVoid (← js#"escape")
      | .outside _ => do onDismiss.callVoid (← js#"outside"))
    (onEscape := fun _ => pure allowEscape)
  DomM.domAction layer.remove

@[vir_export] def addOutsideLayer (signal : AbortSignal) (container : Element)
    (focusTarget : Js.Nullable HTMLElement)
    (onDismiss : Js.Function1 Js.String Unit) : DomM (Js.Function0 Unit) := do
  let doc ← Document.current
  let layer ← UI.addDismissLayer doc signal (fun
      | .escape _ => do
        if let some target := Js.Nullable.toOption focusTarget then target.focus
        onDismiss.callVoid (← js#"escape")
      | .outside _ => do onDismiss.callVoid (← js#"outside"))
    (onOutside := fun event => do
      let some target ← (← event.getTarget).as? Element | return false
      return !(← DOMNode.contains container target))
  DomM.domAction layer.remove

@[vir_export] def addAbortDuringLayer (controller : AbortController) (onEscapeTrigger : Bool)
    (onDismiss : Js.Function0 Unit) : DomM (Js.Function0 Unit) := do
  let doc ← Document.current
  let layer ← UI.addDismissLayer doc (← controller.getSignal) (fun _ => onDismiss.callVoid)
    (onEscape := fun _ => do
      if onEscapeTrigger then controller.abort
      return onEscapeTrigger)
    (onOutside := fun _ => do
      if !onEscapeTrigger then controller.abort
      return !onEscapeTrigger)
  DomM.domAction layer.remove

@[vir_export] def addSelfRemoveLayer (signal : AbortSignal) (onEscapeTrigger : Bool)
    (onDismiss : Js.Function0 Unit) : DomM (Js.Function0 Unit) := do
  let doc ← Document.current
  let handleRef ← RuntimeRef.new (none : Option UI.DismissLayer)
  let layer ← UI.addDismissLayer doc signal (fun _ => onDismiss.callVoid)
    (onEscape := fun _ => do
      if onEscapeTrigger then
        if let some h ← handleRef.get then h.remove
      return onEscapeTrigger)
    (onOutside := fun _ => do
      if !onEscapeTrigger then
        if let some h ← handleRef.get then h.remove
      return !onEscapeTrigger)
  handleRef.set (some layer)
  DomM.domAction layer.remove

@[vir_export] def addThrowingLayer (signal : AbortSignal) (throwInPredicate : Bool)
    (focusTarget : Js.Nullable HTMLElement)
    (onDismiss : Js.Function1 Js.String Unit) : DomM (Js.Function0 Unit) := do
  let doc ← Document.current
  let shouldThrow ← RuntimeRef.new true
  let layer ← UI.addDismissLayer doc signal (fun
      | .escape _ => do
        if let some target := Js.Nullable.toOption focusTarget then target.focus
        if !throwInPredicate && (← shouldThrow.get) then
          shouldThrow.set false
          throw (.new "dismiss boom")
        onDismiss.callVoid (← js#"escape")
      | .outside _ => do onDismiss.callVoid (← js#"outside"))
    (onEscape := fun _ => do
      if throwInPredicate && (← shouldThrow.get) then
        shouldThrow.set false
        if let some target := Js.Nullable.toOption focusTarget then target.focus
        throw (.new "predicate boom")
      return true)
    (onOutside := fun _ => pure true)
  DomM.domAction layer.remove

end Vir.Fixtures.BrowserNavigation
