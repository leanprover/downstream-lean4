/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Js
public import Vir.Browser.Views

public section

namespace Lean.Vir.Browser

/-- A native `subscribe(listener)` function receiving a unary listener and
returning a synchronous unsubscribe function. The cleanup must be able to run
without Lean. Use `signal.subscribe source fun value => ...` to own it. -/
abbrev Subscribe (α : Type) := Js.Function1 (Js.Function1 α Unit) (Js.Function0 Unit)

/-- Browser/DOM effect used by Lean-authored browser code. -/
@[expose, irreducible] def DomM (α : Type) : Type :=
  Lean.Vir.RuntimeM α

namespace DomM

/-- Explicit identity conversion for a browser action used as a generic JS callback body. -/
@[inline] def toRuntime (action : DomM α) : Lean.Vir.RuntimeM α := by
  unfold DomM at action
  exact action

/-- Runs a browser/DOM action from native `IO` code; see `RuntimeM.run`. -/
def run (action : DomM α) : IO α :=
  by
    unfold DomM at action
    exact action.run

instance : Monad DomM where
  pure value :=
    by
      unfold DomM
      exact pure value
  bind action next :=
    by
      unfold DomM at action
      unfold DomM
      exact action >>= fun value => by
        unfold DomM at next
        exact next value

instance : MonadLift Lean.Vir.RuntimeM DomM where
  monadLift action :=
    by
      unfold DomM
      exact action

instance : MonadExceptOf Lean.Vir.Error DomM := by
  unfold DomM
  infer_instance

instance : MonadFinally DomM := by
  unfold DomM
  infer_instance

instance : Nonempty (DomM α) :=
  by
    unfold DomM
    infer_instance

end DomM

/-- The resize observer callback receives its native entries and observer. -/
abbrev ResizeObserverCallback : Type :=
  Js.Function2 (Js.Array ResizeObserverEntry) ResizeObserver Unit

/-- Selects the node arm of a native child replacement argument. -/
@[inline] def NodeOrText.ofNode (node : DOMNode) : NodeOrText := JsHandleView.unsafeCast node

/-- Selects the string arm of a native child replacement argument. -/
@[inline] def NodeOrText.ofString (text : Lean.Vir.Js.String) : NodeOrText :=
  JsHandleView.unsafeCast text

/-- Gives the dynamic object API access to a native dataset. -/
@[inline] def DOMStringMap.toObject (map : DOMStringMap) : Js.Object := JsHandleView.unsafeCast map

/-- Selects the exact native boolean arm. -/
@[inline] def HiddenState.ofJsBool (value : Lean.Vir.Js Bool) : HiddenState :=
  JsHandleView.unsafeCast value

/-- Selects the native boolean arm from a Lean boolean. -/
def HiddenState.ofBool (value : Bool) : DomM HiddenState := do
  return ofJsBool (← JsValue.ofBool value)

/-- Selects the native hidden-until-found state. -/
def HiddenState.untilFound : DomM HiddenState := do
  return JsHandleView.unsafeCast (← JsValue.ofString "until-found")

/-- Selects the native gradient arm. -/
@[inline] def CanvasStyle.ofGradient (value : CanvasGradient) : CanvasStyle :=
  JsHandleView.unsafeCast value

/-- Selects the native pattern arm. -/
@[inline] def CanvasStyle.ofPattern (value : CanvasPattern) : CanvasStyle :=
  JsHandleView.unsafeCast value

/-- Selects the exact native string arm. -/
@[inline] def CanvasStyle.ofJsString (value : Lean.Vir.Js.String) : CanvasStyle :=
  JsHandleView.unsafeCast value

/-- Selects the native HTML canvas arm. -/
@[inline] def CanvasImageSource.ofCanvas (value : HTMLCanvasElement) : CanvasImageSource :=
  JsHandleView.unsafeCast value

@[inline] def CanvasImageSource.ofImage (value : HTMLImageElement) : CanvasImageSource :=
  JsHandleView.unsafeCast value

@[inline] def CanvasImageSource.ofSvgImage (value : SVGImageElement) : CanvasImageSource :=
  JsHandleView.unsafeCast value

@[inline] def CanvasImageSource.ofVideo (value : HTMLVideoElement) : CanvasImageSource :=
  JsHandleView.unsafeCast value

@[inline] def CanvasImageSource.ofBitmap (value : ImageBitmap) : CanvasImageSource :=
  JsHandleView.unsafeCast value

@[inline] def CanvasImageSource.ofOffscreenCanvas (value : OffscreenCanvas) : CanvasImageSource :=
  JsHandleView.unsafeCast value

@[inline] def CanvasImageSource.ofVideoFrame (value : VideoFrame) : CanvasImageSource :=
  JsHandleView.unsafeCast value

end Lean.Vir.Browser
