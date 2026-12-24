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

/-- Evidence that a value of type `α` is a `Node | string`, so a call that only
reads a list of them can take a `Js.Array α`. TypeScript also lets such an array
stand for a `(Node | string)[]`. VIR does not, because a string pushed through
that second type would then be read back as a node. The definition is hidden, so
only the instances below give this evidence. -/
@[class] def NodeOrText.Item (_α : Type) : Prop := True

instance : NodeOrText.Item Js.String := by unfold NodeOrText.Item; trivial
instance : NodeOrText.Item DOMNode := by unfold NodeOrText.Item; trivial
instance [Js.Extends α parent] [NodeOrText.Item parent] : NodeOrText.Item α := by
  unfold NodeOrText.Item; trivial

/-- An empty array has no element to give its type, so it holds `NodeOrText`. -/
@[default_instance 0] instance : NodeOrText.Item NodeOrText := by
  unfold NodeOrText.Item; trivial

/-- Gives the dynamic object API access to a native dataset. -/
@[inline] def DOMStringMap.toObject (map : DOMStringMap) : Js.Object := JsHandleView.unsafeCast map

end Lean.Vir.Browser
