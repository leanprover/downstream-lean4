/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Host
public meta import Vir.Host

public section

namespace Lean.Vir

private opaque JsHandlePointed : NonemptyType

/-- Raw rooted JavaScript handle. -/
def JsHandle : Type := JsHandlePointed.type

/-- Not an instance, so that an import that should be an effect is not accepted as pure. -/
theorem JsHandle.nonempty : Nonempty JsHandle := JsHandlePointed.property

namespace Js

/-- JavaScript value with an explicitly erased static shape. -/
@[vir_js_interface]
structure Any where
  private mk ::
  handle : JsHandle

@[inline] def Any.unsafeFromHandle (handle : JsHandle) : Any :=
  ⟨handle⟩

end Js

/--
A failure in VIR code: a Lean error, or a value JavaScript threw.

`RuntimeM`, `DomM` and `ReactM` use `Error` as their only error type, so
`try … catch e => …`, `<|>` and `throw e` cover both, as `catch (e)` does in
TypeScript. Create a Lean error with `throw (.new "message")`, the counterpart
of `throw new Error("message")`, and throw a JavaScript value with
`throw (.js value)`.

The Wasm runtime reads this layout. Keep the constructor order and the single
owned field per constructor in sync with
`wasm/upstream_shim/runtime/call_effect.h`.
-/
inductive Error where
  /-- An error raised by Lean code, with its message. -/
  | lean (message : String)
  /-- A thrown JavaScript value, which may be any value, even `null` or
  `undefined`. -/
  | js (value : Js.Any)

/-- A Lean error with `message`, as `new Error(message)` creates in JavaScript. -/
@[inline] def Error.new (message : String) : Error :=
  .lean message

/--
The world token of `RuntimeM`. Only VIR creates one, so an `IO` action cannot
run inside `RuntimeM`: Lean's `IO` file, process and console functions do not
work in the browser. Browser capabilities come from JavaScript bindings.
-/
structure World where
  private mk ::

/--
Runtime/JavaScript-resource effect.

`RuntimeM` is for host-runtime operations that may allocate or inspect
JavaScript-owned values and mutate VIR runtime bookkeeping. It is not `IO`:
its only effects are VIR host calls and `RuntimeRef` state. React construction
and hooks use the source-level alias `ReactM`; that name does not enforce render
purity. DOM/root bindings are conventionally labelled `DomM`.
-/
@[expose, irreducible] def RuntimeM (α : Type) : Type :=
  EST Error World α

namespace RuntimeM

/-- Report an escaping JS throw while its handle is live. The Wasm shim
records the original value and returns an IO failure to stop the action. -/
@[extern "vir_runtime_rethrow"]
opaque rethrowNative (handle : @& JsHandle) : IO Empty

/--
Runs a runtime action from Lean's `IO`: native code, such as a test under
`lake test`, or an `initialize` declaration.

A Lean error becomes an `IO.userError` with the same message. In the Wasm
runtime, an uncaught JavaScript value leaves exports, callbacks, and startup
hooks verbatim, while a failing module initializer retires the runtime with an
`Error` (preserving non-`Error` values as `cause`).
-/
@[noinline, nospecialize]
def run (action : RuntimeM α) : IO α := by
  unfold RuntimeM at action
  let execute : ST.Internal.Void World → EST.Out Error World α := action
  exact fun world =>
    match execute (ST.Internal.Void.mk World.mk) with
    | .ok value _ => .ok value world
    | .error (.lean message) _ => .error (IO.userError message) world
    | .error (.js value) _ =>
      let rethrow : ST.Internal.Void IO.RealWorld → EST.Out IO.Error IO.RealWorld Empty :=
        rethrowNative value.handle
      match rethrow world with
      | .ok impossible _ => nomatch impossible
      | .error error world => .error error world

instance : Monad RuntimeM := by
  unfold RuntimeM
  infer_instance

instance : MonadExceptOf Error RuntimeM := by
  unfold RuntimeM
  infer_instance

instance : MonadFinally RuntimeM := by
  unfold RuntimeM
  infer_instance

instance : Nonempty (RuntimeM α) :=
  ⟨throw (.new "empty RuntimeM")⟩

end RuntimeM

/-- Mutable Lean-owned state shared by VIR callbacks. -/
@[expose, irreducible] def RuntimeRef (α : Type) : Type :=
  ST.Ref World α

namespace RuntimeRef

instance [Nonempty α] : Nonempty (RuntimeRef α) := by
  unfold RuntimeRef
  infer_instance

/-- Creates a mutable Lean-owned runtime reference. -/
def new (value : α) : RuntimeM (RuntimeRef α) := by
  unfold RuntimeM RuntimeRef
  exact liftM (ST.mkRef value : ST World _)

/-- Reads a runtime reference. -/
def get (ref : RuntimeRef α) : RuntimeM α := by
  unfold RuntimeRef at ref
  unfold RuntimeM
  exact liftM (ref.get : ST World _)

/-- Replaces the contents of a runtime reference. -/
def set (ref : RuntimeRef α) (value : α) : RuntimeM Unit := by
  unfold RuntimeRef at ref
  unfold RuntimeM
  exact liftM (ref.set value : ST World _)

/-- Modifies a runtime reference. -/
def modify (ref : RuntimeRef α) (f : α → α) : RuntimeM Unit := by
  unfold RuntimeRef at ref
  unfold RuntimeM
  exact liftM (ref.modify f : ST World _)

/-- Modifies a runtime reference and returns a value computed from its previous contents. -/
def modifyGet (ref : RuntimeRef α) (f : α → β × α) : RuntimeM β := by
  unfold RuntimeRef at ref
  unfold RuntimeM
  exact liftM (ref.modifyGet f : ST World _)

end RuntimeRef

end Lean.Vir
