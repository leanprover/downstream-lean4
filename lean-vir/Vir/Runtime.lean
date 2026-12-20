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

/-- Raw rooted JavaScript handle. -/
opaque JsHandle : Type

namespace Js

/-- JavaScript value with an explicitly erased static shape. -/
@[vir_js_interface]
structure Any where
  private mk ::
  handle : JsHandle

@[inline] def Any.unsafeFromHandle (handle : JsHandle) : Any :=
  ⟨handle⟩

end Js

/-- A synchronous throw. The original JS value may even be null or undefined. -/
structure Js.Exception where
  value : Js.Any

/-- Internal EIO error representation shared with the host trampoline. Keep
constructor order and the single owned field per variant in sync with
`wasm/upstream_shim/runtime/call_effect.h`. -/
inductive RuntimeFailure where
  | io (error : IO.Error)
  | js (error : Js.Exception)

/--
Runtime/JavaScript-resource effect.

`RuntimeM` is for host-runtime operations that may allocate or inspect
JavaScript-owned values and mutate VIR runtime bookkeeping. React construction
and hooks use the source-level alias `ReactM`; that name does not enforce render
purity. DOM/root bindings are conventionally labelled `DomM`.
-/
@[expose, irreducible] def RuntimeM (α : Type) : Type :=
  EIO RuntimeFailure α

namespace RuntimeM

/-- Report an escaping JS throw while its handle is live. The Wasm shim
records the original value and returns an IO failure to stop the action. -/
@[extern "vir_runtime_rethrow"]
opaque rethrowNative (handle : @& JsHandle) : IO Empty

/-- Runs a runtime action at an exported IO boundary. Catch JS exceptions
inside the runtime action to recover before returning to IO. -/
def run (action : RuntimeM α) : IO α := by
  unfold RuntimeM at action
  exact do
    match ← action.toIO' with
    | .ok value => return value
    | .error (.io e) => throw e
    | .error (.js e) => nomatch ← rethrowNative e.value.handle

instance : Monad RuntimeM where
  pure value :=
    by
      unfold RuntimeM
      exact pure value
  bind action next :=
    by
      unfold RuntimeM at action
      unfold RuntimeM
      exact action >>= fun value => by
        unfold RuntimeM at next
        exact next value

instance : MonadExceptOf IO.Error RuntimeM where
  throw e := by unfold RuntimeM; exact throw (RuntimeFailure.io e)
  tryCatch action handle := by
    unfold RuntimeM at *
    exact tryCatch action fun
      | .io e => handle e
      | .js e => throw (RuntimeFailure.js e)

instance (priority := low) : MonadExceptOf Js.Exception RuntimeM where
  throw e := by unfold RuntimeM; exact throw (RuntimeFailure.js e)
  tryCatch action handle := by
    unfold RuntimeM at *
    exact tryCatch action fun
      | .js e => handle e
      | .io e => throw (RuntimeFailure.io e)

instance : MonadFinally RuntimeM := by
  unfold RuntimeM
  infer_instance

instance : Nonempty (RuntimeM α) :=
  ⟨throw (IO.userError "empty RuntimeM")⟩

end RuntimeM

/-- Mutable Lean-owned state shared by VIR callbacks. -/
@[expose, irreducible] def RuntimeRef (α : Type) : Type :=
  IO.Ref α

namespace RuntimeRef

/-- Creates a mutable Lean-owned runtime reference. -/
def new (value : α) : RuntimeM (RuntimeRef α) := by
  unfold RuntimeM RuntimeRef
  exact liftM (IO.mkRef value)

/-- Reads a runtime reference. -/
def get (ref : RuntimeRef α) : RuntimeM α := by
  unfold RuntimeRef at ref
  unfold RuntimeM
  exact ref.get

/-- Replaces the contents of a runtime reference. -/
def set (ref : RuntimeRef α) (value : α) : RuntimeM Unit := by
  unfold RuntimeRef at ref
  unfold RuntimeM
  exact ref.set value

/-- Modifies a runtime reference. -/
def modify (ref : RuntimeRef α) (f : α → α) : RuntimeM Unit := by
  unfold RuntimeRef at ref
  unfold RuntimeM
  exact ref.modify f

/-- Modifies a runtime reference and returns a value computed from its previous contents. -/
def modifyGet (ref : RuntimeRef α) (f : α → β × α) : RuntimeM β := by
  unfold RuntimeRef at ref
  unfold RuntimeM
  exact ref.modifyGet f

end RuntimeRef

end Lean.Vir
