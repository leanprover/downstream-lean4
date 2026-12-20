/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Js.Types

public section

namespace Lean.Vir.Infoview

/-- Exact position-specific infoview RPC session object. -/
@[vir_js_interface]
structure RpcSession extends Js.ObjectRef where
  private mk ::

@[inline] def RpcSession.unsafeFromHandle (handle : JsHandle) : RpcSession :=
  ⟨Js.ObjectRef.unsafeFromHandle handle⟩

@[inline] instance : JsHandleView RpcSession where
  toHandle := fun value => value.handle
  unsafeFromHandle := RpcSession.unsafeFromHandle

@[inline] instance : CoeOut RpcSession Js.ObjectRef where
  coe := RpcSession.toObjectRef

/-- Exact infoview `ClientRequestOptions`, including its native AbortSignal. -/
@[vir_js_interface]
structure ClientRequestOptions extends Js.ObjectRef where
  private mk ::

@[inline] def ClientRequestOptions.unsafeFromHandle (handle : JsHandle) : ClientRequestOptions :=
  ⟨Js.ObjectRef.unsafeFromHandle handle⟩

@[inline] instance : JsHandleView ClientRequestOptions where
  toHandle := fun value => value.handle
  unsafeFromHandle := ClientRequestOptions.unsafeFromHandle

@[inline] instance : CoeOut ClientRequestOptions Js.ObjectRef where
  coe := ClientRequestOptions.toObjectRef

end Lean.Vir.Infoview
