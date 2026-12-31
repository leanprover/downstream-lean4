/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Browser

namespace InfoviewRequest

open Lean.Vir

/-- Guard each Lean entry while an example request is active. The second
reaction handles rejection of the request and exceptions from `onReply`.
An exception from `onError` rejects the returned native chain. -/
public def handleReply [JsHandleView α] (signal : Browser.AbortSignal) (pending : Js.Promise α)
    (onReply : α → Browser.DomM Unit) (onError : Lean.Vir.Error → Browser.DomM Unit) :
    Browser.DomM (Js.Promise Js.Undefined) := do
  let reply ← Browser.DomM.domCallback onReply
  let handled ← pending.thenVoid (← signal.unlessAborted reply)
  Browser.DomM.onRejected handled onError signal

end InfoviewRequest
