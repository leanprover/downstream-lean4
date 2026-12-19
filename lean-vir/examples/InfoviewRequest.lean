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
    (onReply : α → RuntimeM Unit) (onError : Js.Any → RuntimeM Unit) :
    RuntimeM (Js.Promise Js.Undefined) := do
  let reply ← Js.Function.ofLeanVoid onReply
  let handled ← Js.Promise.thenVoid pending (← Js.Function.unlessAborted signal reply)
  let ignore ← Js.Function.ofLeanVoid fun (_ : Js.Undefined) => pure ()
  let fail ← Js.Function.ofLeanVoid onError
  Js.Promise.thenVoidWithRejection handled
    (← Js.Function.unlessAborted signal ignore) (← Js.Function.unlessAborted signal fail)

end InfoviewRequest
