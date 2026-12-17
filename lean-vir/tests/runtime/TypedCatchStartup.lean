/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public meta import Vir.Attributes
public import Vir

public section

namespace TypedCatchStartup

open Lean.Vir
open scoped Lean.Vir.Js

@[vir_js "test.startup.useIO"] opaque useIO : RuntimeM Bool
@[vir_js "test.startup.original"] opaque original : RuntimeM Js.Any

@[vir_startup] def start : RuntimeM Unit := do
  if ← useIO then throw (IO.userError "startup IO failure")
  throwThe Js.Exception ⟨← original⟩

@[vir_export] def reactCatch (s : Js.String) : React.ReactM Bool := do
  try
    let _ ← Js.JSON.parse s
    return false
  catch _ : Js.Exception =>
    return true

end TypedCatchStartup
