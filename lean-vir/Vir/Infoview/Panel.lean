/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Infoview.Panel.Generated

public section

namespace Lean.Vir.Infoview

/-- Reads the exact native goals array from the upstream RPC result. -/
def InteractiveGoals.goals (result : @& InteractiveGoals) : RuntimeM (Js.Array InteractiveGoal) := do
  let value ← Js.Object.get result (← JsValue.ofString "goals")
  return JsHandleView.unsafeCast value

end Lean.Vir.Infoview
