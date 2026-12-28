/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Vir.Package.JsonSafe
public import Lean
import Vir.Compiler.Interface.JsonSafeWriter

public section

open Lean Elab Command

namespace Vir.Interface.JsonSafeDeriving

/-- The shared handler used by the pure and browser codecs. Each instance has
a private generated implementation and inherits Lean's deriving visibility. -/
def deriveClosed (className : Name) (generate : Name → Expr → TermElabM Unit) :
    DerivingHandler := fun names => do
  if names.isEmpty then return false
  for name in names do
    -- Allow generation of the private implementation inside a public section.
    let cmd ← liftTermElabM <| withoutExporting do
      let reject : TermElabM Unit :=
        throwError "deriving {className} requires a closed Type-0 target; use a monomorphic type or generate a codec for a closed application"
      let type ← Meta.mkConstWithFreshMVarLevels name
      unless ← Meta.isDefEq (← Meta.inferType type) (.sort (.succ .zero)) do reject
      let type ← instantiateMVars type
      if type.hasMVar then reject
      let helper ← withDeclNameForAuxNaming (privateToUserName name) <|
        Term.mkAuxName (Name.mkSimple s!"_{className.getString!}")
      generate helper type
      let implementation := mkCIdent (mkPrivateName (← getEnv) helper)
      -- Lean normally exposes data instance bodies, which would expose this helper.
      `(command| @[no_expose] instance : $(mkCIdent className) $(mkCIdent name) :=
          ⟨$implementation⟩)
    elabCommand cmd
  return true

initialize
  registerDerivingHandler ``Vir.ToJsonSafe <|
    deriveClosed ``Vir.ToJsonSafe JsonSafeWriter.generateInstance

end Vir.Interface.JsonSafeDeriving
