/- Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. -/
module

public meta import Vir.Compiler.Interface.JsonSafeWriter

public section

inductive ProofEnum : Prop where
  | left
  | right

abbrev PredSort := Prop
inductive AliasedProofEnum : PredSort where
  | left
  | right

abbrev DataSort := Type
inductive AliasedDataEnum : DataSort where
  | left
  | right

open Lean Vir.Interface

run_elab do
  for type in #[mkConst ``True, mkConst ``PUnit [.zero], mkConst ``ProofEnum,
      mkConst ``AliasedProofEnum] do
    let .error _ ← interfaceType type
      | throwError "Prop must be rejected before writer preparation"
    let writerName := `proofWriter
    let rejected ← try
      JsonSafeWriter.generate writerName type
      pure false
    catch _ => pure true
    unless rejected && !(← getEnv).contains writerName do
      throwError "Prop writer emitted a declaration"
  JsonSafeWriter.generate `dataWriter (mkConst ``AliasedDataEnum)
  unless (← getEnv).contains `dataWriter do
    throwError "Type-valued enum writer declaration missing"
