/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Lean
import Vir.GeneratePackage

open Lean Vir.GeneratePackage

run_cmd do
  if (← getEnv).contains `Lean.IR.LitVal.byteArray then
    Lean.Elab.Command.elabCommand (← `(
      #eval show IO Unit from do
        let bytes : ByteArray := ⟨#[1, 2, 255]⟩
        match emitExpr (.lit (.byteArray bytes)) |>.run {} with
        | .error "unsupported IR literal in the VIR package format" =>
          IO.println "byte array literal rejection passed"
        | _ => throw <| IO.userError "expected an unsupported IR literal error"))
