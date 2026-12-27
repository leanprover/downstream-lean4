/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Lean
import Vir.GeneratePackage

open Lean Vir.GeneratePackage

run_cmd do
  if (← getEnv).contains `Lean.IR.LitVal.float && (← getEnv).contains `Lean.IR.LitVal.float32 then
    Lean.Elab.Command.elabCommand (← `(
      #eval show IO Unit from do
        let f64Bits : UInt64 := 0x3ff3be76c8b43958
        let f32Bits : UInt32 := 0xbf800000
        match emitExpr (.lit (.float f64Bits)) |>.run {} with
        | .ok (_, state) =>
          let expected : ByteArray := ⟨#[
            UInt8.ofNat PackageIRTags.exprLit,
            UInt8.ofNat PackageIRTags.litFloat,
            0x58, 0x39, 0xb4, 0xc8, 0x76, 0xbe, 0xf3, 0x3f
          ]⟩
          if state.bytes != expected then
            throw <| IO.userError s!"unexpected Float literal encoding: {state.bytes.toList}"
        | .error err => throw <| IO.userError s!"Float literal emission failed: {err}"
        match emitExpr (.lit (.float32 f32Bits)) |>.run {} with
        | .ok (_, state) =>
          let expected : ByteArray := ⟨#[
            UInt8.ofNat PackageIRTags.exprLit,
            UInt8.ofNat PackageIRTags.litFloat32,
            0x00, 0x00, 0x80, 0xbf
          ]⟩
          if state.bytes != expected then
            throw <| IO.userError s!"unexpected Float32 literal encoding: {state.bytes.toList}"
        | .error err => throw <| IO.userError s!"Float32 literal emission failed: {err}"
        IO.println "float literal emission passed"))
