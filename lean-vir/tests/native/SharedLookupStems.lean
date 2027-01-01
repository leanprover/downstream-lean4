/-
Copyright (c) 2027 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import tools.GenerateNativeWrappers

open Lean Vir.GeneratePackage Vir.GenerateNativeWrappers

#eval show CoreM Unit from do
  let externs ← IO.ofExcept (resolveNativeExterns (← getEnv))
  IO.ofExcept (validateSharedLookupStems externs)
  let lookup (name : Name) : CoreM NativeExtern := do
    let some ext := externs.find? (·.name == name) | throwError "missing extern {name}"
    return ext
  let reject (reason : String) (group : Array NativeExtern) : CoreM Unit := do
    let .error msg := validateSharedLookupStems group
      | throwError "unexpectedly accepted shared lookup stem with {reason}"
    unless msg.contains reason do
      throwError "expected {reason}, got {msg}"

  -- Restore the raw provider stem to simulate forgetting the proof wrapper override.
  let unary ← lookup `USize.ofNat
  let proof ← lookup `USize.ofNat32
  reject "parameter count 1 vs 2" #[unary, { proof with symbol := unary.symbol }]

  for (a, b) in #[(`String.length, `String.Internal.length), (`UInt8.toNat, `UInt8.toBitVec),
                  (`UInt16.toNat, `UInt16.toBitVec)] do
    let tagged ← lookup a
    let general ← lookup b
    IO.ofExcept (validateSharedLookupStems #[general, tagged])
    reject "result type tobject vs tagged" #[{ tagged with resultType := .tobject },
      { general with resultType := .tagged }]
    reject "result type tagged vs tobject" #[{ tagged with symbol := "other" },
      { general with symbol := "other" }]
    -- Matching just one signature is insufficient, in either registration order.
    let client := { general with name := `Client.extra }
    IO.ofExcept (validateSharedLookupStems #[general, client])
    reject "result type tagged vs tobject" #[tagged, general, client]
    reject "result type tagged vs tobject" #[general, tagged, client]

  let len ← lookup `String.length
  let internal ← lookup `String.Internal.length
  reject "parameter 1 type object vs uint32" #[len, { internal with
    params := internal.params.map fun p => { p with ty := .uint32 } }]
  reject "parameter 1 ownership borrowed vs owned" #[len, { internal with
    params := internal.params.map fun p => { p with borrow := !p.borrow } }]
  reject "result type tagged vs uint32" #[len, { internal with resultType := .uint32 }]
