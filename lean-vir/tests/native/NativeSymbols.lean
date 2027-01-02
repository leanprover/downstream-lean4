/-
Copyright (c) 2027 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import tools.GenerateNativeWrappers

open Lean Vir.GeneratePackage Vir.GenerateNativeWrappers

#eval show CoreM Unit from do
  let env ← getEnv
  let externs ← IO.ofExcept (resolveNativeExterns env)
  let check := validateNativeSymbols env
  let asClient (ext : NativeExtern) : NativeExtern :=
    { ext with toNativeExternSpec := .client `Client.extra }
  IO.ofExcept (check externs)
  let lookup (name : Name) : CoreM NativeExtern := do
    let some ext := externs.find? (·.name == name) | throwError "missing extern {name}"
    return ext
  let reject (reason : String) (group : Array NativeExtern) : CoreM Unit := do
    let .error msg := check group
      | throwError "unexpectedly accepted native declarations with {reason}"
    unless msg.contains reason do
      throwError "expected {reason}, got {msg}"

  -- The two adapters have distinct arities but call the same unary provider.
  let unary ← lookup `USize.ofNat
  let proof ← lookup `USize.ofNat32
  unless unary.symbol == proof.symbol && unary.params.size == 1 && proof.params.size == 2 &&
      lookupStem env unary != lookupStem env proof do
    throwError "expected distinct adapters for one provider"
  let duplicate := { proof with generateBoxedWrapper := false, symbol := lookupStem env unary }
  reject "share lookup stem" #[unary, duplicate]
  let slot ← lookup `ByteArray.empty
  reject "unsupported native constant" #[{ unary with params := #[] }]
  reject "unsupported native constant" #[{ slot with symbol := "demo_provider" }]
  reject "unsupported native constant" #[{ slot with resultType := .uint32 }]

  -- A consistent stem/target pair can still point at the wrong declaration.
  -- Ask the compiler for each boxed declaration's name independently of lookupTarget.
  let rows := Std.HashSet.ofList (((← generatedRegistry externs).splitOn "\n").map
    fun row => (row.trimAsciiEnd.dropSuffix "\\").trimAscii.toString)
  for ext in wrapperExterns externs do
    let stem := getSymbolStem env ext.name
    let target := getSymbolStem env (Compiler.LCNF.mkBoxedName ext.name)
    let row := s!"X(\"{Vir.nameKey ext.name}\", \"{stem}\", {target})"
    unless rows.contains row do
      throwError "expected native registry row {row}"
  let manifest : Vir.ClientNativeExternManifest :=
    { modules := #[], externs := #[`Client.extra, `Client.other], providerSources := #[] }
  let first := asClient unary
  let second := { first with name := `Client.other }
  let .error _ := generatedProviderSymbols manifest #[second, first]
    | throwError "unexpectedly accepted reordered client externs"
  reject "parameter count 1 vs 2" #[unary, { proof with params := unary.params ++ unary.params }]

  for (a, b) in #[(`String.length, `String.Internal.length), (`UInt8.toNat, `UInt8.toBitVec),
                  (`UInt16.toNat, `UInt16.toBitVec)] do
    let tagged ← lookup a
    let general ← lookup b
    IO.ofExcept (check #[general, tagged])
    -- Matching just one signature is insufficient, in either registration order.
    let client := asClient general
    IO.ofExcept (check #[general, client])
    reject "result type tagged vs tobject" #[tagged, general, client]
    reject "result type tagged vs tobject" #[general, tagged, client]
    reject "result type tobject vs tagged" #[client, tagged]

  let len ← lookup `String.length
  let internal ← lookup `String.Internal.length
  reject "parameter 1 type object vs uint32" #[len, { internal with
    params := internal.params.map fun p => { p with ty := .uint32 } }]
  reject "parameter 1 ownership borrowed vs owned" #[len, { internal with
    params := internal.params.map fun p => { p with borrow := !p.borrow } }]
  reject "result type tagged vs uint32" #[len, { internal with resultType := .uint32 }]
  let pos ← lookup `String.Pos.set
  for name in #[`String.Pos.Raw.set, `String.set] do
    let alias ← lookup name
    unless alias.symbol == pos.symbol && lookupStem env alias != lookupStem env pos do
      throwError "expected a distinct adapter for {name} sharing the String.Pos.set provider"
    IO.ofExcept (check #[alias, pos])
    IO.ofExcept (check #[pos, alias])
    reject "parameter 2 ownership" #[pos, asClient alias]
  let raw ← lookup `String.Pos.Raw.set
  reject "parameter 2 ownership" #[pos, { raw with name := `Other.set }]
  reject "parameter 2 ownership" #[{ pos with symbol := "other" }, { raw with symbol := "other" }]
  reject "parameter 1 ownership" #[pos, { raw with
    params := raw.params.modify 0 fun p => { p with borrow := !p.borrow } }]
