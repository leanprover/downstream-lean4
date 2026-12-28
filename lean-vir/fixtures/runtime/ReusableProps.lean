/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Vir.Js
public meta import Vir.Attributes

public section

namespace Vir.Fixtures.ReusableProps

open Lean.Vir

@[vir_export] def repeated (count : Nat) : RuntimeM (Js.Array Js.Object) := do
  let keyKey ← Js.Object.Key.fromString "key"
  let classNameKey ← Js.Object.Key.fromString "className"
  let indexKey ← Js.Object.Key.fromString "data-index"
  let className ← "token".toJs
  let indices ← Js.Number.IndexTable.create 16
  let result ← Js.Array.empty
  for index in [:count] do
    let props ← Js.Object.empty
    let smallIndex : Fin 16 := ⟨index % 16, Nat.mod_lt _ (by decide)⟩
    let value := indices.get smallIndex
    keyKey.set props value
    indexKey.set props value
    classNameKey.set props className
    Js.Construction.element result props
  return result

@[vir_export] def outOfRange : RuntimeM Bool := do
  let indices ← Js.Number.IndexTable.create 2
  return (indices.get? 1).isSome && (indices.get? 2).isNone

end Vir.Fixtures.ReusableProps
