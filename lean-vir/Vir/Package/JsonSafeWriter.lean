/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Lean.Data.Json.Printer
public section
namespace Vir.JsonSafeWriter

/-- Canonical protocol formatting, independent of application display instances. -/
def nat (value : Nat) (out : String) : String :=
  out ++ Lean.Json.renderString (Nat.repr value)

def int (value : Int) (out : String) : String :=
  out ++ Lean.Json.renderString (Int.repr value)

def unsigned (value : Nat) (out : String) : String := out ++ Nat.repr value

/-- Internal runtime support for generated writers. This streams one sequence
into the output accumulator without constructing a Lean.Json value graph. -/
def array (write : α → String → String) (values : Array α) (out : String) : String := Id.run do
  let mut out := out ++ "["
  let mut first := true
  for value in values do
    if !first then out := out ++ ","
    out := write value out
    first := false
  return out ++ "]"

/-- The linked-list counterpart of the generated array traversal. -/
def list (write : α → String → String) (values : List α) (out : String) : String := Id.run do
  let mut out := out ++ "["
  let mut first := true
  for value in values do
    if !first then out := out ++ ","
    out := write value out
    first := false
  return out ++ "]"

/-- Traverse byte storage directly, avoiding an intermediate boxed Array UInt8. -/
def bytes (values : ByteArray) (out : String) : String := Id.run do
  let mut out := out ++ "["
  for index in [:values.size] do
    if index != 0 then out := out ++ ","
    out := unsigned values[index]!.toNat out
  return out ++ "]"

/-- Emit a JSON array from a linked list in order. -/
def jsonList (write : α → Lean.Json) (values : List α) : Lean.Json :=
  .arr (values.foldl (fun out value => out.push (write value)) #[])

/-- Emit bytes as JSON numbers in order. -/
def jsonBytes (values : ByteArray) : Lean.Json := Id.run do
  let mut out := Array.mkEmpty values.size
  for index in [:values.size] do
    out := out.push (.num (.fromNat values[index]!.toNat))
  return .arr out

namespace Internal

/-- Private package codec operations keeping `Std.TreeMap.Raw` storage in Lean. -/
def jsonObject (entries : Array (String × Lean.Json)) : Lean.Json :=
  .obj (Std.TreeMap.Raw.ofArray entries)

def jsonObjectEntries (value : Lean.Json) : Array (String × Lean.Json) :=
  match value with
  | .obj entries => entries.toArray
  | _ => #[]

end Internal

end Vir.JsonSafeWriter
