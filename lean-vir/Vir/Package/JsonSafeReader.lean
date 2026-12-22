/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Lean.Data.Json.Basic
import Lean.Data.Json.Printer

public section

/-! Pure support for generated native readers. Paths are assembled only on failure. -/
namespace Vir.JsonSafeReader
open Lean (Json)

structure Failure where
  message : String
  path : List String := []
  deriving Inhabited

abbrev Read (α : Type) := Json → Except Failure α

def run (read : Read α) (json : Json) : Except String α :=
  (read json).mapError fun e => "$" ++ String.join e.path ++ ": " ++ e.message

def fail (message : String) : Except Failure α := .error { message }

def lift (result : Except String α) : Except Failure α :=
  result.mapError fun message => { message }

private def fieldPath (key : String) : String :=
  if !key.isEmpty && key.all (fun c => c.isAlphanum || c == '_') then
    "." ++ key
  else
    "[" ++ Json.renderString key ++ "]"

abbrev Fields := Std.TreeMap.Raw String Json compare

def object (read : Fields → Except Failure α) : Read α := fun json =>
  lift json.getObj? >>= read

-- Every expected field is read below. With at most that many entries, an
-- unexpected key implies a missing one. Only scan for extras on oversized input.
def exactFields (keys : Array String) (read : Fields → Except Failure α)
    (fields : Fields) : Except Failure α := do
  if fields.size > keys.size then
    for (key, _) in fields do
      unless keys.contains key do
        throw { message := "unexpected field", path := [fieldPath key] }
  read fields

def field (key : String) (read : Read α) (fields : Fields) : Except Failure α :=
  let result := match fields.get? key with
    | some value => read value
    | none => fail s!"property not found: {key}"
  result.mapError fun e => { e with path := fieldPath key :: e.path }

def string : Read String := fun json => lift json.getStr?

def variant (select : String → Option (Fields → Except Failure α)) : Read α :=
  object fun fields => do
    let read ← field "kind" (fun json => do
      let tag ← string json
      let some read := select tag | fail ("unknown constructor " ++ tag)
      return read) fields
    read fields

def bool : Read Bool := fun json => lift json.getBool?

def unit : Read Unit
  | .null => .ok ()
  | _ => fail "expected null"

-- Lean accepts digit separators and leading zeros. Check the wire spelling
-- before parsing so even a large integer needs no second decimal rendering.
private def decimal? (digits : String.Slice) : Option Nat := do
  if digits == "0".toSlice then return 0
  guard (!digits.startsWith '0' && digits.all Char.isDigit)
  digits.toNat?

def nat : Read Nat := fun json => do
  let s ← string json
  let some n := decimal? s.toSlice | fail "expected a canonical natural number string"
  return n

def int : Read Int := fun json => do
  let s ← string json
  if let some digits := s.toSlice.dropPrefix? '-' then
    if let some n := decimal? digits then
      if n != 0 then return .negOfNat n
  else if let some n := decimal? s.toSlice then
    return .ofNat n
  fail "expected a canonical integer string"

private def unsigned (bound : Nat) (n : Nat) : Except Failure Nat :=
  if n < bound then .ok n else fail s!"expected an unsigned integer below {bound}"

def uint8 : Read UInt8 := fun json => do
  return (← unsigned UInt8.size (← lift json.getNat?)).toUInt8

def uint16 : Read UInt16 := fun json => do
  return (← unsigned UInt16.size (← lift json.getNat?)).toUInt16

def uint32 : Read UInt32 := fun json => do
  return (← unsigned UInt32.size (← lift json.getNat?)).toUInt32

def uint64 : Read UInt64 := fun json => do
  return (← unsigned UInt64.size (← nat json)).toUInt64

def char : Read Char := object <| exactFields #["val"] <| field "val" fun json => do
  let n ← uint32 json
  -- Infer the scalar predicate from Char.mk across Lean's 4.38 rename.
  if valid : _ then return ⟨n, valid⟩
  fail "expected a Unicode scalar"

def fin (bound : Nat) : Read (Fin bound) := object <| exactFields #["val"] <| field "val" fun json => do
  let n ← nat json
  if h : n < bound then return ⟨n, h⟩
  fail s!"expected a natural number below {bound}"

private def sequence (read : Read α) (empty : Nat → β) (push : β → α → β) : Read β :=
  fun json => do
    let values ← lift json.getArr?
    let mut out := empty values.size
    for h : i in [:values.size] do
      let x ← (read values[i]).mapError fun e => { e with path := s!"[{i}]" :: e.path }
      out := push out x
    return out

def array (read : Read α) : Read (Array α) := sequence read Array.mkEmpty Array.push

def list (read : Read α) : Read (List α) := fun json => do
  return (← array read json).toList

def bytes : Read ByteArray := sequence uint8 ByteArray.emptyWithCapacity ByteArray.push

end Vir.JsonSafeReader
