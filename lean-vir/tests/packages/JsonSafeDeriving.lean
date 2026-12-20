/- Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. -/
module

public import Vir.Package.JsonSafe
meta import Vir.Compiler.Interface.JsonSafeDeriving
meta import Vir.Compiler.Interface.JsonSafeWriter
meta import Vir.Compiler.Interface.LibraryAdapters
import Lean.Data.Json.Parser

public section
open Lean

namespace JsonSafeDerivingTest

structure Scalars where
  unit : Unit
  flag : Bool
  text : String
  natural : Nat
  integer : Int
  u8 : UInt8
  u16 : UInt16
  u32 : UInt32
  u64 : UInt64
  bytes : ByteArray
  char : Char
  finite : Fin 3
  json : Json
  deriving Vir.ToJsonSafe

private def scalars : Scalars := {
  unit := (), flag := true, text := "λ🦀\n\"", natural := 10 ^ 100 + 1,
  integer := -(10 ^ 110 + 2), u8 := 255, u16 := 65535, u32 := 4294967295,
  u64 := 18446744073709551615, bytes := ⟨#[0, 128, 255]⟩, char := '🦀', finite := 2,
  json := Json.mkObj [("__proto__", .arr #[.null, .num ⟨-12345, 3⟩])]
}

private def matchesField [Vir.ToJsonSafe α] (wire : Json) (name : String) (value : α) : Bool :=
  (wire.getObjVal? name).toOption == some (Vir.toJsonSafe value)

#guard
  let wire := Vir.toJsonSafe scalars
  matchesField wire "unit" scalars.unit &&
  matchesField wire "flag" scalars.flag &&
  matchesField wire "text" scalars.text &&
  matchesField wire "natural" scalars.natural &&
  matchesField wire "integer" scalars.integer &&
  matchesField wire "u8" scalars.u8 &&
  matchesField wire "u16" scalars.u16 &&
  matchesField wire "u32" scalars.u32 &&
  matchesField wire "u64" scalars.u64 &&
  matchesField wire "bytes" scalars.bytes &&
  matchesField wire "char" scalars.char &&
  matchesField wire "finite" scalars.finite &&
  matchesField wire "json" scalars.json

inductive Colour where
  | red | green

deriving instance Vir.ToJsonSafe for Colour
#guard Vir.toJsonSafe Colour.green == .str "green"

structure Item where
  z : Nat
  a : Bool
  deriving Vir.ToJsonSafe

private def item : Item := ⟨1, true⟩

run_elab Vir.Interface.JsonSafeWriter.generate `JsonSafeDerivingTest.writeItemText (mkConst ``Item)

-- Streaming follows declaration order, while Json.compress sorts object keys.
#guard (Json.parse (writeItemText item)).toOption == some (Vir.toJsonSafe item)

private structure PrivateItems where
  items : List Item
  deriving Vir.ToJsonSafe

#guard ((Vir.toJsonSafe (PrivateItems.mk [item])).getObjVal? "items").toOption ==
  some (Vir.toJsonSafe #[item])

abbrev Composed := Array (Option (List (UInt64 × Except (Fin 3) Item)))

run_elab do
  Vir.Interface.JsonSafeWriter.generate `JsonSafeDerivingTest.writeComposed (mkConst ``Composed)
  Vir.Interface.JsonSafeWriter.generateJson `JsonSafeDerivingTest.writeComposedJson (mkConst ``Composed)

private def composed : Composed :=
  #[none, some [], some [(18446744073709551615, .ok ⟨37, true⟩), (0, .error 2)]]

#guard Vir.toJsonSafe composed == writeComposedJson composed
#guard (Json.parse (writeComposed composed)).toOption == some (Vir.toJsonSafe composed)
#guard Vir.toJsonSafe #[item, ⟨2, false⟩] == .arr #[Vir.toJsonSafe item, Vir.toJsonSafe (Item.mk 2 false)]
#guard Vir.toJsonSafe (some item) == Json.mkObj [("kind", .str "some"), ("value", Vir.toJsonSafe item)]

structure Box (α : Type) where
  value : α

/--
error: deriving Vir.ToJsonSafe requires a closed Type-0 target; use a monomorphic type or generate a codec for a closed application
-/
#guard_msgs in
deriving instance Vir.ToJsonSafe for Box

inductive DuplicateKeys where
  | pair (count : Nat) (count : Nat)

/-- error: JSON-safe constructor JsonSafeDerivingTest.DuplicateKeys.pair has duplicate wire field `count` -/
#guard_msgs in
deriving instance Vir.ToJsonSafe for DuplicateKeys

/-- error: JSON-safe constructor JsonSafeDerivingTest.DuplicateKeys.pair has duplicate wire field `count` -/
#guard_msgs in
run_elab
  Vir.Interface.JsonSafeWriter.generate `JsonSafeDerivingTest.writeDuplicate (mkConst ``DuplicateKeys)

abbrev NatList := List Nat

structure ListWire where
  entries : Array Nat

def decodeList (wire : ListWire) : Except String NatList := .ok wire.entries.toList
def encodeList (values : NatList) : ListWire := ⟨values.toArray⟩

run_elab do
  let domains ← #[← `(Array Nat), ← `(List Nat), ← `(Option Nat), ← `(Nat × Bool),
    ← `(Except String Nat), ← `(Char), ← `(Fin 4), ← `(Lean.Json), ← `(NatList)]
    |>.mapM Lean.Elab.Term.elabType
  for source in domains do
    let message ← try
      Vir.Interface.registerClosedLibraryAdapter source (mkConst ``ListWire) ``decodeList ``encodeList
      pure none
    catch error => pure (some (← error.toMessageData.toString))
    unless message.any (·.startsWith "library adapters cannot override the fixed codec for built-in VIR domain") do
      throwError "expected fixed-codec diagnostic for {source}, got {message}"
    let .ok none := Vir.Interface.closedLibraryAdapter? (← getEnv) source
      | throwError "a rejected adapter was recorded for {source}"

structure Count where
  value : Nat

private def decodeCount (wire : ListWire) : Except String Count :=
  match wire.entries.toList with
  | [value] => .ok ⟨value⟩
  | _ => .error "expected exactly one count"

def encodeCount (count : Count) : ListWire := ⟨#[count.value]⟩

/--
error: persistent library adapter helper `JsonSafeDerivingTest.decodeCount` must be public and visible to importing modules; register a public definition or wrapper
-/
#guard_msgs in
run_meta do
  Vir.Interface.registerClosedLibraryAdapter (mkConst ``Count) (mkConst ``ListWire)
    ``decodeCount ``encodeCount

end JsonSafeDerivingTest
