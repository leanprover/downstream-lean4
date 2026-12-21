/- Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. -/
module

public import Vir.Package.JsonSafe
import Vir.Package.JsonSafeReader
meta import Vir.Compiler.Interface.JsonSafeReader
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

-- The native reader uses the writer's closed helper graph. Check both forms
-- of the writer, plus independently authored wire values and error paths.
run_elab do
  Vir.Interface.JsonSafeReader.generate `JsonSafeDerivingTest.readScalars (mkConst ``Scalars)
  Vir.Interface.JsonSafeReader.generate `JsonSafeDerivingTest.readColour (mkConst ``Colour)
  Vir.Interface.JsonSafeReader.generate `JsonSafeDerivingTest.readComposed (mkConst ``Composed)

#guard (readScalars (Vir.toJsonSafe scalars)).toOption.map Vir.toJsonSafe ==
  some (Vir.toJsonSafe scalars)
#guard (Json.parse (writeComposed composed) >>= readComposed).toOption.map writeComposed ==
  some (writeComposed composed)
#guard match readColour (.str "green") with | .ok .green => true | _ => false
#guard (readColour (.str "blue")).toOption.isNone

-- Inside JsonSafeDerivingTest, Wire also resolves to JsonSafeDerivingTest.Wire.
-- Each generated entry point must call its own helper, even in that namespace.
run_elab do
  Vir.Interface.JsonSafeReader.generate `JsonSafeDerivingTest.Wire.read (mkConst ``UInt16)
  Vir.Interface.JsonSafeWriter.generate `JsonSafeDerivingTest.Wire.write (mkConst ``UInt16)
  Vir.Interface.JsonSafeWriter.generateJson `JsonSafeDerivingTest.Wire.json (mkConst ``UInt16)
  Vir.Interface.JsonSafeReader.generate `Wire.read (mkConst ``UInt8)
  Vir.Interface.JsonSafeWriter.generate `Wire.write (mkConst ``UInt8)
  Vir.Interface.JsonSafeWriter.generateJson `Wire.json (mkConst ``UInt8)

#guard (_root_.Wire.read (.num 7)).toOption == some 7
#guard (_root_.Wire.read (.num 256)).toOption.isNone
#guard _root_.Wire.write 7 == "7"
#guard _root_.Wire.json 7 == .num 7
#guard (JsonSafeDerivingTest.Wire.read (.num 256)).toOption == some 256
#guard JsonSafeDerivingTest.Wire.write 256 == "256"
#guard JsonSafeDerivingTest.Wire.json 256 == .num 256

inductive Tree where
  | empty
  | leaf (name : Name)
  | split (count : Nat) (children : List Tree)

run_elab Vir.Interface.JsonSafeReader.generate `JsonSafeDerivingTest.readTree (mkConst ``Tree)

private def branchWith (child : Json) :=
  Json.mkObj [("kind", "split"), ("fields", Json.mkObj [
    ("count", "2"), ("children", .arr #[Json.mkObj [("kind", "empty")], child])])]

#guard
  let name := Json.mkObj [("kind", "str"), ("fields", Json.mkObj [
    ("pre", Json.mkObj [("kind", "anonymous")]), ("str", "root")])]
  match readTree (branchWith (Json.mkObj [("kind", "leaf"), ("value", name)])) with
  | .ok (.split 2 [.empty, .leaf n]) => n == `root && hash n == hash `root
  | _ => false

private def failsAt (path : String) (result : Except String α) : Bool :=
  match result with
  | .error message => message.startsWith (path ++ ": ")
  | .ok _ => false

-- A wrong container shape belongs to that value, not the first key we tried.
#guard failsAt "$" (readTree (.str "x"))
#guard failsAt "$.fields" (readTree (Json.mkObj [("kind", "split"), ("fields", .null)]))
#guard failsAt "$.fields.children[1]" (readTree (branchWith .null))
#guard failsAt "$[1]" (readComposed (.arr #[Json.mkObj [("kind", "none")], .null]))
#guard failsAt "$" (readScalars .null)
#guard failsAt "$.kind" (readTree (Json.mkObj []))
#guard failsAt "$.value" (readTree (Json.mkObj [("kind", "empty"), ("value", .null)]))
#guard failsAt "$.fields" (readTree (Json.mkObj [("kind", "leaf"), ("value", .null), ("fields", .null)]))
#guard failsAt "$.fields.extra" (readTree (Json.mkObj [("kind", "split"), ("fields",
  Json.mkObj [("count", "0"), ("children", .arr #[]), ("extra", .null)])]))
#guard failsAt "$.extra" (readScalars ((Vir.toJsonSafe scalars).setObjVal! "extra" .null))

structure DottedKey where
  «x.y» : Nat

run_elab Vir.Interface.JsonSafeReader.generate `JsonSafeDerivingTest.readDotted (mkConst ``DottedKey)
#guard failsAt "$[\"«x.y»\"]" (readDotted (Json.mkObj [("«x.y»", "bad")]))

#guard failsAt "$.fields.children[1].kind" (readTree (branchWith (Json.mkObj [("kind", "other")])))
#guard failsAt "$.fields.children[1].value" (readTree (branchWith (Json.mkObj [("kind", "leaf")])))
#guard failsAt "$[0].value[0].snd.value.val" (readComposed (Vir.toJsonSafe
  (#[some [(1, Except.error (3 : Fin 4))]] : Array (Option (List (UInt64 × Except (Fin 4) Item))))))

private def invalidScalar (key : String) (value : Json) (suffix := "") : Bool :=
  failsAt ("$." ++ key ++ suffix) (readScalars ((Vir.toJsonSafe scalars).setObjVal! key value))

#guard ["", "+1", "3.0", "01", "-0", "-01", " 1", "1e3", "1_000", "-1_000"].all fun s =>
  invalidScalar "natural" (.str s) && invalidScalar "integer" (.str s)
#guard invalidScalar "natural" 1 && invalidScalar "natural" "-1"
#guard invalidScalar "u64" "18446744073709551616" && invalidScalar "u64" 42
#guard invalidScalar "u8" 256 && invalidScalar "u16" 65536 && invalidScalar "u32" 4294967296
#guard invalidScalar "u8" (.num ⟨-1, 0⟩) && invalidScalar "u8" (.num ⟨1, 1⟩)
#guard invalidScalar "char" (Json.mkObj [("val", 0xd800)]) ".val"
#guard invalidScalar "char" (Json.mkObj [("val", 0x110000)]) ".val"
#guard invalidScalar "char" .null
#guard invalidScalar "finite" (Json.mkObj [("val", "0"), ("extra", 42)]) ".extra"
#guard match readScalars ((Vir.toJsonSafe scalars).setObjVal! "finite" (Json.mkObj [("val", "3")])) with
  | .error "$.finite.val: expected a natural number below 3" => true
  | _ => false
#guard invalidScalar "bytes" (.arr #[0, 256]) "[1]"
#guard invalidScalar "unit" false && invalidScalar "flag" "false"

/-- error: unsupported JSON-safe reader domain: Float -/
#guard_msgs in
run_elab Vir.Interface.JsonSafeReader.generate `JsonSafeDerivingTest.noFloat (mkConst ``Float)

-- Fail after planning a valid child. Even private helpers must stay unpublished.
structure UnsupportedChild where
  ordinary : Nat
  unsupported : Float

run_elab do
  let name := `JsonSafeDerivingTest.readUnsupported
  let before ← getEnv
  let message ← try
    Vir.Interface.JsonSafeReader.generate name (mkConst ``UnsupportedChild)
    pure none
  catch error => pure (some (← error.toMessageData.toString))
  unless message == some "unsupported JSON-safe reader domain: Float" do
    throwError "unexpected nested reader result: {message}"
  let after ← getEnv
  let size := fun (env : Environment) => env.constants.fold (init := 0) fun n _ _ => n + 1
  unless !(after.contains name) && size before == size after do
    throwError "unsupported reader domain emitted declarations"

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
