/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Init.Data.Float
public meta import Vir.Attributes

public section

namespace FloatConversions

@[vir_export] def ofNatBits (n : Nat) : UInt64 :=
  (Float.ofNat n).toBits

@[vir_export] def toFloatBits (n : Nat) : UInt64 :=
  n.toFloat.toBits

@[vir_export] def scientificBits (m : Nat) (negativeExponent : Bool) (e : Nat) : UInt64 :=
  (Float.ofScientific m negativeExponent e).toBits

@[vir_export] def decimalLiteralBits (_ : Unit) : UInt64 :=
  (0.1 : Float).toBits

end FloatConversions

private def parseNat (text : String) : IO Nat :=
  match text.toNat? with
  | some value => pure value
  | none => throw <| IO.userError "expected a decimal natural number"

def main (args : List String) : IO Unit := do
  let [path] := args | throw <| IO.userError "expected a conversion case file"
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.isEmpty then continue
    let bits ← match line.splitOn " " with
      | ["ofNatBits", n] => pure <| FloatConversions.ofNatBits (← parseNat n)
      | ["toFloatBits", n] => pure <| FloatConversions.toFloatBits (← parseNat n)
      | ["scientificBits", m, s, e] =>
        pure <| FloatConversions.scientificBits (← parseNat m) (s == "true") (← parseNat e)
      | ["decimalLiteralBits"] => pure <| FloatConversions.decimalLiteralBits ()
      | _ => throw <| IO.userError "invalid conversion case"
    IO.println bits.toNat
