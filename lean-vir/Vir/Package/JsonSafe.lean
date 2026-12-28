/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Vir.Package.JsonSafeWriter

public section

namespace Vir

open Lean (Json)

/-- Encode a value using VIR's `json-safe-v1` representation. -/
class ToJsonSafe (α : Type) where
  toJsonSafe : α → Lean.Json

export ToJsonSafe (toJsonSafe)

instance : ToJsonSafe Unit := ⟨fun _ => .null⟩

instance : ToJsonSafe Bool := ⟨Json.bool⟩

instance : ToJsonSafe String := ⟨Json.str⟩

instance : ToJsonSafe Nat := ⟨fun value => .str (Nat.repr value)⟩

instance : ToJsonSafe Int := ⟨fun value => .str (Int.repr value)⟩

instance : ToJsonSafe UInt8 := ⟨fun value => .num (.fromNat value.toNat)⟩

instance : ToJsonSafe UInt16 := ⟨fun value => .num (.fromNat value.toNat)⟩

instance : ToJsonSafe UInt32 := ⟨fun value => .num (.fromNat value.toNat)⟩

instance : ToJsonSafe UInt64 := ⟨fun value => toJsonSafe value.toNat⟩

instance : ToJsonSafe Char := ⟨fun value => Json.mkObj [("val", toJsonSafe value.val)]⟩

instance : ToJsonSafe (Fin n) := ⟨fun value => Json.mkObj [("val", toJsonSafe value.val)]⟩

instance : ToJsonSafe ByteArray := ⟨JsonSafeWriter.jsonBytes⟩

instance : ToJsonSafe Json := ⟨id⟩

instance [ToJsonSafe α] : ToJsonSafe (Array α) := ⟨fun values => .arr (values.map toJsonSafe)⟩

instance [ToJsonSafe α] : ToJsonSafe (List α) := ⟨JsonSafeWriter.jsonList toJsonSafe⟩

private def writeTag (kind : String) (value : Json) : Json :=
  Json.mkObj [("kind", .str kind), ("value", value)]

@[no_expose] instance [ToJsonSafe α] : ToJsonSafe (Option α) where
  toJsonSafe
    | none => Json.mkObj [("kind", .str "none")]
    | some value => writeTag "some" (toJsonSafe value)

instance [ToJsonSafe α] [ToJsonSafe β] : ToJsonSafe (α × β) :=
  ⟨fun value => Json.mkObj [("fst", toJsonSafe value.1), ("snd", toJsonSafe value.2)]⟩

@[no_expose] instance [ToJsonSafe ε] [ToJsonSafe α] : ToJsonSafe (Except ε α) where
  toJsonSafe
    | .error error => writeTag "error" (toJsonSafe error)
    | .ok value => writeTag "ok" (toJsonSafe value)

end Vir
