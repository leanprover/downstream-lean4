/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public meta import Vir.Attributes
public import Vir

public section

namespace ErrorClasses

open Lean.Vir
open scoped Lean.Vir.Js

structure Point where
  x : Nat
  weight : Float

/-- A host import whose result can fail to convert. -/
@[vir_js "test.read"] opaque read : RuntimeM Float
@[vir_js "test.run"] opaque run (callback : Float → RuntimeM Float) : RuntimeM Float
@[vir_js "test.throw"] opaque throwValue (value : Js.Any) : RuntimeM Unit

/-- A pure host import: an error that escapes it retires the runtime. -/
@[vir_js "test.check"] opaque check (value : Float) : Bool

@[vir_export] def fail (message : String) : RuntimeM Nat :=
  throw (.new message)

@[vir_export] def rethrow (value : Js.Any) : RuntimeM Unit :=
  throwValue value

@[vir_export] def add (left : Nat) (right : Nat) : Nat :=
  left + right

@[vir_export] def unnamed : Nat → Nat :=
  fun n => n

@[vir_export] def uint8 (value : UInt8) : UInt8 := value
@[vir_export] def uint16 (value : UInt16) : UInt16 := value
@[vir_export] def uint32 (value : UInt32) : UInt32 := value
@[vir_export] def uint64 (value : UInt64) : UInt64 := value
@[vir_export] def usize (value : USize) : USize := value
@[vir_export] def uint32s (values : Array UInt32) : Nat := values.size

@[vir_export] def total (points : Array Point) : Nat :=
  points.foldl (fun sum point => sum + point.x) 0

@[vir_export] def bytes (data : ByteArray) : Nat :=
  data.size

@[vir_export] def exprHash (expr : Lean.Expr) : Bool :=
  expr.hasLooseBVars

@[vir_export] def readHost : RuntimeM Float :=
  read

@[vir_export] def usePure (value : Float) : RuntimeM Bool :=
  return check value

@[vir_export] def callback (limit : Float) : RuntimeM Float :=
  run fun n => if n > limit then throw (.new "over the limit") else pure n

/-- What Lean reads when a Lean error comes back through JavaScript. -/
@[vir_export] def caughtName : RuntimeM String := do
  try
    let _ ← run fun _ => throw (.new "inner")
    return "no error"
  catch e =>
    return (← e.name?).getD "none"

end ErrorClasses
