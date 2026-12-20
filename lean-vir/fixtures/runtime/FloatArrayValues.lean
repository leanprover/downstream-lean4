/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Init.Data.FloatArray
public import Vir.Js
public meta import Vir.Attributes
meta import Vir.Compiler.Interface.JsonSafeWriter

public section

open Lean.Vir
namespace FloatArrayValues

@[vir_export] def echo (values : FloatArray) : FloatArray := values
@[vir_export] def echoBytes (values : ByteArray) : ByteArray := values
@[vir_export] def size (values : FloatArray) : Nat := values.size
@[vir_export] def bits (values : FloatArray) (i : Nat) : UInt64 :=
  (values.get! i).toBits

@[vir_export] def secondFloats (first second : FloatArray) : FloatArray :=
  if first.size == 0 then first else second

@[vir_export] def secondOptional (first : FloatArray) (second : Option FloatArray) :
    Option FloatArray :=
  if first.size == 0 then none else second

@[vir_export] def secondBytes (first second : ByteArray) : ByteArray :=
  if first.size == 0 then first else second

@[vir_export] def callback (_ : Unit) : RuntimeM (FloatArray → FloatArray → FloatArray) :=
  pure secondFloats

structure Nested where
  first : ByteArray
  nested : Option (List (FloatArray × ByteArray))

@[vir_export] def echoNested (value : Nested) : Nested := value

@[vir_js_explicit_conversion "floatArray.fromJs"]
opaque fromJs (value : @& Js.Any) : RuntimeM FloatArray

@[vir_js_explicit_conversion "floatArray.toJs"]
opaque toJs (value : @& FloatArray) : RuntimeM Js.Any

@[vir_js_explicit_conversion "floatArray.fromJsBytes"]
opaque fromJsBytes (value : @& Js.Any) : RuntimeM ByteArray

@[vir_export] def throughHost (value : @& Js.Any) : RuntimeM Js.Any := do
  toJs (← fromJs value)

@[vir_export] def throughHostBytes (value : @& Js.Any) : RuntimeM ByteArray :=
  fromJsBytes value

/--
error: invalid `@[vir_js_explicit_conversion]` declaration `FloatArrayValues.decodeJson`: unsupported JSON-safe decoder domain: FloatArray
-/
#guard_msgs in
@[vir_js_explicit_conversion "js.jsonSafeV1.decode"]
opaque decodeJson (value : @& Js.Any) : RuntimeM (Except String (Array FloatArray))

/-- error: unsupported JSON-safe writer domain: FloatArray -/
#guard_msgs in
run_elab Vir.Interface.JsonSafeWriter.generate `FloatArrayValues.encodeJson (Lean.mkConst ``FloatArray)

end FloatArrayValues
