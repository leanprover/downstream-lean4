/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
public import Vir.Browser
public meta import Vir.Attributes
public section
namespace TypedCatch
open Lean.Vir Lean.Vir.Browser
open scoped Lean.Vir.Js

@[vir_js "test.throw"] opaque throwValue (x : Js.Any) : RuntimeM Unit

@[vir_export] def checked (text : Js.String) : RuntimeM Js.Any := do
  try
    Js.JSON.parse text
  catch _ : Js.Exception =>
    Js.JSON.parse (← js#"[]")

@[vir_export] def decode (text : Js.String) : RuntimeM Js.Any := do
  try
    return Js.erase (← Js.decodeURIComponent text)
  catch e : Js.Exception =>
    return e.value

@[vir_export] def checkedDOM (text : Js.String) : DomM Js.Any := do
  try
    Js.JSON.parse text
  catch _ : Js.Exception =>
    Js.JSON.parse (← js#"[]")

@[vir_export] def rethrow (x : Js.Any) : RuntimeM Unit := do
  try
    throwValue x
  catch e : Js.Exception =>
    throwThe Js.Exception e

@[vir_export] def both (x : Js.Any) (useIO : Bool) : RuntimeM Js.Any := do
  try
    if useIO then throw (IO.userError "ordinary IO")
    throwValue x
    return x
  catch e : Js.Exception =>
    return e.value
  catch _ : IO.Error =>
    Js.JSON.parse (← js#"42")

@[vir_export] def plainIO : RuntimeM Bool := do
  try
    throw (IO.userError "IO")
  catch e =>
    let _check : IO.Error := e
    return true

@[vir_export] def plainJS (text : Js.String) : RuntimeM Js.Any := do
  try Js.JSON.parse text
  catch _ => Js.JSON.parse (← js#"[]")

@[vir_export] def cleanup (text : Js.String) : RuntimeM Bool := do
  let flag ← RuntimeRef.new false
  try
    let _ ← Js.JSON.parse text
  catch _ : Js.Exception =>
    let _ ← Js.JSON.parse (← js#"null")
  finally
    let _ ← Js.JSON.parse (← js#"true")
    flag.set true
  flag.get

@[vir_js "test.record"] opaque recordCleanup : RuntimeM Unit

@[vir_export] def innerFinally (text : Js.String) : RuntimeM Bool := do
  try
    try
      let _ ← Js.JSON.parse text
    finally
      recordCleanup
    return true
  catch _ : Js.Exception =>
    return false

@[vir_export] def outerFinally (text : Js.String) : RuntimeM Bool := do
  try
    let _ ← Js.JSON.parse text
    return true
  catch _ : Js.Exception =>
    return false
  finally
    recordCleanup

abbrev AppM := RuntimeM

@[vir_export] def explicitThrow (x : Js.Any) : AppM Unit :=
  throwThe Js.Exception ⟨x⟩

@[vir_export] def explicitIO (x : Js.Any) : IO Unit :=
  RuntimeM.run (explicitThrow x)

@[vir_export] def escapeIO (x : Js.Any) : IO Unit :=
  RuntimeM.run (rethrow x)

@[vir_export] def escapeCallback : RuntimeM (Js.Function1 Js.Any Unit) :=
  Js.Function.ofLeanVoid (fun (x : Js.Any) => rethrow x)

@[vir_export] def nestedCallback : RuntimeM (Nat → IO (Js.Any → RuntimeM Unit)) :=
  pure fun n => do
    if n == 0 then throw (IO.userError "outer IO")
    return fun x => rethrow x

@[vir_export] def escapeLean : RuntimeM Unit :=
  throw (IO.userError "ordinary Lean error")

@[vir_js "test.probe"] opaque probe : RuntimeM Bool
@[vir_js "test.caught"] opaque recordCatch : RuntimeM Unit

@[vir_export] def ordered : RuntimeM Js.Any := do
  try
    try
      let _ ← probe
    finally
      recordCleanup
    Js.JSON.parse (← js#"true")
  catch e : Js.Exception =>
    recordCatch
    return e.value

@[vir_js "test.outer"] opaque recordOuter : RuntimeM Unit

@[vir_export] def direct : RuntimeM Bool := probe

@[vir_export] def deep : RuntimeM Js.Any := do
  try
    try
      try
        let _ ← probe
      finally
        recordCleanup
    finally
      recordOuter
    Js.JSON.parse (← js#"true")
  catch e : Js.Exception =>
    recordCatch
    return e.value

-- The interpreter rejects an unreachable IR body. Exercise retirement from
-- a nested invocation while an eligible JS provider is still on the stack.
@[vir_export] unsafe def trap (n : Nat) : Nat := (unsafeCast n : Empty).elim

end TypedCatch
