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
  catch _ =>
    Js.JSON.parse (← js#"[]")

@[vir_export] def decode (text : Js.String) : RuntimeM Js.Any := do
  try
    return Js.erase (← Js.decodeURIComponent text)
  catch
    | .js value => return value
    | e => throw e

@[vir_export] def checkedDOM (text : Js.String) : DomM Js.Any := do
  try
    Js.JSON.parse text
  catch _ =>
    Js.JSON.parse (← js#"[]")

@[vir_export] def rethrow (x : Js.Any) : RuntimeM Unit := do
  try
    throwValue x
  catch e =>
    throw e

@[vir_export] def both (x : Js.Any) (useIO : Bool) : RuntimeM Js.Any := do
  try
    if useIO then throw (.new "ordinary Lean error")
    throwValue x
    return x
  catch
    | .js value => return value
    | .lean _ => Js.JSON.parse (← js#"42")

@[vir_export] def plainLean : RuntimeM Bool := do
  try
    throw (.new "Lean")
  catch
    | .lean message => return message == "Lean"
    | .js _ => return false

@[vir_export] def orElse (text : Js.String) : RuntimeM Js.Any :=
  Js.JSON.parse text <|> do Js.JSON.parse (← js#"[]")

@[vir_export] def cleanup (text : Js.String) : RuntimeM Bool := do
  let flag ← RuntimeRef.new false
  try
    let _ ← Js.JSON.parse text
  catch _ =>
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
  catch _ =>
    return false

@[vir_export] def outerFinally (text : Js.String) : RuntimeM Bool := do
  try
    let _ ← Js.JSON.parse text
    return true
  catch _ =>
    return false
  finally
    recordCleanup

/-- What a handler sees for a thrown value: name, message and `instanceof Error`. -/
@[vir_export] def inspect (x : Js.Any) : RuntimeM Js.String := do
  try
    throwValue x
    js#"no throw"
  catch e =>
    let name := (← e.name?).getD "-"
    let isError := (← e.as? Js.Error).isSome
    JsValue.ofString s!"{name}|{← e.message}|{isError}"

@[vir_export] def inspectLean : RuntimeM Js.String := do
  try
    throw (.new "lean message")
  catch e =>
    let isError := (← e.as? Js.Error).isSome
    JsValue.ofString s!"{(← e.name?).getD "-"}|{← e.message}|{isError}"

@[vir_export] def leanErrorToJs : RuntimeM Js.Any := do
  try throw (.new "lean message") catch e => e.toJs

@[vir_export] def thrownToJs (x : Js.Any) : RuntimeM Js.Any := do
  try
    throwValue x
    return Js.erase (← js#"no throw")
  catch e => e.toJs

@[vir_export] def nullOnSyntaxError (text : Js.String) : RuntimeM (Js.Nullable Js.Any) := do
  try Js.Nullable.ofOption (some (← Js.JSON.parse text))
  catch e =>
    if (← e.name?) == some "SyntaxError" then Js.Nullable.null
    else throw e

/-- Reads the name of a `DOMException` and rethrows anything else. -/
@[vir_export] def selectorError (element : Element) (selector : Js.String) : DomM Js.String := do
  try
    if ← element.matchesSelector selector then js#"matched" else js#"unmatched"
  catch e =>
    let some error ← e.as? DOMException | throw e
    error.getName

/-- Catches the TypeError of a constructor. -/
@[vir_export] def parseURL (text : Js.String) : DomM Js.Any := do
  try
    return Js.erase (← URL.createAbsolute text)
  catch e => e.toJs

/-- Catches a missing browser global. -/
@[vir_export] def currentDocument : DomM Js.String := do
  try
    let _ ← Document.current
    js#"document"
  catch _ => js#"caught"

abbrev AppM := RuntimeM

@[vir_export] def explicitThrow (x : Js.Any) : AppM Unit :=
  throw (.js x)

@[vir_export] def escapeCallback : RuntimeM (Js.Function1 Js.Any Unit) :=
  Js.Function.ofLeanVoid (fun (x : Js.Any) => rethrow x)

@[vir_export] def nestedCallback : RuntimeM (Nat → RuntimeM (Js.Any → RuntimeM Unit)) :=
  pure fun n => do
    if n == 0 then throw (.new "outer Lean error")
    return fun x => rethrow x

@[vir_export] def escapeLean : RuntimeM Unit :=
  throw (.new "ordinary Lean error")

@[vir_js "test.probe"] opaque probe : RuntimeM Bool
@[vir_js "test.caught"] opaque recordCatch : RuntimeM Unit
@[vir_js "test.missing"] opaque missingBinding : RuntimeM Unit
@[vir_js "test.invokeOuter"] opaque invokeOuter (cb : Js.Function0 Unit) : RuntimeM Bool

@[vir_export] def catchMissing : RuntimeM Js.String := do
  try
    missingBinding
    js#"ok"
  catch e =>
    JsValue.ofString ((← e.name?).getD "-")

@[vir_export] def catchProbeName : RuntimeM Js.String := do
  try
    discard probe
    js#"ok"
  catch e =>
    JsValue.ofString ((← e.name?).getD "-")

@[vir_export] def makeProbeCallback : RuntimeM (Js.Function0 Unit) :=
  Js.Function.ofLean0Void (discard probe)

@[vir_export] def catchOuterInvoke (cb : Js.Function0 Unit) : RuntimeM Bool := do
  try
    invokeOuter cb
  catch _ =>
    recordCatch
    return false

@[vir_export] def ordered : RuntimeM Js.Any := do
  try
    try
      let _ ← probe
    finally
      recordCleanup
    Js.JSON.parse (← js#"true")
  catch
    | .js value =>
      recordCatch
      return value
    | e => throw e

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
  catch
    | .js value =>
      recordCatch
      return value
    | e => throw e

@[vir_export] def escapeLeanMessage (msg : String) : RuntimeM Unit :=
  throw (.new msg)

@[vir_export] def escapeLeanCallback : RuntimeM (String → RuntimeM Unit) :=
  pure escapeLeanMessage

@[vir_export] def countMany (xs : Array Js.Any) : RuntimeM Nat :=
  pure xs.size

@[vir_export] def busyCount (xs : Array Js.Any) : RuntimeM Nat := do
  try
    let _ ← probe
    pure 0
  catch _ =>
    pure xs.size

@[vir_js "test.pure"] opaque pureProbe (b : Bool) : Bool

@[vir_export] def directPure (b : Bool) : Bool := pureProbe b

@[vir_export] def disposeThenPure (b : Bool) : RuntimeM Bool := do
  try
    let _ ← probe
    pure b
  finally
    if pureProbe b then recordOuter

-- The interpreter rejects an unreachable IR body. Exercise retirement from
-- a nested invocation while an eligible JS provider is still on the stack.
@[vir_export] unsafe def trap (n : Nat) : Nat := (unsafeCast n : Empty).elim

end TypedCatch
