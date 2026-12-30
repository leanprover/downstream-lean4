/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Js

public section

namespace Vir.Fixtures.PromiseTypeFidelity

open Lean.Vir

set_option linter.unusedVariables false

def value {α β : Type} (p : Js.Promise (Js α)) (f : Js.Function1 (Js α) (Js β)) :
    RuntimeM (Js.Promise (Js β)) := Js.Promise.thenValue p f

def promise {α β : Type} (p : Js.Promise (Js α)) (f : Js.Function1 (Js α) (Js.Promise (Js β))) :
    RuntimeM (Js.Promise (Js β)) := Js.Promise.thenPromise p f

def both {α β : Type} (p : Js.Promise (Js α)) (f : Js.Function1 (Js α) (Js β))
    (g : Js.Function1 Js.Any (Js β)) : RuntimeM (Js.Promise (Js β)) :=
  Js.Promise.thenValueWithRejection p f g

def recover {α : Type} (p : Js.Promise (Js α)) (g : Js.Function1 Js.Any (Js α)) :
    RuntimeM (Js.Promise (Js α)) := Js.Promise.catchValue p g

def discard {α : Type} (p : Js.Promise (Js α)) (f : Js.Function1 (Js α) Unit) :
    RuntimeM (Js.Promise Js.Undefined) := Js.Promise.thenVoid p f

def discardBoth {α : Type} (p : Js.Promise (Js α)) (f : Js.Function1 (Js α) Unit)
    (g : Js.Function1 Js.Any Unit) : RuntimeM (Js.Promise Js.Undefined) :=
  Js.Promise.thenVoidWithRejection p f g

-- Like the explicit TS subset, this does not compute Awaited or establish
-- runtime settlement shape. Compile only; no foreign payload is executed.
def selectedNested (p : Js.Promise Js.String)
    (f : Js.Function1 Js.String (Js.Promise Js.String)) :
    RuntimeM (Js.Promise (Js.Promise Js.String)) := Js.Promise.thenValue p f

def resolveString (value : Js.String) : RuntimeM (Js.Promise Js.String) :=
  Js.Promise.resolve value

abbrev PendingString := Js.Promise Js.String

def resolveKnown (value : PendingString) : RuntimeM (Js.Promise Js.String) :=
  Js.Promise.resolve value

def resolveNested (value : Js.Promise (Js.Promise Js.String)) : RuntimeM (Js.Promise Js.String) :=
  Js.Promise.resolve value

def resolveOptional (value : Js.Nullable (Js.UndefinedOr (Js.Promise Js.String))) :
    RuntimeM (Js.Promise (Js.Nullable (Js.UndefinedOr Js.String))) :=
  Js.Promise.resolve value

def resolveWith [JsHandleView α] [Js.Promise.Awaited α β] (value : α) : RuntimeM (Js.Promise β) :=
  Js.Promise.resolve value

example [JsHandleView α] (value : α) (promise : Js.Promise Js.String) : True := by
  fail_if_success
    have bad : RuntimeM (Js.Promise (Js.Promise Js.String)) := Js.Promise.resolve promise
  fail_if_success
    have bad : RuntimeM (Js.Promise α) := Js.Promise.resolve value
  trivial

example (p : Js.Promise Js.String) (typedError : Js.Function1 Js.String Js.String)
    (forgedError : Js.Function1 (JSL Nat) Js.String)
    (differentResult : Js.Function1 Js.Any (Js Float)) : True := by
  fail_if_success
    have bad := Js.Promise.catchValue p typedError
  fail_if_success
    have bad := Js.Promise.catchValue p forgedError
  fail_if_success
    have bad := Js.Promise.catchValue p differentResult
  fail_if_success
    have bad := Js.Promise.thenValueWithRejection p typedError differentResult
  fail_if_success
    have bad : RuntimeM (Js.Promise (Js Float)) := Js.Promise.thenValue p typedError
  trivial

-- Skipping a cancelled callback produces undefined, never a replacement string.
example (p : Js.Promise Js.String) (handler : Js.Function1 Js.Any Unit) : True := by
  fail_if_success
    have bad := Js.Promise.catchVoid p handler
  trivial

example (p : Js.Promise Js.String) (wrongInput : Js.Function1 (Js Float) Js.String)
    (wrongPromiseInput : Js.Function1 (Js Float) (Js.Promise Js.String)) : True := by
  fail_if_success
    have bad := Js.Promise.thenValue p wrongInput
  fail_if_success
    have bad := Js.Promise.thenPromise p wrongPromiseInput
  trivial

end Vir.Fixtures.PromiseTypeFidelity
