/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.React

public section

namespace Vir.Fixtures.CollectionTypeFidelity

open Lean.Vir
open Lean.Vir.React

-- Negative checks only elaborate candidate terms; no forged payload is executed.
set_option linter.unusedVariables false

def sameElement {α : Type} (value : Js α) (index : Float) : RuntimeM (Js α) := do
  let array ← Js.Array.empty
  let _ ← Js.Array.push array value
  Js.Array.get array index

def sameJSL {α : Type} (value : JSL α) (index : Float) : RuntimeM (JSL α) :=
  sameElement value index

def mapElement {α β : Type} (array : Js.Array (Js α))
    (callback : Js.Function3 (Js α) (Js Float) (Js.Array (Js α)) (Js β)) : RuntimeM (Js.Array (Js β)) :=
  Js.Array.map array callback

-- A unary JavaScript function is an exact native map callback too: JavaScript
-- supplies index/source; the native function and its arguments behavior are unchanged.
def mapUnaryElement {α β : Type} (array : Js.Array (Js α))
    (callback : Js.Function1 (Js α) (Js β)) : RuntimeM (Js.Array (Js β)) :=
  Js.Array.map array callback

def mapWithIndexedCallback {α β : Type} (array : Js.Array (Js α))
    (callback : Js α → Js Float → Js.Array (Js α) → RuntimeM (Js β)) : RuntimeM (Js.Array (Js β)) := do
  let callback ← Js.Function.ofLean3 callback
  Js.Array.map array callback

def sameNodeListElement {α : Type} (list : Js.NodeList (Js α)) : RuntimeM (Js.Array (Js α)) :=
  Js.NodeList.toArray list

def sameLeanArrayElement {α : Type} (array : Js.Array (Js α)) : RuntimeM (_root_.Array (Js α)) :=
  Js.Array.toLeanArray array

def sameLeanNodeListElement {α : Type} (list : Js.NodeList (Js α)) :
    RuntimeM (_root_.Array (Js α)) :=
  Js.NodeList.toLeanArray list

example {α β : Type} (array : Js.Array (Js α)) : True := by
  fail_if_success
    have unrelated : RuntimeM (_root_.Array (Js β)) := Js.Array.toLeanArray array
  fail_if_success
    have unwrapped : RuntimeM (_root_.Array α) := Js.Array.toLeanArray array
  trivial

example {α β : Type} (list : Js.NodeList (Js α)) : True := by
  fail_if_success
    have unrelated : RuntimeM (Js.Array (Js β)) := Js.NodeList.toArray list
  fail_if_success
    have doubleWrapped : RuntimeM (Js.Array (Js (Js α))) := Js.NodeList.toArray list
  fail_if_success
    have unrelated : RuntimeM (_root_.Array (Js β)) := Js.NodeList.toLeanArray list
  fail_if_success
    have unwrapped : RuntimeM (_root_.Array α) := Js.NodeList.toLeanArray list
  trivial

example {α : Type} (list : Js.NodeList α) : True := by
  fail_if_success
    have unwrapped : RuntimeM (Js.Array (Js α)) := Js.NodeList.toArray list
  trivial

def stateValue {α : Type} (tuple : StateTuple (Js α)) : RuntimeM (Js α) :=
  Js.Tuple2.first tuple

def stateSetter {α : Type} (tuple : StateTuple (Js α)) :
    RuntimeM (StateSetter (Js α)) :=
  Js.Tuple2.second tuple

def reducerValue {state action : Type} (tuple : ReducerTuple (Js state) (Js action)) :
    RuntimeM (Js state) :=
  Js.Tuple2.first tuple

def reducerDispatch {state action : Type} (tuple : ReducerTuple (Js state) (Js action)) :
    RuntimeM (ReducerDispatch (Js state) (Js action)) :=
  Js.Tuple2.second tuple

def sameCallbackInput {α : Type} (value : JSL α) : RuntimeM Unit := do
  let callback ← Js.Function.ofLeanVoid fun (_ : JSL α) => pure ()
  Js.Function.callVoid callback value

-- Unary callbacks preserve their argument type independently of collection
-- indexing and the JSL recovery implementation.
example (value : JSL String) : True := by
  fail_if_success
    have wrongCallbackInput : RuntimeM Unit := do
      let callback ← Js.Function.ofLeanVoid fun (_ : JSL Nat) => pure ()
      Js.Function.callVoid callback value
  trivial

example {α β : Type} (array : Js.Array (Js α)) (index : Float) : True := by
  fail_if_success
    have wrong : RuntimeM (Js β) := Js.Array.get array index
  trivial

example {α β : Type} (array : Js.Array (Js α)) (value : Js β) : True := by
  fail_if_success
    have wrong : RuntimeM Float := Js.Array.push array value
  trivial

example {α β γ : Type} (array : Js.Array (Js α))
    (callback : Js.Function3 (Js α) (Js Float) (Js.Array (Js α)) (Js β)) : True := by
  fail_if_success
    have wrongResult : RuntimeM (Js.Array (Js γ)) := Js.Array.map array callback
  fail_if_success
    have wrongInput : RuntimeM (Js.Array (Js β)) :=
      Js.Array.map array (show Js.Function3 (Js γ) (Js Float) (Js.Array (Js γ)) (Js β) from callback)
  fail_if_success
    have wrongIndex : RuntimeM (Js.Array (Js β)) :=
      Js.Array.map array (show Js.Function3 (Js α) (Js String) (Js.Array (Js α)) (Js β) from callback)
  fail_if_success
    have wrongSource : RuntimeM (Js.Array (Js β)) :=
      Js.Array.map array (show Js.Function3 (Js α) (Js Float) (Js.Array (Js γ)) (Js β) from callback)
  trivial

example (array : Js.Array (Lean.Vir.JSL String)) (index : Float) : True := by
  fail_if_success
    have forged : RuntimeM (JSL Nat) := Js.Array.get array index
  trivial

example (array : Js.Array (Js Nat)) (value : Nat) : True := by
  fail_if_success
    have rawLeanValue : RuntimeM Float := Js.Array.push array value
  trivial

example {α β : Type} (tuple : StateTuple (Js α)) : True := by
  fail_if_success
    have erased : StateTuple (Js β) := tuple
  fail_if_success
    have wrongValue : RuntimeM (Js β) := Js.Tuple2.first tuple
  fail_if_success
    have wrongSetter : RuntimeM (StateSetter (Js β)) := Js.Tuple2.second tuple
  trivial

example {state action other : Type} (tuple : ReducerTuple (Js state) (Js action)) : True := by
  fail_if_success
    have erasedState : ReducerTuple (Js other) (Js action) := tuple
  fail_if_success
    have erasedAction : ReducerTuple (Js state) (Js other) := tuple
  fail_if_success
    have wrongValue : RuntimeM (Js other) := Js.Tuple2.first tuple
  fail_if_success
    have wrongDispatch : RuntimeM (ReducerDispatch (Js state) (Js other)) := Js.Tuple2.second tuple
  trivial

example {α β : Type} (tuple : Js.Tuple2 (Js α) (Js β)) : True := by
  fail_if_success
    have wrongFirst : RuntimeM (Js β) := Js.Tuple2.first tuple
  fail_if_success
    have wrongSecond : RuntimeM (Js α) := Js.Tuple2.second tuple
  trivial

end Vir.Fixtures.CollectionTypeFidelity
