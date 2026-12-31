/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Js.Generated
public meta import Vir.Js.Deriving

public section

namespace Lean.Vir

/-- Convert Lean text to a native JavaScript string with `JsValue.ofString`.
Bind the result once to reuse it across several properties or children. -/
@[expose, inline] def _root_.String.toJs (text : @& String) : RuntimeM Js.String :=
  JsValue.ofString text

/--
Converts a `Nat` to an exact JavaScript number in `0..9007199254740991`
(`Number.MAX_SAFE_INTEGER`), or returns `none` above that range.
Checks the bound in `Nat` before converting to `Float`; never rounds or clamps
an out-of-range input. Unlike `ofNat`, this returns a number, not a bigint.
-/
def JsValue.ofNatNumber? (value : Nat) : RuntimeM (Option (Js Float)) := do
  if value ≤ 9007199254740991 then
    return some (← JsValue.ofFloat value.toFloat)
  else
    return none

namespace Js

namespace String

/-- First matching UTF-16 code-unit index, or `none` when absent. -/
@[inline] def indexOf (value search : @& Lean.Vir.Js.String) : RuntimeM (Option Nat) := do
  let index ← Internal.indexOf value search
  return if index < 0 then none else some index.toUInt64.toNat

/-- Last matching UTF-16 code-unit index, or `none` when absent. -/
@[inline] def lastIndexOf (value search : @& Lean.Vir.Js.String) : RuntimeM (Option Nat) := do
  let index ← Internal.lastIndexOf value search
  return if index < 0 then none else some index.toUInt64.toNat

end String

namespace Object

/-- A reusable native property name for constructing own data properties. -/
structure Key where
  private mk ::
  private value : Lean.Vir.Js.String

/-- Convert a Lean property name once and retain the native key for repeated writes. -/
@[inline] def Key.fromString (name : _root_.String) : RuntimeM Key := do
  return ⟨← name.toJs⟩

/-- Reuse an existing native JavaScript string as a property key. -/
@[inline] def Key.ofJs (name : Lean.Vir.Js.String) : Key := ⟨name⟩

/-- Define or replace an own writable, enumerable, configurable data property.
Unlike `Js.Object.set`, this does not invoke an inherited setter. -/
@[inline] def Key.set
    {α : Type}
    [Lean.Vir.JsHandleView α]
    (key : Key)
    (object : Lean.Vir.Js.Object)
    (value : @& α) : RuntimeM Unit :=
  Lean.Vir.Js.Construction.field object key.value value

end Object

namespace Number

/-- Per-runtime handles for a caller-selected table of consecutive safe indices. -/
structure IndexTable (size : Nat) where
  private mk ::
  private values : Vector (Lean.Vir.Js Float) size

/-- Convert indices `0` through `size - 1` once. The `UInt32` size keeps every
index in JavaScript's exact integer range. Keep each table local to the runtime
that created it; there is no global cache. -/
def IndexTable.create (size : UInt32) : RuntimeM (IndexTable size.toNat) := do
  let values ← Vector.ofFnM fun index : Fin size.toNat =>
    Lean.Vir.JsValue.ofFloat index.val.toFloat
  return ⟨values⟩

/-- Retrieve a cached value with a statically bounded index. -/
@[inline] def IndexTable.get (table : IndexTable size) (index : Fin size) : Lean.Vir.Js Float :=
  table.values.get index

/-- Retrieve a cached value by `Nat`, returning `none` when it is out of range. -/
@[inline] def IndexTable.get? (table : IndexTable size) (index : Nat) : Option (Lean.Vir.Js Float) :=
  if h : index < size then some (table.get ⟨index, h⟩) else none

end Number

/-- An effectful JS string literal; expands to the explicit UTF-8 string conversion. -/
scoped macro "js#" value:str : term => `(Lean.Vir.JsValue.ofString $value)

/-- Native template interpolation: embedded Js values undergo JavaScript ToString
left-to-right, once each. Literal syntax uses Lean's interpolation escapes. -/
scoped syntax:max "js#!" interpolatedStr(term) : term

macro_rules
  | `(js#! $text:interpolatedStr) => do
    let mut result ← `(Lean.Vir.JsValue.ofString "")
    let mut started := false
    for chunk in text.raw.getArgs do
      match chunk.isInterpolatedStrLit? with
      | some literal =>
          if literal.isEmpty then continue
          let literal ← `(Lean.Vir.JsValue.ofString $(Lean.quote literal))
          if !started then
            result := literal
          else
            result ← `(do
              let text ← ($result)
              Lean.Vir.Js.String.concat text (← ($literal)))
          started := true
      | none =>
          let value : Lean.TSyntax `term := ⟨chunk⟩
          result ← `(do
            let text ← ($result)
            Lean.Vir.Js.String.interpolate text $value)
          started := true
    return result

/-- Binds the two native tuple entries, evaluating the source once and projecting
indices 0 then 1. This is indexed projection, not JavaScript iterator destructuring. -/
scoped macro "js#let" "(" first:ident "," second:ident ")" " ← " value:term : doElem =>
  `(doElem| do
    let tuple ← ($value)
    let $first ← Lean.Vir.Js.Tuple2.first tuple
    let $second ← Lean.Vir.Js.Tuple2.second tuple)

scoped macro "js#let" "(" first:ident "," second:ident ")" " := " value:term : doElem =>
  `(doElem| js#let ($first, $second) ← pure $value)

/-- Construction-only literal lifting; other expressions retain their effect semantics. -/
meta partial def liftConstructionString (value : Lean.TSyntax `term) :
    Lean.MacroM (Lean.TSyntax `term) :=
  match value with
  | `(js# $literal:str) => `(← Lean.Vir.JsValue.ofString $literal)
  | `(js#! $text:interpolatedStr) => `(← js#! $text)
  | `(($inner:term)) => liftConstructionString inner
  | _ => pure value

/-- Native object construction. Field values are exact JS values; conversions are explicit. -/
scoped syntax "js%{" (str " := " term),* "}" : term

macro_rules
  | `(js%{ $[$names:str := $values:term],* }) => do
    let object ← Lean.Macro.addMacroScope `object
    let object := Lean.mkIdent object
    let writes ← names.zip values |>.mapM fun (name, value) => do
      if (name : Lean.TSyntax `str).getString == "__proto__" then
        Lean.Macro.throwErrorAt name.raw "native object literals do not support `__proto__`; use explicit property operations for prototype semantics"
      let value ← liftConstructionString value
      `(doElem| Lean.Vir.Js.Construction.field $object
          (← Lean.Vir.JsValue.ofString $name) $value)
    `(do
      let $object ← Lean.Vir.Js.Object.empty
      $[$writes:doElem]*
      pure $object)

/-- Fills a new native array. The element type comes from the expected type, so
the elements coerce to it. -/
@[inline] def Construction.array [Monad m] [MonadLiftT RuntimeM m]
    (fill : Lean.Vir.Js.Array α → m Unit) : m (Lean.Vir.Js.Array α) := do
  let array ← (Lean.Vir.Js.Array.empty : RuntimeM (Lean.Vir.Js.Array α))
  fill array
  return array

/-- Native array construction without an intermediate Lean array. -/
scoped syntax "js#[" term,* "]" : term

macro_rules
  | `(js#[ $values:term,* ]) => do
    let array ← Lean.Macro.addMacroScope `array
    let array := Lean.mkIdent array
    let writes ← values.getElems.mapM fun value => do
      let value ← liftConstructionString value
      `(doElem| Lean.Vir.Js.Construction.element $array $value)
    `(Lean.Vir.Js.Construction.array fun $array => do
      $[$writes:doElem]*
      pure ())

/-- Expected JavaScript shape rejected by a checked cast. -/
structure TypeConvError where
  expected : _root_.String
deriving BEq, Repr

/--
Checked narrowing from an erased JavaScript value to a target view.

Instances own the relevant JavaScript predicate. A successful check preserves
the exact JavaScript value; it does not decode, copy, or wrap it.
-/
class Cast (m : Type → Type) (target : Type) [JsHandleView target] where
  expected : _root_.String
  check : @& Lean.Vir.Js.Any → m (Option target)

/-- Build a checked cast from a predicate that recognizes the target view.
Only the Boolean crosses back from the host. On success Lean reuses the
original handle, so checking the result never needs to read the value's `then`. -/
@[inline, instance_reducible] def Cast.ofPredicate [Monad m] [JsHandleView target] (expected : _root_.String)
    (accepts : @& Lean.Vir.Js.Any → m Bool) : Cast m target where
  expected := expected
  check value := do
    if ← accepts value then return some (JsHandleView.unsafeCast value)
    else return none

/-- Returns a checked JavaScript narrowing as an `Option`. -/
def cast? [JsHandleView target] [Cast m target]
    (value : @& Lean.Vir.Js.Any) : m (Option target) :=
  Cast.check value

/--
Narrows an erased JavaScript value with the predicate selected by `Cast`.
-/
def cast [Monad m] [JsHandleView target] [Cast m target]
    (value : @& Lean.Vir.Js.Any) : m (Except TypeConvError target) := do
  match ← cast? value with
  | some result => pure (.ok result)
  | none => pure (.error { expected := Cast.expected (m := m) (target := target) })

/--
Checks whether a view is also a `target` view, as in `element.as? HTMLCanvasElement`.

Any view reaches this through its parents. The target's `Cast` instance owns
the native check, and a success keeps the exact JavaScript value.
-/
@[inline] def ObjectRef.as? (self : ObjectRef) (target : Type)
    [JsHandleView target] [Cast m target] : m (Option target) :=
  cast? (erase self)

/-- Checks a value of unknown type, as in `(← event.getDetail).as? Js.String`. -/
@[inline] def Any.as? (self : Any) (target : Type) [JsHandleView target] [Cast m target] :
    m (Option target) :=
  cast? self

/-- Checked native primitive narrowing. Identity casts occur only after typeof. -/
instance : Cast RuntimeM Lean.Vir.Js.String :=
  Cast.ofPredicate "string" String.isString

instance : Cast RuntimeM (Lean.Vir.Js Float) :=
  Cast.ofPredicate "number" Number.isNumber

instance : Cast RuntimeM (Lean.Vir.Js Bool) :=
  Cast.ofPredicate "boolean" Boolean.isBoolean

/-- Checked narrowing to a JavaScript `Error`, from any realm (`Error.isError`). -/
instance : Cast RuntimeM Lean.Vir.Js.Error :=
  Cast.ofPredicate "Error" Error.isError

namespace Nullable

/-- Tests a borrowed JavaScript value for exact native null. -/
@[inline] def isNull {α : Type} (value : @& Lean.Vir.Js.Nullable α) : Bool :=
  isNullNative value.handle

/-- Views a known non-null resource without allocating a new handle. -/
@[inline] def get [JsHandleView α] (value : Lean.Vir.Js.Nullable α)
    (_ : isNull value = false) : α :=
  JsHandleView.unsafeFromHandle value.handle

/-- Keeps the same native resource when the value is present. -/
def toOption [JsHandleView α] (value : @& Lean.Vir.Js.Nullable α) : Option α :=
  if h : isNull value = false then some (get value h) else none

/--
Checks a present value with the target's `Cast` instance, as in
`(← event.getTarget).as? HTMLInputElement`. Null gives `none` without running the check.
-/
@[inline] def as? [Pure m] (self : Lean.Vir.Js.Nullable α) (target : Type)
    [JsHandleView target] [Cast m target] : m (Option target) :=
  if isNull self then pure none else cast? (erase self)

/-- Reads a nullable number, such as `(← input.getSelectionStart).toFloat?`. -/
def toFloat? (value : @& Lean.Vir.Js.Nullable (Lean.Vir.Js Float)) : RuntimeM (Option Float) :=
  (toOption value).mapM JsValue.toFloat

def ofOption [JsHandleView α] (value : Option α) : RuntimeM (Lean.Vir.Js.Nullable α) :=
  match value with
  | none => null
  | some value => pure (ofJs value)

end Nullable

namespace UndefinedOr

/-- `undefined` for `none`, and otherwise the value itself. -/
@[inline] def ofOption [JsHandleView α] (value : Option α) : RuntimeM (Lean.Vir.Js.UndefinedOr α) :=
  match value with
  | none => undefined
  | some value => pure (ofJs value)

/-- Inspects native absence without decoding or copying a present value. -/
def toOption [JsHandleView α] (value : @& Lean.Vir.Js.UndefinedOr α) : RuntimeM (Option α) := do
  if ← isUndefined value then
    pure none
  else
    some <$> get value

/--
Checks a present value with the target's `Cast` instance.
Undefined gives `none` without running the check.
-/
@[inline] def as? [Monad m] [MonadLiftT RuntimeM m] (self : Lean.Vir.Js.UndefinedOr α)
    (target : Type) [JsHandleView target] [Cast m target] : m (Option target) := do
  if ← self.isUndefined then return none
  cast? (erase self)

end UndefinedOr

/-- The exact result of JavaScript's `JSON.stringify(value)`: the text, or `undefined` for a value
that has none. See `JSON.stringify`. -/
@[inline] def JSON.stringify? [JsHandleView α] (value : α) :
    RuntimeM (Lean.Vir.Js.UndefinedOr Lean.Vir.Js.String) :=
  Internal.stringify value

/-- Writes a JavaScript value as JSON text, as `JSON.stringify(value)` does in TypeScript.
JavaScript gives `undefined` instead of text for `undefined`, a function, a symbol, or an object
whose `toJSON` gives one of these. Unlike JavaScript, VIR throws an `Error` there. Use
`JSON.stringify?` for the exact JavaScript result. Both throw what JavaScript throws: a TypeError
for a value that contains itself or a `BigInt`, or what a getter or a `toJSON` method throws. -/
def JSON.stringify [JsHandleView α] (value : α) : RuntimeM Lean.Vir.Js.String := do
  let text ← JSON.stringify? value
  if ← text.isUndefined then throw (.new "JSON.stringify: the value has no JSON text")
  return JsHandleView.unsafeCast text

/-- Loops until `entry` gives `none` for an index, as JavaScript's list iterators do. -/
@[expose, inline] def Internal.forEntries [Monad m] (entry : Float → m (Option α)) (init : β)
    (body : α → β → m (ForInStep β)) : m β := do
  let mut state := init
  let mut index : Float := 0
  repeat
    let some value ← entry index | break
    match ← body value state with
    | .done result => return result
    | .yield next => state := next
    index := index + 1
  return state

/-- `for value in array do ...` is `for (const value of array)`. It reads each entry
when the loop reaches it, so it sees changes the body makes. A hole is `undefined`.
Unlike in JavaScript, a custom `Symbol.iterator` is ignored. -/
@[inline] instance [JsHandleView α] [Monad m] [MonadLiftT RuntimeM m] :
    ForIn m (Lean.Vir.Js.Array α) α where
  forIn array := Internal.forEntries fun index => liftM (m := RuntimeM) do
    if index < (← Array.length array) then some <$> Array.get array index else return none

/-- `for node in nodes do ...` is `for (const node of nodes)`. A live list can
change during the loop, as in JavaScript. A custom `Symbol.iterator` is ignored. -/
@[inline] instance [JsHandleView α] [Monad m] [MonadLiftT RuntimeM m] :
    ForIn m (Lean.Vir.Js.NodeList α) α where
  forIn nodes := Internal.forEntries fun index => liftM (m := RuntimeM) do
    return Nullable.toOption (← NodeList.item nodes index)

namespace Array

/-- Builds a native JavaScript array from JavaScript-owned values. -/
def ofArray [JsHandleView α]
    (values : _root_.Array α) :
    RuntimeM (Lean.Vir.Js.Array α) := do
  let array ← empty
  for value in values do
    let _ ← push array value
  pure array

/-- Collects Lean views of the entries, preserving native values and unchecked-index semantics. -/
def toLeanArray [JsHandleView α]
    (array : @& Lean.Vir.Js.Array α) :
    RuntimeM (_root_.Array α) := do
  let size := (← length array).toUInt64.toNat
  let mut values := _root_.Array.mkEmpty size
  for index in [:size] do
    values := values.push (← get array index.toFloat)
  pure values

private def decodeJsonSafe [FromJsonSafe α] (value : @& Lean.Vir.Js.Any) :
    RuntimeM (Except _root_.String (_root_.Array α)) := do
  unless ← isArray value do return .error "expected an array"
  let array : Lean.Vir.Js.Array Lean.Vir.Js.Any := JsHandleView.unsafeCast value
  let size := (← length array).toUInt64.toNat
  let mut result := #[]
  for index in [:size] do
    match ← decode? (← get array index.toFloat) with
    | .ok item => result := result.push item
    | .error message => return .error s!"[{index}]: {message}"
  return .ok result

/-- Decodes a JSON array with the element decoder, stopping at the first mismatch. -/
@[no_expose] instance (priority := low) [FromJsonSafe α] : FromJsonSafe (_root_.Array α) :=
  ⟨decodeJsonSafe⟩

/-- Decodes the same JSON array representation as `Array` and preserves order. -/
@[no_expose] instance (priority := low) [FromJsonSafe α] : FromJsonSafe (List α) :=
  ⟨fun value => Except.map _root_.Array.toList <$> decodeJsonSafe value⟩

end Array

namespace NodeList

/-- Materializes independent Lean resource handles for the entries of a `NodeList`. -/
def toLeanArray [JsHandleView α]
    (nodes : @& Lean.Vir.Js.NodeList α) :
    RuntimeM (_root_.Array α) := do
  let size := (← length nodes).toUInt64.toNat
  let mut values := _root_.Array.mkEmpty size
  for index in [:size] do
    -- A live NodeList can shrink after the length snapshot.
    if let some value := Lean.Vir.Js.Nullable.toOption (← item nodes index.toFloat) then
      values := values.push value
  pure values

end NodeList

namespace Function0
@[inherit_doc Function.call0] abbrev call := @Function.call0
@[inherit_doc Function.call0Void] abbrev callVoid := @Function.call0Void
end Function0

namespace Function1
export Function (call callVoid)
end Function1

namespace Function2
@[inherit_doc Function.call2] abbrev call := @Function.call2
@[inherit_doc Function.call2Void] abbrev callVoid := @Function.call2Void
end Function2

namespace Function3
@[inherit_doc Function.call3] abbrev call := @Function.call3
@[inherit_doc Function.call3Void] abbrev callVoid := @Function.call3Void
end Function3

/-- An effect whose actions can be the body of a native callback. -/
class CallbackM (m : Type → Type) extends Monad m, MonadLiftT RuntimeM m where
  toRuntime : m α → RuntimeM α

instance : CallbackM RuntimeM where
  toRuntime action := action

/--
What a promise resolves to when a `then` or `catch` callback returns `result`.
As in JavaScript, a returned promise is followed to its value, and a callback
that returns nothing (`Unit`) resolves to `undefined`.

If Lean finds no instance, the callback returns a Lean value, which needs a
conversion such as `toJs`, or a `catch` callback does not match its promise.
-/
class Promise.CallbackResult (result : Type) (value : outParam Type) where
  /-- `promise.then(run)` -/
  chain [JsHandleView α] : Promise α → (α → RuntimeM result) → RuntimeM (Promise value)
  /-- `promise.catch(run)` -/
  recover : Promise value → (Any → RuntimeM result) → RuntimeM (Promise value)

namespace Promise

-- The callback's own result is a `result`. Only the promise that JavaScript
-- makes from it holds a `value`, so this cast must not leave this section.
@[inline] private def settle [JsHandleView result] (promise : Promise result) : Promise value :=
  JsHandleView.unsafeCast promise

@[inline] private def chainView [JsHandleView α] [JsHandleView result] (promise : Promise α)
    (run : α → RuntimeM result) : RuntimeM (Promise value) := do
  return settle (← promise.thenValue (← Function.ofLean run))

@[inline] private def recoverView [JsHandleView result] (promise : Promise value)
    (run : Any → RuntimeM result) : RuntimeM (Promise value) := do
  return settle (← (JsHandleView.unsafeCast promise : Promise result).catchValue (← Function.ofLean run))

@[no_expose] instance (priority := low) [JsHandleView α] : CallbackResult α α where
  chain := chainView
  recover := recoverView
@[no_expose] instance [CallbackResult α β] : CallbackResult (Promise α) β where
  chain := chainView
  recover := recoverView
@[no_expose] instance [CallbackResult α β] : CallbackResult (Nullable α) (Nullable β) where
  chain := chainView
  recover := recoverView
@[no_expose] instance [CallbackResult α β] : CallbackResult (UndefinedOr α) (UndefinedOr β) where
  chain := chainView
  recover := recoverView

/-- Attach a native rejection handler that returns `undefined`. A successful
promise passes through without invoking a callback. -/
@[inline] def catchVoid (promise : Promise Undefined) (onRejected : Function1 Any Unit) :
    RuntimeM (Promise Undefined) :=
  -- Native void callbacks return JS undefined, represented by Unit on the Lean side.
  promise.catchValue (JsHandleView.unsafeCast onRejected : Function1 Any Undefined)

@[no_expose] instance : CallbackResult Unit Undefined where
  chain promise run := do promise.thenVoid (← Function.ofLeanVoid run)
  recover promise run := do promise.catchVoid (← Function.ofLeanVoid run)

/-- What JavaScript resolves a `result` to. This is `CallbackResult` without its defaults. -/
class Follows (result : Type) (value : outParam Type) : Prop where
  private mk ::
instance [CallbackResult α β] : Follows α β := ⟨⟩

/-- Compares two types after Lean has found both. -/
class SameType (α β : Type) : Prop where
  private mk ::
instance : SameType α α := ⟨⟩

-- Defaults for a callback whose result type is not known from its body. They are
-- not ordinary instances. Each one checks that following `α` gives `α`, so it
-- cannot leave a promise in the type of a value. That takes two steps, because
-- a search for `Follows α α` could skip an instance that gives another type.
/-- Types a callback that only throws or rejects, such as a `catch` that logs and rethrows. -/
@[default_instance, reducible] def CallbackResult.ofRejection [JsHandleView α] [Follows α β]
    [SameType α β] : CallbackResult (Promise α) α where
  chain := chainView
  recover := recoverView
/-- Types a callback that only returns an absent value, such as `Js.Nullable.null`. -/
@[default_instance low, reducible] def CallbackResult.ofAbsence [JsHandleView α] [Follows α β]
    [SameType α β] : CallbackResult α α where
  chain := chainView
  recover := recoverView

/--
Runs `onFulfilled` with the promise's value, as `promise.then(...)` does in
JavaScript, and returns the new promise. The callback can return a JavaScript
value, another promise, which is followed, or nothing. An error it throws
rejects the new promise.

```
let data ← response.then fun r => r.json
```
-/
@[inline] def «then» [CallbackM m] [JsHandleView α] [CallbackResult result β]
    (promise : Promise α) (onFulfilled : α → m result) : m (Promise β) := do
  CallbackResult.chain promise fun value => CallbackM.toRuntime (onFulfilled value)

/--
Runs `onRejected` with the reason if the promise is rejected, as
`promise.catch(...)` does in JavaScript, and returns the new promise. The
callback gives a replacement of the promise's own type: a value, a promise of
one, or nothing for a `Promise Undefined`. As in `try … catch e`, use
`e.message`, `e.as?` or `throw e`. An error it throws rejects the new promise.
Put `catch` after `then` to handle errors from both.
-/
@[inline] def «catch» [CallbackM m] [CallbackResult result α]
    (promise : Promise α) (onRejected : Lean.Vir.Error → m result) : m (Promise α) := do
  CallbackResult.recover promise fun reason => CallbackM.toRuntime (onRejected (.js reason))

end Promise

end Js

namespace Error

/--
Checks a caught JavaScript value with the target's `Js.Cast` instance.
The native checks for `DOMException` and `Js.Error` work across frames where
`instanceof` can fail. A Lean error gives `none`.
-/
def as? [Pure m] (self : Error) (target : Type) [JsHandleView target] [Js.Cast m target] :
    m (Option target) :=
  match self with
  | .lean _ => pure none
  | .js value => Js.cast? value

/--
The error's `name`, as `e.name` reads it: `"Error"` for a Lean error, or the
thrown value's string `name`, as in `"SyntaxError"` or `"TypeError"`. `none` if
the thrown value has no string `name`.
-/
def name? : Error → RuntimeM (Option _root_.String)
  | .lean _ => pure (some "Error")
  | .js value => do
    match Js.Nullable.toOption (← Js.Error.nameOf value) with
    | some name => return some (← JsValue.toString name)
    | none => return none

/--
The error's message, as `e.message` reads it: a Lean error's message, or the
thrown value's string `message`, falling back to `String(value)`.
-/
def message : Error → RuntimeM _root_.String
  | .lean message => pure message
  | .js value => do JsValue.toString (← Js.Error.messageOf value)

/--
Converts this error to a JavaScript value: the thrown value itself, or for a
Lean error, a new `Error` with the same message. An error that escapes an export
instead follows the export's own rules for reporting it.
-/
def toJs : Error → RuntimeM Js.Any
  | .lean message => do return Js.erase (← Js.Error.create (← JsValue.ofString message))
  | .js value => pure value

end Error

end Lean.Vir
