/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Host
public meta import Vir.Host
public import Vir.Runtime

public section

namespace Lean.Vir

/-- Transport a typed view through the raw JS handle representation. Only
reconstruct a view when the binding has established its JavaScript type. -/
class JsHandleView (α : Type) where
  toHandle : α → JsHandle
  unsafeFromHandle : JsHandle → α

/-- A JavaScript handle with an explicit phantom shape. Unfold only at a reviewed cast. -/
@[expose, irreducible] def Js (_α : Type) : Type := JsHandle

instance {α : Type} : JsHandleView (Js α) where
  toHandle value := by unfold Js at value; exact value
  unsafeFromHandle handle := by unfold Js; exact handle

/-- Internal cast for bindings whose JavaScript contract establishes the result view. -/
@[inline] def JsHandleView.unsafeCast [JsHandleView α] [JsHandleView β] (value : α) : β :=
  JsHandleView.unsafeFromHandle (JsHandleView.toHandle value)

namespace Js

-- Lets generated interfaces in other modules extend this structure
set_option backward.privateInPublic true in
/-- Common parent for nominal JavaScript object interfaces. -/
@[vir_js_interface]
structure ObjectRef where
  private mk ::
  handle : JsHandle

/-- Internal reconstruction for bindings that already know the handle is an object. -/
@[inline] def ObjectRef.unsafeFromHandle (handle : JsHandle) : ObjectRef := ⟨handle⟩

instance : JsHandleView ObjectRef where
  toHandle := ObjectRef.handle
  unsafeFromHandle := ObjectRef.unsafeFromHandle

/-- Evidence that `parent` is the class `α` extends, as in TypeScript. Every `α`
value is then also a `parent` value, unlike with a coercion, which can return
another value. The bindings generate it from the TypeScript declarations. Its
definition is hidden, so only `Extends.unsafeIntro` can claim it. -/
@[class] def Extends (_α : Type) (_parent : outParam Type) : Prop := True

/-- Declares that `α` extends `parent`. Nothing checks this claim. Use it only
for a view whose values JavaScript also accepts as `parent`. -/
theorem Extends.unsafeIntro {α parent : Type} : Extends α parent := by
  unfold Extends; trivial

set_option backward.privateInPublic true in
/-- JavaScript-owned ordinary object. -/
@[vir_js_interface]
structure Object extends ObjectRef where
  private mk ::

@[inline] def Object.unsafeFromHandle (handle : JsHandle) : Object :=
  ⟨ObjectRef.unsafeFromHandle handle⟩

instance : JsHandleView Object where
  toHandle value := value.handle
  unsafeFromHandle := Object.unsafeFromHandle

/-- A JavaScript `Error` object, from any realm, including `TypeError` and
`DOMException`. Narrow a caught value with `e.as? Js.Error`, as
`e instanceof Error` does. -/
@[vir_js_interface]
structure Error extends ObjectRef where
  private mk ::

@[inline] def Error.unsafeFromHandle (handle : JsHandle) : Error :=
  ⟨ObjectRef.unsafeFromHandle handle⟩

instance : JsHandleView Error where
  toHandle value := value.handle
  unsafeFromHandle := Error.unsafeFromHandle

@[inline] instance : CoeOut Error ObjectRef where
  coe := Error.toObjectRef

@[inline] instance : CoeOut Object ObjectRef where
  coe := Object.toObjectRef

instance : JsHandleView Any where
  toHandle value := value.handle
  unsafeFromHandle := Any.unsafeFromHandle

/-- Exact JavaScript undefined. -/
@[vir_js_interface]
structure Undefined where
  private mk ::
  handle : JsHandle

@[inline] def Undefined.unsafeFromHandle (handle : JsHandle) : Undefined :=
  ⟨handle⟩

instance : JsHandleView Undefined where
  toHandle value := value.handle
  unsafeFromHandle := Undefined.unsafeFromHandle

/-- Exact JavaScript string, with native UTF-16 semantics. -/
@[vir_js_interface]
structure String where
  private mk ::
  handle : JsHandle

@[inline] def String.unsafeFromHandle (handle : JsHandle) : String := ⟨handle⟩

/-- For `JsValue.Internal.literal`, the one pure import that makes a JavaScript value. It is not an
instance: an import that forgets `RuntimeM` must be an error. -/
theorem String.nonempty : Nonempty String := JsHandle.nonempty.elim fun handle => ⟨⟨handle⟩⟩

@[inline] instance : JsHandleView String where
  toHandle := String.handle
  unsafeFromHandle := String.unsafeFromHandle

/-- Exact JavaScript value or undefined, indexed by its present view. -/
@[vir_js_interface]
structure UndefinedOr (α : Type) where
  private mk ::
  handle : JsHandle

@[inline] def UndefinedOr.unsafeFromHandle {α : Type} (handle : JsHandle) : (UndefinedOr α) :=
  ⟨handle⟩

instance {α : Type} : JsHandleView (UndefinedOr α) where
  toHandle value := value.handle
  unsafeFromHandle := UndefinedOr.unsafeFromHandle

/-- Exact JavaScript value or null, indexed by its present view. -/
@[vir_js_interface]
structure Nullable (α : Type) where
  private mk ::
  handle : JsHandle

@[inline] def Nullable.unsafeFromHandle {α : Type} (handle : JsHandle) : (Nullable α) :=
  ⟨handle⟩

instance {α : Type} : JsHandleView (Nullable α) where
  toHandle value := value.handle
  unsafeFromHandle := Nullable.unsafeFromHandle

/-- A JavaScript-owned value whose representation as `α` can be checked on demand. -/
@[vir_js_interface]
structure Lazy (α : Type) where
  private mk ::
  handle : JsHandle

@[inline] def Lazy.unsafeFromHandle {α : Type} (handle : JsHandle) : Lazy α :=
  ⟨handle⟩

instance {α : Type} : JsHandleView (Lazy α) where
  toHandle := Lazy.handle
  unsafeFromHandle := Lazy.unsafeFromHandle

/-- JavaScript array with an invariant element view. -/
@[vir_js_interface]
structure Array (α : Type) extends ObjectRef where
  private mk ::

@[inline] def Array.unsafeFromHandle {α : Type} (handle : JsHandle) : (Array α) :=
  ⟨ObjectRef.unsafeFromHandle handle⟩

instance {α : Type} : JsHandleView (Array α) where
  toHandle value := value.handle
  unsafeFromHandle := Array.unsafeFromHandle

/-- JavaScript DOM NodeList indexed by the view returned by indexing. -/
@[vir_js_interface]
structure NodeList (α : Type) extends ObjectRef where
  private mk ::

@[inline] def NodeList.unsafeFromHandle {α : Type} (handle : JsHandle) : (NodeList α) :=
  ⟨ObjectRef.unsafeFromHandle handle⟩

instance {α : Type} : JsHandleView (NodeList α) where
  toHandle value := value.handle
  unsafeFromHandle := NodeList.unsafeFromHandle

/-- Native JavaScript Promise indexed by its settlement view. -/
@[vir_js_interface]
structure Promise (α : Type) extends ObjectRef where
  private mk ::

@[inline] def Promise.unsafeFromHandle {α : Type} (handle : JsHandle) : (Promise α) :=
  ⟨ObjectRef.unsafeFromHandle handle⟩

instance {α : Type} : JsHandleView (Promise α) where
  toHandle value := value.handle
  unsafeFromHandle := Promise.unsafeFromHandle

/-- The fulfillment view selected by native resolution. Portable typed inputs
are the primitive views and their Promise, Nullable and UndefinedOr wrappers.
Use `Js.erase` for an input with an opaque or dynamically determined shape. -/
class Promise.Awaited (input : Type) (result : outParam Type) : Prop where
  private mk ::

instance : Promise.Awaited Any Any := ⟨⟩
instance : Promise.Awaited Undefined Undefined := ⟨⟩
instance : Promise.Awaited String String := ⟨⟩
instance : Promise.Awaited (Lean.Vir.Js Bool) (Lean.Vir.Js Bool) := ⟨⟩
instance : Promise.Awaited (Lean.Vir.Js Float) (Lean.Vir.Js Float) := ⟨⟩
instance : Promise.Awaited (Lean.Vir.Js Nat) (Lean.Vir.Js Nat) := ⟨⟩

instance [Promise.Awaited α β] : Promise.Awaited (Promise α) β := ⟨⟩
instance [Promise.Awaited α β] : Promise.Awaited (Nullable α) (Nullable β) := ⟨⟩
instance [Promise.Awaited α β] : Promise.Awaited (UndefinedOr α) (UndefinedOr β) := ⟨⟩

/-- Native two-element tuple with independent views for its positions. -/
@[vir_js_interface]
structure Tuple2 (α β : Type) extends ObjectRef where
  private mk ::

@[inline] def Tuple2.unsafeFromHandle {α β : Type} (handle : JsHandle) : (Tuple2 α β) :=
  ⟨ObjectRef.unsafeFromHandle handle⟩

instance {α β : Type} : JsHandleView (Tuple2 α β) where
  toHandle value := value.handle
  unsafeFromHandle := Tuple2.unsafeFromHandle

/-- Native zero-argument JavaScript function. -/
@[vir_js_interface]
structure Function0 (result : Type) extends ObjectRef where
  private mk ::

@[inline] def Function0.unsafeFromHandle {result : Type} (handle : JsHandle) : (Function0 result) :=
  ⟨ObjectRef.unsafeFromHandle handle⟩

instance {result : Type} : JsHandleView (Function0 result) where
  toHandle value := value.handle
  unsafeFromHandle := Function0.unsafeFromHandle

/-- Native unary JavaScript function. -/
@[vir_js_interface]
structure Function1 (argument result : Type) extends ObjectRef where
  private mk ::

@[inline] def Function1.unsafeFromHandle {argument result : Type} (handle : JsHandle) : (Function1 argument result) :=
  ⟨ObjectRef.unsafeFromHandle handle⟩

instance {argument result : Type} : JsHandleView (Function1 argument result) where
  toHandle value := value.handle
  unsafeFromHandle := Function1.unsafeFromHandle

/-- Native binary JavaScript function. -/
@[vir_js_interface]
structure Function2 (first second result : Type) extends ObjectRef where
  private mk ::

@[inline] def Function2.unsafeFromHandle {first second result : Type} (handle : JsHandle) : (Function2 first second result) :=
  ⟨ObjectRef.unsafeFromHandle handle⟩

instance {first second result : Type} : JsHandleView (Function2 first second result) where
  toHandle value := value.handle
  unsafeFromHandle := Function2.unsafeFromHandle

/-- Native ternary JavaScript function. -/
@[vir_js_interface]
structure Function3 (first second third result : Type) extends ObjectRef where
  private mk ::

@[inline] def Function3.unsafeFromHandle {first second third result : Type} (handle : JsHandle) : (Function3 first second third result) :=
  ⟨ObjectRef.unsafeFromHandle handle⟩

instance {first second third result : Type} : JsHandleView (Function3 first second third result) where
  toHandle value := value.handle
  unsafeFromHandle := Function3.unsafeFromHandle

/-- Erases a static view while preserving the original JavaScript value and lifetime. -/
@[inline] def erase [JsHandleView α] (value : α) : Any :=
  JsHandleView.unsafeCast value

/-- Any JavaScript value fits where `Js.Any` is expected. It is the same value, so nothing
is converted. A `Js.Any` never becomes another type by itself, as with `unknown` in
TypeScript, and a Lean value such as a `String` still needs an explicit conversion. Active under `open scoped Lean.Vir.Js`. -/
scoped instance {α : Type} [JsHandleView α] : CoeHead α Any := ⟨erase⟩

/-- Decodes a parsed `json-safe-v1` value. Instances can be derived or built from element decoders. -/
class FromJsonSafe (α : Type) where
  decode : (value : @& Any) → RuntimeM (Except _root_.String α)

/-- Materialize a parsed `json-safe-v1` value in the current runtime.
The error result describes an input mismatch. Runtime failures propagate
through `RuntimeM`. -/
@[inline] def decode? [FromJsonSafe α] (value : @& Any) : RuntimeM (Except _root_.String α) :=
  FromJsonSafe.decode value

/-- Decode the retained JavaScript value with the selected codec in this runtime. -/
@[inline] def Lazy.decode? [FromJsonSafe α] (value : @& Lazy α) : RuntimeM (Except _root_.String α) :=
  FromJsonSafe.decode (JsHandleView.unsafeCast value)

/-- View the retained JavaScript value without decoding it. -/
@[inline] def Lazy.toAny (value : Lazy α) : Any := Js.erase value

namespace UndefinedOr

/-- Widens the view while preserving the original JavaScript value. -/
@[inline] def ofJs [JsHandleView α] (value : α) : UndefinedOr α :=
  JsHandleView.unsafeCast value

end UndefinedOr

namespace Nullable

/-- Test the native resource root for JS null. Keep the extern monomorphic. -/
@[extern "vir_resource_is_null"]
opaque isNullNative (value : @& JsHandle) : Bool

/-- Widens the view while preserving the original JavaScript value. -/
@[inline] def ofJs [JsHandleView α] (value : α) : Nullable α :=
  JsHandleView.unsafeCast value

end Nullable

namespace Function

/-- Closed evidence for the native JavaScript function families. -/
class inductive Shape : Type → Prop where
  | nullary (result : Type) : Shape (Function0 result)
  | unary (argument result : Type) : Shape (Function1 argument result)
  | binary (first second result : Type) : Shape (Function2 first second result)
  | ternary (first second third result : Type) : Shape (Function3 first second third result)

attribute [instance] Shape.nullary Shape.unary Shape.binary Shape.ternary

/-- Array traversals invoke the same native function with all three arguments.
A Lean unary bridge ignores the index and source. -/
@[inline] instance instUnaryArrayMap {α β : Type} :
    CoeHead (Function1 α β) (Function3 α (Lean.Vir.Js Float) (Array α) β) where
  coe := JsHandleView.unsafeCast

end Function

end Js

namespace LeanRef

/-- Phantom marker for a Lean-owned value retained by a self-owning JavaScript object. -/
opaque Handle (α : Type) : Type

end LeanRef

/-- JavaScript object whose reachability owns a retained Lean value. -/
abbrev JSL (α : Type) : Type :=
  Js (LeanRef.Handle α)

end Lean.Vir
