/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Browser

public section

namespace Lean.Vir.React

/-- Source-level name for native React operations; the ordinary runtime effect,
not a purity or hook-ordering boundary. -/
abbrev ReactM (α : Type) : Type :=
  Lean.Vir.RuntimeM α

namespace ReactM

/-- Explicitly lowers a render-construction action at a browser/DOM boundary. -/
def run (action : ReactM α) : Lean.Vir.Browser.DomM α :=
  by
    unfold Lean.Vir.Browser.DomM
    exact action

end ReactM

/-- React root object class created from a browser container element. -/
opaque Root : Type

/-- React element type accepted by `React.createElement`. -/
opaque ElementType : Type

/-- Native React synthetic event, distinct from its underlying browser event.
The supported view is `React.SyntheticEvent<EventTarget, Event>`: target fields
do not promise an element subtype. The nonnullable `currentTarget` view follows
TypeScript and is valid during dispatch; React clears it afterward. Retaining
this handle does not freeze its fields or extend the dispatch lifetime. -/
opaque SyntheticEvent : Type

/-- Native state value or initializer, preserving the original JavaScript value. -/
@[vir_js_interface]
structure Initial (α : Type) where
  private mk ::
  handle : Lean.Vir.JsHandle

@[inline] def Initial.unsafeFromHandle (handle : Lean.Vir.JsHandle) : Initial α :=
  ⟨handle⟩

instance : Lean.Vir.JsHandleView (Initial α) where
  toHandle := Initial.handle
  unsafeFromHandle := Initial.unsafeFromHandle

namespace Initial

/-- Closed membership in React's `S | (() => S)` parameter. Known state types
are checked directly. Functions retain native React initializer semantics. -/
class inductive Accepts : Type → Type → Prop where
  | value (α : Type) [Lean.Vir.JsHandleView α] : Accepts α α
  | initializer (α : Type) [Lean.Vir.JsHandleView α] : Accepts (Lean.Vir.Js.Function0 α) α
  | union (α : Type) [Lean.Vir.JsHandleView α] : Accepts (Initial α) α

attribute [instance] Accepts.value Accepts.initializer Accepts.union
attribute [default_instance 300] Accepts.union
attribute [default_instance 200] Accepts.initializer

/-- Identity widening justified by closed initial-parameter membership. -/
@[inline] def ofJs {α β : Type} [Lean.Vir.JsHandleView β] [Accepts β α]
    (initial : @& β) : Initial α :=
  Lean.Vir.JsHandleView.unsafeCast initial

/-- Passes the exact initial value to React. -/
@[inline] def ofValue [Lean.Vir.JsHandleView α] (value : α) : Initial α :=
  ofJs value

/-- Passes the native initializer for React to invoke. -/
@[inline] def ofInitializer [Lean.Vir.JsHandleView α]
    (initializer : Lean.Vir.Js.Function0 α) : Initial α :=
  ofJs initializer

end Initial

/-- Native state value or functional updater, preserving the original JavaScript value. -/
@[vir_js_interface]
structure SetStateAction (α : Type) where
  private mk ::
  handle : Lean.Vir.JsHandle

@[inline] def SetStateAction.unsafeFromHandle (handle : Lean.Vir.JsHandle) : SetStateAction α :=
  ⟨handle⟩

instance : Lean.Vir.JsHandleView (SetStateAction α) where
  toHandle := SetStateAction.handle
  unsafeFromHandle := SetStateAction.unsafeFromHandle

namespace SetStateAction

/-- Pass the exact value as React's state action. -/
@[inline] def ofValue [Lean.Vir.JsHandleView α] (value : α) : SetStateAction α :=
  Lean.Vir.JsHandleView.unsafeCast value

/-- Pass the exact native updater as React's state action. -/
@[inline] def ofUpdater (update : Lean.Vir.Js.Function1 α α) : SetStateAction α :=
  Lean.Vir.JsHandleView.unsafeCast update

end SetStateAction

/-- Exact state setter accepting a value or functional updater. -/
abbrev StateSetter (α : Type) : Type :=
  Lean.Vir.Js.Function1 (SetStateAction α) Unit

/-- Native JavaScript reducer accepted by React. -/
abbrev Reducer (state action : Type) : Type :=
  Lean.Vir.Js.Function2 state action state

/-- Native JavaScript dispatch function returned by useReducer. -/
abbrev ReducerDispatch (_state action : Type) : Type :=
  Lean.Vir.Js.Function1 action Unit

/-- Exact JavaScript array returned by useState. -/
abbrev StateTuple (α : Type) : Type :=
  Lean.Vir.Js.Tuple2 α (StateSetter α)

/-- Exact JavaScript array returned by useReducer. -/
abbrev ReducerTuple (state action : Type) : Type :=
  Lean.Vir.Js.Tuple2 state (ReducerDispatch state action)

/-- Native JavaScript calculation function accepted by useMemo. -/
abbrev MemoCalculation (α : Type) : Type :=
  Lean.Vir.Js.Function0 α

/-- Native JavaScript setup function returning a cleanup function or undefined. -/
abbrev EffectCallback : Type :=
  Lean.Vir.Js.Function0 (Lean.Vir.Js.UndefinedOr (Lean.Vir.Js.Function0 Unit))

/-- Native unary JavaScript callback used by React and component props. -/
abbrev Callback (α : Type) : Type :=
  Lean.Vir.Js.Function1 α Unit

/-- Native React context object carrying JavaScript values of type `α`. -/
opaque Context (α : Type) : Type

/-- React ref object returned by `useRef`. -/
opaque Ref (α : Type) : Type

/-- React props are ordinary JavaScript objects. -/
abbrev Props : Type :=
  Lean.Vir.Js.Object

namespace Props

/-- Native React props carrying one explicitly named Lean-backed `data` field. -/
opaque WithData (α : Type) : Type

/-- Forget only the declared `data` field shape, preserving the native object. -/
@[inline] def WithData.asProps {α : Type}
    (value : Lean.Vir.Js (WithData α)) : Props :=
  Lean.Vir.JsHandleView.unsafeCast value

end Props

/-- Native `ReactNode`: elements, text, empty values, child arrays and other
values accepted by React, not only `ReactElement` objects. -/
opaque Node : Type

namespace Node

/-- Closed evidence for the supported native `ReactNode` shapes. This proposition
is erased; it neither validates a JavaScript value nor converts a Lean value. -/
class inductive Shape : Type → Prop where
  | node : Shape (Lean.Vir.Js Node)
  | string : Shape (Lean.Vir.Js String)
  | number : Shape (Lean.Vir.Js Float)
  | bigint : Shape (Lean.Vir.Js Nat)
  | boolean : Shape (Lean.Vir.Js Bool)
  | undefined : Shape Lean.Vir.Js.Undefined
  | array {α : Type} : Shape α → Shape (Lean.Vir.Js.Array α)
  | nullable {α : Type} : Shape α → Shape (Lean.Vir.Js.Nullable α)
  | optional {α : Type} : Shape α → Shape (Lean.Vir.Js.UndefinedOr α)

attribute [instance] Shape.node Shape.string Shape.number Shape.bigint Shape.boolean Shape.undefined

-- Only default otherwise unconstrained child arrays after state inference has run.
attribute [default_instance 0] Shape.node

instance [shape : Shape α] : Shape (Lean.Vir.Js.Array α) := .array shape
instance [shape : Shape α] : Shape (Lean.Vir.Js.Nullable α) := .nullable shape
instance [shape : Shape α] : Shape (Lean.Vir.Js.UndefinedOr α) := .optional shape

/-- Widens a supported native value to `ReactNode` without changing its identity,
allocating, or traversing arrays. There is no implicit coercion. -/
@[inline] def ofJs [Shape α] [Lean.Vir.JsHandleView α] (value : @& α) : Lean.Vir.Js Node :=
  Lean.Vir.JsHandleView.unsafeCast value

end Node

/-- A native function component receiving JavaScript props directly from React. -/
abbrev FunctionComponent (props : Type) :=
  Lean.Vir.Js.Function1 props (Lean.Vir.Js Node)

namespace FunctionComponent

/--
Views a function component as the `React.ElementType` accepted by
`React.createElement`. This changes only the Lean phantom type: React receives
the exact same function object, so its component identity is preserved.
-/
@[inline] def asElementType {props : Type}
    (component : FunctionComponent props) : Lean.Vir.Js ElementType :=
  Lean.Vir.JsHandleView.unsafeCast component

end FunctionComponent

/-- React dependency lists are ordinary JavaScript arrays. -/
abbrev DependencyList : Type :=
  Lean.Vir.Js.Array Lean.Vir.Js.Any

end Lean.Vir.React
