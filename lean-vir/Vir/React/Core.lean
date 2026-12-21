/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.React.Generated

/-!
Native React operations and small compositions over exact JavaScript values.
Native JSX notation lives in `Vir.ProofWidgets.Jsx`.
-/

public section

namespace Lean.Vir.React

/-- React's initializer overload, with exact input, initializer and reducer.
The identity-only definition keeps erased types out of the fixed-arity host ABI. -/
@[inline] def Hooks.useReducerWithInit [Lean.Vir.JsHandleView input]
    (reducer : Reducer state action) (initial : input)
    (init : Lean.Vir.Js.Function1 input state) : ReactM (ReducerTuple state action) := do
  let result ← Hooks.Internal.useReducerWithInit
    (Lean.Vir.JsHandleView.unsafeCast reducer) (Lean.Vir.Js.erase initial)
    (Lean.Vir.JsHandleView.unsafeCast init)
  return Lean.Vir.JsHandleView.unsafeCast result

namespace ElementType

/-- Views the exact native string as an element type, without a host call. -/
@[inline] def tag (tag : @& Lean.Vir.Js.String) : ReactM ElementType :=
  pure (Lean.Vir.JsHandleView.unsafeCast tag)

/-- Checks a native React component type and preserves its exact JavaScript
value. Functions and React's memo, forwardRef and lazy component wrappers are
accepted; strings, elements, local symbols and other values return `none`. -/
def fromComponent? (value : @& Lean.Vir.Js.Any) : ReactM (Option ElementType) := do
  return Lean.Vir.Js.Nullable.toOption (← fromComponentNullable value)

end ElementType

namespace SyntheticEvent

/-- Reads the underlying browser event directly in a `DomM` action. The
synthetic event remains dispatch-scoped, just like `currentTarget`. -/
def nativeEventInDom (event : @& SyntheticEvent) : Lean.Vir.Browser.DomM Lean.Vir.Browser.Event :=
  ReactM.run (Lean.Vir.React.SyntheticEvent.nativeEvent event)

end SyntheticEvent

/-- Creates a native function component from a Lean render callback. -/
def FunctionComponent.ofLean [Lean.Vir.JsHandleView props]
    (render : props → ReactM Node) :
    Lean.Vir.RuntimeM (FunctionComponent props) :=
  Lean.Vir.Js.Function.ofLean render

namespace Node

/-- Views the exact native string as a text node, without a host call. -/
@[inline] def text (value : @& Lean.Vir.Js.String) : ReactM Node :=
  pure (ofJs value)

/--
Builds an element from a native function component and its native props.
The function and its matching native props are passed directly to React.
-/
def functionComponent [Shape α] [Lean.Vir.JsHandleView α] [Lean.Vir.JsHandleView props]
    (component : @& FunctionComponent props)
    (props : @& props)
    (children : @& Lean.Vir.Js.Array α) :
    ReactM Node :=
  createElement (FunctionComponent.asElementType component)
    (Lean.Vir.JsHandleView.unsafeCast props) children

end Node

end Lean.Vir.React
