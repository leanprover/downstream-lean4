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

open scoped Lean.Vir.Js in
/-- Build a native React dependency array from JS values of different types.
Each entry keeps its identity. Convert Lean data explicitly before using it.
Use `(deps := ← deps#[x, y])` with a Lean effect or `(← deps#[x, y])` with
memo and callback hooks. Pass `(.ofJs (← deps#[x, y]))` with a native effect.
An empty array is distinct from omitting dependencies. -/
scoped macro "deps#[" xs:term,* "]" : term => do
  let values ← xs.getElems.mapM fun value => do
    let value ← Lean.Vir.Js.liftConstructionString value
    Lean.withRef value do
      `(@Lean.Vir.Js.erase _ (by
          first
          | infer_instance
          | fail "React dependencies must be JavaScript values. Convert Lean data explicitly or depend on the inputs of a Lean action.") $value)
  `(show Lean.Vir.RuntimeM Lean.Vir.React.DependencyList from js#[$[$values],*])

/-- Prepare a signal-taking setup as a native React callback. Each invocation
gets a new signal. Cleanup, failed setup and provider disposal abort it. -/
@[inline] def EffectCallback.ofLean (start : Browser.AbortSignal → Browser.DomM Unit) :
    RuntimeM EffectCallback := do
  Browser.AbortSignal.setup (← Js.Function.ofLeanVoid fun signal => (start signal).toRuntime)

namespace Hooks

/-- Persist a mutable Lean `RuntimeRef` across renders of one mounted React
component instance. Unlike `RuntimeRef.new` (which allocates a fresh cell on
each render), `useLeanRef` keeps one stable cell per mounted instance across
re-renders, Strict Mode replay, and `<Suspense>` hide/reveal. Read and write
the ref inside event handlers or effects rather than during render; use
`Hooks.useState` for values that affect rendered output. -/
def useLeanRef {α : Type} (initial : α) : ReactM (Lean.Vir.RuntimeRef α) := do
  let box ← Hooks.useRef
    (← Lean.Vir.Js.Nullable.null (α := Lean.Vir.JSL (Lean.Vir.RuntimeRef α)))
  match Lean.Vir.Js.Nullable.toOption (← Ref.get box) with
  | some handle => Lean.Vir.LeanRef.fromJSL handle
  | none =>
      let cell ← Lean.Vir.RuntimeRef.new initial
      Ref.set box (Lean.Vir.Js.Nullable.ofJs (← Lean.Vir.LeanRef.toJSL cell))
      return cell

@[inline] private def effectDeps (deps : Option DependencyList) : ReactM (Js.UndefinedOr DependencyList) :=
  match deps with
  | none => Js.UndefinedOr.undefined
  | some xs => pure (.ofJs xs)

namespace Cleanup

-- Allocate the release function only after setup succeeds. React decides
-- when to run both callbacks, including on dependency changes and replay.
@[inline] private def toCallback (setup : Browser.DomM (Option (Browser.DomM Unit))) :
    ReactM EffectCallback :=
  Js.Function.ofLean0 <| Browser.DomM.toRuntime do
    let some cleanup ← setup | return ← Js.UndefinedOr.undefined
    return .ofJs (← Browser.DomM.domAction cleanup)

/-- Run a Lean effect after commit. Return the action React should run on
cleanup, or `return none`. Keep the runtime live until React has unmounted.
Omit `deps` for every commit. Use `deps#[]` for no reactive inputs. -/
@[inline] def useEffect (setup : Browser.DomM (Option (Browser.DomM Unit)))
    (deps : Option DependencyList := none) : ReactM Unit := do
  Native.useEffect (← toCallback setup) (← effectDeps deps)

/-- Like `useEffect` with a returned Lean cleanup, before paint in a browser
and as a passive effect without a document. -/
@[inline] def useBrowserLayoutEffect (setup : Browser.DomM (Option (Browser.DomM Unit)))
    (deps : Option DependencyList := none) : ReactM Unit := do
  Native.useBrowserLayoutEffect (← toCallback setup) (← effectDeps deps)

end Cleanup

namespace Dom

/-- Run Lean DOM work after commit. Each setup receives a fresh abort signal.
Pass it to resources that should stop on cleanup, failed setup or host disposal.
Use `Hooks.useEffect (deps := ← deps#[tick]) fun signal => do ...`.
Omit `deps` for every commit. Use `deps#[]` for no reactive inputs.
A native `EffectCallback` takes an explicit `Js.UndefinedOr DependencyList`. -/
@[inline] def useEffect (setup : Browser.AbortSignal → Browser.DomM Unit)
    (deps : Option DependencyList := none) : ReactM Unit := do
  Native.useEffect (← EffectCallback.ofLean setup) (← effectDeps deps)

/-- Run Lean DOM work before paint, falling back to a passive effect without a document.
Use `Hooks.useBrowserLayoutEffect (deps := ← deps#[target]) fun signal => do ...`.
Omit `deps` for every commit. Use `deps#[]` for no reactive inputs.
Cleanup, failed setup and host disposal abort the signal as in `Hooks.useEffect`.
A native `EffectCallback` takes an explicit `Js.UndefinedOr DependencyList`. -/
@[inline] def useBrowserLayoutEffect (setup : Browser.AbortSignal → Browser.DomM Unit)
    (deps : Option DependencyList := none) : ReactM Unit := do
  Native.useBrowserLayoutEffect (← EffectCallback.ofLean setup) (← effectDeps deps)

end Dom

-- Each overload gives a do block or lambda a concrete expected type.
-- Native callbacks pass straight through, preserving function identity.
export Native (useEffect useBrowserLayoutEffect)
export Dom (useEffect useBrowserLayoutEffect)
export Cleanup (useEffect useBrowserLayoutEffect)

end Hooks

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

namespace Root

/-- Hydrate server-rendered markup in `container` with `initialChildren`,
returning a `Root` that unmounts normally with `Root.unmount`. Pass
`identifierPrefix` to match the server render's `useId` prefix. Pass
`onRecoverableError` to observe React's recoverable errors as `Lean.Vir.Error`
(preserving the original JavaScript value via `error.toJs`); the callback is
guarded so it never enters Lean after program retirement. -/
def hydrate [Node.Shape α] [Lean.Vir.JsHandleView α]
    (container : Lean.Vir.Browser.Element) (initialChildren : α)
    (identifierPrefix : Option Lean.Vir.Js.String := none)
    (onRecoverableError : Option (Lean.Vir.Error → Lean.Vir.Browser.DomM Unit) := none) :
    Lean.Vir.Browser.DomM Root := do
  let prefixArg ← match identifierPrefix with
    | some text => pure (Lean.Vir.Js.UndefinedOr.ofJs text)
    | none => Lean.Vir.Js.UndefinedOr.undefined
  let errorArg ← match onRecoverableError with
    | some handler =>
        pure (Lean.Vir.Js.UndefinedOr.ofJs
          (← Lean.Vir.Browser.DomM.domCallback fun err => handler (.js err)))
    | none => Lean.Vir.Js.UndefinedOr.undefined
  Internal.hydrate container (Node.ofJs initialChildren) prefixArg errorArg

end Root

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
