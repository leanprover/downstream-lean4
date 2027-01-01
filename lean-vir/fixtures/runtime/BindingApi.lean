/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

import all Vir.Browser.Types
import all Vir.Js.Types
import all Vir.React.Types
public import Vir.ProofWidgets.Jsx
public import Vir.UI.React
public meta import Lean.Elab.Command
import Vir
meta import Vir.Compiler.Interface.Classify.Signature
import BindingImports

open Lean.Vir
open Lean.Vir.Browser

-- A JavaScript value widens to `Js.Any` only where the scope below is open.
example (_text : Js.String) : True := by
  fail_if_success have _ : Js.Any := _text
  trivial

open scoped Lean.Vir.Js

-- Importing the extensions must not add VIR policies to the binding namespaces.
example : True := by
  fail_if_success have _ := @React.Hooks.useDismiss
  fail_if_success have _ := @React.Hooks.useFloating
  fail_if_success have _ := @React.Hooks.useRovingFocus
  fail_if_success have _ := @React.Hooks.useLeanRef
  fail_if_success have _ := @React.Hooks.useBrowserLayoutEffect
  fail_if_success have _ := @React.Hooks.Native.useBrowserLayoutEffect
  fail_if_success have _ := @React.Hooks.Internal.useBrowserLayoutEffect
  fail_if_success have _ := @React.Hooks.useCommittedEffect
  fail_if_success have _ := @React.Hooks.Native.useCommittedEffect
  fail_if_success have _ := @React.Hooks.Native.committedAttemptIsCurrent
  fail_if_success have _ := @Browser.Internal.addDismissLayer
  fail_if_success have _ := @Browser.Internal.observeResizeUntilAbort
  fail_if_success have _ := @Document.addDismissLayer
  fail_if_success have _ := @Element.observeGeometry
  trivial

-- JSX literals need no Jsx scope and can be the final do-block action.
example (label : Js.String) : React.ReactM React.Node := do
  let child := jsx%{<span>{label}</span>}
  jsx%{ <div>{child}<br/>{jsx%{<strong>{label}</strong>}}</div> }

-- Importing JSX leaves Lean comparisons and ordinary do statements available.
example (n : Nat) : Id Nat := do
  if n < 3 then
    return n
  return 3

-- Closing tags remain case-sensitive under the delimited notation.
example : True := by
  fail_if_success have _ : React.ReactM React.Node := jsx%{<div></span>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<div></Div>}
  trivial

-- Tuple notation keeps native position types and a hygienic temporary.
example (tuple : Js.Tuple2 Js.String (Js Bool)) : RuntimeM (Js Bool) := do
  js#let (text, flag) := tuple
  let _ : Js.String := text
  return flag

example (source : RuntimeM (Js.Tuple2 Js.String (Js Bool))) : RuntimeM Js.String := do
  js#let (tuple, flag) ← source
  let _ : Js Bool := flag
  return tuple

example (_tuple : Js.Tuple2 Js.String (Js Bool)) (_pair : Js.String × Js Bool)
    (_array : Js.Array Js.String) : True := by
  fail_if_success
    have _ : RuntimeM Js.String := do
      js#let (text, flag) := _tuple
      return flag
  fail_if_success
    have _ : RuntimeM Js.String := do
      js#let (text, flag) := _pair
      return text
  fail_if_success
    have _ : RuntimeM Js.String := do
      js#let (text, flag) := _array
      return text
  trivial

-- Default inference is initializer-first; result annotations still take priority.
private def inferredValue (value : Js.String) := React.Hooks.useState (React.Initial.ofValue value)
private def inferredInitializer (value : Js.Function0 Js.String) := React.Hooks.useState value
private def inferredFunction (value : Js.Function0 (Js.Function0 Js.String)) :=
  React.Hooks.useState value
private def inferredGeneric (value : Js α) := React.Hooks.useState (React.Initial.ofValue value)
private def inferredUnion (value : React.Initial (Js α)) := React.Hooks.useState value
private def inferredVoidThunk (value : Js.Function0 (Js.Function0 Unit)) := React.Hooks.useState value
private def inferredUnaryThunk (value : Js.Function0 (Js.Function1 Js.String Unit)) :=
  React.Hooks.useState value

example : Js.String → React.ReactM (React.StateTuple Js.String) := inferredValue
example : Js.Function0 Js.String → React.ReactM (React.StateTuple Js.String) := inferredInitializer
example : Js.Function0 (Js.Function0 Js.String) →
    React.ReactM (React.StateTuple (Js.Function0 Js.String)) := inferredFunction
example : Js α → React.ReactM (React.StateTuple (Js α)) := inferredGeneric
example : React.Initial (Js α) → React.ReactM (React.StateTuple (Js α)) := inferredUnion
example : Js.Function0 (Js.Function0 Unit) →
    React.ReactM (React.StateTuple (Js.Function0 Unit)) := inferredVoidThunk
example : Js.Function0 (Js.Function1 Js.String Unit) →
    React.ReactM (React.StateTuple (Js.Function1 Js.String Unit)) := inferredUnaryThunk

example (value : Js.String) : React.ReactM (React.StateTuple Js.String) :=
  React.Hooks.useState value

example (value : Js.Function0 Js.String) :
    React.ReactM (React.StateTuple (Js.Function0 Js.String)) :=
  React.Hooks.useState value

example (value : Js.Function0 Js.String) :=
  React.Hooks.useState (α := Js.Function0 Js.String) value

example (value : Js.Function0 Unit) :=
  React.Hooks.useState (α := Js.Function0 Unit) value

example (value : Js.Function1 Js.String Js.String) :
    React.ReactM (React.StateTuple (Js.Function1 Js.String Js.String)) :=
  React.Hooks.useState value

-- Explicit union widenings remain available, without changing callable semantics.
example (value : Js.String) : React.ReactM (React.StateTuple Js.String) :=
  React.Hooks.useState (React.Initial.ofValue value)

example (initializer : Js.Function0 Js.String) :
    React.ReactM (React.StateTuple Js.String) :=
  React.Hooks.useState (React.Initial.ofInitializer initializer)

example (handler : Js.Function1 Js.String Unit) :
    React.ReactM (React.StateTuple (Js.Function1 Js.String Unit)) := do
  let initializer ← Js.Function.ofLean0 (pure handler)
  React.Hooks.useState (React.Initial.ofInitializer initializer)

example (value : Js.String) :
    Js.erase (React.Initial.ofValue value) = Js.erase value := rfl

example (initializer : Js.Function0 Js.String) :
    Js.erase (React.Initial.ofInitializer initializer) = Js.erase initializer := rfl

example (_value : Js.String) (_initializer : Js.Function0 Js.String)
    (_void : Js.Function0 Unit) (_unary : Js.Function1 Js.String Js.String) : True := by
  fail_if_success have _ : React.ReactM (React.StateTuple (Js Bool)) := React.Hooks.useState _value
  fail_if_success have _ : React.ReactM (React.StateTuple (Js Bool)) := React.Hooks.useState _initializer
  fail_if_success have _ : React.ReactM (React.StateTuple (Js Bool)) :=
    React.Hooks.useState (React.Initial.ofInitializer _initializer)
  fail_if_success have _ := React.Initial.ofInitializer _void
  fail_if_success have _ := React.Initial.ofInitializer _unary
  fail_if_success have _ : React.ReactM (React.StateTuple Js.String) := React.Hooks.useState _void
  fail_if_success have _ : React.ReactM (React.StateTuple Js.String) := React.Hooks.useState _unary
  fail_if_success have _ := React.Hooks.useStateNative
  fail_if_success have _ := React.Root.renderNative
  fail_if_success have _ := React.Node.createElementNative
  fail_if_success have _ := React.Node.fragmentNative
  trivial

-- No contextual state type: no universal default may silently accept callables.
example (_void : Js.Function0 Unit) (_unary : Js.Function1 Js.String Js.String)
    (_binary : Js.Function2 Js.String Js.String Js.String)
    (_ternary : Js.Function3 Js.String Js.String Js.String Unit)
    (_decoded : Js.Function0 String) (_value : Js.String) (_generic : Js α) : True := by
  fail_if_success have _ := React.Hooks.useState _void
  fail_if_success have _ := React.Hooks.useState _unary
  fail_if_success have _ := React.Hooks.useState _binary
  fail_if_success have _ := React.Hooks.useState _ternary
  fail_if_success have _ := React.Hooks.useState _decoded
  fail_if_success have _ := React.Hooks.useState _value
  fail_if_success have _ := React.Hooks.useState _generic
  trivial

example : React.ReactM React.Node := do
  let values : Js.Array React.Node ← Js.Array.empty
  let state ← React.Hooks.useState (React.Initial.ofValue values)
  let count ← UI.React.useLeanRef (0 : Nat)
  React.Hooks.useEffect do
    count.modify (· + 1)
    return none
  jsx%{<div>{← Js.Tuple2.first state}</div>}

-- Host-import proofs are checked in their telescope and excluded from JS args.
private noncomputable opaque proofPrefixSignature {α : Type} [React.Node.Shape α] (_h : True)
    (value : @& Js α) : RuntimeM (Js α)
private noncomputable opaque propositionPrefixSignature {p : Prop} (_h : p)
    (value : @& Js.String) : RuntimeM Js.String
private noncomputable opaque dataInstanceSignature {α : Type} [evidence : Inhabited α]
    (value : @& Js α) : RuntimeM (Js α)
private noncomputable opaque lateProofSignature (value : @& Js.String) (_h : True) : RuntimeM Js.String

run_cmd Lean.Elab.Command.liftCoreM do
  for (name, expectedPrefix) in [( ``proofPrefixSignature, 3), (``propositionPrefixSignature, 2)] do
    let type := (← Lean.getConstInfo name).type
    let .ok signature ← Vir.Interface.classifyHostImportSignature type
      | throwError "proof-prefix signature rejected"
    unless signature.erasedPrefixArgs == expectedPrefix && signature.args.size == 1 do
      throwError "proof prefix leaked into host arguments"
  let dataType := (← Lean.getConstInfo ``dataInstanceSignature).type
  let .error (.implicitOrInstanceArgument _) ← Vir.Interface.classifyHostImportSignature dataType
    | throwError "data-carrying instance accepted as a proof"
  let lateType := (← Lean.getConstInfo ``lateProofSignature).type
  let .error (.runtimeErasedParameterAfterArguments _) ← Vir.Interface.classifyHostImportSignature lateType
    | throwError "proof after runtime argument accepted"

-- Native function aliases preserve arity and complete result relationships.
example (body : RuntimeM Js.String) : RuntimeM (React.MemoCalculation Js.String) :=
  Js.Function.ofLean0 body

-- DOM conversion is an explicit identity, not an implicit lift or a renamed effect.
example (body : DomM Unit) :
    DomM.toRuntime body = (by unfold DomM at body; exact body) := rfl

example (_body : DomM Unit) : True := by
  fail_if_success have _ : RuntimeM Unit := _body
  trivial

example (cleanup : RuntimeM Unit) : RuntimeM (React.EffectCallback) :=
  Js.Function.ofLean0 do
    let release ← Js.Function.ofLean0Void cleanup
    pure (Js.UndefinedOr.ofJs release)

example : RuntimeM (React.EffectCallback) :=
  Js.Function.ofLean0 (Js.UndefinedOr.undefined)

example (reduce : Js.String → Js Bool → RuntimeM Js.String) :
    RuntimeM (React.Reducer Js.String (Js Bool)) := Js.Function.ofLean2 reduce

example (setter : React.StateSetter Js.String) (value : Js.String)
    (update : Js.Function1 Js.String Js.String) : RuntimeM Unit := do
  Js.Function.callVoid setter (React.SetStateAction.ofValue value)
  Js.Function.callVoid setter (React.SetStateAction.ofUpdater update)

example (_unary : Js.Function1 Js.String Js.String)
    (_void : Js.Function0 Unit) (_string : Js.Function0 Js.String)
    (_wrongReducer : Js.Function2 Js.String (Js Bool) (Js Bool))
    (_wrongUpdate : Js.Function1 Js.String (Js Bool)) : True := by
  fail_if_success have _ : React.EffectCallback := _void
  fail_if_success have _ : React.EffectCallback := _string
  fail_if_success have _ : React.MemoCalculation Js.String := _unary
  fail_if_success have _ : React.Reducer Js.String (Js Bool) := _wrongReducer
  fail_if_success have _ : React.SetStateAction Js.String :=
    React.SetStateAction.ofUpdater _wrongUpdate
  trivial

-- Phantom shapes remain distinct unless a cast explicitly unfolds the handle view.
example (_value : Js.String) (_values : Js.Array Js.String) : True := by
  fail_if_success have _ : Js Bool := _value
  fail_if_success have _ : Js.Array (Js Bool) := _values
  fail_if_success have _ : Js.String = Js Bool := rfl
  trivial

-- An explicit cast needs only the identity term, even in an importing module.
example {α β : Type} (value : Js α) : Js β := by
  unfold Js at *
  exact value

-- Literal notation constructs native containers; interpolation does not encode Lean data.
example (value : Js.String) : RuntimeM Js.Object :=
  js%{ "value" := value }

-- A computed Lean string crosses the boundary explicitly. Native text can be reused.
example : js#"hello" = "hello".toJs := rfl
example (text : String) : text.toJs = JsValue.ofString text := rfl
example (key text : String) : React.ReactM React.Node := do
  let label ← text.toJs
  let props ← js%{ "key" := (← key.toJs), "title" := label }
  jsx%{<span @props={props}>{label}</span>}
example (key text : String) : React.ReactM React.Node := do
  jsx%{<span key={← key.toJs}>{← text.toJs}</span>}
example (_text : String) : True := by
  fail_if_success have _ : Js.String := _text
  fail_if_success have _ : RuntimeM Js.Object := js%{ "value" := _text }
  fail_if_success have _ : RuntimeM Js.Object := js%{ "value" := _text.toJs }
  fail_if_success have _ : React.ReactM React.Node := jsx%{<span title={_text}/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<span title={_text.toJs}/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<span>{_text}</span>}
  trivial

-- Only explicit string literals are lifted in construction positions.
example : RuntimeM Js.Object := js%{ "value" := js#"native" }
example : React.ReactM React.Node := jsx%{<span title={js#"native"}/>}
example : RuntimeM Js.String := js#"still an action"
example (action : RuntimeM Js.String) : RuntimeM Js.Object :=
  js%{ "value" := (← action) }
-- Definitional equality verifies order and multiplicity, not only the result type.
example (action : RuntimeM Js.String) :
    (js%{ "first" := js#"a", "middle" := (← action), "last" := js#"b" }) =
    (js%{ "first" := (← js#"a"), "middle" := (← action), "last" := (← js#"b") }) := rfl
example : (jsx%{<span title={js#"native"}/>} : React.ReactM React.Node) =
    jsx%{<span title={(← js#"native")}/>} := rfl
example (_action : RuntimeM Js.String) : True := by
  fail_if_success have _ : RuntimeM Js.Object := js%{ "value" := _action }
  fail_if_success have _ : React.ReactM React.Node := jsx%{<span title={_action}/>}
  trivial

-- Literal construction must not invoke Object.prototype's legacy setter.
example (_value : Js.Object) (Component : React.FunctionComponent React.Props) : True := by
  let _ := Component
  fail_if_success have _ : RuntimeM Js.Object := js%{ "__proto__" := _value }
  fail_if_success have _ : React.ReactM React.Node := jsx%{<div __proto__={_value}/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<div __proto__={_value}></div>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<Component __proto__={_value}/>}
  trivial

-- Other names remain ordinary properties; general assignment is still available.
example (value : Js.Object) : RuntimeM Js.Object :=
  js%{ "constructor" := value, "prototype" := value }

example (object value : Js.Object) : RuntimeM Unit := do
  Js.Object.set object (← js#"__proto__") value

example (first second : Js.String) : RuntimeM (Js.Array Js.String) :=
  js#[first, second]

example (text : Js.String) : RuntimeM Float := Js.String.length text

example (value : Js.String) : React.ReactM React.Node :=
  jsx%{<span title={value}>{React.Node.text value}</span>}

-- Native children are inserted unchanged, not converted to Lean collections.
example [JsHandleView α] [React.Node.Shape α] (value : α) : React.Node := React.Node.ofJs value

example [JsHandleView α] [React.Node.Shape α] (value : α) :
    Js.erase (React.Node.ofJs value) = Js.erase value := rfl

example (root : React.Root) (values : Js.Array (Js.UndefinedOr (Js.Nullable Js.String))) :
    DomM Unit := React.Root.render root values

example (tag : React.ElementType) (props : React.Props) (values : Js.Array Js.String) :
    React.ReactM React.Node := React.Node.createElement tag props values

example (props : React.Props) (values : Js.Array Js.String) :
    React.ReactM React.Node := React.Node.fragment props values

example (props : React.Props) : React.ReactM React.Node := do
  React.Node.fragment props (← Js.Array.empty)

example (_root : React.Root) (_props : React.Props) (_object : Js.Object)
    (_values : Js.Array Js.Any) : True := by
  fail_if_success have _ := React.Root.render _root _object
  fail_if_success have _ := React.Node.fragment _props _values
  trivial

example (node : React.Node) (text : Js.String) (number : Js Float) (bigint : Js Nat)
    (flag : Js Bool) (absent : Js.Undefined) : True := by
  have _ := React.Node.ofJs node
  have _ := React.Node.ofJs text
  have _ := React.Node.ofJs number
  have _ := React.Node.ofJs bigint
  have _ := React.Node.ofJs flag
  have _ := React.Node.ofJs absent
  trivial

example (_object : Js.Object) (_any : Js.Any) (_lean : JSL String)
    (_pending : Js.Promise Js.String) (_fn : Js.Function0 Js.String)
    (_values : Array React.Node) (_action : RuntimeM Js.String) : True := by
  fail_if_success have _ := React.Node.ofJs _object
  fail_if_success have _ := React.Node.ofJs _any
  fail_if_success have _ := React.Node.ofJs _lean
  fail_if_success have _ := React.Node.ofJs _pending
  fail_if_success have _ := React.Node.ofJs _fn
  fail_if_success have _ := React.Node.ofJs _values
  fail_if_success have _ := React.Node.ofJs _action
  trivial

example : True := by
  fail_if_success have _ : React.Node.Shape Js.Object := inferInstance
  trivial

example (node : React.Node) (text : Js.String) (nodes : Js.Array React.Node) :
    React.ReactM React.Node := jsx%{<div>{node}{text}{nodes}</div>}

example (node : React.Node) :
    (jsx%{<div>{node}</div>} : React.ReactM React.Node) =
      jsx%{<div>{React.Node.ofJs node}</div>} := rfl

example (text : Js.String) :
    (jsx%{<div>{text}</div>} : React.ReactM React.Node) =
      jsx%{<div>{React.Node.ofJs text}</div>} := rfl

example [JsHandleView α] [React.Node.Shape α] (value : α) : React.ReactM React.Node :=
  jsx%{<div>{value}</div>}

example (action : RuntimeM React.Node) : React.ReactM React.Node :=
  jsx%{<div>{action}</div>}

example (values : Js.Array Js.String) (render : Js.Function1 Js.String React.Node) :
    React.ReactM React.Node := jsx%{<div>{values.map (β := React.Node) render}</div>}

example (text : RuntimeM Js.String) (nodes : React.ReactM (Js.Array React.Node)) :
    React.ReactM React.Node := jsx%{<div>{text}{nodes}</div>}

example : React.ReactM React.Node := jsx%{<div>{js#"native text"}</div>}

example (nullable : Js.Nullable React.Node) (optional : Js.UndefinedOr Js.String)
    (absent : Js.Undefined) (flag : Js Bool) (number : Js Float) (bigint : Js Nat)
    (nested : Js.Array (Js.Nullable Js.String)) : React.ReactM React.Node :=
  jsx%{<div>{nullable}{optional}{absent}{flag}{number}{bigint}{nested}</div>}

example (values : Js.Array Js.String) : RuntimeM React.Node := do
  let render ← Js.Function.ofLean3 fun (text : Js.String) (_ : Js Float)
      (_ : Js.Array Js.String) => jsx%{<span>{text}</span>}
  jsx%{<div>{values.map render}</div>}

example : RuntimeM (Js.Function1 Js.String React.Node) :=
  Js.Function.ofLean fun (text : Js.String) => jsx%{<span>{text}</span>}

example : RuntimeM (Js.Array Js.String) := js#[js#"a", (js#"b"), ((js#"c"))]

example : RuntimeM Js.Object := js%{ "value" := ((js#"native")) }

example : React.ReactM React.Node := jsx%{<span title={((js#"native"))}/>}

example (_nullable : Js.Nullable Js.Object) (_any : Js.Any)
    (_values : Js.Array Js.Any) (_action : RuntimeM (Js.Array Js.Object)) : True := by
  fail_if_success have _ : RuntimeM React.Node := jsx%{<div>{_nullable}</div>}
  fail_if_success have _ : RuntimeM React.Node := jsx%{<div>{_any}</div>}
  fail_if_success have _ : RuntimeM React.Node := jsx%{<div>{_values}</div>}
  fail_if_success have _ : RuntimeM React.Node := jsx%{<div>{_action}</div>}
  trivial

example (_action : RuntimeM Js.String) : True := by
  fail_if_success have _ : RuntimeM (Js.Array Js.String) := js#[_action]
  fail_if_success have _ : RuntimeM Js.Object := js%{ "value" := (_action) }
  fail_if_success have _ : RuntimeM React.Node := jsx%{<span title={(_action)}/>}
  trivial

example (_raw : Js.Object) (_nodes : Array React.Node)
    (_actions : Js.Array (Js (RuntimeM React.Node)))
    (_leanActions : Array (React.ReactM React.Node))
    (_arrayAction : RuntimeM (Array React.Node)) : True := by
  fail_if_success have _ : React.ReactM React.Node := jsx%{<div>{_raw}</div>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<div>{_nodes}</div>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<div>{_actions}</div>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<div>{_leanActions}</div>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<div>{_arrayAction}</div>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<div>{..._nodes}</div>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<div>{..._leanActions}</div>}
  trivial

#guard_msgs in
example (Component : React.FunctionComponent ((React.Props.WithData String)))
    (props : (React.Props.WithData String)) : React.ReactM React.Node :=
  jsx%{<Component @props={props} />}

#guard_msgs in
example (Component : React.FunctionComponent React.Props)
    (props : React.Props) : React.ReactM React.Node :=
  jsx%{<Component @props={props}></Component>}

-- Exact props are not object spread, and cannot be mixed with field writes.
example (_props : React.Props) : True := by
  fail_if_success have _ : React.ReactM React.Node := jsx%{<span {..._props}/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<span {_props}/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<span @props={_props} id="mixed"/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<span id="mixed" @props={_props}/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<span @props="raw"/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<span @props/>}
  trivial

-- Upstream HTML syntax: character references, comments, whitespace normalization,
-- boolean attributes, void elements, case-sensitive end tags, and single-root checks.
example :
    (jsx%{<span title="a &amp; &quot;b&quot;">hello &lt;world&gt; $1</span>} :
      React.ReactM React.Node) =
    (show React.ReactM React.Node from do
      let props ← Js.Construction.objectFromFields
        #[("title", Js.erase (← JsValue.ofString "a & \"b\""))]
      let children ← Js.Construction.arrayFromValues
        #[← React.Node.text (← JsValue.ofString "hello <world> $1")]
      React.Node.createElement (← React.ElementType.tag (← JsValue.ofString "span"))
        props children) := rfl

example :
    (jsx%{
      <!-- leading comment -->
      <span>
        <!-- inner -->hello<!-- mid -->   world
      </span>
      <!-- trailing comment -->
    } : React.ReactM React.Node) =
    jsx%{<span>hello   world</span>} := rfl

-- The parser leaves the whitespace following an interpolation for the text run.
example (a b : Js.String) :
    (jsx%{<span>{a} {b} c</span>} : React.ReactM React.Node) =
    jsx%{<span>{a}&#32;{b}&#32;c</span>} := rfl

-- A quoted attribute is still a Lean string literal before reference decoding.
example :
    (jsx%{<span className="a\nb"/>} : React.ReactM React.Node) =
    jsx%{<span className="a&#10;b"/>} := rfl

example :
    (jsx%{<input disabled/>} : React.ReactM React.Node) =
    jsx%{<input disabled={(← JsValue.ofBool true)}/>} := rfl

structure FlagProps where
  disabled : Js Bool

example (Toggle : React.FunctionComponent (Js FlagProps)) :
    (jsx%{<Toggle disabled/>} : React.ReactM React.Node) =
    jsx%{<Toggle disabled={(← JsValue.ofBool true)}/>} := rfl

-- Uppercase components matching HTML void tag names may still have children.
example (Input : React.FunctionComponent React.Props) : React.ReactM React.Node :=
  jsx%{<Input>child</Input>}

-- Only source whitespace and comments may surround the root.
/-- error: `jsx%{...}` must contain a single root element, not text -/
#guard_msgs in
example : React.ReactM React.Node := jsx%{ &#32; <span/> }

/-- error: `jsx%{...}` must contain a single root element, not text -/
#guard_msgs in
example : React.ReactM React.Node := jsx%{<span/><!-- trailing -->&#9;}

example (_text : Js.String) : True := by
  fail_if_success have _ : React.ReactM React.Node := jsx%{}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<!-- comment only -->}
  fail_if_success have _ : React.ReactM React.Node := jsx%{plain text}
  fail_if_success have _ : React.ReactM React.Node := jsx%{{_text}}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<span/><span/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<div></span>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<div></DIV>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<br></br>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<input>x</input>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<div __proto__/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<div __proto__="x"/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<span title="a &bogus;"/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<span>a &bogus;</span>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<span>a & b</span>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<span>a &</span>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<My-Component/>}
  trivial

-- A schema describes native properties, not an allocated Lean record.
structure NativeProps where
  title : Js.String
  values : Js.Array Js.String
  ref : Js.Any

example (Component : React.FunctionComponent (Js NativeProps)) (ref : Js.Any)
    (key : Js.String) (number : Js Float) (bigint : Js Nat)
    (optional : Js.UndefinedOr Js.String) (nullable : Js.Nullable Js.String) : RuntimeM Unit := do
  let _ ← jsx%{<Component key={key} title="x" values={(← Js.Array.empty)} ref={ref}/>}
  let _ ← jsx%{<Component key={number} title="x" values={(← Js.Array.empty)} ref={ref}/>}
  let _ ← jsx%{<Component key={bigint} title="x" values={(← Js.Array.empty)} ref={ref}/>}
  let _ ← jsx%{<Component key={optional} title="x" values={(← Js.Array.empty)} ref={ref}/>}
  let _ ← jsx%{<Component key={nullable} title="x" values={(← Js.Array.empty)} ref={ref}/>}
  let _ ← jsx%{<Component key={js#"literal"} title="x" values={(← Js.Array.empty)} ref={ref}/>}
  pure ()

example (Component : React.FunctionComponent (Js NativeProps)) (ref : Js.Any)
    (_key : Js Bool) (_object : Js.Object) (_any : Js.Any) : True := by
  let _ := Component
  let _ := ref
  fail_if_success have _ : React.ReactM React.Node :=
    jsx%{<Component key={_key} title="x" values={(← Js.Array.empty)} ref={ref}/>}
  fail_if_success have _ : React.ReactM React.Node :=
    jsx%{<Component key={_object} title="x" values={(← Js.Array.empty)} ref={ref}/>}
  fail_if_success have _ : React.ReactM React.Node :=
    jsx%{<Component key={_any} title="x" values={(← Js.Array.empty)} ref={ref}/>}
  fail_if_success have _ : React.ReactM React.Node :=
    jsx%{<Component key="a" key="b" title="x" values={(← Js.Array.empty)} ref={ref}/>}
  fail_if_success have _ : React.ReactM React.Node :=
    jsx%{<Component key title="x" values={(← Js.Array.empty)} ref={ref}/>}
  fail_if_success have _ : React.ReactM React.Node :=
    jsx%{<Component title values={(← Js.Array.empty)} ref={ref}/>}
  trivial

example (_text : Js.String) (_number : Js Float) : True := by
  fail_if_success have _ : RuntimeM (Js.Array Js.String) := js#[_text, _number]
  fail_if_success have _ : RuntimeM (Js.Array Js.String) := js#[_number]
  trivial

#guard_msgs in
example (Component : React.FunctionComponent (Js NativeProps)) (ref : Js.Any) : React.ReactM React.Node :=
  jsx%{<Component title="native" values={(← Js.Array.empty)} ref={ref}></Component>}

#guard_msgs in
example (Component : React.FunctionComponent (Js NativeProps)) (ref : Js.Any) : React.ReactM React.Node :=
  jsx%{<Component title="native" values={(← Js.Array.empty)} ref={ref}/>}

#guard_msgs in
example (Component : React.FunctionComponent (Js NativeProps)) (ref : Js.Any) : React.ReactM React.Node :=
  jsx%{<Component title={js#"native"} values={(← Js.Array.empty)} ref={ref}/>}

example (Component : React.FunctionComponent (Js NativeProps)) (ref : Js.Any) :
    (jsx%{<Component title={js#"native"} values={(← Js.Array.empty)} ref={ref}/>} : React.ReactM React.Node) =
    jsx%{<Component title={(← js#"native")} values={(← Js.Array.empty)} ref={ref}/>} := rfl

example (Component : React.FunctionComponent (Js NativeProps)) (_ref : Js.Any) : True := by
  let _ := Component
  fail_if_success have _ : React.ReactM React.Node :=
    jsx%{<Component title={js#"native"} values={js#"not an array"} ref={_ref}/>}
  trivial

#guard_msgs in
example (Component : React.FunctionComponent (Js NativeProps)) (props : Js NativeProps) : React.ReactM React.Node :=
  jsx%{<Component @props={props}/>}

#guard_msgs in
example (props : Js NativeProps) : RuntimeM Js.String := js_field% props "title"

example (component : React.FunctionComponent (Js NativeProps)) (_title : Js.String)
    (_values : Js.Array Js.String) (_ref : Js.Any) (_wrong : Js Float) (_raw : Js.Object) : True := by
  let Component := component
  fail_if_success have _ : React.ReactM React.Node := jsx%{<Component title={_title} ref={_ref}/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<Component title={_wrong} values={_values} ref={_ref}/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<Component title="a" title="b" values={_values} ref={_ref}/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<Component title={_title} values={_values} ref={_ref} extra="x"/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<Component @props={_raw}/>}
  fail_if_success have _ : RuntimeM Js.String := js_field% _raw "title"
  trivial

example (_props : Js NativeProps) : True := by
  fail_if_success have _ : RuntimeM (Js Float) := js_field% _props "title"
  fail_if_success have _ : RuntimeM Js.String := js_field% _props "missing"
  trivial

structure NonNativeProps where
  title : String
structure ParameterizedProps (α : Type) where
  value : Js α
structure InheritedProps extends NativeProps where
  extra : Js.String
structure ReservedProps where
  __proto__ : Js.Any
structure KeyProps where
  key : Js.String
structure ChildrenProps where
  children : Js.Array React.Node

-- Deliberately bounded schema support; these are not unchecked cast routes.
example (_nonNative : Js NonNativeProps) (_parameterized : Js (ParameterizedProps String))
    (_inherited : Js InheritedProps) (_reserved : Js ReservedProps)
    (_key : Js KeyProps) (_children : Js ChildrenProps) : True := by
  fail_if_success have _ : RuntimeM Js.String := js_field% _nonNative "title"
  fail_if_success have _ : RuntimeM Js.String := js_field% _parameterized "value"
  fail_if_success have _ : RuntimeM Js.String := js_field% _inherited "title"
  fail_if_success have _ : RuntimeM Js.Any := js_field% _reserved "__proto__"
  fail_if_success have _ : RuntimeM Js.String := js_field% _key "key"
  fail_if_success have _ : RuntimeM (Js.Array React.Node) := js_field% _children "children"
  trivial

example (_value : String) (_callback : DomM Unit)
    (_component : React.FunctionComponent ((React.Props.WithData String)))
    (_props : (React.Props.WithData Nat)) : True := by
  fail_if_success have _ : RuntimeM Js.Object := js%{ "value" := _value }
  fail_if_success have _ : RuntimeM (Js.Array Js.String) := js#[_value]
  fail_if_success have _ : React.ReactM React.Node := jsx%{<span title={_value} />}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<button onClick={_callback} />}
  fail_if_success have _ := React.Node.functionComponent _component _props
  trivial

-- Application data shapes cannot be silently interchanged or inferred from an object.
example (_props : (React.Props.WithData String)) : True := by
  fail_if_success have _ : (React.Props.WithData Nat) := _props
  fail_if_success have _ : RuntimeM (JSL Nat) := React.Props.WithData.data _props
  trivial

example (_component : React.FunctionComponent ((React.Props.WithData String)))
    (_props : (React.Props.WithData Nat)) (_children : Js.Array React.Node) : True := by
  fail_if_success have _ := React.Node.functionComponent _component _props _children
  trivial

-- The short names preserve the native value boundary, not Lean conversions.
example (console : Console) (message : Js.String) : RuntimeM Unit :=
  Console.log console message

example (ctx : CanvasRenderingContext2D) (x y width height : Float) : DomM Unit :=
  CanvasRenderingContext2D.fillRect ctx x y width height

example (callback : DomM Unit) (delay : Float) : DomM (Timeout) :=
  Timer.setTimeout callback delay

example (callback : Float → DomM Unit) : DomM (AnimationFrame) :=
  Animation.requestAnimationFrame callback

example (array : Js.Array (Js α)) (index : Float) : RuntimeM (Js α) :=
  Js.Array.get array index

example (setup : React.EffectCallback) : React.ReactM Unit := do
  React.Hooks.useEffect setup (← Js.UndefinedOr.undefined)

example (setup : React.EffectCallback) (deps : React.DependencyList) : React.ReactM Unit :=
  React.Hooks.useEffect setup (Js.UndefinedOr.ofJs deps)

open scoped Lean.Vir.React in
example (setup : React.EffectCallback) (target : EventTarget) (tick : Js.Function0 Js.String)
    (active : Bool) : React.ReactM Unit := do
  let flag ← JsValue.ofBool active
  let deps ← deps#[target, tick, flag, js#"key", (js#!"active={flag}")]
  React.Hooks.useEffect setup (.ofJs deps)
  UI.React.useBrowserLayoutEffect setup (.ofJs (← deps#[]))
  let _ ← React.Hooks.useMemo tick deps
  let _ ← React.Hooks.useCallback tick deps
  pure ()

-- The literal adds no conversions or wrappers around native entries.
open scoped Lean.Vir.React in
example (target : EventTarget) (tick : Js.Function0 Unit) (active : Bool) :
    deps#[target, tick, ← JsValue.ofBool active] =
    js#[Js.erase target, Js.erase tick, Js.erase (← JsValue.ofBool active)] := rfl

open scoped Lean.Vir.React in
example (_run : DomM Unit) (_f : Nat → Nat) (_s : Js.String) : True := by
  fail_if_success have _ := deps#["text"]
  fail_if_success have _ := deps#[true]
  fail_if_success have _ := deps#[_run]
  fail_if_success have _ := deps#[_f]
  fail_if_success have _ : RuntimeM (Js.Array Js.String) := deps#[_s]
  trivial

-- Each hook accepts a returned cleanup, an explicit cancellation signal or
-- an existing JS callback. Ordinary timers retain their two-argument types.
example : (DomM Unit → Float → DomM Interval) := Timer.setInterval
example : (DomM Unit → Float → DomM Timeout) := Timer.setTimeout

open scoped Lean.Vir.React in
example (tick : Js.Function0 Unit) (native : React.EffectCallback)
    (xs : Js.UndefinedOr React.DependencyList) : React.ReactM Unit := do
  React.Hooks.useEffect (deps := ← deps#[tick]) do
    let id ← Timer.setInterval tick.callVoid 1000
    return Timer.clearInterval id
  UI.React.useBrowserLayoutEffect do
    tick.callVoid
    return none
  React.Hooks.useEffect fun signal => do
    unless ← signal.aborted do tick.callVoid
  Lean.Vir.UI.React.useBrowserLayoutEffect fun signal => do
    if ← signal.aborted then return
    tick.callVoid
  UI.React.useBrowserLayoutEffect native xs
  Lean.Vir.React.Hooks.useEffect native xs

open scoped Lean.Vir.React in
example (selection : Js.Any) (selectionSignal : AbortSignal)
    (fetchPage : AbortSignal → DomM (Js.Promise Js.Any))
    (onReply : Js.Any → DomM Unit) (onError : Lean.Vir.Error → DomM Unit) :
    React.ReactM Unit := do
  UI.React.useCommittedEffect
    (deps := ← deps#[selection])
    (signal := some selectionSignal)
    fun signal isCurrent => do
      let promise ←
        try fetchPage signal
        catch
          | .js reason => Js.Promise.reject reason
          | err => throw err
      let _ ← DomM.onSettled promise
        (fun reply => do if ← isCurrent then onReply reply)
        (fun err => do if ← isCurrent then onError err)
        (signal := some signal)
  UI.React.useCommittedEffect fun signal isCurrent => do
    if ← isCurrent then
      unless ← signal.aborted do pure ()

example (setup : AbortSignal → DomM Unit) (xs : React.DependencyList) : React.ReactM Unit :=
  React.Hooks.useEffect setup xs

example (_setup : AbortSignal → DomM Unit) (_action : DomM Unit) (_signal : AbortSignal) : True := by
  fail_if_success have _ := React.Hooks.useEffect _action
  fail_if_success have _ := React.Hooks.useEffect _setup true
  fail_if_success have _ := React.Hooks.useEffect fun (_ : AbortSignal) => pure true
  fail_if_success have _ := React.Hooks.useEffect (pure true : DomM Bool)
  fail_if_success have _ := Timer.setInterval _action 1000 _signal
  fail_if_success have _ := Timer.setTimeout _action 1000 _signal
  trivial

-- Removed arity implementations and conversion wrappers stay absent.
example : True := by
  fail_if_success have _ := Lean.Vir.React.Hooks.useEffectWithoutDeps
  fail_if_success have _ := Lean.Vir.React.Hooks.useEffectWithDeps
  fail_if_success have _ := Lean.Vir.Browser.CanvasRenderingContext2D.fillRectJs
  fail_if_success have _ := Lean.Vir.Browser.Document.querySelectorString
  fail_if_success have _ := Lean.Vir.React.Hooks.useLeanEffect
  trivial

example (_setup : React.EffectCallback) (_deps : React.DependencyList)
    (_null : Js.Nullable React.DependencyList) : True := by
  fail_if_success have _ := React.Hooks.useEffect _setup (some _deps)
  fail_if_success have _ := React.Hooks.useEffect _setup (none : Option (React.DependencyList))
  fail_if_success have _ := React.Hooks.useEffect _setup (Js.erase _deps)
  fail_if_success have _ := React.Hooks.useEffect _setup _null
  trivial

open scoped Lean.Vir.Js in
example : RuntimeM Js.String := js#"native string"

example (text : Js.String) : RuntimeM (Js.String × Float) := do
  let trimmed ← text.trim
  let size ← trimmed.length
  return (← trimmed.slice 0 (← Js.UndefinedOr.undefined), size)

example (s : Js.String) (n : Js Float) (b : Js Bool) : RuntimeM Js.String :=
  js#!"name={s}, number={n}, flag={b}"

example (value : Js.Any) : RuntimeM (Option Js.String) := Js.cast? value
example (value : Js.Any) : RuntimeM (Option (Js Float)) := Js.cast? value

example (value : Js.UndefinedOr Element) : DomM (Option HTMLInputElement) :=
  value.as? HTMLInputElement

example (value : HTMLCanvasElement) : DOMNode := value

example (buffer : Js.ArrayBuffer) : Js.ObjectRef := buffer

example (value : HTMLElement) : DomM CSSStyleDeclaration := value.getStyle

example (_element : HTMLElement) (_token : Timeout) (_text : Js.String) : True := by
  fail_if_success have _ : ElementCSSInlineStyle := _element
  fail_if_success have _ : Js.ObjectRef := _token
  fail_if_success have _ : Js.ObjectRef := _text
  fail_if_success have _ : String := _text
  trivial
example (value : Js.Any) : RuntimeM (Except Js.TypeConvError (Js Bool)) := Js.cast value

example (_value : Js.Any) : True := by
  fail_if_success have _ : RuntimeM Js.String := Js.Number.fromAny _value
  fail_if_success have _ : RuntimeM (Js Nat) := Js.Number.fromAny _value
  fail_if_success have _ : RuntimeM (Js Float) := Js.Boolean.fromAny _value
  trivial

example (_event : React.SyntheticEvent) : True := by
  fail_if_success have _ : DomM Unit := Browser.Event.preventDefault _event
  trivial

example (event : React.SyntheticEvent) : RuntimeM (Browser.Event) :=
  React.SyntheticEvent.nativeEvent event

example (event : React.SyntheticEvent) : DomM Browser.Event :=
  React.SyntheticEvent.nativeEventInDom event

example (event : React.SyntheticEvent) : RuntimeM (Js.UndefinedOr Js.String) :=
  React.SyntheticEvent.getKey event

example (value : Js.Any) : React.ReactM (Option React.ElementType) :=
  React.ElementType.fromComponent? value

example (event : Browser.KeyboardEvent) : DomM Bool := do
  let _ ← Browser.KeyboardEvent.getKey event
  let prevented ← event.getDefaultPrevented
  let composing ← Browser.KeyboardEvent.getIsComposing event
  let alt ← Browser.KeyboardEvent.getAltKey event
  let ctrl ← Browser.KeyboardEvent.getCtrlKey event
  let metaKeyVal ← Browser.KeyboardEvent.getMetaKey event
  let shift ← Browser.KeyboardEvent.getShiftKey event
  let repeatVal ← Browser.KeyboardEvent.getRepeat event
  return prevented || composing || alt || ctrl || metaKeyVal || shift || repeatVal

example (_s : String) : True := by
  fail_if_success have _ : RuntimeM Js.String := js#!"{_s}"
  trivial

example (values : Js.Array Js.String) (p : Js.Function1 Js.String (Js Bool)) :
    RuntimeM (Js.Array Js.String) := Js.Array.filter (β := Js Bool) values p

example (values : Js.Array Js.String) (p : Js.Function1 Js.String (Js Float)) :
    RuntimeM Bool := Js.Array.some (β := Js Float) values p

example (values : Js.Array Js.String) (f : Js.Function1 Js.String Unit) :
    RuntimeM Unit := Js.Array.forEach values f

example (_values : Js.Array Js.String) (_p : Js.Function1 (Js Float) (Js Bool)) : True := by
  fail_if_success have _ := Js.Array.filter _values _p
  trivial

example (reducer : React.Reducer Js.String (Js Bool)) (initial : Js Float)
    (init : Js.Function1 (Js Float) Js.String) :
    React.ReactM (React.ReducerTuple Js.String (Js Bool)) :=
  React.Hooks.useReducerWithInit reducer initial init

example (_reducer : React.Reducer Js.String (Js Bool)) (_initial : Js Float)
    (_initialize : Js.Function1 Js.String (Js Float)) : True := by
  fail_if_success have _ := React.Hooks.useReducerWithInit _reducer _initial _initialize
  trivial

example (initial : Js.Nullable (Element)) :
    React.ReactM ((React.Ref (Js.Nullable (Element)))) := React.Hooks.useRef initial

example (initial : Js.UndefinedOr (Element)) :
    React.ReactM ((React.Ref (Js.UndefinedOr (Element)))) := React.Hooks.useRef initial

-- useCallback preserves the supported native call shape, including its result.
example (f : Js.Function0 Js.String) (deps : React.DependencyList) :
    React.ReactM (Js.Function0 Js.String) := React.Hooks.useCallback f deps

example (f : Js.Function1 (Js Float) Js.String) (deps : React.DependencyList) :
    React.ReactM (Js.Function1 (Js Float) Js.String) := React.Hooks.useCallback f deps

example (f : Js.Function2 Js.Any Js.String Unit) (deps : React.DependencyList) :
    React.ReactM (Js.Function2 Js.Any Js.String Unit) := React.Hooks.useCallback f deps

example (f : Js.Function3 Js.Any (Js Float) Js.String Js.Any)
    (deps : React.DependencyList) :
    React.ReactM (Js.Function3 Js.Any (Js Float) Js.String Js.Any) :=
  React.Hooks.useCallback f deps

example (_s : Js.String) (_o : Js.Object) (_a : Js.Any) (_deps : React.DependencyList) : True := by
  fail_if_success have _ := React.Hooks.useCallback _s _deps
  fail_if_success have _ := React.Hooks.useCallback _o _deps
  fail_if_success have _ := React.Hooks.useCallback _a _deps
  trivial

example (f : Js.Function2 Js.String (Js Float) (Js Bool)) (s : Js.String) (n : Js Float) :
    RuntimeM (Js Bool) := Js.Function.call2 f s n

example (_f : Js.Function2 Js.String (Js Float) (Js Bool))
    (_s : Js.String) (_n : Js Float) (_void : Js.Function0 Unit) : True := by
  fail_if_success have _ := Js.Function.call _f _s
  fail_if_success have _ := Js.Function.call2 _f _n _s
  fail_if_success have _ := Js.Function.call2Void _f _s _n
  fail_if_success have _ := Js.Function.call0 _void
  trivial

example (s : Js.String) (n : Float) (end_ : Js.UndefinedOr (Js Float)) : RuntimeM Js.String :=
  Js.String.slice s n end_

example (a b : Float) : RuntimeM Bool := Js.Number.equal a b
example (a b : Js Nat) : RuntimeM (Js Nat) := Js.Nat.mul a b
example (a b : Js.String) : RuntimeM Bool := Js.String.equal a b
example (b : Bool) : RuntimeM Bool := Js.Boolean.not b

example (_n : Js Nat) (_f : Js Float) (_s : String) : True := by
  fail_if_success have _ := Js.Number.add _n _n
  fail_if_success have _ := Js.Nat.mul _f _f
  fail_if_success have _ := Js.String.equal _s _s
  fail_if_success have _ : RuntimeM Bool := Js.Number.equal _f _f
  trivial

example (_console : Console) (_message : String) : True := by
  fail_if_success have _ := Console.log _console _message
  trivial

example (_ctx : CanvasRenderingContext2D) (_x _y _width _height : Js Float) : True := by
  fail_if_success have _ := CanvasRenderingContext2D.fillRect _ctx _x _y _width _height
  trivial

example (style : CSSStyleDeclaration) : (style : Js.ObjectRef).handle = style.handle := rfl
example (response : Response) : (response : Js.ObjectRef).handle = response.handle := rfl
example (path : Path2D) : (path : Js.ObjectRef).handle = path.handle := rfl
example (context : CanvasRenderingContext2D) : (context : Js.ObjectRef).handle = context.handle := rfl
example (context : WebGL2RenderingContext) : (context : Js.ObjectRef).handle = context.handle := rfl

example (parent : HTMLElement) (child : Element) : DomM Bool := parent.contains child
example (parent : Element) (child : HTMLElement) : DomM Bool := parent.contains child
example (parent : DOMNode) (child : HTMLElement) : DomM Bool := parent.contains child

example (container : Element) (node : React.Node) (idPrefix : Js.String) : DomM React.Root := do
  let _ ← React.Root.hydrate container node
  let _ ← React.Root.hydrate container node (identifierPrefix := idPrefix)
  React.Root.hydrate container node (identifierPrefix := idPrefix)
    (onRecoverableError := some fun err => do discard <| err.toJs)

-- Both branches share the native lifetime, including before callback entry.
example (documentSignal layoutSignal : AbortSignal) (pending : Js.Promise Js.String)
    (onReply : Js.Function1 Js.String Unit) (onError : Js.Function1 Js.Any Unit) :
    DomM Bool := do
  let signal ← AbortSignal.any (← js#[documentSignal, layoutSignal])
  let _ ← Js.Promise.thenVoidWithRejection pending
    (← Js.Function.unlessAborted signal onReply)
    (← Js.Function.unlessAborted signal onError)
  let _ ← DomM.onSettled pending (fun _ => pure ()) (fun _ => pure ())
  let _ ← DomM.onSettled pending (signal := signal) (fun _ => pure ()) (fun _ => pure ())
  let handled ← DomM.onSettled pending (fun _ => pure ()) (fun _ => pure ()) (signal := signal)
  let _ ← DomM.onRejected handled (fun _ => pure ()) (signal := signal)
  AbortSignal.aborted signal

example (doc : Document) (signal : AbortSignal) (panel : Element) : DomM Unit := do
  let escOnly ← UI.addDismissLayer doc signal fun _ => pure ()
  escOnly.remove
  let popover ← UI.addDismissLayer doc signal (fun
      | .escape event => event.preventDefault
      | .outside _ => pure ())
    (onOutside := fun event => do
      let some target ← (← event.getTarget).as? Element | return false
      return !(← DOMNode.contains panel target))
  popover.remove

example : True := by
  fail_if_success have _ : UI.DismissLayer := ⟨pure ()⟩
  trivial

/-! `then` and `catch` take Lean callbacks in any VIR effect and follow returned promises. -/

example (response : Js.Promise Response) (render : Js.Any → DomM Unit) : DomM Unit := do
  let data ← response.then fun r => do
    if !(← r.getOk) then throw (.new "Request failed")
    r.json
  discard <| (← data.then render).catch fun e => do render (← e.toJs)
example (p : Js.Promise Js.String) : DomM (Js.Promise Js.String) := p.then fun s => s.trim
example (p : Js.Promise Js.String) : RuntimeM (Js.Promise Js.String) := p.then (·.trim)
example (p : Js.Promise Js.String) : React.ReactM (Js.Promise Js.String) := p.then (·.trim)
example (p : Js.Promise Js.String) (el : Element) : DomM (Js.Promise Element) := do
  let q ← p.then fun _ => return el
  return q
example (p : Js.Promise Js.String) (q : Js.Promise (Js.Promise Js.String)) :
    DomM (Js.Promise Js.String) := p.then fun _ => return q
example (p : Js.Promise Js.String) (q : Js.UndefinedOr (Js.Promise Js.String)) :
    DomM (Js.Promise (Js.UndefinedOr Js.String)) := p.then fun _ => return q
example (p : Js.Promise Js.String) (set : Js.Function1 Js.String Unit) :
    RuntimeM (Js.Promise Js.Undefined) := p.then set.callVoid
example [JsHandleView α] (p : Js.Promise α) (value : α) : RuntimeM (Js.Promise α) :=
  p.catch fun _ => return value
-- A callback that always throws keeps the promise's type.
example (p : Js.Promise Js.String) (log : String → DomM Unit) : DomM (Js.Promise Js.String) := do
  let q ← p.catch fun e => do
    log (← e.message)
    throw e
  q.then fun s => s.trim
-- So does one that always rejects.
example (p : Js.Promise Js.String) (reason : Js.Any) : DomM (Js.Promise Js.String) :=
  p.then fun _ => Js.Promise.reject reason
example (p : Js.Promise Js.String) : DomM (Js.Promise Js.String) :=
  p.catch fun e => do Js.Promise.reject (← e.toJs)
-- And one that returns only `null` or `undefined`.
example (p : Js.Promise (Js.Nullable Js.String)) : DomM (Js.Promise (Js.Nullable Js.String)) :=
  p.catch fun _ => Js.Nullable.null
example (p : Js.Promise (Js.UndefinedOr Js.String)) : RuntimeM (Js.Promise (Js.UndefinedOr Js.String)) :=
  p.catch fun _ => Js.UndefinedOr.undefined
example (p : Js.Promise Js.String) : DomM (Js.Promise (Js.Nullable Js.String)) := p.then fun _ => Js.Nullable.null
example (p : Js.Promise Js.String) : DomM (Js.Promise (Js.Nullable Js.String)) := p.then fun _ => Js.Nullable.ofOption none
example (p : Js.Promise Js.String) : RuntimeM (Js.Promise (Js.UndefinedOr Js.String)) :=
  p.then fun _ => Js.UndefinedOr.undefined

example (_p : Js.Promise Js.String) (_el : Element) : True := by
  -- A Lean value needs a conversion.
  fail_if_success have _ : DomM (Js.Promise Js.String) := _p.then fun _ => return "text"
  -- The type names what the promise resolves to.
  fail_if_success have _ : DomM (Js.Promise (Js Float)) := _p.then fun s => s.trim
  fail_if_success have _ : DomM (Js.Promise (Js.Promise Js.String)) := _p.then fun _ => return _p
  -- An inferred result cannot hide a nested promise either.
  fail_if_success
    have _ : DomM (Js.Promise (Js.Promise Js.String)) := _p.then fun _ => Js.Promise.reject _p
  fail_if_success
    have _ : DomM (Js.Promise (Js.Nullable (Js.Promise (Js.UndefinedOr Js.String)))) := _p.then fun _ => do
      let job ← _p.then fun _ => Js.UndefinedOr.undefined
      return Js.Nullable.ofJs job
  -- `catch` must give a replacement of the promise's type.
  fail_if_success have _ : DomM (Js.Promise Js.String) := _p.catch fun _ => pure ()
  -- A `RuntimeM` callback cannot use the DOM, and none can use `IO`.
  fail_if_success have _ : RuntimeM (Js.Promise Js.String) := _p.then fun _ => _el.getTagName
  fail_if_success have _ : DomM (Js.Promise Js.Undefined) := _p.then fun _ => IO.println "text"
  trivial

/-! `fetch` takes named options. Each argument accepts the JavaScript types TypeScript lists. -/

example (text token : String) (signal : AbortSignal) : DomM (Js.Promise Js.Any) := do
  let headers ← Headers.create
  headers.append (← js#"Content-Type") (← js#"application/json")
  headers.set (← js#"Authorization") (← s!"Bearer {token}".toJs)
  let params ← URLSearchParams.create
  params.append (← js#"q") (← js#"lean")
  let response ← fetch (← js#"/api/items") (method := .post) (body := ← text.toJs)
    (headers := headers) (signal := signal)
    (credentials := .include) (cache := .noStore)
  response.then fun r => r.json
example (part : Js.String) (bytes : Js.Uint8Array) (blob : Blob) : DomM Blob := do
  let _ ← Blob.create (← js#[part])
  let _ ← Blob.create (← js#[bytes])
  let _ ← Blob.create (← js#[])
  let parts : Js.Array BlobPart ← js#[part, bytes, blob]
  Blob.create parts (type := ← js#"application/octet-stream")
example (url : URL) (body : Js.Uint8Array) (headers : Headers) : DomM (Js.Promise Response) :=
  fetch url (body := body) (headers := headers)
example : DomM (Js.Promise Response) := do
  let init ← js%{"method" := js#"POST"}
  Fetch.fetchWithInit (← js#"/api/items") init
example (url : URL) (send : Bool) (text : Js.String) (signal : Option AbortSignal) :
    DomM (Js.Promise Response) :=
  fetch url (body := if send then some text else none) (signal := signal)
example (root : Element) : DomM Unit := do
  let some form := Js.Nullable.toOption (← root.querySelector "form") | return
  discard <| fetch (← js#"/upload") (method := .post) (body := ← FormData.ofForm form)

example (_url : URL) (_el : Element) (_text : Js.String) : True := by
  have _ := fetch _url (method := .post) (body := _text)
  fail_if_success have _ := fetch _url (metod := .post)
  fail_if_success have _ := fetch _url (method := _text)
  fail_if_success have _ := fetch _url (method := .pach)
  fail_if_success have _ := fetch _url (body := _el)
  fail_if_success have _ := fetch _url (credentials := "include")
  fail_if_success have _ := fetch _url (cache := .noSotre)
  fail_if_success have _ := fetch _url (referrerPolicy := .never)
  trivial

-- Lean text, bytes and arrays are never copied to JavaScript implicitly, and
-- ordinary constructors take JavaScript values rather than Lean containers.
example (_url : URL) (_text : String) (_bytes : ByteArray) (_jsText : Js.String) (_el : Element) : True := by
  fail_if_success have _ := fetch _text
  fail_if_success have _ := fetch _url (method := _text)
  fail_if_success have _ := fetch _url (body := _text)
  fail_if_success have _ := fetch _url (body := _bytes)
  fail_if_success have _ := fetch _url (headers := #[(_text, _text)])
  fail_if_success have _ := fetch _url (headers := [(_text, _text)])
  fail_if_success have _ := fetch _url (integrity := _text)
  fail_if_success have _ := fetch _url (referrer := _text)
  fail_if_success have _ := Headers.create #[(_jsText, _jsText)]
  fail_if_success have _ := URLSearchParams.create #[(_jsText, _jsText)]
  fail_if_success have _ := Blob.create #[_jsText]
  fail_if_success have _ : DomM Blob := do Blob.create (← js#[_text])
  fail_if_success have _ := Blob.ofString _text (type := _text)
  fail_if_success have _ := Blob.ofBytes _bytes (type := _text)
  fail_if_success have _ : RequestTarget := ⟨Js.erase _el⟩
  fail_if_success have _ : BlobPart := ⟨Js.erase _el⟩
  fail_if_success have _ : BodyInit := ⟨Js.erase _el⟩
  trivial

-- Form fields take a string or a `Blob`. Only a `Blob` can have a file name.
example (form : FormData) (name text : Js.String) (blob : Blob) : DomM Unit := do
  form.append name text
  form.set name blob
  form.appendFile name blob (← js#"report.csv")
example (_form : FormData) (_name _text : Js.String) (_el : Element) : True := by
  fail_if_success have _ := _form.append _name _el
  fail_if_success have _ := _form.appendFile _name _text _name
  trivial

example (response : Js.Promise Response) : DomM (Js.Promise (Js.Nullable Js.String)) :=
  response.then fun r => do (← r.getHeaders).get (← js#"content-type")
example (response : Response) (save : ByteArray → DomM Unit) : DomM Unit := do
  discard <| (← response.arrayBuffer).then fun buffer => do save (← buffer.toBytes)

/-! `(as := T)` names the view of a selector, as TypeScript's `querySelector<T>` does. -/

example (doc : Document) (el : Element) (selector : Js.String) : DomM Unit := do
  let _ : Js.Nullable HTMLInputElement ← doc.querySelector ".new-todo" (as := HTMLInputElement)
  let _ : Js.Nullable HTMLFormElement ← el.querySelector selector (as := HTMLFormElement)
  let _ : Js.NodeList HTMLAnchorElement ← el.querySelectorAll "nav a" (as := HTMLAnchorElement)
  let _ : Js.Nullable HTMLElement ← el.closest "[data-id]" (as := HTMLElement)
  -- The named view replaces the one of the tag.
  let _ : Js.Nullable Element ← doc.querySelector "a" (as := Element)
  let _ : Js.Nullable HTMLVideoElement ← doc.querySelector "#clip" (as := HTMLVideoElement)
  let _ : Js.Nullable HTMLVideoElement ← doc.querySelector "video"
  let _ : Js.Nullable SVGImageElement ← doc.querySelector "#logo" (as := SVGImageElement)
  let _ : Js.Nullable HTMLFormElement ← doc.querySelector ".login" (as := _)
  let _ : Js.Nullable HTMLCanvasElement ← doc.querySelector "canvas"
  let _ : Js.Nullable Element ← doc.querySelector ".new-todo"
example (_doc : Document) (_el : Element) : True := by
  -- Only an element can match, even if another type has a native check.
  fail_if_success have _ := _doc.querySelector ".x" (as := Window)
  fail_if_success have _ := _doc.querySelector ".x" (as := Js.String)
  fail_if_success have _ := _doc.querySelector ".x" (as := MouseEvent)
  fail_if_success have _ := _doc.querySelectorAll "p" (as := KeyboardEvent)
  fail_if_success have _ := _el.closest ".x" (as := CustomEvent)
  -- An array of elements is not itself an element.
  fail_if_success have _ := _doc.querySelector ".x" (as := Js.NodeList Element)
  trivial

example (el : Element) (html : Js.String) (done : Bool) : DomM Bool := do
  el.insertAdjacentHTML .beforeend html
  let classes ← el.getClassList
  let _ ← classes.toggle (← js#"open")
  classes.toggle (← js#"done") (force := done)
example (_el : Element) (_html : Js.String) (_text : String) : True := by
  fail_if_success have _ := _el.insertAdjacentHTML .beforeEnd _html
  fail_if_success have _ := _el.scrollIntoView (block := .top)
  fail_if_success have _ := _el.insertAdjacentHTML .beforeend _text
  trivial

example (el : HTMLElement) (id : Js.String) : DomM (Option Js.String) := do
  let dataset ← el.getDataset
  dataset.set (← js#"itemId") id
  dataset.delete (← js#"old")
  (← dataset.get (← js#"itemId")).toOption

example : DomM Unit := do
  let storage ← (← Window.current).getLocalStorage
  let some text := (← storage.getItem (← js#"todos")).toOption | return
  storage.setItem (← js#"todos") (← Js.JSON.stringify (← Js.JSON.parse text))
example (storage : Storage) (value : Js.Any) : DomM (Option Js.String) := do
  if (← storage.getLength) == 0 then storage.clear
  let some key := (← storage.key 0).toOption | return none
  storage.removeItem key
  (← Js.JSON.stringify? value).toOption
example (_storage : Storage) (_key : Js.String) (_text : String) : True := by
  fail_if_success have _ := _storage.setItem _key _text
  trivial

example (title : Js.String) (render : Js.String → DomM Unit) : DomM Bool := do
  let target ← EventTarget.create
  target.addEventListener "todo-added" fun ev => do
    let some ev ← ev.as? CustomEvent | return
    let some title ← (← ev.getDetail).as? Js.String | return
    render title
  let _ ← target.dispatchEvent (← Event.create (← js#"change") (bubbles := true))
  target.dispatchEvent (← CustomEvent.create (← js#"todo-added") (detail := title))
example (name : Js.String) (any : Js.Any) (value : Js.Object) (send : Bool) : DomM CustomEvent := do
  let _ ← CustomEvent.create name
  let _ ← CustomEvent.create name (detail := any)
  let _ ← CustomEvent.create name (detail := ← js#"text")
  CustomEvent.create name (detail := if send then some value else none) (cancelable := true)
example (_name : Js.String) (_text : String) (_items : Array Js.String) : True := by
  fail_if_success have _ := CustomEvent.create _name (detail := _text)
  fail_if_success have _ := CustomEvent.create _name (detail := _items)
  trivial
example : RuntimeM Float := Js.Date.now

/-! A TypeScript union accepts each of its arms directly, subclasses included,
and passes the same JavaScript value. `as?` narrows it back. -/

example (ctx : CanvasRenderingContext2D) (gradient : CanvasGradient) : DomM Unit := ctx.setFillStyle gradient
example (ctx : CanvasRenderingContext2D) : DomM Unit := do ctx.setStrokeStyle (← js#"#0f172a")
example (ctx : CanvasRenderingContext2D) (canvas : HTMLCanvasElement) : DomM Unit := ctx.drawImage canvas 0 0
example (element : HTMLElement) (hidden : Bool) : DomM Unit := do element.setHidden (← JsValue.ofBool hidden)
example (element : HTMLElement) : DomM Unit := do element.setHidden (← HiddenState.untilFound)
example (link : HTMLAnchorElement) : NodeOrText := link
example (ctx : CanvasRenderingContext2D) : DomM (Option Js.String) := do (← ctx.getFillStyle).as? Js.String

-- `replaceChildren` takes an array of nodes, of strings, or of both. A mixed
-- array needs its type, because the first element decides it otherwise.
example (element : Element) (link : HTMLAnchorElement) : DomM Unit := do
  element.replaceChildren (← js#[link])
example (element : Element) (text : Js.String) : DomM Unit := do
  element.replaceChildren (← js#[text, js#"more"])
example (element : Element) (text : Js.String) (link : HTMLAnchorElement) : DomM Unit := do
  let children : Js.Array NodeOrText ← js#[text, link]
  element.replaceChildren children
example (element : Element) : DomM Unit := do element.replaceChildren (← js#[])
example (element : Element) : DomM Unit := do element.replaceChildren (← Js.Array.empty)
example (element : Element) (nodes : Js.Array DOMNode) : DomM Unit := element.replaceChildren nodes

example (_ctx : CanvasRenderingContext2D) (_canvas : HTMLCanvasElement) (_event : Event) : True := by
  fail_if_success have _ := _ctx.setFillStyle _canvas
  fail_if_success have _ := _ctx.drawImage _event 0 0
  fail_if_success have _ : NodeOrText := _event
  fail_if_success have _ : Js.Array Js.String → Js.Array CanvasStyle := fun _array => _array
  trivial

-- A mutable array never changes its element type. Otherwise a string pushed
-- through the second view would be read back as a link through the first one.
example (_element : Element) (_events : Js.Array Event) (_any : Js.Array Js.Any) : True := by
  fail_if_success have _ : Js.Array HTMLAnchorElement → Js.Array NodeOrText := fun _links => _links
  fail_if_success have _ : Js.Array Js.String → Js.Array NodeOrText := fun _texts => _texts
  fail_if_success have _ : Js.Array HTMLAnchorElement → Js.Array Element := fun _links => _links
  fail_if_success have _ : Js.Array NodeOrText → Js.Array DOMNode := fun _items => _items
  fail_if_success have _ : DomM Unit := _element.replaceChildren _events
  fail_if_success have _ : DomM Unit := _element.replaceChildren _any
  fail_if_success have _ : NodeOrText.Item Event := inferInstance
  trivial

-- A coercion to a node can return another value, so it does not make an array of
-- events a list of nodes. Each element of a typed array still goes through it.
example (element : Element) (target : DOMNode) (_event : Event) (_events : Js.Array Event) : DomM Unit := by
  letI : CoeOut Event DOMNode := ⟨fun _ => target⟩
  fail_if_success exact element.replaceChildren _events
  exact do
    let children : Js.Array NodeOrText ← js#[_event]
    element.replaceChildren children

-- A library can declare that its own view extends a bound class.
example (Card : Type) [JsHandleView Card] (element : Element) (cards : Js.Array Card) : DomM Unit :=
  have : Js.Extends Card HTMLElement := .unsafeIntro
  element.replaceChildren cards

/-! A tag name literal gives the element's own view, as TypeScript's tag name maps
do. Any other string gives an `Element`. -/

abbrev svgNS := "http://www.w3.org/2000/svg"

example (doc : Document) (root : Element) (tag : String) (name : Js.String) : DomM Unit := do
  let _ := (← (← doc.createElement "canvas").getContext2D).toOption
  let _ : HTMLInputElement ← doc.createElement "input"
  let _ : HTMLSelectElement ← doc.createElement "select"
  let _ : HTMLOptionElement ← doc.createElement "option"
  let _ : HTMLElement ← doc.createElement "button"
  let _ : Element ← doc.createElement "my-widget"
  let _ : Element ← doc.createElement "svg"
  let _ : Element ← doc.createElement tag
  let _ : Element ← doc.createElement name
  let _ : Element ← doc.createElement (← js#"canvas")
  let _ : Js.Nullable HTMLCanvasElement ← doc.querySelector "canvas"
  let _ : Js.Nullable SVGSVGElement ← root.querySelector "svg"
  let _ : Js.Nullable HTMLAnchorElement ← root.closest "a"
  let _ : Js.Nullable Element ← doc.querySelector "#plot"
  let _ ← (← doc.querySelector "#plot").as? HTMLCanvasElement
  let _ : Js.NodeList HTMLImageElement ← doc.querySelectorAll "img"
  let _ : Js.NodeList SVGImageElement ← root.querySelectorAll "image"
  let _ : Js.NodeList Element ← root.querySelectorAll ".item"
  let _ : Js.NodeList Element ← root.querySelectorAll name
  for input in ← root.querySelectorAll "input" do input.setValue name
  for select in ← root.querySelectorAll "select" do
    let _ : Js.String ← select.getValue
    select.setValue name
  for option in ← root.querySelectorAll "option" do
    let _ : Js.String ← option.getValue
    let _ : Js.String ← option.getLabel
  let _ : Option HTMLSelectElement ← root.as? HTMLSelectElement
  let _ : Option HTMLOptionElement ← root.as? HTMLOptionElement
  let _ : Js.Nullable HTMLElement ← doc.querySelector "select" (as := HTMLElement)
  let _ : Js.NodeList HTMLElement ← doc.querySelectorAll "option" (as := HTMLElement)
  for rect in ← root.getClientRects do discard <| rect.getWidth
  let _ : SVGSVGElement ← doc.createElementNS "http://www.w3.org/2000/svg" "svg"
  let _ : SVGElement ← doc.createElementNS "http://www.w3.org/2000/svg" tag
  let _ : HTMLElement ← doc.createElementNS "http://www.w3.org/1999/xhtml" "canvas"
  let _ : Element ← doc.createElementNS tag "svg"
  let _ : Element ← doc.createElementNS (Js.Nullable.ofJs name) name
  -- Without an expected type, null and a named namespace still give the right view.
  let bare ← doc.createElementNS (← Js.Nullable.null) "name"
  let _ : Element := bare
  let bareJs ← doc.createElementNS (← Js.Nullable.null) name
  let _ : Element := bareJs
  let image ← doc.createElementNS svgNS "image"
  let _ : SVGImageElement := image

-- A loop also runs under a monad transformer.
example (root : Element) : StateT Nat DomM Unit := do
  for input in ← root.querySelectorAll "input" do
    if ← input.hasAttribute (← js#"checked") then modify (· + 1)

example (_doc : Document) : True := by
  fail_if_success have _ : DomM HTMLInputElement := _doc.createElement "canvas"
  fail_if_success have _ : DomM HTMLSelectElement := _doc.createElement "input"
  fail_if_success have _ : DomM HTMLOptionElement := _doc.createElement "select"
  fail_if_success have _ : DomM HTMLElement := _doc.createElement "my-widget"
  fail_if_success have _ := _doc.createElement 3
  fail_if_success have _ : DomM (Js.NodeList HTMLImageElement) := _doc.querySelectorAll "canvas"
  fail_if_success have _ : DomM SVGSVGElement := _doc.createElementNS "http://www.w3.org/2000/svg" "g"
  trivial

-- A library can give its own tag a view with a native check.
example (Widget : Type) [JsHandleView Widget] [Js.Cast DomM Widget] (doc : Document) : DomM Widget :=
  have : HTMLTag "my-widget" Widget := ⟨⟩
  doc.createElement "my-widget"

/-! An event name literal gives the listener's event type, as TypeScript's event
maps do. A listener may also take a base type. -/

example (input : HTMLInputElement) (win : Window) (target : EventTarget) (signal : AbortSignal)
    (name : String) (general : Event → DomM Unit) (mouse : MouseEvent → DomM Unit)
    (listener : EventListener) : DomM Unit := do
  input.addEventListener "keydown" (signal := signal) fun ev => do
    let _ ← ev.getKey
    ev.preventDefault
  input.addEventListener "click" fun ev => do let _ ← ev.getClientX
  win.addEventListener "popstate" fun ev => do let _ ← ev.getState
  target.addEventListener "wheel" (capture := true) fun ev => do let _ ← ev.getDeltaY
  target.addEventListener "wheel" (passive := false) fun ev => ev.preventDefault
  input.addEventListener "click" (once := true) (signal := signal) fun _ => pure ()
  input.addEventListener "keydown" general
  -- A function on `Event` makes an unannotated argument an `Event`.
  input.addEventListener "keydown" fun ev => general ev
  input.addEventListener "keydown" fun (ev : KeyboardEvent) => do
    general ev
    let _ ← ev.getKey
  input.addEventListener "pointerup" mouse
  input.addEventListener "input" fun (ev : Event) => ev.preventDefault
  input.addEventListener "my-event" fun (ev : Event) => ev.preventDefault
  input.addEventListener name fun (ev : Event) => ev.preventDefault
  input.addEventListener (← js#"click") fun (ev : Event) => ev.preventDefault
  input.addEventListenerHandle "click" listener
  input.removeEventListener "click" listener

/-- A helper of your own, as in docs/guides/BROWSER.md. -/
def onEach {σ event : Type} (elements : Array HTMLElement) (name : σ) [EventName name event]
    (listener : event → DomM Unit) : DomM Unit := do
  for element in elements do element.addEventListener name listener

example (buttons : Array HTMLElement) (general : Event → DomM Unit) : DomM Unit := do
  onEach buttons "keydown" fun ev => do discard <| ev.getKey
  onEach buttons "my-event" general

example (_target : EventTarget) (_key : KeyboardEvent → DomM Unit) (_pointer : PointerEvent → DomM Unit)
    (_listener : EventListener) : True := by
  fail_if_success have _ : DomM Unit := _target.addEventListener "click" _key
  fail_if_success have _ : DomM Unit := _target.addEventListener "input" _key
  fail_if_success have _ : DomM Unit := _target.addEventListener "keydwn" _key
  -- Some browsers deliver a click as a MouseEvent.
  fail_if_success have _ : DomM Unit := _target.addEventListener "click" _pointer
  fail_if_success have _ : DomM Unit := _target.addEventListener "click" _listener
  trivial

/-! `Lean.Vir.Error` is the only error type of `RuntimeM`, `DomM` and `ReactM`.
Untyped `catch`, `<|>`, `throw e` and `observing` cover JavaScript throws. -/

example (text : Js.String) : DomM Js.Any := do
  try Js.JSON.parse text catch e => throw e

example (a b : DomM Js.Any) : DomM Js.Any := a <|> b

example : React.ReactM Unit := throw (.new "message")

example (value : Js.Any) : RuntimeM Unit := throw (.js value)

example (action : DomM Unit) : DomM (Except Error Unit) := observing action

example (action : RuntimeM Unit) : RuntimeM String := do
  try action; return "ok"
  catch
    | .lean message => return message
    | .js _ => return "js"

/-! `RuntimeM` is not `IO`. Lean's `IO` functions do not work in the browser, so
they do not type-check in VIR's monads, even after unfolding. `MonadExcept`'s
error type is an output parameter, so `throw (IO.userError …)` is rejected too;
write `throw (.new …)`. -/

example : True := by
  fail_if_success have _ : RuntimeM Unit := IO.println "x"
  fail_if_success have _ : DomM Unit := IO.println "x"
  fail_if_success have _ : React.ReactM Nat := IO.monoMsNow
  fail_if_success have _ : RuntimeM Unit := by unfold RuntimeM; exact IO.println "x"
  fail_if_success have _ : RuntimeM Unit := throw (IO.userError "x")
  trivial

/-! No coercion copies Lean data to JavaScript implicitly (Rule 1), and
ordinary effectful constructors/operations in `Vir.Js`, `Vir.Browser`,
`Vir.React`, and `Vir.UI` take JavaScript types rather than Lean strings, byte arrays, or
arrays unless their name states the conversion (Rule 2). See "API changes" in
`CONTRIBUTING.md`. -/

open Lean Meta in
/-- Whether a type is (or wraps via `Option`, `Prod`, `Sum`, or `Subtype`) a
costly Lean type in `deny`, after head reduction (`whnfR`). -/
meta partial def hasCostlyHead (deny : Array Name) (type : Expr) : MetaM Bool := do
  let ty ← whnfR type
  if deny.any ty.getAppFn.isConstOf then return true
  if ty.isAppOfArity ``Option 1 then
    return ← hasCostlyHead deny ty.appArg!
  if ty.isAppOfArity ``Prod 2 || ty.isAppOfArity ``Sum 2 then
    if ← hasCostlyHead deny ty.appFn!.appArg! then return true
    return ← hasCostlyHead deny ty.appArg!
  if ty.isAppOfArity ``Subtype 2 then
    return ← hasCostlyHead deny ty.appFn!.appArg!
  return false

open Lean Meta in
/-- Targeted regression check: `Vir.*` coercions imported here whose source type
contains a costly Lean head in `deny`. -/
meta def coercionsFrom (deny : Array Name) : MetaM (Array Name) := do
  let classes := #[``Coe, ``CoeOut, ``CoeTail, ``CoeHead, ``CoeDep, ``CoeOTC, ``CoeHTC, ``CoeHTCT, ``CoeT]
  let env ← getEnv
  let mut found := #[]
  for (name, _) in (instanceExtension.getState env).instanceNames.toList do
    let some module := env.getModuleIdxFor? name | continue
    unless (`Vir).isPrefixOf env.header.moduleNames[module.toNat]! do continue
    let some info := env.find? name | continue
    let bad ← forallTelescopeReducing info.type fun _ type => do
      unless classes.any type.isAppOf do return false
      hasCostlyHead deny (type.getArg! 0)
    if bad then found := found.push name
  return found

open Lean Meta in
/-- Whether `s` begins with `prefixStr` followed by an uppercase ASCII letter
(camelCase boundary, so `ofString` matches while `offset` does not). -/
meta def hasCamelPrefix (s prefixStr : String) : Bool :=
  match s.dropPrefix? prefixStr with
  | some rest =>
      match rest.front? with
      | some c => c.isUpper
      | none => false
  | none => false

open Lean Meta in
/-- Whether a declaration name's last component explicitly states a Lean↔JS
conversion (`of*`, `from*`, `toJs`, `decode*`, `encode*`). -/
meta def hasExplicitConversionName (name : Name) : Bool :=
  match name with
  | .str _ s =>
      hasCamelPrefix s "of" || hasCamelPrefix s "from" || s == "toJs" ||
      s == "decode" || s == "decode?" || hasCamelPrefix s "decode" ||
      s == "encode" || hasCamelPrefix s "encode"
  | _ => false

open Lean Meta in
/-- Targeted regression check: public non-internal effectful declarations in
`Vir.Js`, `Vir.Browser`, `Vir.React`, and `Vir.UI` that take an explicit parameter whose
head (or `Option`/`Prod`/`Sum`/`Subtype` payload) is in `deny`. -/
meta def effectfulParamsFrom (deny : Array Name) (allowExplicitName : Bool := true) :
    MetaM (Array Name) := do
  let scopes := #[`Vir.Js, `Vir.Browser, `Vir.React, `Vir.UI]
  let effects := #[``RuntimeM, ``DomM, ``React.ReactM]
  let env ← getEnv
  let mut found := #[]
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    unless scopes.any (·.isPrefixOf modName) do continue
    for name in env.header.moduleData[i]!.constNames do
      if isPrivateName name || name.isInternal then continue
      let parts := name.components
      if parts.any fun c => c == `Internal || c == `Construction || c == `Testing then continue
      if allowExplicitName && hasExplicitConversionName name then continue
      let some info := env.find? name | continue
      if info.isCtor || info.isInductive then continue
      let bad ← forallTelescope info.type fun args ret => do
        let ret ← whnfR ret
        unless effects.any ret.isAppOf do return false
        for arg in args do
          let decl ← arg.fvarId!.getDecl
          if !decl.binderInfo.isExplicit then continue
          if ← hasCostlyHead deny decl.type then return true
        return false
      if bad then found := found.push name
  return found

run_meta do
  -- Positive control (Rule 1): verify the scan detects wrap-only `Vir` coercions.
  let wrapped ← coercionsFrom #[``Js.String]
  if wrapped.isEmpty then
    throwError "coercionsFrom positive control matched no Vir coercions from Js.String"
  let costly := #[``String, ``Substring.Raw, ``ByteArray, ``FloatArray, ``Array, ``List, ``Nat, ``Int, ``Lean.Json]
  let found ← coercionsFrom costly
  unless found.isEmpty do
    throwError "these coercions convert Lean data implicitly (see CONTRIBUTING.md): {found}"
  -- Positive control (Rule 2): verify camelCase naming and named-converter detection.
  if hasExplicitConversionName `Lean.Vir.Browser.offsetWidth then
    throwError "hasExplicitConversionName falsely exempted offsetWidth"
  let explicitConverters ← effectfulParamsFrom #[``String, ``ByteArray, ``Array] (allowExplicitName := false)
  for expected in #[``Blob.ofString, ``Blob.ofBytes, ``Js.Array.ofArray, ``Js.Uint8Array.ofBytes, ``Js.Object.Key.fromString] do
    unless explicitConverters.contains expected do
      throwError "effectfulParamsFrom positive control missed {expected}: {explicitConverters}"
  let containerCostly := #[``String, ``Substring.Raw, ``ByteArray, ``FloatArray, ``Array, ``List, ``Lean.Json]
  let badParams ← effectfulParamsFrom containerCostly (allowExplicitName := true)
  unless badParams.isEmpty do
    throwError "these effectful declarations take Lean strings/containers without an explicit conversion name (see CONTRIBUTING.md): {badParams}"

-- One function takes its optional arguments by name, by position or not at all.
example (ctx : CanvasRenderingContext2D) (canvas : HTMLCanvasElement) (controller : AbortController)
    (rule : Option CanvasFillRule) (type : Js.String) (quality : Float) (reason : Js.Any) : DomM Unit := do
  ctx.fill
  ctx.fill .evenodd
  ctx.fill (if quality > 1 then .evenodd else .nonzero)
  ctx.fill (fillRule := CanvasFillRule.evenodd)
  ctx.fill (fillRule := rule)
  discard canvas.toDataURL
  discard <| canvas.toDataURL type quality
  discard <| canvas.toDataURL (quality := some 0.8)
  #[controller].forM (·.abort)
  controller.abort (reason := reason)

-- Any JavaScript value widens to `Js.Any`, and stays the same value.
example (element : HTMLElement) : (element : Js.Any) = Js.erase element := rfl
example {α : Type} [JsHandleView α] (value : α) : (value : Js.Any) = Js.erase value := rfl
example (controller : AbortController) (error : Js.Error) (port sent : MessagePort)
    (buffer : Js.ArrayBuffer) (text : Js.String) (value : Js.Nullable Js.String)
    (reason : Option Js.Error) : DomM Unit := do
  controller.abort error
  controller.abort (reason := reason)
  port.postMessage text
  port.postMessage value
  let transfer : TransferList ← js#[sent, buffer]
  port.postMessage (← js%{ "port" := sent, "bytes" := buffer, "text" := text })
    (transfer := transfer)

-- A typed local gives a mixed argument list its element type.
example (selection : Js.Any) (element : Element) : DomM Js.Any := do
  let args : Js.Array Js.Any ← js#[element, (← JsValue.ofBool true)]
  Js.Object.callMethod selection (← js#"containsNode") args

-- Lean values are never converted, a mutable array keeps its element type, and
-- `Js.Any` does not narrow back by itself.
example (_port : MessagePort) (_text : String) (_bytes : ByteArray) (_values : Array Js.Any)
    (_ports : Js.Array MessagePort) (_any : Js.Any) : True := by
  fail_if_success have _ : MessagePort := _any
  fail_if_success have _ : DomM Unit := _port.postMessage _text
  fail_if_success have _ : DomM Unit := _port.postMessage "text"
  fail_if_success have _ : DomM Unit := _port.postMessage (1.5 : Float)
  fail_if_success have _ : DomM Unit := _port.postMessage true
  fail_if_success have _ : DomM Unit := _port.postMessage _bytes
  fail_if_success have _ : DomM Unit := _port.postMessage _values
  fail_if_success have _ : Js.Array Js.Any := _ports
  trivial

-- Worker, channel, port and event bindings are available from `Vir.Browser`.
example (url : Js.String) (worker : Worker) (message : Js.Any)
    (transfer : TransferList) (channel : MessageChannel) (port : MessagePort)
    (event : Event) : DomM Unit := do
  let _ ← Worker.createModule url
  Worker.postMessage worker message
  Worker.postMessage worker message (transfer := transfer)
  Worker.terminate worker
  let _ ← MessageChannel.getPort1 channel
  let _ ← MessageChannel.getPort2 channel
  MessagePort.start port
  MessagePort.close port
  match ← event.as? ErrorEvent with
  | none => pure ()
  | some error => discard <| ErrorEvent.getMessage error

example (event : MessageEvent) : DomM Js.Any := MessageEvent.getData event

-- Native views do not convert to other worker interfaces.
example (worker : Worker) (port : MessagePort) (event : MessageEvent) : True := by
  fail_if_success have : MessagePort := worker
  fail_if_success have : Worker := port
  fail_if_success have : DomM Unit := MessageEvent.getData event
  trivial

-- Error boundary and shared boundary signal live in `Vir.UI.React`; private
-- protocol targets remain inaccessible to clients.
example : React.ReactM (Option AbortSignal) := UI.React.useBoundarySignal

example (child : React.Node) (key : Js.Any)
    (fallback : Lean.Vir.Error → DomM Unit → React.ReactM React.Node)
    (onError : Lean.Vir.Error → Js.String → DomM Unit)
    (staticFallback : React.ReactM React.Node) : React.ReactM React.Node :=
  UI.React.errorBoundary child fallback
    (resetKey := some key)
    (onError := some onError)
    (staticFallback := some staticFallback)

example (text : Js.String)
    (fallback : Lean.Vir.Error → DomM Unit → React.ReactM React.Node) :
    React.ReactM React.Node :=
  UI.React.errorBoundary text fallback
    (staticFallback := some (React.Node.ofJs <$> Js.UndefinedOr.undefined (α := React.Node)))

example : True := by
  fail_if_success have _ := React.Node.Internal.errorBoundary
  fail_if_success have _ := React.Hooks.Native.useBoundarySignal
  trivial
