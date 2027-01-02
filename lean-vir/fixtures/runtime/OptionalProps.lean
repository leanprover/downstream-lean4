/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Vir.ProofWidgets.Jsx

public section

namespace Vir.Fixtures.OptionalProps

open Lean.Vir
open scoped Lean.Vir.Js

-- `fail_if_success` hides the uses it checks.
set_option linter.unusedVariables false

/-- Optional presence does not add `undefined` to the permitted present value. -/
js_object OptionalProps where
  title? : Js.String


/-- A union with `undefined` does not make a required property optional. -/
js_object RequiredUndefinedProps where
  title : Js.UndefinedOr Js.String

js_object OptionalUndefinedProps where
  title? : Js.UndefinedOr Js.String


js_object OptionalNullableProps where
  title? : Js.Nullable Js.String


def omitted (Component : React.FunctionComponent OptionalProps) : React.ReactM React.Node :=
  jsx%{<Component/>}

def present (Component : React.FunctionComponent OptionalProps) (title : Js.String) :
    React.ReactM React.Node :=
  jsx%{<Component title={title}/>}

example (props : OptionalProps) : RuntimeM (Option Js.String) := props.title

def readTitle (props : OptionalProps) : RuntimeM (Js.UndefinedOr Js.String) := do
  Js.UndefinedOr.ofOption (← props.title)

def requiredUndefined (Component : React.FunctionComponent RequiredUndefinedProps)
    (title : Js.UndefinedOr Js.String) : React.ReactM React.Node :=
  jsx%{<Component title={title}/>}

def optionalUndefined (Component : React.FunctionComponent OptionalUndefinedProps)
    (title : Js.UndefinedOr Js.String) : React.ReactM React.Node :=
  jsx%{<Component title={title}/>}

def omittedUndefined (Component : React.FunctionComponent OptionalUndefinedProps) :
    React.ReactM React.Node :=
  jsx%{<Component/>}

def readUndefinedTitle (props : OptionalUndefinedProps) : RuntimeM (Js.UndefinedOr Js.String) :=
  props.title

abbrev MaybeString := Js.UndefinedOr Js.String

js_object AliasedUndefinedProps where
  title? : MaybeString


example (props : AliasedUndefinedProps) : RuntimeM (Js.UndefinedOr Js.String) :=
  props.title

def nullable (Component : React.FunctionComponent OptionalNullableProps) (title : Js.Nullable Js.String) :
    React.ReactM React.Node :=
  jsx%{<Component title={title}/>}

def omittedNullable (Component : React.FunctionComponent OptionalNullableProps) :
    React.ReactM React.Node :=
  jsx%{<Component/>}

def readNullableTitle (props : OptionalNullableProps) :
    RuntimeM (Js.UndefinedOr (Js.Nullable Js.String)) := do
  Js.UndefinedOr.ofOption (← props.title)

def component : RuntimeM (React.FunctionComponent OptionalProps) :=
  Js.Function.ofLean fun props => do
    let title ← readTitle props
    jsx%{<span>{title}</span>}

-- Literal construction and native fields retain the same present-value checks.
example (Component : React.FunctionComponent OptionalProps) : React.ReactM React.Node :=
  jsx%{<Component title="present"/>}

example (Component : React.FunctionComponent OptionalProps) : React.ReactM React.Node :=
  jsx%{<Component title={js#"present"}/>}

example (Component : React.FunctionComponent OptionalProps) (name : Js.String) :
    React.ReactM React.Node :=
  jsx%{<Component title={js#!"Hello {name}"}/>}

example (props : OptionalProps) (Component : React.FunctionComponent OptionalProps) :
    React.ReactM React.Node :=
  jsx%{<Component @props={props}/>}

example (Component : React.FunctionComponent OptionalProps) (absent : Js.Undefined)
    (maybeTitle : Js.UndefinedOr Js.String) (nullableTitle : Js.Nullable Js.String)
    (wrong : Js Float) (props : OptionalProps) : True := by
  fail_if_success have _ : React.ReactM React.Node := jsx%{<Component title={absent}/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<Component title={maybeTitle}/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<Component title={nullableTitle}/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<Component title={wrong}/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<Component title="a" title="b"/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<Component unknown="a"/>}
  fail_if_success have _ : RuntimeM Js.String := props.title
  trivial

example (Component : React.FunctionComponent RequiredUndefinedProps) : True := by
  fail_if_success have _ : React.ReactM React.Node := jsx%{<Component/>}
  trivial

example (Component : React.FunctionComponent RequiredUndefinedProps) (title : Js.String) :
    React.ReactM React.Node :=
  jsx%{<Component title={Js.UndefinedOr.ofJs title}/>}

example (Component : React.FunctionComponent OptionalUndefinedProps) (title : Js.String) :
    React.ReactM React.Node :=
  jsx%{<Component title={Js.UndefinedOr.ofJs title}/>}

example (Component : React.FunctionComponent OptionalUndefinedProps) (title : Js.Nullable Js.String) : True := by
  fail_if_success have _ : React.ReactM React.Node := jsx%{<Component title={title}/>}
  trivial

example (Component : React.FunctionComponent OptionalNullableProps) (title : Js.UndefinedOr Js.String) : True := by
  fail_if_success have _ : React.ReactM React.Node := jsx%{<Component title={title}/>}
  trivial

js_object MixedProps where
  requiredTitle : Js.String
  title? : Js.String


example (Component : React.FunctionComponent MixedProps) : React.ReactM React.Node :=
  jsx%{<Component requiredTitle="required"/>}

example (Component : React.FunctionComponent MixedProps) : True := by
  fail_if_success have _ : React.ReactM React.Node := jsx%{<Component/>}
  fail_if_success have _ : React.ReactM React.Node := jsx%{<Component title="present"/>}
  trivial

/--
error: property `title` cannot have type `String`: it is not a JavaScript type, and has no `Js.Property` instance
-/
#guard_msgs in
js_object NonNativeProps where
  title? : String

end Vir.Fixtures.OptionalProps
