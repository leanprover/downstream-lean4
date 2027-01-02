/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Vir.ProofWidgets.Jsx
meta import Vir.Attributes
meta import Vir.Host

public section

namespace Vir.Fixtures.JsObjects

open Lean.Vir Lean.Vir.Browser Lean.Vir.React
open scoped Lean.Vir.Js

/-! An options object, and calls that take one. -/

js_object PanelOptions where
  mode : Js.String
  delay? : Float
  once? : Bool

def open_ (receive : Js.Function1 PanelOptions Unit) (options : PanelOptions) : RuntimeM Unit :=
  receive.callVoid options

@[vir_export] def openOnce (receive : Js.Function1 PanelOptions Unit) : RuntimeM Unit := do
  open_ receive (← js%{ mode := js#"side", once := true })

/-- The right object wins, and `none` changes nothing. -/
@[vir_export] def openFrom (receive : Js.Function1 PanelOptions Unit) (late : Bool) : RuntimeM Unit := do
  let base : PanelOptions ← js%{ mode := js#"side", delay := 2 }
  let changes : PanelOptions ← js%{ mode := js#"full" }
  open_ receive (← js%{ ...base, ...(if late then some changes else none), once := true })

/-- An optional property in another effect. -/
@[vir_export] def openLater (receive : Js.Function1 PanelOptions Unit) (late : Bool) : DomM Unit := do
  open_ receive (← js%{ mode := js#"side", delay := if late then some 2 else none })

/-- As in JavaScript, `...base` copies before the next value runs. -/
@[vir_export] def copyThenRun (base : PanelOptions) (change : Js.Function1 PanelOptions Js.String) :
    RuntimeM PanelOptions := do
  let options : PanelOptions ← js%{ ...base, mode := ← change.call base }
  return options

/-- Lean keeps the property names and the constant text after the first run, which the
test checks by counting conversions. The object is new each time. -/
@[vir_export] def constantText (options : PanelOptions) : RuntimeM PanelOptions := do
  let _ ← options.delay
  js%{ mode := js#"constant text", delay := 2 }

/-- An open object takes the same values as a typed one. -/
@[vir_export] def openValues (delay : Bool) : RuntimeM Js.Object :=
  js%{ flag := true, count := 1, low := -2.5, delay := if delay then some 2.0 else none,
       inner := js%{ flag := false }, ...(js%{ last := 3 }) }

/-! A memoized component whose props are a typed object. -/

js_object ButtonStyle where
  display? : Js.String
  gap? : Js.String
  border? : Js.String
  opacity? : Float
  "--*" : Js.String

js_object ButtonProps where
  label : Js.String
  style? : ButtonStyle
  onPress : Js.Function1 SyntheticEvent Unit
  "data-*" : Js.String
  children? : Node

@[vir_export] def createButton (record : Js.Function1 ButtonProps Unit) :
    RuntimeM (FunctionComponent ButtonProps) := do
  let component ← FunctionComponent.ofLean fun (props : ButtonProps) => do
    record.callVoid props
    let style ← props.style
    let children ← props.children
    jsx%{<button style={style} onClick={← props.onPress}>{← props.label}{children}</button>}
  return component

@[vir_export] def buttonStyle (border : Bool) : RuntimeM ButtonStyle := do
  let solid := js#"1px solid"
  js%{ display := js#"grid", gap := js#"8px", opacity := 0.5,
       "--accent" := js#"red", border := if border then some solid else none }

@[vir_export] def withHeldStyle (Button : FunctionComponent ButtonProps) (label : Js.String)
    (style : ButtonStyle) (onPress : Js.Function1 SyntheticEvent Unit) : ReactM Node :=
  jsx%{<Button label={label} style={style} onPress={onPress} data-kind="held">!</Button>}

@[vir_export] def withInlineStyle (Button : FunctionComponent ButtonProps) (label : Js.String)
    (onPress : Js.Function1 SyntheticEvent Unit) : ReactM Node :=
  jsx%{<Button label={label} style={js%{ display := js#"grid" }} onPress={onPress}/>}

/-! Text between tags is JavaScript text. In braces, `js#"..."` is, and Lean text is not. -/
example : ReactM Node := jsx%{<b>bold {js#"text"}</b>}
example (_text : String) : True := by
  fail_if_success have _ : ReactM Node := jsx%{<b>{"text"}</b>}
  fail_if_success have _ : ReactM Node := jsx%{<b title={"text"}/>}
  fail_if_success have _ : ReactM DependencyList := deps#["text"]
  fail_if_success have _ : ReactM Node := jsx%{<b>{_text}</b>}
  trivial

/-- One object, passed twice. -/
@[vir_export] def propsObject (label : Js.String) (style : ButtonStyle)
    (onPress : Js.Function1 SyntheticEvent Unit) : RuntimeM ButtonProps :=
  js%{ label, style, onPress }

@[vir_export] def sameProps (record : Js.Function1 ButtonProps Unit) (props : ButtonProps) :
    RuntimeM Unit := do
  record.callVoid props
  record.callVoid props

@[vir_export] def copyProps (props : ButtonProps) (label : Js.String) : RuntimeM ButtonProps :=
  js%{ ...props, label }

/-! The type can come from a later use, and may have parameters. -/

js_object Row (α : Type) where
  item : α
  index? : Float

def useRow (_ : Row Js.String) : RuntimeM Unit := pure ()

def laterUse (item : Js.String) : RuntimeM Unit := do
  let row ← js%{ item, index := 3 }
  useRow row

def readRow (row : Row Js.String) : RuntimeM Js.String := row.item

def openObject (value : Js.String) : RuntimeM Js.Object := js%{ "any name" := value }

/-- `convert` stands for a conversion that only the condition should pay for. -/
@[vir_export] def debugProps (debug : Bool) (convert : Js.Function0 Js.String)
    (kind : Js.String) (onPress : Js.Function1 SyntheticEvent Unit) : RuntimeM ButtonProps := do
  let mut props : ButtonProps ← js%{
    label := js#"part", onPress, "data-kind" := if debug then none else some kind }
  if debug then
    props ← js%{ ...props, "data-id" := ← convert.call, style := js%{ opacity := 1 } }
  return props

/-! Reading gives back the declared type, so a value that was read can be written again. -/

js_object Settings where
  on : Bool
  size : Float
  raw : Js Float
  label? : Js.String
  limit? : Float
  dark? : Bool
  mode? : RequestMode
  maybe? : Js.UndefinedOr Js.String

example (settings : Settings) : RuntimeM Bool := settings.on
example (settings : Settings) : RuntimeM Float := settings.size
example (settings : Settings) : RuntimeM (Js Float) := settings.raw
example (settings : Settings) : RuntimeM (Option Js.String) := settings.label
example (settings : Settings) : RuntimeM (Option Float) := settings.limit
example (settings : Settings) : RuntimeM (Option RequestMode) := settings.mode
-- A choice is the JavaScript string, as in TypeScript: it compares like one, and text is not a choice.
example (mode : RequestMode) : RuntimeM Bool := Js.strictEqual mode RequestMode.sameOrigin
example (mode : RequestMode) : Js.String := mode
example (_text : Js.String) : True := by
  fail_if_success have _ : RequestMode := _text
  trivial
example (settings : Settings) : RuntimeM (Js.UndefinedOr Js.String) := settings.maybe

@[vir_export] def rewritten (settings : Settings) : RuntimeM Settings := do
  js%{ on := !(← settings.on), size := (← settings.size) + 1, raw := ← settings.raw,
       label := ← settings.label, limit := (← settings.limit).map (· * 2), dark := ← settings.dark,
       mode := ← settings.mode }

@[vir_export] def copyRequest (init : RequestInit) : RuntimeM RequestInit := do
  js%{ method := ← init.method, body := ← init.body, cache := ← init.cache }

/-- A prop that may be missing can be passed on, and stays missing. -/
@[vir_export] def passOn (Target : FunctionComponent ButtonProps) (Untyped : FunctionComponent Js.Object)
    (props : ButtonProps) : ReactM Node := do
  let style ← props.style
  let children ← props.children
  jsx%{<div style={style}>
    <Target label={← props.label} onPress={← props.onPress} style={style}>{children}</Target>
    <Untyped style={style}/>
  </div>}

example (props : ButtonProps) : ReactM DependencyList := do
  deps#[← props.style, ← props.label]
example (Target : FunctionComponent ButtonProps) (props : ButtonProps) (id : Option Js.String) :
    ReactM Node :=
  jsx%{<Target key={id} label={← props.label} onPress={← props.onPress}/>}

/--
error: Type mismatch
  mode
has type
  Option Js.String
but is expected to have type
  Js.String
-/
#guard_msgs in
def optionForRequired (mode : Option Js.String) : RuntimeM PanelOptions := js%{ mode := mode }

-- `fail_if_success` hides the uses it checks.
set_option linter.unusedVariables false in
example (Target : FunctionComponent ButtonProps) (label : Option Js.String) (style : Option Js.String)
    (onPress : Js.Function1 SyntheticEvent Unit) : True := by
  fail_if_success have _ : ReactM Node := jsx%{<Target label={label} onPress={onPress}/>}
  fail_if_success have _ : ReactM Node := jsx%{<Target label={js#"x"} onPress={onPress} style={style}/>}
  trivial

/-- One host call carries 32 optional properties, so this takes two. -/
@[vir_export] def manyOptional (value : Js.String) (skip : Nat) : RuntimeM Js.Object :=
  let pick (index : Nat) : Option Js.String := if index == skip then none else some value
  js%{ first := value,
       p0 := pick 0, p1 := pick 1, p2 := pick 2, p3 := pick 3, p4 := pick 4, p5 := pick 5,
       p6 := pick 6, p7 := pick 7, p8 := pick 8, p9 := pick 9, p10 := pick 10, p11 := pick 11,
       p12 := pick 12, p13 := pick 13, p14 := pick 14, p15 := pick 15, p16 := pick 16, p17 := pick 17,
       p18 := pick 18, p19 := pick 19, p20 := pick 20, p21 := pick 21, p22 := pick 22, p23 := pick 23,
       p24 := pick 24, p25 := pick 25, p26 := pick 26, p27 := pick 27, p28 := pick 28, p29 := pick 29,
       p30 := pick 30, p31 := pick 31, p32 := pick 32, p33 := pick 33,
       last := value }

def optionalShorthand (item : Js.String) (index? : Option Float) : RuntimeM (Row Js.String) :=
  js%{ item, index := index? }

/-! The type of a value decides whether it may be missing, however it is written. -/

def optionalForms (late : Bool) (delay? : Option Float) (item : Js.String) : RuntimeM Unit := do
  let _ : Row Js.String ← js%{ item, index := 2 }
  let _ : Row Js.String ← js%{ item, index := none }
  let _ : Row Js.String ← js%{ item, index := some 2 }
  let _ : Row Js.String ← js%{ item, index := if late then 1 else 2 }
  let _ : Row Js.String ← js%{ item, index := if late then none else some 2 }
  let _ : Row Js.String ← js%{ item, index := match delay? with | none => none | some d => some (d + 1) }
  let _ : Row Js.String ← js%{ item, index := do let delay ← delay?; guard (delay > 1); return delay }
  let _ : Row Js.String ← js%{ item, index := (delay?.map fun d => d * 2) <|> some 1 }
  let _ : Row Js.String ← js%{ item, index := delay?.getD 1 }

structure Seconds where
  value : Float

instance : Js.Property Seconds (Js Float) := ⟨(JsValue.ofFloat ·.value), fun n => return ⟨← JsValue.toFloat n⟩⟩

js_object Timing where
  wait? : Seconds
  mode? : RequestMode
  row? : Row Js.String

/-- Forms that need the declared type to be understood. -/
def optionalHints (late : Bool) (item : Js.String) : RuntimeM Unit := do
  let _ : Timing ← js%{ mode := some .cors }
  let _ : Timing ← js%{ mode := if late then some .cors else none }
  let _ : Timing ← js%{ mode := if late then .cors else .navigate, wait := ⟨1⟩ }
  let _ : Timing ← js%{ wait := some ⟨1⟩ }
  let _ : Timing ← js%{ row := some (← js%{ item }) }
  let _ : Timing ← js%{ row := ← js%{ item } }

/-- An optional property does not fix the types of the code around it. -/
def otherTypes (delay : Option Float) (item : Js.String) : RuntimeM Float := do
  let one ← pure 1
  let next := fun x => x + 1
  let _ : Row Js.String ← js%{ item, index := delay }
  return next (one + 0.5)

def genericItem [JsHandleView α] (item : α) (index : Option Float) : RuntimeM (Row α) := js%{ item, index }

/-! Mistakes. -/

/--
error: `toString` cannot be optional: every JavaScript object inherits a value with this name, so a missing one cannot be seen
-/
#guard_msgs in
js_object Inherited where
  toString? : Js.String

/-- error: `onse` is not a property of `PanelOptions`. Did you mean `once`? -/
#guard_msgs in
def unknownName (mode : Js.String) : RuntimeM PanelOptions := js%{ mode, onse := true }

/-- error: missing `onPress` for `ButtonProps` -/
#guard_msgs in
def missing (label : Js.String) : RuntimeM ButtonProps := js%{ label }

-- Lean text is converted by hand, also when it is a literal.
/--
error: Type mismatch
  text
has type
  String
but is expected to have type
  Js.String
-/
#guard_msgs in
def leanText (text : String) : RuntimeM (Row Js.String) := js%{ item := text }

/-- error: `"text"` is Lean text. Write `js#"text"` for JavaScript text -/
#guard_msgs in
def openText : RuntimeM Js.Object := js%{ item := "text" }

/--
error: Type mismatch
  "text"
has type
  String
but is expected to have type
  Js.String
-/
#guard_msgs in
def literalText : RuntimeM (Row Js.String) := js%{ item := "text" }

/-- error: this is Lean text. Convert it with `← text.toJs`, or write `js#"text"` if it is constant -/
#guard_msgs in
def openVariable (text : String) : RuntimeM Js.Object := js%{ item := text }

/--
error: Type mismatch
  index
has type
  Option Nat
but is expected to have type
  Option Float
-/
#guard_msgs in
def wrongOption (item : Js.String) (index : Option Nat) : RuntimeM (Row Js.String) := js%{ item, index }

/-- error: property `item` is given twice -/
#guard_msgs in
def twice (item : Js.String) : RuntimeM (Row Js.String) := js%{ item, item }

/-- error: cannot tell which object this is. Give it a type, such as `let options : Options ← js%{ ... }`, or `Js.Object` for an open object -/
#guard_msgs in
def noType (value : Js.String) : RuntimeM Unit := do
  let _ ← js%{ value }

/--
error: cannot tell which object this is. Give it a type, such as `let options : Options ← js%{ ... }`, or `Js.Object` for an open object
---
error: cannot tell the type of this value
-/
#guard_msgs in
def noNestedType (color : Js.String) : RuntimeM Js.Object := do
  let style ← js%{ color, width := 2 }
  js%{ style }

/--
error: write `item := ...`: `?` belongs in the type of an object, and the value may be an `Option`. Write `"item?"` for a name that ends in `?`
-/
#guard_msgs in
def markedName (item : Option Js.String) : RuntimeM Js.Object := js%{ item? := item }

/--
error: write `item := item?`: `?` belongs in the type of an object, and the value may be an `Option`. Write `"item?"` for a name that ends in `?`
-/
#guard_msgs in
def markedShorthand (item? : Option Js.String) : RuntimeM Js.Object := js%{ item? }

/-! A type declares each property once, and a value of it is a value of its parent. -/

private js_object Secret where
  token : Js.String
  "aria-label"? : Js.String
  "odd?" : Bool

private def secret (token : Js.String) : RuntimeM Secret := js%{ token, "aria-label" := token, "odd?" := true }

js_object Labelled where
  label : Js.String
  extra : Js.Any
  "data-*" : Js.String

js_object Narrower extends Labelled where
  extra : Float

/-- error: `Js.String` is not an object type. Declare it with `js_object`, or extend `Js.Object` -/
#guard_msgs in
js_object FakeString extends Js.String where
  label : Js.String

/-- error: property `label` has type `Float`, but the object already has `label : Js.String` -/
#guard_msgs in
js_object OtherType extends Labelled where
  label : Float

/-- error: property `label` is required by the parent type -/
#guard_msgs in
js_object LessLabelled extends Labelled where
  label? : Js.String

/-- error: property `data-count` has type `Float`, but the object already has `data-* : Js.String` -/
#guard_msgs in
js_object OutsidePattern extends Labelled where
  "data-count" : Float

js_object AnyData where
  "data-*" : Js.Any

js_object TextData extends AnyData where
  "data-text-*" : Js.String

js_object MixedData where
  "data-id" : Js.String
  "data-*" : Js.Any

def mixedCopy (base : MixedData) : RuntimeM MixedData := js%{ ...base }

def outsideNarrowPattern (value : Js.Any) : RuntimeM TextData := js%{ "data-other" := value }

/--
error: Type mismatch
  value
has type
  Js.Any
but is expected to have type
  Js.String
-/
#guard_msgs in
def longestPattern (value : Js.Any) : RuntimeM TextData := js%{ "data-text-1" := value }

js_object AnyTextData where
  "data-text-*" : Js.Any

/-- error: property `data-*` has type `Js.String`, but the object already has `data-text-* : Js.Any` -/
#guard_msgs in
js_object WiderPattern extends AnyTextData where
  "data-*" : Js.String

js_object WiderAny extends TextData where
  "data-t*" : Js.Any

/-- error: `Vir.Fixtures.JsObjects.TextData` has already been declared -/
#guard_msgs in
js_object TextData where
  title : Js.String

/-! Another type of the same name is in scope, and properties have the names of types. -/

js_object Event where
  Node : Js.String
  child : Node
  Event : Js.String

def childOf (event : JsObjects.Event) : RuntimeM Node := event.child

js_object _root_.Vir.Fixtures.JsObjectsAtRoot where
  title : Js.String

def rootTitle (value : JsObjectsAtRoot) : RuntimeM Js.String := value.title

abbrev Amount := Js.String
abbrev Priced.Amount := Js Float

js_object Priced where
  amount : Amount

def amountOf (priced : Priced) : RuntimeM Js.String := priced.amount

/-- error: write the whole type of `items`, without `_` -/
#guard_msgs in
js_object Unfinished where
  items : Js.Array _

/--
error: Type mismatch
  JsValue.ofFloat 1
has type
  RuntimeM (Js Float)
but is expected to have type
  RuntimeM Js.String
-/
#guard_msgs in
instance : Js.Property Nat Js.String := ⟨fun _ => JsValue.ofFloat 1, fun _ => pure 1⟩

/-- error: property `a` is declared twice -/
#guard_msgs in
js_object Twice where
  a? : Js.String
  a : Js.String

/--
error: Lean uses `Reserved.handle` for the object itself. Write `set_option js_object.accessors false in` before `js_object`, and read properties with `Js.Object.get`
-/
#guard_msgs in
js_object Reserved where
  handle : Js.String

/--
error: Lean uses `ReservedParent.toLabelled` for the object itself. Write `set_option js_object.accessors false in` before `js_object`, and read properties with `Js.Object.get`
-/
#guard_msgs in
js_object ReservedParent extends Labelled where
  toLabelled : Js.String

js_object CountData where
  "data-count" : Float

js_object AnyCountData where
  "data-*" : Float

js_object LabelData where
  "data-count" : Js.String
  "data-*" : Js.String

/-- error: property `data-count` has type `Float` here, but `data-count` of `LabelData` has type `Js.String` -/
#guard_msgs in
def spreadExact (base : CountData) (text : Js.String) : RuntimeM LabelData :=
  js%{ "data-count" := text, ...base }

/-- error: property `data-*` has type `Float` here, but `data-count` of `LabelData` has type `Js.String` -/
#guard_msgs in
def spreadPattern (base : AnyCountData) (text : Js.String) : RuntimeM LabelData :=
  js%{ "data-count" := text, ...base }

abbrev MakesPanel := RuntimeM PanelOptions

abbrev OpenObject := Js.Object

/-- error: creating an object is an action; write `← js%{ ... }` -/
#guard_msgs in
def noArrowAlias (mode : Js.String) : OpenObject := js%{ mode }

def throughAlias (mode : Js.String) : MakesPanel := js%{ mode }

/-- error: creating an object is an action; write `← js%{ ... }` -/
#guard_msgs in
def noArrow (mode : Js.String) : PanelOptions := js%{ mode }

/-- error: creating an object is an action; write `← js%{ ... }` -/
#guard_msgs in
def noArrowOptional (mode : Js.String) : Option PanelOptions := js%{ mode }

/-- error: missing `mode` for `PanelOptions` -/
#guard_msgs in
def mergedMissing (base : Option PanelOptions) : RuntimeM PanelOptions := js%{ ...base, once := true }

/-- error: expected an object with declared properties, not `Js.Object` -/
#guard_msgs in
def mergedOpen (base : Js.Object) (mode : Js.String) : RuntimeM PanelOptions := js%{ mode, ...base }

/-- error: expected an object, not `Js.String` -/
#guard_msgs in
def mergedText (base : Js.String) : RuntimeM Js.Object := js%{ ...base }

/-- error: `lable` is not a property of `ButtonProps`. Did you mean `label`? -/
#guard_msgs in
def badProp (Button : FunctionComponent ButtonProps) (label : Js.String) : ReactM Node :=
  jsx%{<Button lable={label}/>}

js_object IconProps where
  name : Js.String

/-- error: `IconProps` has no `children` property -/
#guard_msgs in
def badChildren (Icon : FunctionComponent IconProps) (name : Js.String) : ReactM Node :=
  jsx%{<Icon name={name}>text</Icon>}

js_object CountChildren where
  children : Float

/-- error: children between tags are a `Node`, but `children` of `CountChildren` has type `Float` -/
#guard_msgs in
def wrongChildren (Count : FunctionComponent CountChildren) : ReactM Node := jsx%{<Count>text</Count>}

js_object KeyProps where
  key : Js.String

/--
error: React keeps `key` for itself, so a component never sees it. Give the property of `KeyProps` another name
-/
#guard_msgs in
def keyProp (Item : FunctionComponent KeyProps) (key : Js.String) : ReactM Node := jsx%{<Item key={key}/>}

/-- error: `IconProps` has no `children` property -/
#guard_msgs in
def exactNoChildren (Icon : FunctionComponent IconProps) (props : IconProps) : ReactM Node :=
  jsx%{<Icon @props={props}>text</Icon>}

/-- error: children between tags are a `Node`, but `children` of `CountChildren` has type `Float` -/
#guard_msgs in
def exactWrongChildren (Count : FunctionComponent CountChildren) (props : CountChildren) : ReactM Node :=
  jsx%{<Count @props={props}>text</Count>}

def exactChildren (Button : FunctionComponent ButtonProps) (props : ButtonProps) : ReactM Node :=
  jsx%{<Button @props={props}>text</Button>}

/--
error: React keeps `key` for itself, so a component never sees it. Give the property of `KeyProps` another name
-/
#guard_msgs in
def exactKey (Item : FunctionComponent KeyProps) (props : KeyProps) : ReactM Node := jsx%{<Item @props={props}/>}

/-- error: duplicate JSX prop `id` -/
#guard_msgs in
def twiceInTag : ReactM Node := jsx%{<div id="a" id="b"/>}

end Vir.Fixtures.JsObjects
