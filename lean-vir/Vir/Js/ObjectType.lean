/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Js.Generated
public meta import Lean.Elab.Command
public meta import Lean.Elab.Term
public meta import Lean.EnvExtension
public meta import Lean.Data.EditDistance
public meta import Vir.Host
public meta import Vir.Compiler.Interface.Classify.Reduce

public section

/-!
Types of JavaScript objects. `js_object` declares one with a table of its properties,
which `js%{ ... }` and JSX check values against.
-/

namespace Lean.Vir.Js

/-- How a value written in an object literal becomes a JavaScript property. `view` is
the type of the stored value. Every instance must
cost O(1): JavaScript values are stored as they are, and text needs an explicit
`Js.String`. Reading gives back an `α`, and throws for a stored value that is not one. -/
class Property (α : Type) (view : outParam Type) where
  toProperty : α → RuntimeM view
  fromProperty : view → RuntimeM α

@[inline] instance [JsHandleView α] : Property α α := ⟨pure, pure⟩
@[inline] instance : Property Bool (Js Bool) := ⟨JsValue.ofBool, JsValue.toBool⟩
-- The default, so that `count := 1` works in an open object.
@[default_instance high, inline] instance : Property Float (Js Float) := ⟨JsValue.ofFloat, JsValue.toFloat⟩

/-- The value to store for a property. -/
@[inline] def Property.Internal.write {α view : Type} [Property α view] [JsHandleView view] (value : α) :
    RuntimeM Js.Any := do
  return Js.erase (← Property.toProperty value)

/-- The value to store for a property that may be missing. -/
@[inline] def Property.Internal.writeOption {α view : Type} [Property α view] [JsHandleView view]
    (value? : Option α) : RuntimeM (Option Js.Any) :=
  value?.mapM write

/-- A property that is always present. -/
@[inline] def Property.Internal.read {α view : Type} [Property α view] [JsHandleView view]
    (object : Js.Object) (name : _root_.String) : RuntimeM α := do
  Property.fromProperty (view := view) (JsHandleView.unsafeCast (← Js.Object.get object (JsValue.Internal.literal name)))

/-- A property that may be absent, which JavaScript reads as `undefined`. -/
@[inline] def Property.Internal.read? {α view : Type} [Property α view] [JsHandleView view]
    (object : Js.Object) (name : _root_.String) : RuntimeM (Option α) := do
  let stored ← Js.Object.get object (JsValue.Internal.literal name)
  if ← Js.UndefinedOr.isUndefined (JsHandleView.unsafeCast stored : Js.UndefinedOr Js.Any) then return none
  return some (← Property.fromProperty (view := view) (JsHandleView.unsafeCast stored))

-- Stores the value of a property that may be missing. The action gives a `Js.Any` for a
-- plain value and an `Option Js.Any` for an `Option`, which `vir_js_create%` tells apart.
syntax (name := optionalProperty) "vir_js_optional% " term:max ppSpace term:max : term

open Lean Elab Term Meta in
@[term_elab optionalProperty] meta def elabOptionalProperty : TermElab := fun stx expected? => do
  let `(vir_js_optional% $value $type) := stx | throwUnsupportedSyntax
  let isOption (value : Expr) : TermElabM _root_.Bool := do
    return (← whnfR (← instantiateMVars (← inferType value))).isAppOfArity ``Option 1
  let write (value : Expr) : TermElabM Expr := do
    let stored ← exprToSyntax value
    elabTerm (← if ← isOption value then `(Lean.Vir.Js.Property.Internal.writeOption $stored)
      else `(Lean.Vir.Js.Property.Internal.write $stored)) expected?
  if type.raw.isOfKind ``Parser.Term.hole then
    let value ← elabTerm value none
    -- A variable of unknown type gets it from its own definition, not from this use.
    if value.isFVar && (← instantiateMVars (← inferType value)).getAppFn.isMVar then
      tryPostpone
      throwError "cannot tell the type of this value"
    if (← whnfR (← instantiateMVars (← inferType value))).isConstOf ``_root_.String then
      throwError "this is Lean text. Convert it with `← text.toJs`, or write `js#\"text\"` if it is constant"
    return ← write value
  let type ← elabType type
  let option := mkApp (mkConst ``Option [0]) type
  let withHint (hint : Expr) := do ensureHasType hint (← elabTerm value hint)
  -- `T` and `Option T` are different hints, so the value alone decides if it can. A
  -- function never is an `Option`, and elaborating nested ones twice would be slow.
  let saved ← saveState
  let wasOption ← IO.mkRef false
  let alone? ← if value.raw.isOfKind ``Parser.Term.fun then pure none else observing? <| withoutErrToSorry do
    -- Solve only what belongs to this value: the code around it may still fix other types.
    let alone ← instantiateMVars (← withSynthesize (postpone := .partial) (elabTerm value none))
    wasOption.set (← isOption alone)
    let found ← instantiateMVars (← inferType alone)
    if alone.hasExprMVar || found.hasExprMVar then
      unless ← isOption alone do failure
      return none
    return some (← ensureHasType (if ← isOption alone then option else type) alone)
  match alone? with
  | some (some value) => write value
  | some none =>
    saved.restore
    write (← withHint option)
  | none =>
    match ← observing? (withoutErrToSorry (withHint type)) with
    | some value => write value
    | none =>
      let some value ← observing? (withoutErrToSorry (withHint option)) |
        write (← withHint (if ← wasOption.get then option else type))
      write value

/-- One property of a type declared with `js_object`. `type` abstracts the parameters
of the object type. A name that ends in `*` stands for every name with that prefix. -/
meta structure PropertyInfo where
  name : _root_.String
  type : Lean.Expr
  optional : _root_.Bool
  deriving Inhabited

meta initialize objectTableExt : Lean.MapDeclarationExtension (_root_.Array PropertyInfo) ←
  Lean.mkMapDeclarationExtension

/-- The properties of an object type, with its parameters filled in. -/
meta def objectTable? (type : Lean.Expr) : Lean.MetaM (Option (Lean.Name × _root_.Array PropertyInfo)) := do
  let type ← Lean.Meta.whnfR (← Lean.instantiateMVars type)
  let .const name _ := type.getAppFn | return none
  let some table := objectTableExt.find? (← Lean.getEnv) name | return none
  return some (name, table.map fun info => { info with type := info.type.beta type.getAppArgs })

/-- Whether `general` applies to every name that `specific` stands for. A name that ends
in `*` stands for all names with that prefix. -/
meta def nameCovers (general specific : _root_.String) : _root_.Bool :=
  let stem (name : _root_.String) := if name.endsWith "*" then (name.dropEnd 1).toString else name
  general == specific || (general.endsWith "*" && (stem specific).startsWith (stem general))

/-- Whether one property can have both names. -/
meta def namesOverlap (left right : _root_.String) : _root_.Bool :=
  nameCovers left right || nameCovers right left

/-- Names that every JavaScript object inherits from `Object.prototype`. Reading a missing
property with such a name gives the inherited value. -/
private meta def inheritedNames : _root_.Array _root_.String := #["constructor", "hasOwnProperty",
  "isPrototypeOf", "propertyIsEnumerable", "toLocaleString", "toString", "valueOf",
  "__defineGetter__", "__defineSetter__", "__lookupGetter__", "__lookupSetter__"]

/-- The declaration that applies to `name`: its own, or the longest matching `*` name. -/
meta def findProperty? (table : _root_.Array PropertyInfo) (name : _root_.String) : Option PropertyInfo :=
  table.find? (·.name == name) <|> table.foldl (init := none) fun best? info =>
    if nameCovers info.name name && best?.all (·.name.length < info.name.length) then some info else best?

/-- Removes `Option`, `Js.UndefinedOr` and `Js.Nullable` around a type, and says whether
there were any. -/
meta def withoutAbsence (type : Lean.Expr) : Lean.MetaM (Lean.Expr × _root_.Bool) := do
  let mut type ← Lean.instantiateMVars type
  let mut found := false
  repeat
    let head ← Lean.Meta.whnfR type
    unless #[``Option, ``Js.UndefinedOr, ``Js.Nullable].any (head.isAppOfArity · 1) do break
    type ← Lean.instantiateMVars head.appArg!
    found := true
  return (type, found)

/-- Whether a property of type `source` can be read as `target`. Every JavaScript value
is a `Js.Any`. -/
meta def propertyFits (source target : Lean.Expr) : Lean.MetaM _root_.Bool := do
  return (← Lean.Meta.whnfR target).isConstOf ``Js.Any || (← Lean.Meta.isDefEq source target)

/-- The names a literal may use, for an error message. -/
meta def suggestProperty (table : _root_.Array PropertyInfo) (name : _root_.String) : Lean.MessageData := Id.run do
  let near := table.filterMap fun info =>
    (Lean.EditDistance.levenshtein info.name name 3).map (·, info.name)
  let some (_, best) := near.foldl (init := (none : Option (Nat × _root_.String))) fun best next =>
    if best.all (next.1 < ·.1) then some next else best | return ""
  return m!". Did you mean `{best}`?"

/-- Reports the required properties that are not in `provided`. -/
meta def checkMissing (typeName : Lean.Name) (table : _root_.Array PropertyInfo)
    (provided : _root_.Array _root_.String) : Lean.Elab.Term.TermElabM Unit := do
  let missing := table.filter fun info => !info.optional && !provided.contains info.name
  unless missing.isEmpty do
    let names := ", ".intercalate (missing.map fun info => s!"`{info.name}`").toList
    throwError "missing {names} for `{.ofConstName typeName}`"

/-- The declaration that carries an object type's property names for the editor. Lean's
field completion only knows structures, so the names are registered as one, without the
cost of declaring a structure with that many fields. -/
meta def completionName (type : Lean.Name) : Lean.Name := type ++ `_properties

/-- Offers the properties of `type` while `stx` is being typed. -/
meta def addPropertyCompletion (stx : Lean.Syntax) (typed? : Option _root_.String) (type : Lean.Name) :
    Lean.Elab.Term.TermElabM Unit := do
  Lean.Elab.addCompletionInfo <|
    .fieldId stx (typed?.map .mkSimple) (← Lean.getLCtx) (completionName type)

/-- Offers the properties of `type` in the white space between two positions. Lean
looks for completions on one line at a time. -/
meta def addGapCompletion (start stop : _root_.String.Pos.Raw) (type : Lean.Name) :
    Lean.Elab.Term.TermElabM Unit := do
  let map ← Lean.getFileMap
  let first := (map.toPosition start).line
  let last := (map.toPosition stop).line
  for line in [first:last + 1] do
    let from_ := if line == first then start else map.ofPosition ⟨line, 0⟩
    let to := if line == last then stop else ⟨(map.ofPosition ⟨line + 1, 0⟩).byteIdx - 1⟩
    addPropertyCompletion (.atom (.synthetic from_ to true) "") none type

syntax jsObjectField := ppLine (ident <|> str) (noWs "?")? " : " term

/-- Declares the type of a JavaScript object, like a TypeScript `interface`:

```
js_object LabelProps where
  title : Js.String
  highlight? : Bool
  "data-*" : Js.String
```

A `?` after a name makes the property optional, as in `highlight?` or `"aria-label"?`. A value of this type is the JavaScript
object itself. Create one with `js%{ title := text }` and read it with `props.title`. -/
syntax (name := jsObjectCmd) (docComment)? (Lean.Parser.Command.visibility)? "js_object " ident (ppSpace bracketedBinder)*
  (" extends " term)? " where" manyIndent(jsObjectField) : command

meta initialize accessorsOption : Lean.Option _root_.Bool ←
  Lean.Option.register `js_object.accessors {
    defValue := true
    descr := "define a reading function for every property of a `js_object`" }

meta def propertyName (stx : Lean.Syntax) : Lean.Elab.Term.TermElabM _root_.String := do
  match stx.isStrLit? with
  | some name => return name
  | none =>
    let .str .anonymous name := stx.getId.eraseMacroScopes |
      throwErrorAt stx "expected a single property name"
    return name

/-- The name in a declaration, and whether the property is optional. A `?` inside quotes
belongs to the name. -/
private meta def fieldName (field : Lean.Syntax) : Lean.Elab.Term.TermElabM (_root_.String × _root_.Bool) := do
  let name ← propertyName field[0]
  if field[0].isIdent && name.endsWith "?" then return ((name.dropEnd 1).toString, true)
  return (name, !field[1].isNone || name.endsWith "*")

/-- Names that every object type already defines in Lean, besides `to` and its parent's name. -/
private meta def reservedAccessors : _root_.Array _root_.String :=
  #["handle", "mk", "unsafeFromHandle", "_properties"]

/-- The declared type of a property of an object type. -/
syntax (name := propertyType) "vir_js_property_type% " term:max str : term

open Lean Elab Term in
@[term_elab propertyType] meta def elabPropertyType : TermElab := fun stx _ => do
  let `(vir_js_property_type% $object $name) := stx | throwUnsupportedSyntax
  let some (_, table) ← objectTable? (← elabType object) | throwUnsupportedSyntax
  let some info := findProperty? table name.getString | throwUnsupportedSyntax
  return info.type

open Lean Elab Command in
/-- Elaborates a generated command, and stops at the first one with an error: the rest
would repeat it, and Lean panics if a name is registered twice. -/
private meta def elabGenerated (command : Syntax) : CommandElabM Unit := do
  let before := (← get).messages
  modify fun s => { s with messages := {} }
  let mut failed := true
  try
    elabCommand command
    failed := (← get).messages.hasErrors
  finally
    modify fun s => { s with messages := before ++ s.messages }
  if failed then throwAbortCommand

open Lean Elab Command in
@[command_elab jsObjectCmd] meta def elabJsObject : CommandElab := fun stx => do
  let `($[$doc?:docComment]? $[$vis?:visibility]? js_object $name $params* $[extends $parent?]? where $[$fields:jsObjectField]*) := stx
    | throwUnsupportedSyntax
  let parent ← match parent? with | some parent => pure parent | none => `(Lean.Vir.Js.Object)
  let args := (← params.mapM fun param => match param with
    | `(bracketedBinder| ($ids* : $_)) => pure (ids.map fun id => (⟨id⟩ : Lean.Term))
    | _ => throwErrorAt param "`js_object` parameters are written `(name : type)`").flatten
  let implicits ← params.mapM fun param => match param with
    | `(bracketedBinder| ($ids* : $type)) => `(bracketedBinder| {$ids* : $type})
    | _ => throwUnsupportedSyntax
  if let some parentStx := parent? then
    liftTermElabM <| Term.elabBinders params fun _ => do
      let type ← Term.elabType parentStx
      unless (← Meta.whnfR type).isConstOf ``Js.Object || (← objectTable? type).isSome do
        throwErrorAt parentStx "`{type}` is not an object type. Declare it with `js_object`, or extend `Js.Object`"
  if name.getId.hasMacroScopes then
    throwErrorAt name "a macro that declares a `js_object` needs a fixed name, such as `$(mkIdent `Options)`"
  -- The full name, as another `T` can be in scope, or a property can be called like its type.
  let currNamespace ← getCurrNamespace
  let fullName := if name.getId.getRoot == `_root_ then name
    else mkIdentFrom name (`_root_ ++ currNamespace ++ name.getId)
  let self ← `($fullName $args*)
  let sub (suffix : Name) := mkIdentFrom name (fullName.getId ++ suffix)
  let ofHandle := sub `unsafeFromHandle
  -- The constructor of a private structure is private already.
  if vis?.any (·.raw.isOfKind ``Parser.Command.private) then
    elabGenerated (← `($[$doc?:docComment]? @[vir_js_interface] $[$vis?:visibility]? structure $name $params* extends $parent:term where
      mk ::))
  else
    elabGenerated (← `($[$doc?:docComment]? @[vir_js_interface] $[$vis?:visibility]? structure $name $params* extends $parent:term where
      private mk ::))
  elabGenerated (← `(@[inline] $[$vis?:visibility]? def $ofHandle $implicits* (handle : Lean.Vir.JsHandle) : $self :=
    ⟨Lean.Vir.JsHandleView.unsafeFromHandle handle⟩))
  elabGenerated (← `(@[inline] $[$vis?:visibility]? instance $implicits:bracketedBinder* : Lean.Vir.JsHandleView $self where
    toHandle value := value.handle
    unsafeFromHandle := $ofHandle))
  elabGenerated (← `(@[inline] $[$vis?:visibility]? instance $implicits:bracketedBinder* : CoeOut $self $parent :=
    ⟨fun value => Lean.Vir.JsHandleView.unsafeCast value⟩))
  if parent?.isSome then
    elabGenerated (← `($[$vis?:visibility]? instance $implicits:bracketedBinder* : Lean.Vir.Js.Extends $self $parent :=
      Lean.Vir.Js.Extends.unsafeIntro))
  let declName ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo fullName
  let table ← liftTermElabM <| Term.elabBinders params fun xs => do
    let mut table : _root_.Array PropertyInfo := #[]
    if let some (_, inherited) ← objectTable? (← Term.elabType parent) then
      table ← inherited.mapM fun info => return { info with type := ← Meta.mkLambdaFVars xs info.type }
    let mut declared : _root_.Array _root_.String := #[]
    for field in fields do
      let nameStx := field.raw[0]
      let type : Lean.Term := ⟨field.raw[3]⟩
      let (text, optional) ← fieldName field
      if declared.contains text then throwErrorAt nameStx "property `{text}` is declared twice"
      declared := declared.push text
      if text == "__proto__" then throwErrorAt nameStx "`__proto__` cannot be a property"
      if optional && inheritedNames.contains text then
        throwErrorAt nameStx "`{text}` cannot be optional: every JavaScript object inherits a value \
          with this name, so a missing one cannot be seen"
      let type ← Term.elabType type
      Term.synthesizeSyntheticMVarsNoPostponing
      let type ← instantiateMVars type
      if type.hasExprMVar then throwErrorAt field.raw[3] "write the whole type of `{text}`, without `_`"
      if let .error error ← (Vir.Interface.resourceInterfaceType? (← getEnv) (← Meta.whnf type)).run then
        throwErrorAt nameStx "property `{text}`: {error.toMessageData}"
      unless type.hasFVar do
        let view ← Meta.mkFreshExprMVar (mkSort 1)
        unless (← Meta.trySynthInstance (← Meta.mkAppM ``Property #[type, view])) matches .some _ do
          throwErrorAt nameStx "property `{text}` cannot have type `{type}`: it is not a JavaScript type, \
            and has no `Js.Property` instance"
      -- The object is also a value of its parent, and a name can match a `*` property, so
      -- the type of the more specific name must fit the other one.
      for old in table do
        if namesOverlap old.name text then
          let expected := old.type.beta xs
          unless ← if nameCovers old.name text then propertyFits type expected else propertyFits expected type do
            throwErrorAt nameStx "property `{text}` has type `{type}`, but the object already has `{old.name} : {expected}`"
          if old.name == text && optional && !old.optional then
            throwErrorAt nameStx "property `{text}` is required by the parent type"
      let info : PropertyInfo := { name := text, type := ← Meta.mkLambdaFVars xs type, optional }
      table := if table.any (·.name == text) then table.map fun old => if old.name == text then info else old
        else table.push info
    return table
  modifyEnv (objectTableExt.insert · declName table)
  let names := sub `_properties
  elabGenerated (← `($[$vis?:visibility]? meta def $names : Unit := ()))
  modifyEnv (registerStructure · {
    structName := completionName declName
    fields := table.filterMap fun info => if info.name.endsWith "*" then none else some {
      fieldName := .mkSimple info.name, projFn := completionName declName
      subobject? := none, binderInfo := .default } })
  if accessorsOption.get (← getOptions) then
    let parentName ← liftTermElabM <| Term.elabBinders params fun _ => do
      return (← Meta.whnfR (← Term.elabType parent)).getAppFn.constName
    let reserved := reservedAccessors.push s!"to{parentName.getString!}"
    for field in fields do
      let nameStx := field.raw[0]
      let (text, optional) ← liftTermElabM <| fieldName field
      if text.endsWith "*" then continue
      if reserved.contains text then
        throwErrorAt nameStx "Lean uses `{name}.{text}` for the object itself. Write \
          `set_option js_object.accessors false in` before `js_object`, and read properties with `Js.Object.get`"
      let accessor := mkIdentFrom nameStx (fullName.getId ++ .str .anonymous text)
      -- Not the type as written: inside `T.name`, names from `T` would come first.
      let type ← `(vir_js_property_type% $self $(quote text))
      -- `undefined` already covers absence in a property that allows it.
      let optional := optional && !(← liftTermElabM <| Term.elabBinders params fun _ => do
        let some (_, table) ← objectTable? (← Term.elabType self) | return false
        let some info := findProperty? table text | return false
        return (← Meta.whnfR info.type).isAppOfArity ``Js.UndefinedOr 1)
      let read ← if optional then `(Lean.Vir.Js.Property.Internal.read?) else `(Lean.Vir.Js.Property.Internal.read)
      -- A property may have a parameter's type, whose view is only known at the use.
      let views ← if params.isEmpty then pure #[] else pure #[
        ← `(bracketedBinder| {view : Type}), ← `(bracketedBinder| [Lean.Vir.Js.Property $type view]),
        ← `(bracketedBinder| [Lean.Vir.JsHandleView view])]
      let result ← if optional then `(Option $type) else pure type
      elabGenerated (← `(@[inline] $[$vis?:visibility]? def $accessor $implicits* $views* (object : $self) :
          Lean.Vir.RuntimeM $result :=
        $read (Lean.Vir.JsHandleView.unsafeCast object) $(quote text)))

end Lean.Vir.Js
