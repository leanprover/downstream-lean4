/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.Js.ObjectType
public import Vir.Js.StringLiteral
public meta import Lean.Data.Json
public meta import Lean.Elab.Term
public meta import Vir.Js.ObjectType
public meta import Vir.Js.StringLiteral

public section

/-!
JavaScript literals. `js%{ ... }` creates one ordinary JavaScript object each time it
runs. The expected type decides what it may contain: a type declared with `js_object`
has a table of properties, which the literal is checked against, and `Js.Object` is
open, so its names are not checked.
-/

namespace Lean.Vir.Js

/-- Binds the two native tuple entries, evaluating the source once and projecting
indices 0 then 1. This is indexed projection, not JavaScript iterator destructuring. -/
scoped macro "js#let" "(" first:ident "," second:ident ")" " ← " value:term : doElem =>
  `(doElem| do
    let tuple ← ($value)
    let $first ← Lean.Vir.Js.Tuple2.first tuple
    let $second ← Lean.Vir.Js.Tuple2.second tuple)

scoped macro "js#let" "(" first:ident "," second:ident ")" " := " value:term : doElem =>
  `(doElem| js#let ($first, $second) ← pure $value)

declare_syntax_cat jsEntry
syntax (name := jsSpread) "..." term:max : jsEntry
syntax (name := jsNamed) (ident <|> str) (" := " term)? : jsEntry

/-- The entries of a literal. The node has the kind of a `do` sequence, since Lean leaves
a `←` inside one where it is. Otherwise a surrounding `do` block would run it before the
literal, and so before an earlier `...`. -/
meta def literalEntries : Lean.Parser.Parser :=
  Lean.Parser.node ``Lean.Parser.Term.doSeqBracketed
    (Lean.Parser.sepBy (Lean.Parser.categoryParser `jsEntry 0) ","
      (Lean.Parser.symbol ", ") (allowTrailingSep := true))

/-- Creates one JavaScript object each time it runs. The expected type says which
properties it takes:

* `name := value` sets a property, and `name` alone is `name := name`. The value of an
  optional property may be an `Option`: `none` adds nothing.
* `"data-name" := value` is the same for a quoted name.
* `...base` copies the properties of `base`, which may also be an `Option`.

With the type `Js.Object`, or `Js.Any`, the object is open: its names are not checked. -/
scoped syntax (name := objectLiteral) "js%{" literalEntries "}" : term

/-- Runs an object literal or a `js#!` template that is written directly as a value, so
that it needs no `←`. Other expressions stay as they are. -/
meta partial def liftConstruction (value : Lean.TSyntax `term) :
    Lean.MacroM (Lean.TSyntax `term) :=
  if value.raw.isOfKind ``objectLiteral then `(← $value:term) else match value with
  | `(js#! $text:interpolatedStr) => `(← js#! $text)
  | `(($inner:term)) => liftConstruction inner
  | _ => pure value

/-- Whether a value is written as an object literal. -/
private meta partial def isObjectLiteral (value : Lean.Syntax) : _root_.Bool :=
  value.isOfKind ``objectLiteral || (value.isOfKind ``Lean.Parser.Term.paren && isObjectLiteral value[1])

/-- The object type a literal is checked against, or `none` for an open object. -/
private meta abbrev ObjectType := Option (Lean.Name × _root_.Array PropertyInfo)

/-- The values of a literal with properties that may be left out. `present` has a bit
for each of those that was given. -/
structure Construction.Fields where
  values : _root_.Array Js.Any
  present : UInt32 := 0

@[inline] def Construction.Fields.always (fields : Construction.Fields) (value : Js.Any) : Construction.Fields :=
  { fields with values := fields.values.push value }

@[inline] def Construction.Fields.optional (fields : Construction.Fields) (bit : UInt32) :
    Option Js.Any → Construction.Fields
  | some value => { values := fields.values.push value, present := fields.present ||| bit }
  | none => fields

/-- What `...value` accepts: an object, or one that may be missing, which adds nothing. -/
class Construction.Spread (α : Type) where
  spread : Js.Object → α → RuntimeM Unit

@[inline] instance [JsHandleView α] : Construction.Spread α :=
  ⟨fun object source => Construction.spread object (JsHandleView.unsafeCast source)⟩
@[inline] instance [Construction.Spread α] : Construction.Spread (Option α) :=
  ⟨fun object source? => match source? with
    | some source => Construction.Spread.spread object source
    | none => pure ()⟩

/-- The constant that names the properties of one host call, in order. A property with
a slot is present only when that bit is set. -/
meta def layoutConstant (names : _root_.Array (_root_.String × Option Nat)) : _root_.String :=
  (Lean.Json.arr <| names.map fun (name, slot?) =>
    .arr (#[.str name] ++ (slot?.map (fun slot => (slot : Lean.Json))).toArray)).compress

-- One host call that creates an object with the named properties, whose values are in
-- variables. Only their types say which ones may be missing, so it is elaborated late.
syntax (name := createObject) "vir_js_create% " "[" str,* "] " "[" term,* "]" : term

open Lean Elab Term Meta in
@[term_elab createObject] meta def elabCreateObject : TermElab := fun stx expected? => do
  let `(vir_js_create% [$names,*] [$values,*]) := stx | throwUnsupportedSyntax
  let mut layout := #[]
  let mut leading := #[]
  let mut later := #[]
  let mut slots := 0
  for name in names.getElems, value in values.getElems do
    let type ← whnfR (← instantiateMVars (← inferType (← elabTerm value none)))
    if type.getAppFn.isMVar then tryPostpone
    let mayBeMissing := type.isAppOfArity ``Option 1
    layout := layout.push (name.getString, if mayBeMissing then some slots else none)
    if mayBeMissing then
      if slots == 32 then throwError "one element takes at most 32 attributes that may be missing"
      later := later.push fun all => `(Lean.Vir.Js.Construction.Fields.optional $all $(quote (2 ^ slots)) $value)
      slots := slots + 1
    else if slots == 0 then leading := leading.push value
    else later := later.push fun all => `(Lean.Vir.Js.Construction.Fields.always $all $value)
  let constant ← `(Lean.Vir.JsValue.Internal.literal $(quote (layoutConstant layout)))
  let create ← if slots == 0 then
      `(Lean.Vir.Js.Construction.objectFromLayout ($constant, #[$leading,*], 0))
    else do
      let fields ← later.foldlM (fun all add => add all) (← `(Lean.Vir.Js.Construction.Fields.mk #[$leading,*] 0))
      `((fun fields : Lean.Vir.Js.Construction.Fields =>
        Lean.Vir.Js.Construction.objectFromLayout ($constant, fields.values, fields.present)) $fields)
  elabTerm create expected?

/-- Properties that one host call defines, with the variables that hold their values. -/
private meta structure Run where
  names : _root_.Array _root_.String := #[]
  values : _root_.Array Lean.Ident := #[]

private meta structure LiteralState where
  statements : _root_.Array (Lean.TSyntax `doElem) := #[]
  run : Run := {}
  /-- Whether the statements already create the object. -/
  created : _root_.Bool := false
  /-- The objects copied with `...`. -/
  sources : _root_.Array Lean.Ident := #[]
  /-- Names given so far. A required property never takes an `Option`, so it is present. -/
  seen : _root_.Array _root_.String := #[]

/-- The host call for properties whose values are already in variables. -/
meta def createObjectTerm (names : _root_.Array _root_.String) (values : _root_.Array Lean.Ident) :
    Lean.Elab.Term.TermElabM Lean.Term :=
  let names := names.map fun name => Lean.Syntax.mkStrLit name
  `(vir_js_create% [$names,*] [$values,*])

/-- Ends the run: the statements that follow see the object with its properties. -/
private meta def finishRun (object : Lean.Ident) (always := false) :
    StateT LiteralState Lean.Elab.Term.TermElabM Unit := do
  let state ← get
  if state.run.names.isEmpty && (state.created || !always) then return
  let call ← if state.run.names.isEmpty then `(Lean.Vir.Js.Object.empty) else createObjectTerm state.run.names state.run.values
  let statement ← if state.created then
      `(doElem| Lean.Vir.Js.Construction.spread $object (← $call:term))
    else `(doElem| let $object:ident : Lean.Vir.Js.Object ← $call:term)
  set { state with statements := state.statements.push statement, run := {}, created := true }

open Lean Elab Term Meta in
/-- Offers property names wherever a name can be written, before any error is reported. -/
private meta def completeEntries (type : Name) (opening list closing : Syntax) : TermElabM Unit := do
  let mut start? := opening.getTailPos?
  for item in list.getArgs do
    if item.isAtom then
      start? := item.getTailPos?
    else
      if let (some start, some stop) := (start?, item.getPos?) then
        if start < stop then addGapCompletion start stop type
      start? := none
      if item.isOfKind ``jsNamed && item[0].isIdent then
        addPropertyCompletion item[0] item[0].getId.eraseMacroScopes.toString type
  if let (some start, some stop) := (start?, closing.getPos?) then
    addGapCompletion start stop type

open Lean Elab Term Meta in
private meta def elabEntries (result : Ident) (object : ObjectType) (entries : _root_.Array Syntax) :
    StateT LiteralState TermElabM Unit := do
  let lift (value : Term) : TermElabM Term := liftMacroM (liftConstruction value)
  for entry in entries do
    let local_ := mkIdent (← mkFreshUserName `value)
    if entry.isOfKind ``jsSpread then
      -- As in JavaScript, the copy happens before anything written after it runs.
      finishRun result (always := true)
      let source ← lift ⟨entry[1]⟩
      -- Its type is checked at the end, by `vir_js_checked%`.
      let local_ := mkIdentFrom entry[1] local_.getId
      let statement ← if object.isNone && isObjectLiteral entry[1] then
          `(doElem| let $local_:ident : Lean.Vir.Js.Object := $source)
        else `(doElem| let $local_:ident := $source)
      let copy ← `(doElem| Lean.Vir.Js.Construction.Spread.spread $result $local_)
      modify fun s => { s with statements := s.statements ++ #[statement, copy], sources := s.sources.push local_ }
      continue
    if entry.isOfKind ``jsNamed then
      let nameStx := entry[0]
      let name ← propertyName nameStx
      if nameStx.isIdent && name.endsWith "?" then
        let plain := name.dropEnd 1
        throwErrorAt nameStx "write `{plain} := {if entry[1].isNone then name else "..."}`: `?` belongs in the \
          type of an object, and the value may be an `Option`. Write `\"{name}\"` for a name that ends in `?`"
      if name == "__proto__" then throwErrorAt nameStx "an object literal cannot set `__proto__`"
      if (← get).seen.contains name then throwErrorAt nameStx "property `{name}` is given twice"
      let value : Term ← if entry[1].isNone then
          unless nameStx.isIdent do throwErrorAt nameStx "`{name}` needs a value: `{name} := ...`"
          pure ⟨nameStx⟩
        else lift ⟨entry[1][1]⟩
      let statement ← withRef value <| match object with
        | some (typeName, table) => do
          let some info := findProperty? table name |
            throwErrorAt nameStx "`{name}` is not a property of `{.ofConstName typeName}`{suggestProperty table name}"
          let accessor := typeName ++ .str .anonymous name
          if nameStx.isIdent && (← getEnv).contains accessor then
            addConstInfo nameStx accessor
          let type ← exprToSyntax info.type
          if info.optional then `(doElem| let $local_:ident ← vir_js_optional% $value $type)
          else `(doElem| let $local_:ident ← Lean.Vir.Js.Property.Internal.write ($value : $type))
        | none => do
          if value.raw.isStrLit?.isSome then
            throwErrorAt value "`{value}` is Lean text. Write `js#{value}` for JavaScript text"
          let nested := !entry[1].isNone && isObjectLiteral entry[1][1]
          let value ← if nested then `(($value : Lean.Vir.Js.Object)) else pure value
          `(doElem| let $local_:ident ← vir_js_optional% $value _)
      -- The bits of one host call are a `UInt32`.
      if (← get).run.names.size == 32 then finishRun result
      modify fun s => { s with
        statements := s.statements.push statement
        run := { names := s.run.names.push name, values := s.run.values.push local_ }
        seen := s.seen.push name }
    else throwUnsupportedSyntax

/-- Checks the spreads of a literal, once their types are known, and that together with
the names written they provide every required property. -/
syntax (name := checkedLiteral) "vir_js_checked% " "(" term "; " str,* "; " ident,* ")" term:max : term

open Lean Elab Term Meta in
@[term_elab checkedLiteral] meta def elabCheckedLiteral : TermElab := fun stx expected? => do
  let `(vir_js_checked% ($object; $provided,*; $sources,*) $value) := stx | throwUnsupportedSyntax
  let object ← elabType object
  let mut present := provided.getElems.map (·.getString)
  for source in sources.getElems do
    let (type, mayBeAbsent) ← withoutAbsence (← inferType (← elabTerm source none))
    if type.getAppFn.isMVar then throwErrorAt source "cannot tell the type of the object after `...`"
    let source? ← objectTable? type
    match ← objectTable? object, source? with
    | some (typeName, table), some (_, sourceTable) =>
      for info in sourceTable do
        for target in table do
          -- A `*` name says nothing about a target that a more specific name covers.
          let shadowed := sourceTable.any fun other => other.name != info.name &&
            nameCovers info.name other.name && nameCovers other.name target.name
          if namesOverlap info.name target.name && !shadowed then
            unless ← propertyFits info.type target.type do
              throwErrorAt source "property `{info.name}` has type `{info.type}` here, but \
                `{target.name}` of `{.ofConstName typeName}` has type `{target.type}`"
        if !mayBeAbsent && !info.optional then present := present.push info.name
    | some _, none => throwErrorAt source "expected an object with declared properties, not `{type}`"
    | none, some _ => pure ()
    | none, none =>
      -- An open object takes anything that is a `Js.Object`.
      unless ← isDefEq type (mkConst ``Js.Object) do
        withLocalDeclD `source type fun local_ => do
          unless (← coerceSimple? local_ (mkConst ``Js.Object)) matches .some _ do
            throwErrorAt source "expected an object, not `{type}`"
  if let some (typeName, table) ← objectTable? object then checkMissing typeName table present
  elabTerm value expected?

open Lean Elab Term Meta in
@[term_elab objectLiteral] meta def elabObjectLiteral : TermElab := fun stx expected? => do
  tryPostponeIfNoneOrMVar expected?
  let unknown := m!"cannot tell which object this is. Give it a type, such as \
    `let options : Options ← js%\{ ... }`, or `Js.Object` for an open object"
  let some expected := expected? | throwError unknown
  let expected ← instantiateMVars expected
  -- Without `←`, the type is the object itself, or an optional parameter of it.
  let (plain, _) ← withoutAbsence expected
  if (← objectTable? plain).isSome || [``Js.Object, ``Js.Any].any (← whnfR plain).isConstOf then
    throwError "creating an object is an action; write `← js%\{ ... }`"
  let mut action := expected
  repeat
    if action.isApp then break
    let some unfolded ← unfoldDefinition? action | break
    action := unfolded
  let .app _ object := action | throwError unknown
  let object ← instantiateMVars object
  let wrapped := object
  -- An optional parameter fixes the type as `Option T`; the object is still a `T`.
  let mut object := object
  let mut wrap : Term → TermElabM Term := pure
  repeat
    let type ← whnfR object
    if type.isAppOfArity ``Option 1 then
      let previous := wrap
      wrap := fun value => do previous (← `(some $value))
    else if type.isAppOfArity ``Js.UndefinedOr 1 || type.isAppOfArity ``Js.Nullable 1 then
      let previous := wrap
      wrap := fun value => do previous (← `(Lean.Vir.JsHandleView.unsafeCast $value))
    else break
    object ← instantiateMVars type.appArg!
  if object.getAppFn.isMVar then
    tryPostpone
    throwError unknown
  let table? ← objectTable? object
  let head ← whnfR object
  unless table?.isSome || head.isConstOf ``Js.Object || head.isConstOf ``Js.Any do
    throwError "`{object}` is not an object type. Declare it with `js_object`, or use `Js.Object`"
  if let some (type, _) := table? then
    completeEntries type stx[0] stx[1][0] stx[2]
  let result := mkIdent (← mkFreshUserName `object)
  let ((), state) ← (do
    elabEntries result table? stx[1][0].getSepArgs
    finishRun result (always := true)).run {}
  let sources := state.sources
  if sources.isEmpty then
    if let some (typeName, table) := table? then checkMissing typeName table state.seen
  let statements := state.statements
  let objectStx ← exprToSyntax object
  let wrappedStx ← exprToSyntax wrapped
  let mut value ← `((Lean.Vir.JsHandleView.unsafeCast $result : $objectStx))
  unless sources.isEmpty do
    let provided := state.seen.map fun name => Syntax.mkStrLit name
    value ← `(vir_js_checked% ($objectStx; $provided,*; $sources,*) $value)
  value ← wrap value
  let term ← `(do
    $[$statements:doElem]*
    pure ($value : $wrappedStx))
  withMacroExpansion stx term <| elabTermEnsuringType term expected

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
      let value ← liftConstruction value
      `(doElem| Lean.Vir.Js.Construction.element $array $value)
    `(Lean.Vir.Js.Construction.array fun $array => do
      $[$writes:doElem]*
      pure ())

end Lean.Vir.Js
