/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Emilio J. Gallego Arias, Wojciech Nawrocki, Sebastian Ullrich,
  Eric Wieser
-/

module

public import Vir.ProofWidgets.Html
public meta import Lean.Elab.SyntheticMVars
public meta import Lean.PrettyPrinter.Formatter
public meta import Lean.PrettyPrinter.Parenthesizer
meta import Vir.Compiler.Interface.Classify.JsInterface
public meta import Vir.Compiler.Interface.Classify.Reduce
public meta import Lean.Data.Html.Syntax
public meta import Lean.Data.Html.Elab

public section

/-!
JSX syntax for VIR's native, client-executed ProofWidgets HTML facade.

A `jsx%{...}` literal contains a single root element. Elements are parsed with
Lean's HTML syntax (`Lean.Html.Syntax`), so tag names, attributes, text, HTML
comments and character references follow its rules. Text follows JSX line joining.

The lowering is deliberately native: lowercase tags lower directly to
React-node construction actions and uppercase tags lower to Lean-authored
component actions. It does not construct upstream ProofWidgets' serializable
RPC `Html` tree, nor Lean's `Lean.Html` document tree.
-/

namespace Lean.Vir.ProofWidgets.Jsx

open Lean Parser
open Lean.Html.Syntax (Content Element ElementView TagName Attr rawSymbol content
  decodeCharacterReferences)

/-- Marks a schema projection as optional in JSX. Its declared type describes
present values; reading it with `js_field%` additionally admits `undefined`.
This is schema metadata only: omitted fields are not written or defaulted. -/
meta initialize jsOptionalAttr : TagAttribute ←
  registerTagAttribute `js_optional "optional native JSX props schema field" fun name => do
    unless (← getEnv).getProjectionFnInfo? name |>.isSome do
      throwError "`js_optional` applies only to a props schema field projection"

/-- Reconstruct the view established by the props schema or constructor. -/
private meta def knownView (value : Term) : MacroM Term :=
  `(Lean.Vir.JsHandleView.unsafeCast $value)

private meta def isNativeView (type : Expr) : MetaM Bool := do
  if type.isFVar then
    return (← Lean.Meta.synthInstance? (mkApp (mkConst ``Lean.Vir.JsHandleView) type)).isSome
  return type.isAppOfArity ``Lean.Vir.Js 1 ||
    (Vir.Interface.jsInterfaceForType? (← getEnv) type).isSome

/-- A JSX literal `jsx%{<tag attr*>content</tag>}` with a single root element.

Attributes are `name="text"`, `name={value}` or `name` (JavaScript `true`).
Children are text, elements and `{value}` interpolations. -/
@[term_parser]
meta def «jsx%» : Parser :=
  -- The opening brace is a `rawSymbol` so that `content` receives leading whitespace.
  leading_parser "jsx%" >> rawSymbol "{" >> content >> "}"

/-- Reads one declared field from a typed native props object. -/
syntax:max "js_field% " term:arg str : term

-- Internal elaboration node: only JSX interpolation inserts this syntax.
syntax (name := nativeChild) "vir_native_child% " term : term

-- React's key is element metadata, not a field in the component's props schema.
syntax (name := nativeKey) "vir_native_key% " term : term

private meta partial def isNativeKeyShape (type : Lean.Expr) : Lean.MetaM Bool := do
  let type ← Lean.Meta.whnf type
  if type.isConstOf ``Lean.Vir.Js.String || type.isConstOf ``Lean.Vir.Js.Undefined then
    return true
  if type.isAppOfArity ``Lean.Vir.Js 1 then
    return #[``Float, ``Nat].any (← Lean.Meta.whnf type.appArg!).isConstOf
  for constructor in #[``Lean.Vir.Js.Nullable, ``Lean.Vir.Js.UndefinedOr] do
    if type.isAppOfArity constructor 1 then
      return ← isNativeKeyShape type.appArg!
  return false

elab_rules : term
  | `(vir_native_key% $key) => do
    let value ← Lean.Elab.Term.elabTerm key none
    let type ← Lean.Meta.whnf (← Lean.Meta.inferType value)
    unless ← isNativeKeyShape type do
      throwErrorAt key "JSX key expects a native string, number or bigint, optionally null or undefined"
    return value

elab_rules : term
  | `(vir_native_child% $child) => do
    let value ← Lean.Elab.Term.elabTerm child none
    Lean.Elab.Term.synthesizeSyntheticMVarsUsingDefault
    let type ← Lean.Meta.whnf (← Lean.Meta.inferType value)
    let valueSyntax ← Lean.Elab.Term.exprToSyntax value
    let node := Lean.mkConst ``Lean.Vir.React.Node
    let action := Lean.mkApp (Lean.mkConst ``Lean.Vir.React.ReactM) node
    let lowered ← if ← isNativeView type then do
        Lean.Elab.liftMacroM `(pure (Lean.Vir.React.Node.ofJs $valueSyntax))
      else
        let result ← Lean.Meta.mkFreshTypeMVar
        let runtimeAction := mkApp (mkConst ``Lean.Vir.RuntimeM) result
        unless ← Lean.Meta.isDefEq type runtimeAction do
          throwErrorAt child "JSX children must be native values or actions returning native values; Lean arrays are not supported"
        Lean.Elab.liftMacroM `(do
          let nativeValue ← ($valueSyntax)
          pure (Lean.Vir.React.Node.ofJs nativeValue))
    Lean.Elab.Term.elabTermEnsuringType lowered action

private meta def nameFromDotted (text : String) : Name :=
  text.splitOn "." |>.foldl (fun name part =>
    if part.isEmpty then name else .str name part) .anonymous

private meta def isComponentName (text : String) : Bool :=
  text.splitOn "." |>.all fun part =>
    !part.isEmpty && isIdFirst part.front && part.all isIdRest

private meta def componentIdent (tag : TagName) : CoreM Ident := do
  let name ← tag.view
  unless isComponentName name do
    throwErrorAt tag "expected a Lean component identifier"
  -- This is a reference written by the user, not a generated identifier. Keep
  -- its original range so Lean's reference tools and unused-variable linter
  -- see the component use in the macro expansion.
  return ⟨Syntax.ident tag.raw.getHeadInfo name.toRawSubstring (nameFromDotted name) []⟩

/-- Unlike HTML, JSX tag names are case-sensitive, so end tags must match exactly. -/
-- Use Element.checkNamesMatch once it supports exact comparison.
private meta def checkEndTag (elem : ElementView) : CoreM Unit := do
  let some endTag := elem.endTag? | return
  let startName ← elem.startTag.name.view
  let endName ← endTag.name.view
  if endName != startName then
    let hint ← MessageData.hint m!"Replace with start tag" #[startName] (ref? := endTag.name)
    throwErrorAt endTag.name m!"Mismatched end tag, expected `{startName}` but got `{endName}`{hint}"

/-- A named JSX attribute and the construction term for its native value. -/
private meta structure NamedAttr where
  /-- The whole attribute, for error reporting. -/
  ref : Syntax
  name : String
  value : Term

/-- The props written on a start tag. -/
private meta inductive AttrsView where
  /-- A complete native props object supplied with `@props={value}`. -/
  | exact (props : Term)
  | named (attrs : Array NamedAttr)

private meta def viewAttrs (attrs : Array Attr) : Lean.Elab.Term.TermElabM AttrsView := do
  let mut named := #[]
  for attr in attrs do
    match ← attr.view with
    | .val { name := nameStx, val, .. } =>
      let name ← nameStx.view
      if name == "@props" then
        let .interp value ← val.view |
          throwErrorAt val "`@props` expects an interpolated native props object `@props=\{value}`"
        unless attrs.size == 1 do
          throwErrorAt attr "`@props` must be supplied alone; construct or update the object explicitly"
        return .exact (← value.view).term
      let value ← match ← val.view with
        | .str text =>
          withRef text `(← Lean.Vir.JsValue.ofString $(quote (← decodeCharacterReferences text)))
        | .interp value =>
          Lean.Elab.liftMacroM (Lean.Vir.Js.liftConstructionString (← value.view).term)
      named := named.push { ref := attr, name, value }
    | .bool nameStx =>
      let name ← nameStx.view
      if name == "@props" then
        throwErrorAt attr "`@props` expects an interpolated native props object `@props=\{value}`"
      -- As in React JSX, an attribute without a value is `true`.
      let value ← withRef nameStx `(← Lean.Vir.JsValue.ofBool true)
      named := named.push { ref := attr, name, value }
    | .interp true _ =>
      throwErrorAt attr "JSX object spread is not implemented; use @props=\{value} to pass exact native props"
    | .interp false _ =>
      throwErrorAt attr "JSX attributes must be named; use @props=\{value} to pass exact native props"
  for attr in named do
    if attr.name == "__proto__" then
      throwErrorAt attr.ref "JSX attributes do not support `__proto__`; use explicit property operations for prototype semantics"
  return .named named

-- Only plain phantom markers can describe a structural props schema.
private meta def checkPropsObject (ref : Syntax) (type : Lean.Expr) :
    Lean.Elab.Term.TermElabM Unit := do
  if let .error error ← (Vir.Interface.resourceInterfaceType? (← getEnv) type).run then
    throwErrorAt ref "{error.toMessageData}"

private meta def propsSchema? (component : Ident) : Lean.Elab.Term.TermElabM (Option Name) := do
  let value ← Lean.Elab.Term.elabTerm component none
  let type ← Lean.Meta.whnf (← Lean.Meta.inferType value)
  if !type.isAppOfArity ``Lean.Vir.Js.Function1 2 then
    return none
  let argument ← Lean.Meta.whnf (type.getArg! 0)
  if !argument.isAppOfArity ``Lean.Vir.Js 1 then
    return none
  checkPropsObject component argument
  let props := argument.appArg!
  if props.getAppNumArgs != 0 then
    return none
  let some name := props.constName? | return none
  if (Lean.getStructureInfo? (← Lean.getEnv) name).isNone then
    return none
  return some name

private meta def schemaFields (schema : Name) :
    Lean.Elab.Term.TermElabM (Array (String × Lean.Expr × Bool)) := do
  let info := Lean.getStructureInfo (← Lean.getEnv) schema
  unless info.parentInfo.isEmpty do
    throwError "JSX props schemas do not support inherited fields"
  info.fieldNames.mapIdxM fun index field => do
    let fieldText := field.getString!
    if fieldText == "__proto__" || fieldText == "key" || fieldText == "children" then
      throwError "JSX props schema `{schema}` uses reserved field `{fieldText}`"
    let some projection := info.getProjFn? index |
      throwError "JSX props schema `{schema}` has no projection for field `{fieldText}`"
    let declaration ← Lean.getConstInfo projection
    Lean.Meta.forallTelescopeReducing declaration.type fun arguments result => do
      let result ← Lean.Meta.whnf result
      if arguments.size != 1 || result.hasFVar then
        throwError "JSX props schema `{schema}` has dependent field `{field}`; dependent schemas are unsupported"
      match ← (Vir.Interface.resourceInterfaceType? (← getEnv) result).run with
      | .ok (some _) => pure ()
      | .ok none =>
        throwError "JSX props schema `{schema}` field `{field}` must have a JavaScript view type"
      | .error error =>
        throwError "JSX props schema `{schema}` field `{field}`: {error.toMessageData}"
      pure (field.getString!, result, jsOptionalAttr.hasTag (← Lean.getEnv) projection)

private meta def typedAttributes (schema : Name) (attrs : Array NamedAttr) :
    Lean.Elab.Term.TermElabM (Array NamedAttr) := do
  let fields ← schemaFields schema
  let mut names : Array String := #[]
  let mut checked := #[]
  for attr in attrs do
    let name := attr.name
    if names.contains name then
      throwErrorAt attr.ref s!"duplicate JSX prop `{name}`"
    names := names.push name
    if name == "key" then
      checked := checked.push { attr with value := ← withRef attr.ref `(vir_native_key% $(attr.value)) }
      continue
    if name == "children" then
      throwErrorAt attr.ref "supply children between the JSX tags, or use the native exact-props escape hatch"
    let some (_, expected, _) := fields.find? fun (field, _, _) => field == name |
      throwErrorAt attr.ref s!"unknown JSX prop `{name}` for schema `{schema}`"
    -- Constrain the actual emitted expression, including monadic lifts. A
    -- separate preflight elaboration could choose different implicit types.
    let expectedSyntax ← Lean.Elab.Term.exprToSyntax expected
    checked := checked.push { attr with value := ← withRef attr.ref `(($(attr.value) : $expectedSyntax)) }
  for (field, _, isOptional) in fields do
    unless isOptional || names.contains field do
      throwError "missing required JSX prop `{field}` for schema `{schema}`"
  return checked

private meta def schemaOfObject (object : Term) : Lean.Elab.Term.TermElabM Name := do
  let value ← Lean.Elab.Term.elabTerm object none
  let type ← Lean.Meta.whnf (← Lean.Meta.inferType value)
  unless type.isAppOfArity ``Lean.Vir.Js 1 do
    throwErrorAt object "`js_field%` expects a JavaScript-owned typed props object"
  checkPropsObject object type
  let schema := type.appArg!
  if schema.getAppNumArgs != 0 then
    throwErrorAt object "`js_field%` does not support parameterized or dependent props schemas"
  let some name := schema.constName? |
    throwErrorAt object "`js_field%` expects a declared props schema structure"
  unless (Lean.getStructureInfo? (← Lean.getEnv) name).isSome do
    throwErrorAt object "`js_field%` expects a declared props schema structure"
  return name

elab_rules : term
  | `(js_field% $object $field:str) => do
    let schema ← schemaOfObject object
    let name := field.getString
    let fields ← schemaFields schema
    let some (_, fieldType, isOptional) := fields.find? fun (candidate, _, _) => candidate == name |
      throwErrorAt field s!"unknown declared JSX prop `{name}` for schema `{schema}`"
    let fieldType := if isOptional && !fieldType.isAppOfArity ``Lean.Vir.Js.UndefinedOr 1 then
        Lean.mkApp (Lean.mkConst ``Lean.Vir.Js.UndefinedOr) fieldType
      else fieldType
    let resultType := Lean.mkApp (Lean.mkConst ``Lean.Vir.RuntimeM) fieldType
    let objectType ← Lean.Elab.Term.exprToSyntax
      (Lean.mkApp (Lean.mkConst ``Lean.Vir.Js) (Lean.mkConst schema))
    let valueId ← Lean.Elab.liftMacroM (mkIdent <$> Macro.addMacroScope `value)
    let narrowed ← Lean.Elab.liftMacroM (knownView valueId)
    Lean.Elab.Term.elabTermEnsuringType (← Lean.Elab.liftMacroM `(term| do
      let $valueId ← Lean.Vir.Js.Object.get ($object : $objectType) (← Lean.Vir.JsValue.ofString $(quote name))
      pure $narrowed)) resultType

-- Keep the dependency on the upstream text token layout in one place.
private meta def sourceText (text : Lean.Html.Syntax.Text) : String :=
  text.raw[0].getAtomVal

-- TextCommentsView.getText collapses spaces. Until upstream offers a whitespace
-- policy, use its text tokens and decoder. Gaps around line breaks disappear,
-- surviving lines join with one space, and references are always literal data.
private meta def jsxText (run : Lean.Html.Syntax.TextCommentsView) : CoreM String := do
  let mut out := ""
  let mut gap := ""
  let mut afterBreak := false
  for item in run.stxs do
    let .inl text := item | continue
    let s := sourceText text
    let mut i : String.Pos.Raw := ⟨0⟩
    while !i.atEnd s do
      let c := i.get s
      if c == '\n' || c == '\r' then
        afterBreak := true
        gap := ""
      else if c == ' ' || c == '\t' then
        unless afterBreak do gap := gap.push c
      else
        out := if afterBreak && !out.isEmpty then out.push ' ' else out ++ gap
        afterBreak := false
        gap := ""
        if c == '&' then
          let (value, stop) ← Lean.Html.Syntax.decodeCharacterReferenceAt s i fun b e =>
            match text.raw.getPos? with
            | none => text.raw
            | some pos => .atom (.synthetic ⟨pos.byteIdx + b.byteIdx⟩ ⟨pos.byteIdx + e.byteIdx⟩ true) (b.extract s e)
          out := out ++ value
          i := stop
          continue
        out := out.push c
      i := i.next s
  return out ++ gap

/-- Lowers the children of an element to child construction actions. -/
private meta def childActions (elem : ElementView) : Lean.Elab.Term.TermElabM (Array Term) := do
  let some children := elem.children? | return #[]
  let mut actions := #[]
  for child in ← children.view do
    match child with
    | .textComments text =>
      let value ← jsxText text
      if value.isEmpty then continue
      actions := actions.push
        (← withRef text.getSyntax `(Lean.Vir.React.Node.text (← Lean.Vir.JsValue.ofString $(quote value))))
    | .interp false value =>
      actions := actions.push (← withRef value `(vir_native_child% $((← value.view).term)))
    | .interp true value =>
      throwErrorAt value "JSX child spread has been removed; insert a native array of supported React child values with \{children}"
    | .element element =>
      let content : Content := ⟨mkNode Lean.Html.Syntax.contentKind #[element]⟩
      actions := actions.push (← withRef element `(term| jsx%{$content:content}))
  return actions

private meta def transformElement (elem : ElementView) (attrs : AttrsView)
    (sealProps : Bool) : Lean.Elab.Term.TermElabM Term := do
  let tag ← elem.startTag.name.view
  let propsId := mkIdent (← MonadQuotation.addMacroScope `props)
  let childrenId := mkIdent (← MonadQuotation.addMacroScope `children)
  let mut writes : Array (TSyntax `doElem) := #[]
  match attrs with
  | .exact value =>
    writes := writes.push <| ← `(doElem| let $propsId := $value)
  | .named attrs =>
    let fields ← attrs.mapM fun attr =>
      `(term| ($(quote attr.name), Lean.Vir.Js.erase $(attr.value)))
    -- One host call batches construction, but changes failure ordering:
    -- all attribute effects run before any field is defined. If definition
    -- fails, later attribute effects have already run; children have not.
    writes := writes.push <| ← `(doElem|
      let $propsId ← Lean.Vir.Js.Construction.objectFromFields #[$[$fields],*])
  let childValues ← (← childActions elem).mapM fun action => `(← ($action))
  -- Likewise, all child effects run before structural lifting defines any
  -- child-array index. A lifting failure can follow later child effects than
  -- the former per-child path. Keep this policy explicit in JSX tests.
  writes := writes.push <| ← `(doElem|
    let $childrenId ← Lean.Vir.Js.Construction.arrayFromValues #[$[$childValues],*])
  let result ← if tag.front.isUpper then
      let component ← componentIdent elem.startTag.name
      let closingComponent ← componentIdent (elem.endTag?.getD elem.startTag).name
      let props ← if sealProps then
          Lean.Elab.liftMacroM (knownView propsId)
        else pure (propsId : Term)
      `(Lean.Vir.React.Node.functionComponent
        (with_annotate_term $closingComponent $component) $props $childrenId)
    else
      `(Lean.Vir.React.Node.createElement
        (← Lean.Vir.React.ElementType.tag (← Lean.Vir.JsValue.ofString $(quote tag)))
        $propsId $childrenId)
  `(show Lean.Vir.React.ReactM Lean.Vir.React.Node from do
    $[$writes:doElem]*
    ($result))

private meta def elabElement (stx : Element) : Lean.Elab.Term.TermElabM Lean.Expr := withRef stx do
  let elem ← stx.view
  checkEndTag elem
  let tag ← elem.startTag.name.view
  let isComponent := tag.front.isUpper
  unless isComponent do
    stx.checkNoVoidChildren
  let attrs ← viewAttrs elem.startTag.attrs
  let (attrs, sealProps) ← match attrs with
    | .named named =>
      if isComponent then
        if let some schema ← propsSchema? (← componentIdent elem.startTag.name) then
          pure (.named (← typedAttributes schema named), true)
        else pure (attrs, false)
      else pure (attrs, false)
    | .exact _ => pure (attrs, false)
  Lean.Elab.Term.elabTerm (← transformElement elem attrs sealProps) none

/-- Returns the root element of a `jsx%{...}` literal. Surrounding whitespace and
HTML comments are allowed; any other content is an error. -/
private meta def rootElement (stx : Content) : CoreM Element := do
  let mut root? := none
  for item in ← stx.view do
    match item with
    | .element element =>
      if root?.isSome then
        throwErrorAt element "`jsx%\{...}` must contain a single root element"
      root? := some element
    | .textComments run =>
      -- A character reference is content even when it decodes to a space.
      for item in run.stxs do
        let .inl text := item | continue
        unless (sourceText text).all Lean.Html.isAsciiWhitespace do
          throwErrorAt text "`jsx%\{...}` must contain a single root element, not text"
    | .interp _ value =>
      throwErrorAt value "`jsx%\{...}` must contain a single root element, not an interpolation"
  let some root := root? |
    throwErrorAt stx "`jsx%\{...}` must contain a single root element"
  return root

elab_rules : term
  | `(term| jsx%{$h:content}) => do elabElement (← rootElement h)

end Lean.Vir.ProofWidgets.Jsx
