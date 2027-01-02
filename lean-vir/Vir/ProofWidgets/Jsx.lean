/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Emilio J. Gallego Arias, Wojciech Nawrocki, Sebastian Ullrich,
  Eric Wieser
-/

module

public import Vir.ProofWidgets.Html
public meta import Vir.Js.Literal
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

-- Internal elaboration node: only JSX interpolation inserts this syntax.
syntax (name := nativeChild) "vir_native_child% " term : term

-- React's key is element metadata, not a property of the component.
syntax (name := nativeKey) "vir_native_key% " term : term

-- An object literal in `style` is an open object, also when `do` has already bound it to
-- a variable. A value that has a type keeps it.
syntax (name := nativeStyle) "vir_native_style% " term : term

elab_rules : term
  | `(vir_native_style% $style) => do
    let value ← Lean.Elab.Term.elabTerm style none
    if (← Lean.instantiateMVars (← Lean.Meta.inferType value)).getAppFn.isMVar then
      discard <| Lean.Meta.isDefEq (← Lean.Meta.inferType value) (mkConst ``Lean.Vir.Js.Object)
    return value

private meta partial def isNativeKeyShape (type : Lean.Expr) : Lean.MetaM Bool := do
  let type ← Lean.Meta.whnf type
  if type.isConstOf ``Lean.Vir.Js.String || type.isConstOf ``Lean.Vir.Js.Undefined then
    return true
  if type.isAppOfArity ``Lean.Vir.Js 1 then
    return #[``Float, ``Nat].any (← Lean.Meta.whnf type.appArg!).isConstOf
  for constructor in #[``Option, ``Lean.Vir.Js.Nullable, ``Lean.Vir.Js.UndefinedOr] do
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
      else if type.isAppOfArity ``Option 1 then do
        Lean.Elab.liftMacroM `(return Lean.Vir.React.Node.ofJs (← Lean.Vir.Js.UndefinedOr.ofOption $valueSyntax))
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
  nameRef : Syntax
  name : String
  value : Term
  /-- Written without a value, which means `true`. -/
  isFlag : Bool := false
  /-- The declared type, for a property of a `js_object`. -/
  declared? : Option Lean.Vir.Js.PropertyInfo := none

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
          withRef text `(Lean.Vir.JsValue.Internal.literal $(quote (← decodeCharacterReferences text)))
        | .interp value =>
          Lean.Elab.liftMacroM (Lean.Vir.Js.liftConstruction (← value.view).term)
      named := named.push { ref := attr, nameRef := nameStx, name, value }
    | .bool nameStx =>
      let name ← nameStx.view
      if name == "@props" then
        throwErrorAt attr "`@props` expects an interpolated native props object `@props=\{value}`"
      -- As in React JSX, an attribute without a value is `true`.
      let value ← withRef nameStx `(← Lean.Vir.JsValue.ofBool true)
      named := named.push { ref := attr, nameRef := nameStx, name, value, isFlag := true }
    | .interp true _ =>
      throwErrorAt attr "JSX object spread is not implemented; use @props=\{value} to pass exact native props"
    | .interp false _ =>
      throwErrorAt attr "JSX attributes must be named; use @props=\{value} to pass exact native props"
  let mut names : Array String := #[]
  for attr in named do
    if names.contains attr.name then throwErrorAt attr.ref "duplicate JSX prop `{attr.name}`"
    names := names.push attr.name
    if attr.name == "__proto__" then
      throwErrorAt attr.ref "JSX attributes do not support `__proto__`; use explicit property operations for prototype semantics"
  return .named named

/-- React takes `key` out of the props, and children between the tags replace the
`children` property, however the props were given. -/
private meta def checkComponent (type : Name) (table : Array Lean.Vir.Js.PropertyInfo)
    (tag : TagName) (hasChildren : Bool) : Lean.Elab.Term.TermElabM Unit := do
  if table.any (·.name == "key") then
    throwErrorAt tag "React keeps `key` for itself, so a component never sees it. \
      Give the property of `{.ofConstName type}` another name"
  if hasChildren then
    let some info := table.find? (·.name == "children") |
      throwErrorAt tag "`{.ofConstName type}` has no `children` property"
    let children ← Lean.Meta.whnfR (← Lean.Vir.Js.withoutAbsence info.type).1
    unless #[``Lean.Vir.React.Node, ``Lean.Vir.Js.Any].any children.isConstOf do
      throwErrorAt tag "children between tags are a `Node`, but `children` of `{.ofConstName type}` \
        has type `{info.type}`"

/-- Checks attributes against a component whose props are declared with `js_object`. -/
private meta def tableAttributes (type : Name) (table : Array Lean.Vir.Js.PropertyInfo)
    (tag : TagName) (attrs : Array NamedAttr) (hasChildren : Bool) :
    Lean.Elab.Term.TermElabM (Array NamedAttr) := do
  -- Editor completion, on a name and in the space before each attribute.
  let mut start? := tag.raw.getTailPos?
  for attr in attrs do
    if let (some start, some stop) := (start?, attr.ref.getPos?) then
      if start.byteIdx + 1 < stop.byteIdx then
        Lean.Vir.Js.addGapCompletion ⟨start.byteIdx + 1⟩ ⟨stop.byteIdx - 1⟩ type
    start? := attr.ref.getTailPos?
    Lean.Vir.Js.addPropertyCompletion attr.nameRef attr.name type
  if let some start := start? then
    -- White space after the last attribute, up to `>` or `/>`.
    let source := (← getFileMap).source
    let mut stop := start
    while !stop.atEnd source && (stop.get source).isWhitespace do stop := stop.next source
    if start < stop then Lean.Vir.Js.addGapCompletion ⟨start.byteIdx + 1⟩ stop type
  checkComponent type table tag hasChildren
  let names := attrs.map (·.name)
  let mut checked := #[]
  for attr in attrs do
    let name := attr.name
    if name == "key" then
      checked := checked.push { attr with value := ← withRef attr.ref `(vir_native_key% $(attr.value)) }
      continue
    if name == "children" then throwErrorAt attr.ref "supply children between the JSX tags"
    let some info := Lean.Vir.Js.findProperty? table name |
      throwErrorAt attr.ref "`{name}` is not a property of `{.ofConstName type}`{Lean.Vir.Js.suggestProperty table name}"
    let value ← if attr.isFlag && (← Lean.Meta.whnfR info.type).isConstOf ``Bool then `(true)
      else pure attr.value
    checked := checked.push { attr with value, declared? := some info }
  Lean.Vir.Js.checkMissing type table (if hasChildren then names.push "children" else names)
  return checked

private meta def propsTable? (component : Ident) :
    Lean.Elab.Term.TermElabM (Option (Name × Array Lean.Vir.Js.PropertyInfo)) := do
  let value ← Lean.Elab.Term.elabTerm component none
  let type ← Lean.Meta.whnf (← Lean.Meta.inferType value)
  unless type.isAppOfArity ``Lean.Vir.Js.Function1 2 do return none
  Lean.Vir.Js.objectTable? (type.getArg! 0)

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
        (← withRef text.getSyntax `(Lean.Vir.React.Node.text (Lean.Vir.JsValue.Internal.literal $(quote value))))
    | .interp false value =>
      actions := actions.push (← withRef value `(vir_native_child% $((← value.view).term)))
    | .interp true value =>
      throwErrorAt value "JSX child spread has been removed; insert a native array of supported React child values with \{children}"
    | .element element =>
      let content : Content := ⟨mkNode Lean.Html.Syntax.contentKind #[element]⟩
      actions := actions.push (← withRef element `(term| jsx%{$content:content}))
  return actions

private meta def transformElement (elem : ElementView) (attrs : AttrsView)
    (children : Array Term) (sealProps : Bool) : Lean.Elab.Term.TermElabM Term := do
  let tag ← elem.startTag.name.view
  let propsId := mkIdent (← MonadQuotation.addMacroScope `props)
  let childrenId := mkIdent (← MonadQuotation.addMacroScope `children)
  let mut writes : Array (TSyntax `doElem) := #[]
  match attrs with
  | .exact value =>
    writes := writes.push <| ← `(doElem| let $propsId := $value)
  | .named attrs =>
    let mut values := #[]
    for attr in attrs do
      let value := mkIdent (← MonadQuotation.addMacroScope (.mkSimple s!"attr{values.size}"))
      writes := writes.push <| ← withRef attr.ref do match attr.declared? with
        | some info =>
          let type ← Lean.Elab.Term.exprToSyntax info.type
          if info.optional then `(doElem| let $value ← vir_js_optional% $(attr.value) $type)
          else `(doElem| let $value ← Lean.Vir.Js.Property.Internal.write ($(attr.value) : $type))
        | none => `(doElem| let $value ← vir_js_optional% $(attr.value) _)
      values := values.push value
    -- One host call batches construction, but changes failure ordering:
    -- all attribute effects run before any field is defined. If definition
    -- fails, later attribute effects have already run; children have not.
    writes := writes.push <| ← `(doElem|
      let $propsId ← $(← Lean.Vir.Js.createObjectTerm (attrs.map (·.name)) values):term)
  let childValues ← children.mapM fun action => `(← ($action))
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
        (← Lean.Vir.React.ElementType.tag (Lean.Vir.JsValue.Internal.literal $(quote tag)))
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
  let children ← childActions elem
  let (attrs, sealProps) ← match attrs with
    | .named named =>
      if isComponent then
        if let some (type, table) ← propsTable? (← componentIdent elem.startTag.name) then
          pure (.named (← tableAttributes type table elem.startTag.name named !children.isEmpty), true)
        else pure (attrs, false)
      else
        let named ← named.mapM fun attr => do
          unless attr.name == "style" do return attr
          return { attr with value := ← withRef attr.ref `(vir_native_style% $(attr.value)) }
        pure (.named named, false)
    | .exact _ =>
      if isComponent then
        if let some (type, table) ← propsTable? (← componentIdent elem.startTag.name) then
          checkComponent type table elem.startTag.name !children.isEmpty
      pure (attrs, false)
  Lean.Elab.Term.elabTerm (← transformElement elem attrs children sealProps) none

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
