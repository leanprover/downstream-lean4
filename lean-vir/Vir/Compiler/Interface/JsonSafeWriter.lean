/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Vir.Compiler.Interface.Classify.Core
import Vir.Compiler.Interface.Classify.Reduce
import Vir.Compiler.Interface.Classify.Basic
public import Vir.Package.JsonSafeWriter
public import Lean
public section
open Lean Elab Vir.Interface
open Lean.Parser.Term (matchAlt matchAltExpr)
namespace Vir.Interface.JsonSafeWriter

/-- Compiler-private preparation contract. The model and its instantiated Lean
expression travel together; only closed expressions can enter a helper plan.
Closed aliases retain the classifier's identity. No Expr enters the manifest. -/
private structure PreparedType where
  type : Expr
  model : InterfaceType
  closed : (type.hasLooseBVars || type.hasFVar || type.hasMVar) = false

private def prepareType (type : Expr) (model : InterfaceType) : CoreM PreparedType := do
  let type ← reduceConstructorFieldType type
  if closed : (type.hasLooseBVars || type.hasFVar || type.hasMVar) = false then
    return { type, model, closed }
  else
    throwError "JSON-safe writer requires a closed helper type; unresolved constructor-field dependency"

-- Recursive owners need names before their bodies are complete. Pending entries
-- never reach emission: prepare finalizes the entire graph first.
private structure PendingHelper where
  source : PreparedType
  name : Name
  body : Option Term := none
private inductive Output where
  | text
  | json
private structure State where
  helperPrefix : Name
  output : Output
  entries : Array PendingHelper := #[]
private abbrev BuildM := StateT State TermElabM

private structure PreparedHelper where
  source : PreparedType
  name : Name
  body : Term
private structure PreparedWriter where
  source : PreparedType
  root : Name
  helpers : Array PreparedHelper

private def append (out : Term) (text : String) : BuildM Term :=
  `(String.append $out $(quote text))

private def emitAs (text json : BuildM Term) : BuildM Term := do
  match (← get).output with
  | .text => text
  | .json => json

-- Lean binds mutual helpers by short name, including for private targets.
private def localRef (name : Name) : Ident :=
  mkIdent (Name.mkSimple name.getString!)

private def invoke (name : Name) (value out : Term) : BuildM Term :=
  emitAs (`($(localRef name) $value $out)) (`($(localRef name) $value))

private def checkWireKeys (constructor : Name) (keys : Array String) : CoreM Unit := do
  let mut seen : Std.HashSet String := {}
  for key in keys do
    if seen.contains key then
      throwError "JSON-safe constructor {constructor} has duplicate wire field `{key}`"
    seen := seen.insert key

-- Both outputs use the same keys, payload shape, and child helpers.
private inductive Piece where
  | string (text : String)
  | child (name : Name) (value : Term)
  | object (fields : Array (String × Piece))

private partial def renderPiece (piece : Piece) (out : Term) : BuildM Term := do
  match piece with
  | .string text => emitAs (append out (Json.renderString text)) (`(Lean.Json.str $(quote text)))
  | .child name value => invoke name value out
  | .object fields => emitAs (do
      let mut result ← append out "{"
      for h : index in [:fields.size] do
        let (key, field) := fields[index]
        let fieldPrefix := (if index == 0 then "" else ",") ++ Json.renderString key ++ ":"
        result ← renderPiece field (← append result fieldPrefix)
      append result "}") (do
      let entries ← fields.mapM fun (key, field) => do
        let term ← renderPiece field out
        `(($(quote key), $term))
      `(Lean.Json.mkObj [$entries,*]))

private def fieldVar (index : Nat) : Term := ⟨mkIdent (.str .anonymous s!"field{index}")⟩

private def pattern (name : Name) (count : Nat) : BuildM Term := do
  let .ctorInfo ctor ← getConstInfo name | throwError "missing constructor {name}"
  let params ← (Array.replicate ctor.numParams ()).mapM fun _ => `(_)
  let fields := (Array.range count).map fieldVar
  `(@$(mkCIdent name) $params* $fields*)

/-- Resolve logical fields and instantiated types together, before planning any
child helper. Keep all source binders in the pattern, including erased proofs. -/
private def prepareConstructor (source : PreparedType) (name : Name)
    (models : Array InterfaceType) : BuildM (Array PreparedType × Term) := do
  let type ← reduceTypeAliases source.type
  let fields ← match instantiateConstructorFields (← getEnv) type name with
    | .ok fields => pure fields
    | .error error => throwError error.toMessageData
  if fields.size < models.size then throwError "writer constructor field/model mismatch: {name}"
  let prepared ← (fields.zip models).mapM fun (field, model) => prepareType field.type model
  return (prepared, ← pattern name fields.size)

private def preparedField (fields : Array PreparedType) (index : Nat) : BuildM PreparedType := do
  let some field := fields[index]? | throwError "missing prepared writer field {index}"
  return field

mutual
private partial def plan (source : PreparedType) (owners : Array Nat) : BuildM Name := do
  let model := source.model
  if let .recursiveRef _ _ depth := model then
    if depth >= owners.size then throwError "unbound writer recursive owner"
    let some owner := owners[owners.size - depth - 1]? | throwError "unbound writer recursive owner"
    let some entry := (← get).entries[owner]? | throwError "missing writer owner"
    return entry.name
  let state ← get
  if let some entry := state.entries.find? (fun entry =>
      (⟨entry.source.type⟩ : ExprStructEq) == ⟨source.type⟩ && entry.source.model == model) then
    return entry.name
  let index := state.entries.size
  let name := state.helperPrefix ++ Name.mkSimple s!"write{index}"
  modify fun state => { state with entries := state.entries.push {source, name} }
  let nextOwners := match model with
    | .customInductive .. | .structure .. => owners.push index
    | _ => owners
  let body ← bodyFor source nextOwners ⟨mkIdent `value⟩ ⟨mkIdent `out⟩
  modify fun state => { state with entries := state.entries.modify index (fun entry => {entry with body := some body}) }
  return name

private partial def bodyFor (source : PreparedType) (owners : Array Nat)
    (value out : Term) : BuildM Term := do
  match source.model with
  | .unit => emitAs (append out "null") (`(Lean.Json.null))
  | .nat => emitAs (`(Vir.JsonSafeWriter.nat $value $out)) (`(Lean.Json.str (Nat.repr $value)))
  | .int => emitAs (`(Vir.JsonSafeWriter.int $value $out)) (`(Lean.Json.str (Int.repr $value)))
  | .uint64 =>
      emitAs (`(Vir.JsonSafeWriter.nat ($value).toNat $out)) (`(Lean.Json.str (Nat.repr ($value).toNat)))
  | .string => emitAs (`(String.append $out (Lean.Json.renderString $value))) (`(Lean.Json.str $value))
  | .bool => emitAs (`(String.append $out (if $value then "true" else "false"))) (`(Lean.Json.bool $value))
  | .json => emitAs (`(String.append $out (Lean.Json.compress $value))) (pure value)
  | .uint8 | .uint16 | .uint32 =>
      emitAs (`(Vir.JsonSafeWriter.unsigned ($value).toNat $out))
        (`(Lean.Json.num (Lean.JsonNumber.fromNat ($value).toNat)))
  | .byteArray => emitAs (`(Vir.JsonSafeWriter.bytes $value $out)) (`(Vir.JsonSafeWriter.jsonBytes $value))
  | .array element =>
      let type ← reduceTypeAliases source.type
      let some actualElement := type.getAppArgs[0]? | throwError "missing array type"
      let fn ← plan (← prepareType actualElement element) owners
      emitAs (`(Vir.JsonSafeWriter.array $(localRef fn) $value $out))
        (`(Lean.Json.arr (($value).map $(localRef fn))))
  | .simpleEnum name constructors =>
      let alternatives ← constructors.mapM fun ctor => do
        let output ← renderPiece (.string (constructorLabel name ctor)) out
        `(Parser.Term.matchAltExpr| | $(mkCIdent ctor) => $output)
      `(match ($value) with $alternatives:matchAlt*)
  | .structure _ _ descriptor =>
      if descriptor.fields.any (·.isSubobject) then
        throwError "inherited record fields are not yet supported by this writer"
      checkWireKeys descriptor.constructorName (descriptor.fields.map (·.name))
      let (fields, pat) ← prepareConstructor source descriptor.constructorName
        (descriptor.fields.map (·.type))
      let mut parts := #[]
      for h : index in [:descriptor.fields.size] do
        let field := descriptor.fields[index]
        -- Classification preserves constructor order; only the trailing
        -- Char/Fin proof field is omitted from supported record descriptors.
        let fn ← plan (← preparedField fields index) owners
        parts := parts.push (field.name, Piece.child fn (fieldVar index))
      let output ← renderPiece (.object parts) out
      `(match ($value) with | $pat => $output)
  | .libraryAdapter _ _ descriptor =>
      let signature ← Meta.whnf (← getConstInfo descriptor.encode).type
      let .forallE _ _ actualWire _ := signature | throwError "unexpected adapter encoder"
      let fn ← plan (← prepareType actualWire descriptor.wire) #[]
      invoke fn (← `(@$(mkCIdent descriptor.encode) $value)) out
  | .customInductive name _ constructors =>
      if let some element := linkedListElement? name constructors then
        let (fields, _) ← prepareConstructor source `List.cons #[element]
        let fn ← plan (← preparedField fields 0) owners
        return ← emitAs (`(Vir.JsonSafeWriter.list $(localRef fn) $value $out))
          (`(Vir.JsonSafeWriter.jsonList $(localRef fn) $value))
      let mut alternatives := #[]
      for h : index in [:constructors.size] do
        let ctor := constructors[index]
        let kind := constructorLabel name ctor.constructorName
        let payload := constructorPayload ctor.fields
        let (fields, pat) ← prepareConstructor source ctor.constructorName
          (ctor.fields.map (·.type))
        let mut parts := #[("kind", Piece.string kind)]
        if let .value _ := payload then
          let fn ← plan (← preparedField fields 0) owners
          parts := parts.push ("value", .child fn (fieldVar 0))
        else if let .fields payloadFields := payload then
          checkWireKeys ctor.constructorName (payloadFields.map (·.name))
          let mut payload := #[]
          for h : fieldIndex in [:payloadFields.size] do
            let field := payloadFields[fieldIndex]
            let fn ← plan (← preparedField fields fieldIndex) owners
            payload := payload.push (field.name, Piece.child fn (fieldVar fieldIndex))
          parts := parts.push ("fields", .object payload)
        let output ← renderPiece (.object parts) out
        alternatives := alternatives.push (← `(Parser.Term.matchAltExpr| | $pat => $output))
      `(match ($value) with $alternatives:matchAlt*)
  | _ => throwError "unsupported JSON-safe writer domain: {source.model.label}"
end

/-- No declarations are added until every helper is closed, supported and has a
complete body. Adapter signatures and numeric choices are resolved here too;
emission only elaborates this prepared result. Native classification alone does
not promise writer capability. -/
private def prepare (name : Name) (type : Expr) (output : Output) : TermElabM PreparedWriter := do
  let model ← match ← interfaceType type with
    | .ok model => pure model
    | .error error => throwError error.toMessageData
  let source ← prepareType type model
  let (root, state) ← (plan source #[]).run { helperPrefix := name ++ `_codec, output }
  let helpers ← state.entries.mapM fun entry => do
    let some body := entry.body | throwError "incomplete writer helper: {entry.name}"
    pure { source := entry.source, name := entry.name, body : PreparedHelper }
  return { source, root, helpers }

private def emit (name : Name) (writer : PreparedWriter) (output : Output)
    (visibility : Visibility) : TermElabM Unit := do
  let mut views := #[]
  for entry in writer.helpers do
    let helper := mkIdent <| `_root_ ++ entry.name
    let type ← Term.exprToSyntax entry.source.type
    let definition ← match output with
      | .text => `(Parser.Command.definition|
          def $helper ($(mkIdent `value) : $type) ($(mkIdent `out) : String) : String := $(entry.body))
      | .json => `(Parser.Command.definition|
          def $helper ($(mkIdent `value) : $type) : Lean.Json := $(entry.body))
    views := views.push (Command.mkDefViewOfDef
      { visibility := .private, recKind := .partial } definition)
  Term.elabMutualDef #[] { header := "" } views
  let root := mkIdent <| `_root_ ++ name
  let type ← Term.exprToSyntax writer.source.type
  let definition ← match output with
    | .text => `(Parser.Command.definition|
        def $root ($(mkIdent `value) : $type) : String := $(mkIdent writer.root) $(mkIdent `value) "")
    | .json => `(Parser.Command.definition|
        def $root ($(mkIdent `value) : $type) : Lean.Json := $(mkIdent writer.root) $(mkIdent `value))
  Term.elabMutualDef #[] { header := "" }
    #[Command.mkDefViewOfDef { visibility } definition]

private def generateWriter (name : Name) (type : Expr) (output : Output)
    (visibility := Visibility.public) : TermElabM Unit := do
  if (← getEnv).contains name then throwError "writer declaration already exists: {name}"
  emit name (← prepare name type output) output visibility

/-- Generate a typed JSON-safe String writer. Call from `run_elab` with a fully
qualified name and closed source type. Unsupported domains fail preparation. -/
def generate (name : Name) (type : Expr) : TermElabM Unit :=
  generateWriter name type .text

/-- Generate a structured JSON-safe writer with the same representation as
`generate`. The resulting `Lean.Json` can be returned directly by a server RPC. -/
def generateJson (name : Name) (type : Expr) : TermElabM Unit :=
  generateWriter name type .json

/-- Generate the private implementation of a derived `Vir.ToJsonSafe`. -/
def generateInstance (name : Name) (type : Expr) : TermElabM Unit :=
  generateWriter name type .json .private

end Vir.Interface.JsonSafeWriter
