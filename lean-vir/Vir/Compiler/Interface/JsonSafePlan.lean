/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Vir.Compiler.Interface.Classify.Core
import Vir.Compiler.Interface.Classify.Reduce
import Vir.Compiler.Interface.Classify.Basic
public import Lean
public section
open Lean Elab
namespace Vir.Interface.Internal.JsonSafePlan

/-- A constructor whose wire fields correspond to its arguments. -/
structure Constructor where
  name : Name
  params : Nat
  fields : Array (String × Name)

/-- The native codecs share the same closed helper graph. Child references
are helper names, including back edges to recursive owners. -/
inductive Shape where
  | scalar (model : InterfaceType)
  | array (element : Name)
  | list (element : Name)
  | simpleEnum (name : Name) (constructors : Array Name)
  | record (ctor : Constructor)
  | checked (check : FieldCheck)
  | variant (name : Name) (constructors : Array Constructor)
  | adapter (encode decode wire : Name)

structure Helper where
  type : Expr
  name : Name
  body : Shape

structure Plan where
  type : Expr
  root : Name
  helpers : Array Helper

-- Declarations and calls from outside the mutual block must resolve independently
-- of the namespace where the generator runs.
def rootedIdent (name : Name) : Ident :=
  mkIdent (`_root_ ++ name)

-- Inside the mutual block Lean binds each helper by its short name.
def localRef (name : Name) : Ident :=
  mkIdent (Name.mkSimple name.getString!)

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
    throwError "JSON-safe codec requires a closed helper type; unresolved constructor-field dependency"

-- Recursive owners need names before their bodies are complete. Pending entries
-- never reach emission: prepare finalizes the entire graph first.
private structure PendingHelper where
  source : PreparedType
  name : Name
  body : Option Shape := none

inductive Direction where
  | write
  | read

private structure State where
  helperPrefix : Name
  direction : Direction
  entries : Array PendingHelper := #[]
private abbrev BuildM := StateT State TermElabM

private def checkWireKeys (constructor : Name) (keys : Array String) : CoreM Unit := do
  let mut seen : Std.HashSet String := {}
  for key in keys do
    if seen.contains key then
      throwError "JSON-safe constructor {constructor} has duplicate wire field `{key}`"
    seen := seen.insert key

/-- Resolve logical fields and instantiated types together, before planning any
child helper. Checked scalars handle their own proof fields. -/
private def prepareConstructor (source : PreparedType) (name : Name)
    (models : Array InterfaceType) : BuildM (Array PreparedType) := do
  let type ← reduceTypeAliases source.type
  let fields ← match instantiateConstructorFields (← getEnv) type name with
    | .ok fields => pure fields
    | .error error => throwError error.toMessageData
  if fields.size != models.size then throwError "constructor field/model mismatch: {name}"
  (fields.zip models).mapM fun (field, model) => prepareType field.type model

private def prepareElement (source : PreparedType) (element : InterfaceType) : BuildM PreparedType := do
  let type ← reduceTypeAliases source.type
  let some actual := type.getAppArgs[0]? | throwError "missing collection element type"
  prepareType actual element

mutual
private partial def plan (source : PreparedType) (owners : Array Nat) : BuildM Name := do
  let model := source.model
  if let .recursiveRef _ _ depth := model then
    if depth >= owners.size then throwError "unbound codec recursive owner"
    let some owner := owners[owners.size - depth - 1]? | throwError "unbound codec recursive owner"
    let some entry := (← get).entries[owner]? | throwError "missing codec owner"
    return entry.name
  let state ← get
  if let some entry := state.entries.find? (fun entry =>
      (⟨entry.source.type⟩ : ExprStructEq) == ⟨source.type⟩ && entry.source.model == model) then
    return entry.name
  let index := state.entries.size
  let stem := match state.direction with
    | .write => "write"
    | .read => "read"
  let name := state.helperPrefix ++ Name.mkSimple s!"{stem}{index}"
  modify fun state => { state with entries := state.entries.push {source, name} }
  let nextOwners := match model with
    | .customInductive .. | .structure .. => owners.push index
    | _ => owners
  let body ← bodyFor source nextOwners
  modify fun state => { state with entries := state.entries.modify index (fun entry => {entry with body := some body}) }
  return name

private partial def constructor (source : PreparedType) (owners : Array Nat) (name : Name)
    (keys : Array String) (models : Array InterfaceType) : BuildM Constructor := do
  checkWireKeys name keys
  let .ctorInfo ctor ← getConstInfo name | throwError "missing constructor {name}"
  let fields ← prepareConstructor source name models
  let children ← fields.mapM fun field => plan field owners
  return ⟨name, ctor.numParams, keys.zip children⟩

private partial def bodyFor (source : PreparedType) (owners : Array Nat) : BuildM Shape := do
  match source.model with
  | .unit | .nat | .int | .uint64 | .string | .bool | .json
  | .uint8 | .uint16 | .uint32 | .byteArray => return .scalar source.model
  | .array element =>
      let type ← reduceTypeAliases source.type
      let some actualElement := type.getAppArgs[0]? | throwError "missing array type"
      return .array (← plan (← prepareType actualElement element) owners)
  | .simpleEnum name constructors => return .simpleEnum name constructors
  | .structure _ _ descriptor =>
      if descriptor.fields.any (·.isSubobject) then
        throwError "inherited record fields are not yet supported by this codec"
      if let some check := descriptor.fields[0]?.bind (·.check?) then
        return .checked check
      let ctor ← constructor source owners descriptor.constructorName
        (descriptor.fields.map (·.name)) (descriptor.fields.map (·.type))
      return .record ctor
  | .libraryAdapter _ _ descriptor =>
      let signature ← Meta.whnf (← getConstInfo descriptor.encode).type
      let .forallE _ _ actualWire _ := signature | throwError "unexpected adapter encoder"
      let fn ← plan (← prepareType actualWire descriptor.wire) #[]
      return .adapter descriptor.encode descriptor.decode fn
  | .customInductive name _ constructors =>
      if let some element := linkedListElement? name constructors then
        return .list (← plan (← prepareElement source element) owners)
      let ctors ← constructors.mapM fun ctor =>
        constructor source owners ctor.constructorName (ctor.fields.map (·.name)) (ctor.fields.map (·.type))
      return .variant name ctors
  | _ =>
      let role := match (← get).direction with
        | .write => "writer"
        | .read => "reader"
      throwError "unsupported JSON-safe {role} domain: {source.model.label}"
end

/-- Finish classification, dependencies and recursive back edges before
elaborating any declarations. -/
def prepare (name : Name) (type : Expr) (direction : Direction) : TermElabM Plan := do
  let model ← match ← interfaceType type with
    | .ok model => pure model
    | .error error => throwError error.toMessageData
  let source ← prepareType type model
  let (root, state) ← (plan source #[]).run { helperPrefix := name ++ `_codec, direction }
  let helpers ← state.entries.mapM fun entry => do
    let some body := entry.body | throwError "incomplete codec helper: {entry.name}"
    pure { type := entry.source.type, name := entry.name, body : Helper }
  return { type := source.type, root, helpers }

end Vir.Interface.Internal.JsonSafePlan
