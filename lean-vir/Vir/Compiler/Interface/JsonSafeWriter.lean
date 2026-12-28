/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import Vir.Compiler.Interface.JsonSafePlan
public import Vir.Package.JsonSafeWriter
public import Lean
public import Vir.Compiler.Interface.Classify.Core
public section
open Lean Elab Vir.Interface
open Lean.Parser.Term (matchAlt matchAltExpr)
namespace Vir.Interface.JsonSafeWriter

open Vir.Interface.Internal Vir.Interface.Internal.JsonSafePlan

private inductive Output where
  | text
  | json
private abbrev BuildM := ReaderT Output TermElabM

private def append (out : Term) (text : String) : BuildM Term :=
  `(String.append $out $(quote text))

private def emitAs (text json : BuildM Term) : BuildM Term := do
  match ← read with
  | .text => text
  | .json => json

private def invoke (name : Name) (value out : Term) : BuildM Term :=
  emitAs (`($(localRef name) $value $out)) (`($(localRef name) $value))

private def scalar (model : InterfaceType) (value out : Term) : BuildM Term := do
  match model with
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
  | _ => throwError "unexpected JSON-safe scalar: {model.label}"

-- Both outputs use the same keys, payload shape, and child helpers.
private inductive Piece where
  | string (text : String)
  | scalar (model : InterfaceType) (value : Term)
  | child (name : Name) (value : Term)
  | object (fields : Array (String × Piece))

private partial def renderPiece (piece : Piece) (out : Term) : BuildM Term := do
  match piece with
  | .string text => emitAs (append out (Json.renderString text)) (`(Lean.Json.str $(quote text)))
  | .scalar model value => scalar model value out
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

private def pattern (ctor : JsonSafePlan.Constructor) : BuildM Term := do
  let params ← (Array.replicate ctor.params ()).mapM fun _ => `(_)
  let fields := (Array.range ctor.fields.size).map fieldVar
  `(@$(mkCIdent ctor.name) $params* $fields*)

private def pieces (ctor : JsonSafePlan.Constructor) : Array (String × Piece) :=
  ctor.fields.mapIdx fun i (key, fn) => (key, .child fn (fieldVar i))

private def bodyFor (shape : Shape) (value out : Term) : BuildM Term := do
  match shape with
  | .scalar model => scalar model value out
  | .array fn =>
      emitAs (`(Vir.JsonSafeWriter.array $(localRef fn) $value $out))
        (`(Lean.Json.arr (($value).map $(localRef fn))))
  | .simpleEnum name constructors =>
      let alternatives ← constructors.mapM fun ctor => do
        let output ← renderPiece (.string (constructorLabel name ctor)) out
        `(Parser.Term.matchAltExpr| | $(mkCIdent ctor) => $output)
      `(match ($value) with $alternatives:matchAlt*)
  | .list fn =>
      emitAs (`(Vir.JsonSafeWriter.list $(localRef fn) $value $out))
        (`(Vir.JsonSafeWriter.jsonList $(localRef fn) $value))
  | .checked check =>
      let model := match check with
        | .unicodeScalar => InterfaceType.uint32
        | .natLt _ => InterfaceType.nat
      renderPiece (.object #[("val", .scalar model (← `(($value).val)))]) out
  | .record ctor =>
      let pat ← pattern ctor
      let output ← renderPiece (.object (pieces ctor)) out
      `(match ($value) with | $pat => $output)
  | .adapter encode _ fn =>
      invoke fn (← `(@$(mkCIdent encode) $value)) out
  | .variant name constructors =>
      let alternatives ← constructors.mapM fun ctor => do
        let pat ← pattern ctor
        let kind := constructorLabel name ctor.name
        let tag := #[("kind", Piece.string kind)]
        let parts := match constructorPayload (pieces ctor) with
          | .none => tag
          | .value (_, child) => tag.push ("value", child)
          | .fields fields => tag.push ("fields", .object fields)
        let output ← renderPiece (.object parts) out
        `(Parser.Term.matchAltExpr| | $pat => $output)
      `(match ($value) with $alternatives:matchAlt*)

private def emit (name : Name) (writer : Plan) (output : Output)
    (visibility : Visibility) : TermElabM Unit := do
  let mut views := #[]
  for entry in writer.helpers do
    let helper := rootedIdent entry.name
    let type ← Term.exprToSyntax entry.type
    let body ← (bodyFor entry.body ⟨mkIdent `value⟩ ⟨mkIdent `out⟩).run output
    let definition ← match output with
      | .text => `(Parser.Command.definition|
          def $helper ($(mkIdent `value) : $type) ($(mkIdent `out) : String) : String := $body)
      | .json => `(Parser.Command.definition|
          def $helper ($(mkIdent `value) : $type) : Lean.Json := $body)
    views := views.push (Command.mkDefViewOfDef
      { visibility := .private, recKind := .partial } definition)
  Term.elabMutualDef #[] { header := "" } views
  let root := rootedIdent name
  let entryPoint := rootedIdent writer.root
  let type ← Term.exprToSyntax writer.type
  let definition ← match output with
    | .text => `(Parser.Command.definition|
        def $root ($(mkIdent `value) : $type) : String := $entryPoint $(mkIdent `value) "")
    | .json => `(Parser.Command.definition|
        def $root ($(mkIdent `value) : $type) : Lean.Json := $entryPoint $(mkIdent `value))
  Term.elabMutualDef #[] { header := "" }
    #[Command.mkDefViewOfDef { visibility } definition]

private def generateWriter (name : Name) (type : Expr) (output : Output)
    (visibility := Visibility.public) : TermElabM Unit := do
  if (← getEnv).contains name then throwError "writer declaration already exists: {name}"
  emit name (← prepare name type .write) output visibility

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
