/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Vir.Package.JsonSafeReader
public import Lean
import Vir.Compiler.Interface.JsonSafePlan

public section
open Lean Elab
open Lean.Parser.Term (matchAlt matchAltExpr)
namespace Vir.Interface.JsonSafeReader
open Vir.Interface.Internal Vir.Interface.Internal.JsonSafePlan

private def scalar (model : InterfaceType) : TermElabM Term := do
  match model with
  | .unit => `(Vir.JsonSafeReader.unit)
  | .nat => `(Vir.JsonSafeReader.nat)
  | .int => `(Vir.JsonSafeReader.int)
  | .string => `(Vir.JsonSafeReader.string)
  | .bool => `(Vir.JsonSafeReader.bool)
  | .uint8 => `(Vir.JsonSafeReader.uint8)
  | .uint16 => `(Vir.JsonSafeReader.uint16)
  | .uint32 => `(Vir.JsonSafeReader.uint32)
  | .uint64 => `(Vir.JsonSafeReader.uint64)
  | .byteArray => `(Vir.JsonSafeReader.bytes)
  | .json => `(Except.ok)
  | _ => throwError "unexpected JSON-safe scalar: {model.label}"

-- Apply the original constructor, including implicit arguments. Computed
-- fields (notably Name hashes) are initialized by Lean itself.
private def construct (ctor : JsonSafePlan.Constructor) (tagged : Bool) : TermElabM Term := do
  let params ← (Array.replicate ctor.params ()).mapM fun _ => `(_)
  let args := (Array.range ctor.fields.size).map fun i => mkIdent (Name.mkSimple s!"arg{i}")
  let mut body ← `(Except.ok (@$(mkCIdent ctor.name) $params* $args*))
  let json := mkIdent `object
  let payload := if tagged then constructorPayload ctor.fields else .none
  for ((key, fn), arg) in (ctor.fields.zip args).reverse do
    let key := match payload with
      | .value _ => "value"
      | _ => key
    body ← `(Vir.JsonSafeReader.field $(quote key) $(localRef fn) $json >>= fun $arg => $body)
  let read ← `(fun $json => $body)
  let keys := ctor.fields.map Prod.fst
  if !tagged then return ← `(Vir.JsonSafeReader.exactFields $(quote keys) $read)
  match payload with
  | .none => `(Vir.JsonSafeReader.exactFields #["kind"] $read)
  | .value _ => `(Vir.JsonSafeReader.exactFields #["kind", "value"] $read)
  | .fields _ =>
      `(Vir.JsonSafeReader.exactFields #["kind", "fields"] <|
        Vir.JsonSafeReader.field "fields" <|
          Vir.JsonSafeReader.object (Vir.JsonSafeReader.exactFields $(quote keys) $read))

private def bodyFor (shape : Shape) (value : Term) : TermElabM Term := do
  match shape with
  | .scalar model => `($(← scalar model) $value)
  | .array fn => `(Vir.JsonSafeReader.array $(localRef fn) $value)
  | .list fn => `(Vir.JsonSafeReader.list $(localRef fn) $value)
  | .checked .unicodeScalar => `(Vir.JsonSafeReader.char $value)
  | .checked (.natLt bound) => `(Vir.JsonSafeReader.fin $(quote bound) $value)
  | .record ctor => `(Vir.JsonSafeReader.object $(← construct ctor false) $value)
  | .adapter _ decode fn =>
      `($(localRef fn) $value >>= fun wire => Vir.JsonSafeReader.lift (@$(mkCIdent decode) wire))
  | .simpleEnum name constructors =>
      let alts ← constructors.mapM fun ctor =>
        `(Parser.Term.matchAltExpr| | $(quote (constructorLabel name ctor)) => Except.ok $(mkCIdent ctor))
      `(Vir.JsonSafeReader.string $value >>= fun tag =>
          match tag with
          $alts:matchAlt*
          | _ => Vir.JsonSafeReader.fail ("unknown enum label " ++ tag))
  | .variant name constructors =>
      let alts ← constructors.mapM fun ctor => do
        let label := constructorLabel name ctor.name
        let read ← construct ctor true
        `(Parser.Term.matchAltExpr| | $(quote label) => some $read)
      `(Vir.JsonSafeReader.variant (fun tag =>
          match tag with
          $alts:matchAlt*
          | _ => none) $value)

/-- Generate a native `Lean.Json → Except String α` reader for the same closed
type and wire representation as `JsonSafeWriter.generate`. -/
def generate (name : Name) (type : Expr) : TermElabM Unit := do
  if (← getEnv).contains name then throwError "reader declaration already exists: {name}"
  let plan ← prepare name type .read
  let mut views := #[]
  for entry in plan.helpers do
    let helper := rootedIdent entry.name
    let type ← Term.exprToSyntax entry.type
    let body ← bodyFor entry.body ⟨mkIdent `value⟩
    let definition ← `(Parser.Command.definition|
      def $helper ($(mkIdent `value) : Lean.Json) : Except Vir.JsonSafeReader.Failure $type := $body)
    views := views.push (Command.mkDefViewOfDef
      { visibility := .private, recKind := .partial } definition)
  Term.elabMutualDef #[] { header := "" } views
  let root := rootedIdent name
  let type ← Term.exprToSyntax plan.type
  let definition ← `(Parser.Command.definition|
    def $root (value : Lean.Json) : Except String $type :=
      Vir.JsonSafeReader.run $(rootedIdent plan.root) value)
  Term.elabMutualDef #[] { header := "" } #[Command.mkDefViewOfDef { visibility := .public } definition]

end Vir.Interface.JsonSafeReader
