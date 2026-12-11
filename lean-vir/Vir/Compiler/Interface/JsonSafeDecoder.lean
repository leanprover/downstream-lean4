/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Vir.Compiler.Interface.Classify.Core
import Vir.Compiler.Interface.Classify.Reduce
public import Vir.Host
public import Lean

public section
open Lean Elab
namespace Vir.Interface.JsonSafeDecoder

private def generateDecoder (name : Name) (type : Expr) (visibility : Visibility) :
    TermElabM Unit := do
  if (← getEnv).contains name then throwError "decoder declaration already exists: {name}"
  let type ← reduceConstructorFieldType type
  if type.hasLooseBVars || type.hasFVar || type.hasMVar then
    throwError "JSON-safe decoder requires a closed target type"
  unless ← Meta.isDefEq (← Meta.inferType type) (.sort (.succ .zero)) do
    throwError "JSON-safe decoder requires a Type-0 target"
  let model ← match ← interfaceType type with
    | .ok model => pure model
    | .error error => throwError error.toMessageData
  if let some unsupported := model.unsupportedJsonSafeDecoderType? then
    throwError "unsupported JSON-safe decoder domain: {unsupported.label}"
  let typeSyntax ← Term.exprToSyntax type
  let declaration ← `(command|
    @[vir_js_explicit_conversion "js.jsonSafeV1.decode"]
    opaque $(mkIdent <| `_root_ ++ name)
      (value : @& $(mkIdent `_root_.Lean.Vir.Js.Any)) :
      $(mkIdent `_root_.Lean.Vir.RuntimeM) (Except String $typeSyntax))
  let modifiers ← elabModifiers ⟨declaration.raw[0]⟩
  let modifiers := { modifiers with visibility }
  let view ← liftCommandElabM (Command.mkDefViewOfOpaque modifiers declaration.raw[1])
  Term.elabMutualDef #[] { header := "" } #[view]

/-- Generate a named decoder for a closed type. Install it as a
`Js.FromJsonSafe` instance to use `Js.decode?`. The input is an already parsed
native JS value. Its type is materialized by the current runtime's codec. -/
def generate (name : Name) (type : Expr) : TermElabM Unit :=
  generateDecoder name type .public

/-- Generate the private host conversion used by a derived JS decoder. -/
def generateInstance (name : Name) (type : Expr) : TermElabM Unit :=
  generateDecoder name type .private

end Vir.Interface.JsonSafeDecoder
