/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Lean.Server.Rpc.Basic
public import Std.Data.TreeMap
public import Vir.Js
public import Vir.Package.JsonSafeWriter
public meta import Vir.Attributes
public meta import Vir.Compiler.Interface.JsonSafeDecoder
public meta import Vir.Compiler.Interface.JsonSafeWriter
public meta import Vir.Compiler.Interface.LibraryAdapters

public section
namespace CastTypedRpcValues
open Lean Lean.Vir

abbrev Store := Std.TreeMap Name String Name.quickCmp

private def decodeStore (entries : Array (Name × String)) : Except String Store := do
  if entries.any (fun (name, _) => name == .anonymous) then throw "anonymous key"
  return Std.TreeMap.ofArray entries Name.quickCmp

private def encodeStore (store : Store) : Array (Name × String) := store.toArray

run_meta do
  let .forallE _ wire outcome _ := (← getConstInfo ``decodeStore).type
    | throwError "expected decoder"
  Vir.Interface.registerClosedLibraryAdapter outcome.getAppArgs[1]! wire
    ``decodeStore ``encodeStore

inductive Section where
  | leaf (text : String)
  | branch (children : Array Section)

structure Document where
  title : String
  entries : Store
  precise : Int
  bytes : ByteArray
  choice : Option (Option Unit)
  sections : Array Section

run_elab Vir.Interface.JsonSafeDecoder.generate `CastTypedRpcValues.decodeDocument (mkConst ``Document)
run_elab Vir.Interface.JsonSafeDecoder.generate `CastTypedRpcValues.decodeNat (mkConst ``Nat)
run_elab Vir.Interface.JsonSafeWriter.generateJson `CastTypedRpcValues.writeDocument (mkConst ``Document)
run_elab Vir.Interface.JsonSafeWriter.generate `CastTypedRpcValues.writeDocumentText (mkConst ``Document)

instance : Js.FromJsonSafe Document where
  decode := decodeDocument

instance : Js.FromJsonSafe Nat where
  decode := decodeNat

def sample : Document := {
  title := "λ🦀"
  entries := Std.TreeMap.ofArray #[(`a.b, "chain"), (Name.str .anonymous "a.b", "dot")] Name.quickCmp
  precise := -900719925474099312345
  bytes := ⟨#[0, 255]⟩
  choice := some none
  sections := #[.branch #[.leaf "nested"], .leaf "sibling"]
}

#guard (Json.parse (writeDocumentText sample)).toOption == some (writeDocument sample)

private def observeSections (sections : Array Section) : Bool :=
  match sections with
  | #[.branch #[.leaf nested], .leaf sibling] => nested == "nested" && sibling == "sibling"
  | _ => false

private def observe (document : Document) : String :=
  if document.title == "λ🦀" && document.entries.get? `a.b == some "chain" &&
      document.entries.get? (Name.str .anonymous "a.b") == some "dot" &&
      document.precise == -900719925474099312345 && document.bytes.data == #[0, 255] &&
      document.choice == some none && observeSections document.sections then "ok" else "different"

@[vir_export] def check (reply : @& Js.Any) : RuntimeM String := do
  return match ← Js.decode? (α := Document) reply with
    | .error message => "error: " ++ message
    | .ok document => observe document

@[vir_export] def checkNat (reply : @& Js.Any) : RuntimeM Bool := do
  return (← Js.decode? (α := Nat) reply).toOption == some 900719925474099312345

@[vir_export] def onlyString (value : String) : String := value

structure Item where
  count : Nat

structure Projection where
  batch : Js.Lazy (Array Item)
  items : Array (Js.Lazy Item)
  json : Js.Lazy Json
  raw : Js.Any
  optional : Option (Js.Lazy Item)

inductive Block where
  | extension (data : Json) (children : Array Block)

run_elab Vir.Interface.JsonSafeDecoder.generate `CastTypedRpcValues.decodeItem (mkConst ``Item)
run_elab
  Vir.Interface.JsonSafeDecoder.generate `CastTypedRpcValues.decodeItems
    (mkApp (mkConst ``Array [.zero]) (mkConst ``Item))
run_elab Vir.Interface.JsonSafeDecoder.generate `CastTypedRpcValues.decodeJson (mkConst ``Json)
run_elab Vir.Interface.JsonSafeDecoder.generate `CastTypedRpcValues.decodeProjection (mkConst ``Projection)
run_elab Vir.Interface.JsonSafeDecoder.generate `CastTypedRpcValues.decodeBlock (mkConst ``Block)
run_elab Vir.Interface.JsonSafeWriter.generateJson `CastTypedRpcValues.writeBlock (mkConst ``Block)
run_elab Vir.Interface.JsonSafeWriter.generate `CastTypedRpcValues.writeBlockText (mkConst ``Block)

instance : Js.FromJsonSafe Item where decode := decodeItem
instance : Js.FromJsonSafe (Array Item) where decode := decodeItems
instance : Js.FromJsonSafe Json where decode := decodeJson

def blockSample : Block := .extension
  (Json.mkObj [("__proto__", .str "λ🦀"), ("exact", .num ⟨-12345, 3⟩),
    ("array", .arr #[.null, .bool true, .bool false, .arr #[], Json.mkObj []])])
  #[.extension (.str "leaf") #[]]

#guard (Json.parse (writeBlockText blockSample)).toOption == some (writeBlock blockSample)
#guard (((writeBlock blockSample).getObjVal? "fields").toOption.bind
    (fun fields => (fields.getObjVal? "data").toOption)) ==
  some (match blockSample with | .extension data _ => data)

@[vir_export] def project (reply : @& Js.Any) : RuntimeM (Except String Projection) :=
  decodeProjection reply

@[vir_export] def readItem (item : @& Js.Lazy Item) : RuntimeM (Except String Nat) :=
  return (← item.decode?).map (·.count)

@[vir_export] def readBatch (batch : @& Js.Lazy (Array Item)) :
    RuntimeM (Except String (Array Nat)) :=
  return (← batch.decode?).map (·.map (·.count))

@[vir_export] def rawItem (item : Js.Lazy Item) : Js.Any := item.toAny

@[vir_export] def readLazyJson (value : @& Js.Lazy Json) : RuntimeM (Except String Json) :=
  value.decode?

@[vir_export] def readBlock (reply : @& Js.Any) : RuntimeM (Except String Block) :=
  decodeBlock reply

@[vir_export] def jsonIdentity (value : Json) : Json := value

@[vir_export] def blockIdentity (value : Block) : Block := value

@[vir_export] def jsonOverflow : Json := .num ⟨10 ^ 400, 0⟩

@[vir_export] def observeNumber (reply : @& Js.Any) : RuntimeM String := do
  match ← decodeJson reply with
  | .ok (.num value) => return Int.repr value.mantissa ++ "/" ++ Nat.repr value.exponent
  | .ok _ => return "not a number"
  | .error message => return "error: " ++ message

run_elab do
  let before := (← getEnv).constants.toList.length
  let name := `CastTypedRpcValues.unsupportedWriter
  for type in #[mkConst ``Js.Any, mkApp (mkConst ``Js.Lazy) (mkConst ``Item), mkConst ``Projection] do
    for generate in #[Vir.Interface.JsonSafeWriter.generate, Vir.Interface.JsonSafeWriter.generateJson] do
      let rejected ← try
        let _ ← generate name type
        pure false
      catch error =>
        unless (← error.toMessageData.toString).contains "unsupported JSON-safe writer" do
          throw error
        pure true
      unless rejected && !(← getEnv).contains name && (← getEnv).constants.toList.length == before do
        throwError "writer must reject passthrough values before emission"

abbrev Model := RuntimeRef (Option Document)

@[vir_export] def newModel : RuntimeM (JSL Model) := do
  LeanRef.toJSL (← RuntimeRef.new none)

@[vir_export] def handler (model : JSL Model) : RuntimeM (Js.Function1 Js.Any Js.String) := do
  let ref ← LeanRef.fromJSL model
  Js.Function.ofLean fun reply => do
    match ← Js.decode? reply with
    | .error message => JsValue.ofString ("error: " ++ message)
    | .ok document =>
      ref.set (some document)
      JsValue.ofString (observe document)

@[vir_export] def retained (model : JSL Model) : RuntimeM String := do
  return match ← (← LeanRef.fromJSL model).get with
    | none => "empty"
    | some document => observe document

@[vir_export] def retainedOptional (model : @& Js.Nullable (JSL Model)) : RuntimeM String := do
  match model.toOption with
  | none => pure "absent"
  | some present => retained present

/--
error: invalid `@[vir_js_explicit_conversion]` declaration `CastTypedRpcValues.unsupportedImport`: unsupported JSON-safe decoder domain: Float
-/
#guard_msgs in
@[vir_js_explicit_conversion "js.jsonSafeV1.decode"]
opaque unsupportedImport (value : @& Js.Any) : RuntimeM (Except String (Array Float))

run_elab do
  let before := (← getEnv).constants.toList.length
  let name := `CastTypedRpcValues.unsupported
  let rejected ← try
    Vir.Interface.JsonSafeDecoder.generate name (mkApp (mkConst ``Array [.zero]) (mkConst ``Float))
    pure false
  catch error =>
    unless (← error.toMessageData.toString).contains "unsupported JSON-safe decoder domain" do
      throw error
    pure true
  unless rejected && !(← getEnv).contains name && (← getEnv).constants.toList.length == before do
    throwError "decoder must reject before emission"

end CastTypedRpcValues

-- Exercise the ordinary RPC encoder for Json in a native Lean process.
def main (args : List String) : IO Unit := do
  let (result, _) := (Lean.Server.rpcEncode (CastTypedRpcValues.writeDocument CastTypedRpcValues.sample)).run {}
  let envelope := (Lean.Json.mkObj [("jsonrpc", .str "2.0"), ("id", .num 1), ("result", result),
    ("block", CastTypedRpcValues.writeBlock CastTypedRpcValues.blockSample)]).compress
  match args with
  | [path] => IO.FS.writeFile path envelope
  | _ => IO.println envelope
