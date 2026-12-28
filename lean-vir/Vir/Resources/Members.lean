/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Vir.Resources.Validate
public import Vir.Package.Format
public import Lean.Data.Json.Basic
import Lean.Data.Json.Parser
import Lean.Data.Json.FromToJson.Basic

/-! In-memory projections of generated VIR bundles. Embedding and pack decoding
already verify the payloads. These accessors bind roles and package metadata to
that inventory without hashing every payload again on each widget request. -/

public section
namespace Vir.Resources
open Lean Vir.GeneratePackage

namespace Program

structure Member where
  moduleName : String
  role : PackageSetMemberRole
  file : File
  info : FileInfo
  deriving Inhabited

/-- Internal adapter for verified inventories. The caller supplies the root because
compiled artifacts prefix their logical ID with `vir-compiled/`, while published
programs use the root itself. Widget code should call `Bundle.programMembers`. -/
def Internal.resolveMembers (bundle : Bundle) (root : String) : Except String (Array Member) := do
  let some setPath := bundle.entryPath? "programSet" | throw "missing programSet role"
  unless setPath == "program.irpkg-set.json" do throw s!"unexpected package set path {setPath}"
  let some set := bundle.file? setPath | throw s!"missing package set {setPath}"
  let some text := String.fromUTF8? set.bytes | throw s!"invalid UTF-8 in {setPath}"
  let json ← Json.parse text
  unless (← json.getObj?).size == 3 &&
      (← json.getObjValAs? String "format") == packageSetFormat &&
      (← json.getObjValAs? Nat "version") == currentPackageSetVersion do
    throw "invalid package set format"
  let entries ← (← json.getObjVal? "packages").getArr?
  unless !entries.isEmpty && entries.size < maxFiles do
    throw "invalid program inventory"
  let mut members : Array Member := Array.mkEmpty entries.size
  for entry in entries, i in [:entries.size] do
    let moduleName ← entry.getObjValAs? String "module"
    let isRoot := i + 1 == entries.size
    let role : PackageSetMemberRole := if isRoot then .root else .dependency
    let path := if isRoot then "program.irpkg" else s!"parts/{i}.irpkg"
    let name := moduleName.toName
    unless !moduleName.isEmpty && !name.isAnonymous &&
        name.toString == moduleName && !members.any (·.moduleName == moduleName) &&
        (!isRoot || moduleName == root) do
      throw s!"invalid member ownership at {path}"
    unless (← entry.getObj?).size == 5 &&
        (← entry.getObjValAs? String "role") == role.label &&
        (← entry.getObjValAs? String "path") == path do
      throw s!"invalid member role/path at {path}"
    let some file := bundle.file? path | throw s!"missing package member {path}"
    let some info := bundle.descriptor.files.find? (·.path == path)
      | throw s!"missing validated package member {path}"
    unless info.byteLength > 0 && file.bytes.size == info.byteLength &&
        (← entry.getObjValAs? Nat "byteLength") == info.byteLength &&
        (← entry.getObjValAs? String "sha256") == info.sha256 do
      throw s!"invalid member identity at {path}"
    members := members.push { moduleName, role, file, info }
  return members

end Program

/-- Return the generated program's exact IR files in package-set order, root last.
Requires an embedded or otherwise validated bundle (see `Bundle.validate`).
Checks set membership and identity against the inventory without decoding IR. -/
def Bundle.programMembers (bundle : Bundle) : Except String (Array File) := do
  unless bundle.descriptor.kind == .program do throw "expected a program bundle"
  let members ← Program.Internal.resolveMembers bundle bundle.descriptor.logicalId
  return members.map (·.file)

/-- Runtime inputs for an in-memory host, before any transport encoding. -/
structure RuntimePayload where
  contentId : String
  /-- Structural JSON for transport. Use `contentId` for identity and never hash a
  reserialization of this value. -/
  descriptor : Json
  wasm : File

/-- Project the descriptor and Wasm file of an embedded or otherwise validated
runtime (see `Bundle.validate`). The host owns transport encoding. -/
def Bundle.runtimePayload (bundle : Bundle) : Except String RuntimePayload := do
  unless bundle.descriptor.kind == .runtime do throw "expected a runtime bundle"
  let some wasm := (bundle.entryPath? "wasm").bind bundle.file?
    | throw "missing runtime Wasm"
  let some info := bundle.descriptor.files.find? (·.path == wasm.path)
    | throw "missing runtime Wasm inventory entry"
  unless info.mediaType == "application/wasm" && info.byteLength == wasm.bytes.size do
    throw "invalid runtime Wasm inventory entry"
  let some text := String.fromUTF8? (encodeDescriptor bundle.descriptor)
    | throw "invalid runtime descriptor UTF-8"
  return { contentId := bundle.contentId, descriptor := ← Json.parse text, wasm }

end Vir.Resources
