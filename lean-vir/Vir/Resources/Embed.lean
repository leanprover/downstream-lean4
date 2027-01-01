/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Vir.Resources.Types
-- Only carriers need the pure binary-literal decoder, not resource data types.
public import Vir.BinaryLiteral
public meta import Lean.Elab.Term
meta import Lean.Elab.Deriving
meta import Lean.Util.Path
meta import Vir.Resources.Types
public meta import Vir.BinaryLiteral.ToExpr
public meta import Vir.Resources.Pack
public meta import Vir.NativePayload

/-! Inclusion is only an elaboration operation on a prepared, complete pack.
Lake owns preparation and tracing. No downloader, build, or runtime file access. -/

namespace Vir.Resources
open Lean Elab Term

meta section

private instance : ToExpr ByteArray where
  toTypeExpr := mkConst ``ByteArray
  toExpr := BinaryLiteral.toExpr

deriving instance ToExpr for BundleKind
deriving instance ToExpr for Compatibility
deriving instance ToExpr for FileInfo
deriving instance ToExpr for FileEntry
deriving instance ToExpr for Descriptor
deriving instance ToExpr for File
deriving instance ToExpr for Bundle

private def readPreparedPack (resolved : System.FilePath) : TermElabM Bundle := do
  let bytes ← Vir.NativePayload.readInput resolved
    (maxPayloadBytes + maxDescriptorBytes + 12) "PACK_LIMIT"
  match Pack.decode bytes with
  | .error error => throwError "invalid resource pack {resolved}: {repr error}"
  | .ok bundle => return bundle

/-- Internal shared prepared-pack reader for the two bundle elaborators. -/
public def embedPrepared (resolved : System.FilePath) : TermElabM Expr :=
  toExpr <$> readPreparedPack resolved

private def preparedPath (path : String) : TermElabM System.FilePath := do
  let source := System.FilePath.mk (← readThe Lean.Core.Context).fileName
  let relative := System.FilePath.mk path
  if relative.isAbsolute then throwError "expected a source-relative resource pack path"
  return source.parent.getD "." / relative

/-- Validate a prepared pack relative to the including Lean source before
projecting the fields needed by a consumer. Lake owns the input trace. -/
public def readSourcePack (path : String) : TermElabM Bundle := do
  readPreparedPack (← preparedPath path)

/-- Embed an explicitly prepared source-relative pack. Low-level tools can use
this form without library preparation; ordinary clients use include_vir_assets. -/
elab "include_vir_bundle " path:str : term => do
  embedPrepared (← preparedPath path.getString)

private def runtimeJS (path role : String) : TermElabM (String × String) := do
  let bundle ← readSourcePack path
  unless bundle.descriptor.kind == .runtime do
    throwError "expected a runtime resource pack"
  let some member := bundle.entryPath? role
    | throwError "runtime resource pack is missing role {role}"
  unless bundle.descriptor.files.any (fun file =>
      file.path == member && file.mediaType == "text/javascript") do
    throwError "runtime resource role {role} ({member}) requires text/javascript"
  let some text := (bundle.file? member).bind (String.fromUTF8? ·.bytes)
    | throwError "runtime resource role {role} ({member}) requires valid UTF-8"
  return (bundle.contentId, text)

/-- Embed just the UTF-8 JavaScript at a role of a prepared runtime pack. -/
elab "include_vir_runtime_js " path:str role:str : term => do
  return mkStrLit (← runtimeJS path.getString role.getString).2

/-- Pin the shell and Wasm to the same validated pack in one read. -/
elab "include_vir_runtime_js_with_id " path:str role:str : term => do
  return toExpr (← runtimeJS path.getString role.getString)

end
end Vir.Resources
