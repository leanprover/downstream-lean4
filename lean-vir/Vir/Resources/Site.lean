/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Vir.Resources.Validate
import Vir.Resources.Pack

public section
namespace Vir.Resources

/-- Complete site files and output-relative loader paths. The host owns writing
these files and resolving paths relative to its generated page. -/
structure SiteFiles where
  /-- Complete inventory; enumeration order is not part of the site contract. -/
  files : Array File
  runtimeModule : String
  runtimeManifest : String
  /-- In the original program order, including references to repeated programs. -/
  programPacks : Array String

private def manifestBytes (bundle : Bundle) : ByteArray :=
  ("{\"contentId\":\"" ++ bundle.contentId ++ "\",\"descriptor\":" ++
    String.fromUTF8! (encodeDescriptor bundle.descriptor) ++ "}").toUTF8

/-- Prepare the runtime directory and one pack per unique program.
`outputPrefix` is a portable output-relative directory;
empty means the output root. Spellings are preserved, never normalized.
Payload bytes, identities and bundle-relative paths are preserved. Outer JSON
spelling and file enumeration order are not part of the contract.
This performs no IO or runtime acquisition and does not make publication atomic. -/
def ResourceSet.forSite (resources : ResourceSet) (outputPrefix : String) :
    Except ResourceError SiteFiles := do
  unless outputPrefix.isEmpty || validRelativePath outputPrefix do
    throw { code := "INVALID_PATH", path := some outputPrefix }
  let bundles ← resources.bundles
  let base (bundle : Bundle) :=
    if outputPrefix.isEmpty then bundle.contentId else outputPrefix ++ "/" ++ bundle.contentId
  let runtimeBase := base resources.runtime
  let runtimeManifest := runtimeBase ++ "/bundle.json"
  let programPack (bundle : Bundle) := base bundle ++ ".virres"
  -- The validated runtime has this required role; reuse its declared spelling.
  let some runtimeModule := resources.runtime.entryPath? "runtimeModule"
    | throw {
        code := "MISSING_ROLE"
        logicalId := resources.runtime.descriptor.logicalId
        role := some "runtimeModule" }
  let mut files := #[{ path := runtimeManifest, bytes := manifestBytes resources.runtime }]
  for file in resources.runtime.files do
    files := files.push { file with path := runtimeBase ++ "/" ++ file.path }
  for bundle in bundles.extract 1 bundles.size do
    files := files.push { path := programPack bundle, bytes := ← Pack.encode bundle }
  return {
    files
    runtimeModule := runtimeBase ++ "/" ++ runtimeModule
    runtimeManifest
    programPacks := resources.programs.map programPack }

end Vir.Resources
