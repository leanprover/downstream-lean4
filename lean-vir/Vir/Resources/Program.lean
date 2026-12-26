/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/
module

public import Vir.Resources.Build
public import Vir.Resources.Members
import Vir.Resources.Pack
import Vir.Hash
import Vir.Package.Set
import Lean.Data.Json.Printer
import Lean.Data.Json.FromToJson

/-! Internal, recipe-independent compiled program result.

The resource container is reused as a bounded cache transport, not as a second
public program contract. Selection is always one marked module. Roles, support
files and runtime acquisition belong to the adapters above this result.
-/
public section
namespace Vir.Resources.Program
open Lean System Vir.GeneratePackage

private def require (condition : Bool) (detail : String) : Except String Unit :=
  unless condition do throw detail

private def word (bytes : ByteArray) (offset count : Nat) : Except String Nat := do
  require (offset + count ≤ bytes.size) "truncated package word"
  return (List.range count).foldl (fun n i => n + bytes[offset + i]!.toNat * 256^i) 0

/-- Extract the bounded, checksummed interface JSON using the shared format constants.
This is not a decoder for the declarations or other executable IR sections. -/
private def readInterfaceManifest (bytes : ByteArray) : Except String Json := do
  let magicSize ← word bytes 0 4
  require (magicSize == packageMagic.utf8ByteSize &&
    bytes.extract 4 (4 + magicSize) == packageMagic.toUTF8) "invalid package magic"
  let header := 4 + magicSize
  require ((← word bytes header 4) == currentPackageFormatVersion) "invalid package version"
  let count ← word bytes (header + 8) 4
  require (count > 0 && count ≤ 64 && header + 12 + count * 12 ≤ bytes.size)
    "invalid package section directory"
  let mut section? := none
  for i in [:count] do
    let entry := header + 12 + i * 12
    let kind ← word bytes entry 4
    let offset ← word bytes (entry + 4) 4
    let length ← word bytes (entry + 8) 4
    require (offset ≥ header + 12 + count * 12 && offset + length ≤ bytes.size)
      "invalid package section bounds"
    if kind == packageSectionInterfaceManifest then
      require section?.isNone "duplicate interface section"
      section? := some (offset, length)
  let some (offset, length) := section? | throw "missing interface section"
  require (length ≥ 12) "truncated interface section"
  let size ← word bytes (offset + 8) 4
  require (size + 12 == length && size ≤ maxDescriptorBytes) "invalid interface length"
  let json := bytes.extract (offset + 12) (offset + length)
  let checksum := json.foldl (fun (h : UInt64) b =>
    (h ^^^ b.toUInt64) * 1099511628211) 14695981039346656037
  require ((← word bytes offset 8) == checksum.toNat) "invalid interface checksum"
  Build.parseJson json

/-- Validated container plus canonical build-adapter inventory, member ownership and
compiler/interface identity. Not complete IR decoding, ABI type validation or
execution admission; those remain at the browser/runtime boundaries. -/
structure Checked where
  private mk ::
  bundle : Bundle
  members : Array Member
  exports : Array String

/-- Only call after persisted-container decoding. Trusted generation retains its
own metadata instead of routing an in-memory result through this adapter. -/
private def checkValidatedBundle (bundle : Bundle) (root : String) : Except String Checked := do
  require (bundle.descriptor.kind == .program &&
    bundle.descriptor.logicalId == "vir-compiled/" ++ root &&
    bundle.descriptor.compatibility == Build.currentCompatibility &&
    bundle.descriptor.fileEntries == #[{ role := "programSet", path := "program.irpkg-set.json" }])
    "invalid compiled program identity"
  let members ← Internal.resolveMembers bundle root
  require (members.size + 2 == bundle.files.size) "invalid program inventory"
  require ((bundle.file? "report.md").isSome) "missing program report"
  let mut exports : Array String := #[]
  for member in members do
    let interface ← readInterfaceManifest member.file.bytes
    let metadata ← interface.getObjVal? "metadata"
    require ((← interface.getObjValAs? Nat "version") == currentInterfaceManifestVersion &&
      (← metadata.getObjValAs? Nat "manifestVersion") == currentInterfaceManifestVersion &&
      (← metadata.getObjValAs? Nat "packageFormatVersion") == currentPackageFormatVersion &&
      (← metadata.getObjValAs? String "leanGithash") ==
        bundle.descriptor.compatibility.leanRevision) "interface compatibility mismatch"
    let owner ← metadata.getObjVal? "packageSetMember"
    require ((← owner.getObjValAs? String "module") == member.moduleName &&
      (← owner.getObjValAs? String "role") == member.role.label) "interface ownership mismatch"
    if member.role == .root then
      exports ← (← (← interface.getObjVal? "exports").getArr?).mapM
        (fun item => item.getObjValAs? String "entry")
  return { bundle, members, exports }

/-- Read the persisted artifact and admit its program metadata. Pack.decode owns
container validation; do not repeat payload hashing in the private continuation.
This is metadata adaptation, not a certificate about executable IR behavior. -/
def read (path : FilePath) (root : String) : IO Checked := do
  let bytes ← Build.readInput path Build.packLimit "PROGRAM_LIMIT"
  let bundle ← IO.ofExcept <| (Pack.decode bytes).mapError (fun e => s!"{e.code}: {reprStr e}")
  IO.ofExcept <| (checkValidatedBundle bundle root).mapError ("INVALID_COMPILED_PROGRAM: " ++ ·)

def fileInfo (file : File) (mediaType : String) : FileInfo :=
  { path := file.path, mediaType, byteLength := file.bytes.size, sha256 := sha256 file.bytes }

/-- Adapt names only; all package member bytes stay identical. -/
def looseFiles (program : Checked) (rootPath shardDir reportPath : String) : Array File := Id.run do
  let members := program.members.mapIdx fun i member =>
    ({ member.file with path := if member.role == .root then rootPath else s!"{shardDir}/{i}.irpkg" }, member)
  let entries : Array PackageSet.Member := members.map fun (file, member) => {
    moduleName := member.moduleName
    role := member.role
    path := file.path
    byteLength := member.info.byteLength
    sha256 := member.info.sha256 }
  let descriptor := PackageSet.encode entries
  return (members.map (·.1)).push { path := "descriptor", bytes := descriptor.toUTF8 }
    |>.push { path := reportPath, bytes := (program.bundle.file? "report.md").get!.bytes }

end Vir.Resources.Program
