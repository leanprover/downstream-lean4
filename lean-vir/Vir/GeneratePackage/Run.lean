/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

module

public import Vir.GeneratePackage.Emit
public import Vir.GeneratePackage.Report
import Vir.GeneratePackage.ClientNativeExternManifest
import Vir.Hash

public section

open Lean

namespace Vir.GeneratePackage

open Lean.IR

def readBinFile? (path : System.FilePath) : IO (Option ByteArray) := do
  try
    return some (← IO.FS.readBinFile path)
  catch _ =>
    return none

/-- The pinned Lean metadata API omits mode bits; read them with the host stat
utility, then apply them through Lean's chmod binding after writing new bytes. -/
private def copyAccessRights (source destination : System.FilePath) : IO Unit := do
  let source ← IO.FS.realPath source
  let result ← IO.Process.output {
    cmd := "stat"
    args := if System.Platform.isOSX then #["-f", "%Lp", source.toString]
      else #["-c", "%a", source.toString] }
  unless result.exitCode == 0 do
    throw <| IO.userError s!"could not read output permissions for {source}: {result.stderr}"
  let digits := result.stdout.trimAscii.toString
  unless !digits.isEmpty && digits.length ≤ 4 do
    throw <| IO.userError s!"invalid output permissions for {source}: {digits}"
  let mut mode := 0
  for digit in digits.toList do
    unless '0' ≤ digit && digit ≤ '7' do
      throw <| IO.userError s!"invalid output permissions for {source}: {digits}"
    mode := 8 * mode + digit.toNat - '0'.toNat
  IO.Prim.setAccessRights destination mode.toUInt32

/- Keep package generation independent of resource preparation and carriers.
   A fresh sibling directory reserves the temporary path without following or
   truncating an existing output (which may be hardlinked into a cache). -/
private def atomicWrite (path : System.FilePath) (content : ByteArray) : IO Unit := do
  if (← readBinFile? path) == some content then return
  let parent := path.parent.getD "."
  IO.FS.createDirAll parent
  let mut directory? := none
  for _ in [:8] do
    let nonce ← IO.rand 0 0x7fffffff
    let directory := parent / s!".vir-irpkg-{nonce}"
    try
      IO.FS.createDir directory
      directory? := some directory
      break
    catch error => match error with
      | .alreadyExists .. => pure ()
      | _ => throw error
  let some directory := directory?
    | throw <| IO.userError s!"could not reserve a temporary sibling for {path}"
  try
    -- Keep replacement bytes private until the destination mode is applied and
    -- the payload is renamed. The parent directory may be shared.
    IO.setAccessRights directory { user := { read := true, write := true, execution := true } }
    let temporary := directory / "payload"
    IO.FS.writeBinFile temporary content
    if ← path.pathExists then
      if (← path.metadata).type == .file then
        copyAccessRights path temporary
    IO.FS.rename temporary path
  finally
    IO.FS.removeDirAll directory

def writeTextFile (path : System.FilePath) (content : String) : IO Unit :=
  atomicWrite path content.toUTF8

def writeBinFile (path : System.FilePath) (content : ByteArray) : IO Unit :=
  atomicWrite path content

private def portablePackagePath (path : System.FilePath) : String :=
  path.toString.replace "\\" "/"

def generatedAtUtc : IO String := do
  try
    let out <- IO.Process.output {
      cmd := "date"
      args := #["-u", "+%Y-%m-%dT%H:%M:%SZ"]
    }
    if out.exitCode == 0 then
      return out.stdout.trimAscii.toString
    else
      return "unknown"
  catch _ =>
    return "unknown"

def namesSummary (names : Array Name) : String :=
  if names.isEmpty then
    "(none)"
  else
    ", ".intercalate (names.map (fun n => n.toString)).toList

structure AnalyzedPackage where
  closure : Closure
  manifest : InterfaceManifest
  report : String

structure GeneratedPackage extends AnalyzedPackage where
  bytes : ByteArray

/-- One typed reason package analysis cannot emit a runnable package. Payloads
retain the original dependency path and provenance records. -/
inductive PackageBlockingDiagnostic where
  | snapshotPreparationError (message : String)
  | missingDeclaration (dependency : ClosureDependency)
  | missingNativeExtern (dependency : MissingExtern)
  | unsupportedInitGlobal (dependency : ClosureDependency)
  | packageDiagnostic (diagnostic : PackageDiagnostic)

/-- Collect every blocker from one analyzed package in the same category order
used by the Markdown report. Called only on the blocking path. -/
def packageBlockingDiagnostics
    (closure : Closure) (manifest : InterfaceManifest) : Array PackageBlockingDiagnostic :=
  closure.missingDecls.map .missingDeclaration ++
  closure.missingExterns.map .missingNativeExtern ++
  closure.unsupportedInitGlobals.map .unsupportedInitGlobal ++
  manifest.diagnostics.map .packageDiagnostic

private def collectInterfaceClosure (targets : Array Target) (index : DeclIndex) :
    IO (Closure × InterfaceManifest) := do
  let mut roots : Array Name := #[]
  repeat
    let closure := collectClosure targets index roots
    let (imports, diagnostics) ← collectHostImports index closure
    let manifest ← collectInterfaceManifest (collectPackageMetadata targets index) targets index imports diagnostics
    let required := manifest.codecOperations.map (·.entry)
    if required.all roots.contains then return (closure, manifest)
    roots := required.foldl (fun roots name => if roots.contains name then roots else roots.push name) roots

/-- Retain compiler constructor operations even when the public callable only
returns its input and its IR never constructs the type itself. -/
unsafe def resolveInterfaceModuleClosure (targets : Array Target) (index : DeclIndex) : IO DeclIndex := do
  let index ← resolveImportedModuleClosure targets index
  let (_, manifest) ← collectInterfaceClosure targets index
  resolveImportedModuleClosure targets index (manifest.codecOperations.map (·.entry))

private unsafe def loadRunDeclIndex (targets : Array Target)
    (importArts : NameMap ImportArtifacts) : IO DeclIndex := do
  let index ← loadDeclIndex targets importArts
  let index ← match ← Vir.readClientNativeExternManifestFromEnv with
    | none => pure index
    | some manifest =>
        let specs ← IO.ofExcept <| Vir.ClientNativeExternManifest.specs manifest
        pure { index with clientNativeExternSpecs := specs }
  resolveInterfaceModuleClosure targets index

def hasBlockingDiagnostics (closure : Closure) (manifest : InterfaceManifest) : Bool :=
  !closure.missingDecls.isEmpty ||
  !closure.missingExterns.isEmpty ||
  !closure.unsupportedInitGlobals.isEmpty ||
  !manifest.diagnostics.isEmpty

def printBlockingDiagnostics
    (closure : Closure)
    (manifest : InterfaceManifest)
    (missingDeclsHeading := "missing IR declarations:") : IO Unit := do
  if !closure.missingDecls.isEmpty then
    IO.eprintln missingDeclsHeading
    for dependency in closure.missingDecls do
      IO.eprintln s!"  - {dependency.name}{dependency.pathSuffix}"
  if !closure.missingExterns.isEmpty then
    IO.eprintln "missing native extern registrations:"
    for dependency in closure.missingExterns do
      IO.eprintln s!"  - {dependency.name}{dependency.toClosureDependency.pathSuffix}"
      for failure in dependency.resolutionFailures do
        IO.eprintln s!"    - {failure.message}"
  if !closure.unsupportedInitGlobals.isEmpty then
    IO.eprintln "unsupported initializer globals:"
    for dependency in closure.unsupportedInitGlobals do
      IO.eprintln s!"  - {dependency.name}{dependency.pathSuffix}"
  if !manifest.diagnostics.isEmpty then
    IO.eprintln "package diagnostics:"
    for diagnostic in manifest.diagnostics do
      IO.eprintln s!"  - {diagnostic.name}: {diagnostic.reason}"

def analyzePackage
    (generatedAt : String)
    (targets : Array Target)
    (index : DeclIndex) : IO AnalyzedPackage := do
  let (closure, manifest) ← collectInterfaceClosure targets index
  return {
    closure
    manifest
    report := reportFor generatedAt closure manifest
  }

def buildPackageFromIndex
    (generatedAt : String)
    (targets : Array Target)
    (index : DeclIndex) : IO (Except String GeneratedPackage) := do
  let analysis ← analyzePackage generatedAt targets index
  if hasBlockingDiagnostics analysis.closure analysis.manifest then
    return .error analysis.report
  match emitPackage analysis.closure analysis.manifest with
  | .ok bytes =>
      return .ok {
        closure := analysis.closure
        manifest := analysis.manifest
        report := analysis.report
        bytes
      }
  | .error err =>
      return .error err

unsafe def run (targets : Array Target) (packagePath reportPath : System.FilePath)
    (importArts : NameMap ImportArtifacts := {}) : IO UInt32 := do
  let index ← loadRunDeclIndex targets importArts
  let analysis ← analyzePackage (← generatedAtUtc) targets index
  let closure := analysis.closure
  let manifest := analysis.manifest
  let report := analysis.report
  writeTextFile reportPath report
  if hasBlockingDiagnostics closure manifest then
    printBlockingDiagnostics closure manifest
    IO.eprintln s!"see {reportPath}"
    return 1
  match emitPackage closure manifest with
  | .ok bytes =>
      writeBinFile packagePath bytes
      IO.println s!"wrote {packagePath}"
      IO.println s!"wrote {reportPath}"
      IO.println s!"package format: {manifest.metadata.packageFormatVersion}"
      IO.println s!"toolchain: {manifest.metadata.leanToolchain}"
      IO.println s!"declarations: {closure.decls.size + closure.externs.size} ({closure.decls.size} Lean IR, {closure.externs.size} native externs)"
      IO.println s!"JavaScript host imports: {manifest.hostImports.size}"
      IO.println s!"interface exports: {manifest.exports.size}"
      for target in manifest.metadata.targets do
        IO.println s!"target: {target.origin.display} [{target.mode.metadataNameFor target.origin}] roots: {namesSummary target.resolvedRoots}"
      return 0
  | .error err =>
      IO.eprintln err
      return 1

unsafe def runModuleSet
    (targets : Array Target)
    (rootModule : Name)
    (packagePath descriptorPath shardDir : System.FilePath)
    (rootRelativePath shardRelativeDir : String)
    (reportPath : System.FilePath)
    (importArts : NameMap ImportArtifacts := {})
    (requiredExports : Array Name := #[]) : IO (Except UInt32 (Array PackageSet.Member)) := do
  if targets.size != 1 then
    IO.eprintln s!"module package-set generation requires exactly one target, got {targets.size}"
    return .error 1
  let some target := targets[0]?
    | IO.eprintln "module package-set generation requires one target"
      return .error 1
  match target.mode with
  | .marked => pure ()
  | _ =>
      IO.eprintln "module package-set generation requires a marked module target"
      return .error 1
  let targetModule := target.origin.moduleName
  if targetModule != rootModule then
    IO.eprintln s!"module package-set root `{rootModule}` does not match target `{targetModule}`"
    return .error 1

  let index ← loadRunDeclIndex targets importArts
  let analysis ← analyzePackage (← generatedAtUtc) targets index
  let closure := analysis.closure
  let manifest := analysis.manifest
  let report := analysis.report
  if hasBlockingDiagnostics closure manifest then
    writeTextFile reportPath report
    printBlockingDiagnostics closure manifest
      "missing IR declarations after loading imported module IR:"
    IO.eprintln s!"see {reportPath}"
    return .error 1

  for required in requiredExports do
    unless manifest.exports.any (·.entry == required) do
      IO.eprintln s!"required VIR interface export `{required}` is absent from marked module `{rootModule}`"
      return .error 1

  writeTextFile reportPath report

  let moduleOrder? ← match closure.moduleInitializationOrder index target rootModule with
    | .ok moduleOrder => pure (some moduleOrder)
    | .error err =>
        IO.eprintln err
        pure none
  let some moduleOrder := moduleOrder? | return .error 1

  let dependencyModules := moduleOrder.filter (· != rootModule)
  let some rootFileName := packagePath.fileName
    | IO.eprintln s!"module package-set root output has no filename: {packagePath}"
      return .error 1
  let rootParent := packagePath.parent.getD "."
  IO.FS.createDirAll rootParent
  IO.FS.createDirAll shardDir
  -- The root need not exist yet. Resolve its parent and the shard directory,
  -- reserving the destination entry even when their spellings differ.
  let canonicalRootPath := (← IO.FS.realPath rootParent) / rootFileName
  let canonicalShardDir ← IO.FS.realPath shardDir
  let mut nextShardIndex := 0
  let mut pendingMembers : Array PackageSet.Member := #[]
  let mut pendingFiles : Array (System.FilePath × ByteArray) := #[]
  for moduleName in dependencyModules do
    let moduleClosure := closure.forModule moduleName rootModule
    if moduleClosure.decls.isEmpty && moduleClosure.initGlobals.isEmpty then
      continue
    let mut fileName := s!"{nextShardIndex}.irpkg"
    while canonicalShardDir / fileName == canonicalRootPath do
      nextShardIndex := nextShardIndex + 1
      fileName := s!"{nextShardIndex}.irpkg"
    nextShardIndex := nextShardIndex + 1
    let outputPath := shardDir / fileName
    let dependencyManifest : InterfaceManifest := {
      metadata := {
        manifest.metadata with
        targets := #[]
        packageSetMember? := some { moduleName, role := .dependency }
      }
    }
    match emitPackage moduleClosure dependencyManifest with
    | .error err =>
        IO.eprintln s!"while emitting module shard `{moduleName}`: {err}"
        return .error 1
    | .ok bytes =>
        pendingFiles := pendingFiles.push (outputPath, bytes)
        pendingMembers := pendingMembers.push {
          moduleName := moduleName.toString
          role := .dependency
          path := portablePackagePath (System.FilePath.mk shardRelativeDir / fileName)
          byteLength := bytes.size
          sha256 := Vir.sha256 bytes
        }

  let rootClosure := closure.forModule rootModule rootModule
  let rootManifest := {
    manifest with
    metadata := {
      manifest.metadata with
      packageSetMember? := some { moduleName := rootModule, role := .root }
    }
  }
  match emitPackage rootClosure rootManifest with
  | .error err =>
      IO.eprintln s!"while emitting root module `{rootModule}`: {err}"
      return .error 1
  | .ok bytes =>
      -- Finish encoding before replacing any package bytes. Publish the descriptor
      -- last, then remove only obsolete generated shards from this output directory.
      for (path, content) in pendingFiles do
        writeBinFile path content
      writeBinFile packagePath bytes
      pendingMembers := pendingMembers.push {
        moduleName := rootModule.toString
        role := .root
        path := portablePackagePath (System.FilePath.mk rootRelativePath)
        byteLength := bytes.size
        sha256 := Vir.sha256 bytes
      }
      writeTextFile descriptorPath (PackageSet.encode pendingMembers)
      if ← shardDir.pathExists then
        let livePaths ← (pendingFiles.map (·.1) |>.push packagePath).mapM IO.FS.realPath
        for entry in ← shardDir.readDir do
          if entry.path.extension == some "irpkg" && !(← entry.path.isDir) then
            let canonicalPath ← IO.FS.realPath entry.path
            unless livePaths.contains canonicalPath do
              IO.FS.removeFile entry.path
      IO.println s!"wrote {descriptorPath}"
      IO.println s!"wrote {packagePath}"
      IO.println s!"wrote {reportPath}"
      IO.println s!"package set members: {pendingMembers.size}"
      IO.println s!"package format: {rootManifest.metadata.packageFormatVersion}"
      IO.println s!"declarations: {closure.decls.size + closure.externs.size} ({closure.decls.size} Lean IR, {closure.externs.size} native externs)"
      IO.println s!"interface exports: {manifest.exports.size}"
      return .ok pendingMembers

end Vir.GeneratePackage
