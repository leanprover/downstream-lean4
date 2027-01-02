import Lake
open Lake DSL

package lean_vir where
  releaseRepo := "https://github.com/leanprover/lean-vir"

-- Library ownership

-- Default targets exercise the Lean code without preparing browser assets.

input_file virResourceNullHostSource where
  path := "wasm/upstream_shim/abi/resource_null_host.c"

target virResourceNullHost (pkg) : System.FilePath := do
  buildO (pkg.buildDir / "ir" / "vir-resource-null-host.o")
    (← virResourceNullHostSource.fetch) #[] #[] (← getLeanCc)

/- Lake roots claim all descendants, even when globs build only the root.
Use explicit owners so native imports never load the browser library by accident.
The cold native-client regression checks one owner for every Vir module. -/
/-- `RuntimeM` without browser bindings, so that clients with precompiled
modules can use it in exports. -/
@[default_target]
lean_lib VirRuntime where
  moreLinkObjs := #[virResourceNullHost]
  roots := #[]
  globs := #[.one `Vir.Runtime]

/-- Browser bindings and example support; native APIs have separate owners. -/
@[default_target]
lean_lib Vir where
  roots := #[]
  globs := #[.one `Vir, .andSubmodules `Vir.Js,
    .andSubmodules `Vir.Browser, .andSubmodules `Vir.React, .andSubmodules `Vir.UI,
    .andSubmodules `Vir.ProofWidgets, .submodules `Vir.Examples]

/-- Pure format, JSON, Name and hashing utilities shared by native libraries. -/
@[default_target]
lean_lib VirPackageFormat where
  -- Resource embedding calls Vir.sha256 during elaboration.
  precompileModules := true
  roots := #[]
  globs := #[.submodules `Vir.Package, .one `Vir.Hash]

/-- Native compiler APIs and the public authoring attributes. No browser externs. -/
@[default_target]
lean_lib VirCompiler where
  roots := #[]
  globs := #[.submodules `Vir.Compiler, .one `Vir.Attributes,
    .one `Vir.Host, .one `Vir.ExternFallback]

/-- Native package generation, independent of resource preparation and carriers. -/
@[default_target]
lean_lib VirPackage where
  roots := #[]
  globs := #[.andSubmodules `Vir.GeneratePackage]

/-- Resource data/tools must never depend on the optional runtime carrier. -/
@[default_target]
lean_lib VirResourceCore where
  roots := #[]
  globs := #[.one `Vir.BinaryLiteral, .one `Vir.Resources, .one `Vir.Resources.Types,
    .one `Vir.Resources.Validate, .one `Vir.Resources.Site, .one `Vir.Resources.Pack,
    .one `Vir.Resources.Members, .one `Vir.Resources.Build, .one `Vir.Resources.Program,
    .one `Vir.NativePayload, .one `Vir.Release]

@[default_target]
lean_lib VirResourceEmbed where
  roots := #[]
  globs := #[.one `Vir.BinaryLiteral.ToExpr, .one `Vir.Resources.Embed]

lean_lib VirResourceBrowserFixture where
  roots := #[`tests.resources.BrowserProgram, `tests.resources.BrowserCompat10Program]

/-- Infoview handle types depend on browser declarations and stay out of native libraries. -/
@[default_target]
lean_lib VirInfoviewCore where
  roots := #[]
  globs := #[.one `Vir.Infoview.Client.Types, .one `Vir.Infoview.Panel.Types]

/-- Serve assets and encode bytes natively without pulling in the package compiler. -/
@[default_target]
lean_lib VirInfoviewAssets where
  precompileLibrary := true
  roots := #[]
  globs := #[.one `Vir.Infoview.Assets]

/-- Run live package analysis and emission natively in downstream elaborators and RPCs. -/
@[default_target]
lean_lib VirInfoviewServer where
  precompileLibrary := true
  roots := #[]
  globs := #[.one `Vir.Infoview.Package]

/-- Infoview client and panel bindings without the widget shell. -/
@[default_target]
lean_lib VirInfoviewBindings where
  roots := #[]
  globs := #[.one `Vir.Infoview.Client, .one `Vir.Infoview.Client.Generated,
    .one `Vir.Infoview.Panel, .one `Vir.Infoview.Panel.Generated]

/-- Non-default, buildable sources used by the public VIR examples. -/
lean_lib VirExamples where
  srcDir := "examples"
  roots := #[`SlidesCanvas, `Fib, `MergeSort, `HostInterop,
    `Tamagotchi, `InfoviewRequest, `VirNativeInfoview, `ReactTamagotchiWidget, `tutorials.ReactProofWidgetHello,
    `tutorials.RpcReferenceWidget]

/-- Shared tutorial source, also used by the loose-package developer example. Claims one
module, so an app started from the tutorial can add its own `QuickstartApp.Program.*`. -/
lean_lib QuickstartProgram where
  srcDir := "examples/tutorials/quickstart"
  roots := #[]
  globs := #[.one `QuickstartApp.Program]

/-- Authored browser fixtures; paths are preserved for source navigation. -/
lean_lib VirBrowserFixtures where
  roots := #[`fixtures.Basic, `fixtures.ListOption, `fixtures.InterfaceShapes,
    `fixtures.RecursiveTypes, `fixtures.Boundary, `fixtures.ExprPrinter,
    `fixtures.FormatPretty, `fixtures.JsonCompress, `fixtures.LeanParser,
    `fixtures.LeanParserHeader, `fixtures.Task, `fixtures.ReactCounter,
    `fixtures.ReactInput, `fixtures.HostInterop, `fixtures.ProofWidgetsHtml,
    `fixtures.ProofWidgetsJsxSubset]

/-- Module-system fixtures for composable package-set regression tests. -/
lean_lib VirModuleFixtures where
  srcDir := "fixtures/module-set"
  globs := #[.submodules `ModuleSetFixture]

/-- Compile-time interface tests in both the defining and importing modules. -/
lean_lib VirInterfaceReductionTests where
  srcDir := "tests/packages"
  roots := #[]
  globs := #[.one `VirTests.InterfaceReduction, .one `VirTests.InterfaceReductionImported]

/-- Infoview-only regression fixtures kept outside the public library. -/
lean_lib VirInfoviewFixtures where
  srcDir := "fixtures/infoview"
  roots := #[`InfoviewFixtures.ImportedHelper, `InfoviewFixtures.PrivateHost]

/-- Non-default runtime fixtures acquired through complete compiled modules. -/
lean_lib VirRuntimeFixtures where
  srcDir := "fixtures/runtime"
  roots := #[`ShellLifetime, `InfoviewRpcPromise, `JsNatNumber, `ReusableProps,
    `CollectionTypeFidelity, `ObjectTypeFidelity, `PromiseTypeFidelity, `BindingImports, `BindingApi,
    `OptionalProps, `HostErrorPropagation, `JsObjects]

/-- Standalone descriptor-forcing fixture, not a shipped binding authority. -/
lean_lib VirTypeAnchorFixtures where
  srcDir := "fixtures/type-anchors"
  roots := #[`TypeAnchorFixture]

-- Native tools

@[default_target]
lean_exe vir_irpkg where
  root := `tools.GeneratePackage
  supportInterpreter := true

/-- Internal canonical marked-program producer and output adapters. -/
@[default_target]
lean_exe vir_program where
  root := `tools.VirProgram
  supportInterpreter := true

@[default_target]
lean_exe vir_fetch_sdk where
  root := `tools.VirFetchSdk
  supportInterpreter := true

/-- Pure resource-format regression tests, independent of runtime acquisition. -/
lean_exe vir_resource_tests where
  root := `tests.resources.Unit

/-- Native preparation only; never depends on a resource carrier. -/
@[default_target]
lean_exe vir_resource_pack where
  root := `tools.VirResourcePack

/-- Resource wrapping only; does not import the compiler or interpreter. -/
@[default_target]
lean_exe vir_resource_program where
  root := `tools.VirResourceProgram

@[default_target]
lean_exe vir_native_wrappers where
  root := `tools.GenerateNativeWrappers
  supportInterpreter := true

@[default_target]
lean_exe vir_surface where
  root := `tools.AnalyzeSurface
  supportInterpreter := true

@[default_target]
lean_exe vir_js_inventory where
  root := `tools.ExportVirJsInventory
  supportInterpreter := true

-- Compiled program facets and their cache dependencies

private def virModuleOutput (mod : Module) (kind ext : String) : System.FilePath :=
  mod.filePath (mod.pkg.buildDir / "vir" / kind) ext

/- Keep this small preflight in the Lake configuration: importing the unbuilt
native tool here would create a bootstrap dependency. Lake may remove the output
or write its trace/hash *before* invoking the tool, including on cache hits.
This rejects accidental aliases, not concurrent hostile directory replacement. -/
private def resourceMetadata? (path : System.FilePath) : IO (Option IO.FS.Metadata) := do
  try return some (← path.symlinkMetadata)
  catch e => match e with
    | .noFileOrDirectory .. => return none
    | _ => throw e

private partial def checkResourceDirectory (path : System.FilePath) : IO Unit := do
  if let some parent := path.parent then
    if parent != path then checkResourceDirectory parent
  if let some metadata ← resourceMetadata? path then
    unless metadata.type == .dir do
      throw <| IO.userError s!"UNSAFE_RESOURCE_DIRECTORY: {path}"

private def checkResourceOutput (path : System.FilePath) : IO Unit := do
  checkResourceDirectory (path.parent.getD ".")
  if let some metadata ← resourceMetadata? path then
    unless metadata.type == .file do
      throw <| IO.userError s!"UNSAFE_RESOURCE_FILE: {path}"

/- One compiled-input boundary for loose package sets and embedded resources.
Callers resolve/check the import graph first (resource carriers must stay out of
it). This job carries implementation contents as well as their resolved paths;
serializing its result must not replace that semantic dependency trace. -/
private def fetchVirCompiledSetup
    (mod : Module) (imports : Array Module) : FetchM (Job Lean.ModuleSetup) := do
  -- Meta exports carry the full implementation artifacts and their trace,
  -- including private declarations and postponed IR. Ordinary exports alone
  -- would omit inputs needed by the generator and its invalidation.
  let jobs ← (imports.push mod).mapM fun input => do
    (← input.metaExportInfo.fetch).mapM fun info => do
      addTrace info.allArtsTrace
      return (input.name, info.allArts)
  (Job.collectArray jobs "VIR compiled inputs").mapM fun artifacts => do
    let importArts := artifacts.foldl (init := ({} : Lean.NameMap Lean.ImportArtifacts))
      fun arts (name, paths) => arts.insert name paths
    let setup : Lean.ModuleSetup := { name := mod.name, importArts }
    addLeanTrace
    -- Cache relocation can change paths without changing implementation bytes.
    addPureTrace (Lean.toJson setup).compress "VIR resolved input locations"
    return setup

/-- Internal bridge for repository package producers. Selection and output stay
with the generator; Lake returns executable and full compiled-artifact paths.
This is not an additional application build workflow or public module facet. -/
script virPrepare (args) do
  let noBuild := args.head? == some "--no-build"
  let names := (if noBuild then args.drop 1 else args).toArray
  let pkg ← getRootPackage
  let result ← runBuild (cfg := { noBuild, verbosity := .quiet }) do
    let generator ← vir_irpkg.fetch
    let inputs ← names.mapM fun name => do
      let some mod ← findModule? name.toName
        | error s!"VIR compiled input `{name}` is not Lake-registered"
      (← mod.transImports.fetch).bindM fun imports => fetchVirCompiledSetup mod imports
    generator.bindM fun generator => (Job.collectArray inputs "VIR producer inputs").mapM fun inputs => do
      let setup : Lean.ModuleSetup := {
        name := .anonymous
        importArts := inputs.foldl (init := {}) fun arts setup =>
          setup.importArts.foldl (fun arts name paths => arts.insert name paths) arts }
      let setupPath := pkg.buildDir / "vir/compiled-inputs" /
        s!"{(Hash.ofString (Lean.toJson names).compress).hex}.setup.json"
      let inputTrace ← getTrace
      if !names.isEmpty then
        buildFileUnlessUpToDate' setupPath do
          createParentDirs setupPath
          IO.FS.writeFile setupPath (Lean.toJson setup).compress
        -- The writer replaces the job trace with its file-content trace. Retain
        -- implementation identity even when private edits leave the JSON equal.
        addTrace inputTrace
      return Lean.Json.mkObj [
        ("path", Lean.toJson generator.toString),
        ("setup", if names.isEmpty then .null else Lean.toJson setupPath.toString),
        ("leanPath", Lean.toJson (← getAugmentedLeanPath).toString)]
  IO.println result.compress
  return 0

/-- Internal shared cached result. Public adapters do not repeat IR analysis. -/
module_facet virProgram (mod : Module) : System.FilePath := do
  let generatorJob ← vir_program.fetch
  let inputsJob ← (← mod.transImports.fetch).bindM fun imports =>
    fetchVirCompiledSetup mod imports
  let output := virModuleOutput mod "programs" "virprogram"
  let setupPath := virModuleOutput mod "programs" "setup.json"
  let clientNativeManifest? ← IO.getEnv "VIR_NATIVE_EXTERN_MANIFEST"
  generatorJob.bindM fun generator => inputsJob.mapM fun setup => do
    -- A rejected non-module must not inherit an earlier generation diagnostic.
    let diagnostic := output.addExtension "report.md"
    checkResourceOutput diagnostic
    removeFileIfExists diagnostic
    unless (setup.importArts.find? mod.name).any (·.ir?.isSome) do
      error s!"VIR package input `{mod.name}` requires a `module` header and compiled IR"
    addTrace (← computeTrace generator)
    addPureTrace "virProgram/v1" "VIR compiled program contract"
    addPureTrace mod.name.toString "VIR module"
    addPureTrace (clientNativeManifest?.getD "<unset>") "VIR client-native extern manifest"
    if let some manifest := clientNativeManifest? then
      unless manifest.isEmpty do addTrace (← computeTrace (System.FilePath.mk manifest))
    for path in #[output, setupPath, output.addExtension "report.md",
        output.addExtension "trace", output.addExtension "hash"] do
      checkResourceOutput path
    let inputTrace ← getTrace
    let artifact ← buildArtifactUnlessUpToDate output (ext := "virprogram") do
      createParentDirs output
      removeFileIfExists setupPath
      IO.FS.writeFile setupPath (Lean.toJson setup).compress
      proc {
        cmd := generator.toString
        args := #["build", setupPath.toString, output.toString]
        env := ← getAugmentedEnv }
    -- An artifact-map path is authoritative, not necessarily the conventional output.
    proc { cmd := generator.toString, args := #["verify", artifact.path.toString, mod.name.toString] }
    addTrace inputTrace
    return artifact.path

private def buildVirPackageSetFacet (mod : Module) : FetchM (Job System.FilePath) := do
  let toolJob ← vir_program.fetch
  let programJob ← (mod.facet `virProgram).fetch
  -- The public descriptor must not survive a failed regeneration. Preserve the
  -- original job's diagnostics while giving this adapter a cleanup boundary.
  let programJob := programJob.mapResult fun
    | .ok value state => .ok (Except.ok value) state
    | .error err state => .ok (Except.error err) state
  let packagePath := virModuleOutput mod "module-sets" "irpkg"
  let reportPath := virModuleOutput mod "module-sets" "report.md"
  let descriptorPath := virModuleOutput mod "module-sets" "irpkg-set.json"
  let shardDir := virModuleOutput mod "module-sets" "parts"
  let rootRelativePath := mod.fileName "irpkg"
  let shardRelativeDir := shardDir.fileName.getD shardDir.toString
  let reportRelativePath := mod.fileName "report.md"
  toolJob.bindM fun tool => programJob.mapM fun result => do
    for path in #[descriptorPath, packagePath, reportPath,
        descriptorPath.addExtension "trace", descriptorPath.addExtension "hash"] do
      checkResourceOutput path
    checkResourceDirectory shardDir
    let program ← match result with
      | .ok program => pure program
      | .error err =>
        removeFileIfExists descriptorPath
        removeFileIfExists packagePath
        removeDirAllIfExists shardDir
        removeFileIfExists reportPath
        let diagnostic := (virModuleOutput mod "programs" "virprogram").addExtension "report.md"
        if (← diagnostic.pathExists) then
          proc { cmd := tool.toString, args := #["report", diagnostic.toString, reportPath.toString] }
        throw err
    let args := #[program.toString, mod.name.toString, descriptorPath.toString,
      rootRelativePath, shardRelativeDir, reportRelativePath]
    let checked ← IO.Process.output { cmd := tool.toString, args := #["check"] ++ args }
    if checked.exitCode != 0 then removeFileIfExists descriptorPath
    let inputTrace ← getTrace
    buildFileUnlessUpToDate' descriptorPath do
      removeFileIfExists descriptorPath
      removeDirAllIfExists shardDir
      createParentDirs descriptorPath
      proc { cmd := tool.toString, args := #["install"] ++ args }
    addTrace inputTrace
    return descriptorPath

/--
Build a composable VIR package set from the module's `@[vir_export]` and
`@[vir_startup]` declarations. Reached imported module IR is emitted into
dependency members and the root member owns the public interface manifest.
-/
module_facet vir (mod : Module) : System.FilePath :=
  buildVirPackageSetFacet mod

private def checkQuickstartEmbedding (compiled wrapper : System.FilePath) : ScriptM UInt32 := do
  let ws ← getWorkspace
  let configured ← IO.ofExcept <| Lean.Json.parse
    (← IO.FS.readFile (ws.root.dir / "vir-resources/compatibility.json"))
  let virVersion ← IO.ofExcept <| configured.getObjValAs? Nat "virVersion"
  IO.FS.withTempDir fun dir => do
    let compatibility := dir / "compatibility.json"
    let profile := Lean.Json.mkObj [
      ("leanRevision", Lean.toJson Lean.githash), ("virVersion", Lean.toJson virVersion)]
    IO.FS.writeFile compatibility profile.compress
    let status ← Lake.env wrapper.toString #["build", "QuickstartApp.Program",
      compatibility.toString, compiled.toString, (dir / "quickstart.virres").toString]
    if status != 0 then return status
    let source := dir / "CheckBundle.lean"
    IO.FS.writeFile source
      "import Vir.Resources.Embed\nopen Vir.Resources\n\
      private def embedded : Bundle := include_vir_bundle \"quickstart.virres\"\n\
      #guard embedded.descriptor.kind == .program\n\
      #guard embedded.descriptor.logicalId == \"QuickstartApp.Program\"\n\
      #eval embedded.descriptor.logicalId\n"
    ws.evalLeanFile source

/-- Exercise native compilation, package generation and bindings on the active Lean toolchain. -/
@[test_driver]
script test do
  let (compiled, wrapper) ← runBuild do
    let interfaces ← VirInterfaceReductionTests.fetch
    -- JsonSafeDeriving.lean is evaluated directly below, so build its reader import first.
    let fixtures ← #[`Vir.Compiler.Interface.JsonSafeReader,
      `ModuleSetFixture.InputSelection, `fixtures.HostInterop,
      `CollectionTypeFidelity, `ObjectTypeFidelity, `PromiseTypeFidelity, `BindingApi].mapM fun name => do
      let some mod ← findModule? name | error s!"VIR test module `{name}` not found"
      mod.irArts.fetch
    let some program ← findModule? `QuickstartApp.Program
      | error "VIR quickstart program not found"
    let packageSet ← (program.facet `vir).fetch
    let compiled ← (program.facet `virProgram).fetch
    let wrapper ← vir_resource_program.fetch
    let checks := (interfaces.mix (Job.mixArray fixtures)).mix packageSet
    return (compiled.zipWith Prod.mk wrapper).add checks
  let status ← checkQuickstartEmbedding compiled wrapper
  if status != 0 then return status
  let ws ← getWorkspace
  for file in #["tools/CheckNativeExterns.lean", "tests/packages/PropWriter.lean",
      "tests/packages/JsonSafeDeriving.lean"] do
    let status ← ws.evalLeanFile (ws.root.dir / file)
    if status != 0 then return status
  let importCache := (ws.root.dir / "tests/packages/ImportCache.lean").toString
  for mode in #["module", "host"] do
    let status ← Lake.env (← getLean).toString #["--run", importCache, mode]
    if status != 0 then return status
  Lake.exe `vir_resource_tests

private def splitLintArgs (args : List String) : Except String (Array String × Array String) :=
  go args #[] #[]
where
  -- Forward only options whose arity is known, so each subprocess receives
  -- a module even when an option takes a separate value.
  shortValueOptions := #["-d", "-f", "-o", "-K"]
  valueOptions := shortValueOptions ++ #["--dir", "--file", "--packages", "--linters",
    "--lint-only", "--checks", "--log-level", "--fail-level"]
  flags := #["-q", "-v", "-U", "-R", "-h", "-H", "-J", "--quiet", "--verbose",
    "--update", "--keep-toolchain", "--reconfigure", "--old", "--text", "--json",
    "--allow-empty", "--no-build", "--fail-fast", "--no-cache", "--try-cache", "--rehash",
    "--offline", "--wfail", "--iofail", "--ansi", "--no-ansi", "--help", "--builtin-lint",
    "--builtin-only", "--record-exceptions", "--code-quality"]
  go : List String → Array String → Array String → Except String (Array String × Array String)
    | [], options, modules => .ok (options, modules)
    | "--" :: rest, options, modules =>
      match rest.find? (fun arg => arg.startsWith "-" || arg.all Char.isWhitespace) with
      | some arg => .error s!"expected a lint module after --, got {arg}"
      | none => .ok (options, modules ++ rest.toArray)
    | arg :: rest, options, modules =>
      if valueOptions.contains arg then
        match rest with
        | [] | "--" :: _ => .error s!"missing argument for {arg}"
        | value :: tail => go tail (options.push s!"{arg}={value}") modules
      else if flags.contains arg ||
          valueOptions.any (fun opt => arg.startsWith (opt ++ "=")) ||
          shortValueOptions.any (arg.startsWith ·) then
        go rest (options.push arg) modules
      else if arg.startsWith "-" then
        .error s!"unsupported lint option {arg}"
      else if arg.all Char.isWhitespace then
        .error "expected a nonblank lint module"
      else
        go rest options (modules.push arg)

/-- Run Lake's built-in linters on the default build, or pass modules and options after `lake lint --`. -/
@[lint_driver]
script lint (args) do
  let pkg ← getRootPackage
  let (options, selected) ← IO.ofExcept (splitLintArgs args)
  let mut modules := selected
  if modules.isEmpty then
    for targetName in pkg.defaultTargets do
      if let some lib := pkg.findLeanLib? targetName then
        -- Use the build globs so glob-owned libraries are included.
        modules := modules ++ (← lib.getModuleArray).map (·.name.toString)
      else if let some exe := pkg.findLeanExe? targetName then
        modules := modules.push exe.root.name.toString
  let lake ← getLake
  let lintArgs := #["-d", pkg.dir.toString, "lint", "--builtin-only"] ++ options
  -- Lake retains imported environments until the lint subprocess exits.
  let batchSize := 1
  let mut result := 0
  for start in [0:modules.size:batchSize] do
    let status ← Lake.env lake.toString (lintArgs ++ modules.extract start (start + batchSize))
    if status != 0 then result := status
  return result

-- Browser SDK acquisition

private def virSdkVersion : String := "0.1.0"

/--
Install and verify the Lean-toolchain release of the VIR browser SDK under
the package build directory. The SDK manifest version is checked separately.
-/
package_facet virSdk (pkg : Package) : System.FilePath := do
  let fetcherJob ← vir_fetch_sdk.fetch
  let sdkDir := pkg.buildDir / "vir" / "sdk"
  let manifestPath := sdkDir / "lean-vir-artifact.json"
  let sourceEnv name := (·.filter (!·.isEmpty)) <$> IO.getEnv name
  let archive? ← sourceEnv "VIR_SDK_ARCHIVE"
  let url? ← sourceEnv "VIR_SDK_URL"
  let tag? ← sourceEnv "VIR_SDK_TAG"
  let commit? ← sourceEnv "VIR_SDK_COMMIT"
  let expectCommit? ← sourceEnv "VIR_SDK_EXPECT_COMMIT"
  let repo? ← sourceEnv "VIR_SDK_REPO"
  fetcherJob.mapM fun fetcher => do
    -- Resolve Git identity once, with the same owning-checkout contract used
    -- by runtime acquisition; no import of unbuilt VIR code into Lake config.
    let expectCommit? ← if expectCommit?.isNone && archive?.isNone && url?.isNone &&
        tag?.isNone && commit?.isNone then do
      let revision ← captureProc {
        cmd := fetcher.toString, args := #["--source-revision", pkg.dir.toString] }
      pure (some revision.trimAscii.toString)
    else pure expectCommit?
    let sourceConfig := String.intercalate "\n" [
      s!"archive={archive?.getD ""}",
      s!"url={url?.getD ""}",
      s!"tag={tag?.getD ""}",
      s!"commit={commit?.getD ""}",
      s!"expectCommit={expectCommit?.getD ""}",
      s!"repo={repo?.getD ""}"
    ]
    addTrace (← computeTrace fetcher)
    addPureTrace virSdkVersion "VIR SDK version"
    addPureTrace Lean.versionString "VIR SDK release toolchain"
    addPureTrace sourceConfig "VIR SDK source"
    if let some archive := archive? then
      addTrace (← computeTrace (System.FilePath.mk archive))
    if ← manifestPath.pathExists then
      let verification ← IO.Process.output {
        cmd := fetcher.toString
        args := #["--verify-installed", sdkDir.toString, "--expect-version", virSdkVersion] ++
          (expectCommit?.map (#["--expect-commit", ·])).getD #[]
        env := ← getAugmentedEnv
      }
      if verification.exitCode != 0 then
        IO.FS.removeFile manifestPath
    buildFileUnlessUpToDate' (text := true) manifestPath do
      createParentDirs manifestPath
      proc {
        cmd := fetcher.toString
        args := #["--out", sdkDir.toString] ++
          (expectCommit?.map (#["--expect-commit", ·])).getD #[]
        env := ← getAugmentedEnv
      }
    return manifestPath

/- Embedded resource preparation. These declarations use Lake/Lean only: no
import of an unbuilt VIR implementation into downstream lake configurations. -/

input_file virResourceCompatibility where
  path := "vir-resources/compatibility.json"
  text := true

target virRuntimePack (pkg) : System.FilePath := do
  let tool ← vir_resource_pack.fetch
  tool.mapM fun tool => do
    let plan ← captureProc {
      cmd := tool.toString
      args := #["runtime-plan", pkg.dir.toString] }
    let json ← IO.ofExcept (Lean.Json.parse plan)
    let identity ← IO.ofExcept <| json.getObjVal? "identity"
    let kind ← IO.ofExcept <| identity.getObjValAs? String "kind"
    let expected ← IO.ofExcept <| identity.getObjValAs? String "value"
    let source ← IO.ofExcept <| json.getObjValAs? String "source"
    if !source.startsWith "https://" then
      addTrace (← computeTrace (System.FilePath.mk source))
    addLeanTrace
    let cache := pkg.buildDir / "vir/resources/runtime" / s!"{expected}.virres"
    let stage := pkg.srcDir / ".vir-generated/VirResourceRuntime.virres"
    -- Check the full profile before installation, in the same acquisition pass.
    proc { cmd := tool.toString, args := #["acquire-runtime", kind, expected, source,
      cache.toString, stage.toString] }
    addTrace (← computeTrace stage)
    return stage

/-- The standalone widget shell and the umbrella that also supplies the runtime RPC. -/
lean_lib VirInfoview where
  roots := #[]
  globs := #[.one `Vir.Infoview, .one `Vir.Infoview.Shell, .one `Vir.Infoview.Widget]
  needs := #[virRuntimePack]

/-- Optional server RPC for widgets backed by the embedded runtime. -/
lean_lib VirInfoviewRuntime where
  roots := #[]
  globs := #[.one `Vir.Infoview.Runtime, .one `Vir.Infoview.RuntimeData]
  needs := #[virRuntimePack]

/-- Complete runtime carrier for resource applications. -/
lean_lib VirResourceRuntime where
  roots := #[]
  globs := #[.one `Vir.Resources.Runtime, .one `Vir.Resources.Assets]
  needs := #[virRuntimePack]

private def needsResourcePack (lib : LeanLib) (mod : Module) : Bool :=
  lib.config.needs.any fun
    | .facet (.module name) facet =>
      facet == `virResourcePack && name == mod.name && lib.pkg.keyName == mod.pkg.keyName
    | .packageModuleFacet pkg name facet =>
      facet == `virResourcePack && name == mod.name &&
        (pkg == mod.pkg.keyName || pkg == mod.pkg.baseName)
    | _ => false

/-- One marked module produces one portable resource pack. Its actual Lake
artifact is also materialized as a private input on the Lean library search path. -/
module_facet virResourcePack (mod : Module) : System.FilePath := withCurrPackage mod.pkg do
  -- Enforce this before any cache lookup. Resource runtime capabilities come
  -- from the locked bundle, not an ambient custom native-provider selection.
  if (← IO.getEnv "VIR_NATIVE_EXTERN_MANIFEST").isSome then
    error "VIR_RESOURCE_NATIVE_PROFILE_UNSUPPORTED: unset VIR_NATIVE_EXTERN_MANIFEST; resource programs require the locked runtime profile"
  if needsResourcePack mod.lib mod then
    error s!"VIR resource cycle: program `{mod.name}` belongs to a library needing its own resource pack"
  -- Source-only header traversal precedes compiled jobs, so a program importing
  -- the asset library which needs it fails instead of waiting on its own build.
  let imports ← (← mod.transImports.fetch).await
  for imported in imports do
    if needsResourcePack imported.lib mod then
      error s!"VIR resource cycle: `{mod.name}` imports `{imported.name}` whose library needs its resource pack"
  let program ← (mod.facet `virProgram).fetch
  let profile ← virResourceCompatibility.fetch
  let tool ← vir_resource_program.fetch
  let packTool ← vir_resource_pack.fetch
  tool.bindM fun tool => packTool.bindM fun packTool => profile.bindM fun profile =>
      program.mapM fun program => do
        addPureTrace mod.name "VIR program root"
        addPureTrace "virResourcePack/module-v1" "VIR resource producer contract"
        let output := virModuleOutput mod "resources/programs" "virres"
        for path in #[output, output.addExtension "trace", output.addExtension "hash"] do
          checkResourceOutput path
        let inputTrace ← getTrace
        let artifact ← buildArtifactUnlessUpToDate output (ext := "virres") do
          createParentDirs output
          proc {
            cmd := tool.toString
            args := #["build", mod.name.toString, profile.toString,
              program.toString, output.toString], env := ← getAugmentedEnv }
        let stage := mod.filePath (mod.pkg.leanLibDir / "vir-assets") "virres"
        -- Always repair/verify staging, even when Lake returns a cached artifact
        -- somewhere other than output. No restoration of conventional IR paths.
        discard <| captureProc {
          cmd := packTool.toString
          args := #["stage", profile.toString, artifact.path.toString, stage.toString] }
        addTrace inputTrace
        addTrace (← computeTrace stage)
        return artifact.path
