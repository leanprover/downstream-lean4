/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Emilio J. Gallego Arias
-/

import Lake
import Vir.NativePayload
import Vir.Package.Format
import Vir.Release

open Lean
open System

namespace Vir.FetchSdk

def sdkVersion : String := "0.1.0"

structure Options where
  out : FilePath := "web/public/vendor/lean-vir"
  archive? : Option String := none
  url? : Option String := none
  tag? : Option String := none
  commit? : Option String := none
  expectCommit? : Option String := none
  expectVersion : String := sdkVersion
  artifactName : String := "lean-vir-sdk"
  repo? : Option String := none
  verifyInstalled : Bool := false

def usage : String :=
  "usage: lake exe lean_vir/vir_fetch_sdk [--out DIR] [--archive FILE | --url URL | --tag TAG | --commit SHA [--repo OWNER/REPO]]\n" ++
  "       lake exe lean_vir/vir_fetch_sdk --verify-installed DIR [--expect-version VERSION] [--expect-commit SHA]\n\n" ++
  "Installs a lean-vir-sdk.tar.gz archive into DIR and verifies lean-vir-artifact.json checksums.\n\n" ++
  s!"The default source is Lean-aligned release {Vir.Release.tag}. Use --expect-version VERSION or --expect-commit SHA to reject a mismatched SDK.\n\n" ++
  "Environment fallbacks: VIR_SDK_ARCHIVE, VIR_SDK_URL, VIR_SDK_TAG, VIR_SDK_COMMIT, VIR_SDK_EXPECT_COMMIT, VIR_SDK_REPO."

partial def parseArgs (args : List String) (opts : Options := {}) : Except String Options :=
  match args with
  | [] => .ok opts
  | "--out" :: value :: rest => parseArgs rest { opts with out := FilePath.mk value }
  | "--archive" :: value :: rest => parseArgs rest { opts with archive? := some value }
  | "--url" :: value :: rest => parseArgs rest { opts with url? := some value }
  | "--tag" :: value :: rest => parseArgs rest { opts with tag? := some value }
  | "--commit" :: value :: rest => parseArgs rest { opts with commit? := some value }
  | "--expect-commit" :: value :: rest => parseArgs rest { opts with expectCommit? := some value }
  | "--expect-version" :: value :: rest => parseArgs rest { opts with expectVersion := value }
  | "--artifact-name" :: value :: rest => parseArgs rest { opts with artifactName := value }
  | "--repo" :: value :: rest => parseArgs rest { opts with repo? := some value }
  | "--verify-installed" :: value :: rest =>
      parseArgs rest { opts with out := FilePath.mk value, verifyInstalled := true }
  | "--help" :: _ => .error usage
  | "-h" :: _ => .error usage
  | arg :: _ => .error s!"unknown argument: {arg}\n\n{usage}"

inductive Source where
  | archive (path : String)
  | url (url : String)
  | commit (repo sha : String)

private def nonemptyEnv (name : String) : IO (Option String) :=
  (·.filter (!·.isEmpty)) <$> IO.getEnv name

def redactCommandArgs (args : Array String) : Array String :=
  args.map fun arg =>
    if arg.startsWith "Authorization:" then
      "Authorization: <redacted>"
    else
      arg

def run (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := cmd, args := args }
  if out.exitCode != 0 then
    let stderr := out.stderr.trimAscii.toString
    let stdout := out.stdout.trimAscii.toString
    let detail :=
      if stderr.isEmpty then stdout else stderr
    let displayArgs := redactCommandArgs args
    throw <| IO.userError s!"{cmd} {String.intercalate " " displayArgs.toList} failed ({out.exitCode}): {detail}"
  return out.stdout.trimAscii.toString

def jsonField (json : Json) (field : String) (read : Json → Except String α) : IO α := do
  match json.getObjVal? field >>= read with
  | .ok value => pure value
  | .error err => throw <| IO.userError s!"invalid lean-vir-artifact.json field `{field}`: {err}"

def readJsonFile (path : FilePath) : IO Json := do
  let text ← IO.FS.readFile path
  match Json.parse text with
  | .ok json => pure json
  | .error err => throw <| IO.userError s!"failed to parse {path}: {err}"

def sourceFromOptions (opts : Options) : IO Source := do
  let repo := (opts.repo? <|> (← nonemptyEnv "VIR_SDK_REPO")).getD "leanprover/lean-vir"
  let release (tag : String) :=
    Source.url s!"https://github.com/{repo}/releases/download/{tag}/lean-vir-sdk.tar.gz"
  if let some archive := opts.archive? then return .archive archive
  if let some url := opts.url? then return .url url
  if let some tag := opts.tag? then return release tag
  if let some commit := opts.commit? then return .commit repo commit
  if let some archive ← nonemptyEnv "VIR_SDK_ARCHIVE" then return .archive archive
  if let some url ← nonemptyEnv "VIR_SDK_URL" then return .url url
  if let some tag ← nonemptyEnv "VIR_SDK_TAG" then return release tag
  if let some commit ← nonemptyEnv "VIR_SDK_COMMIT" then return .commit repo commit
  return release Vir.Release.tag

def expectedCommitFromOptions (opts : Options) : IO (Option String) := do
  match opts.expectCommit? with
  | some commit => return some commit
  | none =>
      match opts.commit? with
      | some commit => return some commit
      | none =>
          match (← nonemptyEnv "VIR_SDK_EXPECT_COMMIT") with
          | some commit => return some commit
          | none => nonemptyEnv "VIR_SDK_COMMIT"

def githubToken? : IO (Option String) := do
  match (← nonemptyEnv "GITHUB_TOKEN") with
  | some token => return some token
  | none =>
      try
        let token ← run "gh" #["auth", "token"]
        let token := token.trimAscii.toString
        if token.isEmpty then
          return none
        else
          return some token
      catch _ =>
        return none

def needsGitHubAuthentication (url : String) : Bool :=
  url.startsWith "https://api.github.com/"

def fetchUrl (url : String) (dest : FilePath) : IO Unit := do
  let mut headers := #["Accept: application/vnd.github+json",
    "X-GitHub-Api-Version: 2022-11-28"]
  if needsGitHubAuthentication url then
    if let some token ← githubToken? then
      headers := headers.push s!"Authorization: Bearer {token}"
  let downloaded ← (Lake.download url dest headers).toBaseIO
  if downloaded.isNone then
    throw <| IO.userError s!"failed to download SDK from {url}"

private def findCommitArtifactUrl
    (repo artifactName commit : String) (listingPath : FilePath) : IO String := do
  let pageSize := 100
  let mut page := 1
  let mut found? : Option (String × String) := none
  let mut sawExpired := false
  repeat
    let listUrl :=
      s!"https://api.github.com/repos/{repo}/actions/artifacts?name={artifactName}&per_page={pageSize}&page={page}"
    fetchUrl listUrl listingPath
    let listing ← readJsonFile listingPath
    let artifacts ← jsonField listing "artifacts" Json.getArr?
    for artifact in artifacts do
      unless (← jsonField artifact "name" Json.getStr?) == artifactName do continue
      let headSha? :=
        (artifact.getObjVal? "workflow_run" >>= (·.getObjVal? "head_sha") >>= Json.getStr?).toOption
      unless headSha? == some commit do continue
      if ← jsonField artifact "expired" Json.getBool? then
        sawExpired := true
        continue
      -- GitHub's UTC timestamps sort chronologically in their wire format.
      let created ← jsonField artifact "created_at" Json.getStr?
      if let some (current, _) := found? then
        if created <= current then continue
      found? := some (created, ← jsonField artifact "archive_download_url" Json.getStr?)
    let total ← jsonField listing "total_count" Json.getNat?
    if artifacts.size < pageSize || page * pageSize >= total then break
    page := page + 1
  match found? with
  | some (_, url) => return url
  | none =>
      if sawExpired then
        throw <| IO.userError s!"GitHub Actions artifact `{artifactName}` for commit {commit} has expired"
      throw <| IO.userError s!"no GitHub Actions artifact `{artifactName}` found for commit {commit} in {repo}"

private def fetchCommitArchive
    (repo artifactName commit : String) (tmpRoot dest : FilePath) : IO Unit := do
  let listingPath := tmpRoot / "artifacts.json"
  let zipPath := tmpRoot / "artifact.zip"
  let unpackDir := tmpRoot / "artifact"
  let downloadUrl ← findCommitArtifactUrl repo artifactName commit listingPath
  fetchUrl downloadUrl zipPath
  IO.FS.createDirAll unpackDir
  discard <| run "unzip" #["-q", zipPath.toString, "-d", unpackDir.toString]
  let archive := unpackDir / "lean-vir-sdk.tar.gz"
  unless (← archive.pathExists) do
    throw <| IO.userError s!"GitHub Actions artifact `{artifactName}` did not contain lean-vir-sdk.tar.gz"
  IO.FS.rename archive dest

def verifySdkFiles (sdkDir : FilePath) (manifest : Json) : IO Unit := do
  let files ← jsonField manifest "files" Json.getArr?
  let entries ← files.mapM fun file => do
    let relPath ← jsonField file "path" Json.getStr?
    let expected ← jsonField file "sha256" Json.getStr?
    return (relPath, expected)
  for (relPath, expected) in entries do
    let actual ← Vir.NativePayload.sha256File (sdkDir / FilePath.mk relPath)
    if actual != expected then
      throw <| IO.userError s!"checksum mismatch for {relPath}: expected {expected}, got {actual}"

def verifyInstalledSdk
    (sdkDir : FilePath)
    (expectVersion : String)
    (expectCommit? : Option String) : IO Unit := do
  let manifestPath := sdkDir / "lean-vir-artifact.json"
  let manifest ← readJsonFile manifestPath
  let name ← jsonField manifest "name" Json.getStr?
  if name != "lean-vir-sdk" then
    throw <| IO.userError s!"expected SDK manifest name `lean-vir-sdk`, got `{name}`"
  let version ← jsonField manifest "version" Json.getStr?
  if version != expectVersion then
    throw <| IO.userError s!"SDK version mismatch: expected {expectVersion}, got {version}"
  let abi ← jsonField manifest "runtimeAbiVersion" Json.getNat?
  if abi != Vir.GeneratePackage.currentRuntimeAbiVersion then
    throw <| IO.userError s!"unsupported SDK runtime ABI version: {abi}"
  let actualCommit ← jsonField manifest "gitCommit" Json.getStr?
  if actualCommit.isEmpty then
    throw <| IO.userError "SDK manifest gitCommit must not be empty"
  if let some expectCommit := expectCommit? then
    if actualCommit != expectCommit then
      throw <| IO.userError s!"SDK commit mismatch: expected {expectCommit}, got {actualCommit}"
  verifySdkFiles sdkDir manifest

def installArchive
    (archive : FilePath)
    (outDir : FilePath)
    (expectVersion : String)
    (expectCommit? : Option String) : IO Unit := do
  Vir.NativePayload.withSiblingDirectory outDir fun tmpRoot => do
    let unpackDir := tmpRoot / "unpack"
    let sdkDir := unpackDir / "lean-vir-sdk"
    IO.FS.createDirAll unpackDir
    discard <| run "tar" #["-xzf", archive.toString, "-C", unpackDir.toString]
    let verified ← Vir.NativePayload.verifyDirectory sdkDir fun sdkDir =>
      verifyInstalledSdk sdkDir expectVersion expectCommit?
    Vir.NativePayload.promote outDir verified

def runMain (args : List String) : IO UInt32 := do
  if let ["--source-revision", root] := args then
    try
      IO.println (← Vir.Release.sourceRevision root "VIR_SDK_ARCHIVE")
      return 0
    catch error =>
      IO.eprintln s!"error: {error}"
      return 1
  match parseArgs args with
  | .error err =>
      IO.eprintln err
      return if err == usage then (0 : UInt32) else (2 : UInt32)
  | .ok opts => do
      try
        let expectCommit? ← expectedCommitFromOptions opts
        if opts.verifyInstalled then
          verifyInstalledSdk opts.out opts.expectVersion expectCommit?
          IO.println s!"verified {opts.out}"
          return (0 : UInt32)
        let install archive := installArchive archive opts.out opts.expectVersion expectCommit?
        let downloadAndInstall fetch := Vir.NativePayload.withSiblingDirectory opts.out fun tmpRoot => do
          let archive := tmpRoot / "lean-vir-sdk.tar.gz"
          fetch tmpRoot archive
          install archive
        match ← sourceFromOptions opts with
        | .archive path => install (FilePath.mk path)
        | .url url =>
            IO.println s!"downloading {url}"
            downloadAndInstall fun _ archive => fetchUrl url archive
        | .commit repo commit =>
            IO.println s!"downloading GitHub Actions artifact {opts.artifactName} for {repo}@{commit}"
            downloadAndInstall (fetchCommitArchive repo opts.artifactName commit)
        IO.println s!"installed {opts.out}"
        return (0 : UInt32)
      catch error =>
        IO.eprintln s!"error: {error}"
        return (1 : UInt32)

end Vir.FetchSdk

unsafe def main (args : List String) : IO UInt32 :=
  Vir.FetchSdk.runMain args
