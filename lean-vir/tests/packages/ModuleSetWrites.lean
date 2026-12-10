/- Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. -/
module

import Vir.GeneratePackage
public meta import Vir.GeneratePackage

meta section
open Lean Vir.GeneratePackage

public unsafe def main (args : List String) : IO Unit := do
  let [mode, directory] := args | throw <| IO.userError "expected mode and output directory"
  let directory := System.FilePath.mk directory
  if mode == "atomic" || mode == "atomic-cache" then
    writeTextFile (directory / (if mode == "atomic-cache" then "report.md" else "text")) "after"
    writeBinFile (directory / (if mode == "atomic-cache" then "package.irpkg" else "binary")) "after".toUTF8
    return
  initSearchPath (← getBuildDir)
  let root := `ModuleSetFixture.Root
  let rootPath := if mode == "portable" then "nested\\root.irpkg" else "nested/root.irpkg"
  let shared := mode.startsWith "shared"
  let shardPath := if mode == "portable" then "nested\\shards" else if shared then "nested" else "nested/shards"
  let packagePath := if mode == "shared-dot" then directory / "." / "nested" / "root.irpkg"
    else directory / "nested" / "root.irpkg"
  let shardDir ← if mode == "shared-relative" then do
      IO.Process.setCurrentDir directory
      pure (System.FilePath.mk "nested/")
    else if mode == "shared-trailing" then
      pure (System.FilePath.mk s!"{directory}/nested/")
    else
      pure (if shared then directory / "nested" else directory / "nested" / "shards")
  let result ← runModuleSet #[{ origin := .module root, mode := .marked }] root
    packagePath (directory / "set.json") shardDir rootPath shardPath
    (directory / "report.md")
    (requiredExports := if mode == "failure" then #[`Missing.required] else #[])
  match result with
  | .ok _ => pure ()
  | .error code => throw <| IO.userError s!"module-set generation failed: {code}"
