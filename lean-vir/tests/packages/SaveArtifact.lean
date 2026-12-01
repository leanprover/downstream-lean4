/- Copyright (c) 2026 Lean FRO LLC. Released under Apache 2.0. -/
import Lake.Build.Common

-- Exercise the pinned Lake cache's actual chmod + hardlink behavior.
def main (args : List String) : IO Unit := do
  let [cache, path] := args | throw <| IO.userError "expected cache and artifact paths"
  let path := System.FilePath.mk path
  let artifact ← (Lake.Cache.mk cache).saveArtifact path (path.extension.getD "artifact")
  IO.println artifact.path
