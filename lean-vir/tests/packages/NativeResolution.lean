/-
Copyright (c) 2026 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import Vir.GeneratePackage
public meta import Vir.GeneratePackage

meta section

open Lean Lean.IR Vir.GeneratePackage

private def expect (label : String) (ok : Bool) : IO Unit := do
  unless ok do throw <| IO.userError s!"native resolution: {label}"

private def manifest : InterfaceManifest := {
  metadata := {
    generator := "test", packageFormatVersion := 0, manifestVersion := 0,
    leanVersion := "test", leanToolchain := "test", leanGithash := "test", targets := #[] } }

public unsafe def main : IO Unit := do
  let name := `NativeResolution.body
  let empty ← mkEmptyEnvironment
  let decl : Decl := .fdecl name #[] .uint32 .unreachable { maxJp := 0, maxVar := 0 }
  let body := declMapExt.addEntry empty decl
  let index : DeclIndex := {
    sources := #[
      { origin := .module `EmptyInput, env := empty },
      { origin := .module `BodyInput, env := body }]
    clientNativeExternSpecs := #[{ name }] }
  let closure := collectName index name #[`Root, name] {}
  expect "one missing native" (closure.missingExterns.size == 1)
  expect "failure remains blocking" (hasBlockingDiagnostics closure manifest)
  let [missing] := closure.missingExterns.toList
    | throw <| IO.userError "native resolution: missing dependency count"
  let [firstFailure, secondFailure] := missing.resolutionFailures.toList
    | throw <| IO.userError "native resolution: both input failures must be retained"
  expect "first failure origin" (firstFailure.origin == .module `EmptyInput)
  expect "second failure origin" (secondFailure.origin == .module `BodyInput)
  -- A single failed package may report several independent kinds of blocker.
  let mixed := { closure with
    missingDecls := #[{ name := `Missing, path := #[`Root, `Missing] }]
    unsupportedInitGlobals := #[{ name := `InitGlobal, path := #[`Root, `InitGlobal] }] }
  let diagnosed := { manifest with
    diagnostics := #[{ name := `Root, source := "source", reason := "reason" }] }
  match (packageBlockingDiagnostics mixed diagnosed).toList with
  | [.missingDeclaration d, .missingNativeExtern n, .unsupportedInitGlobal g, .packageDiagnostic p] =>
      expect "ordered blockers retain paths and provenance" <|
        d.path == #[`Root, `Missing] && n.name == name && n.resolutionFailures.size == 2 &&
        g.name == `InitGlobal && p.name == `Root && p.source == "source" && p.reason == "reason"
  | _ => throw <| IO.userError "native resolution: missing or reordered blockers"
  let report := reportFor "test" closure manifest
  for fragment in ["EmptyInput", "no Lean IR declaration found", "BodyInput",
      "no standard C extern symbol found", "Root -> NativeResolution.body"] do
    expect s!"report retains {fragment}" ((report.splitOn fragment).length > 1)
  printBlockingDiagnostics closure manifest

  -- A live document keeps its actual origin, rather than a synthetic module path.
  let snapshot := { index with sources := #[{
    origin := .snapshot "unsaved.lean" `LiveInput, env := body }] }
  let snapshotClosure := collectName snapshot name #[name] {}
  let snapshotReport := reportFor "test" snapshotClosure manifest
  expect "live input provenance" ((snapshotReport.splitOn "unsaved.lean").length > 1)

  -- Missing IR in an earlier input must not hide a later success. The first
  -- successful environment still supplies the ABI; later inputs cannot replace it.
  let later := declMapExt.addEntry empty <|
    .fdecl name #[] .object .unreachable { maxJp := 0, maxVar := 0 }
  let spec : NativeExternSpec := { name, symbolOverride? := some "native_resolution_body" }
  let selected := { index with
    sources := index.sources.push { origin := .module `LaterInput, env := later }
    clientNativeExternSpecs := #[spec]
    localDecls := ({} : NameMap LoadedDecl).insert name { source := "ordinary body", decl } }
  match selected.resolveNativeExtern spec with
  | .error _ => throw <| IO.userError "native resolution: later input did not resolve"
  | .ok ext =>
      expect "first successful ABI preserved" (ext.resultType == .uint32)
      expect "selected symbol preserved" (ext.symbol == "native_resolution_body")
  let selectedClosure := collectName selected name #[name] {}
  expect "resolved native collected" (selectedClosure.externs.size == 1)
  expect "native selection precedes local body" selectedClosure.decls.isEmpty
  expect "failed attempts discarded after success" selectedClosure.missingExterns.isEmpty

  -- Exercise a real imported native declaration too: an earlier visible body
  -- without extern metadata must not hide its later owning environment.
  let imported ← loadDeclIndex #[{ origin := .module `Init, mode := .explicit #[`Nat.add] }]
  let plainAdd := declMapExt.addEntry empty <|
    .fdecl `Nat.add #[] .uint32 .unreachable { maxJp := 0, maxVar := 0 }
  let imported := { imported with sources := (#[
    { origin := .module `EarlierInput, env := plainAdd }] : Array DeclSource) ++ imported.sources }
  match imported.resolveNativeExtern { name := `Nat.add } with
  | .error _ => throw <| IO.userError "native resolution: imported native did not resolve"
  | .ok ext => expect "imported C symbol preserved" (ext.symbol == "lean_nat_add")

  let unknown := collectName {} `Lean.unknownNative #[`Root, `Lean.unknownNative] {}
  expect "unregistered native remains missing" (unknown.missingExterns.size == 1)
  match (packageBlockingDiagnostics unknown manifest).toList with
  | [.missingNativeExtern dependency] =>
      expect "blocking diagnostic keeps native declaration identity" <|
        dependency.name == `Lean.unknownNative
  | _ => throw <| IO.userError "native resolution: structured missing-native blocker was not retained"
  let [unregistered] := unknown.missingExterns.toList
    | throw <| IO.userError "native resolution: unregistered dependency count"
  expect "unselected dependency has no synthetic resolution attempts"
    unregistered.resolutionFailures.isEmpty
  expect "empty input selection fails" <|
    match ({} : DeclIndex).resolveNativeExtern spec with
    | .error failures => failures.isEmpty
    | .ok _ => false
  IO.println "native resolution provenance, live input, recovery and precedence checks passed"
