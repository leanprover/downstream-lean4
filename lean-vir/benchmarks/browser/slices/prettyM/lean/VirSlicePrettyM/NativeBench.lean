module

public import Lean.Data.Json
public import VirSlicePrettyM.Exports
public import VirSlicePrettyM.Request

/-!
Native Lean steady-state benchmark & oracle executable over `Std.Format.prettyM`
via `VirSlicePrettyM.prettyFormatTraceRaw`.

Parses the compact `Std.Format` JSON request ONCE outside the timed loop, then
measures pure `prettyFormatTraceRaw` execution with `IO.monoNanosNow` while
verifying every repeat equals repeat 1 outside the timed bracket.
-/

public section

open Lean

private def usage : String :=
  "usage: prettyMSliceBench --input FILE [--out-bytes FILE] [--warmup W] [--repeats R] [--steady-only]"

private structure Config where
  inputPath : String := ""
  outBytesPath : Option String := none
  warmup : Nat := 2
  repeats : Nat := 5
  steadyOnly : Bool := false

private def parseArgs (args : List String) : IO Config := do
  let rec go (rest : List String) (cfg : Config) : IO Config := do
    match rest with
    | [] => pure cfg
    | "--input" :: path :: tl => go tl { cfg with inputPath := path }
    | "--out-bytes" :: path :: tl => go tl { cfg with outBytesPath := some path }
    | "--warmup" :: w :: tl =>
      match w.toNat? with
      | some n => go tl { cfg with warmup := n }
      | none => throw <| IO.userError s!"invalid warmup: {w}"
    | "--repeats" :: r :: tl =>
      match r.toNat? with
      | some n => go tl { cfg with repeats := n }
      | none => throw <| IO.userError s!"invalid repeats: {r}"
    | "--steady-only" :: tl => go tl { cfg with steadyOnly := true }
    | flag :: _ => throw <| IO.userError s!"unknown or incomplete argument: {flag}\n{usage}"
  let cfg ← go args {}
  if cfg.inputPath.isEmpty then
    throw <| IO.userError s!"missing --input\n{usage}"
  pure cfg

private def formatNatArray (xs : Array Nat) : String :=
  "[" ++ String.intercalate "," (xs.toList.map toString) ++ "]"

def main (args : List String) : IO Unit := do
  let cfg ← parseArgs args
  let raw ← IO.FS.readFile cfg.inputPath
  let json ← match Json.parse raw with
    | .ok j => pure j
    | .error err => throw <| IO.userError s!"failed to parse request JSON: {err}"
  let req ← match VirSlicePrettyM.parseRequestJson json with
    | .ok r => pure r
    | .error err => throw <| IO.userError err

  let mut lastOut : VirSlicePrettyM.PrettyTrace := { text := "", eventsRev := [] }
  for _ in [:cfg.warmup] do
    lastOut := VirSlicePrettyM.prettyFormatTraceRaw req.format req.width req.indent req.column

  if cfg.steadyOnly then
    let t0 ← IO.monoNanosNow
    let mut checksum : Nat := 0
    for _ in [:cfg.repeats] do
      let out := VirSlicePrettyM.prettyFormatTraceRaw req.format req.width req.indent req.column
      checksum := checksum + out.text.utf8ByteSize
      lastOut := out
    let t1 ← IO.monoNanosNow
    if cfg.repeats == 0 && cfg.warmup == 0 then
      lastOut := VirSlicePrettyM.prettyFormatTraceRaw req.format req.width req.indent req.column
    if let some outPath := cfg.outBytesPath then
      IO.FS.writeFile outPath (VirSlicePrettyM.traceToJson lastOut |>.compress)
    IO.println s!"\{\"mode\":\"steady-only\",\"outputTextBytes\":{lastOut.text.utf8ByteSize},\"eventCount\":{lastOut.eventsRev.length},\"repeats\":{cfg.repeats},\"totalNs\":{t1 - t0},\"checksum\":{checksum}}"
  else
    let mut samplesNs : Array Nat := Array.mkEmpty cfg.repeats
    let mut firstOut : Option VirSlicePrettyM.PrettyTrace := none
    let mut allRepeatsEqual : Bool := true
    for _ in [:cfg.repeats] do
      let t0 ← IO.monoNanosNow
      let out := VirSlicePrettyM.prettyFormatTraceRaw req.format req.width req.indent req.column
      let t1 ← IO.monoNanosNow
      samplesNs := samplesNs.push (t1 - t0)
      match firstOut with
      | none => firstOut := some out
      | some expected =>
        if out != expected then
          allRepeatsEqual := false
      lastOut := out
    if cfg.repeats == 0 then
      lastOut := VirSlicePrettyM.prettyFormatTraceRaw req.format req.width req.indent req.column
    if let some outPath := cfg.outBytesPath then
      IO.FS.writeFile outPath (VirSlicePrettyM.traceToJson lastOut |>.compress)
    IO.println s!"\{\"mode\":\"samples\",\"outputTextBytes\":{lastOut.text.utf8ByteSize},\"eventCount\":{lastOut.eventsRev.length},\"warmup\":{cfg.warmup},\"repeats\":{cfg.repeats},\"allRepeatsEqual\":{allRepeatsEqual},\"samplesNs\":{formatNatArray samplesNs}}"
