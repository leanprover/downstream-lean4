module

public import VirSliceConLeche.Check

/-!
Native Lean steady-state benchmark executable over unmodified upstream
`leanprover/con-leche` via `VirSliceConLeche.checkNdjsonCode`.

Warms `ConLeche.Frontend.builtinPreludeE` once before timing (matching VIR and
FIR steady-state boundaries), then measures pure `checkNdjsonCode input`
execution with `IO.monoNanosNow` while verifying every repeat returns the exact
same verdict code outside the timed bracket.
-/

public section

private def usage : String :=
  "usage: conLecheSliceBench --input FILE [--out-bytes FILE] [--warmup W] [--repeats R] [--steady-only]"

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
  let input ← IO.FS.readBinFile cfg.inputPath

  -- Force one-time builtinPreludeE initialization before timing (matching VIR & FIR steady-state).
  let preludeCheck := VirSliceConLeche.checkNdjsonCode ByteArray.empty
  if preludeCheck > 3 then
    throw <| IO.userError s!"unexpected prelude warmup verdict: {preludeCheck}"

  let mut lastCode : UInt32 := 0
  for _ in [:cfg.warmup] do
    lastCode := VirSliceConLeche.checkNdjsonCode input

  if cfg.steadyOnly then
    let t0 ← IO.monoNanosNow
    let mut checksum : Nat := 0
    for _ in [:cfg.repeats] do
      let code := VirSliceConLeche.checkNdjsonCode input
      checksum := checksum + code.toNat
      lastCode := code
    let t1 ← IO.monoNanosNow
    if cfg.repeats == 0 && cfg.warmup == 0 then
      lastCode := VirSliceConLeche.checkNdjsonCode input
    if let some outPath := cfg.outBytesPath then
      IO.FS.writeFile outPath (VirSliceConLeche.canonicalVerdictJson lastCode)
    IO.println s!"\{\"mode\":\"steady-only\",\"inputBytes\":{input.size},\"verdict\":{lastCode.toNat},\"label\":\"{VirSliceConLeche.verdictLabel lastCode}\",\"repeats\":{cfg.repeats},\"totalNs\":{t1 - t0},\"checksum\":{checksum}}"
  else
    let mut samplesNs : Array Nat := Array.mkEmpty cfg.repeats
    let mut firstCode : Option UInt32 := none
    let mut allRepeatsEqual : Bool := true
    for _ in [:cfg.repeats] do
      let t0 ← IO.monoNanosNow
      let code := VirSliceConLeche.checkNdjsonCode input
      let t1 ← IO.monoNanosNow
      samplesNs := samplesNs.push (t1 - t0)
      match firstCode with
      | none => firstCode := some code
      | some expected =>
        if code != expected then
          allRepeatsEqual := false
      lastCode := code
    if cfg.repeats == 0 then
      lastCode := VirSliceConLeche.checkNdjsonCode input
    if let some outPath := cfg.outBytesPath then
      IO.FS.writeFile outPath (VirSliceConLeche.canonicalVerdictJson lastCode)
    IO.println s!"\{\"mode\":\"samples\",\"inputBytes\":{input.size},\"verdict\":{lastCode.toNat},\"label\":\"{VirSliceConLeche.verdictLabel lastCode}\",\"warmup\":{cfg.warmup},\"repeats\":{cfg.repeats},\"allRepeatsEqual\":{allRepeatsEqual},\"samplesNs\":{formatNatArray samplesNs}}"
