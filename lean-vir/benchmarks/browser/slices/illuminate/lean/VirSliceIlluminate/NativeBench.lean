module

public import VirSliceIlluminate.Scenes

/-!
Native Lean steady-state benchmark executable over unmodified upstream
`leanprover/illuminate` via `VirSliceIlluminate.renderSceneSvg`.

Measures pure `renderSceneSvg sceneId count` execution with `IO.monoNanosNow`
while verifying every repeat equals repeat 1 outside the timed bracket.
-/

public section

private def usage : String :=
  "usage: illuminateSliceBench --scene <0|1|2> --count <N> [--out-bytes FILE] [--warmup W] [--repeats R] [--steady-only]"

private structure Config where
  sceneId : Option Nat := none
  count : Option Nat := none
  outBytesPath : Option String := none
  warmup : Nat := 2
  repeats : Nat := 5
  steadyOnly : Bool := false

private def parseArgs (args : List String) : IO Config := do
  let rec go (rest : List String) (cfg : Config) : IO Config := do
    match rest with
    | [] => pure cfg
    | "--scene" :: s :: tl =>
      match s.toNat? with
      | some n => go tl { cfg with sceneId := some n }
      | none => throw <| IO.userError s!"invalid scene: {s}"
    | "--count" :: c :: tl =>
      match c.toNat? with
      | some n => go tl { cfg with count := some n }
      | none => throw <| IO.userError s!"invalid count: {c}"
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
  if cfg.sceneId.isNone then
    throw <| IO.userError s!"missing --scene\n{usage}"
  if cfg.count.isNone then
    throw <| IO.userError s!"missing --count\n{usage}"
  pure cfg

private def formatNatArray (xs : Array Nat) : String :=
  "[" ++ String.intercalate "," (xs.toList.map toString) ++ "]"

def main (args : List String) : IO Unit := do
  let cfg ← parseArgs args
  let sceneId := cfg.sceneId.get!
  let count := cfg.count.get!

  let mut lastOut : String := ""
  for _ in [:cfg.warmup] do
    lastOut := VirSliceIlluminate.renderSceneSvg sceneId count

  if cfg.steadyOnly then
    let t0 ← IO.monoNanosNow
    let mut checksum : Nat := 0
    for _ in [:cfg.repeats] do
      let out := VirSliceIlluminate.renderSceneSvg sceneId count
      checksum := checksum + out.utf8ByteSize
      lastOut := out
    let t1 ← IO.monoNanosNow
    if cfg.repeats == 0 && cfg.warmup == 0 then
      lastOut := VirSliceIlluminate.renderSceneSvg sceneId count
    if let some outPath := cfg.outBytesPath then
      IO.FS.writeFile outPath lastOut
    IO.println s!"\{\"mode\":\"steady-only\",\"outputBytes\":{lastOut.utf8ByteSize},\"repeats\":{cfg.repeats},\"totalNs\":{t1 - t0},\"checksum\":{checksum}}"
  else
    let mut samplesNs : Array Nat := Array.mkEmpty cfg.repeats
    let mut firstOut : Option String := none
    let mut allRepeatsEqual : Bool := true
    for _ in [:cfg.repeats] do
      let t0 ← IO.monoNanosNow
      let out := VirSliceIlluminate.renderSceneSvg sceneId count
      let t1 ← IO.monoNanosNow
      samplesNs := samplesNs.push (t1 - t0)
      match firstOut with
      | none => firstOut := some out
      | some expected =>
        if out != expected then
          allRepeatsEqual := false
      lastOut := out
    if cfg.repeats == 0 then
      lastOut := VirSliceIlluminate.renderSceneSvg sceneId count
    if let some outPath := cfg.outBytesPath then
      IO.FS.writeFile outPath lastOut
    IO.println s!"\{\"mode\":\"samples\",\"outputBytes\":{lastOut.utf8ByteSize},\"warmup\":{cfg.warmup},\"repeats\":{cfg.repeats},\"allRepeatsEqual\":{allRepeatsEqual},\"samplesNs\":{formatNatArray samplesNs}}"
