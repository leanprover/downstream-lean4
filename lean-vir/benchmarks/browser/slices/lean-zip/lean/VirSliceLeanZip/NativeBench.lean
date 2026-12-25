module

public import Zip.Native.DeflateDynamic

/-!
Native Lean steady-state benchmark & oracle executable over unmodified upstream
`Zip.Native.Deflate.deflateRaw`.

Measures pure compression time in-process with `IO.monoNanosNow` (excluding
process startup and file I/O) while writing exact compressed bytes when
`--out-bytes PATH` is provided so callers always verify parity.
-/

public section

private def usage : String :=
  "usage: leanZipSliceBench --input FILE --level N [--out-bytes FILE] [--warmup W] [--repeats R] [--steady-only]"

private structure Config where
  inputPath : String := ""
  level : UInt8 := 6
  outBytesPath : Option String := none
  warmup : Nat := 2
  repeats : Nat := 5
  steadyOnly : Bool := false

private def parseArgs (args : List String) : IO Config := do
  let rec go (rest : List String) (cfg : Config) : IO Config := do
    match rest with
    | [] => pure cfg
    | "--input" :: path :: tl => go tl { cfg with inputPath := path }
    | "--level" :: lvl :: tl =>
      match lvl.toNat? with
      | some n =>
        if n >= 1 && n <= 10 then go tl { cfg with level := n.toUInt8 }
        else throw <| IO.userError s!"invalid level {lvl}: expected 1..10"
      | none => throw <| IO.userError s!"invalid level: {lvl}"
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
  let mut lastOut : ByteArray := ByteArray.empty

  -- Warmup iterations (never timed)
  for _ in [:cfg.warmup] do
    lastOut := Zip.Native.Deflate.deflateRaw input cfg.level

  if cfg.steadyOnly then
    let t0 ← IO.monoNanosNow
    let mut checksum : Nat := 0
    for _ in [:cfg.repeats] do
      let out := Zip.Native.Deflate.deflateRaw input cfg.level
      checksum := checksum + out.size
      lastOut := out
    let t1 ← IO.monoNanosNow
    if cfg.repeats == 0 && cfg.warmup == 0 then
      lastOut := Zip.Native.Deflate.deflateRaw input cfg.level
    if let some outPath := cfg.outBytesPath then
      IO.FS.writeBinFile outPath lastOut
    IO.println s!"\{\"mode\":\"steady-only\",\"inputBytes\":{input.size},\"outputBytes\":{lastOut.size},\"repeats\":{cfg.repeats},\"totalNs\":{t1 - t0},\"checksum\":{checksum}}"
  else
    let mut samplesNs : Array Nat := Array.mkEmpty cfg.repeats
    let mut firstOut : Option ByteArray := none
    let mut allRepeatsEqual : Bool := true
    for _ in [:cfg.repeats] do
      let t0 ← IO.monoNanosNow
      let out := Zip.Native.Deflate.deflateRaw input cfg.level
      let t1 ← IO.monoNanosNow
      samplesNs := samplesNs.push (t1 - t0)
      match firstOut with
      | none => firstOut := some out
      | some expected =>
        if out.data != expected.data then
          allRepeatsEqual := false
      lastOut := out
    if cfg.repeats == 0 then
      lastOut := Zip.Native.Deflate.deflateRaw input cfg.level
    if let some outPath := cfg.outBytesPath then
      IO.FS.writeBinFile outPath lastOut
    IO.println s!"\{\"mode\":\"samples\",\"inputBytes\":{input.size},\"outputBytes\":{lastOut.size},\"warmup\":{cfg.warmup},\"repeats\":{cfg.repeats},\"allRepeatsEqual\":{allRepeatsEqual},\"samplesNs\":{formatNatArray samplesNs}}"
