module

public import Zip.Native.DeflateDynamic

/-!
Standalone native Lean reference oracle for the `lean-zip` slice.
Zero VIR or FIR dependency: usable identically by both VIR and FIR harnesses.

Usage:
  leanZipSliceOracle <input-file> <level> <output-file>
-/

public section

def main (args : List String) : IO UInt32 := do
  match args with
  | [inputPath, levelText, outputPath] =>
    let some levelNat := levelText.toNat?
      | IO.eprintln s!"invalid level: {levelText}"
        return 2
    if levelNat > 10 then
      IO.eprintln s!"level out of range (0..10): {levelNat}"
      return 2
    let input ← IO.FS.readBinFile inputPath
    let compressed := Zip.Native.Deflate.deflateRaw input levelNat.toUInt8
    IO.FS.writeBinFile outputPath compressed
    return 0
  | _ =>
    IO.eprintln "usage: leanZipSliceOracle <input-file> <level> <output-file>"
    return 2
