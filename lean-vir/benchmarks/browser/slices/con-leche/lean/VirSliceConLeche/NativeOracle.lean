module

public import VirSliceConLeche.Check

/-!
Standalone native Lean reference oracle for the `con-leche` slice.
Zero VIR or FIR dependency: usable identically by both VIR and FIR harnesses.

Usage:
  conLecheSliceOracle <input-ndjson> <output-json-file>
-/

public section

def main (args : List String) : IO UInt32 := do
  match args with
  | [inputPath, outputPath] =>
    let bytes ← IO.FS.readBinFile inputPath
    let code := VirSliceConLeche.checkNdjsonCode bytes
    IO.FS.writeFile outputPath (VirSliceConLeche.canonicalVerdictJson code)
    return 0
  | _ =>
    IO.eprintln "usage: conLecheSliceOracle <input-ndjson> <output-json-file>"
    return 2
