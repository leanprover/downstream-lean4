module

public import Lean.Data.Json
public import VirSlicePrettyM.Exports
public import VirSlicePrettyM.Request

/-!
Standalone native-Lean reference oracle for the `prettyM` slice.
Zero VIR or FIR dependency: parses a JSON array of compact `Std.Format`
requests and emits exact rendered text plus ordered style events.

Usage:
  prettyMSliceOracle <requests-json-file> <output-json-file>
-/

public section

open Lean

private def runVector (item : Json) : Except String Json := do
  let name ← item.getObjValAs? String "name"
  let reqJson ← item.getObjVal? "request"
  let req ← VirSlicePrettyM.parseRequestJson reqJson
  let trace := VirSlicePrettyM.prettyFormatTraceRaw req.format req.width req.indent req.column
  .ok <| Json.mkObj [
    ("name", Json.str name),
    ("trace", VirSlicePrettyM.traceToJson trace)
  ]

def main (args : List String) : IO UInt32 := do
  match args with
  | [requestsPath, outputPath] =>
    let raw ← IO.FS.readFile requestsPath
    let json ← match Json.parse raw with
      | .ok j => pure j
      | .error err =>
        IO.eprintln s!"failed to parse requests JSON: {err}"
        return 2
    let arr ← match json.getArr? with
      | .ok a => pure a
      | .error err =>
        IO.eprintln s!"expected top-level JSON array: {err}"
        return 2
    let mut out : Array Json := #[]
    for item in arr do
      match runVector item with
      | .ok row => out := out.push row
      | .error err =>
        IO.eprintln s!"failed to evaluate vector: {err}"
        return 2
    IO.FS.writeFile outputPath (Json.arr out |>.pretty)
    return 0
  | _ =>
    IO.eprintln "usage: prettyMSliceOracle <requests-json-file> <output-json-file>"
    return 2
