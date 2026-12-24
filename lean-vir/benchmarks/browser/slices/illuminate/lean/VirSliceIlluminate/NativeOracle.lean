module

public import VirSliceIlluminate.Scenes

public section

def main (args : List String) : IO UInt32 := do
  match args with
  | [sceneText, countText, outputPath] =>
    let some sceneId := sceneText.toNat?
      | IO.eprintln s!"invalid sceneId: {sceneText}"; return 2
    let some count := countText.toNat?
      | IO.eprintln s!"invalid count: {countText}"; return 2
    let svg := VirSliceIlluminate.renderSceneSvg sceneId count
    IO.FS.writeFile outputPath svg
    return 0
  | _ =>
    IO.eprintln "usage: illuminateSliceOracle <sceneId> <count> <output-file>"
    return 2
