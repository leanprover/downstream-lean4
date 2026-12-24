module

public import VirSliceIlluminate.Scenes
public import Vir

public section

namespace VirSliceIlluminate

@[vir_export]
def renderSceneSvgExport (sceneId count : Nat) : String :=
  renderSceneSvg sceneId count

end VirSliceIlluminate
