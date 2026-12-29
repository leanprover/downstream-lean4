module

public import Lib.Speed
public import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Base imports

The other files of `Lib` and `New`, except `Lib.Speed`, import this file, directly or not, and
with it the speed settings of `Lib.Speed`. It also provides Tau Ceti's
`Matrix.star_mulVec_dotProduct`: `Bᴴ` is the adjoint of `B` for the standard Hermitian form.
-/
