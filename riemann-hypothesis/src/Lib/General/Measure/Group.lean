module

public import Mathlib.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Group.Measure

/-!
# Right invariance of pushforward measures

A measurable surjective multiplicative homomorphism sends a right-invariant measure to a
right-invariant measure. This is used for the position group and the product of filling fibres.
-/

@[expose] public section

open MeasureTheory Measure Function

namespace New

/-- The pushforward of a right-invariant measure by a measurable surjective multiplicative
homomorphism is right-invariant. -/
lemma isMulRightInvariant_map {G H F : Type*} [Mul G] [Mul H]
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableMul G] [MeasurableMul H]
    [FunLike F G H] [MulHomClass F G H] {μ : Measure G} [IsMulRightInvariant μ]
    (f : F) (hf : Measurable f) (h_surj : Surjective f) :
    IsMulRightInvariant (Measure.map f μ) :=
  Measure.isMulRightInvariant_map (MulHomClass.toMulHom f) hf h_surj

end New
