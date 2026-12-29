module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.PoincareMap
public import New.UpperBound.Seesaw.EdgePairEvaluation
public import Lib.Weil.Periods.BesselIntegral
public import Lib.Weil.Periods.Equivariant
import Lib.General.Measure.IntegralOperators

/-!
# The Poincaré map

The Poincaré map `𝒫 = D.poincareAt g t : 𝒜(X₀) → 𝒜(Y₀)` sends a source form `φ` to the form that
represents the Bessel period of `φ` in the Petersson inner product.

Notions from other files:
* `V.Form e`: the automorphic forms of archimedean type `e` on the adelic unitary group
  `G E s = GInf E s × Gf E n` of `V`; `V.quotMeasure` integrates over the quotient by the rational
  points, and `HasLevel z J` says that `z` is right invariant under `J ⊆ Gf E n`.
* `D.SourceForm` is the space `𝒜(X₀)` of algebraic forms on the definite unitary group of `X₀`,
  with values in a Weyl module and of level `D.levelX 0`. `D.principalForms (D.spaceY 0)` is the
  space `𝒜(Y₀)` of forms on the group `G₀` of `Y₀` whose archimedean type is the discrete series of
  doubled parameter `D.paramW` and whose level is `J_M = D.chosenLevel`, the group of integral
  finite adelic points that reduce to `1` at every prime divisor of `D.piM`.
* `Y.besselGroup` is the adelic Bessel subgroup `R(𝔸)` of a grading `Y`, and `Y.besselMeasure`
  integrates over `[R] = R(F) \ R(𝔸)`. For `Y = D.gradingY 0` the group is written `R₀`.
* `Y.sourceFn t φ` is the function `𝒲_φ (u h) = ψ_U (u) · t (ρ (h_∞⁻¹) φ (h_f))` on `R(𝔸)`. Here
  `u` is unipotent, `h` lies in the unitary group of `X`, `ψ_U` is the generic character,
  `ρ = conjWeylRep` is the action on the values of `φ`, and `t` is a linear form on these values.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

@[expose] public section

open MeasureTheory ComplexConjugate
noncomputable section
namespace New

namespace Space.Form
variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}
  {V : Space E n s} {e : GInf E s → ℂ}

/-- The sum of the right translates of a form `z` under the chosen representatives of
`K / (J ∩ K)`, for subgroups `J` and `K` of the finite adelic group. -/
def levelTrace (J K : Subgroup (Gf E n)) [Fintype (K ⧸ J.subgroupOf K)] (z : V.Form e) :
    V.Form e :=
  ∑ q : K ⧸ J.subgroupOf K, V.formRep e q.out z

/-- The value of `z.levelTrace J K` at `x` is the sum, over the cosets `q` in `K ⧸ J.subgroupOf K`,
of `z (x * (1, q.out))`. This is the value of `z` at `x` translated on the right by the chosen
representative of `q`. -/
lemma levelTrace_apply (J K : Subgroup (Gf E n)) [Fintype (K ⧸ J.subgroupOf K)]
    (z : V.Form e) (x : G E s) :
    z.levelTrace J K x = ∑ q : K ⧸ J.subgroupOf K, z (x * (1, (q.out : Gf E n))) :=
  (congrFun (Submodule.coe_sum ..) x).trans (Finset.sum_apply ..)

section LevelTrace

variable {J : Subgroup (Gf E n)} (K : Subgroup (Gf E n)) [Fintype (K ⧸ J.subgroupOf K)]

/-- If a form `z` is right invariant under `J`, then the sum of its translates under
representatives of `K / (J ∩ K)` is right invariant under `K`. -/
lemma hasLevel_levelTrace {z : V.Form e} (hz : HasLevel z J) :
    HasLevel (z.levelTrace J K) K := by
  let ρ := (V.formRep e).comp K.subtype
  have h_fixed (h : J.subgroupOf K) : ρ h z = z :=
    Subtype.ext (funext (hz h h.property))
  intro k hk x
  have h_trace : V.formRep e k (z.levelTrace J K) = z.levelTrace J K := by
    simpa only [Representation.relNorm_apply, levelTrace, ρ, MonoidHom.comp_apply,
      Subgroup.coe_subtype] using Representation.relNorm_apply_eq_self ρ h_fixed ⟨k, hk⟩
  exact congrArg (fun w : V.Form e ↦ w x) h_trace

/-- Let `y` be a form of level `K` and `z` any form. The integral against `y` of the sum of the
translates of `z` under representatives of `K / (J ∩ K)` is `[K : J ∩ K]` times the integral of
`z · y`, both over the quotient of `G` by its rational points. -/
lemma integral_levelTrace_mul {e' : GInf E s → ℂ} (z : V.Form e) {y : V.Form e'}
    (hy : HasLevel y K) :
    ∫ x : G E s, z.levelTrace J K x * y x ∂V.quotMeasure =
      J.relIndex K * ∫ x : G E s, z x * y x ∂V.quotMeasure := by
  have h_aut : V.IsAutomorphic fun x ↦ z x * y x :=
    z.property.toIsAutomorphic.map₂ y.property.toIsAutomorphic (fun a b ↦ a * b) (by fun_prop)
  -- The integral is invariant under right translation, which fixes `y`.
  have h_term (k : K) : ∫ x, z (x * (1, (k : Gf E n))) * y x ∂V.quotMeasure =
      ∫ x, z x * y x ∂V.quotMeasure := by
    rw [← (integral_comp_mul_right (1, (k : Gf E n)) h_aut.rat_mul h_aut.continuous).1]
    simp only [hy k k.property]
  have h_int (k : K) : Integrable (fun x ↦ z (x * (1, (k : Gf E n))) * y x) V.quotMeasure :=
    (z.property.comp_mul_right k).memLp.integrable_mul y.property.memLp
  simp only [levelTrace_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun q _ ↦ h_int q.out]
  simp [h_term, Subgroup.relIndex, Subgroup.index]

end LevelTrace

end Space.Form

namespace Grading
variable {E ι X : Type} [Field E] [CMType E] [WeilData E] [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} {Y : Grading V N X s}

/-- Let `W` be an equivariant function on `R(𝔸)`: it is continuous and left invariant under `R(F)`,
and `W (u r) = ψ_U (u) W (r)` for `u` in the subgroup `U^{≥2}(𝔸)` of elements for which `u - 1`
raises the grading by at least `2`. Let `y` be an automorphic function on the unitary group `G E ε`
of `V`, and let `x` be a point of `G E ε`. Then `r ↦ W r * y (r * x)` is integrable over
`[R] = R(F) \ R(𝔸)`, because it is continuous on a compact quotient. -/
lemma IsEquivariant.integrable_mul {W : Y.besselGroup → ℂ} (hW : Y.IsEquivariant W)
    {y : G E ε → ℂ} (hy : V.IsAutomorphic y) (x : G E ε) :
    Integrable (fun r : Y.besselGroup ↦ W r * y (r.val * x)) Y.besselMeasure := by
  refine integrable_of_isCocompact Y.isCocompact_ratBessel
    (hW.continuous.mul (hy.continuous.comp (by fun_prop))) fun γ hγ r ↦ ?_
  have h_rat : γ.val ∈ V.Γ := (Subgroup.mem_subgroupOf.1 hγ).1
  rw [hW.rat_mul γ h_rat, Subgroup.coe_mul, mul_assoc, hy.rat_mul γ h_rat]

end Grading

namespace Data
variable {P : Parameters} (D : Data P) (g : GInf D.E (D.signsY 0))
  (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ)

/-- For a source form `φ` on `X₀`, the function `𝒲_φ = sourceFn t φ` on the Bessel group `R₀(𝔸)`
of `D.gradingY 0` is continuous, left invariant under the rational points, and transforms by the
generic character under the unipotent part. -/
lemma isEquivariant_sourceFn (φ : D.SourceForm) :
    (D.gradingY 0).IsEquivariant ((D.gradingY 0).sourceFn t φ.val) :=
  (D.gradingY 0).isEquivariant_sourceFn (odd_two_mul_add_one D.ϱ) t φ.val

/-- Restriction of a form on `G₀` along the archimedean right translate `r ↦ r (g, 1)` of the
Bessel subgroup `R₀(𝔸)`. -/
def besselEval :
    (D.spaceY 0).Form (typeKernel D.paramW (D.signsY 0)) →ₗ[ℂ]
      ((D.gradingY 0).besselGroup → ℂ) where
  toFun y r := y (r.val * (g, 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The linear map sending a source form `φ` to its equivariant function `𝒲_φ = sourceFn t φ` on
`R₀(𝔸)`. -/
def besselSource : D.SourceForm →ₗ[ℂ] ((D.gradingY 0).besselGroup → ℂ) where
  toFun φ := (D.gradingY 0).sourceFn t φ.val
  map_add' φ ψ := funext fun r ↦ by simp [Grading.sourceFn_add]
  map_smul' c φ := funext fun r ↦ by simp [Grading.sourceFn_smul]

/-- The Poincaré map `𝒫 : 𝒜(X₀) → 𝒜(Y₀)` for an archimedean point `g` of `G₀` and a linear form
`t`: the form `𝒫 φ` represents the Bessel period of `φ`. The measure on `[R₀]` is `besselMeasure`;
another Haar measure on `R₀(𝔸)` would multiply `𝒫` by a positive constant, which can be absorbed
in `t`. -/
def poincareAt (g : GInf D.E (D.signsY 0)) (t : (WeylIndex (D.X 0) D.columnCount → ℂ) →ₗ[ℂ] ℂ) :
    D.SourceForm →ₗ[ℂ] D.principalForms (D.spaceY 0) :=
  TauCeti.poincareMapOfPeriod (μ := (D.gradingY 0).besselMeasure)
    ((D.besselEval g).comp (D.principalForms (D.spaceY 0)).subtype)
    (D.besselSource t)
    fun φ y ↦ (D.isEquivariant_sourceFn t φ).integrable_mul
      y.val.property.toIsAutomorphic.conj (g, 1)

/-- The defining property of the Poincaré map `𝒫 = D.poincareAt g t`. Let `g` be an archimedean
point of the unitary group `G₀` of `Y₀`, let `φ` be a source form and `t` a linear form on the Weyl
module `ρ = conjWeylRep` of its values. Let `y` be a form on `G₀` of level `D.chosenLevel` whose
archimedean type is the discrete series of doubled parameter `D.paramW`. Then the Petersson product
`⟨y, 𝒫 φ⟩` is the Bessel period `∫_{[R₀]} 𝒲_φ (r) conj (y (r g)) dr`. -/
theorem inner_poincareAt (φ : D.SourceForm) (y : D.principalForms (D.spaceY 0)) :
    inner ℂ y (D.poincareAt g t φ) =
      ∫ r : (D.gradingY 0).besselGroup,
        (D.gradingY 0).sourceFn t φ.val r * conj (y.val (r.val * (g, 1)))
        ∂(D.gradingY 0).besselMeasure :=
  TauCeti.inner_poincareMapOfPeriod (μ := (D.gradingY 0).besselMeasure)
    ((D.besselEval g).comp (D.principalForms (D.spaceY 0)).subtype)
    (D.besselSource t) _ φ y

/-- For a form `z` on `G₀` right invariant under `J` with archimedean type conjugate to
`D.principalForms (D.spaceY 0)`, the conjugate of its level trace to `D.chosenLevel` lies in
`D.principalForms (D.spaceY 0)`. -/
private def levelTraceConj {J : Subgroup (Gf D.E (D.Y 0))}
    [Fintype (D.chosenLevel ⧸ J.subgroupOf D.chosenLevel)]
    (z : (D.spaceY 0).Form (star (typeKernel (D.paramY 0) (D.signsY 0))))
    (hz_level : HasLevel z J) : D.principalForms (D.spaceY 0) :=
  ⟨conjForm (star_star _).symm (z.levelTrace J D.chosenLevel),
    Space.mem_levelSpace_formRep_iff.2 fun k hk x ↦
      congrArg star (Space.Form.hasLevel_levelTrace D.chosenLevel hz_level k hk x)⟩

/-- Conjugating `D.levelTraceConj z hz_level` recovers the level trace `z.levelTrace J
D.chosenLevel`. -/
private lemma conj_levelTraceConj_apply {J : Subgroup (Gf D.E (D.Y 0))}
    [Fintype (D.chosenLevel ⧸ J.subgroupOf D.chosenLevel)]
    (z : (D.spaceY 0).Form (star (typeKernel (D.paramY 0) (D.signsY 0))))
    (hz_level : HasLevel z J) (x : New.G D.E (D.signsY 0)) :
    conj ((D.levelTraceConj z hz_level).val x) = z.levelTrace J D.chosenLevel x :=
  Complex.conj_conj _

/-- Integrating a `J`-invariant form `z` against a principal form `y'` multiplies by
`[J_M : J ∩ J_M]` to give the Petersson inner product `⟨D.levelTraceConj z hz_level, y'⟩`. -/
private lemma relIndex_mul_integral_eq_inner_levelTraceConj {J : Subgroup (Gf D.E (D.Y 0))}
    [Fintype (D.chosenLevel ⧸ J.subgroupOf D.chosenLevel)]
    (z : (D.spaceY 0).Form (star (typeKernel (D.paramY 0) (D.signsY 0))))
    (hz_level : HasLevel z J) (y' : D.principalForms (D.spaceY 0)) :
    J.relIndex D.chosenLevel *
        ∫ x : New.G D.E (D.signsY 0), z x * y'.val x ∂(D.spaceY 0).quotMeasure =
      inner ℂ (D.levelTraceConj z hz_level) y' := by
  have h_level : HasLevel y'.val D.chosenLevel := Space.mem_levelSpace_formRep_iff.1 y'.property
  calc J.relIndex D.chosenLevel * ∫ x, z x * y'.val x ∂(D.spaceY 0).quotMeasure
    _ = ∫ x, z.levelTrace J D.chosenLevel x * y'.val x ∂(D.spaceY 0).quotMeasure :=
        (z.integral_levelTrace_mul D.chosenLevel h_level).symm
    _ = ∫ x, conj ((D.levelTraceConj z hz_level).val x) * y'.val x ∂(D.spaceY 0).quotMeasure := by
        simp only [conj_levelTraceConj_apply]
    -- The inner product on `𝒜(Y₀)` is `⟨y, y'⟩ = ∫ conj y · y'` by definition.
    _ = inner ℂ (D.levelTraceConj z hz_level) y' := rfl

/-- Let `z` be a form on `G₀`, right invariant under `J`, whose archimedean type is conjugate to
that of the values of `𝒫 = D.poincareAt g t`. Then `[J_M : J ∩ J_M] ∫_{[G₀]} z · 𝒫 φ` is the sum
over representatives `γ` of `J_M / (J ∩ J_M)` of `∫_{[R₀]} 𝒲_φ (r) z (r g γ) dr`. -/
theorem integral_mul_poincareAt (φ : D.SourceForm)
    {J : Subgroup (Gf D.E (D.Y 0))}
    [Fintype (D.chosenLevel ⧸ J.subgroupOf D.chosenLevel)]
    (z : (D.spaceY 0).Form (star (typeKernel (D.paramY 0) (D.signsY 0))))
    (hz_level : HasLevel z J) :
    J.relIndex D.chosenLevel *
        ∫ x : New.G D.E (D.signsY 0), z x * (D.poincareAt g t φ).val x ∂(D.spaceY 0).quotMeasure =
      ∑ q : D.chosenLevel ⧸ J.subgroupOf D.chosenLevel,
        ∫ r : (D.gradingY 0).besselGroup,
          (D.gradingY 0).sourceFn t φ.val r * z (r.val * (g, q.out.val))
          ∂(D.gradingY 0).besselMeasure := by
  calc J.relIndex D.chosenLevel * ∫ x, z x * (D.poincareAt g t φ).val x ∂(D.spaceY 0).quotMeasure
    _ = inner ℂ (D.levelTraceConj z hz_level) (D.poincareAt g t φ) :=
        D.relIndex_mul_integral_eq_inner_levelTraceConj z hz_level (D.poincareAt g t φ)
    _ = ∫ r, ∑ q : D.chosenLevel ⧸ J.subgroupOf D.chosenLevel,
          (D.gradingY 0).sourceFn t φ.val r * z (r.val * (g, q.out.val))
          ∂(D.gradingY 0).besselMeasure := by
        simp only [inner_poincareAt, conj_levelTraceConj_apply, Space.Form.levelTrace_apply,
          Finset.mul_sum, mul_assoc, Prod.mk_mul_mk, mul_one, one_mul]
    _ = ∑ q : D.chosenLevel ⧸ J.subgroupOf D.chosenLevel,
          ∫ r, (D.gradingY 0).sourceFn t φ.val r * z (r.val * (g, q.out.val))
            ∂(D.gradingY 0).besselMeasure :=
        integral_finsetSum _ fun q _ ↦
          (D.isEquivariant_sourceFn t φ).integrable_mul z.property.toIsAutomorphic (g, q.out.val)

end Data

end New

end
