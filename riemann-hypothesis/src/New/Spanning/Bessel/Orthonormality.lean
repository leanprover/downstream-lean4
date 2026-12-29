module

import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import New.Spanning.Bessel.Basic
import Lib.DiscreteSeries.Bessel.SchurBound
import Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure

/-!
# Normalisation of a Bessel function and of its cut

Let `W` be an integrable Bessel function on G₁ whose type is an irreducible representation of the
compact group `U(κ)`. The operator `∫ W ⊗ W^*` over 𝖴∖G₁ commutes with this representation, so it
is a scalar, and its trace is the squared L² norm of `W`.

* `New.BesselSystem.orthonormal`: for the full function of a Bessel system the operator is `1`, so
  its coordinates are orthonormal in L²(𝖴∖G₁).
* `New.IsCutPair.exists_integral_cut_mul_conj_eq`: for the cut function it is a scalar between `0`
  and `1`.
* `New.IsCutPair.lintegral_sq_inner_cut_le`: the upper bound, tested on a vector.

Notions from other files:

* `New.Shape.G₁`: the unitary group G₁ of the complex hermitian form given by a shape; `U(κ)` is
  the unitary group of the standard positive form on the index set κ of the shape, embedded in G₁
  by `New.RealPlace.embedH`.
* `New.besselQuotMeasure`: the measure on G₁ that computes integrals over 𝖴∖G₁, where 𝖴 is the
  unipotent group `New.Shape.Form.besselU`.
* `New.IsBesselFunction`: a bounded measurable function on G₁ that transforms on the left by a
  fixed character under 𝖴 and by a unitary representation, its type, under `U(κ)`.
* `New.IsCutPair`: a Bessel function (`.full`) whose squared L² norm is the dimension of its
  value space, and its cut (`.cut`): a Bessel function that vanishes outside a region of bounded
  size, is close to it in L² and agrees with it where the size is small.
* `New.BesselSystem`: a cut pair of irreducible type, with further bounds.

## Relation to the literature

See `New.Spanning.Bessel.CutTailBound` for related work.
-/

@[expose] public section

open Matrix MeasureTheory Complex ComplexConjugate

/-- Pairing two linear combinations of the coordinates of `W` uses the matrix
of integrals of `Wᵢ conj Wⱼ`. -/
private lemma integral_dotProduct_mul_conj {X I : Type*} [MeasurableSpace X] [Fintype I]
    {μ : Measure X} {W : X → I → ℂ}
    (h : ∀ i j, Integrable (fun y ↦ W y i * conj (W y j)) μ) (a b : I → ℂ) :
    ∫ y, (a ⬝ᵥ W y) * conj (b ⬝ᵥ W y) ∂μ =
      ∑ j, ∑ i, a i * (∫ y, W y i * conj (W y j) ∂μ) * conj (b j) := by
  have expand (y : X) : (a ⬝ᵥ W y) * conj (b ⬝ᵥ W y) =
      ∑ j, ∑ i, a i * (W y i * conj (W y j)) * conj (b j) := by
    simp [dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_comm (conj (W y _))]
  simp (disch := fun_prop) only [expand, integral_finsetSum, integral_mul_const, integral_const_mul]

/-- If the coordinate integrals `∫ y, W y i * conj (W y j) ∂μ` form a real scalar multiple `c` of
the identity matrix, then `∫ y, ‖⟪v, W y⟫‖ ^ 2 ∂μ = c * ‖v‖ ^ 2` for every vector `v`. -/
private lemma integral_norm_inner_sq_eq_mul_norm_sq {X I : Type*} [MeasurableSpace X] [Fintype I]
    [DecidableEq I] {μ : Measure X} {W : X → EuclideanSpace ℂ I} {c : ℝ}
    (h_int : ∀ i j, Integrable (fun y ↦ W y i * conj (W y j)) μ)
    (h_scalar : ∀ i j, ∫ y, W y i * conj (W y j) ∂μ = if i = j then (c : ℂ) else 0)
    (v : EuclideanSpace ℂ I) :
    ∫ y, ‖inner ℂ v (W y)‖ ^ 2 ∂μ = c * ‖v‖ ^ 2 := by
  apply ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [ofReal_pow, ← mul_conj', EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm _ (star v.ofLp)]
  rw [integral_dotProduct_mul_conj h_int]
  simp [h_scalar, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, mul_comm (c : ℂ),
    mul_right_comm _ (c : ℂ), conj_mul']

namespace New.IsBesselFunction

variable {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I]
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ} {W : 𝔰.G₁ → EuclideanSpace ℂ I}
  (hW : IsBesselFunction rep W)
include hW

/-- Let `W : G₁ → ℂ^I` be a Bessel function: a bounded measurable function on the unitary group G₁
such that `W (u y) = ψ(u) W y` for `u` in the unipotent subgroup 𝖴, with ψ a fixed character, and
`W (h y) = rep h (W y)` for `h` in the compact unitary group `U(κ)`, which sits in G₁ by
`RealPlace.embedH`. Translating `W` on the left by `s ∈ U(κ)` does not change the integral of
`W y i * conj (W y j)` over 𝖴∖G₁. -/
lemma integral_mul_conj_embedH_mul (s : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (i j : I) :
    ∫ y : 𝔰.G₁, W (RealPlace.embedH s * y) i * conj (W (RealPlace.embedH s * y) j)
        ∂besselQuotMeasure =
      ∫ y : 𝔰.G₁, W y i * conj (W y j) ∂besselQuotMeasure := by
  -- The element normalises 𝖴, conjugation by it keeps the Haar measure of 𝖴, and the integrand
  -- is invariant under 𝖴 because the characters cancel.
  have h_meas : Measurable fun y ↦ W y i * conj (W y j) := by
    have : StronglyMeasurable W := hW.stronglyMeasurable
    fun_prop
  have h_mem_besselS : RealPlace.embedH s ∈ Shape.Form.besselS :=
    𝔰.embedH_mem_besselS s
  have h_inv (u : (𝔰.middleGram (1 : ℂ)).besselU) (y : 𝔰.G₁) :
      W (u • y) i * conj (W (u • y) j) = W y i * conj (W y j) := by
    simp [Subgroup.smul_def, hW.map_unipotent_mul, mul_mul_mul_comm _ (W y i), mul_conj']
  refine (identDistrib_orbitMeasure_comp (F := fun y ↦ W y i * conj (W y j))
    (RealPlace.measurePreserving_conj_bessel mem_besselU besselS_le_normalizer_besselU
      h_mem_besselS)
    (measurePreserving_mul_left _ (RealPlace.embedH s)) (fun u y ↦ ?_) h_inv h_meas).integral_eq
  -- Equivariance: `s * (u * y) = (s * u * s⁻¹) * (s * y)`.
  simp [Subgroup.smul_def, ← mul_assoc]

/-- For an integrable Bessel function `W`, each coordinate product `y ↦ W y i * conj (W y j)` is
integrable with respect to `besselQuotMeasure`. -/
private lemma integrable_mul_conj (h_int : Integrable W besselQuotMeasure) (i j : I) :
    Integrable (fun y ↦ W y i * conj (W y j)) besselQuotMeasure :=
  (h_int.eval_piLp i).mul_of_top_left (hW.memLp_top.eval_piLp j).star

/-- The matrix of integrals `(∫ y, W y k * conj (W y l))_{k, l}` of a function `W` over 𝖴∖G₁. -/
private noncomputable abbrev integralMulConjMatrix (W : 𝔰.G₁ → EuclideanSpace ℂ I) : Matrix I I ℂ :=
  of fun k l ↦ ∫ y, W y k * conj (W y l) ∂besselQuotMeasure

/-- The matrix of integrals `integralMulConjMatrix W` of an integrable Bessel function `W` of type
`rep` commutes with `rep s` for every `s ∈ U(κ)`. -/
private lemma commute_integral_mul_conj_rep (h_int : Integrable W besselQuotMeasure)
    (s : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    Commute (integralMulConjMatrix W) (rep s : Matrix I I ℂ) := by
  let R : Matrix I I ℂ := rep s
  suffices h_conj : R * integralMulConjMatrix W * star R = integralMulConjMatrix W from
    ((commute_unitary_iff_star_right_conjugate (SetLike.coe_mem (rep s))).2 h_conj).symm
  ext p q
  calc (R * integralMulConjMatrix W * star R) p q
      = ∫ y, W (RealPlace.embedH s * y) p * conj (W (RealPlace.embedH s * y) q)
          ∂besselQuotMeasure := by
        simpa [R, hW.map_unitary_mul, mulVec, Matrix.mul_apply, Finset.sum_mul] using
          (integral_dotProduct_mul_conj (hW.integrable_mul_conj h_int) (R p) (R q)).symm
    _ = integralMulConjMatrix W p q := hW.integral_mul_conj_embedH_mul s p q

/-- Let `W : 𝔰.G₁ → ℂ^I` be a Bessel function of type `rep`: it is bounded and measurable,
`W (u y) = ψ(u) W y` for `u` in the unipotent subgroup 𝖴 of `𝔰.G₁`, with ψ a fixed character, and
`W (h y) = rep h (W y)` for `h` in the compact unitary group `U(κ)` = `U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)`
inside `𝔰.G₁`, with `rep` a unitary representation. Suppose that `W` is integrable over 𝖴∖G₁ and
that every matrix commuting with all `rep h` is scalar. Then the operator `∫ W ⊗ W^*` over 𝖴∖G₁ is
the scalar `‖W‖₂ ^ 2 / |I|`. -/
lemma integral_mul_conj_eq (h_int : Integrable W besselQuotMeasure)
    (h_irred : ∀ M : Matrix I I ℂ,
      (∀ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), Commute M (rep h : Matrix I I ℂ)) →
        M ∈ Set.range (scalar I))
    (i j : I) :
    ∫ y : 𝔰.G₁, W y i * conj (W y j) ∂besselQuotMeasure =
      if i = j then (((∫ y : 𝔰.G₁, ‖W y‖ ^ 2 ∂besselQuotMeasure) / Fintype.card I : ℝ) : ℂ)
      else 0 := by
  have : Nonempty I := ⟨i⟩
  -- The matrix `integralMulConjMatrix W` commutes with `rep`, so it is scalar; its trace is the
  -- squared norm of the function.
  have h_trace :
      (integralMulConjMatrix W).trace = (∫ y, ‖W y‖ ^ 2 ∂besselQuotMeasure : ℝ) := by
    calc (integralMulConjMatrix W).trace
        = ∫ y, ∑ k, W y k * conj (W y k) ∂besselQuotMeasure :=
          (integral_finsetSum _ fun k _ ↦ hW.integrable_mul_conj h_int k k).symm
      _ = _ := by simp [mul_conj', PiLp.norm_sq_eq_of_L2, ← integral_complex_ofReal]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, scalar I c = integralMulConjMatrix W :=
    h_irred (integralMulConjMatrix W) (hW.commute_integral_mul_conj_rep h_int)
  have h_scalar : c = (∫ y, ‖W y‖ ^ 2 ∂besselQuotMeasure : ℝ) / Fintype.card I := by
    simp [← h_trace, ← hc]
  calc _ = scalar I c i j := (congrFun₂ hc i j).symm
    _ = _ := by simp [h_scalar, diagonal_apply]

end New.IsBesselFunction

/-- The coordinates of the full function of a Bessel system `B` are orthonormal in L²(𝖴∖G₁): the
integral of `B.besselFn .full y i` times the conjugate of `B.besselFn .full y j` for the measure
`besselQuotMeasure` is 1 if `i = j` and 0 otherwise. -/
lemma New.BesselSystem.orthonormal {𝔰 : Shape} {b : ℝ} {f : ℕ} (B : BesselSystem 𝔰 b f)
    (i j : B.Index) :
    ∫ y : 𝔰.G₁, B.besselFn .full y i * conj (B.besselFn .full y j) ∂besselQuotMeasure =
      if i = j then 1 else 0 := by
  have hW : IsBesselFunction B.rep (B.besselFn .full) := B.isCutPair.isBesselFunction .full
  have h_mass : ∫ y, ‖B.besselFn .full y‖ ^ 2 ∂besselQuotMeasure = Fintype.card B.Index := by
    simpa [lintegral_enorm_sq (B.isCutPair.integrable .full) hW.memLp_top] using
      B.isCutPair.lintegral_sq_full_eq
  rw [hW.integral_mul_conj_eq (B.isCutPair.integrable .full) B.irreducible, h_mass]
  simp

namespace New.IsCutPair

variable {𝔰 : Shape} {I : Type} [Fintype I] [DecidableEq I] {b : ℝ} {f : ℕ}
  {rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ}
  {W : FullOrCut → C(𝔰.G₁, EuclideanSpace ℂ I)} (hW : IsCutPair b f rep W)
  (h_irred : ∀ M : Matrix I I ℂ,
    (∀ h : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), Commute M (rep h : Matrix I I ℂ)) →
      M ∈ Set.range (scalar I))
include hW h_irred

/-- Let `W` be a cut pair of type `rep` with values in `ℂ^I`: a Bessel function `W .full` and its
cut `W♭ = W .cut`, a Bessel function that vanishes outside a region of size bounded in terms of `b`.
Suppose that `rep` is irreducible: every matrix that commutes with all `rep h` is scalar. Then the
operator `∫ W♭ ⊗ W♭^*` over 𝖴∖G₁ is a scalar `c` between `0` and `1`. -/
theorem exists_integral_cut_mul_conj_eq :
    ∃ c ∈ Set.Icc (0 : ℝ) 1, ∀ i j : I,
      ∫ y : 𝔰.G₁, W .cut y i * conj (W .cut y j) ∂besselQuotMeasure =
        if i = j then (c : ℂ) else 0 := by
  have h_bessel : IsBesselFunction rep (W .cut) := hW.isBesselFunction .cut
  have h_mass : ∫ y, ‖W .cut y‖ ^ 2 ∂besselQuotMeasure ≤ Fintype.card I := by
    simpa [lintegral_enorm_sq (hW.integrable .cut) h_bessel.memLp_top] using hW.lintegral_sq_cut_le
  refine ⟨(∫ y, ‖W .cut y‖ ^ 2 ∂besselQuotMeasure) / Fintype.card I, ⟨?_, ?_⟩,
    h_bessel.integral_mul_conj_eq (hW.integrable .cut) h_irred⟩
  · positivity
  · exact div_le_one_of_le₀ h_mass (Nat.cast_nonneg _)

/-- Let `W` be a cut pair of type `rep` with values in `ℂ^I`: a Bessel function `W .full` and its
cut `W♭ = W .cut`, both transforming on the left by a character under the unipotent group 𝖴 and by
`rep` under `U(κ)`, with squared L² norm over 𝖴∖G₁ at most `|I|`; `b` is the parameter of the length
at which `W` is cut, `f` the rate of decay in the length. Suppose that every matrix commuting with
all `rep h` is scalar. Then for every vector `v` the integral of `|⟪v, W♭ y⟫| ^ 2` over 𝖴∖G₁ is at
most `‖v‖ ^ 2`. -/
theorem lintegral_sq_inner_cut_le (v : EuclideanSpace ℂ I) :
    ∫⁻ y : 𝔰.G₁, ‖inner ℂ v (W .cut y)‖ₑ ^ 2 ∂besselQuotMeasure ≤ ‖v‖ₑ ^ 2 := by
  -- The operator is a scalar `c ≤ 1`, so the integral is `c * ‖v‖ ^ 2`.
  have h_int : Integrable (W .cut) besselQuotMeasure := hW.integrable .cut
  have h_memLp_top : MemLp (W .cut) ⊤ besselQuotMeasure := (hW.isBesselFunction .cut).memLp_top
  obtain ⟨c, ⟨-, hc_le⟩, h_scalar⟩ : ∃ c ∈ Set.Icc (0 : ℝ) 1, ∀ i j : I,
      ∫ y : 𝔰.G₁, W .cut y i * conj (W .cut y j) ∂besselQuotMeasure =
        if i = j then (c : ℂ) else 0 := hW.exists_integral_cut_mul_conj_eq h_irred
  have h_integral : ∫ y, ‖inner ℂ v (W .cut y)‖ ^ 2 ∂besselQuotMeasure = c * ‖v‖ ^ 2 :=
    integral_norm_inner_sq_eq_mul_norm_sq ((hW.isBesselFunction .cut).integrable_mul_conj h_int)
      h_scalar v
  grw [lintegral_enorm_sq (h_int.const_inner (𝕜 := ℂ) v) (h_memLp_top.const_inner (𝕜 := ℂ) v),
    h_integral, hc_le, one_mul, ENNReal.ofReal_pow (norm_nonneg v), ofReal_norm]

end New.IsCutPair
