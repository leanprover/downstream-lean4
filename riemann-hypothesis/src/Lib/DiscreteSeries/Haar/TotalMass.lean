module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Order.CompletePartialOrder
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
import TauCeti.MeasureTheory.Measure.HermitianMatrix.GramDensity
import TauCeti.MeasureTheory.Measure.Lebesgue.HalfSqRadius
public import Lib.DiscreteSeries.Haar.CayleyChart
public import Lib.DiscreteSeries.Haar.GramCoordinates
import Lib.DiscreteSeries.Haar.GramPolar
import Lib.General.Analysis.GaussianIntegral
import Lib.General.Measure.IntegralOperators

/-!
# Haar measure on U(J): U(n) has mass one, covering bounds for norm balls

The measure `volume` on `U J` is the compact dual measure `New.haarU J`, normalised by
`New.volU n = ∏ i < n, 2 π ^ (i + 1) / i!`, the product of the areas of the unit spheres of
`ℂ, …, ℂ ^ n`. The first part shows that U(n) has mass one, by computing the image of Lebesgue
measure under the Gram map in two ways. For the second part let `J` be a hermitian involution of
size `n`, `j : S →* U J` a proper homomorphism, and `ν` a right invariant measure on `S` that is
finite on compact sets. Then norm balls are compared by a covering argument, with operator norms
throughout.

## Main definitions and results

* `New.exists_hasGramDensity`: near the identity, the image of Lebesgue measure under the
  Gram map `Y ↦ Yᴴ Y` of square matrices is `volU n / 2 ^ n` times Lebesgue measure. Tau Ceti
  gives the density on Hermitian matrices. The change to the project's coordinates preserves the
  sum of squares, so Gaussian normalization identifies the two Lebesgue measures.
* `New.isProbabilityMeasure_haarU`: for `J = 1` the measure has mass one, by comparison with the
  polar formula `New.IsGramSection.lintegral_eq`. The same holds for the sign matrix with all signs
  equal to 1.
* `New.DiscreteSeries.measure_ball_le_covering`: for `D, R ≥ 1` the set `‖j s * y‖ ≤ R` has at most
  `(3 D R²) ^ (2 n²)` times the measure of the ball `‖j s - 1‖ ≤ 1 / D`.
* `New.DiscreteSeries.integral_decay_le`, `New.DiscreteSeries.lintegral_decay_le`: for `n ≥ 1` and a
  natural number `c > 8 n²` the function `(2 / ‖j s * y‖) ^ c` is integrable, with integral at most
  `16 ^ c` times the measure of `‖j s - 1‖ ≤ 1`.

Notions from other files:
* `New.gramCoords J Y`: the real coordinates `skewCoords (I • (Yᴴ J Y))` of the hermitian matrix
  `Yᴴ J Y`: with `x = I • (Yᴴ J Y)` they are `(x a b).re + (x a b).im`, divided by `√2` for `a ≠ b`.
* `New.U J`: the group of matrices `g` with `gᴴ J g = J`; thus `U 1` is the unitary group.
* `New.sphereDensity k r`: the number `2 π ^ k r ^ (k - 1) / (k - 1)!`.

## Relation to the literature

Known result: volume of U(n), polynomial volume growth of U(J).
Here J is any hermitian matrix with J² = 1, and the measure is normalised so that U(n) has mass one.
The covering bound for norm balls holds for any group with a right invariant measure and a
homomorphism to U(J), with an explicit crude constant. Source: L. K. Hua, Harmonic Analysis of
Functions of Several Complex Variables in the Classical Domains (1963), ch. III; I. G. Macdonald,
The volume of a compact Lie group, Invent. Math. 56 (1980); B. Gross, On the motive of a reductive
group, Invent. Math. 130 (1997).
-/

@[expose] public section

/-! ## U(n) has mass one -/

namespace New

open Matrix MeasureTheory Measure Fintype Real Complex Set ComplexOrder

/-- A closed disc of radius `R ≥ 0` in `ℂ` has area `π R²`. -/
lemma volume_closedBall_eq_ofReal_pi_mul_sq {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : ℂ) R) = ENNReal.ofReal (π * R ^ 2) := by
  rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]

/-- The polydisc of radius `r` in `ι → ℂ` has volume `(π r²) ^ card ι`. -/
lemma volume_closedBall_pi_complex {ι : Type} [Fintype ι] {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : ι → ℂ) r) = ENNReal.ofReal ((π * r ^ 2) ^ card ι) := by
  rw [MeasureTheory.volume_pi_closedBall _ hr, ENNReal.ofReal_pow (by positivity)]
  simp only [Pi.zero_apply, volume_closedBall_eq_ofReal_pi_mul_sq hr, Finset.prod_const,
    Finset.card_univ]

variable {κ n : Type} [Fintype κ] [Fintype n] [DecidableEq n]

/-- The unitary group of `ℂ^κ` takes a vector to any vector of the same norm. -/
lemma exists_unitary_mulVec_eq [DecidableEq κ]
    (ω : κ → ℂ) {v : κ → ℂ} (h_norm : star ω ⬝ᵥ ω = star v ⬝ᵥ v) :
    ∃ u : U (1 : Matrix κ κ ℂ), (u : Matrix κ κ ℂ) *ᵥ ω = v := by
  have h_sum : ∑ i, ‖ω i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
    exact_mod_cast (by simpa only [Fock.star_dotProduct_self_eq_sum] using h_norm :
      ((∑ i, ‖ω i‖ ^ 2 : ℝ) : ℂ) = ∑ i, ‖v i‖ ^ 2)
  obtain ⟨u, hu, huv⟩ := TauCeti.exists_mem_unitaryGroup_mulVec_eq h_sum
  exact ⟨U.of isUnit_one u
    (by simpa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] using hu), huv⟩

/-- For nonempty `κ` with `k` elements, the map `ω ↦ |ω|²` carries Lebesgue measure on `ℂ ^ κ` to
the measure on `r > 0` with density `sphereDensity k r / 2 = π ^ k r ^ (k - 1) / (k - 1)!`. -/
lemma measurePreserving_normSq_sphereDensity [Nonempty κ] :
    MeasurePreserving (fun ω : κ → ℂ ↦ ‖star ω ⬝ᵥ ω‖) volume
      ((volume.restrict (Ioi 0)).withDensity fun r : ℝ ↦
        ENNReal.ofReal (sphereDensity (card κ) r / 2)) := by
  have h_fn : (fun ω : κ → ℂ ↦ ‖star ω ⬝ᵥ ω‖) = fun ω ↦ ∑ i, ‖ω i‖ ^ 2 := funext fun ω ↦ by
    rw [Fock.star_dotProduct_self_eq_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have h_dens (r : ℝ) : sphereDensity (card κ) r / 2 =
      π ^ card κ * r ^ (card κ - 1) / (card κ - 1).factorial := by
    simp only [sphereDensity]
    ring
  simpa only [h_fn, h_dens] using TauCeti.measurePreserving_sum_norm_sq (ι := κ)

/-- The Gram map `Y ↦ gramCoords 1 Y`, the real coordinates of `Yᴴ Y` for square matrices `Y`, has
density `c` on the set `W` of real matrices: on `W` it carries Lebesgue measure to `c` times
Lebesgue measure. -/
def HasGramDensity (W : Set (Matrix n n ℝ)) (c : ENNReal) : Prop :=
  ∀ G : Matrix n n ℝ → ENNReal, Measurable G → G.support ⊆ W →
    ∫⁻ Y : Matrix n n ℂ, G (gramCoords 1 Y) = c * ∫⁻ t : Matrix n n ℝ, G t

/-- The project's real coordinates carry Lebesgue measure to Hermitian Lebesgue measure.
The orthogonal change on each off-diagonal pair preserves the Gaussian integral. -/
private theorem exists_measurePreserving_hermitianEquiv (k : ℕ) :
    ∃ e : Matrix (Fin k) (Fin k) ℝ ≃ₜ selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ),
      MeasurePreserving e volume (TauCeti.hermitianLebesgue k) ∧
        ∀ t, (e t : Matrix (Fin k) (Fin k) ℂ) = hermOfReal t := by
  let H : Matrix (Fin k) (Fin k) ℝ →ₗ[ℝ] selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℂ) :=
    (-I • skewOfReal).codRestrict _ fun t ↦ conjTranspose_hermOfReal t
  let C := TauCeti.hermitianCoordinates k
  let L := C.toLinearMap.comp H
  have hpair (t : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
      L t (i, j) ^ 2 + L t (j, i) ^ 2 = t i j ^ 2 + t j i ^ 2 := by
    wlog hij : i ≤ j generalizing i j
    · simpa only [add_comm] using this j i (le_of_not_ge hij)
    rcases hij.eq_or_lt with rfl | hij
    · simp [L, C, H, skewOfReal, Complex.mul_re, Complex.mul_im]
    · simp [L, C, H, hij, hij.le, hij.ne, skewOfReal, Complex.mul_re, Complex.mul_im, div_pow]
      ring
  have hnorm (t : Matrix (Fin k) (Fin k) ℝ) :
      ∑ p, L t p ^ 2 = ∑ i, ∑ j, t i j ^ 2 := by
    have h := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
      Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hpair t i j
    simp only [Finset.sum_add_distrib] at h
    rw [Finset.sum_comm (f := fun i j ↦ L t (j, i) ^ 2),
      Finset.sum_comm (f := fun i j ↦ t j i ^ 2)] at h
    rw [Fintype.sum_prod_type]
    linarith only [h]
  have hrank : Module.finrank ℝ (Matrix (Fin k) (Fin k) ℝ) =
      Module.finrank ℝ (Fin k × Fin k → ℝ) := by simp [Module.finrank_matrix]
  obtain ⟨E, hE, hE_apply⟩ := HasGaussianIntegral.exists_measurePreserving_equiv L hnorm hrank
  refine ⟨E.symm.toContinuousLinearEquiv.toHomeomorph.trans C.symm.toHomeomorph,
    (TauCeti.measurePreserving_hermitianCoordinates_symm k).comp
      (hE.symm E.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv), fun t ↦ ?_⟩
  change ((C.symm (E.symm t)) : Matrix (Fin k) (Fin k) ℂ) = hermOfReal t
  rw [show E.symm t = C (H t) from congrFun hE_apply t, C.symm_apply_apply]
  rfl

private def matrixReindexHomeomorph {m n : Type} (R : Type) [TopologicalSpace R] (e : m ≃ n) :
    Matrix m m R ≃ₜ Matrix n n R where
  toEquiv := Matrix.reindex e e
  continuous_toFun := continuous_id.matrix_reindex e e
  continuous_invFun := continuous_id.matrix_reindex e.symm e.symm

/-- Reindexing both rows and columns of an `m × m` matrix by `e : m ≃ n` preserves product measure:
it factors through row and column permutations (`volume_measurePreserving_piCongrLeft`) and the
measurable equivalence between matrices and nested pi-types. -/
private theorem measurePreserving_matrixReindex {m n R : Type} [Fintype m] [Fintype n]
    [TopologicalSpace R] [MeasureSpace R] [SigmaFinite (volume : Measure R)] (e : m ≃ n) :
    MeasurePreserving (matrixReindexHomeomorph R e) volume volume := by
  have hr := (volume_measurePreserving_piCongrLeft (fun _ : m ↦ m → R) e.symm).symm _
  have hc := (volume_measurePreserving_piCongrLeft (fun _ : m ↦ R) e.symm).symm _
  have h := (volume_preserving_pi (fun _ : n ↦ hc)).comp hr
  exact (Matrix.volume_preserving_ofMeasurableEquiv n n R).comp
    (h.comp ((Matrix.volume_preserving_ofMeasurableEquiv m m R).symm _))

private theorem unitaryGroupVolume_eq_volU (k : ℕ) : TauCeti.unitaryGroupVolume k = volU k := by
  simpa [volU, sphereDensity] using TauCeti.unitaryGroupVolume_add 0 k

/-- There is an open set `W` of real `n × n` matrices containing `gramCoords 1 1` on which the Gram
map `Y ↦ gramCoords 1 Y` has density `volU (card n) / 2 ^ card n`. Here `gramCoords 1 Y` is the
vector of real coordinates, in the sense of `hermOfReal` (which takes real coordinates back to the
hermitian matrix), of `Yᴴ Y` for complex square matrices `Y`. Having this density means that on `W`
the map carries Lebesgue measure to that constant times Lebesgue measure, where
`volU j = ∏ i < j, 2 π ^ (i + 1) / i!`. -/
theorem exists_hasGramDensity :
    ∃ W : Set (Matrix n n ℝ), IsOpen W ∧ gramCoords 1 (1 : Matrix n n ℂ) ∈ W ∧
      HasGramDensity W (ENNReal.ofReal (volU (card n) / 2 ^ card n)) := by
  let e := equivFin n
  let c := matrixReindexHomeomorph ℂ e
  obtain ⟨F, hF, hF_apply⟩ := exists_measurePreserving_hermitianEquiv (card n)
  let r := (matrixReindexHomeomorph ℝ e).trans F
  have hgram (Y : Matrix n n ℂ) : r (gramCoords 1 Y) = Matrix.hermitianGram (c Y) := by
    apply Subtype.ext
    change (F ((gramCoords 1 Y).submatrix e.symm e.symm)).val = _
    rw [hF_apply, Matrix.coe_hermitianGram]
    change _ = (Y.submatrix e.symm e.symm)ᴴ * Y.submatrix e.symm e.symm
    rw [conjTranspose_submatrix, submatrix_mul_equiv]
    have h := hermOfReal_gramCoords Matrix.isHermitian_one Y
    rw [Matrix.mul_one] at h
    rw [← h]
    ext i j
    simp [hermOfReal, skewOfReal]
  obtain ⟨U, hU, h1, hμ⟩ := TauCeti.exists_lintegral_hermitianGram_eq (card n)
  refine ⟨r ⁻¹' U, hU.preimage r.continuous, ?_, ?_⟩
  · change r (gramCoords 1 1) ∈ U
    rw [hgram]
    convert h1 using 1
    apply Subtype.ext
    simp [show c 1 = 1 from Matrix.submatrix_one_equiv e.symm]
  · intro G hG hs
    have hsupport : Function.support (G ∘ r.symm) ⊆ U := fun t ht ↦ by
      simpa only [Set.mem_preimage, Homeomorph.apply_symm_apply] using hs ht
    -- Pull the test function back through the real coordinates before applying the density formula.
    have h := hμ (G ∘ r.symm) (hG.comp r.symm.continuous.measurable) hsupport
    have hr : MeasurePreserving r volume (TauCeti.hermitianLebesgue (card n)) :=
      hF.comp (measurePreserving_matrixReindex e)
    have hcoord : (∫⁻ t, G (r.symm t) ∂TauCeti.hermitianLebesgue (card n)) = ∫⁻ t, G t :=
      (hr.symm r.toMeasurableEquiv).lintegral_comp_emb r.symm.measurableEmbedding G
    simp only [Function.comp_apply] at h
    have hc : MeasurePreserving c volume volume := measurePreserving_matrixReindex e
    rw [← hc.lintegral_comp_emb c.measurableEmbedding
      (fun Y ↦ G (r.symm (Matrix.hermitianGram Y)))] at h
    simpa only [← hgram, Homeomorph.symm_apply_apply, hcoord,
      unitaryGroupVolume_eq_volU] using h

/-- The compact unitary group `U(n)` has total mass one for the measure `New.haarU 1`, which is
the `volume` of `U 1`.

This is a special case of [Macdonald, *The volume of a compact Lie group*
(§1, formulas (1) and (2), p. 93)][macdonald1980]. -/
instance isProbabilityMeasure_haarU :
    IsProbabilityMeasure (volume : Measure (U (1 : Matrix n n ℂ))) where
  measure_univ := by
    -- Compute the volume of the matrices with Gram matrix in a small open set `S` in two ways: by
    -- the polar formula over a section `σ`, and by the density of the Gram map near the identity.
    obtain ⟨W, hW_open, hW_one, hW⟩ := exists_hasGramDensity (n := n)
    obtain ⟨V, σ, hσ, hV_one, -⟩ := exists_isGramSection (1 : Matrix n n ℂ)
    obtain ⟨O, hO_one, hO_open, hO_fin⟩ :=
      exists_isOpen_measure_lt_top volume (gramCoords 1 (1 : Matrix n n ℂ))
    let S : Set (Matrix n n ℝ) := V ∩ W ∩ O
    have hS : IsOpen S := (hσ.isOpen.inter hW_open).inter hO_open
    have hS_pos : volume S ≠ 0 := hS.measure_ne_zero volume ⟨_, ⟨hV_one, hW_one⟩, hO_one⟩
    have hS_fin : volume S ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt hO_fin).ne
    set c : ENNReal := ENNReal.ofReal (volU (card n) / 2 ^ card n)
    have hc : c ≠ 0 := by simp [c, volU_pos]
    rw [← ENNReal.mul_left_inj hS_pos hS_fin, ← ENNReal.mul_right_inj hc ENNReal.ofReal_ne_top]
    calc c * (volume (univ : Set (U (1 : Matrix n n ℂ))) * volume S)
        = c * ∫⁻ t : Matrix n n ℝ in S, ∫⁻ g : U (1 : Matrix n n ℂ), 1 := by
          simp [Set.univ_inter]
      _ = ∫⁻ Y : Matrix n n ℂ in gramCoords 1 ⁻¹' S, 1 :=
          ((hσ.mono hS (by grind)).lintegral_eq measurable_const).symm
      _ = ∫⁻ Y : Matrix n n ℂ, S.indicator 1 (gramCoords 1 Y) :=
          (lintegral_indicator ((continuous_gramCoords 1).measurable hS.measurableSet) _).symm
      _ = c * (1 * volume S) := by
          simpa [hS.measurableSet, Set.univ_inter] using
            hW _ (measurable_one.indicator hS.measurableSet)
              (support_indicator_subset.trans (by grind))

/-- For all signs equal to one, the unitary group of the sign matrix `signMatrix 1`, which equals
`1` by `signMatrix_one`, has total mass one. -/
instance : IsProbabilityMeasure (α := U (signMatrix (n := n) 1)) volume := by
  rw! [signMatrix_one]
  infer_instance

end New

/-!
## Covering bounds for norm balls in U(J) and integrals of (2/‖j s y‖)^c

The covering bound compares volumes of balls in the real space of matrices, of dimension `2 n²`. The
integral bound integrates it over the level sets of the norm.
-/

section HaarCovering

open New U MeasureTheory ENNReal Fintype Matrix.Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  {S : Type} [Group S] [MeasurableSpace S]

theorem IsProperMap.monoidHom_id : IsProperMap (MonoidHom.id (U J)) := by simp

variable [IsHermitianInvolution J]

/-- The distance on `U J` is the operator norm of the difference of matrices. -/
noncomputable instance : MetricSpace (U J) := isClosedEmbedding_U.toIsEmbedding.comapMetricSpace _

/-- Closed balls of `U J` are compact, as `U J` is a closed set of matrices. -/
instance : ProperSpace (U J) where
  isCompact_closedBall x r :=
    isClosedEmbedding_U.isCompact_preimage (isCompact_closedBall (x : Matrix n n ℂ) r)

/-- Norm-bounded subsets `{y : U J | ‖(y : Matrix n n ℂ)‖ ≤ T}` are compact. -/
theorem New.isCompact_U_norm_le (T : ℝ) : IsCompact {y : U J | ‖(y : Matrix n n ℂ)‖ ≤ T} := by
  simpa [Set.preimage] using
    isClosedEmbedding_U.isCompact_preimage (isCompact_closedBall (0 : Matrix n n ℂ) T)

/-- The sublevel set `{s | f s ≤ r}` of a continuous function `f` has nonzero measure when
`f 1 < r`, for a measure `ν` that is positive on nonempty open sets. -/
lemma New.measure_sublevel_ne_zero (ν : Measure S) [TopologicalSpace S] [ν.IsOpenPosMeasure]
    {f : S → ℝ} {r : ℝ} (h_one : f 1 < r := by simp) (hf : Continuous f := by fun_prop) :
    ν {s : S | f s ≤ r} ≠ 0 :=
  (ν.measure_pos_of_mem_nhds (hf.tendsto 1 (ge_mem_nhds h_one))).ne'

namespace New.DiscreteSeries

variable (ν : Measure S)

/-- Covering bound. For `D, R ≥ 1` and `3 D R² ≤ K`, the set where `‖j s * y‖ ≤ R` has measure
at most `K ^ (2 n²)` times the measure of the set where `‖j s - 1‖ ≤ 1 / D`. Here `ν` is a
right invariant measure on `S`, `j` is a homomorphism to the unitary group `U J` of a hermitian
involution `J` of size `n`, and the norms are operator norms. -/
theorem measure_ball_le_covering [MeasurableMul S] [ν.IsMulRightInvariant]
    (j : S →* U J) (y : U J) {D R K : ℝ} (hD : 1 ≤ D) (hR : 1 ≤ R) (hK : 3 * D * R ^ 2 ≤ K) :
    ν {s : S | ‖((j s * y : U J) : Matrix n n ℂ)‖ ≤ R} ≤
      ENNReal.ofReal (K ^ (2 * card n ^ 2)) * ν {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ D⁻¹} := by
  have hε : 0 < D⁻¹ := by positivity
  refine (Matrix.unitaryGroupOf.measure_setOf_norm_mul_le_le_of_isMulRightInvariant ν
    IsHermitianInvolution.mem_unitary j y hε).trans ?_
  have h_dim : Module.finrank ℝ (Matrix n n ℂ) = 2 * card n ^ 2 := by
    simp [Module.finrank_matrix, ← sq, mul_comm 2]
  have h_base : 1 + 2 * R ^ 2 / D⁻¹ ≤ K := by
    rw [div_inv_eq_mul]
    nlinarith [one_le_pow₀ (n := 2) hR]
  rw [h_dim]
  gcongr

/-- For a proper homomorphism `j` to `U J` and a measure `ν` that is finite on compact sets, the
ball `‖j s - 1‖ ≤ R` in the operator norm has finite measure. -/
lemma measure_ball_ne_top_of_isProperMap {j : S →* U J} [TopologicalSpace S]
    [IsFiniteMeasureOnCompacts ν] (hj : IsProperMap j) (R : ℝ) :
    ν {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ R} ≠ ⊤ := by
  have h_eq : {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ R} = j ⁻¹' Metric.closedBall 1 R :=
    Set.ext fun s ↦ (mem_closedBall_iff_norm (b := (j s : Matrix n n ℂ))).symm
  simpa only [h_eq] using (hj.isCompact_preimage (isCompact_closedBall 1 R)).measure_ne_top

section Decay

variable [MeasurableMul S] [ν.IsMulRightInvariant] {j : S →* U J} [TopologicalSpace S]
  [IsFiniteMeasureOnCompacts ν] [BorelSpace S] [Nonempty n] (hj : IsProperMap j) {c : ℕ}
  (hc : 8 * card n ^ 2 < c) (y : U J)

include hj hc

/-- Let `J` be a hermitian involution of size `n ≥ 1`, let `j : S →* U J` be proper, let `ν` be
right invariant and finite on compact sets, and let `c > 8 n²` be a natural number. Then
`s ↦ (2 / ‖j s * y‖) ^ c` is integrable, and its integral is at most `16 ^ c` times the measure of
the set where `‖j s - 1‖ ≤ 1` (operator norms). The bound does not depend on `y`. -/
theorem integral_decay_le :
    Integrable (fun s : S ↦ (2 / ‖((j s * y : U J) : Matrix n n ℂ)‖) ^ c) ν ∧
      ∫ s : S, (2 / ‖((j s * y : U J) : Matrix n n ℂ)‖) ^ c ∂ν ≤
        16 ^ c * ν.real {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1} := by
  -- By `measure_ball_le_covering` with `D = 1`, the set `‖j s * y‖ ≤ R` has measure at most
  -- `(3 R²) ^ (2 n²)` times that of `‖j s - 1‖ ≤ 1`. As `‖j s * y‖ ≥ 1` and `c ≤ 3 (c - 4 n²)`,
  -- integration by layers gives the factor `3 ^ (2 n²) * 3`.
  let N (s : S) : ℝ := ‖((j s * y : U J) : Matrix n n ℂ)‖
  have h_layers (R : ℝ) (hR : 1 ≤ R) : ν {s : S | N s ≤ R} ≤
      ENNReal.ofReal ((3 * 1 * R ^ 2) ^ (2 * card n ^ 2)) *
        ν {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1⁻¹} :=
    measure_ball_le_covering ν j y le_rfl hR le_rfl
  have hc_real : 8 * (card n : ℝ) ^ 2 < c := mod_cast hc
  have h_exp : (2 : ℕ) * (2 * card n ^ 2 : ℕ) < (c : ℝ) := mod_cast by lia
  have h_factor : (c : ℝ) ≤ 3 * (c - (2 : ℕ) * (2 * card n ^ 2 : ℕ)) := by grind
  obtain ⟨h_int, h_le⟩ : Integrable (fun s : S ↦ N s ^ (-c : ℝ)) ν ∧
      ∫ s : S, N s ^ (-c : ℝ) ∂ν ≤
        (3 * 1) ^ (2 * card n ^ 2) * 3 * ν.real {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1⁻¹} :=
    integral_rpow_neg_le_of_measure_le (Continuous.measurable (by fun_prop)) (fun _ ↦ one_le_norm _)
      (by norm_num) (measure_ball_ne_top_of_isProperMap ν hj 1⁻¹) h_layers h_exp h_factor
  have h_split (s : S) :
      (2 / ‖((j s * y : U J) : Matrix n n ℂ)‖) ^ c = 2 ^ c * N s ^ (-c : ℝ) := by
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, div_pow, div_eq_mul_inv]
  have h_const : (2 : ℝ) ^ c * (3 ^ (2 * card n ^ 2) * 3) ≤ 16 ^ c :=
    calc _ ≤ (2 : ℝ) ^ c * 3 ^ c := by
          grw [← pow_succ, pow_le_pow_right₀ (by norm_num) (show 2 * card n ^ 2 + 1 ≤ c by lia)]
      _ ≤ 16 ^ c := by grw [← mul_pow, show (2 * 3 : ℝ) ≤ 16 by norm_num]
  simp only [h_split]
  refine ⟨h_int.const_mul _, ?_⟩
  calc ∫ s : S, 2 ^ c * N s ^ (-c : ℝ) ∂ν
      ≤ 2 ^ c * (3 ^ (2 * card n ^ 2) * 3) * ν.real {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1} := by
        grw [integral_const_mul, h_le, mul_one, inv_one, ← mul_assoc]
    _ ≤ 16 ^ c * ν.real {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1} := by gcongr

/-- The bound of `integral_decay_le` for the lower Lebesgue integral: for a proper `j : S →* U J`,
`ν` right invariant and finite on compact sets, `n ≥ 1` and `c > 8 n²`, the integral of
`(2 / ‖j s * y‖) ^ c` is at most `16 ^ c` times the measure of the set where `‖j s - 1‖ ≤ 1`. -/
theorem lintegral_decay_le :
    ∫⁻ s : S, ENNReal.ofReal ((2 / ‖((j s * y : U J) : Matrix n n ℂ)‖) ^ c) ∂ν ≤
      ENNReal.ofReal (16 ^ c) * ν {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1} := by
  obtain ⟨h_int, h_le⟩ := integral_decay_le ν hj hc y
  calc _ = ENNReal.ofReal (∫ s : S, (2 / ‖((j s * y : U J) : Matrix n n ℂ)‖) ^ c ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal h_int (.of_forall fun s ↦ by positivity)).symm
    _ ≤ ENNReal.ofReal (16 ^ c * ν.real {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1}) :=
        ENNReal.ofReal_le_ofReal h_le
    _ = ENNReal.ofReal (16 ^ c) * ν {s : S | ‖(j s : Matrix n n ℂ) - 1‖ ≤ 1} := by
        rw [ENNReal.ofReal_mul (by positivity),
          ofReal_measureReal (measure_ball_ne_top_of_isProperMap ν hj 1)]

end Decay

end New.DiscreteSeries

end HaarCovering
