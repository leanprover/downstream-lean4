module

import TauCeti.MeasureTheory.Group.Measure
public import Lib.Weil.Periods.Equivariant
import Lib.Weil.Periods.BesselIntegral

/-!
# Real and finite points of the Bessel group

The Bessel group `R(𝔸)` splits as `R(F_∞) × R(𝔸_fin)`, and both factors are unimodular. A function
on `R(𝔸)` that is supported on one coset of a level in the finite variable, and depends there only
on the real variable, has an integral that reduces to `R(F_∞)`.

Notions used in the statements:
* `G E ε = GInf E ε × Gf E ι` is the adelic unitary group `G(𝔸) = G_∞ × G_f`.
* `Y.besselGroup` is the Bessel (Fourier–Jacobi) subgroup `R(𝔸)` of the grading
  `Y : Grading V N X s` of the space `V : Space E ι ε` over the CM field `E` (both defined in
  earlier files); its real points `R(F_∞)` are `Y.besselReal`, and its finite points `R(𝔸_fin)` are
  `Y.besselFin`.
* A level `K` (`IsLevel K`) is an open subgroup of `G_f` inside the standard compact subgroup.
-/

@[expose] public section

open MeasureTheory Measure

noncomputable section

namespace New.Grading

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [DecidableEq X]
  {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} (Y : Grading V N X s)

/-- A real point `x` lies in `R(F_∞)` if and only if `(x, 1)` lies in the Bessel group `R(𝔸)`. -/
private lemma mem_besselReal_iff {x : GInf E ε} :
    x ∈ Y.besselReal ↔ ((x, 1) : G E ε) ∈ Y.besselGroup := Iff.rfl

/-- A finite point `t` lies in `R(𝔸_fin)` if and only if `(1, t)` lies in the Bessel group
`R(𝔸)`. -/
private lemma mem_besselFin_iff {t : Gf E ι} :
    t ∈ Y.besselFin ↔ ((1, t) : G E ε) ∈ Y.besselGroup := Iff.rfl

/-- A real point `s` and a finite point `t` of the Bessel group `R(𝔸)` give the point `(s, t)` of
`R(𝔸)`. -/
lemma mk_mem_besselGroup (z : Y.besselReal × Y.besselFin) :
    (((z.1 : GInf E ε), (z.2 : Gf E ι)) : G E ε) ∈ Y.besselGroup := by
  -- `(s, t) = (s, 1) (1, t)`, and both factors lie in the Bessel group.
  simpa using mul_mem (Y.mem_besselReal_iff.mp z.1.prop) (Y.mem_besselFin_iff.mp z.2.prop)

/-- The real component `r_∞` of a point `r` of the Bessel group `R(𝔸)` is a real point of the
Bessel group. -/
lemma fst_mem_besselReal (r : Y.besselGroup) : (r : G E ε).1 ∈ Y.besselReal := by
  -- `(r_∞, 1) = r (1, r_fin)⁻¹`, and `(1, r_fin)` lies in the Bessel group.
  have h_fin : ((1 : GInf E ε), (r : G E ε).2) ∈ Y.besselGroup :=
    Y.mem_besselFin_iff.mp (Y.snd_mem_besselFin r.prop)
  simpa [Y.mem_besselReal_iff, Prod.mul_def] using mul_mem r.prop (inv_mem h_fin)

/-- The decomposition `R(𝔸) = R(F_∞) × R(𝔸_fin)`: the map `(s, t) ↦ (s, t)` from the real points
times the finite points of the Bessel group to the Bessel group, as an isomorphism of
topological groups. -/
def besselProdEquiv : Y.besselReal × Y.besselFin ≃ₜ* Y.besselGroup where
  toFun z := ⟨(z.1.val, z.2.val), Y.mk_mem_besselGroup z⟩
  invFun r := (⟨r.val.1, Y.fst_mem_besselReal r⟩, ⟨r.val.2, Y.snd_mem_besselFin r.property⟩)
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- There is a positive scalar `c` such that `Y.besselProdEquiv` is measure preserving from the
product Haar measure on `R(F_∞) × R(𝔸_fin)` to `c • haar` on `R(𝔸)`. -/
lemma exists_measurePreserving_besselProdEquiv :
    ∃ c : NNReal, 0 < c ∧
      MeasurePreserving Y.besselProdEquiv (haar.prod haar) (c • (haar : Measure Y.besselGroup)) :=
  have : (haar.prod haar : Measure (Y.besselReal × Y.besselFin)).IsHaarMeasure :=
    prod.instIsHaarMeasure haar haar
  let ν : Measure Y.besselGroup := (haar.prod haar).map Y.besselProdEquiv
  have : ν.IsHaarMeasure := Y.besselProdEquiv.isHaarMeasure_map _
  ⟨haarScalarFactor ν haar, haarScalarFactor_pos_of_isHaarMeasure ν haar,
    Y.besselProdEquiv.continuous.measurable, isMulLeftInvariant_eq_smul ν haar⟩

/-- The product Haar measure on `Y.besselReal × Y.besselFin` is right invariant, by pulling back
the right-invariant Haar measure on `Y.besselGroup` along `Y.besselProdEquiv`. -/
private lemma isMulRightInvariant_haar_prod_bessel [Fintype X] :
    (haar.prod haar : Measure (Y.besselReal × Y.besselFin)).IsMulRightInvariant := by
  -- `R(𝔸)` is unimodular and `Y.besselProdEquiv` identifies `haar.prod haar` with `c • haar`.
  obtain ⟨c, -, h_mp⟩ := Y.exists_measurePreserving_besselProdEquiv
  -- Pulling `c • haar` back along the isomorphism gives the product measure.
  have h_emb : MeasurableEmbedding Y.besselProdEquiv :=
    Y.besselProdEquiv.toHomeomorph.measurableEmbedding
  rw [← h_emb.comap_map (haar.prod haar), h_mp.map_eq]
  exact IsMulRightInvariant.comap (c • haar)
    (f := Y.besselProdEquiv.toMulEquiv.toMonoidHom) h_emb

/-- The group `R(F_∞)` of real points of the Bessel subgroup `R` is unimodular: its left Haar
measure is right invariant. -/
theorem isMulRightInvariant_haar_besselReal [Fintype X] :
    (haar : Measure Y.besselReal).IsMulRightInvariant := by
  have h_prod : (haar.prod haar : Measure (Y.besselReal × Y.besselFin)).IsMulRightInvariant :=
    isMulRightInvariant_haar_prod_bessel Y
  have h_set {α : Type} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] [NeZero μ] :
      ∃ U, μ U ≠ 0 ∧ μ U ≠ ⊤ := by
    obtain ⟨U, -, -, hU, hU'⟩ := μ.exists_subset_measure_lt_top MeasurableSet.univ
      (measure_univ_pos.2 (NeZero.ne _))
    exact ⟨U, hU.ne', hU'.ne⟩
  exact ((isMulRightInvariant_prod_iff (by fun_prop) (by fun_prop) (h_set _) (h_set _)).mp h_prod).1

/-- Given `c > 0` such that `Y.besselProdEquiv` sends `haar × haar` to `c • haar` and an open
subset `J ⊆ Y.besselFin`, if `f (τ * Y.besselProdEquiv p) = a p.1 * J.indicator 1 p.2` for all `p`,
then `∫ r, f r ∂haar = (c⁻¹ * haar.real J) * ∫ s, a s ∂haar`. -/
private lemma integral_eq_of_besselProdEquiv {c : NNReal} (hc_pos : 0 < c)
    (h_mp : MeasurePreserving Y.besselProdEquiv (haar.prod haar) (c • haar))
    {J : Set Y.besselFin} (hJ_open : IsOpen J) (τ : Y.besselGroup)
    {f : Y.besselGroup → ℂ} {a : Y.besselReal → ℂ}
    (h_prod : ∀ p : Y.besselReal × Y.besselFin,
      f (τ * Y.besselProdEquiv p) = a p.1 * J.indicator 1 p.2) :
    ∫ r : Y.besselGroup, f r ∂haar =
      ((c⁻¹ : NNReal) * haar.real J : ℝ) * ∫ s : Y.besselReal, a s ∂haar := by
  calc ∫ r, f r ∂haar = ∫ r, f (τ * r) ∂haar := (integral_mul_left_eq_self f τ).symm
    _ = (c⁻¹ : NNReal) * ∫ p : Y.besselReal × Y.besselFin,
          a p.1 * J.indicator 1 p.2 ∂haar.prod haar := by
        rw [← inv_smul_smul₀ hc_pos.ne' (haar : Measure _), integral_smul_nnreal_measure,
          ← h_mp.integral_comp Y.besselProdEquiv.toHomeomorph.measurableEmbedding]
        simp [h_prod, NNReal.smul_def, Complex.real_smul]
    _ = ((c⁻¹ : NNReal) * haar.real J : ℝ) * ∫ s : Y.besselReal, a s ∂haar := by
        simp [integral_prod_mul, integral_indicator hJ_open.measurableSet, Set.univ_inter,
          mul_assoc, mul_comm]

/-- Given `c > 0` such that `Y.besselProdEquiv` sends `haar × haar` to `c • haar` and an open
subset `J ⊆ Y.besselFin` of nonzero Haar measure, any integrable function `f` on `Y.besselGroup`
with `f (Y.besselProdEquiv (s, t₀ * t)) = a s * J.indicator 1 t` has `a` integrable on
`Y.besselReal` and `∫ r, f r ∂haar = (c⁻¹ * haar.real J) * ∫ s, a s ∂haar`. -/
private lemma integrable_and_integral_eq_of_besselProdEquiv {c : NNReal}
    (hc_pos : 0 < c) (h_mp : MeasurePreserving Y.besselProdEquiv (haar.prod haar) (c • haar))
    {J : Set Y.besselFin} (hJ_open : IsOpen J) (hJ_pos : haar J ≠ 0) (t₀ : Y.besselFin)
    {f : Y.besselGroup → ℂ} {a : Y.besselReal → ℂ}
    (h_eq : ∀ (s : Y.besselReal) (t : Y.besselFin),
      f (Y.besselProdEquiv (s, t₀ * t)) = a s * J.indicator 1 t)
    (hf : Integrable f haar) :
    Integrable a haar ∧
      ∫ r : Y.besselGroup, f r ∂haar = ((c⁻¹ : NNReal) * haar.real J : ℝ) *
        ∫ s : Y.besselReal, a s ∂haar := by
  -- Translate by `t₀`; in the coordinates `(s, t)` the function is a product.
  let τ : Y.besselGroup := Y.besselProdEquiv (1, t₀)
  have h_prod (p : Y.besselReal × Y.besselFin) :
      f (τ * Y.besselProdEquiv p) = a p.1 * J.indicator 1 p.2 := by
    rw [← map_mul, Prod.mk_mul_mk, one_mul, h_eq]
  have h_int : Integrable (fun p : Y.besselReal × Y.besselFin ↦ a p.1 * J.indicator 1 p.2)
      (haar.prod haar) := by
    simpa only [Function.comp_def, h_prod] using
      (h_mp.integrable_comp_emb Y.besselProdEquiv.toHomeomorph.measurableEmbedding).2
        (hf.comp_mul_left τ).smul_measure_nnreal
  obtain ⟨t, ht, h_slice⟩ :=
    exists_mem_of_measure_ne_zero_of_ae hJ_pos (ae_restrict_of_ae h_int.prod_left_ae)
  exact ⟨by simpa [ht] using h_slice,
    Y.integral_eq_of_besselProdEquiv hc_pos h_mp hJ_open τ h_prod⟩

/-- Let `K` be a level and `J = R(𝔸_fin) ∩ K`. There is a constant `c ≠ 0`, the volume of `J`
for compatible Haar measures, with this property. Let `t₀` be a point of `R(𝔸_fin)`, and let `f`
be integrable on `R(𝔸)`, vanish off `R(F_∞) × t₀ J` and equal `a s` at the points `(s, t)` of this
set. Then `a` is integrable on `R(F_∞)` and `∫_{R(𝔸)} f = c ∫_{R(F_∞)} a`. -/
lemma exists_integral_eq_mul_integral_besselReal (K : Subgroup (Gf E ι)) [hK : IsLevel K] :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (t₀ : Y.besselFin) {f : Y.besselGroup → ℂ} {a : Y.besselReal → ℂ},
      (∀ (s : Y.besselReal) (t : Y.besselFin), f (Y.besselProdEquiv (s, t₀ * t)) =
        a s * (K : Set (Gf E ι)).indicator 1 (t : Gf E ι)) →
      Integrable f haar →
        Integrable a haar ∧
        ∫ r : Y.besselGroup, f r ∂haar = c * ∫ s : Y.besselReal, a s ∂haar := by
  -- `besselProdEquiv` carries the product Haar measure to `c • haar`.
  obtain ⟨c, hc_pos, h_mp⟩ := Y.exists_measurePreserving_besselProdEquiv
  let J : Set Y.besselFin := Subtype.val ⁻¹' K
  have hJ_open : IsOpen J := hK.isOpen.preimage continuous_subtypeVal
  have hJ_compact : IsCompact J :=
    (IsClosed.isClosedEmbedding_subtypeVal inferInstance).isCompact_preimage hK.isCompact
  have hJ_pos : haar J ≠ 0 := hJ_open.measure_ne_zero haar ⟨1, one_mem K⟩
  refine ⟨c⁻¹ * haar.real J, ?_, fun t₀ f a h_eq hf ↦
    Y.integrable_and_integral_eq_of_besselProdEquiv hc_pos h_mp hJ_open hJ_pos t₀ h_eq hf⟩
  simp [hc_pos.ne', Measure.real, ENNReal.toReal_eq_zero_iff, hJ_pos, hJ_compact.measure_ne_top]

end New.Grading

end
