module

import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
public import TauCeti.GroupTheory.Coset.CoverMultiplicity
import TauCeti.Topology.Algebra.Group.CoverMultiplicity
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import Lib.Weil.Periods.BesselIntegral
import Lib.Adelic.QuotientMeasure.UnfoldingInStages
import Lib.Adelic.Reduction.DefiniteClassSums
import Lib.DiscreteSeries.FlenstedJensen.PsiKTypes

/-!
# Integrals over a quotient as finite sums over cosets with controlled multiplicity

A finite set of cosets serves as a weighted fundamental domain. For subgroups `S`, `A`, `J` of `H`
and a finite `T ⊆ H ⧸ J`:
* `New.Seesaw.coverMultiplicity`: the number of classes in `S ⧸ (S ⊓ A)` that have a
  representative `r` with `t ∈ r • T` (zero if infinite).
* `New.Seesaw.exists_finset_coverMultiplicity_dvd_pow`: for `H = New.Gf E ι`, levels `J ≤ A` and a
  compact `D` on which the `q ^ n`-th powers of conjugates of `J` fall into `A`, a `T` stable under
  `S ⊓ A`. Its multiplicities are nonzero and divide powers of `q` on `T` and wherever the given
  property forces an `S`-orbit to meet `D`.
* `New.Grading.exists_integral_eq_sum_over_cut`: if the periods of a function over the Bessel
  subgroup factor over `T` and the multiplicities are non-zero on its support, its integral over the
  quotient of the adelic group `New.G E ε` by the rational points of `New.Grading.besselGroup` is a
  constant times a sum over `T` weighted by the inverse multiplicities.

In these names, a "cut" is such a finite set `T` of cosets.

Notions from other files:
* `New.G E ε = New.GInf E ε × New.Gf E ι`: the adelic unitary group, with its infinite and finite
  parts.
* `New.IsLevel J`: `J` is an open subgroup of the compact open subgroup `New.stdLevel E ι` of
  integral points of `New.Gf E ι`; its index there is `New.stdLevelIndex J`.
* `New.Grading.besselGroup`: the Bessel (Fourier–Jacobi) subgroup of `New.G E ε` attached to a
  grading, with finite part `New.Grading.besselFin` and rational points `New.Grading.ratBessel`.
* `Subgroup.quotMeasure`: the measure on a group that computes integrals over the quotient by a
  subgroup acting on the left; `New.Grading.besselMeasure` is this measure for the quotient of the
  Bessel subgroup by its rational points.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work.
-/

@[expose] public section

open MeasureTheory Measure Subgroup QuotientGroup MulAction Set Pointwise ProbabilityTheory

namespace New.Seesaw

section Group

variable {H : Type*} [Group H] {S A J : Subgroup H} (T : Finset (H ⧸ J))

variable (S A) in
/-- The multiplicity with which the translates of `T` under `S`, counted modulo `S ⊓ A`, cover `t`:
the number of classes in `S ⧸ (S ⊓ A)` that have a representative `r` with `r⁻¹ • t ∈ T`, and zero
if there are infinitely many. -/
noncomputable abbrev coverMultiplicity (t : H ⧸ J) : ℕ :=
  S.coverMultiplicity A (T : Set (H ⧸ J)) t

/-- The number `coverMultiplicity S A T t` of classes of `r ∈ S` modulo `S ⊓ A` with `r⁻¹ • t ∈ T`
is constant on the `S`-orbit of the coset `t ∈ H ⧸ J`. -/
lemma coverMultiplicity_smul (p : S) (t : H ⧸ J) :
    coverMultiplicity S A T (p • t) = coverMultiplicity S A T t :=
  Subgroup.coverMultiplicity_smul p.property t

/-- A union of `n ≥ 1` left cosets of a measurable subgroup `J` has measure `n * μ J` for any left
invariant measure `μ`. -/
lemma measure_union_cosets [MeasurableSpace H] [MeasurableMul H] {μ : Measure H}
    [IsMulLeftInvariant μ] (hJ : MeasurableSet (J : Set H)) {s : Set (H ⧸ J)} (hs : ncard s ≠ 0) :
    μ (QuotientGroup.mk (s := J) ⁻¹' s) = s.ncard * μ J := by
  lift s to Finset (H ⧸ J) using finite_of_ncard_ne_zero hs
  have h_class (t : H ⧸ J) :
      MeasurableSet (mk (s := J) ⁻¹' {t}) ∧ μ (mk (s := J) ⁻¹' {t}) = μ J := by
    obtain ⟨g, rfl⟩ := mk_surjective t
    -- The fibre over the class of `g` is the coset `g • J`.
    rw [show mk (s := J) ⁻¹' {↑g} = g • (J : Set H) from eq_class_eq_leftCoset J g, measure_smul]
    exact ⟨hJ.const_smul g, rfl⟩
  simp [← sum_measure_preimage_singleton _ fun t _ ↦ (h_class t).1, h_class]

end Group

section Levels

variable {E ι : Type*} [Field E] [CMType E] [Fintype ι] [DecidableEq ι]

/-- Let `S` and `J ≤ A ≤ B` be subgroups of the finite adelic unitary group `Gf E ι` with `J` and
`A` levels, and `q` a natural number. Let `D` be compact, such that each `x ∈ D` lies in `B` and has
an `n` with `(x * u * x⁻¹) ^ q ^ n ∈ A` for all `u ∈ J`. Let `W` be a property of points that forces
their `S`-orbit to meet `D`: if `W x` then `r * x ∈ D` for some `r ∈ S`. Then some finite set `T` of
cosets of `J` (a "cut") has three properties: (a) it is stable under `S ⊓ A`; (b) every `x` with
`x J ∈ T` lies in `B`; (c) whenever `x J ∈ T` or `W x`, the multiplicity
`coverMultiplicity S A T x`, the number of classes of `r ∈ S` modulo `S ⊓ A` with `r⁻¹ x J ∈ T`,
is nonzero and divides a power of `q`. -/
lemma exists_finset_coverMultiplicity_dvd_pow {S A J : Subgroup (Gf E ι)} [hA : IsLevel A]
    [hJ : IsLevel J]
    (hJA : J ≤ A) {D : Set (Gf E ι)} {q : ℕ} {B : Subgroup (Gf E ι)} (hD_compact : IsCompact D)
    {W : Gf E ι → Prop} (hAB : A ≤ B)
    (hD_mem_pow : ∀ x ∈ D, x ∈ B ∧ ∃ n : ℕ, ∀ u ∈ J, (x * u * x⁻¹) ^ q ^ n ∈ A)
    (hW_orbit : ∀ x : Gf E ι, W x → ∃ r ∈ S, r * x ∈ D) :
    ∃ T : Finset (Gf E ι ⧸ J),
      (∀ p : S, ↑p ∈ A → ∀ t : Gf E ι ⧸ J, t ∈ T ↔ p • t ∈ T) ∧
      (∀ ⦃x : Gf E ι⦄, ↑x ∈ T → x ∈ B) ∧
      ∀ x : Gf E ι, ↑x ∈ T ∨ W x →
        coverMultiplicity S A T x ≠ 0 ∧ ∃ j : ℕ, coverMultiplicity S A T x ∣ q ^ j := by
  -- The exponent supplied for `x` works for each `u ∈ J`.
  obtain ⟨T, hT, hB, hmult⟩ := S.exists_finset_coverMultiplicity_dvd_pow_of_le
    hA.isCompact hJ.isOpen hJA hAB hD_compact (fun x hx ↦ (hD_mem_pow x hx).1)
    (fun x hx u hu ↦ ((hD_mem_pow x hx).2).imp fun _ hn ↦ hn u hu) hW_orbit
  have stable (p : S) (hp : ↑p ∈ A) (t : Gf E ι ⧸ J) : t ∈ T → p • t ∈ T :=
    hT (p : Gf E ι) ⟨p.property, hp⟩ t
  refine ⟨T, fun p hp t ↦ ⟨stable p hp t, fun ht ↦ ?_⟩, fun _ hx ↦ hB _ hx, fun x hx ↦ hmult x hx⟩
  · simpa using stable p⁻¹ (A.inv_mem hp) _ ht

/-- Let `A` and `J` be levels in the finite adelic unitary group `Gf E ι`, let `η` be a left
invariant measure on the subgroup `S` giving `S ⊓ A` mass one, and let the finite set `T` of cosets
of `J` be stable under `S ⊓ A`. Let `m x = coverMultiplicity S A T x` be the number of classes of
`r ∈ S` modulo `S ⊓ A` with `r⁻¹ • x ∈ T`. The function equal to `1 / m` on `T` and zero off `T`,
evaluated at `u⁻¹ • t` and integrated over `u` in `S` against `η`, gives one if `m t ≠ 0` and zero
otherwise. -/
lemma lintegral_indicator_inv_coverMultiplicity {S A J : Subgroup (Gf E ι)} [hA : IsLevel A]
    [hJ : IsLevel J] {T : Finset (Gf E ι ⧸ J)} {η : Measure S} [IsMulLeftInvariant η]
    (hη : η (A.subgroupOf S) = 1)
    (hT : ∀ p : S, ↑p ∈ A → ∀ t : Gf E ι ⧸ J, t ∈ T ↔ p • t ∈ T) (t : Gf E ι ⧸ J) :
    ∫⁻ u : S, (indicator T (fun x : Gf E ι ⧸ J ↦ (coverMultiplicity S A T x : NNReal)⁻¹) (u⁻¹ • t) :
      NNReal) ∂η =
      {x : Gf E ι ⧸ J | coverMultiplicity S A T x ≠ 0}.indicator 1 t := by
  have : DiscreteTopology (Gf E ι ⧸ J) := discreteTopology hJ.isOpen
  let _ : MulAction S (Gf E ι ⧸ J) := inferInstance
  let _ : SMul S (Gf E ι ⧸ J) := SemigroupAction.toSMul
  let _ : HSMul S (Gf E ι ⧸ J) (Gf E ι ⧸ J) := instHSMul
  set R : Set S := {u | u⁻¹ • t ∈ T}
  have hR_meas : MeasurableSet R := ((isOpen_discrete (T : Set (Gf E ι ⧸ J))).preimage
    ((continuous_subtypeVal.comp continuous_inv).smul continuous_const)).measurableSet
  -- The multiplicity is constant on the orbit of `t`, so the integrand is the constant
  -- `1 / coverMultiplicity S A T t` on `R` and zero off `R`.
  trans ((coverMultiplicity S A T t : NNReal)⁻¹ : NNReal) * η R
  · rw [← lintegral_indicator_const hR_meas]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u⁻¹ • t ∈ T
    · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ R from hu), coverMultiplicity_smul]
    · rw [indicator_of_notMem hu, indicator_of_notMem (show u ∉ R from hu), ENNReal.coe_zero]
  by_cases h_ne : coverMultiplicity S A T t ≠ 0
  · -- `R` is a union of `coverMultiplicity S A T t` cosets of `S ⊓ A`, each of mass one.
    have hR_sat : R = QuotientGroup.mk (s := A.subgroupOf S) ⁻¹' (QuotientGroup.mk '' R) := by
      refine (subset_preimage_image _ R).antisymm fun r ⟨s, hs, hsr⟩ ↦ ?_
      have h_mem : r⁻¹ * s ∈ A.subgroupOf S := QuotientGroup.eq.mp hsr.symm
      have hs' := (hT (r⁻¹ * s) h_mem (s⁻¹ • t)).mp hs
      rwa [← mul_smul, mul_assoc, mul_inv_cancel, mul_one] at hs'
    have hR_ncard : (QuotientGroup.mk (s := A.subgroupOf S) '' R).ncard =
        coverMultiplicity S A T t := by
      let f : S ⧸ A.subgroupOf S → Gf E ι ⧸ A :=
        Quotient.lift (fun r : S ↦ (r.val : Gf E ι ⧸ A)) fun _ _ h ↦
          QuotientGroup.eq.2 (by simpa [leftRel_apply, mem_subgroupOf] using h)
      have hf : Function.Injective f := Quotient.ind₂ fun _ _ h ↦
        QuotientGroup.eq.2 (by simpa [f, QuotientGroup.eq, mem_subgroupOf] using h)
      rw [coverMultiplicity, Subgroup.coverMultiplicity_eq_ncard_image,
        ← ncard_image_of_injective _ hf, image_image]
      congr 1
      ext q
      simp [f, R, Subgroup.smul_def, and_assoc, and_left_comm]
    have hR_mass : η R = coverMultiplicity S A T t := by
      rw [hR_sat, measure_union_cosets hA.isOpen.preimage_val.measurableSet (hR_ncard.symm ▸ h_ne),
        hR_ncard, hη, mul_one]
    rw [hR_mass, indicator_of_mem h_ne, Pi.one_apply, ENNReal.coe_inv (Nat.cast_ne_zero.2 h_ne),
      ENNReal.coe_natCast,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 h_ne) (ENNReal.natCast_ne_top _)]
  · rw [not_not.mp h_ne, Nat.cast_zero, inv_zero, ENNReal.coe_zero, zero_mul,
      indicator_of_notMem h_ne]

/-- Let `J` be a level in the finite adelic unitary group `Gf E ι` (an open subgroup of the group
`stdLevel E ι` of integral points, which has volume one), `T` a finite set of cosets of `J`, and
`c`, `b` functions on `Gf E ι ⧸ J`. The integral over `Gf E ι` of `c • b` cut off to `T` is its sum
over `T` divided by the index `stdLevelIndex J` of `J` in `stdLevel E ι`. -/
lemma integral_indicator_smul_quotient {J : Subgroup (Gf E ι)} [hJ : IsLevel J]
    (T : Finset (Gf E ι ⧸ J)) (c : Gf E ι ⧸ J → NNReal) (b : Gf E ι ⧸ J → ℂ) :
    ∫ g : Gf E ι, indicator T c (g : Gf E ι ⧸ J) • b g =
      (stdLevelIndex J : ℂ)⁻¹ * ∑ t ∈ T, c t * b t := by
  -- `stdLevel E ι` has volume one, so `J` has volume one over its index.
  have h_vol : volume.real (J : Set (Gf E ι)) = (stdLevelIndex J : ℝ)⁻¹ :=
    measureReal_eq_inv_stdLevelIndex J
  -- Push forward to `Gf E ι ⧸ J`, where each point has mass `volume J`.
  calc
    _ = volume.real (J : Set (Gf E ι)) • ∑' t : Gf E ι ⧸ J, indicator T c t • b t :=
      integral_comp_quotientMk volume hJ.isOpen (fun t ↦ indicator T c t • b t)
    _ = _ := by
      rw [← indicator_smul_left, ← sum_eq_tsum_indicator]
      simp only [h_vol, NNReal.smul_def, Complex.real_smul, Complex.ofReal_inv,
        Complex.ofReal_natCast]

end Levels

section Bessel

variable {E ι X : Type} [Field E] [CMType E] [Fintype ι] [DecidableEq ι] [Fintype X]
  [DecidableEq X] {s : ℕ} {ε : ι → ℤˣ} {N : E} {V : Space E ι ε} {Y : Grading V N X s}

omit [Fintype X] in
/-- Let `Y` be a grading of the hermitian space `V`, `Y.besselGroup` its Bessel subgroup of `G E ε`
with Haar measure `haar`, and `Y.besselFin` the group of `u ∈ Gf E ι` with `(1, u)` in
`Y.besselGroup`. Let `β` be measurable on `G E ε`, of integral one over each orbit of
`Y.besselGroup`, let `η` be a left invariant measure on `Y.besselFin`, and let `φ` be measurable on
`Gf E ι`. The integral of the weight `g ↦ (∫ u, β (g.1, u) ∂η) * φ g.2` over the orbit of `t` under
`Y.besselGroup` is the integral of `u ↦ φ (u⁻¹ * t.2)` against `η`. -/
lemma lintegral_besselGroup_cutoff_mul {β : G E ε → ENNReal} (hβ_meas : Measurable β)
    (hβ : ∀ g : G E ε, ∫⁻ r : Y.besselGroup, β (r * g) ∂haar = 1) (η : Measure Y.besselFin)
    [SFinite η] [IsMulLeftInvariant η] {φ : Gf E ι → ENNReal} (hφ : Measurable φ) (t : G E ε) :
    ∫⁻ r : Y.besselGroup, (∫⁻ u : Y.besselFin, β ((r * t : G E ε).1, u) ∂η) * φ (r * t : G E ε).2
        ∂haar =
      ∫⁻ u : Y.besselFin, φ ((u : Gf E ι)⁻¹ * t.2) ∂η := by
  -- Substitute `r ↦ (1, u⁻¹) * r`, then `u ↦ r.2 * u`: this moves `r` from `φ` to `β`, whose orbit
  -- integral is one.
  calc
    _ = ∫⁻ u : Y.besselFin, ∫⁻ r : Y.besselGroup,
        β ((r * t : G E ε).1, u) * φ (r * t : G E ε).2 ∂haar ∂η := by
      rw [← lintegral_lintegral_swap (by fun_prop)]
      exact lintegral_congr fun r ↦ (lintegral_mul_const _ (by fun_prop)).symm
    _ = ∫⁻ u : Y.besselFin, ∫⁻ r : Y.besselGroup,
        β ((r * t : G E ε).1, u) * φ ((u : Gf E ι)⁻¹ * (r * t : G E ε).2) ∂haar ∂η := by
      refine lintegral_congr fun ⟨u, hu⟩ ↦ ?_
      rw [← lintegral_mul_left_eq_self _ (⟨(1, u⁻¹), Y.besselFin.inv_mem hu⟩ : Y.besselGroup)]
      simp only [coe_mul, Prod.mul_def, one_mul, mul_assoc]
    _ = ∫⁻ r : Y.besselGroup, ∫⁻ u : Y.besselFin,
        β (r * (t.1, (u : Gf E ι))) * φ ((u : Gf E ι)⁻¹ * t.2) ∂η ∂haar := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_congr fun ⟨r, hr⟩ ↦ ?_
      rw [← lintegral_mul_left_eq_self _ (⟨r.2, Y.snd_mem_besselFin hr⟩ : Y.besselFin)]
      simp only [coe_mul, Prod.mul_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    _ = _ := by
      rw [lintegral_lintegral_swap (by fun_prop)]
      refine lintegral_congr fun u ↦ ?_
      rw [lintegral_mul_const _ (by fun_prop), hβ, one_mul]

/-- Let `Y` be a grading of the hermitian space `V`, `Y.besselGroup` its Bessel subgroup of the
adelic unitary group `G E ε = GInf E ε × Gf E ι`, and `Y.ratBessel` the rational points of that
subgroup. Let `w` be a measurable weight on `G E ε` such that the integral of `r ↦ w (r * t)` over
`Y.besselGroup`, against its Haar measure `haar`, is one for `t` in the set `U` and zero
otherwise. Let `f` vanish off `U` and be measurable, left invariant (`FixesLeft`) under
`Y.ratBessel` and integrable on the quotient of `G E ε` by it. Then the integral of `f` over this
quotient is the `w`-weighted integral over `t` of the period of `r ↦ f (r * t)` over `Y.besselGroup`
modulo `Y.ratBessel`. -/
lemma integral_quotMeasure_eq_integral_withDensity {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] {w : G E ε → ENNReal} (hw : Measurable w)
    {U : Set (G E ε)}
    (h_orbit : ∀ t : G E ε, ∫⁻ r : Y.besselGroup, w (r * t) ∂haar = U.indicator 1 t)
    {f : G E ε → F} (hf_meas : Measurable f) (hf_rat : Y.ratBessel.FixesLeft f)
    (hf_int : Integrable f Y.ratBessel.quotMeasure) (hf_supp : ∀ g : G E ε, g ∉ U → f g = 0) :
    ∫ g : G E ε, f g ∂Y.ratBessel.quotMeasure =
      ∫ t : G E ε, ∫ r : Y.besselGroup, f (r * t) ∂Y.besselMeasure ∂volume.withDensity w := by
  -- The orbit integral is measurable and agrees with the indicator of `U`.
  have hU : MeasurableSet U := by
    have h_meas : Measurable (fun t : G E ε ↦
        ∫⁻ r : Y.besselGroup, w (r * t) ∂Measure.haar) :=
      Measurable.lintegral_prod_right (by fun_prop)
    exact (measurable_indicator_const_iff (1 : ENNReal)).mp (funext h_orbit ▸ h_meas)
  -- The map `(t, r) ↦ r * t` carries the weighted measure times Haar measure to the measure on `U`.
  have h_push : MeasurePreserving (fun p : G E ε × Y.besselGroup ↦ (p.2 : G E ε) * p.1)
      ((volume.withDensity w).prod haar) (volume.restrict U) := by
    rw [← withDensity_indicator_one hU, ← funext h_orbit]
    simpa only [Measure.inv_eq_self, Subgroup.smul_def, smul_eq_mul] using
      measurePreserving_smul_prod (ν := (haar : Measure Y.besselGroup)) (μ := volume) hw
  have h_restrict :
      Y.ratBessel.quotMeasure.restrict U = Y.ratBessel.quotMeasure (volume.restrict U) :=
    restrict_withDensity' U _
  -- Unfold in stages along the inclusion of `Y.besselGroup`, with `h_push` as the fibration.
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hf_supp, h_restrict]
  refine (integral_quotMeasure_stages _ haar id Y.besselGroup.subtype_injective h_push
    (map_subgroupOf_eq_of_le inf_le_right) hf_meas hf_rat ?_).2
  simpa only [h_restrict] using hf_int.restrict (s := U)

/-- For a product weight `α g.1 * ψ g.2` on `G E ε = GInf E ε × Gf E ι`, the weighted integral of a
product function `a g.1 * b g.2` is the product of the weighted integrals over the two factors. -/
lemma integral_withDensity_mul_eq_mul {𝕜 : Type*} [RCLike 𝕜] {α : GInf E ε → ENNReal}
    (hα : Measurable α) {ψ : Gf E ι → NNReal} (hψ : Measurable ψ) (a : GInf E ε → 𝕜)
    (b : Gf E ι → 𝕜) :
    ∫ t : G E ε, a t.1 * b t.2 ∂volume.withDensity (fun g : G E ε ↦ α g.1 * ψ g.2) =
      (∫ g : GInf E ε, a g ∂volume.withDensity α) * ∫ g : Gf E ι, ψ g • b g := by
  rw [volume_eq_prod, ← prod_withDensity hα hψ.coe_nnreal_ennreal, integral_prod_mul,
    integral_withDensity_eq_integral_smul hψ]

omit [Fintype X] in
/-- Given a level `A`, a left-invariant measure `η` on `Y.besselFin` giving
`Y.besselFin ⊓ A` mass one, a measurable cutoff `β` on `G E ε` with unit `Y.besselGroup`-orbit
integrals, a level `J`, and a finite cut `T ⊆ Gf E ι ⧸ J` stable under `Y.besselFin ⊓ A`, the
product weight `w g = α g.1 * ψ g.2` built from `α g = ∫⁻ u, β (g, u) ∂η` and
`ψ = indicator T (coverMultiplicity Y.besselFin A T ·)⁻¹` is measurable along with `α` and `ψ`.
Its integral over each `Y.besselGroup`-orbit equals the indicator of
`U = {g | coverMultiplicity Y.besselFin A T g.2 ≠ 0}`. -/
private lemma orbit_weight_properties (A : Subgroup (Gf E ι)) [IsLevel A]
    {η : Measure Y.besselFin} [IsMulLeftInvariant η]
    (hη : η (A.subgroupOf Y.besselFin) = 1) {β : G E ε → ENNReal} (hβ_meas : Measurable β)
    (hβ : ∀ g : G E ε, ∫⁻ r : Y.besselGroup, β (r * g) ∂haar = 1)
    {J : Subgroup (Gf E ι)} [hJ : IsLevel J] {T : Finset (Gf E ι ⧸ J)}
    (hT_stable : ∀ p : Y.besselFin, ↑p ∈ A → ∀ t : Gf E ι ⧸ J, t ∈ T ↔ p • t ∈ T) :
    let α (g : GInf E ε) : ENNReal := ∫⁻ u : Y.besselFin, β (g, u) ∂η
    let ψ : Gf E ι ⧸ J → NNReal :=
      indicator T fun t ↦ (coverMultiplicity Y.besselFin A T t : NNReal)⁻¹
    let w (g : G E ε) : ENNReal := α g.1 * ψ g.2
    let U : Set (G E ε) := {g | coverMultiplicity Y.besselFin A T g.2 ≠ 0}
    Measurable α ∧ (Measurable fun g : Gf E ι ↦ ψ g) ∧ Measurable w ∧
      ∀ t : G E ε, ∫⁻ r : Y.besselGroup, w (r * t) ∂haar = U.indicator 1 t := by
  intro α ψ w U
  have hA_open : IsOpen (A.subgroupOf Y.besselFin : Set Y.besselFin) :=
    IsLevel.isOpen.preimage_val
  have : IsHaarMeasure η :=
    isHaarMeasure_of_isCompact_nonempty_interior η (A.subgroupOf Y.besselFin : Set Y.besselFin)
      (IsLevel.isCompact (K := A)).preimage_val
      ⟨1, hA_open.interior_eq.ge (A.subgroupOf Y.besselFin).one_mem⟩
      (by rw [hη]; exact one_ne_zero) (by rw [hη]; exact ENNReal.one_ne_top)
  have hα_meas : Measurable α :=
    (hβ_meas.comp (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))
      ).lintegral_prod_right'
  have : DiscreteTopology (Gf E ι ⧸ J) := discreteTopology hJ.isOpen
  let _ : MulAction Y.besselFin (Gf E ι ⧸ J) := inferInstance
  let _ : SMul Y.besselFin (Gf E ι ⧸ J) := SemigroupAction.toSMul
  let _ : HSMul Y.besselFin (Gf E ι ⧸ J) (Gf E ι ⧸ J) := instHSMul
  have hψ_meas : Measurable fun g : Gf E ι ↦ ψ g :=
    ((continuous_of_discreteTopology (f := ψ)).comp QuotientGroup.continuous_mk).measurable
  have hw_meas : Measurable w :=
    (hα_meas.comp measurable_fst).mul (hψ_meas.coe_nnreal_ennreal.comp measurable_snd)
  refine ⟨hα_meas, hψ_meas, hw_meas, fun t ↦ ?_⟩
  calc
    _ = ∫⁻ u : Y.besselFin, ψ (u⁻¹ • (t.2 : Gf E ι ⧸ J)) ∂η :=
      lintegral_besselGroup_cutoff_mul hβ_meas hβ η hψ_meas.coe_nnreal_ennreal t
    _ = _ := lintegral_indicator_inv_coverMultiplicity hη hT_stable t.2

/-- Given a grading `Y` of the hermitian space `V`, a level `A` in `Gf E ι`, a left-invariant
measure `η` on `Y.besselFin` giving `Y.besselFin ⊓ A` mass one, a measurable cutoff `β` on
`G E ε` whose integral over every `Y.besselGroup`-orbit for the Haar measure `haar` is one, and a
function `a` on `GInf E ε`, let `α g = ∫⁻ u, β (g, u) ∂η`. For any level `J`, finite cut
`T ⊆ Gf E ι ⧸ J` stable under `Y.besselFin ⊓ A`, continuous `Y.ratBessel`-left-invariant integrable
function `f` on `G E ε`, and function `b` on `Gf E ι ⧸ J` such that
`m t = coverMultiplicity Y.besselFin A T t` is nonzero wherever `f ≠ 0` and the integral of
`r ↦ f (r * t)` over `Y.besselGroup` for `Y.besselMeasure`, at every `t` whose finite part maps into
`T`, equals `stdLevelIndex J * (a t.1 * b t.2)`, the quotient integral of `f` over `G E ε` modulo
`Y.ratBessel` equals `(∫ g, a g ∂volume.withDensity α) * ∑ t ∈ T, (m t)⁻¹ * b t`. -/
private lemma integral_eq_sum_over_cut_of_cutoff (A : Subgroup (Gf E ι)) [IsLevel A]
    (a : GInf E ε → ℂ) {η : Measure Y.besselFin} [IsMulLeftInvariant η]
    (hη : η (A.subgroupOf Y.besselFin) = 1) {β : G E ε → ENNReal} (hβ_meas : Measurable β)
    (hβ : ∀ g : G E ε, ∫⁻ r : Y.besselGroup, β (r * g) ∂haar = 1)
    {J : Subgroup (Gf E ι)} [hJ : IsLevel J] {T : Finset (Gf E ι ⧸ J)} {f : G E ε → ℂ}
    (b : Gf E ι ⧸ J → ℂ) (hf_cont : Continuous f) (hf_rat : Y.ratBessel.FixesLeft f)
    (hf_int : Integrable f Y.ratBessel.quotMeasure)
    (hT_stable : ∀ p : Y.besselFin, ↑p ∈ A → ∀ t : Gf E ι ⧸ J, t ∈ T ↔ p • t ∈ T)
    (hf_supp : ∀ g : G E ε, f g ≠ 0 → coverMultiplicity Y.besselFin A T g.2 ≠ 0)
    (h_period : ∀ t : G E ε, ↑t.2 ∈ T → ∫ r : Y.besselGroup, f (r * t) ∂Y.besselMeasure =
      stdLevelIndex J * (a t.1 * b t.2)) :
    ∫ g : G E ε, f g ∂Y.ratBessel.quotMeasure =
      (∫ g : GInf E ε, a g ∂volume.withDensity (fun g ↦ ∫⁻ u : Y.besselFin, β (g, u) ∂η)) *
        ∑ t ∈ T, (coverMultiplicity Y.besselFin A T t : ℂ)⁻¹ * b t := by
  -- From the cutoff `β` we build a weight `α g.1 * ψ g.2` whose integral over each orbit is `1` on
  -- `U = {coverMultiplicity ≠ 0}` and `0` off it. Unfolding in stages turns the integral into the
  -- weighted integral of the period; this factors, and the finite part is a sum over `T`.
  have h_props := orbit_weight_properties A hη hβ_meas hβ hT_stable
  extract_lets α ψ w U at h_props
  obtain ⟨hα_meas, hψ_meas, hw_meas, h_orbit⟩ := h_props
  have h_index : stdLevelIndex J ≠ 0 := isCompact_stdLevel.relIndex_ne_zero hJ.isOpen
  have h_finite_part : ∫ g : Gf E ι, ψ g • b g = (stdLevelIndex J : ℂ)⁻¹ *
      ∑ t ∈ T, (coverMultiplicity Y.besselFin A T t : ℂ)⁻¹ * b t :=
    (integral_indicator_smul_quotient T _ b).trans (by
      simp only [NNReal.coe_inv, NNReal.coe_natCast, Complex.ofReal_inv, Complex.ofReal_natCast])
  calc
    _ = ∫ t : G E ε, ∫ r : Y.besselGroup, f (r * t) ∂Y.besselMeasure ∂volume.withDensity w :=
      integral_quotMeasure_eq_integral_withDensity hw_meas h_orbit hf_cont.measurable hf_rat
        hf_int fun g hg ↦ not_imp_comm.1 (hf_supp g) hg
    -- The weight vanishes unless `t.2 ∈ T`, where `h_period` gives the period.
    _ = ∫ t : G E ε, (stdLevelIndex J : ℂ) * (a t.1 * b t.2) ∂volume.withDensity w := by
      refine integral_congr_ae ((ae_withDensity_iff hw_meas).2 (.of_forall fun t ht ↦ ?_))
      exact h_period t (by_contra fun h ↦ ht (by
        simp only [w, ψ, indicator_of_notMem h, ENNReal.coe_zero, mul_zero]))
    _ = stdLevelIndex J * ((∫ g, a g ∂volume.withDensity α) * ∫ g : Gf E ι, ψ g • b g) := by
      rw [integral_const_mul, integral_withDensity_mul_eq_mul hα_meas hψ_meas a fun g ↦ b g]
    _ = _ := by
      rw [h_finite_part, mul_left_comm, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 h_index)]

/-- Let `Y` be a grading of the hermitian space `V`, with Bessel subgroup `Y.besselGroup` of
`G E ε`, finite part `Y.besselFin` and rational points `Y.ratBessel`. Given a level `A` and a
function `a` on `GInf E ε`, there is a constant `κ` with the following property. For every level
`J`, finite set `T ⊆ Gf E ι ⧸ J` (the "cut"), function `f` on `G E ε` and function `b` on
`Gf E ι ⧸ J`, the integral of `f` over the quotient of `G E ε` by `Y.ratBessel` is
`κ * ∑ t ∈ T, b t / m t`, where `m t = coverMultiplicity Y.besselFin A T t` counts the classes of
`r ∈ Y.besselFin` modulo `A` with `r⁻¹ • t ∈ T`, whenever:
* `hf_cont`, `hf_rat`, `hf_int`: `f` is continuous, left invariant under `Y.ratBessel` (`FixesLeft`)
  and integrable for `Y.ratBessel.quotMeasure`, the measure of integration over the quotient;
* `hT_stable`: `T` is stable under `Y.besselFin ⊓ A`;
* `hf_supp`: `m ≠ 0` at the finite part of each point where `f ≠ 0`;
* `h_period`: at each `t` with finite part in `T`, the integral of `r ↦ f (r * t)` over
  `Y.besselGroup` modulo `Y.ratBessel` is the index `stdLevelIndex J` of `J` in `stdLevel E ι` times
  `a t.1 * b t.2`. -/
lemma _root_.New.Grading.exists_integral_eq_sum_over_cut (A : Subgroup (Gf E ι)) [hA : IsLevel A]
    (a : GInf E ε → ℂ) :
    ∃ κ : ℂ, ∀ {J : Subgroup (Gf E ι)} [IsLevel J] {T : Finset (Gf E ι ⧸ J)} {f : G E ε → ℂ}
      (b : Gf E ι ⧸ J → ℂ) (_hf_cont : Continuous f) (_hf_rat : Y.ratBessel.FixesLeft f)
      (_hf_int : Integrable f Y.ratBessel.quotMeasure)
      (_hT_stable : ∀ p : Y.besselFin, ↑p ∈ A → ∀ t : Gf E ι ⧸ J, t ∈ T ↔ p • t ∈ T)
      (_hf_supp : ∀ g : G E ε, f g ≠ 0 → coverMultiplicity Y.besselFin A T g.2 ≠ 0)
      (_h_period : ∀ t : G E ε, ↑t.2 ∈ T → ∫ r : Y.besselGroup, f (r * t) ∂Y.besselMeasure =
        stdLevelIndex J * (a t.1 * b t.2)),
      ∫ g : G E ε, f g ∂Y.ratBessel.quotMeasure =
        κ * ∑ t ∈ T, (coverMultiplicity Y.besselFin A T t : ℂ)⁻¹ * b t := by
  -- Choose the Haar measure `η` on `Y.besselFin` giving `Y.besselFin ⊓ A` mass one and a cutoff `β`
  -- for `Y.besselGroup` on `G E ε`, then apply `integral_eq_sum_over_cut_of_cutoff`.
  let K : TopologicalSpace.PositiveCompacts Y.besselFin :=
    ⟨⟨A.subgroupOf Y.besselFin, hA.isCompact.preimage_val⟩,
      ⟨1, hA.isOpen.preimage_val.interior_eq.ge A.one_mem⟩⟩
  let η : Measure Y.besselFin := haarMeasure K
  obtain ⟨β, hβ_meas, hβ⟩ : ∃ β : G E ε → ENNReal, Measurable β ∧
      ∀ g : G E ε, ∫⁻ r : Y.besselGroup, β (r * g) ∂haar = 1 :=
    (hasCutoff_of_proper : HasCutoff (haar : Measure Y.besselGroup) (G E ε)).out
  exact ⟨∫ g : GInf E ε, a g ∂volume.withDensity (fun g ↦ ∫⁻ u : Y.besselFin, β (g, u) ∂η),
    fun b hf_cont hf_rat hf_int hT_stable hf_supp h_period ↦
      integral_eq_sum_over_cut_of_cutoff A a haarMeasure_self hβ_meas hβ b hf_cont hf_rat hf_int
        hT_stable hf_supp h_period⟩

end Bessel

end New.Seesaw
