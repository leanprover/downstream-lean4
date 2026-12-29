module

public import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Pi
public import Lib.Adelic.QuotientMeasure.Basic
public import TauCeti.Algebra.Group.Units.UnitOrOne
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Kernel.L2Contraction
import TauCeti.MeasureTheory.Integral.Lebesgue.SublevelGrowth

/-!
# Product measures, layer cake bounds, cocompact subgroups and L² bounds of integral operators

This file rearranges the coordinates of finite powers of a σ-finite measure space, bounds integrals
of negative powers under polynomial volume growth by a layer cake argument, shows that continuous
functions on a group G that are left invariant under a cocompact subgroup Γ are integrable for
finite measures on G, and passes L² bounds of integral operators with measurable, integrable kernels
to finite products. It also contains Tonelli's theorem for finite products, products of cocompact
subgroups, and a small construction, `New.padTuple`.

Among the imported notions in the statements are `Subgroup.FixesLeft Γ F`, meaning `F (γ g) = F g`
for `γ ∈ Γ`, and the following.

* `Subgroup.IsCocompact Γ`: some compact set `C ⊆ G` meets every orbit `Γg`.

## Main definitions and results

* `New.lintegral_rpow_neg_le_of_measure_sublevel_le`: if the sublevel sets `{u ≤ R}` of a
  function `u ≥ 1` have measure at most `(K R^e)^d V`, with `K ≥ 0`, then the integral of `u^(-A)`
  has an explicit bound for `A > e d`. The measure is arbitrary, so the result also bounds sums
  (counting measure). For finite `V`, `New.integrable_rpow_neg_of_measure_sublevel_le` and
  `New.integral_rpow_neg_le_of_measure_sublevel_le` are the forms for the Bochner integral;
  `New.DiscreteSeries.integral_rpow_neg_le_of_measure_le` joins them.
* `New.integrable_of_isCocompact`: continuous left Γ-invariant functions are integrable for finite
  measures on G.
* `New.IsL2Contraction`: a finite family of kernels defines an operator of norm at most one between
  two `L²` spaces, tested on bounded measurable functions. By `New.IsL2Contraction.pi`, the bound
  passes to the product of finitely many such families, for σ-finite measures and measurable kernels
  that are integrable in the last variable.
-/

@[expose] public section

/-! ## Regrouping, currying and flipping coordinates of product measures -/

section ProductMeasure

open MeasureTheory Sigma

variable {Y ι κ : Type*} {α : Type*} {n : ι → Type*} [Fintype Y] [Fintype ι] [Fintype κ]
  [∀ i : ι, Fintype (n i)] [MeasureSpace α] [SigmaFinite (volume : Measure α)]

/-- For a bijection `e` from the disjoint union of the finite types `n i` onto `Y`, the regrouping
map `α^Y → ∏ i, α^(n i)`, `x ↦ (x (e ⟨i, j⟩))_{i, j}`, preserves the product volume measures. -/
lemma New.measurePreserving_sigma (e : Sigma n ≃ Y) :
    MeasurePreserving fun (x : Y → α) (i : ι) (j : n i) ↦ x (e ⟨i, j⟩) :=
  (TauCeti.measurePreserving_piCurry (fun (i : ι) (_ : n i) ↦ (volume : Measure α))).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Y ↦ α) e).symm

/-- Exchanging the two indices, `(α^κ)^ι → (α^ι)^κ`, preserves the product volume measures. -/
lemma New.measurePreserving_flip : MeasurePreserving (flip : (ι → κ → α) → κ → ι → α) :=
  -- Uncurry, then curry again with the two indices swapped.
  (measurePreserving_sigma ((Equiv.sigmaEquivProd κ ι).trans (.prodComm κ ι))).comp
    (TauCeti.measurePreserving_curry (fun (_ : ι) (_ : κ) ↦ (volume : Measure α))).symm

end ProductMeasure

/-! ## A layer cake bound for negative powers -/

section LayerCake

open MeasureTheory Set Real Filter

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {u : S → ℝ} {K A c : ℝ} {e d : ℕ}
  {V : ENNReal}

/-- If `ν {s | u s ≤ R} ≤ ENNReal.ofReal ((K * R ^ e) ^ d) * V` for all `R ≥ 1`, then for each
`R ≥ 1` the sublevel-set measure is at most
`ENNReal.ofReal (R ^ ((e * d : ℕ) : ℝ)) * (ENNReal.ofReal (K ^ d) * V)`, the form used by the
layer-cake estimates. -/
private lemma measure_sublevel_le_rpow
    (h_vol : ∀ R ≥ (1 : ℝ), ν {s : S | u s ≤ R} ≤ ENNReal.ofReal ((K * R ^ e) ^ d) * V)
    (R : ℝ) (hR : 1 ≤ R) :
    ν {s : S | u s ≤ R} ≤
      ENNReal.ofReal (R ^ ((e * d : ℕ) : ℝ)) * (ENNReal.ofReal (K ^ d) * V) := by
  refine (h_vol R hR).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Real.rpow_natCast, mul_pow, ← pow_mul,
    mul_comm (K ^ d)]

/-- Layer cake bound for a negative power. Let `u ≥ 1` and suppose that
`ν {u ≤ R} ≤ (K R^e)^d V` for all `R ≥ 1`. If `e d < A` and `A ≤ c (A - e d)`, then
the Lebesgue integral of `u^(-A)` is at most `K^d c V`. -/
lemma New.lintegral_rpow_neg_le_of_measure_sublevel_le
    (hu : ∀ s : S, 1 ≤ u s)
    (h_vol : ∀ R ≥ (1 : ℝ), ν {s : S | u s ≤ R} ≤ ENNReal.ofReal ((K * R ^ e) ^ d) * V)
    (hA : e * d < A) (hc : A ≤ c * (A - e * d)) :
    ∫⁻ s : S, ENNReal.ofReal (u s ^ (-A)) ∂ν ≤ ENNReal.ofReal (K ^ d * c) * V := by
  have hA_pos : 0 < A := (show (0 : ℝ) ≤ e * d by positivity).trans_lt hA
  have h_gap : 0 < A - e * d := sub_pos.mpr hA
  have hc_nonneg : 0 ≤ c := nonneg_of_mul_nonneg_left (hA_pos.le.trans hc) h_gap
  calc ∫⁻ s : S, ENNReal.ofReal (u s ^ (-A)) ∂ν
      ≤ ENNReal.ofReal (A / (A - ((e * d : ℕ) : ℝ))) * (ENNReal.ofReal (K ^ d) * V) :=
        TauCeti.lintegral_ofReal_rpow_neg_le_of_measure_le_rpow
          (.of_forall hu) hA_pos (by simpa using hA) (measure_sublevel_le_rpow h_vol)
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal (K ^ d) * V) := by
        gcongr
        rw [Nat.cast_mul, div_le_iff₀ h_gap]
        exact hc
    _ = ENNReal.ofReal (K ^ d * c) * V := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc_nonneg, mul_comm c]

/-- Let `u ≥ 1` be measurable and suppose that `ν {u ≤ R} ≤ (K R^e)^d V` for all `R ≥ 1`, and
`V` is finite. Then `u^(-A)` is integrable for `A > e d`. -/
lemma New.integrable_rpow_neg_of_measure_sublevel_le (hu_meas : Measurable u)
    (hu : ∀ s : S, 1 ≤ u s) (hV : V ≠ ⊤)
    (h_vol : ∀ R ≥ (1 : ℝ), ν {s : S | u s ≤ R} ≤ ENNReal.ofReal ((K * R ^ e) ^ d) * V)
    (hA : e * d < A) :
    Integrable (fun s : S ↦ u s ^ (-A)) ν := by
  exact TauCeti.integrable_rpow_neg_of_measure_le_rpow hu_meas.aemeasurable (.of_forall hu)
    ((show (0 : ℝ) ≤ e * d by positivity).trans_lt hA) (by simpa using hA)
    (by finiteness) (measure_sublevel_le_rpow h_vol)

/-- Let `u ≥ 1` be measurable and suppose that `ν {u ≤ R} ≤ (K R^e)^d V` for all `R ≥ 1`, where
`K ≥ 0` and `V` is finite. If `e d < A` and `A ≤ c (A - e d)`, then `∫ u^(-A) dν ≤ K^d c V`. -/
lemma New.integral_rpow_neg_le_of_measure_sublevel_le (hu_meas : Measurable u)
    (hu : ∀ s : S, 1 ≤ u s) (hK : 0 ≤ K) (hV : V ≠ ⊤)
    (h_vol : ∀ R ≥ (1 : ℝ), ν {s : S | u s ≤ R} ≤ ENNReal.ofReal ((K * R ^ e) ^ d) * V)
    (hA : e * d < A) (hc : A ≤ c * (A - e * d)) :
    ∫ s : S, u s ^ (-A) ∂ν ≤ K ^ d * c * V.toReal := by
  have hA_nonneg : 0 ≤ A := (show (0 : ℝ) ≤ e * d by positivity).trans hA.le
  have hc_nonneg : 0 ≤ c := nonneg_of_mul_nonneg_left (hA_nonneg.trans hc) (sub_pos.mpr hA)
  calc ∫ s : S, u s ^ (-A) ∂ν = (∫⁻ s : S, .ofReal (u s ^ (-A)) ∂ν).toReal :=
        integral_eq_lintegral_of_nonneg_ae
          (.of_forall fun s ↦ rpow_nonneg (zero_le_one.trans (hu s)) (-A))
          (hu_meas.pow_const (-A)).aestronglyMeasurable
    _ ≤ (ENNReal.ofReal (K ^ d * c) * V).toReal :=
        ENNReal.toReal_mono (by finiteness)
          (lintegral_rpow_neg_le_of_measure_sublevel_le hu h_vol hA hc)
    _ = K ^ d * c * V.toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Let `u ≥ 1` be measurable and suppose that `ν {u ≤ R} ≤ (K R^e)^d V` for all `R ≥ 1`, where
`K ≥ 0` and `V` is finite. If `e d < A` and `A ≤ c (A - e d)`, then `u^(-A)` is integrable and
`∫ u^(-A) dν ≤ K^d c V`. -/
lemma New.DiscreteSeries.integral_rpow_neg_le_of_measure_le {ν : Measure S} {u : S → ℝ} {K A c : ℝ}
    {e d : ℕ} {V : ENNReal} (hu_meas : Measurable u) (hu : ∀ s : S, 1 ≤ u s) (hK : 0 ≤ K)
    (hV : V ≠ ⊤) (h_vol : ∀ R ≥ (1 : ℝ), ν {s : S | u s ≤ R} ≤ ENNReal.ofReal ((K * R ^ e) ^ d) * V)
    (hA : e * d < A) (hc : A ≤ c * (A - e * d)) :
    Integrable (fun s : S ↦ u s ^ (-A)) ν ∧ ∫ s : S, u s ^ (-A) ∂ν ≤ K ^ d * c * V.toReal :=
  ⟨integrable_rpow_neg_of_measure_sublevel_le hu_meas hu hV h_vol hA,
    integral_rpow_neg_le_of_measure_sublevel_le hu_meas hu hK hV h_vol hA hc⟩

end LayerCake

/-! ## Cocompact subgroups -/

section CocompactIntegrable

open MeasureTheory

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {Γ : Subgroup G}

/-- A continuous function fixed on the left by a cocompact subgroup has bounded norm. -/
lemma New.exists_norm_le_of_isCocompact (hΓ : Γ.IsCocompact) {E : Type*} [SeminormedAddGroup E]
    {F : G → E} (hF_cont : Continuous F) (hF_inv : Γ.FixesLeft F) :
    ∃ M : ℝ, ∀ g : G, ‖F g‖ ≤ M := by
  -- By invariance every value of `F` is taken on the compact set `C`.
  obtain ⟨C, hC, h_cover⟩ := hΓ
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hF_cont.continuousOn
  refine ⟨M, fun g ↦ ?_⟩
  obtain ⟨γ, hγ, h_mem⟩ := h_cover g
  rw [← hF_inv γ hγ g]
  exact hM (γ * g) h_mem

/-- If the subgroup `Γ` of `G` is cocompact (some compact set meets every orbit `Γg`), then a
continuous function `F : G → E` into a normed group with `F (γ g) = F g` for `γ ∈ Γ` is integrable
for every finite measure on `G`. -/
lemma New.integrable_of_isCocompact (hΓ : Γ.IsCocompact) [MeasurableSpace G]
    [OpensMeasurableSpace G] {μ : Measure G} [IsFiniteMeasure μ] {E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopologyEither G E] {F : G → E}
    (hF_cont : Continuous F) (hF_inv : Γ.FixesLeft F) :
    Integrable F μ := by
  obtain ⟨M, hM⟩ := exists_norm_le_of_isCocompact hΓ hF_cont hF_inv
  exact .of_bound hF_cont.aestronglyMeasurable M (.of_forall hM)

/-- If `Γ ≤ G` and `Δ ≤ H` are cocompact (some compact set meets every orbit of left
multiplication), then `Γ × Δ` is cocompact in `G × H`. -/
lemma New.isCocompact_prod {Δ : Subgroup H} (hΓ : Γ.IsCocompact) (hΔ : Δ.IsCocompact) :
    (Γ.prod Δ).IsCocompact := by
  -- The product of the two compact sets meets every orbit.
  obtain ⟨C, hC, hC_cover⟩ := hΓ
  obtain ⟨D, hD, hD_cover⟩ := hΔ
  refine ⟨C ×ˢ D, hC.prod hD, fun ⟨g, h⟩ ↦ ?_⟩
  obtain ⟨γ, hγ, hγg⟩ := hC_cover g
  obtain ⟨δ, hδ, hδh⟩ := hD_cover h
  exact ⟨(γ, δ), Subgroup.mem_prod.2 ⟨hγ, hδ⟩, Set.mk_mem_prod hγg hδh⟩

end CocompactIntegrable

/-! ## Tonelli for products, L² contractions, padded tuples and units -/

section IntegralOperators

open MeasureTheory Measure Fin Fintype

namespace New

variable {V Y X I A : Type*} [MeasurableSpace Y] {μ : Measure Y} [MeasurableSpace X] [Monoid A]

/-- The bound `‖x.toReal • v‖ₑ ≤ x * ‖v‖ₑ`; for `x = ∞` the left side is `0`. -/
lemma enorm_toReal_smul_le [SeminormedAddCommGroup V] [NormedSpace ℝ V] (x : ENNReal) (v : V) :
    ‖x.toReal • v‖ₑ ≤ x * ‖v‖ₑ := by
  cases x with
  | top => simp
  | coe r => simp [eNorm_smul]

/-- Let `φ` be measurable with values in `[0, ∞]` and `F` almost everywhere strongly measurable.
If `∫⁻ φ ‖F‖` is finite, then `φ • F` is integrable (`φ = ∞` is read as `0`). -/
lemma integrable_toReal_smul [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : Y → ENNReal} {F : Y → V} (hφ : Measurable φ)
    (hF : AEStronglyMeasurable F μ) (h_fin : ∫⁻ y : Y, φ y * ‖F y‖ₑ ∂μ < ⊤) :
    Integrable (fun y : Y ↦ (φ y).toReal • F y) μ :=
  ⟨hφ.ennreal_toReal.aestronglyMeasurable.smul hF,
    (lintegral_mono fun y ↦ enorm_toReal_smul_le (φ y) (F y)).trans_lt h_fin⟩

/-- If `f` is jointly measurable in `(x, y)` and `μ` is s-finite, then `x ↦ ∫ y, f x y ∂μ` is
measurable. -/
@[fun_prop]
lemma measurable_integral [NormedAddCommGroup V] [NormedSpace ℝ V] [SFinite μ]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {f : X → Y → V} (hf : Measurable ↿f) :
    Measurable fun x : X ↦ ∫ y : Y, f x y ∂μ :=
  hf.stronglyMeasurable.integral_prod_right.measurable

/-! ### `L²` bounds of integral operators -/

/-- The finite family of kernels `k i : X → Y → ℂ`, integrated against `μ`, satisfies the bound
`∫ ∑ᵢ |∫ φ(y) kᵢ(x, y) dμ(y)|² dm(x) ≤ ∫ |φ|² dn` for every bounded measurable `φ : Y → ℂ`.
For measurable kernels that are integrable in `y`, this says that the integral operator from
`L²(Y, n)` to `L²(X, m)^I` has norm at most one on bounded functions. -/
def IsL2Contraction [Fintype I] (m : Measure X) (μ n : Measure Y) (k : I → X → Y → ℂ) : Prop :=
  ∀ (φ : Y → ℂ) (C : ℝ), Measurable φ → (∀ y : Y, ‖φ y‖ ≤ C) →
    ∫⁻ x : X, ∑ i : I, ‖∫ y : Y, φ y * k i x y ∂μ‖ₑ ^ 2 ∂m ≤ ∫⁻ y : Y, ‖φ y‖ₑ ^ 2 ∂n

namespace IsL2Contraction

private lemma iff_tauceti [Fintype I] {m : Measure X} {n : Measure Y} {k : I → X → Y → ℂ} :
    IsL2Contraction m μ n k ↔ TauCeti.IsL2Contraction m μ n k :=
  TauCeti.isL2Contraction_iff.symm

/-- Let `k` and `k'` be finite families of measurable kernels, integrable in the last variable
against `μ` and `μ'`, each satisfying `IsL2Contraction`. For `k` this means
`∫ ∑ i, |∫ φ y * k i x y dμ|² dm ≤ ∫ |φ|² dn` for every bounded measurable `φ`. Then, for s-finite
measures, the family of products `k i x y * k' i' x' y'`, indexed by `I × I'`, satisfies the same
bound for the product measures `m.prod m'`, `μ.prod μ'` and `n.prod n'`. -/
lemma prod {X' Y' I' : Type*} [MeasurableSpace X'] [MeasurableSpace Y'] [Fintype I]
    [Fintype I'] {m : Measure X} {m' : Measure X'} {n : Measure Y} {μ' n' : Measure Y'} [SFinite m]
    [SFinite μ] [SFinite μ'] [SFinite n] [SFinite n'] {k : I → X → Y → ℂ}
    {k' : I' → X' → Y' → ℂ} (hk : ∀ i : I, Measurable ↿(k i)) (hk' : ∀ i : I', Measurable ↿(k' i))
    (hi : ∀ (i : I) (x : X), Integrable (k i x) μ)
    (hi' : ∀ (i : I') (x : X'), Integrable (k' i x) μ') (h : IsL2Contraction m μ n k)
    (h' : IsL2Contraction m' μ' n' k') :
    IsL2Contraction (m.prod m') (μ.prod μ') (n.prod n')
      fun (i : I × I') (x : X × X') (y : Y × Y') ↦ k i.1 x.1 y.1 * k' i.2 x.2 y.2 := by
  exact iff_tauceti.mpr
    (TauCeti.IsL2Contraction.prod hk hk' hi hi' (iff_tauceti.mp h) (iff_tauceti.mp h'))

/-- The bound `New.IsL2Contraction` is unchanged by renaming the indices of the family and by
measure preserving measurable equivalences in the two variables. -/
lemma of_comp_equiv {X' Y' I' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    [Fintype I] [Fintype I'] {m : Measure X} {m' : Measure X'} {n : Measure Y} {μ' n' : Measure Y'}
    {k : I → X → Y → ℂ} {k' : I' → X' → Y' → ℂ} (EI : I' ≃ I) {EX : X' ≃ᵐ X} {EY : Y' ≃ᵐ Y}
    (hm : MeasurePreserving EX m' m) (hμ : MeasurePreserving EY μ' μ)
    (hn : MeasurePreserving EY n' n)
    (h_kernel : ∀ (i : I') (x : X') (y : Y'), k (EI i) (EX x) (EY y) = k' i x y)
    (h : IsL2Contraction m' μ' n' k') :
    IsL2Contraction m μ n k := by
  intro φ C _ hC
  -- After the changes of variables this is the bound for `k'`, applied to `φ ∘ EY`.
  simp only [← hm.map_eq, ← hμ.map_eq, ← hn.map_eq, lintegral_map_equiv, integral_map_equiv,
    ← EI.sum_comp, h_kernel]
  exact h (fun y ↦ φ (EY y)) C (by fun_prop) fun y ↦ hC (EY y)

/-- The case of `New.IsL2Contraction.pi` in which the factors are indexed by `Fin N`. Suppose that,
for each `j`, the finite family of kernels `k j i : X → Y → ℂ` is jointly measurable, integrable in
`y` against `μ j`, and an L² contraction for the σ-finite measures `m j`, `μ j`, `n j`; an L²
contraction means `∫ ∑ᵢ |∫ φ(y) kᵢ(x, y) dμ(y)|² dm(x) ≤ ∫ |φ|² dn` for every bounded measurable
`φ`. Then the product kernels `(x, y) ↦ ∏ j, k j (i j) (x j) (y j)`, indexed by `i : ∀ j, I j`, form
an L² contraction for `Measure.pi m`, `Measure.pi μ`, `Measure.pi n`. -/
lemma pi_fin {N : ℕ} {I : Fin N → Type*} [∀ j : Fin N, Fintype (I j)]
    {m : Fin N → Measure X} {μ n : Fin N → Measure Y} [∀ j : Fin N, SigmaFinite (m j)]
    [∀ j : Fin N, SigmaFinite (μ j)] [∀ j : Fin N, SigmaFinite (n j)]
    {k : ∀ j : Fin N, I j → X → Y → ℂ} (hk : ∀ (j : Fin N) (i : I j), Measurable ↿(k j i))
    (hi : ∀ (j : Fin N) (i : I j) (x : X), Integrable (k j i x) (μ j))
    (h : ∀ j : Fin N, IsL2Contraction (m j) (μ j) (n j) (k j)) :
    IsL2Contraction (Measure.pi m) (Measure.pi μ) (Measure.pi n)
      fun (i : ∀ j : Fin N, I j) (x : Fin N → X) (y : Fin N → Y) ↦
        ∏ j : Fin N, k j (i j) (x j) (y j) := by
  -- Induct on `N`: split off the factor `0` and apply `IsL2Contraction.prod`.
  induction N with
  | zero =>
    -- no factor: all three measures are Dirac measures on a point and the kernel is `1`
    simp [IsL2Contraction, pi_of_empty _, prod_empty]
  | succ N ih =>
    -- `k'` is the product of the kernels other than `k 0`
    let k' (i : ∀ j : Fin N, I j.succ) (x : Fin N → X) (y : Fin N → Y) : ℂ :=
      ∏ j : Fin N, k j.succ (i j) (x j) (y j)
    have h_rest : IsL2Contraction (.pi fun j : Fin N ↦ m j.succ) (.pi fun j : Fin N ↦ μ j.succ)
        (.pi fun j : Fin N ↦ n j.succ) k' :=
      ih (fun j ↦ hk j.succ) (fun j ↦ hi j.succ) fun j ↦ h j.succ
    have hi' (i : ∀ j : Fin N, I j.succ) (x : Fin N → X) :
        Integrable (k' i x) (.pi fun j : Fin N ↦ μ j.succ) :=
      .fintype_prod fun j ↦ hi j.succ (i j) (x j)
    -- Transport the bound for the factor `0` times the other factors to the product of all factors.
    let EX : X × (Fin N → X) ≃ᵐ (Fin (N + 1) → X) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ X) 0).symm
    let EY : Y × (Fin N → Y) ≃ᵐ (Fin (N + 1) → Y) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Y) 0).symm
    have h_kernel (i : I 0 × ∀ j : Fin N, I j.succ) (x : X × (Fin N → X)) (y : Y × (Fin N → Y)) :
        ∏ j : Fin (N + 1), k j (consEquiv I i j) (EX x j) (EY y j) =
          k 0 i.1 x.1 y.1 * k' i.2 x.2 y.2 := by
      simp [EX, EY, k', prod_univ_succ]
    exact .of_comp_equiv (consEquiv I) (measurePreserving_piFinSuccAbove m 0).symm
      (measurePreserving_piFinSuccAbove μ 0).symm (measurePreserving_piFinSuccAbove n 0).symm
      h_kernel ((h 0).prod (hk 0) (fun i ↦ by fun_prop) (hi 0) hi' h_rest)

/-- On common spaces `X` and `Y`, let each `k v` be a finite family of measurable kernels,
integrable in the last variable, whose integral operator has `L²` norm at most one
(`New.IsL2Contraction` for σ-finite measures `m v` on `X` and `μ v`, `n v` on `Y`). Then the
same holds for the family of products `∏ v, k v (i v) (x v) (y v)` and the product measures. -/
lemma pi {ι : Type*} [Fintype ι] [DecidableEq ι] {I : ι → Type*}
    [∀ v : ι, Fintype (I v)] {m : ι → Measure X} {μ n : ι → Measure Y} [∀ v : ι, SigmaFinite (m v)]
    [∀ v : ι, SigmaFinite (μ v)] [∀ v : ι, SigmaFinite (n v)] {k : ∀ v : ι, I v → X → Y → ℂ}
    (hk : ∀ (v : ι) (i : I v), Measurable ↿(k v i))
    (hi : ∀ (v : ι) (i : I v) (x : X), Integrable (k v i x) (μ v))
    (h : ∀ v : ι, IsL2Contraction (m v) (μ v) (n v) (k v)) :
    IsL2Contraction (Measure.pi m) (Measure.pi μ) (Measure.pi n)
      fun (i : ∀ v : ι, I v) (x : ι → X) (y : ι → Y) ↦ ∏ v : ι, k v (i v) (x v) (y v) := by
  -- Number the factors by `e` and reindex the bound for factors indexed by `Fin (card ι)`.
  let e : Fin (card ι) ≃ ι := (equivFin ι).symm
  have h_kernel (i : ∀ j : Fin (card ι), I (e j)) (x : Fin (card ι) → X) (y : Fin (card ι) → Y) :
      ∏ v : ι, k v (e.piCongrLeft I i v) (MeasurableEquiv.piCongrLeft (fun _ ↦ X) e x v)
          (MeasurableEquiv.piCongrLeft (fun _ ↦ Y) e y v) =
        ∏ j : Fin (card ι), k (e j) (i j) (x j) (y j) := by
    simp [← e.prod_comp, MeasurableEquiv.piCongrLeft]
  exact .of_comp_equiv (e.piCongrLeft I) (measurePreserving_piCongrLeft m e)
    (measurePreserving_piCongrLeft μ e) (measurePreserving_piCongrLeft n e) h_kernel
    (pi_fin (fun j ↦ hk (e j)) (fun j ↦ hi (e j)) fun j ↦ h (e j))

end IsL2Contraction

/-! ### Padded tuples and units -/

/-- The sequence indexed by `ℕ` that is the tuple `c` at indices below `n`, `t` at index `n`, and
`1` at indices above `n`. -/
def padTuple {C : Type*} {n : ℕ} [One C] (c : Fin n → C) (t : C) (a : ℕ) : C :=
  if h : a < n then c ⟨a, h⟩ else if a = n then t else 1

open Units (unitOrOne unitOrOne_val)

/-- If the units are open in `A` and carry the subspace topology, then `unitOrOne` (an element as a
unit, or `1` if it is not invertible) is continuous at every unit `c`. -/
lemma continuousAt_unitOrOne (c : Aˣ) [TopologicalSpace A] [h : IsOpenUnits A] :
    ContinuousAt unitOrOne (c : A) := by
  -- The units embed openly in `A`, and `unitOrOne` is a left inverse of the embedding.
  rw [← h.isOpenEmbedding_unitsVal.continuousAt_iff,
    show unitOrOne ∘ (Units.val : Aˣ → A) = id from funext unitOrOne_val]
  exact continuousAt_id

end New

end IntegralOperators
