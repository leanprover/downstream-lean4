module

public import TauCeti.Analysis.Complex.AppellHumbert.Positive
import TauCeti.Analysis.Complex.AppellHumbert.BasePoints
import TauCeti.Analysis.Complex.AppellHumbert.Frobenius
import TauCeti.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Central.End
import TauCeti.Algebra.Module.ZLattice.Summable
public import Lib.Shimura.ComplexTheta.AppellHumbertData
import Lib.General.Analysis.HolomorphicIntegrals

/-!
# Theta functions on complex tori: dimension formula, base points, multipliers

This file treats Appell–Humbert data `(B, χ)` with positive Riemann form `E` for a full lattice
`L` in a finite-dimensional complex space `V`. It proves the convergence of theta series and the
existence of a nonzero theta function. It proves that the square of the dimension of the space of
theta functions equals the index of `L` in its dual lattice, and that the twisted translations by
the dual lattice act irreducibly. It shows that multiples of a positive type have no base point.
It also defines the canonical multiplier and the normalised translations.

## Main definitions and results

* `New.IsAppellHumbert.finrank_sq_eq_relIndex`: for Appell–Humbert data with positive `E`,
  `(dim thetaSpace)² = [dual : L]`, the dimension is positive, and the twisted translations by the
  dual lattice span all endomorphisms of the space of theta functions; so the space is irreducible
  (`New.IsAppellHumbert.thetaSpace_le_of_thetaShift_mem`, `New.IsAppellHumbert.schur_lemma`).
* `New.IsAppellHumbert.exists_mem_thetaSpace_nsmul_apply_ne_zero`: for Appell–Humbert data with
  positive `E` and `n ≥ 2` the theta functions of type `(n B, χ ^ n)` have no common zero.
* `New.ThetaTori.canonicalMultiplier`, `New.ThetaTori.normalizedShift`: a canonical multiplier
  `exp (πi E(b x, x))` for a linear map `b`, and the twisted translations divided by it, which, for
  Appell–Humbert data and `b` with `E (b u) w = E u w - E u (b w)`, obey a Heisenberg law
  (`New.IsAppellHumbert.normalizedShift_normalizedShift`).

Notions from other files:
* `New.RealComplexForm.thetaSpace`: the entire `f` with
  `f (z + l) = χ l * exp (B l z + B l l / 2) * f z` for `l ∈ L`.
* `New.RealComplexForm.thetaShift`: translation by `a` twisted by `exp (-(B a z + B a a / 2))`.
* `New.RealComplexForm.dualLattice`: the `v` in `V` with `E(v, l)` an integer for all `l` in `L`.

## Relation to the literature

Frobenius' dimension formula and irreducibility of the theta group. Here the statement is
basis-free, with the square of the dimension equal to the index of the lattice in its dual. It is
proved together with irreducibility from a theta kernel on the torus without a symplectic basis, and
the orthogonality relation and the absence of base points follow. Source: G. Frobenius, Über die
Grundlagen der Theorie der Jacobischen Functionen, Crelle 97 (1884); Birkenhake–Lange, Complex
Abelian Varieties, 3.2.7, 4.1.5, 6.4; survey of proofs in D. Bump, A. Pekker, Proc. AMS 130 (2002)
3473–3481.

See also `Lib.Shimura.Uniformisation.AppellHumbert`.
-/

@[expose] public section

noncomputable section

namespace New

open FourierTransform Complex Module MeasureTheory QuotientAddGroup Fintype Quotient
  LinearMap.BilinForm Submodule Finset ComplexConjugate IsZLattice

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L] {B : ThetaTori.LatticeForm L}
  {χ f : V → ℂ} [hB : IsAppellHumbert B χ]

include hB

/-! ### Convergence of theta series -/

/-- Near `(b, p)` the terms of the theta series are bounded by a summable Gaussian on the lattice,
`exp (s⁻¹ ^ 2) * exp (-s * ‖l‖ ^ 2)` for some `s > 0`. The exponent is quadratic in `l`, with
quadratic part `-B l (T c l) / 2`. Made homogeneous and restricted to the unit sphere of `ℝ × V`,
the bound becomes a strict inequality; at `c = b`, with the linear terms scaled away, it follows
from the positivity of `Re (B x (T b x))`. The sphere is compact, so the inequality persists for
parameters near `(b, p)`; this needs only the continuity of `T` at `b`. -/
private lemma IsAppellHumbert.exists_summable_bound_thetaTerm {P : Type*} {b : P}
    [FinComplexSpace P] {T : P → V →L[ℝ] V} (T_cont : ContinuousAt T b)
    (hpos : ∀ x ≠ (0 : V), 0 < (B x (T b x)).re) (p : StrongDual ℂ V × V × V) :
    let exponent : P × StrongDual ℂ V × V × V → V → ℂ :=
      fun (c, ξ, u, z) (l : V) ↦ ξ (u + T c l) - B l z - B l (T c l) / 2
    ∃ g : L → ℝ, Summable g ∧
      ∀ᶠ q : P × StrongDual ℂ V × V × V in nhds (b, p), ∀ l : L,
        ‖(exponent q l).exp / χ l‖ ≤ g l := by
  intro exponent
  -- A homogenised bound on the unit sphere of `ℝ × V`, with a small extra parameter `ε`: here
  -- `r = (ε, c, ξ, u, z)`, so `r.2.1 = c` and `r.2.2 = (ξ, u, z)`, and `y = (s, x)`. At `ε = 0` it
  -- says `-Re (B x (T b x)) / 2 < s ^ 2`, true as `(s, x) ≠ 0`; it persists nearby.
  have on_sphere :
      ∀ᶠ r : ℝ × P × StrongDual ℂ V × V × V in nhds (0, b, p), ∀ y ∈ Metric.sphere (0 : ℝ × V) 1,
        (exponent (r.2.1, (y.1 * r.1) • r.2.2) y.2).re + r.1 * ‖y.2‖ ^ 2 < y.1 ^ 2 := by
    refine (isCompact_sphere 0 1).eventually_forall_of_forall_eventually fun (s, x) hx ↦
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    -- At `r = (0, b, p)` the left side is `-Re (B x (T b x)) / 2`: negative if `x ≠ 0`, and zero
    -- if `x = 0`, when `s ≠ 0` as `(s, x)` lies on the sphere.
    have h_base : -((B x (T b x)).re / 2) < s ^ 2 := by
      rcases eq_or_ne x 0 with rfl | hx_ne
      · have hs_ne : s ≠ 0 := fun hs ↦ by simp [hs] at hx
        simpa using sq_pos_of_ne_zero hs_ne
      · linarith [hpos x hx_ne, sq_nonneg s]
    simpa [exponent] using h_base
  obtain ⟨scale, h_scale_pos, near⟩ :
      ∃ scale > (0 : ℝ), ∀ᶠ q : P × StrongDual ℂ V × V × V in nhds (b, p),
      ∀ y ∈ Metric.sphere (0 : ℝ × V) 1,
        (exponent (q.1, (y.1 * scale) • q.2) y.2).re + scale * ‖y.2‖ ^ 2 < y.1 ^ 2 :=
    on_sphere.curry_nhds.exists_gt
  let g (l : L) : ℝ := Real.exp (scale⁻¹ ^ 2) * Real.exp (-scale * ‖(l : V)‖ ^ 2)
  have g_summable : Summable g := by
    simpa only [g, zero_add] using
      (ZLattice.summable_exp_neg_mul_norm_add_sq L h_scale_pos 0).mul_left (Real.exp (scale⁻¹ ^ 2))
  -- At the point of the sphere in the direction `(scale⁻¹, l)` all terms are homogeneous of degree
  -- two, and the bound reads `Re (exponent q l) + scale * ‖l‖ ^ 2 < scale⁻¹ ^ 2`.
  refine ⟨g, g_summable, ?_⟩
  filter_upwards [near] with q hq l
  have h_unit : NormedSpace.normalize (scale⁻¹, (l : V)) ∈ Metric.sphere (0 : ℝ × V) 1 := by
    simp [h_scale_pos.ne']
  -- Multiply the bound at this unit vector by the square of the norm of `(scale⁻¹, l)`.
  have h_re : (exponent q l).re + scale * ‖(l : V)‖ ^ 2 ≤ scale⁻¹ ^ 2 := by
    simpa [exponent, -Prod.norm_mk, h_scale_pos.ne', NormedSpace.normalize, norm_smul, fieldLe]
      using (hq _ h_unit).le
  calc ‖(exponent q l).exp / χ l‖
    _ = Real.exp (exponent q l).re := by simp [norm_exp, hB.norm_eq_one _ l.prop]
    _ ≤ Real.exp (scale⁻¹ ^ 2 - scale * ‖(l : V)‖ ^ 2) :=
      Real.exp_le_exp.mpr (le_sub_iff_add_le.mpr h_re)
    _ = g l := by simp [g, sub_eq_add_neg, Real.exp_add, neg_mul]

/-- Normal convergence of theta series, for Appell–Humbert data (B, χ) (instance `hB`). Let `T c`,
for `c` in a finite-dimensional complex space `P`, be real-linear maps of `V`, analytic in `c`
near `b`, with `Re (B x (T b x)) > 0` for `x ≠ 0`. The series over `l ∈ L` with terms
`term q l = exp (exponent q l) / χ l`, where
`exponent q l = ξ (u + T c l) - B l z - B l (T c l) / 2` at `q = (c, ξ, u, z)`, converges at
`c = b` for every `p = (ξ, u, z)`, and its sum is analytic in `q` at `(b, p)`. -/
lemma IsAppellHumbert.summable_and_analyticAt_tsum {P : Type*} {b : P} [FinComplexSpace P]
    {T : P → V →L[ℝ] V} (hT : ∀ᶠ c : P in nhds b, ∀ x : V, AnalyticAt ℂ (fun c' : P ↦ T c' x) c)
    (hpos : ∀ x ≠ (0 : V), 0 < (B x (T b x)).re) (p : StrongDual ℂ V × V × V) :
    let exponent : P × StrongDual ℂ V × V × V → V → ℂ :=
      fun (c, ξ, u, z) (l : V) ↦ ξ (u + T c l) - B l z - B l (T c l) / 2
    let term (q : P × StrongDual ℂ V × V × V) (l : L) : ℂ := (exponent q l).exp / χ l
    Summable (term (b, p)) ∧ AnalyticAt ℂ (fun q : P × StrongDual ℂ V × V × V ↦ tsum (term q))
      (b, p) := by
  -- Near `(b, p)` the terms are bounded by a constant times a summable Gaussian
  -- on the lattice. Then differentiate under the sum.
  intro exponent term
  have T_cont : ContinuousAt T b :=
    continuousAt_clm_apply.2 fun x ↦ (hT.self_of_nhds x).continuousAt
  obtain ⟨g, g_summable, bound⟩ := hB.exists_summable_bound_thetaTerm T_cont hpos p
  refine ⟨g_summable.of_norm_bounded bound.self_of_nhds, ?_⟩
  -- The sum is an integral against counting measure.
  borelize V
  have dominated : ∀ᶠ q in nhds (b, p), ∀ l,
      DifferentiableAt ℂ (fun q ↦ term q l) q ∧ ‖term q l‖ ≤ g l := by
    filter_upwards [bound, hT.prod_inl_nhds p] with q hq T_an l
    exact ⟨by fun_prop, hq l⟩
  have h_analytic_integral :
      AnalyticAt ℂ (fun q ↦ ∫ l, term q l ∂Measure.count) (b, p) :=
    analyticAt_integral (integrable_count_iff.2 g_summable.abs) (by fun_prop) dominated
  simpa [integral_count_eq_tsum] using h_analytic_integral

omit [IsFullRankLattice L] in
/-- Translating the second argument of `B.poincareTerm χ` by a lattice vector `m ∈ L` shifts the
summation index by `m` up to the Appell–Humbert factor of automorphy
`χ m * exp (B m z + B m m / 2)`: the cocycle law for `χ (m + l)` combines with
`B l m - B m l = 2 π i E(l, m)` to cancel the extra exponential phase. -/
private lemma IsAppellHumbert.poincareTerm_add_lattice (x z : V) {m : V} (hm : m ∈ L) (l : L) :
    B.poincareTerm χ x (z + m) l =
      χ m * (B m z + B m m / 2).exp * B.poincareTerm χ x z (Equiv.addLeft ⟨m, hm⟩ l) := by
  have hχ_m : χ m ≠ 0 := hB.ne_zero hm
  have hχ_l : χ l ≠ 0 := hB.ne_zero l.prop
  have h_exp : B x (z + m - x + l) - B l (z + m) - B l l / 2 +
        (↑Real.pi * I * B.riemannForm l m) =
      B m z + B m m / 2 +
        (B x (z - x + (m + l)) - B (m + l) z - B (m + l) (m + l) / 2) := by
    simp only [map_add, map_sub, _root_.add_apply]
    linear_combination (-1 / 2 : ℂ) * hB.sub_eq_riemannForm (l : V) m
  have h_num : (B x (z + m - x + l) - B l (z + m) - B l l / 2).exp *
        (↑Real.pi * I * B.riemannForm l m).exp =
      (B m z + B m m / 2).exp *
        (B x (z - x + (m + l)) - B (m + l) z - B (m + l) (m + l) / 2).exp := by
    rw [← exp_add, h_exp, exp_add]
  have h_coe : ((Equiv.addLeft ⟨m, hm⟩ l : L) : V) = m + l := rfl
  rw [ThetaTori.LatticeForm.poincareTerm, ThetaTori.LatticeForm.poincareTerm,
    h_coe, hB.semicharacter m hm l l.prop, mul_div_assoc',
    div_eq_div_iff hχ_l (mul_ne_zero (mul_ne_zero hχ_m hχ_l) (exp_ne_zero _))]
  linear_combination χ m * χ l * h_num

/-- On the diagonal `y = x`, the Poincaré series expands as the Fourier series
`∑' l : L, 𝐞 (B.riemannForm x l) * (exp (-(B l l / 2)) / χ l)` on `V ⧸ L`, so its quotient mean
equals the `l = 0` Fourier coefficient `(χ 0)⁻¹`. -/
private lemma IsAppellHumbert.quotMean_poincareSeries_diag
    (h_pos : ∀ x ≠ (0 : V), 0 < (B x x).re)
    (h_sum : Summable fun l : L ↦ (-(B l l / 2)).exp / χ l) :
    quotMean L.toAddSubgroup (fun x : V ↦ B.poincareSeries χ x x) = (χ 0)⁻¹ := by
  have h_term (x : V) (l : L) :
      B.poincareTerm χ x x l = 𝐞 (B.riemannForm x l) * ((-(B l l / 2)).exp / χ l) := by
    simp [ThetaTori.LatticeForm.poincareTerm, exp_sub, ← hB.sub_eq_riemannForm, field, ← exp_add]
  have coef : ∑' l : ({0} : Set L), (-(B l.val l.val / 2)).exp / χ l.val =
      quotMean L.toAddSubgroup
        fun x ↦ ∑' l : L, 𝐞 (B.riemannForm x l) * ((-(B l l / 2)).exp / χ l) :=
    (isPosRiemann_of_re_pos h_pos).isDualFamily.tsum_coeff_eq_quotMean
      (fun l : L ↦ ⟨l, hB.le_dualLattice l.prop⟩) (S := {0}) (by simp) h_sum
  have h_series (x : V) :
      B.poincareSeries χ x x = ∑' l : L, 𝐞 (B.riemannForm x l) * ((-(B l l / 2)).exp / χ l) := by
    simp only [ThetaTori.LatticeForm.poincareSeries]
    exact tsum_congr (h_term x)
  rw [funext h_series, ← coef]
  simp

/-- Let `L` be a full-rank lattice in a finite-dimensional complex space `V`, and let (B, χ) be
Appell–Humbert data (instance `hB`) with `Re B(x, x) > 0` for `x ≠ 0`. The Poincaré series
`K(x, y) = ∑_{l ∈ L} exp(B(x, y − x + l) − B(l, y) − B(l, l)/2)/χ(l)` has these properties: (a) it
converges for all `x, y`; (b) it is jointly continuous in `(x, y)`; (c) for each `x` it is a theta
function of type (B, χ) in `y`; (d) the diagonal `x ↦ K(x, x)` has mean `(χ 0)⁻¹` over `V ⧸ L`; and
(e) it does not vanish at some point `(w, w)`.

The proof follows [Bump and Pekker, *On the dimension of the space of theta functions*
(Theorem 5.2 and its proof, p. 3480)][bump-pekker2002]. -/
lemma IsAppellHumbert.poincareSeries_mem_thetaSpace_and_quotMean
    (h_pos : ∀ x ≠ (0 : V), 0 < (B x x).re) :
    -- (a)
    (∀ x y : V, Summable (B.poincareTerm χ x y)) ∧
    -- (b)
    Continuous ↿(B.poincareSeries χ) ∧
    -- (c)
    (∀ x : V, B.poincareSeries χ x ∈ B.thetaSpace χ) ∧
    -- (d)
    quotMean L.toAddSubgroup (fun x : V ↦ B.poincareSeries χ x x) = (χ 0)⁻¹ ∧
    -- (e)
    ∃ w : V, B.poincareSeries χ w w ≠ 0 := by
  -- The series is the case `T = 1` of `summable_and_analyticAt_tsum`, at the parameters
  -- `(B x, y - x, y)`; as `T` is constant, any base point `b` serves.
  let t : StrongDual ℂ V × V × V → L → ℂ :=
    fun (ξ, u, z) (l : L) ↦ (ξ (u + l) - B l z - B l l / 2).exp / χ l
  have h_T_an : ∀ᶠ c : ℂ in nhds I, ∀ x : V,
      AnalyticAt ℂ (fun c' : ℂ ↦ (1 : ℂ → V →L[ℝ] V) c' x) c := by simp [analyticAt_const]
  have series (p : StrongDual ℂ V × V × V) :
      Summable (t p) ∧ AnalyticAt ℂ (fun q ↦ tsum (t q)) p :=
    (hB.summable_and_analyticAt_tsum (b := I) (T := 1) h_T_an h_pos p).imp_right
      fun h ↦ h.comp (f := fun q ↦ (I, q)) (by fun_prop)
  have mean : (quotMean L.toAddSubgroup fun x ↦ B.poincareSeries χ x x) = (χ 0)⁻¹ :=
    hB.quotMean_poincareSeries_diag h_pos (by simpa [t] using (series 0).1)
  refine ⟨fun x y ↦ (series (B x, y - x, y)).1, ?_, fun x ↦ ⟨fun y ↦ ?_, fun m hm z ↦ ?_⟩, mean, ?_⟩
  · exact (AnalyticOnNhd.continuous fun p _ ↦ (series p).2).comp
      (f := fun p : V × V ↦ (B p.1, p.2 - p.1, p.2)) (by fun_prop)
  · exact (series _).2.differentiableAt.comp (f := fun y ↦ (B x, y - x, y)) y (by fun_prop)
  · rw [ThetaTori.LatticeForm.poincareSeries, tsum_congr (hB.poincareTerm_add_lattice x z hm),
      tsum_mul_left, Equiv.tsum_eq, ThetaTori.LatticeForm.poincareSeries]
  · -- A function with nonzero mean is not identically zero.
    contrapose! mean
    simp [mean, hB.ne_zero, eq_comm]

section

omit hB [IsFullRankLattice L]

/-- Positivity of the Riemann form gives positivity of the bundled datum. -/
lemma IsAppellHumbert.isPositive_toAppellHumbertData (h : IsAppellHumbert B χ)
    (hp : IsPosRiemann B) :
    h.toAppellHumbertData.IsPositive :=
  TauCeti.AppellHumbertData.isPositive_iff_hasPositiveRiemannForm.mpr
    (ContinuousLinearMap.hasPositiveRiemannForm_iff.mpr fun u hu ↦ by
      simpa [IsAppellHumbert.toAppellHumbertData, ContinuousLinearMap.riemannForm_apply,
        riemannForm_def] using hp.riemannForm_pos u hu)

end

variable [hp : IsPosRiemann B]
include hp

/-- For Appell–Humbert data (B, χ) (instance `hB`) whose Riemann form is positive (instance `hp`)
there is a nonzero theta function of type (B, χ). -/
lemma IsAppellHumbert.exists_mem_thetaSpace_ne_zero : ∃ f ∈ B.thetaSpace χ, f ≠ 0 := by
  obtain ⟨g, hg, hg_ne⟩ := (hB.isPositive_toAppellHumbertData hp).exists_mem_thetaSpace_ne_zero
  exact ⟨g, hB.mem_thetaSpace_toAppellHumbertData.mp hg, hg_ne⟩

/-- For Appell–Humbert data (B, χ) with positive Riemann form (instances `hB`, `hp`), `L` has finite
index in its dual lattice, as both are full lattices. -/
lemma IsAppellHumbert.finite_dualLattice_quotient :
    Finite (B.dualLattice ⧸ B.latticeInDual) := by
  refine (finiteQuotient_iff _).mpr ?_
  simp [ZLattice.rank ℝ, (submoduleOfEquivOfLe hB.le_dualLattice).finrank_eq]

omit [IsFullRankLattice L] hp in
/-- The theta space of `hB.toAppellHumbertData` equals `B.thetaSpace χ`. -/
private lemma IsAppellHumbert.toAppellHumbertData_thetaSpace :
    hB.toAppellHumbertData.thetaSpace = B.thetaSpace χ :=
  Submodule.ext fun _ ↦ hB.mem_thetaSpace_toAppellHumbertData

/-- For Appell–Humbert data with positive Riemann form, the space of theta functions has finite
dimension. -/
lemma IsAppellHumbert.finite_thetaSpace : Module.Finite ℂ (B.thetaSpace χ) := by
  rw [← hB.toAppellHumbertData_thetaSpace]
  exact (hB.isPositive_toAppellHumbertData hp).finiteDimensional_thetaSpace

/-- For Appell–Humbert data with positive Riemann form, the space of theta functions has positive
dimension. -/
lemma IsAppellHumbert.finrank_thetaSpace_pos : 0 < finrank ℂ (B.thetaSpace χ) := by
  rw [← hB.toAppellHumbertData_thetaSpace]
  exact (hB.isPositive_toAppellHumbertData hp).finrank_thetaSpace_pos

omit [IsFullRankLattice L] hB hp in
/-- Transport linear independence of quotient-indexed endomorphisms across equalities of the
ambient submodule, subspace, and underlying linear action. -/
private lemma linearIndependent_quotient_of_eq {M₁ M₂ : Submodule ℤ V}
    {Θ₁ Θ₂ : Submodule ℂ (V → ℂ)} {T₁ T₂ : V → (V → ℂ) →ₗ[ℂ] V → ℂ}
    {f₁ : M₁ → End ℂ Θ₁} {f₂ : M₂ → End ℂ Θ₂}
    (hM : M₁ = M₂) (hΘ : Θ₁ = Θ₂) (hT : T₁ = T₂)
    (hf₁ : ∀ a x, (f₁ a x : V → ℂ) = T₁ a x) (hf₂ : ∀ a x, (f₂ a x : V → ℂ) = T₂ a x)
    (h : LinearIndependent ℂ (fun q : M₁ ⧸ (L.submoduleOf M₁).toAddSubgroup ↦ f₁ q.out)) :
    LinearIndependent ℂ (fun q : M₂ ⧸ (L.submoduleOf M₂).toAddSubgroup ↦ f₂ q.out) := by
  subst hM hΘ hT
  have hf : f₁ = f₂ :=
    funext fun a ↦ LinearMap.ext fun x ↦ Subtype.ext ((hf₁ a x).trans (hf₂ a x).symm)
  rwa [← hf]

/-- For Appell–Humbert data with positive Riemann form, the twisted translations
`New.IsAppellHumbert.thetaShiftEnd` by representatives of the dual lattice modulo `L` are linearly
independent endomorphisms of the space of theta functions. -/
lemma IsAppellHumbert.linearIndependent_thetaShiftEnd_out :
    LinearIndependent ℂ fun q : B.dualLattice ⧸ B.latticeInDual ↦
      hB.thetaShiftEnd q.out :=
  linearIndependent_quotient_of_eq hB.toAppellHumbertData_dualSubmodule
    hB.toAppellHumbertData_thetaSpace
    (funext hB.toAppellHumbertData_twistedTranslate)
    (fun a x ↦ TauCeti.AppellHumbertData.coe_twistedTranslateEnd_apply a x)
    (fun _ _ ↦ rfl)
    (hB.isPositive_toAppellHumbertData hp).linearIndependent_twistedTranslateEnd_out

/-- For Appell–Humbert data with positive Riemann form, the index of `L` in its dual lattice is the
dimension of the endomorphism algebra of the space of theta functions. -/
lemma IsAppellHumbert.relIndex_dualLattice_eq_finrank_end :
    L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup =
      finrank ℂ (End ℂ (B.thetaSpace χ)) := by
  rw [← hB.toAppellHumbertData_dualSubmodule, ← hB.toAppellHumbertData_thetaSpace]
  exact (hB.isPositive_toAppellHumbertData hp).relIndex_eq_finrank_end

/-- For Appell–Humbert data with positive Riemann form, the twisted translations by the dual lattice
span the endomorphisms of the space of theta functions.

Known result: irreducibility of the action of the theta group. -/
lemma IsAppellHumbert.span_range_thetaShiftEnd_eq_top :
    span ℂ (Set.range hB.thetaShiftEnd) = ⊤ := by
  -- The translations by representatives modulo `L` are independent and as many as the dimension.
  have := hB.finite_dualLattice_quotient
  let h_fintype_quot : Fintype (B.dualLattice ⧸ B.latticeInDual) := Fintype.ofFinite _
  have card_eq : card (B.dualLattice ⧸ B.latticeInDual) = finrank ℂ (End ℂ (B.thetaSpace χ)) :=
    card_eq_nat_card.trans hB.relIndex_dualLattice_eq_finrank_end
  exact eq_top_mono (span_mono (Set.range_comp_subset_range out hB.thetaShiftEnd))
    (hB.linearIndependent_thetaShiftEnd_out.span_eq_top_of_card_eq_finrank card_eq)

/-- For Appell–Humbert data with positive Riemann form, the square of the dimension of the space of
theta functions is the index of `L` in its dual lattice.

Known result: Frobenius' dimension formula.

References: [Frobenius, *Ueber die Grundlagen der Theorie der Jacobischen Functionen*
(Satz X, p. 41)][frobenius1884]; [Bump and Pekker, *On the dimension of the space of theta
functions* (Theorem 1.1 (Frobenius), p. 3474)][bump-pekker2002]. -/
lemma IsAppellHumbert.finrank_thetaSpace_sq :
    finrank ℂ (B.thetaSpace χ) ^ 2 = L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup := by
  have := hB.finite_thetaSpace
  simp [hB.relIndex_dualLattice_eq_finrank_end, sq, finrank_linearMap]

/-- Let `(B, χ)` be Appell–Humbert data for `L` with positive Riemann form. (a) The translations by
the dual lattice span the endomorphisms of the space of theta functions. (b) The square of its
dimension is the index of `L` in the dual lattice. (c) The dimension is positive.

Known result: Frobenius' dimension formula and irreducibility of the action of the theta group. -/
lemma IsAppellHumbert.finrank_sq_eq_relIndex :
    span ℂ (Set.range hB.thetaShiftEnd) = ⊤ ∧
    finrank ℂ (B.thetaSpace χ) ^ 2 = L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup ∧
    0 < finrank ℂ (B.thetaSpace χ) :=
  ⟨hB.span_range_thetaShiftEnd_eq_top, hB.finrank_thetaSpace_sq, hB.finrank_thetaSpace_pos⟩

/-- Irreducibility: for Appell–Humbert data with positive Riemann form, a complex space of
functions that contains all twisted translates, by the dual lattice, of one non-zero theta
function contains every theta function. -/
lemma IsAppellHumbert.thetaSpace_le_of_thetaShift_mem (hf : f ∈ B.thetaSpace χ) (h_ne : f ≠ 0)
    (S : Submodule ℂ (V → ℂ)) (hS : ∀ a ∈ B.dualLattice, B.thetaShift a f ∈ S) :
    B.thetaSpace χ ≤ S := by
  rw [← hB.toAppellHumbertData_thetaSpace] at hf ⊢
  rw [← hB.toAppellHumbertData_dualSubmodule] at hS
  exact (hB.isPositive_toAppellHumbertData hp).thetaSpace_le_of_twistedTranslate_mem hf h_ne S
    fun a ha ↦ by rw [hB.toAppellHumbertData_twistedTranslate]; exact hS a ha

/-- Schur's lemma: for Appell–Humbert data (L, B, χ) with positive Riemann form, a linear
endomorphism of the theta functions of type (B, χ) that commutes with the twisted
translations `New.RealComplexForm.thetaShift` by the dual lattice is a scalar. -/
lemma IsAppellHumbert.schur_lemma {Q : End ℂ (B.thetaSpace χ)}
    (h_comm : ∀ a : B.dualLattice, Commute (hB.thetaShiftEnd a) Q) :
    ∃ c : ℂ, Q = c • 1 := by
  -- `Q` commutes with the span of the translations, which is everything, so it is central.
  have central (A : End ℂ (B.thetaSpace χ)) : Commute A Q :=
    Commute.span_left (Set.forall_mem_range.mpr h_comm) A
      (hB.span_range_thetaShiftEnd_eq_top.ge mem_top)
  exact (Algebra.IsCentral.mem_center_iff ℂ).mp (Subring.mem_center_iff.mpr central)

/-- For Appell–Humbert data with positive Riemann form, some positive integer `N` multiplies every
vector of the dual lattice into `L`. -/
lemma IsAppellHumbert.exists_nsmul_mem_of_mem_dualLattice :
    ∃ N ≠ (0 : ℕ), ∀ a ∈ B.dualLattice, N • a ∈ L := by
  -- The index is the cardinality of the finite quotient of the dual lattice.
  exact ⟨L.toAddSubgroup.relIndex B.dualLattice.toAddSubgroup,
    Nat.card_ne_zero.mpr ⟨inferInstance, hB.finite_dualLattice_quotient⟩,
    fun a ha ↦ L.toAddSubgroup.nsmul_relIndex_mem ha⟩

end New

/-!
## Multiples of a positive type have no base point

A nonzero theta function of type `(B, χ)` suffices. For positive Appell–Humbert data on a full
lattice, `IsAppellHumbert.exists_mem_thetaSpace_ne_zero` supplies one.
-/

section BasePointFree

open New ThetaTori thetaSpace Complex

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L]
  {B : LatticeForm L} {χ : V → ℂ}

/-- Let f and g be entire functions on a finite-dimensional complex space with f·g = 0. If f is not
identically zero, then g is identically zero. -/
lemma New.ThetaTori.eq_zero_of_differentiable_of_mul_eq_zero {f g : V → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : f * g = 0) (hf_ne : f ≠ 0) :
    g = 0 := by
  have hor := AnalyticOnNhd.eqOn_zero_or_eqOn_zero_of_mul_eq_zero
    (fun _ _ ↦ analyticAt_of_eventually_differentiableAt (.of_forall hf))
    (fun _ _ ↦ analyticAt_of_eventually_differentiableAt (.of_forall hg))
    isPreconnected_univ isOpen_univ fun x _ ↦ congrFun h x
  exact (by simpa only [Set.eqOn_univ] using hor : f = 0 ∨ g = 0).resolve_left hf_ne

omit [IsFullRankLattice L] in
/-- A nonzero theta function of type `(B, χ)` supplies, for each `z` and `n ≥ 2`, a theta function
of type `(n • B, χ ^ n)` that does not vanish at `z`. -/
lemma New.IsAppellHumbert.exists_mem_thetaSpace_nsmul_apply_ne_zero_of_ne_zero
    (hB : IsAppellHumbert B χ) {f : V → ℂ} (hf : f ∈ B.thetaSpace χ) (hf_ne : f ≠ 0)
    (z : V) (n : ℕ) (hn : n > 1) : ∃ g ∈ (n • B).thetaSpace (χ ^ n), g z ≠ 0 := by
  obtain ⟨g, hg, hgz⟩ := TauCeti.AppellHumbertData.exists_mem_thetaSpace_nsmul_apply_ne_zero
    (hB.mem_thetaSpace_toAppellHumbertData.mpr hf) hf_ne hn z
  exact ⟨g, (hB.nsmul n).mem_thetaSpace_toAppellHumbertData.mp hg, hgz⟩

/-- For Appell–Humbert data (B, χ) with positive Riemann form and n ≥ 2, the theta functions of
type (nB, χⁿ) have no common zero. -/
lemma New.IsAppellHumbert.exists_mem_thetaSpace_nsmul_apply_ne_zero (hB : IsAppellHumbert B χ)
    [IsPosRiemann B] (z : V) (n : ℕ) (hn : n > 1) : ∃ f ∈ (n • B).thetaSpace (χ ^ n), f z ≠ 0 := by
  obtain ⟨f, hf, hf_ne⟩ := hB.exists_mem_thetaSpace_ne_zero
  exact hB.exists_mem_thetaSpace_nsmul_apply_ne_zero_of_ne_zero hf hf_ne z n hn

end BasePointFree

/-!
## The canonical multiplier and normalised translations

* `New.ThetaTori.canonicalMultiplier`: for a linear map `b`, the multiplier `exp (π i E(b x, x))`,
  defined on all of `V`. By `New.ThetaTori.isAppellHumbert_canonicalMultiplier` it satisfies the
  Appell–Humbert conditions `New.IsAppellHumbert` if b + b* = 1 (adjoint for `E`), the real part of
  `B` is symmetric and `E(b L, L)` is integral.
* `New.ThetaTori.normalizedShift`: the twisted translation `New.RealComplexForm.thetaShift B x`
  divided by this multiplier. The theta functions are the entire functions fixed by it along `L`
  (`New.ThetaTori.mem_thetaSpace_iff_normalizedShift`). If b + b* = 1 and `B` admits some
  Appell–Humbert multiplier, it obeys the Heisenberg law
  `New.IsAppellHumbert.normalizedShift_normalizedShift`.
-/

namespace New

open Complex Finset ThetaTori

variable {V V' ι : Type} [FinComplexSpace V] [FinComplexSpace V']
  (B : RealComplexForm V) (b : V →L[ℂ] V) {L : Submodule ℤ V}

/-- The canonical multiplier x ↦ exp(πi E(bx, x)) attached to a complex-linear endomorphism b of
V, where E is the Riemann form of B. -/
def ThetaTori.canonicalMultiplier (x : V) : ℂ := Complex.exp (Real.pi * I * B.riemannForm (b x) x)

/-- Normalised translation: the twisted translation by x, divided by the canonical multiplier
exp(πi E(bx, x)). -/
def ThetaTori.normalizedShift (x : V) : (V → ℂ) →ₗ[ℂ] V → ℂ :=
  (canonicalMultiplier B b x)⁻¹ • B.thetaShift x

/-- For the sum of the pull-backs of forms B_i along linear maps A_i, the twisted translate by u of
the product of the f_i∘A_i is the product of the pulled-back translates of f_i by A_i u. -/
lemma thetaShift_prod [Fintype ι] {B : ι → RealComplexForm V} {A : ι → V' →L[ℂ] V} {f : ι → V → ℂ}
    (u : V') :
    thetaShift (∑ i : ι, pullForm (A i) (B i)) u (∏ i : ι, f i ∘ A i) =
      ∏ i : ι, thetaShift (B i) (A i u) (f i) ∘ A i := by
  simp [funext_iff, thetaShift_apply, sum_div, exp_add, exp_neg, exp_sum, prod_mul_distrib]

variable {B : LatticeForm L} {b} {x y : V} {f : V → ℂ}

/-- The theta functions for L, B and the canonical multiplier of b are the entire functions
fixed by the normalised translations by the elements of L. -/
lemma ThetaTori.mem_thetaSpace_iff_normalizedShift :
    f ∈ B.thetaSpace (canonicalMultiplier B b) ↔
      Differentiable ℂ f ∧ ∀ l ∈ L, normalizedShift B b l f = f := by
  refine Iff.and Iff.rfl ?_
  -- Both sides say `f (z + l) = exp (π i E(b l, l)) * exp (B l z + B l l / 2) * f z`.
  simp [canonicalMultiplier, exp_add, normalizedShift, funext_iff, thetaShift_apply, exp_neg,
    fieldEq]
  exact forall₂_congr fun l _ ↦ forall_congr' fun z ↦ by rw [mul_right_comm (cexp _) (cexp (B l z))]

section CanonicalMultiplier

variable (adj : ∀ u w : V, B.riemannForm (b u) w = B.riemannForm u w - B.riemannForm u (b w))
include adj

/-- The defect in the semicharacter law is the phase of `E(b x, y)`. -/
private lemma canonicalMultiplier_add (x y : V) :
    canonicalMultiplier B b (x + y) = canonicalMultiplier B b x * canonicalMultiplier B b y *
      exp (Real.pi * I * B.riemannForm y x) * B.riemannPhase (b x) y := by
  have cross : B.riemannForm (b y) x = B.riemannForm y x + B.riemannForm (b x) y := by
    rw [adj, riemannForm_swap (B := B) (b x) y, sub_neg_eq_add]
  simp only [canonicalMultiplier, RealComplexForm.riemannPhase, coe_fourierChar_eq_exp,
    ← exp_add, map_add, LinearMap.add_apply, cross]
  congr 1
  push_cast
  ring

/-- Let E be the Riemann form of `B`. If b + b* = 1 for E, that is E(bu, w) + E(u, bw) = E(u, w)
(hypothesis `adj`), the real part of `B` is symmetric and E(b L, L) is integral, then `B` and the
canonical multiplier are Appell–Humbert data for L. -/
lemma ThetaTori.isAppellHumbert_canonicalMultiplier
    (re_symm : ∀ u w : V, (B u w).re = (B w u).re)
    (h_int : ∀ l ∈ L, ∀ m ∈ L, ∃ n : ℤ, B.riemannForm (b l) m = n) :
    IsAppellHumbert B (canonicalMultiplier B b) := by
  refine ⟨re_symm, fun l _ ↦ ?_, fun l hl m hm ↦ ?_⟩
  · -- The multiplier is the exponential of an imaginary number.
    simp [norm_exp, canonicalMultiplier]
  -- On lattice points the extra phase is trivial.
  obtain ⟨n, hn⟩ := h_int l hl m hm
  rw [canonicalMultiplier_add adj]
  simp [hn, mul_comm _ (n : ℂ)]

/-- Heisenberg law: if (L, B, χ) are Appell–Humbert data and E(bu, w) + E(u, bw) = E(u, w), the
normalised translation by y followed by that by x is exp(2πi E(bx, y)) times that by x + y. -/
lemma IsAppellHumbert.normalizedShift_normalizedShift {χ : V → ℂ} (h : IsAppellHumbert B χ) :
    normalizedShift B b x (normalizedShift B b y f) =
      B.riemannPhase (b x) y • normalizedShift B b (x + y) f := by
  -- The shifts compose with exp (π i E(x, y)); the multiplier addition law supplies
  -- this factor and the phase of E(b x, y).
  simp only [normalizedShift, LinearMap.smul_apply, map_smul, h.thetaShift_thetaShift x y,
    smul_smul, canonicalMultiplier_add adj, riemannForm_swap (B := B) x y]
  congr 1
  simp [canonicalMultiplier, RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, exp_neg, fieldEq]

end CanonicalMultiplier

end New

end
