module

import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution
public import Lib.CM.FormalGroup.PrimeNotation
public import Lib.CM.FormalGroup.IntegralParameter
public import Lib.CM.Integrality.TorsionValues
import Lib.CM.Integrality.LogTheta
import Lib.CM.Integrality.Doubling
import Lib.CM.Integrality.IntegralSections
import Lib.CM.Integrality.IsogenyIntegrality
import Lib.General.NumberTheory.SUnitsAndClassNumber

/-!
# The inseparable degree

For `α ∈ 𝒪_K` let `o(α)` be the order in `y` of `y(α z) ∈ 𝒪[[y]]` modulo the maximal ideal of `𝒪`.

* `New.CMLattice.insepDegree_le`: `o(α) ≤ α ᾱ` for `α ≠ 0`, since `x(α z)` is, up to a unit, an
  integral polynomial in `x` with a unit coefficient in a degree at most `α ᾱ`.
* `New.CMLattice.insepDegree_piPrime_le`: `o(π_p) ≤ q_p` for every prime `p`.

## Notation

* `C : CMLattice d` is a lattice `Λ` stable under `𝒪_K = quadInt d`, the ring of integers of
  `K = ℚ(√-d)` in `ℂ`, with a point `t = C.t` of order two modulo `Λ`.
* `ιₚ : ℂ →+* ℂ_[p]` is the chosen place, `𝒪 = valRingCp p` is the valuation ring of `ℂ_[p]`, and
  `seriesToCp` is the inclusion `𝒪[[X]] → ℂ_[p][[X]]`.
* `taylorVia ιₚ f` is the Taylor series of `f` at `0` with `ιₚ` applied to its coefficients.
* `x` and `y` are the series of `C.translatedX` and `C.translatedY`, the coordinates of the curve
  `y ^ 2 + a₁ x y = x ^ 3 + x` at `z + t`, and `C.integralSeriesRing` is the ring `𝒪[[y]]`; `σ` is
  the sigma function of `Λ` and `θ = C.θ` its normalised twisted translate by `t`, with `θ(0) = 1`
  and `σ ^ 2 = x θ ^ 2`.

## Relation to the literature

Known result: the inseparable degree of the reduction of an isogeny is at most its degree. This
gives the bound on the height of the formal group in Deuring's criterion. Sources: Deuring, Die
Typen der Multiplikatorenringe elliptischer Funktionenkörper; Blake, A Deuring criterion for abelian
varieties, arXiv 1311.5454, Theorem 1.1; Bluher, Formal groups, elliptic curves, and some theorems
of Couveignes, ANTS-III, LNCS 1423 (1998), 3.2 and 6.1 (numbering of arXiv math/9708215).
-/

@[expose] public section

open PowerSeries IsLocalRing ComplexConjugate

namespace New

variable {p : ℕ} [Fact p.Prime]

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) [PadicPlace p]

/-- The order in `y` of a series `f ∈ 𝒪[[y]]` modulo the maximal ideal of `𝒪`: write `f = g(y)` with
`g ∈ 𝒪[[X]]` and take the order of the reduction of `g`. Here `y` is the Taylor series of
`C.translatedY`. The value for `f` outside `𝒪[[y]]` has no meaning. -/
noncomputable def reducedOrder (f : ℂ_[p]⟦X⟧) : ℕ∞ :=
  let expansion : (valRingCp p)⟦X⟧ :=
    Function.invFun (fun g ↦ subst (taylorVia ιₚ C.translatedY) (seriesToCp g)) f
  (expansion.map (residue (valRingCp p))).order

/-- The Taylor series `taylorVia ιₚ C.translatedY` has constant coefficient zero. -/
lemma constantCoeff_taylorVia_translatedY : constantCoeff (taylorVia ιₚ C.translatedY) = 0 :=
  C.isSeriesGenerator_translatedY.constantCoeff_eq_zero

/-- The Taylor series `taylorVia ιₚ C.translatedY` has linear coefficient one. -/
lemma coeff_one_taylorVia_translatedY : coeff 1 (taylorVia ιₚ C.translatedY) = 1 :=
  C.isSeriesGenerator_translatedY.coeff_one

/-- For an integral series `g ∈ 𝒪[[X]]`, viewed in `ℂ_[p][[X]]` by `seriesToCp`, the reduced order
of `g(y)` is the order of the reduction of `g` modulo the maximal ideal of `𝒪`, where `y` is the
Taylor series of `C.translatedY`. -/
lemma reducedOrder_subst_translatedY (g : (valRingCp p)⟦X⟧) :
    C.reducedOrder (subst (taylorVia ιₚ C.translatedY) (seriesToCp g)) =
      (g.map (residue (valRingCp p))).order := by
  have h_inj : Function.Injective fun u : (valRingCp p)⟦X⟧ ↦
      (subst (taylorVia ιₚ C.translatedY) (seriesToCp u) : ℂ_[p]⟦X⟧) :=
    C.isSeriesGenerator_translatedY.subst_injective.comp seriesToCp_injective
  rw [reducedOrder, Function.leftInverse_invFun h_inj g]

/-- The reduced order (the order in `y` modulo the maximal ideal) is additive on products in
`C.integralSeriesRing = 𝒪[[y]]`. -/
lemma reducedOrder_mul {f g : ℂ_[p]⟦X⟧} (hf : f ∈ C.integralSeriesRing)
    (hg : g ∈ C.integralSeriesRing) :
    C.reducedOrder (f * g) = C.reducedOrder f + C.reducedOrder g := by
  obtain ⟨u, rfl⟩ := C.mem_integralSeriesRing.1 hf
  obtain ⟨v, rfl⟩ := C.mem_integralSeriesRing.1 hg
  rw [← subst_mul (.of_constantCoeff_zero' C.constantCoeff_taylorVia_translatedY), ← map_mul,
    reducedOrder_subst_translatedY, map_mul, order_mul, reducedOrder_subst_translatedY,
    reducedOrder_subst_translatedY]

/-- Let `T ∈ C.integralSeriesRing = 𝒪[[y]]` have no constant term and let `g` be an integral series.
The reduced order of `g(T)` (its order in `y` modulo the maximal ideal) is the order of the
reduction of `g` times the reduced order of `T`. -/
lemma reducedOrder_subst {T : ℂ_[p]⟦X⟧} (hT : T ∈ C.integralSeriesRing) (hT₀ : constantCoeff T = 0)
    (g : (valRingCp p)⟦X⟧) :
    C.reducedOrder (subst T (seriesToCp g)) =
      (g.map (residue (valRingCp p))).order * C.reducedOrder T := by
  -- With `T = u(y)` we have `g(T) = g(u)(y)`, and reduction commutes with substitution.
  obtain ⟨u, rfl⟩ := C.mem_integralSeriesRing.1 hT
  set y : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedY
  have hy₀ : constantCoeff y = 0 := C.constantCoeff_taylorVia_translatedY
  have hu₀ : constantCoeff u = 0 :=
    Subtype.ext (by rwa [constantCoeff_subst_of_constantCoeff_zero' hy₀] at hT₀)
  have hu : HasSubst u := .of_constantCoeff_zero' hu₀
  rw [← subst_seriesToCp_subst hy₀ hu₀ g,
    reducedOrder_subst_translatedY, reducedOrder_subst_translatedY,
    show map (residue (valRingCp p)) (subst u g) = subst (u.map _) (g.map _) from map_subst hu g,
    PowerSeries.order_subst (by simp [← coeff_zero_eq_constantCoeff_apply, hu₀]), mul_comm]

/-- If the coefficients below degree `n` vanish and the coefficient at `n` has norm one,
the reduced order of an integral series is `n`. -/
private lemma reducedOrder_eq_of_norm_coeff_eq_one {f : ℂ_[p]⟦X⟧} (hf : f ∈ C.integralSeriesRing)
    {n : ℕ} (hn : n ≤ f.order) (h_unit : ‖coeff n f‖ = 1) : C.reducedOrder f = n := by
  obtain ⟨g, rfl⟩ := C.mem_integralSeriesRing.1 hf
  have hy₀ := C.constantCoeff_taylorVia_translatedY (p := p)
  have hy₁ := C.coeff_one_taylorVia_translatedY (p := p)
  have hy : (taylorVia ιₚ C.translatedY : ℂ_[p]⟦X⟧).order = 1 :=
    order_eq_one_iff.2 ⟨by simp [hy₁], hy₀⟩
  -- Substitution by the parameter preserves the order and the coefficient in degree `n`.
  rw [order_subst hy₀, hy, one_mul] at hn
  rw [coeff_subst_eq_mul_pow hy₀ hn, hy₁, one_pow, mul_one, Algebra.algebraMap_self_apply] at h_unit
  have hg : IsUnit (coeff n g) := isUnit_integer_iff_norm_eq_one.2 h_unit
  rw [C.reducedOrder_subst_translatedY]
  refine le_antisymm (order_le n (hg.map (residue (valRingCp p))).ne_zero) ?_
  exact (hn.trans_eq (order_map_of_injective Subtype.val_injective g)).trans (le_order_map _)

/-- A series in `C.integralSeriesRing = 𝒪[[y]]` whose constant coefficient has norm one has the
reduced order (the order in `y` modulo the maximal ideal) zero. -/
lemma reducedOrder_eq_zero {f : ℂ_[p]⟦X⟧} (hf : f ∈ C.integralSeriesRing)
    (hf₀ : ‖constantCoeff f‖ = 1) : C.reducedOrder f = 0 := by
  exact C.reducedOrder_eq_of_norm_coeff_eq_one hf (n := 0) (by simp) (by simpa using hf₀)

/-- A series in `C.integralSeriesRing = 𝒪[[y]]` without constant term whose linear coefficient has
norm one has the reduced order (the order in `y` modulo the maximal ideal) one. -/
lemma reducedOrder_eq_one {T : ℂ_[p]⟦X⟧} (hT : T ∈ C.integralSeriesRing) (hT₀ : constantCoeff T = 0)
    (hT₁ : ‖coeff 1 T‖ = 1) : C.reducedOrder T = 1 := by
  exact C.reducedOrder_eq_of_norm_coeff_eq_one hT (n := 1)
    (one_le_order_iff_constCoeff_eq_zero.2 hT₀) hT₁

variable [PrimeSevenModEight d]

/-- The Taylor series `x = y ^ 2 + ⋯` of `C.translatedX` has the reduced order (the order in `y`
modulo the maximal ideal) two. -/
lemma reducedOrder_translatedX : C.reducedOrder (taylorVia ιₚ C.translatedX) = 2 := by
  apply C.reducedOrder_eq_of_norm_coeff_eq_one
    C.taylorVia_translatedX_mem_integralSeriesRing (n := 2)
  · exact nat_le_order_iff.2 (X_pow_dvd_iff.1 C.X_sq_dvd_taylorVia_translatedX)
  · simp [C.coeff_two_taylorVia_translatedX]

/-- The number `o(α)`: the order in `y` of `y(α z)` modulo the maximal ideal of `𝒪`, where `y` is
the Taylor series of `C.translatedY`. -/
noncomputable def insepDegree (α : ℂ) : ℕ∞ :=
  C.reducedOrder (rescale (ιₚ α) (taylorVia ιₚ C.translatedY))

section QuadIntRescale

variable {α : ℂ} (hα : α ∈ quadInt d)
include hα

/-- For `α` in the ring of integers `quadInt d` and `f ∈ C.integralSeriesRing = 𝒪[[y]]`, the reduced
order of `f(α z)` is the reduced order of `f` times `o(α) = C.insepDegree α`. -/
lemma reducedOrder_rescale {f : ℂ_[p]⟦X⟧} (hf : f ∈ C.integralSeriesRing) :
    C.reducedOrder (rescale (ιₚ α) f) = C.reducedOrder f * C.insepDegree α := by
  obtain ⟨g, rfl⟩ := C.mem_integralSeriesRing.1 hf
  have hy₀ := C.constantCoeff_taylorVia_translatedY (p := p)
  rw [rescale_subst hy₀, reducedOrder_subst_translatedY, insepDegree,
    C.reducedOrder_subst (C.rescale_translatedY_mem_of_mem_quadInt hα)
      ((constantCoeff_rescale ..).trans hy₀)]

/-- The inseparable degree is multiplicative on the ring of integers `quadInt d`.

This is a special case of [Bluher, *Formal groups, elliptic curves, and some theorems of
Couveignes* (Proposition 3.3 (a), p. 7)][bluher1998]. -/
lemma insepDegree_mul {β : ℂ} (hβ : β ∈ quadInt d) :
    C.insepDegree (α * β) = C.insepDegree α * C.insepDegree β := by
  rw [insepDegree, map_mul, ← rescale_rescale,
    C.reducedOrder_rescale hβ (C.rescale_translatedY_mem_of_mem_quadInt hα), ← insepDegree]

/-- An element `α` of the ring of integers `quadInt d` that is a unit at the place `ιₚ` has the
inseparable degree one. -/
lemma insepDegree_eq_one (hα_unit : ‖ιₚ α‖ = 1) : C.insepDegree α = 1 := by
  refine C.reducedOrder_eq_one (C.rescale_translatedY_mem_of_mem_quadInt hα) ?_ ?_
  · simp [constantCoeff_rescale]
  · simp [coeff_rescale, hα_unit]

/-- For `α` in the ring of integers `quadInt d`, the inseparable degree of `α ^ n` is the `n`-th
power of the inseparable degree of `α`. -/
lemma insepDegree_pow (n : ℕ) : C.insepDegree (α ^ n) = C.insepDegree α ^ n := by
  induction n with
  | zero => simpa using C.insepDegree_eq_one (one_mem _) (by simp)
  | succ n ih => rw [pow_succ, C.insepDegree_mul (pow_mem hα n) hα, ih, pow_succ]

end QuadIntRescale

omit [PrimeSevenModEight d] in
/-- The torsion value (the value at `0` of the twisted translate) of the square of the sigma
function `σ`, in degree two (the degree of `σ ^ 2` as a section: `σ ^ 2 ∈ C.sections 2`), at the
point `t` of order two is a unit at the place `ιₚ`. Indeed the torsion value of `σ` at `t` is a
fourth root of unity. -/
lemma norm_torsionValue_sigma_sq_t : ‖ιₚ (C.torsionValue 2 (C.σ ^ 2) C.t)‖ = 1 := by
  have h_root : IsOfFinOrder (C.torsionValue 1 C.σ C.t) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, C.twistedTranslate_t_sigma_zero_pow_four⟩
  have hσ : ‖ιₚ (C.torsionValue 1 C.σ C.t)‖ = 1 :=
    ((ιₚ : ℂ →+* ℂ_[p]).toMonoidHom.isOfFinOrder h_root).norm_eq_one
  rw [C.torsionValue_pow 2 1, map_pow, norm_pow, hσ, one_pow]

/-- Let `C` be a CM lattice for `quadInt d` with sigma function `σ` and torsion point `t`, let
`α ≠ 0` act on the lattice with degree `ν`, and let the polynomial `R` be an integral even expansion
of `σ(α z) ^ 2` in degree `2 ν`. Then `R` has a coefficient that is a unit at the chosen place
`ιₚ : ℂ →+* ℂ_[p]` in a degree at most `ν`. -/
private lemma exists_norm_coeff_eq_one {α : ℂ} {ν : ℕ} (h_isog : C.IsIsogeny C.periodPair α ν)
    (hα₀ : α ≠ 0) {R : Polynomial ℂ}
    (hR : C.IsIntegralEvenExpansion (p := p) (2 * ν) (fun z : ℂ ↦ (C.σ ^ 2) (α * z)) R) :
    ∃ i ≤ ν, ‖ιₚ (R.coeff i)‖ = 1 := by
  -- At `t / α` the torsion value of `σ(α z) ^ 2` is that of `σ ^ 2` at `t`, which is a unit.
  let m (i : ℕ) : ℂ := C.torsionValue (2 * ν) (C.monomialSection (2 * ν - 2 * i, i, 0)) (C.t / α)
  have h_value : C.torsionValue 2 (C.σ ^ 2) C.t =
      ∑ i ∈ Finset.range (ν + 1), R.coeff i * m i := calc
    _ = C.torsionValue (2 * ν) (fun z : ℂ ↦ (C.σ ^ 2) (α * z)) (C.t / α) := by
      rw [C.torsionValue_comp_isogeny h_isog, mul_div_cancel₀ C.t hα₀]
    _ = ∑ i ∈ Finset.range (ν + 1), R.coeff i * m i := by
      simp only [m, torsionValue_eq, hR.eq_sum, Nat.mul_div_cancel_left ν two_pos,
        Finset.sum_mul, mul_assoc]
  -- The monomials have integral torsion values, so the largest term has a unit coefficient.
  have hm (i : ℕ) (hi : i ≤ ν) : ‖ιₚ (m i)‖ ≤ 1 := by
    have h_deg : monomialDeg (2 * ν - 2 * i, i, 0) = 2 * ν := by lia
    simpa only [h_deg] using
      (C.isHeightBounded_monomialSection (2 * ν - 2 * i, i, 0)).hasIntegralValues _
        (C.isTorsion_t_div h_isog hα₀)
  obtain ⟨i, hi, _⟩ : ∃ i ∈ Finset.range (ν + 1),
      ‖∑ j ∈ Finset.range (ν + 1), ιₚ (R.coeff j * m j)‖ ≤ ‖ιₚ (R.coeff i * m i)‖ :=
    IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.nonempty_range_add_one _
  have hi_le : i ≤ ν := Finset.mem_range_succ_iff.1 hi
  refine ⟨i, hi_le, (hR.norm_coeff_le_one i).antisymm ?_⟩
  calc
    1 = ‖∑ j ∈ Finset.range (ν + 1), ιₚ (R.coeff j * m j)‖ := by
      rw [← map_sum, ← h_value, C.norm_torsionValue_sigma_sq_t]
    _ ≤ ‖ιₚ (R.coeff i)‖ * ‖ιₚ (m i)‖ := by rwa [← norm_mul, ← map_mul]
    _ ≤ ‖ιₚ (R.coeff i)‖ := mul_le_of_le_one_right (norm_nonneg _) (hm i hi_le)

/-- Let `α ≠ 0` lie in the ring of integers `quadInt d` and have the norm `ν`. As Taylor series over
`ℂ_[p]`, `σ(α z) ^ 2 = θ ^ (2 ν) R(x)` with `x` the series of `C.translatedX`, for a polynomial `R`
whose coefficients are integral at the place `ιₚ` and which has a unit coefficient in a degree at
most `ν`. Here `σ` is the sigma function of the lattice and `θ` is its normalised twisted translate
by the point `t` of order two. -/
lemma exists_rescale_sigma_sq_eq {α : ℂ} (hα : α ∈ quadInt d) (hα₀ : α ≠ 0) {ν : ℕ}
    (hν : α * conj α = ν) :
    ∃ R : Polynomial ℂ,
      (∀ i : ℕ, ‖ιₚ (R.coeff i)‖ ≤ 1) ∧
      (∃ i ≤ ν, ‖ιₚ (R.coeff i)‖ = 1) ∧
      rescale (ιₚ α) (taylorVia ιₚ (C.σ ^ 2)) =
        taylorVia ιₚ C.θ ^ (2 * ν) * (R.map ιₚ).aeval (taylorVia ιₚ C.translatedX) := by
  -- `σ(α z) ^ 2` is an even section of degree `2 ν`, bounded by the `2 ν`-th power of the naive
  -- height; the monomial section of `(a, b, 0)` is `θ ^ a (σ ^ 2) ^ b`.
  have h_isog : C.IsIsogeny C.periodPair α ν := C.isIsogeny_of_mem_quadInt hα hν
  have h_sec : C.σ ^ 2 ∈ C.sections 2 := by
    simpa [monomialSection] using C.monomialSection_mem (0, 1, 0)
  have h_le : C.IsHeightBounded 2 (C.σ ^ 2) := C.isHeightBounded_sigma.pow 2
  have h_even : Function.Even (C.σ ^ 2) := fun z ↦ by simp [sigma_neg]
  obtain ⟨R, hR⟩ : ∃ R : Polynomial ℂ,
      C.IsIntegralEvenExpansion (2 * ν) (fun z : ℂ ↦ (C.σ ^ 2) (α * z)) R :=
    C.exists_polynomial_of_even_comp_mul h_isog h_sec h_le h_even
  exact ⟨R, hR.norm_coeff_le_one, C.exists_norm_coeff_eq_one h_isog hα₀ hR,
    by rw [← hR.taylorVia_eq, taylorVia_comp_mul_rescale (p := p) (C.σ ^ 2) α]⟩

omit [PrimeSevenModEight d] in
/-- The Taylor series of `σ ^ 2` is `x θ ^ 2`. Here `σ` is the sigma function of the lattice, `θ`
is its normalised twisted translate by `t`, and `x` is the series of `C.translatedX`. -/
lemma taylorVia_sigma_sq :
    taylorVia ιₚ (C.σ ^ 2) = taylorVia ιₚ C.translatedX * taylorVia ιₚ C.θ ^ 2 := by
  rw [taylorVia, C.taylorAtZero_congr (f := C.σ ^ 2) (g := fun z ↦ C.translatedX z * C.θ z ^ 2)
      fun z hz ↦ C.sigma_sq_eq_translatedX_mul_theta_sq hz,
    taylorAtZero_mul (by fun_prop) (by fun_prop), taylorAtZero_pow (by fun_prop), map_mul, map_pow]

/-- Let `α` in the ring of integers `quadInt d` have the norm `ν`. As Taylor series over `ℂ_[p]`,
`θ(α z) = θ ^ ν v` for a series `v ∈ C.integralSeriesRing = 𝒪[[y]]` with the constant coefficient
`1`. Here `θ` is the normalised twisted translate of `σ` by `t`. -/
lemma exists_rescale_theta_eq_pow_mul_of_mem_quadInt {α : ℂ} (hα : α ∈ quadInt d) {ν : ℕ}
    (hν : α * conj α = ν) :
    ∃ v ∈ C.integralSeriesRing, constantCoeff v = 1 ∧
      rescale (ιₚ α) (taylorVia ιₚ C.θ) = taylorVia ιₚ C.θ ^ ν * v :=
  C.exists_rescale_theta_eq_theta_pow_mul (C.isIsogeny_of_mem_quadInt hα hν)

/-- Let `R` be a complex polynomial whose coefficients are integral at the place `ιₚ` and whose
coefficient of degree `i` is a unit there. Then `R(x)` has the reduced order (the order in `y`
modulo the maximal ideal) at most `2 i`, where `x` is the series of `C.translatedX`. -/
lemma reducedOrder_aeval_translatedX_le {R : Polynomial ℂ} (hR : ∀ j : ℕ, ‖ιₚ (R.coeff j)‖ ≤ 1)
    {i : ℕ} (hi : ‖ιₚ (R.coeff i)‖ = 1) :
    C.reducedOrder ((R.map ιₚ).aeval (taylorVia ιₚ C.translatedX)) ≤ 2 * i := by
  obtain ⟨S, hS⟩ : ∃ S : (valRingCp p)⟦X⟧, seriesToCp S = (R.map ιₚ : Polynomial ℂ_[p]) :=
    mem_range_seriesToCp.2 (by simpa using hR)
  have h_coeff : ((coeff i S : valRingCp p) : ℂ_[p]) = ιₚ (R.coeff i) :=
    (congrArg (coeff i) hS).trans (by simp)
  have h_unit : IsUnit (coeff i S) := isUnit_integer_iff_norm_eq_one.2 (by rw [h_coeff, hi])
  have h_order : (S.map (residue (valRingCp p))).order ≤ i :=
    order_le i (h_unit.map (residue (valRingCp p))).ne_zero
  have hx₀ : constantCoeff (taylorVia ιₚ C.translatedX) = 0 :=
    C.constantCoeff_taylorVia_translatedX
  rw [← subst_coe (.of_constantCoeff_zero' hx₀), ← hS,
    C.reducedOrder_subst C.taylorVia_translatedX_mem_integralSeriesRing hx₀,
    C.reducedOrder_translatedX, mul_comm]
  gcongr

omit [PrimeSevenModEight d] in
/-- Cancelling `θ ^ (2 ν)` from `σ(α z) ^ 2 = θ ^ (2 ν) R(x)` and `θ(α z) = θ ^ ν * v` gives the
power-series identity `x(α z) * v ^ 2 = R(x)` for `x = taylorVia ιₚ C.translatedX`. -/
private lemma rescale_translatedX_mul_sq_eq_aeval {α : ℂ} {ν : ℕ} {R : Polynomial ℂ}
    {v : ℂ_[p]⟦X⟧}
    (hR : rescale (ιₚ α) (taylorVia ιₚ (C.σ ^ 2)) =
      taylorVia ιₚ C.θ ^ (2 * ν) * (R.map ιₚ).aeval (taylorVia ιₚ C.translatedX))
    (hθ : rescale (ιₚ α) (taylorVia ιₚ C.θ) = taylorVia ιₚ C.θ ^ ν * v) :
    rescale (ιₚ α) (taylorVia ιₚ C.translatedX) * (v * v) =
      (R.map ιₚ).aeval (taylorVia ιₚ C.translatedX) := by
  have hθ_unit : IsUnit (taylorVia ιₚ C.θ) :=
    isUnit_iff_constantCoeff.2 (C.constantCoeff_taylorVia_theta.symm ▸ isUnit_one)
  refine (hθ_unit.pow (2 * ν)).mul_left_cancel ?_
  rw [← hR, taylorVia_sigma_sq, map_mul, map_pow, hθ]
  ring

/-- **Inseparable degree.** Let `d` be a prime ≡ 7 mod 8 and fix a `p`-adic place of ℂ. Let
`C : CMLattice d` be a CM lattice: a lattice stable under the integers of ℚ(√-d), with a point `t`
of order two scaled so that `℘''(t) = 2` and a square root of `12 ℘(t)`, and with neither `ω t` nor
`ω̄ t` in the lattice, where `ω = (1 + √-d) / 2`. If `α ≠ 0` lies in the ring of integers
`quadInt d` of `ℚ(√-d)` and `α ᾱ = ν`, then `C.insepDegree α` is at most `ν`; this is the order in
`y` of `y(α z)` modulo the maximal ideal of `𝒪` at the chosen place, where `y` is the Taylor series
of `C.translatedY`. -/
lemma insepDegree_le {α : ℂ} (hα : α ∈ quadInt d) (hα₀ : α ≠ 0) {ν : ℕ} (hν : α * conj α = ν) :
    C.insepDegree (p := p) α ≤ ν := by
  -- We have `x(α z) v ^ 2 = R(x)` with the unit `v = θ(α z) / θ ^ ν`; compare the orders.
  obtain ⟨R, hR_int, ⟨i, _, hi_unit⟩, hR⟩ :=
    C.exists_rescale_sigma_sq_eq (p := p) hα hα₀ hν
  obtain ⟨v, hv, hv₀, hθ⟩ := C.exists_rescale_theta_eq_pow_mul_of_mem_quadInt (p := p) hα hν
  set x : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedX
  have hx : x ∈ C.integralSeriesRing := C.taylorVia_translatedX_mem_integralSeriesRing
  have h_key : rescale (ιₚ α) x * (v * v) = (R.map ιₚ).aeval x :=
    C.rescale_translatedX_mul_sq_eq_aeval hR hθ
  have hv_order : C.reducedOrder (v * v) = 0 :=
    C.reducedOrder_eq_zero (mul_mem hv hv) (by simp [hv₀])
  have hx_rescale : rescale (ιₚ α) x ∈ C.integralSeriesRing :=
    C.isSeriesGenerator_translatedY.rescale_mem
      (C.rescale_translatedY_mem_of_mem_quadInt hα) hx
  have h_two : 2 * C.insepDegree α ≤ 2 * ν := calc
    2 * C.insepDegree α = C.reducedOrder (rescale (ιₚ α) x * (v * v)) := by
      rw [C.reducedOrder_mul hx_rescale (mul_mem hv hv), hv_order, add_zero,
        C.reducedOrder_rescale hα hx, C.reducedOrder_translatedX]
    _ ≤ 2 * i := by
      rw [h_key]
      exact C.reducedOrder_aeval_translatedX_le hR_int hi_unit
    _ ≤ 2 * ν := by gcongr
  exact (ENat.mul_le_mul_left_iff two_ne_zero (ENat.ofNat_ne_top 2)).1 h_two

/-- **Inseparable degree of `π_p`.** For every prime `p` the inseparable degree of `π_p` (the order
in `y` of `y(π_p z)` modulo the maximal ideal) is at most `q_p`. Here `π_p = piPrime d p` is `√-d`
for `p = d` and `p` otherwise, and `q_p = primeNorm d p` is the norm of a prime of `ℚ(√-d)` above
`p`. A case of Deuring's criterion: the formal group of the reduction has height at most one at
split primes and at most two at the others.

This is a special case of [Blake, *A Deuring criterion for abelian varieties*
(Theorem 1.1 (Deuring), p. 1)][blake2014]. -/
lemma insepDegree_piPrime_le : C.insepDegree (p := p) (piPrime d p) ≤ primeNorm d p := by
  obtain hp | hp := ne_or_eq (chiK d p) 1
  · exact C.insepDegree_le (piPrime_mem_quadInt d) (piPrime_ne_zero d) (piPrime_mul_conj d hp)
  -- For split `p` (`chiK d p = 1`) we have `π_p = q_p = p`, and `p ^ h = α ᾱ` with `‖ιₚ ᾱ‖ = 1`.
  obtain ⟨h, α, h_ne, hα, h_norm, h_unit⟩ : ∃ (h : ℕ) (α : ℂ),
      h ≠ 0 ∧ α ∈ quadInt d ∧ α * conj α = p ^ h ∧ ‖ιₚ (conj α)‖ = 1 :=
    exists_mul_conj_eq_pow hp
  have hα₀ : α ≠ 0 := fun hα_zero ↦ by simp [hα_zero] at h_unit
  have h_pow : C.insepDegree p ^ h ≤ (p : ℕ∞) ^ h := calc
    C.insepDegree p ^ h = C.insepDegree α * C.insepDegree (conj α) := by
      rw [← C.insepDegree_pow (natCast_mem _ p), ← h_norm,
        C.insepDegree_mul hα (conj_mem_quadInt hα)]
    _ = C.insepDegree α := by rw [C.insepDegree_eq_one (conj_mem_quadInt hα) h_unit, mul_one]
    _ ≤ (p : ℕ∞) ^ h := by exact_mod_cast C.insepDegree_le hα hα₀ (by rw [h_norm, Nat.cast_pow])
  have hpd : p ≠ d := ne_of_chiK_eq_one hp
  rw [show primeNorm d p = p by simp [primeNorm, hp], piPrime, ite_eq_right hpd]
  by_contra! h_lt
  exact (WithTop.pow_lt_pow_left h_lt h_ne).not_ge h_pow

end CMLattice

end New
