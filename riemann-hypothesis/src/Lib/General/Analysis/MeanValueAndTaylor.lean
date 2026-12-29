module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Deriv.Second
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.SimpleRing.Principal
public import Lib.Speed
import TauCeti.MeasureTheory.Integral.Prod.Basic
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Circle means, Taylor series at zero, a power bound, and smooth matrix operations

This file proves mean value facts for circle averages and a halving criterion for upper bounds. It
develops the algebra of Taylor series at 0 of analytic functions and proves an elementary bound of
x^l by a factorial and exponentials. It also gives smoothness rules for matrix operations and
extends analytic germs to globally smooth maps.

The definition `New.taylorAtZero f` is the formal power series whose `n`-th coefficient is
`iteratedDeriv n f 0 / n !`, the Taylor series of `f : ℂ → ℂ` at 0.

## Main definitions and results

* `New.taylorAtZero_mul`, `New.taylorAtZero_comp_mul`, `New.eq_of_taylorAtZero_eq`: Taylor series
  at 0 of products and of `z ↦ f (a * z)`; such a series determines an entire function.
* `New.integral_eq_of_probability_mean`: an integral is unchanged when the integrand is
  averaged over measure preserving maps with respect to a probability measure.
* `New.integral_comp_toCircle_eq_apply_zero`: the mean value property over the unit circle of a
  function holomorphic on the closed unit disc, for the Haar probability measure of `ℝ / ℤ`.
* `New.le_of_halving`: let `c ≥ 0`. A function bounded above is at most `c` if each of its bounds
  can be halved at the points where it exceeds `c`.
* `New.exists_contDiff_eventuallyEq`: a map on a finite-dimensional space that is of class `C^ω`
  at a point agrees near it with a globally smooth map.

## Relation to the literature

The results of this file include the mean value property of holomorphic functions and the fact that
an entire function is determined by its Taylor series at 0.
-/

@[expose] public section

/-! ## Circle averages, the mean value property and a halving criterion for upper bounds -/

section CircleMean

namespace New

open MeasureTheory Real AddCircle

/-- Averaging over a probability space of measure preserving maps leaves the integral unchanged.
Suppose `μ` is s-finite and the maps `T θ` preserve `μ` and are jointly measurable.
If `f` is integrable and `g x` is the average of `f (T θ x)`, then `f` and `g` have the same
integral. -/
theorem integral_eq_of_probability_mean {G Ω : Type*} [MeasurableSpace G] [MeasurableSpace Ω]
    {μ : Measure G} [SFinite μ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f g : G → ℂ} {T : Ω → G → G} (hT_meas : Measurable T.uncurry)
    (hT : ∀ θ : Ω, MeasurePreserving (T θ) μ μ) (hf : Integrable f μ)
    (h_mean : ∀ x : G, ∫ θ : Ω, f (T θ x) ∂ν = g x) :
    ∫ x : G, f x ∂μ = ∫ x : G, g x ∂μ :=
  MeasureTheory.integral_eq_of_probability_mean hT_meas
    (.of_forall fun θ ↦ (hT θ).map_eq) hf (.of_forall h_mean)

/-- The mean value property: the mean over the unit circle of a function holomorphic on the closed
unit disc is its value at the centre. -/
theorem integral_comp_toCircle_eq_apply_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 1)) :
    ∫ θ : UnitAddCircle, f θ.toCircle = f 0 := by
  calc ∫ θ : UnitAddCircle, f θ.toCircle
      = circleAverage f 0 1 := by
        simpa only [AddCircle.integral_haarAddCircle, inv_one, one_smul, Complex.ofReal_one,
          one_mul, add_zero] using AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) f 0 1
    _ = f 0 := (hf.diffContOnCl_ball (by rw [abs_one])).circleAverage

/-- Halving criterion: let `f` be a real function bounded above and `c ≥ 0`. If for every upper
bound `M ≥ 0` of `f` each value is at most `M / 2` or at most `c`, then `f ≤ c`. -/
lemma le_of_halving {X : Sort*} {f : X → ℝ} {c B : ℝ} (hB : ∀ x : X, f x ≤ B) (hc : 0 ≤ c)
    (h_halve : ∀ M ≥ (0 : ℝ), (∀ x : X, f x ≤ M) → ∀ x : X, f x ≤ M / 2 ∨ f x ≤ c) (x : X) :
    f x ≤ c := by
  -- Let `s` be the supremum of `f`. Halving the bound `|s|` gives `s ≤ max (|s| / 2) c`, which
  -- forces `s ≤ c`: if `s ≤ |s| / 2`, then `s ≤ 0 ≤ c`.
  have h_le_sup : ∀ y : X, f y ≤ iSup f := le_ciSup ⟨B, Set.forall_mem_range.2 hB⟩
  have h_sup : iSup f ≤ max (|iSup f| / 2) c :=
    Real.iSup_le (fun y ↦ le_max_iff.2 <| h_halve |iSup f| (abs_nonneg _)
      (fun z ↦ (h_le_sup z).trans (le_abs_self _)) y) (le_max_of_le_right hc)
  have h_sup_le : iSup f ≤ c := by grind
  exact (h_le_sup x).trans h_sup_le

end New

end CircleMean

/-!
## Algebra of one-variable Taylor series at 0

For functions analytic at 0 the Taylor series `New.taylorAtZero` respects sums, products, powers and
polynomial expressions (`New.taylorAtZero_add`, `New.taylorAtZero_mul`, `New.taylorAtZero_pow`,
`New.taylorAtZero_eval`); by `New.taylorAtZero_comp_mul` the series of z ↦ f (a z) is the series of
f rescaled by a, and `New.eq_of_taylorAtZero_eq` says that the Taylor series at 0 determines an
entire function.
-/

section TaylorSeries

open PowerSeries Nat AnalyticAt Complex

attribute [fun_prop] Differentiable.analyticAt

namespace New

/-- The Taylor series ∑ f⁽ⁿ⁾(0) zⁿ/n! at 0 of a function f : ℂ → ℂ, as a formal power series. -/
noncomputable def taylorAtZero (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / n.factorial

/-- The `n`-th coefficient of `taylorAtZero f` is `iteratedDeriv n f 0 / n !`. -/
@[simp]
lemma coeff_taylorAtZero {f : ℂ → ℂ} (n : ℕ) :
    coeff n (taylorAtZero f) = iteratedDeriv n f 0 / n ! :=
  coeff_mk n _

/-- The constant coefficient of `taylorAtZero f` is `f 0`. -/
@[simp]
lemma constantCoeff_taylorAtZero {f : ℂ → ℂ} : constantCoeff (taylorAtZero f) = f 0 := by
  simp [taylorAtZero]

/-- The Taylor series at `0` of a constant function `c` is the constant power series `C c`. -/
@[simp]
lemma taylorAtZero_const (c : ℂ) : (taylorAtZero fun _ : ℂ ↦ c) = C c := by
  ext ⟨_ | n⟩ <;> simp [iteratedDeriv_const]

/-- The Taylor series `taylorAtZero` at 0 of `z ↦ f (a * z)` is that of `f` with the `n`-th
coefficient multiplied by `a ^ n` (`PowerSeries.rescale a`). No analyticity is needed. -/
@[simp]
lemma taylorAtZero_comp_mul (a : ℂ) (f : ℂ → ℂ) :
    taylorAtZero (fun z : ℂ ↦ f (a * z)) = rescale a (taylorAtZero f) := by
  ext n
  simp [TauCeti.iteratedDeriv_comp_mul_left, smul_eq_mul, mul_div_assoc]

/-- For a function analytic at zero, the derivative formula for the Taylor series agrees
with Tau Ceti's construction by iterated divided differences. -/
private lemma taylorAtZero_eq_taylorSeries {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    taylorAtZero f = TauCeti.taylorSeries f 0 := by
  ext n
  rw [coeff_taylorAtZero, hf.coeff_taylorSeries_eq_iteratedDeriv_div n]

/-- Two entire functions with the same Taylor series at 0 are equal. -/
lemma eq_of_taylorAtZero_eq {f g : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hg_diff : Differentiable ℂ g) (h_eq : taylorAtZero f = taylorAtZero g) : f = g := by
  have h_tau : TauCeti.taylorSeries f 0 = TauCeti.taylorSeries g 0 := by
    rwa [← taylorAtZero_eq_taylorSeries (hf_diff.analyticAt 0),
      ← taylorAtZero_eq_taylorSeries (hg_diff.analyticAt 0)]
  exact AnalyticOnNhd.eq_of_taylorSeries_eq (fun z _ ↦ hf_diff.analyticAt z)
    (fun z _ ↦ hg_diff.analyticAt z) h_tau

/-- The Taylor series at 0 of a sum of two functions analytic at 0 is the sum of their Taylor
series. -/
@[simp]
lemma taylorAtZero_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorAtZero (fun z : ℂ ↦ f z + g z) = taylorAtZero f + taylorAtZero g := by
  change taylorAtZero (f + g) = _
  rw [taylorAtZero_eq_taylorSeries (hf.add hg), taylorAtZero_eq_taylorSeries hf,
    taylorAtZero_eq_taylorSeries hg]
  exact TauCeti.taylorSeries_add hf hg

/-- The Taylor series at 0 of a product of two functions analytic at 0 is the product of their
Taylor series. -/
@[simp]
lemma taylorAtZero_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorAtZero (fun z : ℂ ↦ f z * g z) = taylorAtZero f * taylorAtZero g := by
  change taylorAtZero (f * g) = _
  rw [taylorAtZero_eq_taylorSeries (hf.mul hg), taylorAtZero_eq_taylorSeries hf,
    taylorAtZero_eq_taylorSeries hg]
  exact TauCeti.taylorSeries_mul hf hg

/-- Let `f` be analytic at 0 and `P` a polynomial. Then the Taylor series of `P ∘ f` is `P`
evaluated at the Taylor series of `f`. -/
@[simp]
lemma taylorAtZero_eval {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (P : Polynomial ℂ) :
    taylorAtZero (fun z : ℂ ↦ P.eval (f z)) = Polynomial.aeval (taylorAtZero f) P := by
  have hPf : AnalyticAt ℂ (fun z ↦ P.eval (f z)) 0 := by fun_prop
  rw [taylorAtZero_eq_taylorSeries hPf, taylorAtZero_eq_taylorSeries hf]
  exact hf.taylorSeries_eval P

/-- The Taylor series at 0 of `f ^ n` is the `n`-th power of that of `f`, for `f` analytic
at 0. -/
@[simp]
lemma taylorAtZero_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorAtZero (fun z : ℂ ↦ f z ^ n) = taylorAtZero f ^ n := by
  simpa using taylorAtZero_eval hf (Polynomial.X ^ n)

end New

end TaylorSeries

/-! ## A bound of x^l by a factorial and an exponential -/

section PowerExpBound

open Real

/-- For a natural number `l`, a real `x ≥ 0` and a real `v`:
`x ^ l ≤ exp (log l! + l v + x / exp v)`. This is `t ^ l / l! ≤ exp t` at `t = x / exp v`. -/
lemma New.pow_le_exp_log_factorial_add (l : ℕ) (x : NNReal) (v : ℝ) :
    (x : ℝ) ^ l ≤ exp (log l.factorial + l * v + x / exp v) := by
  calc (x : ℝ) ^ l = l.factorial * exp v ^ l * ((x / exp v) ^ l / l.factorial) := by
        simp [field, div_pow]
    _ ≤ l.factorial * exp v ^ l * exp (x / exp v) := by
        gcongr
        exact pow_div_factorial_le_exp _ (by positivity) l
    _ = exp (log l.factorial + l * v + x / exp v) := by
        simp [exp_add, exp_log, l.factorial_pos, exp_natCast_mul]

end PowerExpBound

/-!
## Smoothness of matrix operations and extension of analytic germs

Matrices carry the elementwise sup norm. The exponent `N` is any order of smoothness, finite, `∞`
or analytic (`ω`).
-/

section SmoothMatrices

open Matrix ContDiff Norms.Elementwise NormedSpace

namespace New

variable {X l m o : Type*}
  {N : ℕ∞ω} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype l] [Fintype m]

/-- A map from a finite-dimensional real normed space to a real normed space that is of class
`C^ω` at `x` (analytic, if the target is complete) agrees near `x` with a globally smooth map. -/
lemma exists_contDiff_eventuallyEq {Y : Type*} [FiniteDimensional ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : X → Y} {x : X} (hf : ContDiffAt ℝ ω f x) :
    ∃ g : X → Y, ContDiff ℝ ∞ g ∧ g =ᶠ[nhds x] f := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn (m := ∞) (by simp) (by simp)
  obtain ⟨g, hg, _, hgf⟩ := hfs.exists_contDiff_eventuallyEq_of_finiteDimensional hs
  exact ⟨g, hg, hgf⟩

/-- Complex conjugation is smooth over `ℝ`, of every order `N`. -/
@[fun_prop]
lemma contDiff_conj : ContDiff ℝ N (starRingEnd ℂ) := Complex.conjCLE.contDiff

/-- Matrix multiplication of complex matrices is smooth over `ℝ` for the elementwise norm. -/
@[fun_prop]
lemma contDiff_matrix_mul [Fintype o] :
    ContDiff ℝ N fun p : Matrix l m ℂ × Matrix m o ℂ ↦ p.1 * p.2 := by
  refine contDiff_pi' fun i ↦ contDiff_pi' fun j ↦ ?_
  simp only [Matrix.mul_apply]
  fun_prop

/-- The conjugate transpose of complex matrices is smooth over `ℝ` for the elementwise norm. -/
@[fun_prop]
lemma contDiff_conjTranspose : ContDiff ℝ N (conjTranspose : Matrix l m ℂ → Matrix m l ℂ) :=
  (conjTransposeLinearEquiv l m ℝ ℂ).toContinuousLinearEquiv.contDiff

end New

end SmoothMatrices
