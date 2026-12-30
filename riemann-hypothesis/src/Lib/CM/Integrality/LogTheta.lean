module

public import Mathlib.RingTheory.PowerSeries.Log
import TauCeti.RingTheory.MvPowerSeries.Derivative
import TauCeti.RingTheory.MvPowerSeries.Rescale
import TauCeti.RingTheory.MvPowerSeries.Subst.Subring
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Cubic.Addition
import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Subst.Subring
public import Lib.General.NumberTheory.PadicLimitsValuation
public import Lib.CM.FormalGroup.IntegralParameter
import Lib.CM.Integrality.IsogenyIntegrality
import Lib.General.Algebra.SeriesBounds
import Lib.General.NumberTheory.SUnitsAndClassNumber

/-!
# The logarithm of the theta function of a CM lattice and the integral group law

For a CM lattice, `g = -log θ` is the power series of the negative logarithm of its theta function,
read in `ℂ_p`. The file proves integrality statements for `g` and its rescalings; `expSubst f` is
the exponential series evaluated at a series `f` without constant term.

The integrality statements about the ring `𝒪[[y]]` assume that `d` is a prime congruent to `7`
modulo `8` (`PrimeSevenModEight d`). The main imported notions are the following.

* `C.θ`: the translate of the sigma function `C.σ` of the lattice `Λ` by the two-torsion point `t`,
  twisted and normalised to `θ(0) = 1`.
* `C.translatedX` and `C.translatedY`: the coordinates `x(z) = ℘(z + t) - ℘(t)` and
  `y(z) = (℘'(z + t) - a₁ x(z)) / 2` on the cubic `y² + a₁ x y = x³ + x` of the lattice; `y` is a
  parameter at the origin.
* `taylorVia ιₚ f`: the Taylor series of `f` at `0`, read in `ℂ_p` through the place `ιₚ`.
* `C.integralSeriesRing`: the ring `𝒪[[y]]` of integral power series in the series of `y`.
* `normPairClosure d`: the closure in `ℂ_p²` of the set of pairs `(α, α ᾱ)`, for integers `α` of
  `K = ℚ(√-d)`.

## Main definitions and results

* `New.CMLattice.derivative_derivative_negLogTheta`: `g'' = g''(0) + x`.
* `New.CMLattice.rescale_translatedY_mem_of_mem_normPairClosure`,
  `New.CMLattice.expSubst_sub_rescale_mem`: for a limit `(δ, s)` of pairs `(α, α ᾱ)` with `α` an
  integer of `K`, the series `y(δ z)` and `exp (s g(z) - g(δ z))` lie in `𝒪[[y]]`.
* `New.CMLattice.sqrt_mul_coeff_two_negLogTheta_mem_valRingCp`: `√-d g''(0) / 2` is integral.
* `New.CMLattice.multiSeriesRing`: for linear forms `μ_i`, the ring `𝒪[[y(μ_i z)]]` of integral
  power series in the series `y(μ_i z)`.
* `New.CMLattice.translatedY_add_mem_multiSeriesRing`: the group law is integral.

## Relation to the literature

Known result: the second logarithmic derivative of a theta function is a Weierstrass function up to
a constant. Moreover `θ(α z) / θ(z) ^ (α ᾱ)` is a unit on the formal group.

Known result: the formal group law of a Weierstrass curve has integral coefficients. Source:
Silverman, The Arithmetic of Elliptic Curves, IV.1 and IV.2.
-/

@[expose] public section

/-!
## The logarithm of the theta function

The addition formula for `θ`, differentiated twice, gives `g'' = g''(0) + x`.
-/

section NegLogTheta

open PowerSeries WithPiTopology ComplexConjugate

namespace New

/-- The series `f(a z)` depends continuously on `a`, coefficient by coefficient. -/
lemma continuous_rescale {R : Type*} [CommSemiring R] [TopologicalSpace R] [ContinuousMul R]
    (f : R⟦X⟧) : Continuous fun a : R ↦ rescale a f := by
  refine continuous_iff_continuousAt.2 fun a ↦ (tendsto_iff_coeff_tendsto _ _ _ _).2 fun n ↦ ?_
  simp only [coeff_rescale]
  exact ((continuous_pow n).mul continuous_const).tendsto a

/-- For a series `g` without constant term, `exp (s g)` depends continuously on `s`. -/
lemma continuous_expSubst_smul {p : ℕ} [Fact p.Prime] {g : ℂ_[p]⟦X⟧}
    (hg₀ : constantCoeff g = 0) : Continuous fun s : ℂ_[p] ↦ expSubst (s • g) := by
  simp only [expSubst, ← subst_rescale_eq_subst_smul _ (.of_constantCoeff_zero' hg₀)]
  exact (continuous_subst (.of_constantCoeff_zero' hg₀)).comp (continuous_rescale (exp ℂ_[p]))

/-- For a series `g` without constant term, `exp g * exp (-g) = 1`. -/
lemma expSubst_mul_expSubst_neg_eq_one {p : ℕ} [Fact p.Prime] {g : ℂ_[p]⟦X⟧}
    (hg₀ : constantCoeff g = 0) : expSubst g * expSubst (-g) = 1 := by
  have h_neg : constantCoeff (-g) = 0 := by rw [map_neg, hg₀, neg_zero]
  rw [← expSubst_add _ hg₀ h_neg, add_neg_cancel, expSubst, subst_zero_eq_C_constantCoeff,
    constantCoeff_exp, map_one, map_one]

namespace CMLattice
variable {d : ℕ} (C : CMLattice d)

/-- The derivative of the even function `θ` vanishes at `0`. -/
lemma deriv_theta_zero : deriv C.θ 0 = 0 :=
  self_eq_neg.1 <| by simpa only [C.theta_neg, neg_zero] using deriv_comp_neg C.θ 0

/-- Let `Λ` be the lattice of `C`, `t` its 2-torsion point and `θ` its theta function. For
`z + t ∉ Λ`, we have `θ'(z)² = θ(z) θ''(z) + (−θ''(0) + x(z)) θ(z)²`, where `x(z) = ℘(z + t) − ℘(t)`
is `translatedX`. This is the equation `g'' = g''(0) + x(z)` for `g = -log θ`, multiplied by `θ²`;
here `g''(0) = -θ''(0)`. -/
lemma deriv_theta_sq {z : ℂ} (hz : z + C.t ∉ C.Λ) : deriv C.θ z ^ 2 =
    C.θ z * deriv (deriv C.θ) z + (-deriv (deriv C.θ) 0 + C.translatedX z) * C.θ z ^ 2 := by
  -- Differentiate the addition formula for `θ(z + w) θ(z - w)` twice in `w`, at `w = 0`.
  have h_left : deriv (fun v ↦ deriv (fun w ↦ C.θ (z + w) * C.θ (z - w)) v) 0 =
      deriv (deriv C.θ) z * C.θ z + -(deriv C.θ z * deriv C.θ z) +
        (C.θ z * deriv (deriv C.θ) z + -(deriv C.θ z * deriv C.θ z)) := by
    simp (disch := fun_prop) [deriv_comp_const_add, deriv_comp_const_sub]
  have h_right : deriv (fun v ↦ deriv
      (fun w ↦ C.θ z ^ 2 * (C.θ w ^ 2 - C.translatedX z * C.σ w ^ 2)) v) 0 =
      C.θ z ^ 2 * (2 * deriv (deriv C.θ) 0 - C.translatedX z * 2) := by
    simp (disch := fun_prop) [C.deriv_theta_zero, C.theta_zero, sigma_apply_zero, deriv_sigma_zero]
  rw [funext (C.theta_add_mul_theta_sub hz), h_right] at h_left
  linear_combination (1 / 2 : ℂ) * h_left

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The power series `g = -log θ` with `g(0) = 0`: the negative logarithm of the Taylor series of
`θ`, read in `ℂ_p`. -/
noncomputable def negLogTheta : ℂ_[p]⟦X⟧ := -logOf (taylorVia ιₚ C.θ)

/-- The constant coefficient of the Taylor expansion of the theta series `C.θ` is 1. -/
lemma constantCoeff_taylorVia_theta : constantCoeff (taylorVia ιₚ C.θ) = 1 := by
  rw [constantCoeff_taylorVia, C.theta_zero, map_one]

/-- The constant coefficient of the Taylor expansion of `translatedX` is zero. -/
lemma constantCoeff_taylorVia_translatedX : constantCoeff (taylorVia ιₚ C.translatedX) = 0 := by
  rw [constantCoeff_taylorVia, translatedX, zero_add, sub_self, map_zero]

/-- The constant coefficient of the negative log-theta series is zero. -/
lemma constantCoeff_negLogTheta : constantCoeff C.negLogTheta = 0 := by
  rw [negLogTheta, map_neg, constantCoeff_logOf C.constantCoeff_taylorVia_theta, neg_zero]

/-- The Taylor expansion of `θ` is the formal exponential of `-C.negLogTheta`. -/
lemma taylorVia_theta_eq_expSubst : taylorVia ιₚ C.θ = expSubst (-C.negLogTheta) := by
  rw [negLogTheta, neg_neg]
  exact (subst_exp_logOf C.constantCoeff_taylorVia_theta).symm

/-- Logarithmic derivative identity for `θ` in `ℂ_p[[X]]`, expressing the derivative of
`taylorVia ιₚ C.θ` via `-log θ`. -/
lemma derivative_taylorVia_theta :
    d⁄dX (taylorVia ιₚ C.θ) = -(taylorVia ιₚ C.θ * d⁄dX C.negLogTheta) := by
  rw [negLogTheta, map_neg, mul_neg, neg_neg,
    mul_derivative_logOf C.constantCoeff_taylorVia_theta]

/-- The linear coefficient of `g = -log θ` vanishes, since `θ'(0) = 0`. -/
lemma coeff_one_negLogTheta : coeff 1 C.negLogTheta = 0 := by
  have h_deriv : coeff 0 (d⁄dX C.negLogTheta) = 0 := by
    simpa [derivative_taylorVia, C.deriv_theta_zero, C.constantCoeff_taylorVia_theta] using
      congrArg constantCoeff C.derivative_taylorVia_theta
  simpa [coeff_derivative] using h_deriv

/-- The Taylor series `θ` satisfies `θ'² = θ θ'' + (g''(0) + x) θ²`, with `g''(0) = -θ''(0)` and
`x = translatedX`. -/
lemma derivative_taylorVia_theta_sq : d⁄dX (taylorVia ιₚ C.θ) ^ 2 =
    taylorVia ιₚ C.θ * d⁄dX (d⁄dX (taylorVia ιₚ C.θ)) +
      (PowerSeries.C (ιₚ (-deriv (deriv C.θ) 0)) + taylorVia ιₚ C.translatedX) *
        taylorVia ιₚ C.θ ^ 2 := by
  have h_tay : map ιₚ (taylorAtZero fun z : ℂ ↦ deriv C.θ z ^ 2) =
      map ιₚ (taylorAtZero fun z : ℂ ↦ C.θ z * deriv (deriv C.θ) z +
        (-deriv (deriv C.θ) 0 + C.translatedX z) * C.θ z ^ 2) :=
    congrArg (map ιₚ) (C.taylorAtZero_congr fun z hz ↦ C.deriv_theta_sq hz)
  simp (disch := fun_prop) only [taylorAtZero_pow, taylorAtZero_add, taylorAtZero_mul,
    taylorAtZero_const] at h_tay
  simpa only [taylorVia, derivative_taylorVia, map_add, map_mul, map_pow, map_C] using h_tay

/-- Let `ιₚ : ℂ → ℂ_[p]` be a `p`-adic place. Let `g = -log θ` be the negative logarithm, normalised
by `g(0) = 0`, of the Taylor series at `0` of the theta function `θ` of `C`, read in `ℂ_[p]`. Let
`x` be the Taylor series of `translatedX`, `x(z) = ℘(z + t) − ℘(t)` for the 2-torsion point `t`,
with coefficients mapped to `ℂ_[p]` by `ιₚ`. Then `g'' = g''(0) + x` as power series, where the
constant `g''(0)` is twice the second coefficient of `g`. -/
lemma derivative_derivative_negLogTheta : d⁄dX (d⁄dX C.negLogTheta) =
    .C (2 * coeff 2 C.negLogTheta) + taylorVia ιₚ C.translatedX := by
  set θ : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.θ
  set c : ℂ_[p] := ιₚ (-deriv (deriv C.θ) 0)
  have h_ser : d⁄dX θ ^ 2 =
      θ * d⁄dX (d⁄dX θ) + (.C c + taylorVia ιₚ C.translatedX) * θ ^ 2 :=
    C.derivative_taylorVia_theta_sq
  have h_first : d⁄dX θ = -(θ * d⁄dX C.negLogTheta) := C.derivative_taylorVia_theta
  have h_second : d⁄dX (d⁄dX θ) = -(θ * d⁄dX (d⁄dX C.negLogTheta) +
      d⁄dX C.negLogTheta * d⁄dX θ) := by
    conv_lhs => rw [h_first, map_neg, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hθ_ne : θ ≠ 0 := fun h_zero ↦ by
    have h_one : constantCoeff θ = 1 := C.constantCoeff_taylorVia_theta
    simp [h_zero] at h_one
  have h_eq : d⁄dX (d⁄dX C.negLogTheta) = .C c + taylorVia ιₚ C.translatedX := by
    refine mul_right_cancel₀ (pow_ne_zero 2 hθ_ne) ?_
    rw [h_second, h_first] at h_ser
    linear_combination h_ser
  -- The constant is read off at `z = 0`, where `x` vanishes.
  have h_const : 2 * coeff 2 C.negLogTheta = c := by
    simpa [coeff_derivative, translatedX, one_add_one_eq_two, mul_comm] using
      congrArg (coeff 0) h_eq
  rw [h_const, h_eq]

/-- If `g = -log θ` and `x` is the Taylor series of `translatedX`, then
`x_{k+1} = (k+3)(k+2) g_{k+3}`, since the constant in `g'' = g''(0) + x` drops out. -/
lemma coeff_succ_taylorVia_translatedX (k : ℕ) :
    coeff (k + 1) (taylorVia ιₚ C.translatedX) =
      ((k + 3 : ℕ) : ℂ_[p]) * (k + 2 : ℕ) * coeff (k + 3) C.negLogTheta := by
  have h := congrArg (coeff (k + 1)) C.derivative_derivative_negLogTheta
  rw [map_add, coeff_succ_C, zero_add, coeff_derivative, coeff_derivative] at h
  rw [← h]
  push_cast
  ring

/-- The identity `exp (s g(z) - g(δ z)) = exp (s g(z)) θ(δ z)` for `g = -log θ`, where
`exp f = expSubst f` is the exponential series evaluated at `f`. -/
lemma expSubst_sub_rescale_eq (δ s : ℂ_[p]) :
    expSubst (s • C.negLogTheta - rescale δ C.negLogTheta) =
      expSubst (s • C.negLogTheta) * rescale δ (taylorVia ιₚ C.θ) := by
  have h0 : constantCoeff C.negLogTheta = 0 := C.constantCoeff_negLogTheta
  have h_neg : constantCoeff (-C.negLogTheta) = 0 := by rw [map_neg, h0, neg_zero]
  have h_smul : constantCoeff (s • C.negLogTheta) = 0 := by rw [constantCoeff_smul, h0, smul_zero]
  have h_rescale : constantCoeff (rescale δ (-C.negLogTheta)) = 0 := by
    rw [constantCoeff_rescale, h_neg]
  rw [C.taylorVia_theta_eq_expSubst, rescale_subst h_neg, sub_eq_add_neg, ← map_neg]
  exact expSubst_add _ h_smul h_rescale

/-- If `θ(δ z) = θ(z) ^ n u`, then `exp (n g(z) - g(δ z)) = u` for `g = -log θ`, where
`exp f = expSubst f` is the exponential series evaluated at `f`. -/
lemma expSubst_smul_negLogTheta_sub_rescale_eq {n : ℕ} {δ : ℂ_[p]} {u : ℂ_[p]⟦X⟧}
    (h_rescale : rescale δ (taylorVia ιₚ C.θ) = taylorVia ιₚ C.θ ^ n * u) :
    expSubst ((n : ℂ_[p]) • C.negLogTheta - rescale δ C.negLogTheta) = u := by
  have h_inv : expSubst C.negLogTheta * taylorVia ιₚ C.θ = 1 := by
    rw [C.taylorVia_theta_eq_expSubst, expSubst_mul_expSubst_neg_eq_one C.constantCoeff_negLogTheta]
  rw [C.expSubst_sub_rescale_eq, h_rescale, Nat.cast_smul_eq_nsmul, expSubst,
    TauCeti.subst_exp_nsmul (.of_constantCoeff_zero' C.constantCoeff_negLogTheta), ← mul_assoc,
    ← mul_pow, h_inv, one_pow, one_mul]

/-- The Taylor series at `0` of `x = C.translatedX`, i.e. of `℘(z + t) − ℘(t)`, with `ιₚ` applied to
its coefficients, is divisible by `X ^ 2` in `ℂ_p⟦X⟧`: it has no terms of degree below two. -/
lemma X_sq_dvd_taylorVia_translatedX : X ^ 2 ∣ taylorVia ιₚ C.translatedX := by
  -- Compare constant terms in `x' = 2 y + a₁ x`, where both `x` and `y` vanish at `0`.
  have h1 : coeff 1 (taylorVia ιₚ C.translatedX) = 0 := by
    simpa only [coeff_derivative, zero_add, Nat.cast_zero, mul_one, map_add, map_mul, mul_zero,
      coeff_zero_eq_constantCoeff_apply, C.constantCoeff_taylorVia_translatedX,
      C.isSeriesGenerator_translatedY.constantCoeff_eq_zero] using
      congrArg (coeff 0) (C.derivative_taylorVia_translatedX ιₚ)
  refine X_pow_dvd_iff.2 fun n _ ↦ ?_
  interval_cases n <;> simp [h1, translatedX]

/-- The coefficient of `z²` in the series of `x = translatedX` in `ℂ_p` is `1`. -/
lemma coeff_two_taylorVia_translatedX : coeff 2 (taylorVia ιₚ C.translatedX) = 1 := by
  have h1 : coeff 1 (taylorVia ιₚ C.translatedX) = 0 :=
    X_pow_dvd_iff.1 C.X_sq_dvd_taylorVia_translatedX 1 one_lt_two
  -- Compare linear coefficients in `x' = 2 y + a₁ x`.
  have h_two : coeff 2 (taylorVia ιₚ C.translatedX) * 2 = 1 * 2 := by
    simpa only [coeff_derivative, Nat.cast_one, one_add_one_eq_two, two_mul, map_add, coeff_C_mul,
      h1, C.isSeriesGenerator_translatedY.coeff_one, mul_zero, add_zero, one_mul] using
      congrArg (coeff 1) (C.derivative_taylorVia_translatedX ιₚ)
  exact mul_right_cancel₀ two_ne_zero h_two

/-- For an integer `a` of `K = ℚ(√-d)` and `g = -log θ`, the series
`exp (a ā g(z) - g(a z)) = θ(a z) / θ(z) ^ (a ā)` lies in `integralSeriesRing`, the ring `𝒪[[y]]` of
integral series in `y = translatedY`. -/
lemma expSubst_sub_rescale_mem_of_mem_quadInt [PrimeSevenModEight d] {a : ℂ} (ha : a ∈ quadInt d) :
    expSubst (ιₚ (a * conj a) • C.negLogTheta - rescale (ιₚ a) C.negLogTheta) ∈
      C.integralSeriesRing := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, C.IsIsogeny C.periodPair a N :=
    C.exists_isIsogeny_of_mem_quadInt ha
  obtain ⟨v, _, _, h_eq⟩ : ∃ v ∈ C.integralSeriesRing, constantCoeff v = 1 ∧
      rescale (ιₚ a) (taylorVia ιₚ C.θ) = taylorVia ιₚ C.θ ^ N * v :=
    C.exists_rescale_theta_eq_theta_pow_mul hN
  rwa [hN.mul_conj_eq, map_natCast, C.expSubst_smul_negLogTheta_sub_rescale_eq h_eq]

/-- `C.integralSeriesRing` coincides with Tau Ceti's univariate substitution subring `𝒪⟦y⟧`. -/
private lemma integralSeriesRing_eq_substSubring : C.integralSeriesRing =
    substSubring (valRingCp p) (taylorVia ιₚ C.translatedY)
      C.isSeriesGenerator_translatedY.constantCoeff_eq_zero := (substSubring_def ..).symm

/-- Let `F δ s` be a series that depends continuously on `(δ, s)` and lies in `integralSeriesRing`,
the ring `𝒪[[y]]` of integral series in `y = translatedY`, at the pairs `(α, α ᾱ)` in `ℂ_p²`, with
`α` an integer of `K = ℚ(√-d)`. Then it lies in this ring at every limit of these pairs. -/
lemma mem_integralSeriesRing_of_mem_normPairClosure {F : ℂ_[p] → ℂ_[p] → ℂ_[p]⟦X⟧}
    (hF : Continuous F.uncurry)
    (h_base : ∀ a ∈ quadInt d, F (ιₚ a) (ιₚ (a * conj a)) ∈ C.integralSeriesRing) {δ s : ℂ_[p]}
    (h_pair : (δ, s) ∈ normPairClosure d) : F δ s ∈ C.integralSeriesRing := by
  rw [C.integralSeriesRing_eq_substSubring] at h_base ⊢
  refine (isClosed_substSubring (isClosed_le continuous_norm continuous_const)
    (by simp)).closure_subset (map_mem_closure (f := F.uncurry) hF h_pair ?_)
  rintro x ⟨a, ha, rfl⟩
  exact h_base a ha

variable [PrimeSevenModEight d]

/-- For `α` in the ring of integers `quadInt d` of `ℚ(√-d)`, the series `y(α z)` lies in
`C.integralSeriesRing = 𝒪[[y]]`, where `y` is the Taylor series of `C.translatedY`. -/
lemma rescale_translatedY_mem_of_mem_quadInt {α : ℂ} (hα : α ∈ quadInt d) :
    rescale (ιₚ α) (taylorVia ιₚ C.translatedY) ∈ C.integralSeriesRing := by
  obtain ⟨_, hν⟩ := C.exists_isIsogeny_of_mem_quadInt hα
  exact C.rescale_translatedY_mem_integralSeriesRing hν

/-- For `d` a prime `≡ 7 (mod 8)`, a `p`-adic place `ιₚ`, and `(δ, s)` in `normPairClosure d`, the
closure in `ℂ_p²` of the pairs `ιₚ(α, α ᾱ)` with `α` an integer of `K = ℚ(√-d)`: let `y(X)` be the
`ιₚ`-Taylor series at `0` of `y = C.translatedY`, where `y(z) = ½(℘′(z + t) − a₁x(z))` and
`x(z) = ℘(z + t) − ℘(t)`. Then the rescaled series `y(δ X)` lies in `C.integralSeriesRing`, the ring
`𝒪[[y]]` of integral power series in `y(X)`. -/
lemma rescale_translatedY_mem_of_mem_normPairClosure {δ s : ℂ_[p]}
    (h_pair : (δ, s) ∈ normPairClosure d) :
    rescale δ (taylorVia ιₚ C.translatedY) ∈ C.integralSeriesRing := by
  exact C.mem_integralSeriesRing_of_mem_normPairClosure
    (F := fun δ _ ↦ rescale δ (taylorVia ιₚ C.translatedY))
    ((continuous_rescale _).comp continuous_fst)
    (fun a ha ↦ C.rescale_translatedY_mem_of_mem_quadInt ha) h_pair

/-- For `d` a prime `≡ 7 (mod 8)`, a `p`-adic place `ιₚ`, and `(δ, s)` in `normPairClosure d`, the
closure in `ℂ_p²` of the pairs `ιₚ(α, α ᾱ)` with `α` an integer of `K = ℚ(√-d)`: let
`g = C.negLogTheta` be the series `-log θ` over `ℂ_p` with `g(0) = 0`. Then `exp (s g(X) - g(δ X))`
lies in `C.integralSeriesRing`. This is the ring `𝒪[[y]]` of integral power series in the
`ιₚ`-Taylor series of `y = C.translatedY`, where `y(z) = ½(℘′(z + t) − a₁x(z))` and
`x(z) = ℘(z + t) − ℘(t)`. -/
lemma expSubst_sub_rescale_mem {δ s : ℂ_[p]} (h_pair : (δ, s) ∈ normPairClosure d) :
    expSubst (s • C.negLogTheta - rescale δ C.negLogTheta) ∈ C.integralSeriesRing := by
  refine C.mem_integralSeriesRing_of_mem_normPairClosure
    (F := fun δ s ↦ expSubst (s • C.negLogTheta - rescale δ C.negLogTheta)) ?_
    (fun a ha ↦ C.expSubst_sub_rescale_mem_of_mem_quadInt ha) h_pair
  simp only [Function.uncurry_def, C.expSubst_sub_rescale_eq]
  exact ((continuous_expSubst_smul C.constantCoeff_negLogTheta).comp continuous_snd).mul
    ((continuous_rescale _).comp continuous_fst)

/-- For an integer `a` of `K = ℚ(√-d)` and `g = -log θ`, the number `a (ā - a) g''(0) / 2` is
integral in `ℂ_p`: it is the coefficient of `y²` in `exp (a ā g(z) - g(a z)) ∈ 𝒪[[y]]`. Here
`g''(0) / 2` is the second coefficient of `g`. -/
lemma mul_coeff_two_negLogTheta_mem_valRingCp {a : ℂ} (ha : a ∈ quadInt d) :
    ιₚ (a * (conj a - a)) * coeff 2 C.negLogTheta ∈ valRingCp p := by
  set f : ℂ_[p]⟦X⟧ := ιₚ (a * conj a) • C.negLogTheta - rescale (ιₚ a) C.negLogTheta with hf
  have h_zero : constantCoeff f = 0 :=
    constantCoeff_smul_sub_rescale C.constantCoeff_negLogTheta _ _
  have h_one : coeff 1 f = 0 := by simp [hf, C.coeff_one_negLogTheta]
  have h_two : coeff 2 f = ιₚ (a * (conj a - a)) * coeff 2 C.negLogTheta := by
    simp [hf, mul_sub, sub_mul, sq]
  -- As `f` begins in degree two, `exp f = 1 + f + ⋯` has the terms of `f` in degrees one and two.
  have h_exp_one : coeff 1 (expSubst f) = 0 := by
    rw [expSubst, coeff_one_subst h_zero, h_one, mul_zero]
  have h_exp_two : coeff 2 (expSubst f) = coeff 2 f := by
    simp [expSubst, coeff_two_subst h_zero, h_one, coeff_exp]
  rw [← h_two, ← h_exp_two]
  exact coeff_two_mem_of_mem_substSubring (by simp) (by simp [isRegular_one])
    (C.integralSeriesRing_eq_substSubring ▸ C.expSubst_sub_rescale_mem_of_mem_quadInt ha) h_exp_one

/-- Let `d` be a prime congruent to `7` modulo `8` and `g = -log θ`. At every `p`-adic place,
the product of `√-d` with the quadratic coefficient `g''(0) / 2` is integral. -/
lemma sqrt_mul_coeff_two_negLogTheta_mem_valRingCp :
    ιₚ (.I * √d) * coeff 2 C.negLogTheta ∈ valRingCp p := by
  -- The difference of the numbers `a (ā - a) g''(0) / 2` at `a = β̄` and `a = β`, with `β` the
  -- generator of the integers of `K`, is `√-d g''(0) / 2`.
  set β : ℂ := quadGen d with hβ
  have h_diff : ιₚ (.I * √d) =
      ιₚ (conj β * (conj (conj β) - conj β)) - ιₚ (β * (conj β - β)) := by
    rw [← map_sub, Complex.conj_conj, hβ, conj_quadGen, quadGen]
    congr 1
    ring
  rw [h_diff, sub_mul]
  exact sub_mem
    (C.mul_coeff_two_negLogTheta_mem_valRingCp (conj_mem_quadInt quadGen_mem_quadInt))
    (C.mul_coeff_two_negLogTheta_mem_valRingCp quadGen_mem_quadInt)

/-- Let `d` be a prime that is 7 modulo 8 and `ιₚ : ℂ → ℂ_[p]` a `p`-adic place. Let `g = -log θ` be
the negative logarithm, with `g(0) = 0`, of the Taylor series at `0` of the theta function `θ` of
`C`, read in `ℂ_[p]`. Then, for `√-d = i √d`, the number `ιₚ(√-d) g''(0)` has norm at most `1` in
`ℂ_[p]`; here `g''(0)` is twice the second coefficient of `g`. -/
lemma norm_sqrt_mul_coeff_two_negLogTheta_le_one :
    ‖ιₚ (.I * √d) * (2 * coeff 2 C.negLogTheta)‖ ≤ 1 := by
  -- Multiply by `2`, which is integral.
  rw [mul_left_comm]
  exact mul_mem (ofNat_mem _ 2) C.sqrt_mul_coeff_two_negLogTheta_mem_valRingCp

end CMLattice

end New

end NegLogTheta

/-! ## The constant coefficient in one variable -/

section LogTheta

open PowerSeries

namespace New

variable {p : ℕ} [Fact p.Prime]

/-- The constant coefficient of a series in one variable, read as a multivariate series, is its
constant coefficient as a power series. -/
@[simp] lemma mvPowerSeries_constantCoeff_eq (g : ℂ_[p]⟦X⟧) :
    MvPowerSeries.constantCoeff g = constantCoeff g := rfl

end New

end LogTheta

/-!
## Integral expansions in several variables and the group law

Euler's addition formula gives `y(z₀ + z₁)` as a polynomial in `a₁`, `x(z_i)`, `y(z_i)` and the
inverse of the unit `1 - x(z₀) x(z₁)`.
-/

section EulerAdditionFormula

open MvPowerSeries Finset Fin

namespace New

section LinearForms
variable {R X : Type} [CommRing R] [Fintype X]

/-- The partial derivative of the linear series `linearSeries c` in the variable `x` is the
constant `C (c x)`. -/
lemma pderiv_linearSeries (c : X → R) (x : X) : pderiv x (linearSeries c) = C (c x) := by
  classical
  simp [linearSeries, pderiv_X, Pi.single_apply, smul_eq_C_mul]

/-- The chain rule for a series `g` at a linear form: the partial derivative of `g(c z)` in the
variable `z_x` is `c x` times `g'(c z)`. -/
lemma pderiv_subst_linearSeries (c : X → R) (g : PowerSeries R) (x : X) :
    pderiv x (g.subst (linearSeries c)) =
      c x • (PowerSeries.derivative g).subst (linearSeries c) := by
  rw [PowerSeries.subst_def, pderiv_subst (hasSubst_linearSeries c).const,
    Fintype.sum_unique, pderiv_linearSeries, smul_eq_C_mul, mul_comm]
  rfl

/-- Scaling the variables of `g(c z)` scales the coefficients of the linear form. -/
lemma rescale_subst_linearSeries_eq_mul (a c : X → R) (g : PowerSeries R) :
    rescale a (g.subst (linearSeries c)) = g.subst (linearSeries (a * c)) := by
  have h_linear : rescale a (linearSeries c) = linearSeries (a * c) := by
    simp only [linearSeries, ← rescaleAlgHom_apply, map_sum, map_smul, rescaleAlgHom_X,
      ← smul_eq_C_mul, smul_smul, Pi.mul_apply]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_comm (c x) (a x)]
  rw [MvPowerSeries.rescale_powerSeriesSubst g a (hasSubst_linearSeries c), h_linear]

end LinearForms

namespace CMLattice

variable {d : ℕ} (C : CMLattice d) {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {I X : Type} [Fintype I] [Fintype X] {μ : I → X → ℂ_[p]} {H : MvPowerSeries X ℂ_[p]}

/-- For a linear form `c z` (`linearSeries c`), the series `y(c z)` has constant term zero; here
`y(z)` is the Taylor series of `translatedY` at the origin, read in `ℂ_[p]` through `ιₚ`. -/
lemma constantCoeff_translatedY_subst_linearSeries (c : X → ℂ_[p]) :
    constantCoeff ((taylorVia ιₚ C.translatedY).subst (linearSeries c)) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_linearSeries c) _
    (by rw [constantCoeff_taylorVia, translatedY_zero, map_zero])

/-- The family of series `y(μ_i z)` can be substituted into a power series in the variables indexed
by `I`; here `y` is the Taylor series of `translatedY` at the origin, read in `ℂ_[p]` through
`ιₚ`, and `linearSeries (μ i)` is the linear form `μ_i z`. -/
lemma hasSubst_translatedY_subst (μ : I → X → ℂ_[p]) :
    HasSubst fun i : I ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i)) :=
  hasSubst_of_constantCoeff_zero fun i : I ↦
    C.constantCoeff_translatedY_subst_linearSeries (μ i)

/-- The ring `𝒪[[y(μ_i z)]]` of integral power series in the series `y(μ_i z)`, for a family of
linear forms `μ_i` and `y = translatedY`: the image of the series over `valRingCp p`, mapped into
`ℂ_[p]` by `seriesToCp`, under the substitution of the `y(μ_i z)`. -/
noncomputable def multiSeriesRing (μ : I → X → ℂ_[p]) : Subring (MvPowerSeries X ℂ_[p]) :=
  ((substAlgHom (a := (taylorVia ιₚ C.translatedY).subst ∘ linearSeries ∘ μ)
    (C.hasSubst_translatedY_subst μ)).toRingHom.comp (seriesToCp (p := p))).range

/-- A series lies in `𝒪[[y(μ_i z)]]` if and only if it is `G(y(μ_i z))` for a series `G` with
coefficients in `valRingCp p`, the ring of integers of `ℂ_[p]`; `seriesToCp` is the inclusion of
these series into those over `ℂ_[p]`. -/
lemma mem_multiSeriesRing_iff : H ∈ C.multiSeriesRing μ ↔ ∃ G : MvPowerSeries I (valRingCp p),
    (seriesToCp G).subst
      (fun i : I ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))) = H := by
  simp only [multiSeriesRing, RingHom.mem_range, RingHom.comp_apply, AlgHom.toRingHom_eq_ofClass,
    RingHom.coe_ofClass, coe_substAlgHom, Function.comp_def]

/-- Constant series `C c` with `‖c‖ ≤ 1` belong to `C.multiSeriesRing μ`. -/
lemma C_mem_multiSeriesRing {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) : MvPowerSeries.C c ∈ C.multiSeriesRing μ :=
  C.mem_multiSeriesRing_iff.2 ⟨MvPowerSeries.C ⟨c, hc⟩, by
    rw [map_C, subst_C, Subring.subtype_apply]⟩

lemma smul_mem_multiSeriesRing {c : ℂ_[p]} (hc : ‖c‖ ≤ 1) (hH : H ∈ C.multiSeriesRing μ) :
    c • H ∈ C.multiSeriesRing μ := by
  rw [smul_eq_C_mul]
  exact mul_mem (C.C_mem_multiSeriesRing hc) hH

/-- `C.multiSeriesRing μ` coincides with Tau Ceti's multivariate substitution subring. -/
private lemma multiSeriesRing_eq_substSubring (μ : I → X → ℂ_[p]) : C.multiSeriesRing μ =
    substSubring (valRingCp p) ((taylorVia ιₚ C.translatedY).subst ∘ linearSeries ∘ μ)
      (C.hasSubst_translatedY_subst μ) := (substSubring_def ..).symm

/-- The constant term of any element of `C.multiSeriesRing μ` has `p`-adic norm at most `1`. -/
lemma norm_constantCoeff_le_of_mem_multiSeriesRing (hH : H ∈ C.multiSeriesRing μ) :
    ‖constantCoeff H‖ ≤ 1 := by
  exact constantCoeff_mem_of_mem_substSubring
    (fun i ↦ C.constantCoeff_translatedY_subst_linearSeries (μ i))
    (C.multiSeriesRing_eq_substSubring μ ▸ hH)

/-- An element of `𝒪[[y(μ_i z)]]` whose constant term has norm one is a unit of that ring. -/
lemma exists_mul_eq_one_of_mem_multiSeriesRing (hH : H ∈ C.multiSeriesRing μ)
    (h_unit : ‖constantCoeff H‖ = 1) : ∃ K ∈ C.multiSeriesRing μ, H * K = 1 := by
  rw [C.multiSeriesRing_eq_substSubring μ] at hH ⊢
  exact exists_mul_eq_one_of_mem_substSubring
    (fun i ↦ C.constantCoeff_translatedY_subst_linearSeries (μ i)) hH
    (u := (isUnit_integer_iff_norm_eq_one (c := ⟨_, h_unit.le⟩).2 h_unit).unit) rfl

variable {C}

/-- An element `v` of `𝒪[[y]]` (the ring `integralSeriesRing` of the lattice), taken at the linear
form `μ_i z` (`linearSeries (μ i)`), lies in the ring `𝒪[[y(μ_j z)]]` of all the forms. -/
lemma subst_mem_multiSeriesRing (μ : I → X → ℂ_[p]) {v : PowerSeries ℂ_[p]}
    (hv : v ∈ C.integralSeriesRing) (i : I) :
    v.subst (linearSeries (μ i)) ∈ C.multiSeriesRing μ := by
  rw [C.multiSeriesRing_eq_substSubring μ]
  exact powerSeries_subst_mem_substSubring (C.integralSeriesRing_eq_substSubring ▸ hv)
    (hasSubst_linearSeries (μ i)) rfl

variable (C)

/-- The integral formal group law in the parameter `y = translatedY`, in two variables. -/
lemma exists_translatedY_add [PrimeSevenModEight d] :
    let y := taylorVia ιₚ C.translatedY
    ∃ G : MvPowerSeries (Fin 2) (valRingCp p),
      y.subst (MvPowerSeries.X (R := ℂ_[p]) (0 : Fin 2) + MvPowerSeries.X 1) =
        (seriesToCp G).subst (fun i ↦ y.subst (MvPowerSeries.X i)) := by
  obtain ⟨G, hG⟩ := (valRingCp p).subtype.exists_map_subst_eq_subst_add_of_cubic_series
    ⟨ιₚ C.a₁, C.norm_a₁_le_one⟩ (C.constantCoeff_taylorVia_translatedX (p := p))
    C.isSeriesGenerator_translatedY.constantCoeff_eq_zero (C.taylorVia_curve_eq ιₚ)
    (C.derivative_taylorVia_translatedY ιₚ)
  exact ⟨G, hG.symm.trans (congrArg (seriesToCp G).subst (by funext i; fin_cases i <;> rfl))⟩

/-- Let `d` be a prime that is 7 modulo 8 and `ιₚ : ℂ → ℂ_[p]` a `p`-adic place. Let `y(z)` be the
Taylor series at `0` of `translatedY`, `y(z) = ½(℘′(z + t) − a₁x(z))` with `x(z) = ℘(z + t) − ℘(t)`,
with coefficients mapped to `ℂ_[p]` by `ιₚ`. The group law is integral: `y(z₀ + z₁)` lies in
`𝒪[[y(z₀), y(z₁)]]`, the ring `multiSeriesRing` of integral power series in `y(z₀)` and `y(z₁)`;
here `linearSeries 1` is `z₀ + z₁` and the rows of the matrix are the forms `z₀` and `z₁`. This is
the integrality of the formal group law of a Weierstrass curve (Silverman, The Arithmetic of
Elliptic Curves, IV.1 and IV.2) for the cubic of `C`, proved by Euler's addition formula. -/
lemma translatedY_add_mem_multiSeriesRing [PrimeSevenModEight d] :
    (taylorVia ιₚ C.translatedY).subst (linearSeries 1) ∈ C.multiSeriesRing !![1, 0; 0, 1] := by
  obtain ⟨G, hG⟩ := C.exists_translatedY_add (p := p)
  have h_args (i : Fin 2) : linearSeries (!![1, 0; 0, 1] i : Fin 2 → ℂ_[p]) =
      MvPowerSeries.X i := by
    fin_cases i <;> simp [linearSeries, Fin.sum_univ_two]
  refine C.mem_multiSeriesRing_iff.2 ⟨G, ?_⟩
  simp only [h_args]
  simpa [linearSeries, Fin.sum_univ_two] using hG.symm

end CMLattice

end New

end EulerAdditionFormula
