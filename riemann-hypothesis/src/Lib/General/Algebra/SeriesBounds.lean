module

import TauCeti.RingTheory.PowerSeries.Exp.Padic.Integrality
import TauCeti.RingTheory.PowerSeries.Log.Basic
public import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.Valuation.ValuationSubring
import TauCeti.RingTheory.PowerSeries.GaussNorm.Substitution
public import Lib.CM.FormalGroup.IntegralParameter
import TauCeti.RingTheory.MvPolynomial.Evaluation.SimultaneousMaximum
import TauCeti.RingTheory.Valuation.AbsoluteValue

/-!
# Integrality of exponentials, logarithms and roots of power series

The file first shows that, over an algebraically closed valued field, there is an integral point at
which finitely many given polynomials are at least as large as all their coefficients. It then
bounds the coefficients of power series built by exponentials, logarithms and roots over `ℂ_[p]`.
There `v` denotes the additive valuation with `v(p) = 1`, so that `‖c‖ = p ^ (-v(c))`, and `v(g)`
for a series `g` is the infimum of the valuations of its coefficients. `expSubst g` is `exp ℂ_[p]`
substituted at `g`, written `exp g`, and `logOf f` is `log ℂ_[p]`, the series of `log (1 + X)`,
substituted at `f - 1`, written `log f`. For `g(0) = 0` it proves that `exp g` is integral when
`v(g) ≥ 1 / (p - 1)`, gives a divisibility criterion for `exp g - 1`, and shows that `exp g` lies in
a ring `𝒪[[T]]` if its `m`-th power does, for `m` prime to `p`.

The imported notions used in the statements are these.

* `seriesToCp` is the inclusion of the series with integral coefficients into all series over
  `ℂ_[p]`. Its range consists of the series whose coefficients have norm at most `1`.
* `IsSeriesGenerator B T` says that `T = X + ⋯` and that `B` is the ring of all integral series in
  `T`, written `B = 𝒪[[T]]`.

## Main definitions and results

* `New.exists_val_coeff_le_val_eval`: at one integral point, finitely many polynomials are at least
  as large as all their coefficients.
* `New.norm_coeff_expSubst_le_one`: `exp g` is integral if `g(0) = 0` and `v(g) ≥ 1 / (p - 1)`,
  degree by degree.
* `New.norm_coeff_expSubst_sub_one_le`, `New.IsSeriesGenerator.mem_of_expSubst_smul_eq`: for
  `v(c) ≥ 1 / (p - 1)` and `g(0) = 0`, the number `c` divides `exp g - 1` if it divides `g`, and,
  for `c ≠ 0` and in a ring `𝒪[[T]]`, `c` divides `g` if it divides `exp g - 1`.
* `New.IsSeriesGenerator.expSubst_mem_of_pow_mem`: if `g(0) = 0` and `(exp g) ^ m ∈ 𝒪[[T]]` with `m`
  prime to `p`, then `exp g ∈ 𝒪[[T]]`.

## Relation to the literature

Known result: the Gauss norm equals the supremum norm on the unit polydisc over an algebraically
closed valued field. Source: Bosch, Güntzer and Remmert, *Non-Archimedean Analysis*.

Known result: the integrality of the `p`-adic exponential and logarithm on series of large enough
valuation, and of the binomial series with exponent in `ℤ_p`.
-/

@[expose] public section

/-!
## A general integral point

An `ℝ≥0`-valued valuation gives an ultrametric norm on the coefficient field. Apply simultaneous
attainment of the polynomial Gauss norms for this norm.
-/

section IntegralityPrinciple

open Finset MvPolynomial

/-- Over an algebraically closed valued field there is an integral point at which each of finitely
many polynomials takes a value at least as large as all its coefficients. -/
lemma New.exists_val_coeff_le_val_eval {K σ : Type*} {n : ℕ} [Field K] [IsAlgClosed K]
    (v : Valuation K NNReal) (f : Fin n → MvPolynomial σ K) :
    ∃ y : σ → v.valuationSubring,
      ∀ (i : Fin n) (m : σ →₀ ℕ),
        v ((f i).coeff m) ≤ v (eval (algebraMap v.valuationSubring K ∘ y) (f i)) := by
  let _ : NormedField K := (v.toAbsoluteValue NNReal.toRealHom.toMonoidWithZeroHom
    (fun _ _ h ↦ h) (fun _ ↦ NNReal.coe_eq_zero) (fun _ ↦ map_eq_zero v)).toNormedField
  have hnorm (x : K) : ‖x‖ = (v x : ℝ) := v.toAbsoluteValue_apply ..
  let _ : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    fun x y ↦ by simpa only [hnorm, ← NNReal.coe_max, NNReal.coe_le_coe] using v.map_add x y
  obtain ⟨x, hx, h⟩ := univ.exists_forall_norm_coeff_le_norm_eval f
  have h_int (j : σ) : v (x j) ≤ 1 := by exact_mod_cast (hnorm _ ▸ hx j)
  refine ⟨fun j ↦ ⟨x j, h_int j⟩, fun i m ↦ ?_⟩
  change v ((f i).coeff m) ≤ v (eval x (f i))
  simpa only [hnorm, NNReal.coe_le_coe] using h i (mem_univ i) m

end IntegralityPrinciple

/-!
## Bounds for exponentials, logarithms and roots

The bounds come from Legendre's formula for `v(j!)` and from the binomial series over `ℤ_p`.
-/

section SeriesBounds

open PowerSeries

namespace New
variable {p : ℕ} [Fact p.Prime]

/-- If `g(0) = 0`, then `s g(X) - g(δ X)` has constant term `0`. -/
lemma constantCoeff_smul_sub_rescale {g : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0)
    (s δ : ℂ_[p]) : constantCoeff (s • g - rescale δ g) = 0 := by
  simp [constantCoeff_rescale, hg_zero]

/-- The logarithmic derivative: `f (log f)' = f'` if `f(0) = 1`. -/
lemma mul_derivative_logOf {f : ℂ_[p]⟦X⟧} (hf : constantCoeff f = 1) :
    f * d⁄dX (logOf f) = d⁄dX f := by
  rw [← PowerSeries.logDeriv_def, mul_comm, PowerSeries.logDeriv_mul f hf]

/-- Let `g(0) = 0`. If the coefficients of `g` in degrees `≤ l` have norm at most
`p ^ (-1 / (p - 1))`, that is, valuation at least `1 / (p - 1)`, then `exp g`, written `expSubst g`,
is integral in these degrees.

A consequence of the upper bound `v(j!) ≤ j / (p - 1)` given by Legendre's formula, applied to the
terms `g ^ j / j!` of the exponential series: the case of radius `1` of Tau Ceti's weighted bound.
-/
lemma norm_coeff_expSubst_le_one {σ : Type} {g : MvPowerSeries σ ℂ_[p]}
    (hg_zero : g.constantCoeff = 0) {l : ℕ}
    (hg : ∀ m : σ →₀ ℕ, m.degree ≤ l → ‖g.coeff m‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {m : σ →₀ ℕ} (hm : m.degree ≤ l) : ‖(expSubst g).coeff m‖ ≤ 1 := by
  simpa using PowerSeries.norm_coeff_subst_exp_mul_prod_le_one (p := p) (c := fun _ ↦ 1)
    (fun _ ↦ zero_le_one) hg_zero
    (fun k hk ↦ by simpa using hg k ((Finsupp.degree_mono hk).trans hm))

/-- A triangular system: let `x = X ^ 2 + ⋯` be integral below the degree `l` and `R` a polynomial.
If the coefficients of `R(x)` below the degree `l` have norm at most `s`, then so do the
coefficients `R_i` of `R` with `2 i < l`. -/
lemma norm_coeff_le_of_aeval {x : ℂ_[p]⟦X⟧} {l : ℕ} {s : ℝ} (h_dvd : X ^ 2 ∣ x)
    (h_two : coeff 2 x = 1) (hx : ∀ n < l, ‖coeff n x‖ ≤ 1) {R : Polynomial ℂ_[p]}
    (hR : ∀ n < l, ‖coeff n (R.aeval x)‖ ≤ s) {i : ℕ} (hi : 2 * i < l) : ‖R.coeff i‖ ≤ s := by
  have hx_ord : (2 : ℕ∞) ≤ x.order := nat_le_order x 2 (X_pow_dvd_iff.mp h_dvd)
  have hsub : HasSubst x :=
    .of_constantCoeff_zero' (one_le_order_iff_constCoeff_eq_zero.mp (one_le_two.trans hx_ord))
  rw [← Polynomial.coeff_coe R i]
  refine norm_coeff_le_of_norm_coeff_subst_le two_pos hx_ord (by rw [h_two, norm_one])
    (fun k hk ↦ hx k (hk.trans_lt hi)) fun k hk ↦ ?_
  rw [subst_coe hsub]
  exact hR k (hk.trans_lt hi)

/-- Let `v(c) ≥ 1 / (p - 1)`, that is, `‖c‖ ≤ p ^ (-1 / (p - 1))`, and `g(0) = 0`. If `c` divides
the coefficients of `g` below the degree `l`, that is, they have norm at most `‖c‖`, then it also
divides those of `exp g - 1`, where `exp g` is `expSubst g`. -/
lemma norm_coeff_expSubst_sub_one_le {c : ℂ_[p]} (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ))
    {g : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0) {l : ℕ} (hg : ∀ n < l, ‖coeff n g‖ ≤ ‖c‖)
    {n : ℕ} (hn : n < l) : ‖coeff n (expSubst g - 1)‖ ≤ ‖c‖ :=
  PowerSeries.norm_coeff_subst_exp_sub_one_le (p := p) hg_zero (by simpa [one_div] using hc)
    hg n hn

namespace IsSeriesGenerator

/-- Let `B = 𝒪[[T]]` (`IsSeriesGenerator B T`), `c ≠ 0`, `v(c) ≥ 1 / (p - 1)`, that is,
`‖c‖ ≤ p ^ (-1 / (p - 1))`, and `g(0) = 0`. If `exp (c g) = 1 + c H` with `H ∈ B`, where `exp` is
`expSubst`, then `g ∈ B`. -/
lemma mem_of_expSubst_smul_eq {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧}
    (hB : IsSeriesGenerator B T) {c : ℂ_[p]} (hc_ne : c ≠ 0)
    (hc : ‖c‖ ≤ p ^ (-(1 / (p - 1)) : ℝ)) {g H : ℂ_[p]⟦X⟧} (hg_zero : constantCoeff g = 0)
    (hH : H ∈ B) (h_exp : expSubst (c • g) = 1 + c • H) : g ∈ B := by
  obtain ⟨H₀, rfl⟩ := (hB.mem_iff H).1 hH
  obtain ⟨G₀, hG₀, rfl⟩ := PowerSeries.exists_eq_subst_of_subst_exp_smul_eq (p := p) hc_ne
    (by simpa [one_div] using hc) hB.constantCoeff_eq_zero hg_zero
    (mem_range_seriesToCp.1 ⟨H₀, rfl⟩) h_exp
  obtain ⟨G₁, rfl⟩ := mem_range_seriesToCp.2 hG₀
  exact (hB.mem_iff _).2 ⟨G₁, rfl⟩

/-- Let `B = 𝒪[[T]]` (`IsSeriesGenerator B T`: `T = X + ⋯` and `B` is the ring of all integral
series in `T`), `m` prime to `p` and `g(0) = 0`. If `(exp g) ^ m ∈ B`, where `exp g` is
`expSubst g`, then `exp g ∈ B`. -/
lemma expSubst_mem_of_pow_mem {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧}
    (hB : IsSeriesGenerator B T) {m : ℕ} (hm : p.Coprime m) {g : ℂ_[p]⟦X⟧}
    (hg_zero : constantCoeff g = 0) (h_pow : expSubst g ^ m ∈ B) : expSubst g ∈ B := by
  obtain ⟨F, hF⟩ := (hB.mem_iff _).1 h_pow
  obtain ⟨f₀, hf₀, hf₀_eq⟩ :=
    PowerSeries.exists_subst_exp_eq_subst_of_pow_eq_subst (p := p) hB.constantCoeff_eq_zero
      hg_zero ((Nat.Prime.coprime_iff_not_dvd Fact.out).1 hm)
      (mem_range_seriesToCp.1 ⟨F, rfl⟩) hF
  obtain ⟨f₁, rfl⟩ := mem_range_seriesToCp.2 hf₀
  exact (hB.mem_iff _).2 ⟨f₁, hf₀_eq⟩

end IsSeriesGenerator

end New

end SeriesBounds
