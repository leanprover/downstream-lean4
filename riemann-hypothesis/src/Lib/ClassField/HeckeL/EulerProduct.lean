module

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.TendstoOfTendstoExp
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.PrimeDensity
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.BoundedCoefficients
public import Lib.ClassField.Places.Ideles
public import Mathlib.Topology.ExtendFrom

/-!
# Euler products over primes of a number field and densities at primes of degree one

This file treats Hecke characters of a number field `K`, given by their finite part `ψ`, a
character of the finite ideles `(𝔸f K)ˣ`, and Euler products with coefficients `a v`, `‖a v‖ ≤ 1`,
over the primes `v` of `K`, as functions of a real variable `s > 1`.

* `New.IsHeckeOfType`: `ψ` has open kernel and `ψ x * ∏ w, (Φ w x / ‖Φ w x‖) ^ n w = 1` on `Kˣ`;
  `New.heckeCoeff ψ S` is the value of `ψ` at the local idele of the chosen uniformiser for `v ∉ S`,
  and `0` for `v ∈ S`.
* `New.eulerProd`: the product `∏ (1 - a v * q ^ (-s))⁻¹`, defined as `exp` of a sum of logarithms;
  `New.hasProd_eulerProd` says that it is the limit of the partial products.
* `New.hasSum_eulerProd`: for a completely multiplicative function on ideals, of modulus at most
  `1`, the product equals the Dirichlet series.
* `New.HasPrimeDensity`: the Dirichlet mean of `a` over the primes of degree one. Densities are
  linear and monotone (`New.HasPrimeDensity.sum`, `New.HasPrimeDensity.re_le_re`).
* `New.hasPrimeDensity_of_tendsto`: the density is read off from the order of the pole or zero of
  the product at `1`.

The analytic properties of Euler products and prime densities are delegated to
`TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.BoundedCoefficients` and
`TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.PrimeDensity`.

Notions from other files:
* `New.locIdele v`: sends `x ∈ K_vˣ` to the finite idele with component `x` at `v` and `1`
  elsewhere; `New.uniformizer v` is a chosen uniformiser of the completion `K_v`.
* `Φ w` (class `New.PlaceEmbedding`): a chosen complex embedding of `K` inducing the infinite
  place `w`.

## Relation to the literature

Known; see `Lib.ClassField.HeckeL.ContinuationAtOne` for sources.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain.HeightOneSpectrum Filter Topology Complex Finset Ideal Module
  ContinuousAt Set
open scoped nonZeroDivisors

namespace New

variable {K : Type*} [Field K] [NumberField K]
  (ψ : (𝔸f K)ˣ →* ℂˣ) (n : InfinitePlace K → ℤ) (a b : FinPlace K → ℂ) {s : ℝ}

/-- The character `ψ` of the finite ideles is the finite part of a Hecke character of type `n`,
where `n` gives an integer exponent `n w` to each infinite place `w`: the kernel of `ψ` is open,
and `ψ x * ∏ w, (Φ w x / ‖Φ w x‖) ^ n w = 1` for `x ∈ Kˣ`, with `Φ w` the chosen complex embedding
inducing `w` and `x` read as a finite idele by the diagonal embedding. -/
def IsHeckeOfType [PlaceEmbedding K] : Prop :=
  ψ.ker.IsOpen ∧
  ∀ x : Kˣ, ψ (principalIdele x) * ∏ w : InfinitePlace K, (Φ w x.val / ‖Φ w x‖) ^ n w = 1

/-- `ψ` is unramified at the finite place `v`: it is `1` on the units of the completion `K_v` of
valuation `1`, read as finite ideles by `New.locIdele v`. -/
def CharUnramifiedAt (v : FinPlace K) : Prop :=
  ∀ u : (LocField v)ˣ, Valued.v u.val = 1 → ψ (locIdele v u) = 1

/-- The function on finite places sending `v ∉ S` to the value of `ψ` at the local idele of the
chosen uniformiser `uniformizer v` of `K_v`, and `v ∈ S` to `0`. -/
def heckeCoeff (S : Set (FinPlace K)) : FinPlace K → ℂ :=
  indicator Sᶜ fun v : FinPlace K ↦ (ψ (locIdele v (uniformizer v))).val

/-- The Euler product `∏ (1 - a v * q ^ (-s))⁻¹` over the primes `v` of `K`, with `q = v.q` the norm
of `v`, as a function of real `s`. It is written `exp (-∑' v, log (1 + -(a v * q ^ (-s))))`, in the
form `log (1 + w)` of Mathlib's bounds for the logarithm. The value at `s` is the limit of this
expression at `s` within `(1, ∞)`: for `‖a v‖ ≤ 1` and `s > 1` it is the expression itself
(`New.eulerProd_eq_exp`, `New.hasProd_eulerProd`), at `s = 1` it is the limit from the right if that
exists, and for `s < 1` it has no meaning. With `a = heckeCoeff ψ S` and `ψ` unramified at every
`v ∉ S` it is the Euler product of the Hecke `L`-function of `ψ` without the factors at `S`. -/
def eulerProd : ℝ → ℂ :=
  extendFrom (Set.Ioi 1) fun s : ℝ ↦
    exp (-∑' v : FinPlace K, Complex.log (1 + -(a v * v.q ^ (-s : ℂ))))

/-- The Dirichlet mean of `a` over the primes of degree one (those of prime norm `q`) is `l`, with
a bounded error: for `s > 1` near `1` the series `∑ a v * q ^ (-s)` over these primes converges,
and its sum is `l * log (1 / (s - 1)) + x s` with `x` bounded as `s → 1⁺`. -/
def HasPrimeDensity (l : ℂ) : Prop :=
  ∃ x : ℝ → ℂ,
    -- `∑ a v * q ^ (-s) = -l * log (s - 1) + O(1)` as `s → 1⁺`, over the `v` whose norm `q` is
    -- prime
    x =O[𝓝[>] 1] (1 : ℝ → ℝ) ∧
    ∀ᶠ s : ℝ in 𝓝[>] 1,
      HasSum (fun v : FinPlace K ↦ ite v.q.Prime (a v) 0 * v.q ^ (-s : ℂ))
        (x s - l * Real.log (s - 1))

variable {a b} {l l' : ℂ}

/-- Rewrite the local log factor in `New.eulerProd` to match `TauCeti.primeEulerProduct`. -/
private lemma neg_log_eulerFactor_eq (s : ℝ) (v : FinPlace K) :
    -Complex.log (1 + -(a v * v.q ^ (-s : ℂ))) =
      -Complex.log (1 - a v / (Ideal.absNorm v.asIdeal : ℂ) ^ (s : ℂ)) := by
  simp [FinPlace.q, sub_eq_add_neg, div_eq_mul_inv, cpow_neg]

/-- Rewrite the degree-one prime term in `New.HasPrimeDensity` to match
`TauCeti.degreeOnePrimeSum`. -/
private lemma degreeOneTerm_eq (s : ℝ) (v : FinPlace K) :
    ite v.q.Prime (a v) 0 * v.q ^ (-s : ℂ) =
      (TauCeti.higherDegreePrimes K)ᶜ.indicator a v / (Ideal.absNorm v.asIdeal : ℂ) ^ (s : ℂ) := by
  by_cases hp : v.q.Prime
  · have hmem : v ∈ (TauCeti.higherDegreePrimes K)ᶜ :=
      TauCeti.notMem_higherDegreePrimes_iff_prime_absNorm.mpr hp
    simp [hp, hmem, FinPlace.q, div_eq_mul_inv, cpow_neg]
  · have hmem : v ∉ (TauCeti.higherDegreePrimes K)ᶜ := fun h ↦
      hp (TauCeti.notMem_higherDegreePrimes_iff_prime_absNorm.mp h)
    simp [hp, hmem]

/-- `New.HasPrimeDensity` is equivalent to `TauCeti.HasPrimeDensity`. -/
private lemma hasPrimeDensity_iff_tauCeti :
    HasPrimeDensity a l ↔ TauCeti.HasPrimeDensity a l := by
  rw [HasPrimeDensity, TauCeti.hasPrimeDensity_iff]
  have hterm (s : ℝ) : (fun v : FinPlace K ↦ ite v.q.Prime (a v) 0 * v.q ^ (-s : ℂ)) =
      fun v ↦ (TauCeti.higherDegreePrimes K)ᶜ.indicator a v /
        (Ideal.absNorm v.asIdeal : ℂ) ^ (s : ℂ) :=
    funext (degreeOneTerm_eq s)
  constructor
  · rintro ⟨x, hx, hsum⟩
    refine ⟨hsum.mono fun s hs ↦ (hterm s ▸ hs).summable, hx.congr' ?_ .rfl⟩
    filter_upwards [hsum] with s hs
    have htsum : TauCeti.degreeOnePrimeSum a s = x s - l * Real.log (s - 1) := by
      rw [TauCeti.degreeOnePrimeSum_def, ← hterm s, hs.tsum_eq]
    rw [htsum, one_div, Real.log_inv]
    push_cast
    ring
  · rintro ⟨hsum, hO⟩
    refine ⟨fun s ↦ TauCeti.degreeOnePrimeSum a s - l * Real.log (1 / (s - 1)), hO, ?_⟩
    filter_upwards [hsum] with s hs
    rw [hterm s]
    convert hs.hasSum using 1
    rw [TauCeti.degreeOnePrimeSum_def, one_div, Real.log_inv]
    push_cast
    ring

/-- If `‖a v‖ ≤ 1` and `s > 1`, the series `∑ v, log (1 - a v * q ^ (-s))` converges, its sum is
continuous at `s`, and `New.eulerProd a s` is the exponential of minus this sum. -/
@[local simp]
lemma eulerProd_eq_exp (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) (hs : 1 < s) :
    let logFactor (s : ℝ) (v : FinPlace K) : ℂ := Complex.log (1 + -(a v * v.q ^ (-s : ℂ)))
    eulerProd a s = exp (-∑' v : FinPlace K, logFactor s v) ∧
    Summable (logFactor s) ∧
    ContinuousAt (fun t : ℝ ↦ -∑' v : FinPlace K, logFactor t v) s := by
  intro logFactor
  have htsum (t : ℝ) : -∑' v : FinPlace K, logFactor t v =
      ∑' v : FinPlace K, -Complex.log (1 - a v / (Ideal.absNorm v.asIdeal : ℂ) ^ (t : ℂ)) := by
    rw [← tsum_neg]
    exact tsum_congr (neg_log_eulerFactor_eq t)
  have h_cont : ContinuousAt (fun t : ℝ ↦ -∑' v : FinPlace K, logFactor t v) s := by
    simp_rw [htsum]
    exact (TauCeti.continuousOn_tsum_neg_log_one_sub_div_absNorm_cpow ha).continuousAt
      (Ioi_mem_nhds hs)
  have h_sum : Summable (logFactor s) := by
    have h := (TauCeti.summable_neg_log_one_sub_div_absNorm_cpow (s := (s : ℂ)) ha
      (by simpa using hs)).neg
    exact h.congr fun v ↦ by
      simpa [logFactor] using congrArg Neg.neg (neg_log_eulerFactor_eq s v).symm
  exact ⟨extendFrom_eq (subset_closure hs) h_cont.cexp.continuousWithinAt.tendsto, h_sum, h_cont⟩

/-- For `‖a v‖ ≤ 1` and real `s > 1`, `New.eulerProd a s` agrees with
`TauCeti.primeEulerProduct a s`. -/
private lemma eulerProd_eq_primeEulerProduct (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) (hs : 1 < s) :
    eulerProd a s = TauCeti.primeEulerProduct a s := by
  rw [(eulerProd_eq_exp ha hs).1, TauCeti.primeEulerProduct_eq_exp ha (by simpa using hs),
    ← tsum_neg]
  exact congrArg exp (tsum_congr (neg_log_eulerFactor_eq s))

/-- For `‖a v‖ ≤ 1` and real `s > 1`, `New.eulerProd a s` is the exponential of minus the sum of
the logarithms of the Euler factors `1 - a v * q ^ (-s)`. -/
lemma eulerProd_eq_exp_neg_tsum_log_of_norm_le_one (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) (hs : 1 < s) :
    eulerProd a s = exp (-∑' v : FinPlace K, Complex.log (1 + -(a v * v.q ^ (-s : ℂ)))) :=
  (eulerProd_eq_exp ha hs).1

/-- If `‖a v‖ ≤ 1` for all primes `v` of `K` and `s > 1` is real, the Euler product
`∏ v, (1 - a v * q ^ (-s))⁻¹` converges unconditionally to `New.eulerProd a s`. -/
lemma hasProd_eulerProd (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) (hs : 1 < s) :
    HasProd (fun v : FinPlace K ↦ (1 - a v * v.q ^ (-s : ℂ))⁻¹) (eulerProd a s) := by
  rw [eulerProd_eq_primeEulerProduct ha hs]
  convert TauCeti.hasProd_primeEulerProduct (s := (s : ℂ)) ha (by simpa using hs) using 1
  ext v
  simp [FinPlace.q, div_eq_mul_inv, cpow_neg]

/-- For `‖a v‖ ≤ 1`, a finite set `Q` of primes and `P s = ∏ w ∈ Q, (1 - a w * q_w ^ (-s))`: `P` is
analytic at the real point `1`, `P 1 ≠ 0`, and for real `s > 1` setting the coefficients at `Q` to
zero multiplies the Euler product by `P s`. -/
lemma eulerProd_erase (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) (Q : Finset (FinPlace K)) :
    let P (s : ℂ) : ℂ := ∏ w ∈ Q, (1 - a w * w.q ^ (-s))
    AnalyticAt ℝ (P ∘ ofReal) 1 ∧
    P 1 ≠ 0 ∧
    ∀ s > (1 : ℝ), eulerProd (indicator Qᶜ a) s = eulerProd a s * P s := by
  intro P
  have h_factor_ne {t : ℝ} (ht : 1 ≤ t) (w : FinPlace K) : 1 - a w * w.q ^ (-t : ℂ) ≠ 0 := by
    simpa [FinPlace.q, div_eq_mul_inv, cpow_neg] using slitPlane_ne_zero
      (TauCeti.one_sub_div_absNorm_cpow_mem_slitPlane ((ha w).trans_eq (Real.rpow_zero _).symm)
        (by simpa using ht))
  have hP_analytic : AnalyticAt ℂ P 1 := by
    fun_prop (disch := simp [IsDedekindDomain.HeightOneSpectrum.ne_bot])
  have hP_one : P 1 ≠ 0 := prod_ne_zero_iff.mpr fun w _ ↦ by simpa using h_factor_ne le_rfl w
  refine ⟨(hP_analytic.restrictScalars (𝕜' := ℂ)).comp_of_eq (ofRealCLM.analyticAt 1) (by simp),
    hP_one, fun s hs ↦ ?_⟩
  have ha' (v : FinPlace K) : ‖(Q : Set (FinPlace K))ᶜ.indicator a v‖ ≤ 1 :=
    (norm_indicator_le_norm_self a v).trans (ha v)
  rw [eulerProd_eq_primeEulerProduct ha' hs, eulerProd_eq_primeEulerProduct ha hs,
    ← TauCeti.primeEulerProduct_indicator_compl_mul_prod ha (by simpa using hs) Q, mul_assoc]
  have hmul : (∏ w ∈ Q, (1 - a w / (Ideal.absNorm w.asIdeal : ℂ) ^ (s : ℂ))⁻¹) * P s = 1 := by
    simp only [P, FinPlace.q, div_eq_mul_inv, cpow_neg, ← prod_mul_distrib]
    exact prod_eq_one fun w _ ↦ inv_mul_cancel₀
      (by simpa [FinPlace.q, cpow_neg] using h_factor_ne hs.le w)
  rw [hmul, mul_one]

/-- If `‖a v‖ ≤ 1` for all `v` and `(s - 1) ^ l * eulerProd a s` tends to some `c ≠ 0` as real
`s ↓ 1`, with `l` a complex number, then `a` has density `l` over the primes of degree one. This
means `HasPrimeDensity a l`: the sum of `a v * q_v ^ (-s)` over the primes `v` of prime norm `q_v`
equals `l * log (1 / (s - 1))` plus a term bounded as `s ↓ 1`. (A pole of order `m` is the case
`l = m`, a zero of order `m` the case `l = -m`.) -/
lemma hasPrimeDensity_of_tendsto (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) {l : ℂ} {c : ℂ} (hc : c ≠ 0)
    (h_lim : Tendsto (fun s : ℝ ↦ (s - 1) ^ l * eulerProd a s) (𝓝[>] 1) (𝓝 c)) :
    HasPrimeDensity a l := by
  rw [hasPrimeDensity_iff_tauCeti, TauCeti.hasPrimeDensity_iff]
  let F (s : ℝ) : ℂ := ∑' v : FinPlace K,
    -Complex.log (1 - a v / (Ideal.absNorm v.asIdeal : ℂ) ^ (s : ℂ))
  let G (s : ℝ) : ℂ := (Real.log (s - 1) : ℂ) * l + F s
  have hG_cont : ContinuousOn G (Ioi 1) :=
    ContinuousOn.add (by fun_prop (disch := grind))
      (TauCeti.continuousOn_tsum_neg_log_one_sub_div_absNorm_cpow ha)
  have h_exp : ∀ᶠ s : ℝ in 𝓝[>] 1, (s - 1) ^ l * eulerProd a s = exp (G s) := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    have h_ne : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (mod_cast hs.ne')
    rw [eulerProd_eq_primeEulerProduct ha hs,
      TauCeti.primeEulerProduct_eq_exp ha (by simpa using hs),
      cpow_def_of_ne_zero h_ne, ← exp_add]
    simp [G, F, ofReal_log (sub_nonneg.mpr hs.le)]
  obtain ⟨C, hC⟩ := Complex.exists_tendsto_of_tendsto_exp hG_cont hc (h_lim.congr' h_exp)
  refine ⟨TauCeti.eventually_summable_indicator_div_absNorm_cpow ha, ?_⟩
  have hE : (fun s : ℝ ↦ F s - TauCeti.degreeOnePrimeSum a s) =O[𝓝[>] 1] fun _ ↦ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (5 * finrank ℚ K) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    rw [norm_one, mul_one]
    exact TauCeti.norm_tsum_neg_log_sub_degreeOnePrimeSum_le ha (by simpa using hs)
  refine ((hC.isBigO_one ℝ).sub hE).congr' (.of_forall fun s ↦ ?_) .rfl
  simp only [G, one_div, Real.log_inv]
  push_cast
  ring

open Real

/-- If `‖a v‖ ≤ 1` for all `v` and `s ≥ σ ≥ 2` are real, the Euler product with coefficients `a` is
nonzero at `s`, and the logarithm of its modulus has absolute value at most
`2 * [K : ℚ] * 2 ^ (2 - σ)`. -/
lemma eulerProd_ne_zero_and_abs_log_norm_le (ha : ∀ v : FinPlace K, ‖a v‖ ≤ 1) {σ : ℝ} (hσ : 2 ≤ σ)
    (hs : σ ≤ s) :
    eulerProd a s ≠ 0 ∧ |Real.log ‖eulerProd a s‖| ≤ 2 * finrank ℚ K * 2 ^ (2 - σ) := by
  have hs_one : 1 < s := by linarith
  rw [eulerProd_eq_primeEulerProduct ha hs_one]
  refine ⟨TauCeti.primeEulerProduct_ne_zero ha (by simpa using hs_one), ?_⟩
  have hsum2 := TauCeti.summable_absNorm_rpow_primes_of_one_lt (K := K) one_lt_two
  have hterm (v : FinPlace K) :
      ‖-Complex.log (1 - a v / (Ideal.absNorm v.asIdeal : ℂ) ^ (s : ℂ))‖ ≤
        2 * 2 ^ (2 - σ) * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
    have hq : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := mod_cast v.one_lt_q
    calc _ ≤ 3 / 2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) :=
          TauCeti.norm_neg_log_one_sub_div_absNorm_cpow_le ((ha v).trans_eq (Real.rpow_zero _).symm)
            (by simpa using hs_one.le) (by simpa using hs)
      _ ≤ 2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) := by gcongr; norm_num
      _ = 2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (2 - σ) *
            (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add (by positivity)]
          congr 2; ring
      _ ≤ 2 * 2 ^ (2 - σ) * (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos two_pos hq (sub_nonpos.mpr hσ)) zero_le_two)
            (by positivity)
  have hbound := tsum_of_norm_bounded (hsum2.mul_left (2 * 2 ^ (2 - σ))).hasSum hterm
  rw [tsum_mul_left] at hbound
  rw [TauCeti.primeEulerProduct_eq_exp ha (by simpa using hs_one), norm_exp, Real.log_exp]
  calc |(∑' v : FinPlace K,
          -Complex.log (1 - a v / (Ideal.absNorm v.asIdeal : ℂ) ^ (s : ℂ))).re|
      ≤ ‖∑' v : FinPlace K,
          -Complex.log (1 - a v / (Ideal.absNorm v.asIdeal : ℂ) ^ (s : ℂ))‖ := abs_re_le_norm _
    _ ≤ 2 * 2 ^ (2 - σ) * finrank ℚ K := hbound.trans
        (mul_le_mul_of_nonneg_left TauCeti.tsum_absNorm_rpow_neg_two_le (by positivity))
    _ = 2 * finrank ℚ K * 2 ^ (2 - σ) := by ring

/-- Euler product: for `χ` multiplicative on the ideals of `𝓞 K` with `‖χ I‖ ≤ 1` and real `s > 1`,
the series `∑ I, χ I * N(I) ^ (-s)` converges to the Euler product with coefficients `χ v`.

This generalizes [Milne, *Class Field Theory* (Chapter VI, Proposition 2.7)][milne-cft2020]. -/
lemma hasSum_eulerProd (χ : Ideal (𝓞 K) →* ℂ) (hχ : ∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) (hs : 1 < s) :
    HasSum (fun I : Ideal (𝓞 K) ↦ χ I * I.absNorm ^ (-s : ℂ))
      (eulerProd (fun v : FinPlace K ↦ χ v.asIdeal) s) := by
  classical
  let χ₀ : Ideal (𝓞 K) →*₀ ℂ :=
    { toFun I := if I = ⊥ then 0 else χ I
      map_zero' := by simp
      map_one' := by
        rw [ite_eq_right fun h ↦ by simp [one_eq_top] at h, map_one]
      map_mul' I J := by
        by_cases hI : I = ⊥ <;> by_cases hJ : J = ⊥ <;> simp [hI, hJ] }
  have hχ₀ (I : Ideal (𝓞 K)) : ‖χ₀ I‖ ≤ 1 := by
    by_cases hI : I = ⊥
    · simp [χ₀, hI]
    · simpa [χ₀, hI] using hχ I
  have hsum := TauCeti.hasSum_primeEulerProduct (s := (s : ℂ)) χ₀ hχ₀ (by simpa using hs)
  rw [eulerProd_eq_primeEulerProduct (fun v ↦ hχ v.asIdeal) hs]
  have hcoeff : (fun v : FinPlace K ↦ χ₀ v.asIdeal) = fun v ↦ χ v.asIdeal :=
    funext fun v ↦ by simp [χ₀, v.ne_bot]
  rw [hcoeff] at hsum
  refine (hasSum_subtype_iff_of_support_subset (s := (nonZeroDivisors (Ideal (𝓞 K)) : Set _))
    fun I hI ↦ ?_).mp (hsum.congr_fun fun I ↦ ?_)
  · by_contra hbot
    have hIbot : I = ⊥ := by
      by_contra hne
      exact hbot (mem_nonZeroDivisors_of_ne_zero hne)
    have hne : (-s : ℂ) ≠ 0 := by
      have : s ≠ 0 := (zero_lt_one.trans hs).ne'
      exact neg_ne_zero.mpr (ofReal_ne_zero.mpr this)
    simp [hIbot, zero_cpow hne] at hI
  · have hne : (I : Ideal (𝓞 K)) ≠ ⊥ := nonZeroDivisors.ne_zero I.property
    simp [χ₀, hne, div_eq_mul_inv, cpow_neg]

/-- Densities are linear: if each `a i` has density `l i` over the primes of degree one, then
`∑ i, w i * a i` has density `∑ i, w i * l i`. -/
lemma HasPrimeDensity.sum {ι : Type*} [Fintype ι] {a : ι → FinPlace K → ℂ} (w : ι → ℂ) {l : ι → ℂ}
    (h : ∀ i : ι, HasPrimeDensity (a i) (l i)) :
    HasPrimeDensity (fun v : FinPlace K ↦ ∑ i : ι, w i * a i v) (∑ i : ι, w i * l i) := by
  rw [hasPrimeDensity_iff_tauCeti]
  convert TauCeti.HasPrimeDensity.sum Finset.univ
    (a := fun i v ↦ w i * a i v) (l := fun i ↦ w i * l i)
    fun i _ ↦ ((hasPrimeDensity_iff_tauCeti.mp (h i)).const_mul (w i)) using 1
  ext v
  simp

/-- Suppose `a` has density `l` and `b` has density `l'` in the Dirichlet sense of
`HasPrimeDensity`: over the primes `v` of degree one (prime norm `q_v`),
`∑ a v * q_v ^ (-s) = l * log (1 / (s - 1)) + O(1)` as `s ↓ 1`, and likewise for `b` and `l'`.
Suppose also that `Re (a v) ≤ Re (b v)` for all but finitely many primes `v` of degree one. Then
`Re l ≤ Re l'`. -/
lemma HasPrimeDensity.re_le_re (ha : HasPrimeDensity a l) (hb : HasPrimeDensity b l')
    (h_le : ∀ᶠ v : FinPlace K in cofinite, v.q.Prime → (a v).re ≤ (b v).re) :
    l.re ≤ l'.re :=
  (hasPrimeDensity_iff_tauCeti.mp ha).re_le_re (hasPrimeDensity_iff_tauCeti.mp hb) h_le

/-- For `c ∈ ℂ` the constant family `v ↦ c` has density `c` over the primes of degree one of `K`, in
the sense of `New.HasPrimeDensity`. -/
lemma hasPrimeDensity_const (c : ℂ) : HasPrimeDensity (fun _ : FinPlace K ↦ c) c :=
  hasPrimeDensity_iff_tauCeti.mpr (TauCeti.hasPrimeDensity_const c)

/-- A number field `K` has infinitely many primes of degree one, that is, finite places `w` whose
absolute norm `w.q` is a prime number. -/
lemma frequently_prime_q : ∃ᶠ w : FinPlace K in cofinite, w.q.Prime := by
  simpa [Filter.Frequently, Filter.eventually_cofinite] using
    TauCeti.infinite_setOf_prime_absNorm (K := K)

/-- Let `L/K` be an extension of number fields and `c ∈ ℂ`. Consider the family that sends `v` to
`c` times the number of places `w` of `L` above `v` whose residue field has the same cardinality
`q_w = q_v`, that is, those of relative residue degree one. This family has density `c` over the
primes of degree one of `K`: the sum of its values times `q_v ^ (-s)` over the `v` of prime norm is
`c * log (1 / (s - 1))` plus a term bounded as `s ↓ 1`. -/
lemma hasPrimeDensity_card_degree_one (L : Type*) [Field L] [NumberField L] [Algebra K L] (c : ℂ) :
    HasPrimeDensity (fun v : FinPlace K ↦ c * {w : FinPlace L | w.below K = v ∧ w.q = v.q}.ncard)
      c := by
  rw [hasPrimeDensity_iff_tauCeti]
  convert TauCeti.hasPrimeDensity_mul_ncard_setOf_under_eq_and_absNorm_eq (K := K) L c using 1
  ext v
  have hbelow (w : FinPlace L) : w.below K = w.under (𝓞 K) :=
    IsDedekindDomain.HeightOneSpectrum.ext rfl
  simp [hbelow, FinPlace.q]

end New

end
