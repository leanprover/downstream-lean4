module

import Mathlib.Data.Rat.Cast.OfScientific
import TauCeti.Algebra.BigOperators.Finset.Filter
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Bounds
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetSize
public import New.Reduction.Data.AdmissibleData
import New.Reduction.Data.LevelAndTwists
import New.Reduction.Data.Sizes

/-!
# Prime sums: main amount, expected value and total remainder

For admissible data `D` this file defines the main amount (`D.mainAmount`), the expected value
`s_main` (`D.mainPrimeSum`) and the total remainder `rem` (`D.totalRemainder`). It expresses the
total remainder through the remainders `R_q` of prime sums (`totalRemainder_eq`) and bounds `s_fin`,
`s_∞`, the direction amount and the main amount (`primeSum_mem_Icc_logX₁`,
`directionAmount_mem_Icc`, `le_mainAmount`). The modulus `q₀` is `P.q₀`.

The residue-class restriction arises from the weights of the places. Start with the cutoff
`x₁` at every place; replace it by `x` at the places sent into `Φ_b`. This replacement occurs
exactly `#Φ_b` times for `n ≡ 1 mod q₀` and never otherwise (`card_filter_mem_bPlaces`).
After summing over `n`, the logarithmic terms coincide with `#Φ_a * mainPrimeSum`, leaving
`totalRemainder_eq`, the identity used in `OneSidedBound`.

Notions from other files:
* `lambdaKResidueClass d q n` is `Λ_K(n) = Λ(n) (1 - chiK d n)` if `n ≡ 1` modulo `q`, and `0`
  otherwise; `Λ` is the von Mangoldt function and `chiK d` is the Legendre symbol `(·/d)`.
* `primeRemainder d q z` is `R_q(z) = ∑_{n ≤ z} λ(n) (1 / n - 1 / z) - log z / φ(q) - c_q` with
  `λ = lambdaKResidueClass d q` and `c_q = (logDerivMean d q 1).re`. The function `logDerivMean d q`
  is `(∑_ψ (L'/L(ψ.legendreTwist d) - L'/L(ψ)) - 1) / φ(q)`, summed over the Dirichlet characters
  `ψ` modulo `q`, where `L = entireL` is the `L`-function made entire.
* `D.Φ` is the group of the `D.f` infinite places; `D.aPlaces` (`Φ_a`, the `a`-places) are those
  `≡ 1` modulo `q₀`, and `D.bPlaces` (`Φ_b`, the `b`-places) is a set of places `≡ -1` modulo `q₀`.
  The class of a place modulo `q₀` is its image under `P.placeClass`, and `-n τ` stands for
  `D.placeOfInt (-n) * τ`. The weight `κ = D.weight` is `b = a / x` on `Φ_b` and `a / x₁` elsewhere.
* `D.primeSum y τ` is `s_fin(y, τ) = ∑_{n ≤ a} Λ_K(n) (y / n - κ(-n τ))₊`.
* `D.jetSize j` is `s_∞(j) = log j! + j log (M / Ω)` with `M = D.M` and `Ω = P.bigOmega D.towerExp`,
  and the direction amount `D.directionAmount` is `∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`.
-/

@[expose] public section

noncomputable section

open Real Finset

open TauCeti.OneSidedBound (towerDeg)

namespace New

variable {d : ℕ} [Fact d.Prime] {q : ℕ}

/-- The function `lambdaKResidueClass d q` is the restriction of `Λ_K = lambdaKResidueClass d 1` to
the integers `n ≡ 1` modulo `q`. -/
lemma lambdaKResidueClass_eq_ite (n : ℕ) :
    lambdaKResidueClass d q n = if (n : ZMod q) = 1 then lambdaKResidueClass d 1 n else 0 := by
  simp [lambdaKResidueClass, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
    Subsingleton.elim (n : ZMod 1) 1]

/-- For `0 < z ≤ A` with `A` an integer, the sum of `Λ_K(n) (A / n - A / z)₊` over the `n ≤ A` with
`n ≡ 1` modulo `q` equals `A (R_q(z) + log z / φ(q) + c_q)`. -/
lemma sum_lambdaKResidueClass_mul_posPart [NeZero q] (A : ℕ) {z : ℝ} (hz : 0 < z) (hzA : z ≤ A) :
    ∑ n ∈ Icc 1 A, lambdaKResidueClass d q n * (A / n - A / z : ℝ)⁺ =
      A * (primeRemainder d q z + log z / q.totient + (logDerivMean d q 1).re) := by
  have hA : (A : ℝ) ≠ 0 := (hz.trans_le hzA).ne'
  rw [primeRemainder_eq_sum A hz hzA, ← sum_div]
  field

namespace Data

open Parameters

variable {P : Parameters} (D : Data P)

/-- The main amount `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, that is, `m k` times the direction
amount. Here `m = D.m` is the number of theta lifts in each chain; the source has rank
`k = D.k = r + 1 - m` and the target has rank `r = D.r`. -/
def mainAmount : ℝ := D.m * D.k * D.directionAmount

/-- The expected value `s_main = a (log (a / κ̄) + c₁)` of the mean of the prime sums `s_fin(a, τ)`
over the `a`-places `τ`, that is, the main term of this mean (see `sum_aPlaces_primeSum` and
`card_aPlaces_mul_mainPrimeSum`). Here `log κ̄` is the mean of `log κ(τ)` over all `f` places, `κ`
is the weight, and `c₁ = (logDerivMean P.d 1 1).re`. -/
def mainPrimeSum : ℝ :=
  D.a * (log D.a - (∑ τ : D.Φ, log (D.weight τ)) / D.f + (logDerivMean P.d 1 1).re)

/-- The total remainder `rem = ∑ (s_fin(a, τ) - s_main)`, summed over the `a`-places `τ`; `s_fin` is
`D.primeSum` and `s_main` is `D.mainPrimeSum`. -/
def totalRemainder : ℝ := ∑ τ ∈ D.aPlaces, (D.primeSum D.a τ - D.mainPrimeSum)

/-- The set `D.aPlaces` of places `≡ 1` modulo `q₀` has `towerDeg towerExp = q₁ / q₀` elements. Here
`towerExp = D.towerExp` is the exponent with `2 ^ towerExp = m ^ 22` that selects the field
`E = P.E towerExp`, and `q₁ = P.q₁ towerExp` is the order of the root of unity that generates `E`
over `K`. -/
lemma card_aPlaces : #D.aPlaces = towerDeg D.towerExp :=
  card_placeClass_eq_one_eq_towerDeg (P.q₀_dvd_q₁ _)

/-- The number `f` of all places is the number of `a`-places times `φ(q₀)`. -/
lemma f_eq_card_aPlaces_mul : D.f = #D.aPlaces * P.q₀.totient := by
  rw [card_aPlaces]
  exact numInfPlaces_E D.towerExp

/-- As `τ` runs over the `a`-places `D.aPlaces`, the place `-n τ = D.placeOfInt (-n) * τ` lies in
`D.bPlaces` for `#D.bPlaces` values of `τ` if `n ≡ 1` modulo `q₀`, and for none otherwise. -/
lemma card_filter_mem_bPlaces (n : ℕ) :
    #{τ ∈ D.aPlaces | D.placeOfInt (-n) * τ ∈ D.bPlaces} =
      if (n : ZMod P.q₀) = 1 then #D.bPlaces else 0 := by
  simpa [aPlaces] using
    (P.placeClass (P.q₀_dvd_q₁ D.towerExp)).card_filter_ker_mul_mem
      D.bPlaces D.placeClass_of_mem_bPlaces (D.placeOfInt (-n))

/-- Splitting `∑ τ ∈ s, g (D.weight (place τ))` by the two weight values: every term contributes
`g (D.a / D.x₁)`, and each `τ ∈ s` with `place τ ∈ D.bPlaces` adds `g (D.a / D.x) - g (D.a / D.x₁)`.
-/
private lemma sum_apply_weight (s : Finset D.Φ) (place : D.Φ → D.Φ) (g : ℝ → ℝ) :
    ∑ τ ∈ s, g (D.weight (place τ)) =
      #s * g (D.a / D.x₁) +
        #{τ ∈ s | place τ ∈ D.bPlaces} * (g (D.a / D.x) - g (D.a / D.x₁)) := by
  simpa only [cast_weight, apply_ite (fun x : ℝ ↦ g (D.a / x)), nsmul_eq_mul] using
    Finset.sum_ite_eq_card_nsmul_add s (fun τ ↦ place τ ∈ D.bPlaces)
      (g (D.a / D.x)) (g (D.a / D.x₁))

/-- The contribution of one integer `n` to the sum of the prime sums `D.primeSum D.a τ` over the
places `τ ≡ 1` modulo `q₀` (the set `D.aPlaces`). So every `τ` gives the term of weight `a / x₁`,
and if `n ≡ 1` modulo `q₀` there is one correction to the weight `a / x` for each place of
`D.bPlaces`. -/
lemma sum_aPlaces_lambdaKResidueClass_mul_posPart (n : ℕ) :
    ∑ τ ∈ D.aPlaces, lambdaKResidueClass P.d 1 n * (D.a / n - D.weight (D.placeOfInt (-n) * τ) : ℝ)⁺
      =
      #D.aPlaces * (lambdaKResidueClass P.d 1 n * (D.a / n - D.a / D.x₁ : ℝ)⁺) +
        #D.bPlaces * (lambdaKResidueClass P.d P.q₀ n * (D.a / n - D.a / D.x : ℝ)⁺ -
          lambdaKResidueClass P.d P.q₀ n * (D.a / n - D.a / D.x₁ : ℝ)⁺) := by
  have h_sum := D.sum_apply_weight D.aPlaces (fun τ ↦ D.placeOfInt (-n) * τ)
    (fun w ↦ (D.a / n - w)⁺)
  rw [← mul_sum, h_sum, card_filter_mem_bPlaces, lambdaKResidueClass_eq_ite (q := P.q₀)]
  split_ifs <;> simp [mul_add, mul_sub, mul_left_comm]

/-- The sum over the `a`-places `τ` of the prime sums `D.primeSum a τ = s_fin(a, τ) = ∑_{1 ≤ n ≤ a}
Λ_K(n) (a / n - κ(-n τ))₊` is `a` times the remainders `#Φ_b (R_{q₀}(x) - R_{q₀}(x₁)) + #Φ_a R₁(x₁)`
plus `a` times the main terms `#Φ_a (log x₁ + c₁) + #Φ_b log (x / x₁) / φ(q₀)`. -/
lemma sum_aPlaces_primeSum :
    ∑ τ ∈ D.aPlaces, D.primeSum D.a τ =
      D.a * (#D.bPlaces * (primeRemainder P.d P.q₀ D.x - primeRemainder P.d P.q₀ D.x₁) +
          #D.aPlaces * primeRemainder P.d 1 D.x₁) +
        D.a * (#D.aPlaces * (D.logX₁ + (logDerivMean P.d 1 1).re) +
          #D.bPlaces * ((D.logX - D.logX₁) / P.q₀.totient)) := by
  simp only [primeSum]
  rw [sum_comm, sum_congr rfl fun n _ ↦ D.sum_aPlaces_lambdaKResidueClass_mul_posPart n]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [sum_lambdaKResidueClass_mul_posPart (q := 1) D.a (exp_pos D.logX₁) D.le_of_hasLogBound,
    sum_lambdaKResidueClass_mul_posPart (q := P.q₀) D.a (exp_pos D.logX) D.le_of_hasLogBound,
    sum_lambdaKResidueClass_mul_posPart (q := P.q₀) D.a (exp_pos D.logX₁) D.le_of_hasLogBound,
    log_exp D.logX, log_exp D.logX₁, Nat.totient_one, Nat.cast_one]
  ring

/-- The sum of `log κ(τ)` over all `D.f` places `τ` is `f log (a / x₁) - #Φ_b log (x / x₁)`. This
holds since the weight `κ = D.weight` is `a / x` on the set `Φ_b = D.bPlaces` of `b`-places and
`a / x₁` elsewhere. -/
lemma sum_log_weight :
    ∑ τ : D.Φ, log (D.weight τ) = D.f * (log D.a - D.logX₁) - #D.bPlaces * (D.logX - D.logX₁) := by
  rw [D.sum_apply_weight univ (fun τ ↦ τ) log]
  simp [log_div, (HasLogBound.pos D).ne']
  ring

/-- Let `s_main = D.mainPrimeSum = a (log a - f⁻¹ ∑_τ log κ(τ) + c₁)`, the sum running over all `f`
places with weights `κ = D.weight`. Then `#Φ_a s_main` equals
`a (#Φ_a (log x₁ + c₁) + #Φ_b log (x / x₁) / φ(q₀))`, the main term of the sum of `D.primeSum a τ`
over `τ ∈ Φ_a` in `sum_aPlaces_primeSum`. -/
lemma card_aPlaces_mul_mainPrimeSum :
    #D.aPlaces * D.mainPrimeSum =
      D.a * (#D.aPlaces * (D.logX₁ + (logDerivMean P.d 1 1).re) +
        #D.bPlaces * ((D.logX - D.logX₁) / P.q₀.totient)) := by
  have hf : (#D.aPlaces * P.q₀.totient : ℝ) ≠ 0 := by
    rw [← Nat.cast_mul, ← f_eq_card_aPlaces_mul]
    exact (HasLogBound.pos D).ne'
  rw [mainPrimeSum, sum_log_weight, f_eq_card_aPlaces_mul, Nat.cast_mul]
  field [left_ne_zero_of_mul hf, right_ne_zero_of_mul hf]

/-- The total remainder `∑_{τ ∈ Φ_a} (D.primeSum a τ - D.mainPrimeSum)` is
`a (#Φ_b (R_{q₀}(x) - R_{q₀}(x₁)) + #Φ_a R₁(x₁))`. -/
lemma totalRemainder_eq :
    D.totalRemainder =
      D.a * (#D.bPlaces * (primeRemainder P.d P.q₀ D.x - primeRemainder P.d P.q₀ D.x₁) +
        #D.aPlaces * primeRemainder P.d 1 D.x₁) := by
  rw [totalRemainder, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_aPlaces_primeSum,
    card_aPlaces_mul_mainPrimeSum, add_sub_cancel_right]

/-- Between orders `z ≤ y ≤ a`, the finite prime sum increases by at most `4 (y - z) log x₁`.
The lower bound on each translated weight cuts off contributions above `x₁` at both orders. -/
lemma primeSum_sub_primeSum_mem_Icc {z y : ℝ} (hzy : z ≤ y) (hya : y ≤ D.a) (τ : D.Φ) :
    D.primeSum y τ - D.primeSum z τ ∈ Set.Icc 0 (4 * (y - z) * D.logX₁) := by
  let w (n : ℕ) : ℝ := D.weight (D.placeOfInt (-(n : ℤ)) * τ)
  have hcap (n : ℕ) : y ≤ D.x₁ * w n := by
    rw [mul_comm]
    exact hya.trans ((div_le_iff₀ (exp_pos _)).mp (D.weight_mem_Icc _).1)
  have h_sum := TauCeti.sum_prime_weight_mul_max_sub_mem_Icc (a := lambdaKResidueClass P.d 1)
    (N := D.a) (w := w) hzy (show 1 ≤ D.x₁ from D.le_of_hasLogBound)
    (fun n _ ↦ ⟨lambdaKResidueClass_nonneg P.d 1 n, lambdaKResidueClass_le_two_mul_vonMangoldt n⟩)
    (fun n _ ↦ Nat.cast_nonneg _) (fun n _ ↦ hcap n)
  simpa only [primeSum, w, posPart_def, ← Icc_add_one_left_eq_Ioc, zero_add, log_exp] using h_sum

/-- For `0 ≤ y ≤ a = D.a` and each place `τ`, only `n ≤ x₁` contribute, giving
`0 ≤ s_fin(y, τ) = ∑_{1 ≤ n ≤ a} Λ_K(n) (y / n - κ(-n τ))₊ ≤ 4 y log x₁`. -/
lemma primeSum_mem_Icc_logX₁ {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a) (τ : D.Φ) :
    D.primeSum y τ ∈ Set.Icc 0 (4 * y * D.logX₁) := by
  have h₀ : D.primeSum 0 τ = 0 := by simp [primeSum]
  simpa only [h₀, sub_zero] using D.primeSum_sub_primeSum_mem_Icc hy hya τ

/-- For `0 ≤ y ≤ a` and every place `τ` the prime sum `D.primeSum y τ = ∑_{1 ≤ n ≤ a} Λ_K(n)
(y / n - κ(-n τ))₊` lies between `0` and `y log b`. -/
lemma primeSum_mem_Icc {y : ℝ} (hy : 0 ≤ y) (hya : y ≤ D.a) (τ : D.Φ) :
    D.primeSum y τ ∈ Set.Icc 0 (y * D.logB) := by
  have h_scale : 4 * D.logX₁ ≤ D.logB := D.le_of_hasLogBound
  refine Set.Icc_subset_Icc_right ?_ (D.primeSum_mem_Icc_logX₁ hy hya τ)
  rw [mul_comm 4, mul_assoc]
  exact mul_le_mul_of_nonneg_left h_scale hy

/-- The direction amount `D.directionAmount = ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, summed over all `f`
places with weights `κ`, lies between `b #Φ_a` and `25 f b log b`. -/
lemma directionAmount_mem_Icc :
    D.directionAmount ∈ Set.Icc (D.b * #D.aPlaces) (25 * D.f * D.b * D.logB) := by
  have h_log : 0 ≤ D.logB := (HasLogBound.pos D).le
  have h_prime (τ : D.Φ) :
      D.primeSum (D.weight τ) τ ∈ Set.Icc 0 (D.weight τ * D.logB) :=
    D.primeSum_mem_Icc (Nat.cast_nonneg _) D.le_of_hasLogBound τ
  obtain ⟨h_lower, h_upper⟩ := D.log_M_div_bigOmega_mem_Icc
  have h_gap : max 0 (log D.b) ≤ log (D.M / P.bigOmega D.towerExp) - D.logB := by
    rw [b, log_exp]
    exact max_le (by linarith) (by linarith)
  simp only [directionAmount, jetSize, ← TauCeti.OneSidedBound.jetSize_def,
    ← TauCeti.OneSidedBound.directionAmount_def]
  constructor
  · -- The places of weight `b` supply the lower bound.
    have h_card : (#D.aPlaces : ℝ) ≤ #D.bPlaces * log D.b := by
      rw [b, log_exp]
      grw [card_aPlaces, D.towerDeg_le_card_bPlaces_mul]
    exact TauCeti.OneSidedBound.mul_le_directionAmount (s := Finset.univ) (t := D.bPlaces)
      (κ := D.weight) (Finset.subset_univ _) (by positivity) h_gap
      (fun τ hτ ↦ by simp [D.weight_eq, hτ, ← D.exp_logB]) h_card
      (fun τ _ ↦ (h_prime τ).2)
  · simpa [b] using!
      TauCeti.OneSidedBound.directionAmount_le (s := Finset.univ) (κ := D.weight)
        (b := D.b) (c := log (D.M / P.bigOmega D.towerExp))
        (by simpa [b] using h_log) (by simpa [b] using h_upper)
        (fun τ _ ↦ D.weight_le_b τ) (fun τ _ ↦ (h_prime τ).1)

/-- The main amount `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))` is at least `x⁴ f a`. Here
`m ∈ [√x, 2 √x]` is the number of theta lifts, `k = r + 1 - m` is the rank of the source
(`r ∈ [x⁵, 3 x⁵]` that of the target), `x` is the first cut-off, `b` is the weight on `D.bPlaces`
and `a = x b`. -/
lemma le_mainAmount : D.x ^ 4 * D.f * D.a ≤ D.mainAmount := by
  -- The first step is an inequality between products of the parameters, compared by logarithms.
  calc D.x ^ 4 * D.f * D.a ≤ D.m * D.k * (D.b * towerDeg D.towerExp) := D.le_of_hasLogBound
    _ ≤ D.mainAmount := by grw [mainAmount, ← D.card_aPlaces, D.directionAmount_mem_Icc.1]

/-- The main amount `D.mainAmount` is nonnegative. -/
lemma mainAmount_nonneg : 0 ≤ D.mainAmount := le_trans (by positivity) D.le_mainAmount

end Data

end New

end
