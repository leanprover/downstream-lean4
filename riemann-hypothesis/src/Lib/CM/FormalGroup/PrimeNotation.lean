module

public import Aesop.BuiltinRules
public import TauCeti.Analysis.Normed.Ring.Ultra
public import Lib.General.Algebra.AdicCompletion
public import Lib.General.NumberTheory.ImaginaryQuadraticField
import TauCeti.NumberTheory.ComplexMultiplication.NumbersAtPrime
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import Lib.General.NumberTheory.PadicLimitsValuation
import Lib.General.NumberTheory.SUnitsAndClassNumber

/-!
# Notation at a prime, and elements of prime-power norm at split primes

For primes `p` and `d ≡ 7 mod 8`, the file defines the numbers and sets of exponents attached to `p`
and the imaginary quadratic field `K = ℚ(√-d)`, and computes them when `p` is split, inert or
ramified. For a prime `p` that splits in `K`, it then finds an element whose norm is a power of `p`
and whose conjugate is a unit at the `p`-adic place.

The statements use the following notions, for primes `p` and `d`; from `piPrime_mem_quadInt` on,
`d ≡ 7 mod 8` is assumed, and `quadInt d` is the ring of integers of `K` inside `ℂ`.

* `chiK d p`: the Legendre symbol `(p / d)`; for `d ≡ 7 mod 8` it is `1`, `-1`, `0` when `p` is
  split, inert, ramified in `K`.
* `primeNorm d p`, also written `q_p`: `p ^ 2` if `(p / d) = -1`, and `p` otherwise.
* `ιₚ : ℂ →+* ℂ_[p]`: the embedding given by an instance `PadicPlace p`; the valuation `v` of
  `ℂ_[p]` with `v(p) = 1` is expressed by `‖x‖ = p ^ (-v(x))`.

## Main definitions and results

* `New.piPrime`, `New.piPrimeValuation`: the number `π_p`, which is `√-d` for `p = d` and `p`
  otherwise, and its valuation `v(π_p)`, which is `1 / 2` for `p = d` and `1` otherwise.
* `New.varpiValuation`, `New.gammaPrime`: the numbers `ρ_p = v(π_p) / (q_p - 1)` and
  `γ_p = 1 / (p - 1) - ρ_p`.
* `New.partnerExponents`, `New.positivePartnerExponents`: the sets `I_p°` and `I_p`. The set `I_p°`
  consists of the odd numbers if `p` is inert, of all numbers if `p = d`, and is empty if `p`
  splits; `I_p` consists of its positive elements.
* `New.hasSum_gammaPrime`: `γ_p = v(π_p) ∑_{e ∈ I_p} p⁻ᵉ`.
* `New.piPrime_mul_conj`, `New.norm_piPrime`, `New.norm_piPrime_eq_rpow_pow`: the norm of `π_p` at a
  non-split prime, its valuation, and the relation `v(π_p) = (q_p - 1) ρ_p`.
* `New.exists_mul_conj_eq_pow`: for a prime `p` that splits in `K` there is an `α` in the ring of
  integers with `α ᾱ` a positive power of `p` and `ᾱ` a `p`-adic unit; the proof takes a generator
  of a power of the prime of `K` induced by the `p`-adic place.

## Relation to the literature

Known result: decomposition of primes in `ℚ(√-d)` and elements of prime-power norm at split primes.
The existence of `α` follows from the finiteness of the class group. The numbers `ρ_p`, `γ_p` and
the sets of exponents are notation, and the sum for `γ_p` is a geometric series.
-/

@[expose] public section

section PrimeNotation

open ComplexConjugate

namespace New
/-- The number `π_p`, as a complex number: `√-d = I * √d` if `p = d`, and `p` otherwise. -/
noncomputable def piPrime (d p : ℕ) : ℂ := if p = d then .I * √d else p

/-- The prime norm `primeNorm d p` is a positive power of `p` (in fact `p` or `p ^ 2`). -/
lemma exists_primeNorm_eq_pow (d p : ℕ) [Fact d.Prime] :
    ∃ e : ℕ, e ≠ 0 ∧ primeNorm d p = p ^ e := by
  simpa only [primeNorm, chiK_eq_legendreSym, TauCeti.ComplexMultiplication.primeNorm_def,
    Nat.pos_iff_ne_zero] using
    TauCeti.ComplexMultiplication.exists_primeNorm_eq_pow (d := d) (p := p)

/-- The prime norm `primeNorm d p` is strictly greater than 1 for any prime `p`. -/
lemma one_lt_primeNorm (d p : ℕ) [Fact d.Prime] [Fact p.Prime] : 1 < primeNorm d p := by
  grind [exists_primeNorm_eq_pow d p, Nat.one_lt_pow, (Fact.out : p.Prime).one_lt]

/-- For primes `d` and `p`, the prime `p` is coprime to `q_p - 1`, where `q_p = primeNorm d p`. -/
lemma coprime_primeNorm_sub_one (d p : ℕ) [Fact d.Prime] [Fact p.Prime] :
    p.Coprime (primeNorm d p - 1) := by
  simpa only [primeNorm, chiK_eq_legendreSym, TauCeti.ComplexMultiplication.primeNorm_def] using
    TauCeti.ComplexMultiplication.coprime_primeNorm_sub_one (d := d) (Fact.out : p.Prime).ne_zero

instance (d p : ℕ) [Fact d.Prime] [Fact p.Prime] : NeZero (primeNorm d p - 1) :=
  ⟨Nat.sub_ne_zero_of_lt (one_lt_primeNorm d p)⟩

/-! ### The numbers `v(π_p)`, `ρ_p` and `γ_p` -/

/-- The valuation `v(π_p)` of the number `π_p = piPrime d p`, with `v(p) = 1`: it is `1 / 2` if
`p = d`, and `1` otherwise (see `New.norm_piPrime`). -/
noncomputable def piPrimeValuation (d p : ℕ) : ℝ := if p = d then 1 / 2 else 1

/-- The valuation `piPrimeValuation d d` at the ramified prime `d` is `1/2`. -/
lemma piPrimeValuation_self (d : ℕ) : piPrimeValuation d d = 1 / 2 := ite_eq_left rfl

/-- The valuation `piPrimeValuation d p` at a prime `p ≠ d` is `1`. -/
lemma piPrimeValuation_of_ne {d p : ℕ} (hd : p ≠ d) : piPrimeValuation d p = 1 := ite_eq_right hd

/-- The valuation `v(π_p) = piPrimeValuation d p` is positive. -/
lemma piPrimeValuation_pos (d p : ℕ) : 0 < piPrimeValuation d p := by
  unfold piPrimeValuation
  positivity

/-- The valuation `v(π_p) = piPrimeValuation d p` is at most `1`. -/
lemma piPrimeValuation_le_one (d p : ℕ) : piPrimeValuation d p ≤ 1 := by
  unfold piPrimeValuation
  split_ifs <;> norm_num

/-- The valuation `v(π_p) = piPrimeValuation d p` is at least `1 / 2`. -/
lemma half_le_piPrimeValuation (d p : ℕ) : 1 / 2 ≤ piPrimeValuation d p := by
  grind [piPrimeValuation]

/-- The Legendre symbol `chiK d d` of the prime `d` with itself is `0`. -/
lemma chiK_self (d : ℕ) [Fact d.Prime] : chiK d d = 0 := by
  simpa using chiK_cases d d

/-- If the Legendre symbol `chiK d p` is nonzero, then `p ≠ d`. -/
lemma ne_of_chiK_ne_zero {d p : ℕ} [Fact d.Prime] (hp : chiK d p ≠ 0) : p ≠ d :=
  fun h ↦ hp (by rw [h, chiK_self])

/-- If `p` splits, that is, `chiK d p = 1`, then `p ≠ d`. -/
lemma ne_of_chiK_eq_one {d p : ℕ} [Fact d.Prime] (h_split : chiK d p = 1) : p ≠ d :=
  ne_of_chiK_ne_zero (by simp [h_split])

/-- If `p` is inert, that is, `chiK d p = -1`, then `p ≠ d`. -/
lemma ne_of_chiK_eq_neg_one {d p : ℕ} [Fact d.Prime] (h_inert : chiK d p = -1) : p ≠ d :=
  ne_of_chiK_ne_zero (by simp [h_inert])

/-- The number `ρ_p = v(π_p) / (q_p - 1)`, where `v(π_p) = piPrimeValuation d p` and
`q_p = primeNorm d p`. For primes `p` and `d ≡ 7 mod 8` it is `1 / (p - 1)`, `1 / (p² - 1)`,
`1 / (2 p - 2)` when `p` is split, inert, ramified in `ℚ(√-d)`. -/
noncomputable def varpiValuation (d p : ℕ) [Fact d.Prime] : ℝ :=
  piPrimeValuation d p / (primeNorm d p - 1)

/-- If `p` splits, that is, `chiK d p = 1`, then `ρ_p = varpiValuation d p` is `1 / (p - 1)`. -/
lemma varpiValuation_of_split {d p : ℕ} [Fact d.Prime] (h_split : chiK d p = 1) :
    varpiValuation d p = 1 / (p - 1) := by
  have hd : p ≠ d := ne_of_chiK_eq_one h_split
  simp [varpiValuation, primeNorm, h_split, piPrimeValuation_of_ne hd]

/-- If `p` is inert, that is, `chiK d p = -1`, then `ρ_p = varpiValuation d p` is
`1 / (p ^ 2 - 1)`. -/
lemma varpiValuation_of_inert {d p : ℕ} [Fact d.Prime] (h_inert : chiK d p = -1) :
    varpiValuation d p = 1 / (p ^ 2 - 1) := by
  have hd : p ≠ d := ne_of_chiK_eq_neg_one h_inert
  simp [varpiValuation, primeNorm, h_inert, piPrimeValuation_of_ne hd]

/-- At the ramified prime `d`, the number `ρ_d = varpiValuation d d` is `1 / (2 d - 2)`. -/
lemma varpiValuation_self (d : ℕ) [Fact d.Prime] : varpiValuation d d = 1 / (2 * d - 2) := by
  grind [varpiValuation, piPrimeValuation_self d, chiK_self d]

/-- For primes `d` and `p`, the number `ρ_p = varpiValuation d p` is nonnegative. -/
lemma varpiValuation_nonneg (d p : ℕ) [Fact p.Prime] [Fact d.Prime] : 0 ≤ varpiValuation d p :=
  div_nonneg (piPrimeValuation_pos d p).le (sub_nonneg.2 (mod_cast (one_lt_primeNorm d p).le))

private lemma rhoPrime_eq_varpiValuation (d p : ℕ) [Fact d.Prime] :
    TauCeti.ComplexMultiplication.rhoPrime d p = varpiValuation d p := by
  rw [TauCeti.ComplexMultiplication.rhoPrime_def,
    TauCeti.ComplexMultiplication.piPrimeValuation_def, TauCeti.ComplexMultiplication.primeNorm_def]
  simp [varpiValuation, piPrimeValuation, primeNorm, chiK_eq_legendreSym]

/-- The number `γ_p = 1 / (p - 1) - ρ_p`, where `ρ_p = varpiValuation d p`. For primes `p` and
`d ≡ 7 mod 8` it is `0`, `p / (p² - 1)`, `1 / (2 p - 2)` when `p` is split, inert, ramified in
`ℚ(√-d)`. -/
noncomputable def gammaPrime (d p : ℕ) [Fact d.Prime] : ℝ := 1 / (p - 1) - varpiValuation d p

/-- If `p` splits, that is, `chiK d p = 1`, then `γ_p = gammaPrime d p` is `0`. -/
lemma gammaPrime_of_split {d p : ℕ} [Fact d.Prime] (h_split : chiK d p = 1) :
    gammaPrime d p = 0 := by
  rw [gammaPrime, varpiValuation_of_split h_split, sub_self]

private lemma gammaPrime_eq_tauCeti (d p : ℕ) [Fact d.Prime] :
    TauCeti.ComplexMultiplication.gammaPrime d p = gammaPrime d p := by
  rw [TauCeti.ComplexMultiplication.gammaPrime_def, rhoPrime_eq_varpiValuation, gammaPrime]

section GammaPrimeBounds

variable (d p : ℕ) [Fact d.Prime]

/-- For prime `d`, the number `γ_p = gammaPrime d p` is nonnegative. -/
lemma gammaPrime_nonneg : 0 ≤ gammaPrime d p :=
  gammaPrime_eq_tauCeti d p ▸ TauCeti.ComplexMultiplication.gammaPrime_nonneg

/-- For primes `d` and `p`, the number `γ_p = gammaPrime d p` is at most `1 / (p - 1)`. -/
lemma gammaPrime_le_one_div [Fact p.Prime] :
    gammaPrime d p ≤ 1 / ((p : ℝ) - 1) :=
  gammaPrime_eq_tauCeti d p ▸
    TauCeti.ComplexMultiplication.gammaPrime_le_one_div (Fact.out : p.Prime).ne_zero

/-- For prime `d`, the number `γ_p = gammaPrime d p` is at most `1`. -/
lemma gammaPrime_le_one : gammaPrime d p ≤ 1 :=
  gammaPrime_eq_tauCeti d p ▸ TauCeti.ComplexMultiplication.gammaPrime_le_one

end GammaPrimeBounds

/-! ### The sets `I_p°` and `I_p` of exponents -/

/-- The set `I_p°` of exponents at a prime `p`: the odd numbers if the Legendre symbol `chiK d p` is
`-1`, all numbers if `p = d`, and none otherwise; for `d ≡ 7 mod 8` these cases are `p` inert,
ramified, split in `ℚ(√-d)`. The partners of an infinite place `τ` are the places `-p ^ e τ`
(`New.Parameters.partner`) with `e` in this set. -/
def partnerExponents (d p : ℕ) [Fact d.Prime] : Set ℕ := {e : ℕ | p = d ∨ chiK d p = -1 ∧ Odd e}

/-- The set `I_p` of the positive elements of `I_p° = partnerExponents d p`: the odd numbers if
`chiK d p = -1`, all positive numbers if `p = d`, and none otherwise. -/
def positivePartnerExponents (d p : ℕ) [Fact d.Prime] : Set ℕ :=
  {e : ℕ | 0 < e ∧ e ∈ partnerExponents d p}

/-- Membership in `I_p° = partnerExponents d p`: `e ∈ I_p°` if and only if `p = d`, or
`chiK d p = -1` and `e` is odd. -/
lemma mem_partnerExponents {d p e : ℕ} [Fact d.Prime] :
    e ∈ partnerExponents d p ↔ p = d ∨ chiK d p = -1 ∧ Odd e := Iff.rfl

/-- Membership in `I_p = positivePartnerExponents d p`: `e ∈ I_p` if and only if `e` is positive
and `e ∈ I_p° = partnerExponents d p`. -/
lemma mem_positivePartnerExponents {d p e : ℕ} [Fact d.Prime] :
    e ∈ positivePartnerExponents d p ↔ 0 < e ∧ e ∈ partnerExponents d p := Iff.rfl

noncomputable instance (d p : ℕ) [Fact d.Prime] : DecidablePred (· ∈ partnerExponents d p) :=
  fun _ ↦ decidable_of_iff _ mem_partnerExponents.symm

noncomputable instance (d p : ℕ) [Fact d.Prime] :
    DecidablePred (· ∈ positivePartnerExponents d p) :=
  fun _ ↦ decidable_of_iff _ mem_positivePartnerExponents.symm

/-- If the set `I_p° = partnerExponents d p` has an element, then `p` does not split, that is,
`chiK d p ≠ 1`. -/
lemma chiK_ne_one_of_mem_partnerExponents {d p e : ℕ} [Fact d.Prime]
    (he : e ∈ partnerExponents d p) : chiK d p ≠ 1 := by
  obtain rfl | ⟨_, -⟩ := he <;> simp [↓chiK_self, *]

/-- If `p` does not split, that is, `chiK d p ≠ 1`, then `1` lies in
`I_p = positivePartnerExponents d p`. -/
lemma one_mem_positivePartnerExponents {d p : ℕ} [Fact d.Prime] [Fact p.Prime]
    (hp : chiK d p ≠ 1) : 1 ∈ positivePartnerExponents d p := by
  obtain ⟨_, -⟩ | ⟨-, _ | _⟩ := chiK_cases d p <;>
    simp_all [mem_positivePartnerExponents, mem_partnerExponents]

/-- If `p` is inert, that is, `chiK d p = -1`, then `I_p° = partnerExponents d p` is the set of
odd numbers. -/
lemma partnerExponents_of_inert {d p : ℕ} [Fact d.Prime] (h_inert : chiK d p = -1) :
    partnerExponents d p = {e : ℕ | Odd e} := by
  simp [partnerExponents, h_inert, ne_of_chiK_eq_neg_one h_inert]

/-- If `p` splits, that is, `chiK d p = 1`, then `I_p = positivePartnerExponents d p` is empty. -/
lemma positivePartnerExponents_of_split {d p : ℕ} [Fact d.Prime] (h_split : chiK d p = 1) :
    positivePartnerExponents d p = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, he⟩ ↦ chiK_ne_one_of_mem_partnerExponents he h_split


/-- For a prime `d` and a natural number `p`, the number `γ_p = gammaPrime d p` (defined as
`1 / (p - 1) - varpiValuation d p`) equals the sum of `v(π_p) p⁻ᵉ` over
`e ∈ I_p = positivePartnerExponents d p`. Here `v(π_p) = piPrimeValuation d p` is `1/2` if `p = d`
and `1` otherwise. `I_p` consists of the positive odd numbers if `chiK d p = -1`, of all positive
numbers if `p = d`, and is empty otherwise (for prime `p` and `d ≡ 7 mod 8`: `p` inert, ramified,
split in `ℚ(√-d)`). -/
lemma hasSum_gammaPrime (d p : ℕ) [Fact d.Prime] :
    HasSum
      (fun e : ℕ ↦ if e ∈ positivePartnerExponents d p then piPrimeValuation d p / p ^ e else 0)
      (gammaPrime d p) := by
  have h_partners : TauCeti.ComplexMultiplication.positivePartnerExponents d p =
      positivePartnerExponents d p := by
    ext e
    simp [mem_positivePartnerExponents, mem_partnerExponents, chiK_eq_legendreSym, and_comm]
  -- Pass from the sum over the subtype of positive partners to the indicator on ℕ.
  have h_sum := (hasSum_subtype_iff_indicator
    (f := fun e : ℕ ↦ TauCeti.ComplexMultiplication.piPrimeValuation d p / (p : ℝ) ^ e)).1
    (TauCeti.ComplexMultiplication.hasSum_gammaPrime (d := d) (p := p))
  rw [h_partners, gammaPrime_eq_tauCeti d p,
    TauCeti.ComplexMultiplication.piPrimeValuation_def] at h_sum
  exact h_sum.congr_fun fun e ↦ by simp [Set.indicator, piPrimeValuation]

/-- For a prime `d`, a natural number `p` and a real number `c`, the sum of `c p⁻ᵉ` over
`e ∈ I_p = positivePartnerExponents d p` is `c γ_p / v(π_p)`, where `γ_p = gammaPrime d p` and
`v(π_p) = piPrimeValuation d p`. -/
lemma hasSum_div_pow_positivePartnerExponents (d p : ℕ) [Fact d.Prime] (c : ℝ) :
    HasSum (fun e : ℕ ↦ if e ∈ positivePartnerExponents d p then (c / p ^ e : ℝ) else 0)
      (c * gammaPrime d p / piPrimeValuation d p) := by
  exact (((hasSum_gammaPrime d p).mul_left c).div_const (piPrimeValuation d p)).congr_fun
    (by grind [piPrimeValuation_pos d p])

/-! ### The norm and the valuation of `π_p` -/

/-- For a prime `d ≡ 7 mod 8`, the number `π_p = piPrime d p` lies in `quadInt d`, the ring of
integers of `ℚ(√-d)` inside `ℂ`. -/
lemma piPrime_mem_quadInt (d : ℕ) {p : ℕ} [PrimeSevenModEight d] : piPrime d p ∈ quadInt d := by
  unfold piPrime
  split_ifs
  exacts [I_mul_sqrt_mem_quadInt d, natCast_mem _ p]

/-- For a prime `p`, the number `π_p = piPrime d p` is nonzero. -/
lemma piPrime_ne_zero (d : ℕ) {p : ℕ} [Fact p.Prime] :
    piPrime d p ≠ 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  unfold piPrime
  split_ifs <;> simp_all

/-- For primes `p` and `d ≡ 7 mod 8` such that `p` does not split in `K = ℚ(√-d)`, that is,
with Legendre symbol `chiK d p = (p / d) ≠ 1`, the number `π_p = piPrime d p` (which is `√-d` if
`p = d` and `p` otherwise) has the norm `q_p = primeNorm d p`, which is `p ^ 2` if `p` is inert
and `p` if it ramifies. -/
lemma piPrime_mul_conj (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime]
    (hp : chiK d p ≠ 1) : piPrime d p * conj (piPrime d p) = primeNorm d p := by
  obtain ⟨rfl, h_zero⟩ | ⟨hd, h_one | h_neg_one⟩ := chiK_cases d p
  · simp [piPrime, primeNorm, ↓h_zero, Complex.ext_iff, Real.mul_self_sqrt p.cast_nonneg]
  · exact absurd h_one hp
  · simp [piPrime, primeNorm, hd, h_neg_one, sq]

/-- At `p = d`, the image of `π_p = √-d` in `ℂ_p` has square `-p`. -/
lemma piPrime_sq_of_ramified {p : ℕ} [Fact p.Prime] {d : ℕ} [PadicPlace p] (hd : p = d) :
    ιₚ (piPrime d p) ^ 2 = -(p : ℂ_[p]) := by
  rw [piPrime, ite_eq_left hd, map_I_mul_sqrt_sq, ← hd]

variable (d : ℕ) {p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p]

/-- Under the embedding `ιₚ : ℂ →+* ℂ_[p]` given by a `PadicPlace p`, the number `π_p` (`√-d` if
`p = d`, else `p`) has valuation `piPrimeValuation d p`, which is `1 / 2` for `p = d` and `1`
otherwise. -/
lemma norm_piPrime :
    ‖ιₚ (piPrime d p)‖ = p ^ (-piPrimeValuation d p) := by
  obtain rfl | hd := eq_or_ne p d
  · have h_norm_sq : ‖ιₚ (piPrime p p)‖ ^ 2 = ((p : ℝ) ^ (-piPrimeValuation p p)) ^ 2 :=
      calc
        _ = ‖-(p : ℂ_[p])‖ := by rw [← norm_pow, piPrime_sq_of_ramified rfl]
        _ = (p : ℝ) ^ (-1 : ℝ) := by rw [norm_neg, norm_p_eq_inv, Real.rpow_neg_one]
        _ = _ := by norm_num [← Real.rpow_mul_natCast p.cast_nonneg, piPrimeValuation_self]
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h_norm_sq
  · rw [piPrime, ite_eq_right hd, map_natCast, norm_p_eq_inv, piPrimeValuation_of_ne hd,
      Real.rpow_neg_one]

/-- Under the embedding `ιₚ : ℂ →+* ℂ_[p]` given by a `PadicPlace p`, the number `π_p` has
norm less than `1`. -/
lemma norm_piPrime_lt_one :
    ‖ιₚ (piPrime d p)‖ < 1 := by
  rw [norm_piPrime]
  exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast (Fact.out : p.Prime).one_lt)
    (neg_lt_zero.2 (piPrimeValuation_pos d p))

/-- With `v` the valuation given by the `p`-adic embedding `ιₚ`, so that `‖ιₚ x‖ = p ^ (-v(x))`,
one has `v(π_p) = (q_p - 1) ρ_p`. Here `π_p = piPrime d p` is `√-d` if `p = d` and `p` otherwise,
`q_p = primeNorm d p` is `p ^ 2` if `p` is inert in `ℚ(√-d)` and `p` otherwise, and
`ρ_p = varpiValuation d p`, for a prime `d ≡ 7 mod 8`. -/
lemma norm_piPrime_eq_rpow_pow :
    ‖ιₚ (piPrime d p)‖ = ((p : ℝ) ^ (-varpiValuation d p)) ^ (primeNorm d p - 1) := by
  have hq : (1 : ℝ) < primeNorm d p := mod_cast one_lt_primeNorm d p
  have h_exponent :
      -varpiValuation d p * ((primeNorm d p - 1 : ℕ) : ℝ) = -piPrimeValuation d p := by
    rw [Nat.cast_pred (zero_lt_one.trans (one_lt_primeNorm d p)), varpiValuation, neg_mul,
      div_mul_cancel₀ _ (sub_pos.2 hq).ne']
  rw [norm_piPrime, ← Real.rpow_mul_natCast p.cast_nonneg, h_exponent]

/-- The image `ιₚ π_p` of the number `π_p` in the ring of integers of `ℂ_p`, for the `p`-adic
place that is given by the instance `PadicPlace p`. -/
noncomputable def piPrimeInt : valRingCp p := ⟨ιₚ (piPrime d p), (norm_piPrime_lt_one d).le⟩

/-- The image `piPrimeInt d` of `π_p`, viewed in `ℂ_[p]`, is `ιₚ (piPrime d p)`. -/
lemma coe_piPrimeInt :
    (piPrimeInt d : ℂ_[p]) = ιₚ (piPrime d p) := rfl

/-- The norm of the image `piPrimeInt d` of `π_p` in `valRingCp p` is `p ^ (-v(π_p))`, where
`v(π_p) = piPrimeValuation d p`. -/
lemma norm_piPrimeInt :
    ‖((piPrimeInt d : valRingCp p) : ℂ_[p])‖ = p ^ (-piPrimeValuation d p) :=
  norm_piPrime d

/-- In `valRingCp p`, the ring of integers of `ℂ_p`, the image `piPrimeInt d` of the number `π_p`
(`√-d` if `p = d`, and `p` otherwise; the prime `p` is implicit in the notation) divides `p`. -/
lemma piPrimeInt_dvd_natCast : piPrimeInt d ∣ (p : valRingCp p) := by
  obtain rfl | hd := eq_or_ne p d
  · have h_sq := piPrime_sq_of_ramified (p := p) rfl
    exact ⟨-piPrimeInt p, Subtype.ext (by simp [coe_piPrimeInt, ← sq, h_sq])⟩
  · exact ⟨1, Subtype.ext (by simp [coe_piPrimeInt, piPrime, hd])⟩

end New

end PrimeNotation

/-! ## An element of prime-power norm at a split prime -/

section SplitGenerator

open NumberField ComplexConjugate

namespace New
/-- Let `d ≡ 7 mod 8` and `p` be primes with Legendre symbol `chiK d p = (p / d) = 1`, and let `w`
be a prime of `K = QuadField d = ℚ(√-d)` that contains `p`. Then `w` differs from its complex
conjugate `star w`. Here `FinPlace` is the type of nonzero prime ideals of the ring of integers. -/
lemma QuadField.star_ne_of_chiK_eq_one {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime]
    (hp : chiK d p = 1) (w : FinPlace (QuadField d))
    (hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal) : star w ≠ w := by
  intro h_star
  have hq : w.q = p := (q_eq_iff_chiK_ne_neg_one w hw).2 (by simp [hp])
  -- Conjugation fixes residues at `w`, so `betaK d - star (betaK d) = √-d` lies in `w`.
  -- Squaring gives `p ∣ d`.
  have h_sqrt : sqrtNegDInt d ∈ w.asIdeal := by
    simpa [star_betaK, sqrtNegDInt, two_mul, sub_sub_eq_add_sub] using
      w.sub_star_mem_of_prime_norm (hq ▸ Fact.out) h_star (betaK d)
  exact w.natCast_prime_notMem_of_ne hw (ne_of_chiK_eq_one hp)
    (by simpa only [sqrtNegDInt_sq, neg_mem_iff] using w.asIdeal.pow_mem_of_mem h_sqrt 2 two_pos)

/-- Let `d ≡ 7 mod 8` and `p` be primes with Legendre symbol `chiK d p = (p / d) = 1`, and let
`ιₚ : ℂ →+* ℂ_[p]` be the embedding given by a `p`-adic place. Then there are an exponent `h` and
a number `α` such that `h ≠ 0`, `α` lies in `quadInt d` (the ring of integers of `K = ℚ(√-d)`
inside `ℂ`), `α` has norm `p ^ h`, and `ιₚ (conj α)` is a unit: take a generator of the `h`-th
power of the prime of `K` that `ιₚ` induces. -/
lemma exists_mul_conj_eq_pow {d p : ℕ} [PrimeSevenModEight d] [Fact p.Prime] [PadicPlace p]
    (hp : chiK d p = 1) : ∃ (h : ℕ) (α : ℂ),
    h ≠ 0 ∧
    α ∈ quadInt d ∧
    α * conj α = p ^ h ∧
    ‖ιₚ (conj α)‖ = 1 := by
  let σ : QuadField d →+* ℂ_[p] := ιₚ.domRestrict (QuadField d)
  let w : FinPlace (QuadField d) := placeOfEmb σ
  have hw : (p : 𝓞 (QuadField d)) ∈ w.asIdeal := natCast_mem_placeOfEmb σ
  obtain ⟨h, h_ne, a, ha⟩ : ∃ h ≠ 0, ∃ a : 𝓞 (QuadField d), w.asIdeal ^ h = .span {a} :=
    exists_ideal_pow_eq_span_singleton w.asIdeal
  have hq : w.asIdeal.absNorm = p := (QuadField.q_eq_iff_chiK_ne_neg_one w hw).2 (by simp [hp])
  have h_norm : a * star a = p ^ h := by
    rw [← QuadField.absNorm_span_eq_mul_star, ← ha, map_pow, hq, Nat.cast_pow]
  -- Since `star w ≠ w`, the generator `a` of `w ^ h` is a unit at `star w`, so `ā ∉ w`.
  have h_notMem : star a ∉ w.asIdeal := (star w).intValuation_eq_one_iff.1 <|
    (star w).intValuation_eq_one_of_span_singleton_eq_pow
      (QuadField.star_ne_of_chiK_eq_one hp w hw) ha.symm
  have h_unit : ‖σ (star a : 𝓞 (QuadField d))‖ = 1 :=
    (norm_ringOfIntegers_le σ _).eq_of_not_lt (mt (mem_placeOfEmb σ _).2 h_notMem)
  refine ⟨h, (a : QuadField d), h_ne, ⟨a, rfl⟩, ?_, by simpa [σ] using h_unit⟩
  simpa using congr_arg (fun x : 𝓞 (QuadField d) ↦ ((x : QuadField d) : ℂ)) h_norm

end New

end SplitGenerator
