module

public import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogarithmicWindows.PolynomialModulus

/-!
# Primes congruent to `1` modulo `M ^ k` with logarithm in a prescribed window

Let `M ≠ 0` and let `A` be fixed. For large `W` there is a prime `p ≡ 1` modulo `M ^ k` with
`log p` in `[U, U + W]`, uniformly for `1 < k`, `M ^ k ≤ W ^ A` and `W ≤ U ≤ W ^ A`
(`New.exists_prime_modEq_one_log_mem`), deduced from
`TauCeti.LSeries.eventually_exists_prime_log_mem_Icc`.

## Relation to the literature

Known result: primes congruent to `1` modulo `M ^ k` with logarithm in a prescribed window. It is a
consequence of the Siegel–Walfisz theorem. Only one prime is found, in a long window, and only for
moduli that are powers of a fixed modulus `M`. Source: Montgomery and Vaughan, Multiplicative
Number Theory I, 2007, Cor. 11.19.
-/

@[expose] public section

open Filter Set ZMod

/-- Let `M ≠ 0` and `A` be fixed. For all large `W` there is a prime `p ≡ 1` mod `M ^ k` with
`U ≤ log p ≤ U + W`, whenever `1 < k`, `M ^ k ≤ W ^ A` and `W ≤ U ≤ W ^ A`. This is a consequence
of the Siegel–Walfisz theorem, deduced from
`TauCeti.LSeries.eventually_exists_prime_log_mem_Icc`.

This is a special case of [Strömbergsson, *Analytic Number Theory -- Lecture Notes Based on
Davenport's Book* (§16.2, Theorem 16.4 (Siegel-Walfisz), p. 241)][strombergsson2023]. The proof in
Tau Ceti follows [Zagier, *Newman's Short Proof of the Prime Number Theorem*
(Proof of the Analytic Theorem, p. 707)][zagier1997]. -/
theorem New.exists_prime_modEq_one_log_mem (M A : ℕ) [NeZero M] :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → (M : ℝ) ^ k ≤ W ^ A → ∀ U : ℝ, U ∈ Set.Icc W (W ^ A) →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧ Real.log p ∈ Set.Icc U (U + W) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    TauCeti.LSeries.eventually_exists_prime_log_mem_Icc A] with W hW h k _ hq U hU
  set q : ℕ := M ^ k
  obtain ⟨p, hp, hmod, hlog⟩ := h (q := q) (by exact_mod_cast hq) U ⟨hW.trans hU.1, hU.2⟩ 1
  exact ⟨p, hp, (natCast_eq_natCast_iff p 1 q).1 (by simpa using hmod), hlog⟩
