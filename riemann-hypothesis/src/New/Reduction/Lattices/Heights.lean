module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic

/-!
# Height bounds for families over pairs

Heights of families of complex numbers indexed by the pairs `ι` of a prime `l` and an isomorphism
`ℂ ≃+* ℚ̄_l`. The pairs (`TauCeti.PrimePadicIso`), the bound `TauCeti.PrimePadicIso.HeightLe y c`
and its calculus (`HeightLe.of_mul_le`, `mono`, `rpow_mul`, `inv_const`, `mul`, `prod`, `pow`) are
Tau Ceti's. `HeightLe y c` says: for some multiplier `H ≠ 0` and some `h l ≥ 0`, the conjugates of
`H` are bounded by `exp α`, the numbers `H * y ι` are bounded `l`-adically by `l ^ h l`, and
`α + ∑ h l * log l ≤ c` over every finite set of primes. Tau Ceti also proves
`TauCeti.PrimePadicIso.HeightLe.nonneg_of_one`: the constant family `1` has height at least `0`,
by the product formula (`Rat.log_abs_add_sum_log_padicNorm_eq_zero`) for the norm of `H`.

This file adds `TauCeti.PrimePadicIso.HeightLe.of_le`: a height bound from `l`-adic bounds alone.

## Relation to the literature

Gaudron, *Pentes des fibrés vectoriels adéliques sur un corps global* (2006 preprint, arXiv v1),
Definition 4.10, equation (29), p. 20, defines the height of one algebraic vector by a normalized
sum of its local log norms. In `TauCeti.PrimePadicIso.HeightLe y c` the value `y ι` may depend on
both the prime and the isomorphism, so a twist can be chosen for each pair. At infinity the bound
is on `‖σ H‖` for every automorphism `σ` of `ℂ`. At each finite place the same multiplier `H`
occurs in `‖ι.iso (H * y ι)‖`.

For the constant family `1`, `TauCeti.PrimePadicIso.HeightLe.nonneg_of_one` applies the rational
product formula to the field norm of `H` from `ℚ⟮H⟯` to `ℚ`. Bombieri and Gubler state the
number-field product formula in *Heights in Diophantine Geometry* (2006), Proposition 1.4.4,
p. 10, with the normalization `|p|ₚ = 1/p` over `ℚ` in 1.4.3.
-/

@[expose] public section

open Real

namespace New

export TauCeti (PrimePadicIso)
export TauCeti.PrimePadicIso (HeightLe)

variable {c : ℝ} {y : PrimePadicIso → ℂ}

-- The lemma `HeightLe.of_le` extends Tau Ceti in this project. It uses its namespace for dot
-- notation.
/-- If reals `e l` have sum at most `c` over every finite set of primes, and `y ι` has `l`-adic norm
at most `exp (e l)` under `ι.iso` for every pair `ι` of a prime `l = ι.prime` and an isomorphism
`ι.iso : ℂ ≃+* ℚ̄_l`, then the family `y` has height at most `c`. The `e l` may have any sign. -/
lemma _root_.TauCeti.PrimePadicIso.HeightLe.of_le {e : ℕ → ℝ}
    (h_sum : ∀ T : Finset ℕ, (∀ l ∈ T, l.Prime) → ∑ l ∈ T, e l ≤ c)
    (h_norm : ∀ ι : PrimePadicIso, ‖ι.iso (y ι)‖ ≤ exp (e ι.prime)) : HeightLe y c :=
  .of_mul_le (α := 0) one_ne_zero (by simp) e (by simpa using h_norm) (by simpa using h_sum)

end New
