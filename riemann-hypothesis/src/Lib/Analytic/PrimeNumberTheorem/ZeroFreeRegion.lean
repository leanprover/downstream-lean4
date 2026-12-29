module

import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ZeroFreeRegion
public import Mathlib.Analysis.Calculus.LogDeriv
public import Lib.General.NumberTheory.ImaginaryQuadraticField

/-!
# A zero-free region for Dirichlet L-functions

For a Dirichlet character `χ` and large `l`, the function `entireL χ` (`L(s, χ)` with the pole
removed) has no zero with `re s ≥ 1 - l⁻²⁵` and `|s| ≤ e^l`, and its logarithmic derivative is at
most `2 l²⁵` there (`New.eventually_norm_logDeriv_entireL_le`). The proof is delegated to
`TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ZeroFreeRegion`.

Notions from other files:
* `entireL χ`: the entire function `L(s, χ)`, or `(s - 1) L(s, χ)` if `χ` is principal.

## Relation to the literature

Known result: the classical zero-free region, in the crude form with a power of the logarithm that
the 3-4-1 inequality gives directly. Source: Montgomery and Vaughan, Multiplicative Number Theory I,
2007, ch. 11.
-/

@[expose] public section

open Complex Real Filter DirichletCharacter
namespace New

variable {N : ℕ} [NeZero N]

/-- **Zero-free region** for a fixed character: for all large `l`, on `re s ≥ 1 - l⁻²⁵`,
`|s| ≤ e^l` the function `entireL χ` (`L(s, χ)` with the pole removed) does not vanish and its
logarithmic derivative is at most `2 l²⁵`. -/
theorem eventually_norm_logDeriv_entireL_le (χ : DirichletCharacter ℂ N) :
    ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ rexp l →
      entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ 2 * l ^ 25 := by
  have h_eq : entireL χ = χ.entireLFunction := by
    by_cases hχ : χ = 1
    · subst hχ; simp [entireL]
    · simp [entireL, entireLFunction_of_ne_one, hχ]
  rw [h_eq]
  exact χ.eventually_entireLFunction_ne_zero_and_norm_logDeriv_le

end New
