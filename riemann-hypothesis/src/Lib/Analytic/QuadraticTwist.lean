module

public import Lib.General.NumberTheory.ImaginaryQuadraticField
import TauCeti.NumberTheory.LSeries.Quadratic.ZeroFreePrime

/-!
# A prime `d` in a class whose quadratic twists have no zero in a box

Fix a reduced residue class `a` modulo `N` whose primes satisfy `d ≡ 7 mod 8` and `N.Coprime d`,
and a half-plane box `β ≤ re s`, `|im s| ≤ H` with `β > 1/2`. This file wraps
`TauCeti.exists_prime_entireLFunction_legendreTwist_ne_zero` to produce a prime `d` in the class
such that no `L(s, ξ (·/d))`, for `ξ` modulo `N`, vanishes in the box.

Notions from Tau Ceti and from other files:
* `χ.legendreTwist d` (Tau Ceti's `DirichletCharacter.legendreTwist`) is the character `χ (·/d)`
  modulo `N * d`, for `χ` modulo `N` and a prime `d`.
* `New.entireL` is `L(s, χ)` for non-principal `χ`, and `DirichletCharacter.LFunctionTrivChar₁`
  for the principal character.
-/

@[expose] public section

open DirichletCharacter Nat

namespace New

/-- **Choice of the prime.** Let `β > 1/2`, `H` real and `a` an invertible class mod `N` all of
whose primes are `≡ 7 mod 8` and prime to `N`. For some prime `d` of the class no `L(s, ξ (·/d))`,
`ξ` mod `N`, vanishes in `β ≤ re s`, `|im s| ≤ H`. Here `ξ.legendreTwist d` is `ξ (·/d)`, and
`entireL` is `L`, as the twists are not principal. -/
lemma exists_entireL_legendreTwist_ne_zero {N : ℕ} [NeZero N] {β : ℝ} (H : ℝ) {a : ZMod N}
    (hβ : 1 / 2 < β) (ha : IsUnit a)
    (h_class : ∀ d : Primes, ((d : ℕ) : ZMod N) = a → (d : ℕ) % 8 = 7 ∧ N.Coprime d) :
    ∃ d : Primes, ((d : ℕ) : ZMod N) = a ∧ ∀ (ξ : DirichletCharacter ℂ N) (s : ℂ),
      β ≤ s.re → |s.im| ≤ H → entireL (ξ.legendreTwist d) s ≠ 0 := by
  obtain ⟨d, _, hd, hda, _, hne⟩ :=
    TauCeti.exists_prime_entireLFunction_legendreTwist_ne_zero ha
      (fun {d} hd hda ↦ (h_class ⟨d, hd⟩ hda).1) hβ H 0
  refine ⟨⟨d, hd⟩, hda, fun ξ s h_re h_im ↦ ?_⟩
  have : Fact d.Prime := ⟨hd⟩
  have h_eq : entireL (ξ.legendreTwist d) s = (ξ.legendreTwist d).entireLFunction s := by
    by_cases hχ : ξ.legendreTwist d = 1
    · simp [entireL, hχ]
    · simp [entireL, hχ, DirichletCharacter.entireLFunction_of_ne_one hχ]
  rw [h_eq]
  exact hne ξ s h_re h_im

end New
