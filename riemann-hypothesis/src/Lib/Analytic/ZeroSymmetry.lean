module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Lib.Speed

/-!
# Dirichlet characters and the primitive characters that induce them

`New.exists_isPrimitive_changeLevel_eq`: every Dirichlet character is induced by a primitive one.
-/

@[expose] public section

open DirichletCharacter

variable {R : Type*} [CommMonoidWithZero R] {N : ℕ} [NeZero N] (χ : DirichletCharacter R N)

/-- Every Dirichlet character `χ` mod `N` (with `N ≥ 1`) is induced by a primitive character `ψ`
mod `M` for some divisor `M ≥ 1` of `N`.

For `R = ℂ` this is a special case of [Strömbergsson, *Analytic Number Theory -- Lecture Notes
Based on Davenport's Book* (§4.6, Lemma 4.21, p. 63)][strombergsson2023]. -/
lemma New.exists_isPrimitive_changeLevel_eq :
    ∃ (M : ℕ) (hM : M ∣ N) (ψ : DirichletCharacter R M),
      NeZero M ∧ IsPrimitive ψ ∧ changeLevel hM ψ = χ :=
  ⟨χ.conductor, χ.conductor_dvd_level, χ.primitiveCharacter, ⟨χ.conductor_ne_zero⟩,
    χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter⟩
