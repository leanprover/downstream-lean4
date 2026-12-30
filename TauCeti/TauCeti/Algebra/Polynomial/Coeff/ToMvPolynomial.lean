/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Coefficient vectors under variable embeddings

The embedding `Polynomial.toMvPolynomial i` reindexes the native coefficient vector
by sending an exponent `n` to the multivariate exponent `Finsupp.single i n`.
This description lets coefficient constructions commute with placement in one coordinate.
In particular, the partial degree of the placed polynomial in `Xᵢ` is its natural degree, and its
exponents are the `Finsupp.single i n` with `n` an exponent of `p`
(`Polynomial.mem_support_toMvPolynomial`). The rewrite `Polynomial.aeval_X_eq_toMvPolynomial`
turns evaluation at a variable `Xᵢ` into this placement.
-/

public section

namespace Polynomial

variable {R σ : Type*} [CommSemiring R]

/-- Evaluating a polynomial at the variable `Xᵢ` places it in the coordinate `Xᵢ`. -/
theorem aeval_X_eq_toMvPolynomial (p : Polynomial R) (i : σ) :
    aeval (MvPolynomial.X i) p = p.toMvPolynomial i :=
  rfl

/-- Placement in one coordinate reindexes the native coefficient vector by the
corresponding single-coordinate exponent embedding. -/
theorem coeff_toMvPolynomial_eq_embDomain (p : Polynomial R) (i : σ) :
    AddMonoidAlgebra.coeff (p.toMvPolynomial i) =
      p.coeff.embDomain ⟨Finsupp.single i, Finsupp.single_injective i⟩ := by
  classical
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [_root_.map_add, AddMonoidAlgebra.coeff_add, Finsupp.embDomain_add, hp, hq]
  | monomial n c =>
    rw [Polynomial.coeff_monomial, Finsupp.embDomain_single]
    simp [← Polynomial.C_mul_X_pow_eq_monomial, MvPolynomial.C_mul_X_pow_eq_monomial,
      ← MvPolynomial.single_eq_monomial, AddMonoidAlgebra.coeff_single]

/-- An exponent of the placed polynomial is `Finsupp.single i e` for an exponent `e` of `p`. -/
theorem mem_support_toMvPolynomial {p : Polynomial R} {i : σ} {c : σ →₀ ℕ} :
    c ∈ (p.toMvPolynomial i).support ↔ ∃ e ∈ p.support, Finsupp.single i e = c := by
  classical
  simp only [support_toMvPolynomial, Finset.mem_image]

end Polynomial
