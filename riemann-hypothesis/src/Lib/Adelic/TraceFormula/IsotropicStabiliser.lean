module

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic
public import Lib.Adelic.Reduction.FirstMinimumShortBases
import TauCeti.LinearAlgebra.Matrix.Charpoly.Inverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.InvariantSubmodule

/-!
# The stabiliser of an isotropic subspace

Let `J` be a nondegenerate hermitian form and `A` an isotropic subspace, spanned by the columns of
a matrix `X`. An isometry that keeps `A ≠ 0` has a reducible characteristic polynomial. If an
isometry keeps `A`, its characteristic polynomial does not change under left multiplication by the
unipotent radical of the stabiliser of `A`.

Notions from other files:
* `U J` is the unitary group of `J`: the invertible matrices `g` with `gᴴ * J * g = J`.
* `dilationGroup X` consists of the pairs `(g, c)` of an isometry and a unit such that
  `g * X = c • X` and `g` is the identity on `A^⊥` modulo its radical. Its members with `c = 1`
  form the unipotent radical.
-/

@[expose] public section

open Matrix Polynomial

namespace New

variable {n : Type*} [Fintype n] [DecidableEq n]

section

variable {E : Type*} [CommRing E]

/-- If `A + B * D = 1`, then `A` acts as the identity on the kernel of `D`. -/
private lemma mul_eq_self_of_add_mul_eq_one {A B D v : Matrix n n E}
    (h_one : A + B * D = 1) (hv : D * v = 0) : A * v = v := by
  calc A * v = (A + B * D) * v := by rw [add_mul, mul_assoc B D, hv, mul_zero, add_zero]
    _ = v := by rw [h_one, one_mul]

/-- If `γ * A = A * r` and `s * A = 0` for an `n × m` matrix `A`, then `γ + A * s` has the
characteristic polynomial of `γ`. In words: `γ` keeps the span of the columns of `A`, and the added
matrix has values in this span and maps it to `0`. -/
lemma charpoly_add_mul_of_mul_eq_zero {m : Type*} [Fintype m] [DecidableEq m]
    {γ : Matrix n n E} {A : Matrix n m E} {r : Matrix m m E} {s : Matrix m n E}
    (h_keeps : γ * A = A * r) (h_zero : s * A = 0) :
    (γ + A * s).charpoly = γ.charpoly := by
  -- The two products of the same two block matrices are block triangular, with the diagonal
  -- blocks `r`, `γ + A * s` and `r`, `γ`.
  have h_left : fromBlocks 1 0 A 1 * fromBlocks r s (-(A * r)) γ
      = fromBlocks r s 0 (γ + A * s) := by simp [fromBlocks_multiply, add_comm]
  have h_right : fromBlocks r s (-(A * r)) γ * fromBlocks 1 0 A 1 = fromBlocks r s 0 γ := by
    simp [fromBlocks_multiply, h_keeps, h_zero]
  have h_eq : r.charpoly * (γ + A * s).charpoly = r.charpoly * γ.charpoly := by
    rw [← charpoly_fromBlocks_zero₂₁ r s, ← charpoly_fromBlocks_zero₂₁ r s, ← h_left, ← h_right,
      charpoly_mul_comm]
  exact r.charpoly_monic.isRegular.left h_eq

variable [StarRing E]

/-- The stabiliser in the unitary group `U J` of the span of the columns of `X`: the isometries
`γ` of `J` with `γ * X = X * r` for some matrix `r`. -/
def spanStabilizer (J X : Matrix n n E) : Subgroup (U J) where
  carrier := {γ : U J | ∃ r : Matrix n n E, γ * X = X * r}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro γ δ ⟨r, hr⟩ ⟨t, ht⟩
    exact ⟨r * t, by
      rw [Subgroup.coe_mul, Units.val_mul, mul_assoc, ht, ← mul_assoc, hr, mul_assoc]⟩
  inv_mem' {γ} hγ := by
    obtain ⟨r, hr⟩ := hγ
    -- The inverse of γ is a polynomial in γ, and the same polynomial in r acts on the columns.
    obtain ⟨p, hp⟩ : (γ : Matrix n n E)⁻¹ ∈ (aeval (R := E) (γ : Matrix n n E)).range :=
      nonsing_inv_mem ⟨Polynomial.X, aeval_X _⟩
    refine ⟨aeval r p, ?_⟩
    rw [Subgroup.coe_inv, ← Matrix.inv_eq_left_inv γ.val.inv_mul, ← hp]
    exact Matrix.aeval_mul_eq_mul_aeval hr p

variable {J X Y : Matrix n n E}

/-- An isometry `γ : U J` lies in `spanStabilizer J X` if and only if
`γ * X = X * r` for some matrix `r`. -/
lemma mem_spanStabilizer {γ : U J} :
    γ ∈ spanStabilizer J X ↔ ∃ r : Matrix n n E, γ * X = X * r := .rfl

/-- If `(ν, 1)` lies in the dilation group of `X`, whose members `(g, c)` satisfy `g * X = c • X`,
then `ν` fixes the columns of `X`. -/
lemma mul_eq_self_of_mem_dilationGroup {ν : U J} (hν : (ν, 1) ∈ dilationGroup X) :
    ν * X = X := by
  obtain ⟨h_dilates, -⟩ := hν
  simpa using h_dilates

/-- If `(ν, 1)` lies in the dilation group of `X`, whose members act as the identity on the
orthogonal of `X` modulo its radical, then `wᴴ J (ν v) = wᴴ J v` for all `v` and `w` orthogonal to
the columns of `X`. -/
lemma gram_mul_eq_of_mem_dilationGroup {ν : U J} (hν : (ν, 1) ∈ dilationGroup X)
    {v w : Matrix n n E} (hv : Xᴴ * (J * v) = 0) (hw : Xᴴ * (J * w) = 0) :
    wᴴ * (J * (ν * v)) = wᴴ * (J * v) := by
  obtain ⟨-, h_gram⟩ := hν
  exact h_gram v w hv hw

/-- An isometry `ν` with `(ν, 1)` in the dilation group of `X` fixes the columns of `X`, so it lies
in the stabiliser of their span. -/
lemma mem_spanStabilizer_of_mem_dilationGroup {ν : U J} (hν : (ν, 1) ∈ dilationGroup X) :
    ν ∈ spanStabilizer J X :=
  mem_spanStabilizer.2 ⟨1, by rw [mul_eq_self_of_mem_dilationGroup hν, mul_one]⟩

/-- For a nondegenerate hermitian form `J`, the columns of `X` span an isotropic subspace `A` and
the columns of `Y` span its orthogonal `A^⊥`. -/
structure IsIsotropicFrame (J X Y : Matrix n n E) : Prop where
  /-- The form is hermitian. -/
  isHermitian : J.IsHermitian
  /-- The form is nondegenerate. -/
  isUnit : IsUnit J
  /-- The subspace `A` is isotropic. -/
  isotropic : Xᴴ * (J * X) = 0
  /-- The columns of `Y` lie in `A^⊥`. -/
  orthogonal : Xᴴ * (J * Y) = 0
  /-- There are matrices `e` and `b` with `Y * e + b * (Xᴴ * J) = 1`. So every `v` in `A^⊥` is
  `Y * (e * v)`, that is, the columns of `Y` span `A^⊥`. -/
  spans : ∃ e b : Matrix n n E, Y * e + b * (Xᴴ * J) = 1

namespace IsIsotropicFrame

variable (h : IsIsotropicFrame J X Y)

include h

/-- In an isotropic frame `(J, X, Y)`, every vector orthogonal to the columns of `X` is a
combination of those of `Y`, with coefficients given by one matrix `e`: `Xᴴ J v = 0` implies
`Y * (e * v) = v`. -/
lemma exists_mul_mul_eq_of_orthogonal_left :
    ∃ e : Matrix n n E, ∀ v : Matrix n n E, Xᴴ * (J * v) = 0 → Y * (e * v) = v := by
  obtain ⟨e, b, h_one⟩ := h.spans
  refine ⟨e, fun v hv ↦ ?_⟩
  have hv' : (Xᴴ * J) * v = 0 := by rw [mul_assoc, hv]
  simpa only [mul_assoc] using mul_eq_self_of_add_mul_eq_one h_one hv'

/-- In an isotropic frame `(J, X, Y)`, every vector orthogonal to the columns of `Y` is a
combination of those of `X`, with coefficients given by one matrix `c`: `Yᴴ J v = 0` implies
`X * (c * v) = v`. -/
lemma exists_mul_mul_eq_of_orthogonal_right :
    ∃ c : Matrix n n E, ∀ v : Matrix n n E, Yᴴ * (J * v) = 0 → X * (c * v) = v := by
  obtain ⟨e, b, h_one⟩ := h.spans
  have h_adjoint : eᴴ * Yᴴ + J * X * bᴴ = 1 := by
    simpa [h.isHermitian.eq] using congrArg conjTranspose h_one
  refine ⟨bᴴ * J, fun v hv ↦ h.isUnit.mul_left_cancel ?_⟩
  have h_one' : J * X * bᴴ + eᴴ * Yᴴ = 1 := by rw [add_comm, h_adjoint]
  simpa only [mul_assoc] using mul_eq_self_of_add_mul_eq_one h_one' hv

/-- In an isotropic frame `(J, X, Y)`, where `X` spans `A` and `Y` spans `A^⊥`, an isometry `γ`
keeps `A` exactly if it maps `A` into the orthogonal of `A^⊥`, because `A = (A^⊥)^⊥`. -/
lemma mem_spanStabilizer_iff {γ : U J} :
    γ ∈ spanStabilizer J X ↔ Yᴴ * (J * (γ * X)) = 0 := by
  refine mem_spanStabilizer.trans ⟨?_, ?_⟩
  · rintro ⟨r, hr⟩
    rw [hr, ← mul_assoc J, ← mul_assoc, gram_eq_zero_symm h.isHermitian h.orthogonal, zero_mul]
  · obtain ⟨c, hc⟩ := h.exists_mul_mul_eq_of_orthogonal_right
    exact fun h_orth ↦ ⟨c * (γ * X), (hc _ h_orth).symm⟩

/-- In an isotropic frame `(J, X, Y)`, where `X` spans `A` and `Y` spans `A^⊥`, an isometry `γ`
that keeps `A` also keeps `A^⊥`: it maps the columns of `Y` into the orthogonal of `A`. -/
lemma orthogonal_mul {γ : U J} (hγ : γ ∈ spanStabilizer J X) :
    Xᴴ * (J * (γ * Y)) = 0 := by
  -- Apply the isometry `γ⁻¹`, which keeps the span, to both arguments of the form.
  let β : U J := γ⁻¹
  obtain ⟨r, hr⟩ : ∃ r : Matrix n n E, β * X = X * r := mem_spanStabilizer.1 (inv_mem hγ)
  calc Xᴴ * (J * (γ * Y)) = ((β : Matrix n n E) * X)ᴴ * J * (β * (γ * Y)) := by
        rw [U.gram_invariant, mul_assoc]
    _ = rᴴ * (Xᴴ * (J * Y)) := by rw [hr]; simp [β, mul_assoc]
    _ = 0 := by rw [h.orthogonal, mul_zero]

/-- In an isotropic frame `(J, X, Y)`, if `(ν, 1)` lies in the dilation group of `X` and `γ` keeps
the span of `X`, then `N = ν - 1` kills `γ * X`, maps the whole space into `A^⊥` (`Xᴴ J N = 0`),
and maps `γ * Y` into `A` (`Yᴴ J (N * (γ * Y)) = 0`). -/
private lemma radical_sub_one_filtration {ν γ : U J}
    (hν : (ν, 1) ∈ dilationGroup X) (hγ : γ ∈ spanStabilizer J X) :
    ((ν : Matrix n n E) - 1) * (γ * X) = 0 ∧
      Xᴴ * (J * ((ν : Matrix n n E) - 1)) = 0 ∧
      Yᴴ * (J * (((ν : Matrix n n E) - 1) * (γ * Y))) = 0 := by
  obtain ⟨r, hr⟩ : ∃ r : Matrix n n E, γ * X = X * r := mem_spanStabilizer.1 hγ
  have h_fix : (ν : Matrix n n E) * X = X := mul_eq_self_of_mem_dilationGroup hν
  have h_kills : ((ν : Matrix n n E) - 1) * (γ * X) = 0 := by
    simp [hr, sub_mul, ← mul_assoc, h_fix]
  have h_gram : Xᴴ * J * (ν : Matrix n n E) = Xᴴ * J := by
    simpa only [h_fix, mul_one] using U.gram_invariant ν X (1 : Matrix n n E)
  have h_into_perp : Xᴴ * (J * ((ν : Matrix n n E) - 1)) = 0 := by
    simp [← mul_assoc, mul_sub, h_gram]
  have h_perp_into : Yᴴ * (J * (((ν : Matrix n n E) - 1) * (γ * Y))) = 0 := by
    rw [sub_mul, one_mul, mul_sub, mul_sub,
      gram_mul_eq_of_mem_dilationGroup hν (h.orthogonal_mul hγ) h.orthogonal, sub_self]
  exact ⟨h_kills, h_into_perp, h_perp_into⟩

/-- In an isotropic frame `(J, X, Y)`, if an isometry `γ` keeps the span of `X` and a matrix `N`
kills `γ * X`, maps the whole space into `A^⊥` (`Xᴴ J N = 0`), and maps `γ * Y` into `A`
(`Yᴴ J (N * (γ * Y)) = 0`), then `γ + N * γ` has the same characteristic polynomial as `γ`. -/
private lemma charpoly_add_mul_of_filtration {γ : U J} (hγ : γ ∈ spanStabilizer J X)
    {N : Matrix n n E} (h_kills : N * (γ * X) = 0) (h_into_perp : Xᴴ * (J * N) = 0)
    (h_perp_into : Yᴴ * (J * (N * (γ * Y))) = 0) :
    ((γ : Matrix n n E) + N * γ).charpoly = (γ : Matrix n n E).charpoly := by
  -- With the projection `Y * e` on `A^⊥` and `P = 1 - Y * e`, add `N γ` to `γ` in two steps: first
  -- `N γ P`, which maps into `A^⊥` and kills `A^⊥`, then `N γ Y e`, which maps into `A` and kills
  -- `A`.
  obtain ⟨e, he⟩ := h.exists_mul_mul_eq_of_orthogonal_left
  obtain ⟨c, hc⟩ := h.exists_mul_mul_eq_of_orthogonal_right
  obtain ⟨r, hr⟩ : ∃ r : Matrix n n E, γ * X = X * r := mem_spanStabilizer.1 hγ
  set P : Matrix n n E := 1 - Y * e with hP
  have hP_perp {v : Matrix n n E} (hv : Xᴴ * (J * v) = 0) : P * v = 0 := by
    rw [hP, sub_mul, one_mul, mul_assoc, he v hv, sub_self]
  -- The first step, from `γ` to `δ`.
  set δ : Matrix n n E := γ + Y * (e * (N * (γ * P))) with hδ
  have h_first : δ.charpoly = (γ : Matrix n n E).charpoly := by
    have h_keeps : γ * Y = Y * (e * (γ * Y)) := (he _ (h.orthogonal_mul hγ)).symm
    have h_zero : e * (N * (γ * P)) * Y = 0 := by simp [mul_assoc, hP_perp h.orthogonal]
    exact charpoly_add_mul_of_mul_eq_zero h_keeps h_zero
  -- The second step, from `δ` to `γ + N * γ`.
  have h_second : (δ + X * (c * (N * (γ * Y)) * e)).charpoly = δ.charpoly := by
    have h_keeps : δ * X = X * r := by simp [hδ, add_mul, mul_assoc, hP_perp h.isotropic, hr]
    have h_zero : c * (N * (γ * Y)) * e * X = 0 := by
      simp only [mul_assoc, he X h.isotropic, h_kills, mul_zero]
    exact charpoly_add_mul_of_mul_eq_zero h_keeps h_zero
  have h_sum : δ + X * (c * (N * (γ * Y)) * e) = (γ : Matrix n n E) + N * γ := by
    have h_perp : Xᴴ * (J * (N * (γ * P))) = 0 := by
      rw [← mul_assoc J, ← mul_assoc, h_into_perp, zero_mul]
    have h_part : X * (c * (N * (γ * Y)) * e) = N * (γ * Y) * e := by
      rw [← mul_assoc X, hc _ h_perp_into]
    rw [hδ, he _ h_perp, h_part, hP]
    noncomm_ring
  rw [← h_first, ← h_second, h_sum]

/-- In an isotropic frame `(J, X, Y)` (a nondegenerate hermitian `J`, the columns of `X` spanning
an isotropic subspace `A` and those of `Y` its orthogonal `A^⊥`), let the isometry `γ` keep `A`
and let the isometry `ν` lie in the unipotent radical of the stabiliser of `A`, that is, `(ν, 1)`
is in the dilation group of `X`: `ν` fixes `A` and is the identity on `A^⊥` modulo `A`. Then
`ν * γ` has the characteristic polynomial of `γ`. -/
lemma charpoly_radical_mul {ν γ : U J}
    (hν : (ν, 1) ∈ dilationGroup X) (hγ : γ ∈ spanStabilizer J X) :
    ((ν * γ : U J) : Matrix n n E).charpoly = (γ : Matrix n n E).charpoly := by
  -- The matrix `N = ν - 1` maps the space into `A^⊥`, `A^⊥` into `A` and `A` to `0`, so adding
  -- `N * γ` to `γ` preserves the characteristic polynomial.
  obtain ⟨h_kills, h_into_perp, h_perp_into⟩ := h.radical_sub_one_filtration hν hγ
  have h_eq : ((ν * γ : U J) : Matrix n n E) =
      (γ : Matrix n n E) + ((ν : Matrix n n E) - 1) * γ := by
    rw [Subgroup.coe_mul, Units.val_mul, sub_mul, one_mul, add_sub_cancel]
  rw [h_eq]
  exact h.charpoly_add_mul_of_filtration hγ h_kills h_into_perp h_perp_into

end IsIsotropicFrame

end

section

variable {E : Type*} [Field E] [StarRing E] {J X Y : Matrix n n E}

namespace IsIsotropicFrame

variable (h : IsIsotropicFrame J X Y) (hX : X ≠ 0)

include h hX

/-- In an isotropic frame `(J, X, Y)` with `X ≠ 0`, an isometry that keeps the isotropic subspace
spanned by the columns of `X` has a reducible characteristic polynomial. -/
lemma not_irreducible_charpoly {γ : U J} (hγ : γ ∈ spanStabilizer J X) :
    ¬Irreducible (γ : Matrix n n E).charpoly := by
  have : Nontrivial (Matrix n n E) := ⟨X, 0, hX⟩
  obtain ⟨r, hr⟩ := hγ
  refine Matrix.not_irreducible_charpoly_of_isotropic h.isUnit.ne_zero
    (W := LinearMap.range X.mulVecLin)
    (fun h0 ↦ hX (Matrix.toLin'.injective ((LinearMap.range_eq_bot.mp h0).trans (map_zero _).symm)))
    (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      simp [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h.isotropic])
    (by rintro _ ⟨x, rfl⟩; exact ⟨r *ᵥ x, by simp [mulVec_mulVec, hr]⟩)

end IsIsotropicFrame

end

end New
