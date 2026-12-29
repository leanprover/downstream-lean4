module

public import Lib.Adelic.AutomorphicForms.SmoothAlgebraicForms
public import Lib.Weil.Periods.Grading
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.EvenGluedBasis
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.OddGluedBasis

/-!
# Graded lattices, unimodular bases and admissible coefficients

This file provides lattice and coefficient tools for the computations at the finite places of the
seesaw. A grading (`New.Grading`) presents a hermitian space `V` as `X` plus a string of `s` basis
vectors, and `New.gradedLatticeBasis` is an explicit basis of a lattice in it, unimodular when
`N = π π̄`. It also defines integrality away from `q` (`New.Seesaw.integralAway`), admissible
coefficient families (`New.Seesaw.IsAdmissibleCoeffs`), and translation groups with prescribed
denominators.

The integrality lemmas above a prime `l` and the calculus of admissible combinations of translates
(`New.Seesaw.IsAdmissibleCombination`, moved vacua, and values of `V.schrodingerOp`) are in
`New.UpperBound.Seesaw.AdmissibleCalculus`.

## Main definitions and results

* `New.Seesaw.integralAway`, `New.Seesaw.IsAdmissibleCoeffs`: complex numbers integral away from
  `n`, and finite families of coefficients with bounded denominator and, on demand, bounded size.
* `New.Seesaw.weightedTranslations`, `New.Seesaw.translations`: finite adelic vectors with given
  denominators away from `q`. They index the translates that may occur in a combination.
* `New.Seesaw.isUnimodular_gradedLatticeBasis_gram`: if `N = π π̄`, the Gram matrix of
  `New.gradedLatticeBasis` is hermitian and invertible over every subring.
* `New.Seesaw.exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix`: for `N > 0` the form is
  congruent over `ℂ` to a diagonal of signs, `(s + 1) / 2` of them negative.

Notions from other files:
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with
  xᴴJx equal to the diagonal matrix of its signs at the infinite places and 1 at the finite places.
* `New.gradedGram e N`: the Gram matrix of X plus a string of length s: the identity on X; string
  vectors a, b with a + b = s − 1 pair to 1, or to −N if a = b.

## Relation to the literature

See `New.UpperBound.Seesaw.SeesawIdentity` for related work. See
`Lib.ClassField.Global.CMSplittingCharacters` for sources.
-/

@[expose] public section

noncomputable section

/-!
## Lattices of graded spaces and admissible coefficients

* `New.Seesaw.IsSplitSquarefree`: `N = π π̄`, where `π` is a uniformiser at the places of `P` and a
  unit elsewhere, and no place of `P` has its conjugate in `P`.

Valuations `v` are multiplicative: `v x ≤ 1` means integral, and `exp (-1)` is the value at a
uniformiser.
-/

section LatticeAndTorsionDefs

open Matrix Valued

namespace New

variable {E R X' ι : Type*} [DecidableEq X'] [Field E] [CMType E] [Fintype ι]
  [DecidableEq ι] {ε : ι → ℤˣ} {s : ℕ} {N : E} [CommRing R] [StarRing R] {V : Space E ι ε}

/-- A basis matrix (the basis vectors are its columns), for `X = X' ⊕ Unit` and a string of `s`
vectors, indexed by `ι` through `e`; write `π̄ = star π` and `ā = star a`. For odd `s`: the vectors
of `X'` are unchanged, the last vector `y` of `X` is replaced by `y / π̄ + u z / (π π̄)` with `z`
the middle vector of the string, and each string vector is multiplied by `u`. For even `s`:
diagonal, `1` on `X`, `u a⁻¹` on the first half of the string and `u ā` on the second half. -/
def gradedLatticeBasis (e : (X' ⊕ Unit) ⊕ Fin s ≃ ι) (a π : Rˣ) (u : unitary R) : Matrix ι ι R :=
  reindex e e
    (fromBlocks (if Odd s then diagonal (1 ⊕ᵥ fun _ : Unit ↦ ((star π)⁻¹ : Rˣ).val) else 1) 0
      (of fun b : Fin s ↦
        0 ⊕ᵥ fun _ : Unit ↦ if b = b.rev then (u : R) * ((star π * π)⁻¹ : Rˣ).val else 0)
      (diagonal fun b : Fin s ↦
        (u : R) * if Odd s then 1 else if 2 * (b : ℕ) < s then (a⁻¹ : Rˣ).val else star (a : R)))

/-- Let `Y` present the hermitian space `V` as `X' ⊕ Unit` plus a string of `s` vectors. The
condition says that the finite frame `V.xFin` spans the same `Ô`-lattice as the basis
`New.gradedLatticeBasis Y.indexEquiv a π u`: the two differ by some `k` in `GL(Ô)`. -/
def Grading.SpansLattice (Y : Grading V N (X' ⊕ Unit) s) (a π : (𝔸f E)ˣ) (u : unitary (𝔸f E)) :
    Prop :=
  ∃ k ∈ intGL ι (Ô E), V.xFin.val = gradedLatticeBasis Y.indexEquiv a π u * k.val

namespace Seesaw

/-- The subring of complex numbers whose image under every ring homomorphism `ℂ → ℂ_l` is
integral (has norm at most `1`), for every prime `l` coprime to `n`. -/
def integralAway (n : ℕ) : Subring ℂ where
  carrier := {z : ℂ | ∀ (l : ℕ) [Fact l.Prime], l.Coprime n → ∀ ι : ℂ →+* ℂ_[l], ‖ι z‖ ≤ 1}
  mul_mem' hx hy l _ hl ι := by
    simpa only [map_mul, norm_mul] using
      (mul_le_of_le_one_left (norm_nonneg _) (hx l hl ι)).trans (hy l hl ι)
  one_mem' := by simp only [Set.mem_ofPred_eq, map_one, norm_one, le_refl, implies_true]
  add_mem' hx hy l _ hl ι := by
    grw [map_add, IsUltrametricDist.norm_add_le_max, hx l hl ι, hy l hl ι, max_self]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero, norm_zero, zero_le_one, implies_true]
  neg_mem' := by simp only [Set.mem_ofPred_eq, map_neg, norm_neg, imp_self, implies_true]

/-- The conditions on finitely supported coefficients `r`: the support lies in `A`, each `d * r x`
is integral away from `n` (`New.Seesaw.integralAway`) and, if `p` holds, `∑ ‖σ (r x)‖ ≤ B` for
all automorphisms `σ` of `ℂ`. -/
structure IsAdmissibleCoeffs {X : Type*} (A : Set X) (n d : ℕ) (p : Prop) (B : ℝ) (r : X →₀ ℂ) :
    Prop where
  /-- The points with a nonzero coefficient lie in `A`. -/
  support_subset : ∀ x ∈ r.support, x ∈ A
  /-- Every coefficient, multiplied by `d`, is integral away from `n`. -/
  integral (x : X) : d * r x ∈ integralAway n
  /-- If `p` holds, then for every field automorphism `σ` of `ℂ` the sum of the absolute values of
  the `σ`-conjugates of the coefficients is at most `B`. -/
  sum_norm_le : p → ∀ σ : ℂ ≃+* ℂ, r.sum (fun (_ : X) (c : ℂ) ↦ ‖σ c‖) ≤ B

section

variable {E : Type*} [Field E] [NumberField E]

/-- The group of finite adelic vectors `x` such that `d i * x i` is integral at every place `w` not
dividing `q`, for every index `i`. There is no condition at the places dividing `q`. -/
def weightedTranslations (q : ℕ) (d : ι → 𝔸f E) : AddSubgroup (ι → 𝔸f E) :=
  weightedIntegralBox (fun w ↦ ↑q ∉ w.asIdeal) d

/-- The group of finite adelic vectors `x` indexed by `ι` such that `d * x i` is integral at every
place `w` not dividing `q`, for every index `i`. -/
abbrev translations (ι : Type*) (q : ℕ) (d : 𝔸f E) : AddSubgroup (ι → 𝔸f E) :=
  weightedTranslations (E := E) q fun _ : ι ↦ d

end

open scoped Classical in
/-- The element `N` of `E` factors as `π π̄` for the finite idele `π`, which is a uniformiser at the
places of `P` and a unit at all other places, and no place of `P` has its conjugate in `P`. -/
structure IsSplitSquarefree (P : Finset (FinPlace E)) (N : E) (π : (𝔸f E)ˣ) : Prop where
  /-- In the finite adeles `N = π π̄`. -/
  algebraMap_eq_mul_star : algebraMap E (𝔸f E) N = π * star (π : 𝔸f E)
  /-- The idele `π` is a uniformiser at the places of `P` and a unit at the others. -/
  v_apply (w : FinPlace E) : v ((π : 𝔸f E) w) = if w ∈ P then WithZero.exp (-1) else 1
  /-- No place of `P` has its conjugate in `P`. -/
  star_notMem : ∀ w ∈ P, star w ∉ P

end Seesaw

end New

end LatticeAndTorsionDefs

/-!
## A unimodular lattice basis and the signature of the graded Gram matrix

`New.gradedGram e N` is the Gram matrix of `X ⊕ Unit` (identity) plus a string of length `s`
(antidiagonal, with `-N` in the middle if `s` is odd), and `New.gradedLatticeBasis` is a basis of
a lattice in this space.
-/

namespace New.Seesaw

open Matrix Fintype Exchange

variable {R X ι : Type _} [DecidableEq X] {s N : ℕ} [CommRing R]

/-- A form on `X ⊕ Unit` plus a string of `s` vectors, by blocks: identity on `X`; string vectors
paired antidiagonally to `1`, with `-p` in the middle; for odd `s` the vector of `Unit` has norm
`q` and pairs to `-1` with the middle vector (for even `s` it is a unit vector orthogonal to the
string). -/
def gluedGram {K : Type*} [CommRing K] (p q : K) :
    Matrix ((X ⊕ Unit) ⊕ Fin s) ((X ⊕ Unit) ⊕ Fin s) K :=
  let C : Matrix (X ⊕ Unit) (Fin s) K := of (0 ⊕ᵥ fun _ b ↦ if b = b.rev then -1 else 0)
  fromBlocks (diagonal (1 ⊕ᵥ fun _ : Unit ↦ if Odd s then q else 1)) C Cᵀ
    (of fun b c ↦ if b = c.rev then (if b = c then -p else 1) else 0)

/-- For odd `s`, the reversal `c ↦ s - 1 - c` of `Fin s` fixes exactly the middle index. -/
lemma eq_rev_iff_of_odd (hs : Odd s) (c : Fin s) : c = c.rev ↔ c = ⟨s / 2, by grind⟩ := by
  rcases hs with ⟨k, rfl⟩
  have hc : (c : ℕ) < 2 * k + 1 := c.isLt
  rw [Fin.ext_iff, Fin.ext_iff, Fin.val_rev]
  dsimp only
  omega

/-- For even `s`, the reversal `c ↦ s - 1 - c` of `Fin s` has no fixed point. -/
lemma ne_rev_of_not_odd (hs : ¬ Odd s) (c : Fin s) : c ≠ c.rev := by
  obtain ⟨k, rfl⟩ := Nat.not_odd_iff_even.mp hs
  intro h
  rw [Fin.ext_iff, Fin.val_rev] at h
  omega

/-- A ring homomorphism carries `gluedGram p q` to the form with parameters `(f p, f q)`. -/
lemma map_gluedGram {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (p q : K) :
    (gluedGram p q).map f = gluedGram (X := X) (s := s) (f p) (f q) := by
  ext ((i | i) | b) ((j | j) | c) <;>
    simp only [gluedGram, transpose_of, map_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, diagonal_apply, of_apply, Function.swap,
      Sum.inl.injEq, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.zero_apply, apply_ite f,
      map_one, map_zero, map_neg, reduceCtorEq]

/-- On the two middle coordinates of an odd string the Gram matrix acts by the block
`[[q, -1], [-1, -p]]`. On the rest of the string it acts by reversal. -/
private lemma gluedGram_mulVec_apply [Fintype X] {K : Type*} [CommRing K] (p q : K)
    (v : ((X ⊕ Unit) ⊕ Fin s) → K) (i : (X ⊕ Unit) ⊕ Fin s) :
    (gluedGram p q *ᵥ v) i = match i with
      | .inl (.inl x) => v (.inl (.inl x))
      | .inl (.inr _) => if h : Odd s then
          q * v (.inl (.inr ())) - v (.inr ⟨s / 2, by obtain ⟨k, rfl⟩ := h; omega⟩)
        else v (.inl (.inr ()))
      | .inr b => if b = b.rev then -v (.inl (.inr ())) - p * v (.inr b) else v (.inr b.rev) := by
  classical
  rcases i with (x | ⟨⟩) | b
  all_goals simp [gluedGram, mulVec_apply, dotProduct, sum_sum_type, Function.swap,
    diagonal, ite_mul]
  · by_cases hs : Odd s
    · simp [hs, eq_rev_iff_of_odd hs, sub_eq_add_neg]
    · simp [hs, ne_rev_of_not_odd hs]
  · have rev (c : Fin s) : b = c.rev ↔ c = b.rev := by rw [eq_comm, Fin.rev_eq_iff]
    by_cases h : b = b.rev
    · simp [rev, ← h, sub_eq_add_neg]
    · simp [rev, h]

/-- The matrices `gluedGram p 0` and `gluedGram 0 p` multiply to `1`. -/
lemma gluedGram_mul_eq_one [Fintype X] {K : Type*} [CommRing K] (p : K) :
    gluedGram (X := X) (s := s) p 0 * gluedGram 0 p = 1 := by
  classical
  refine ext_iff_mulVec.2 fun v ↦ funext fun i ↦ ?_
  rw [← mulVec_mulVec, one_mulVec]
  rcases i with (x | ⟨⟩) | b
  · simp only [gluedGram_mulVec_apply]
  · by_cases hs : Odd s
    · let m : Fin s := ⟨s / 2, by obtain ⟨k, rfl⟩ := hs; omega⟩
      have hm : m = m.rev := (eq_rev_iff_of_odd hs m).2 rfl
      simp only [gluedGram_mulVec_apply, dite_eq_left hs,
        show (⟨s / 2, _⟩ : Fin s) = m from rfl, hm.symm,
        ↓reduceIte, zero_mul, zero_sub, sub_zero, neg_neg]
    · simp [gluedGram_mulVec_apply, hs]
  · by_cases h : b = b.rev
    · have hs : Odd s := by_contra fun hn ↦ ne_rev_of_not_odd hn b h
      have hb := (eq_rev_iff_of_odd hs b).1 h
      simp only [gluedGram_mulVec_apply, ite_eq_left h, dite_eq_left hs, ← hb, zero_mul, sub_zero]
      ring
    · simp [gluedGram_mulVec_apply, h, Ne.symm h]

/-- A ring homomorphism carries the graded Gram matrix with parameter `r` to the one with `f r`. -/
lemma map_gradedGram (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*} [CommRing S] (f : S →+* R) (r : S) :
    (gradedGram e r).map f = gradedGram e (f r) := by
  simp only [gradedGram, ← ext_iff, map_apply, submatrix_apply, reindex_equiv e,
    Equiv.symm_apply_apply, Sum.forall, fromBlocks_apply₁₁, Matrix.one_apply, apply_ite f,
    map_one, map_zero, implies_true, and_self, fromBlocks_apply₁₂, Matrix.zero_apply,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, map_neg]

/-- The image of the graded Gram matrix `New.gradedGram e N`, with `N` a natural number, under a
ring homomorphism `f` into a star ring is hermitian. -/
lemma isHermitian_map_gradedGram_natCast (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*} [CommRing S]
    [StarRing R] (f : S →+* R) :
    ((gradedGram e (N : S)).map f).IsHermitian := by
  -- The blocks are `1`, `0`, `0` and a symmetric matrix with entries fixed by `star`.
  rw [map_gradedGram, map_natCast]
  refine (isHermitian_one.fromBlocks (by simp) (.ext fun b c ↦ ?_)).submatrix e.symm
  have h_rev : c = b.rev ↔ b = c.rev := by rw [eq_comm, Fin.rev_eq_iff]
  have h_eq : c = b ↔ b = c := eq_comm
  change star (if c = b.rev then (if c = b then -(N : R) else 1) else 0) =
    if b = c.rev then (if b = c then -(N : R) else 1) else 0
  simp only [h_rev, h_eq, apply_ite star, star_neg, star_natCast, star_one, star_zero]

/-- Rewrite `New.gradedGram e r` as a reindexing of `TauCeti.gradedGram`. -/
private lemma gradedGram_eq_reindex_tauCeti (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) (r : R) :
    gradedGram e r = reindex e e (TauCeti.gradedGram (X ⊕ Unit) s r) := by
  rw [gradedGram, gradedBlocks, reindex_apply]
  congr 1
  ext (x | a) (y | b)
  · simp
  · simp
  · simp
  · have hrev : a = b.rev ↔ a.rev = b := by rw [← Fin.rev_eq_iff, eq_comm]
    simp [hrev]

variable [Fintype ι]

/-- Let `e` index `X ⊕ Unit` and a string of `s` vectors by `ι`. Let `J = New.gradedGram e N` be the
form that is the identity on `X ⊕ Unit` and pairs string vectors `b` and `s - 1 - b` to `1`, or to
`-N` if they are equal, carried from `S` to the star ring `R` by `f`; write `π̄ = star π` and
`ā = star a`. The columns of `B = New.gradedLatticeBasis e a π u` are the basis vectors, changed as
follows. For odd `s`, the string vectors are multiplied by `u` and the vector `y` of `Unit` becomes
`y / π̄ + u z / (π π̄)`, with `z` the middle string vector. For even `s`, the first half of the
string is multiplied by `u a⁻¹` and the second half by `u ā`. If `N = π π̄` in `R`, then `Bᴴ J B`
is `gluedGram N 0`, reindexed by `e`. It agrees with `J` except that, for odd `s`, the vector of
`Unit` has norm `0` and pairs to `-1` with the middle vector. -/
lemma gram_gradedLatticeBasis_eq_gluedGram
    (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*} [CommRing S]
    [StarRing R] {f : S →+* R} (a : Rˣ) {π : Rˣ} (u : unitary R)
    (hN : f (N : S) = π * star (π : R)) :
    (gradedLatticeBasis e a π u)ᴴ * (gradedGram e (N : S)).map f * gradedLatticeBasis e a π u =
      reindex e e (gluedGram (N : R) 0) := by
  let : Fintype X := Fintype.ofInjective (e ∘ Sum.inl ∘ Sum.inl)
    ((e.injective.comp Sum.inl_injective).comp Sum.inl_injective)
  rw [map_natCast] at hN
  rw [map_gradedGram, map_natCast, gradedGram_eq_reindex_tauCeti]
  rcases Nat.even_or_odd' s with ⟨r, rfl | rfl⟩
  · have hnot : ¬ Odd (2 * r) := Nat.not_odd_iff_even.mpr (even_two_mul r)
    have hbasis : gradedLatticeBasis e a π u =
        reindex e e (TauCeti.evenGluedBasis (X := X ⊕ Unit) r u a).val := by
      simp only [gradedLatticeBasis, reindex_apply]
      congr 1
      ext (x | b) (y | c)
      · simp [hnot, diagonal_apply, Matrix.one_apply]
      · simp
      · rcases y with y | ⟨⟩ <;> simp [ne_rev_of_not_odd hnot]
      · simp [hnot, diagonal_apply]
    have hglued : gluedGram (X := X) (s := 2 * r) (N : R) 0 =
        TauCeti.gradedGram (X ⊕ Unit) (2 * r) (N : R) := by
      ext (x | b) (y | c)
      · rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩ <;>
          simp [gluedGram, hnot, diagonal_apply, Matrix.one_apply]
      · rcases x with x | ⟨⟩ <;> simp [gluedGram, ne_rev_of_not_odd hnot]
      · rcases y with y | ⟨⟩ <;> simp [gluedGram, Function.swap, ne_rev_of_not_odd hnot]
      · have hrev : b = c.rev ↔ b.rev = c := by rw [← Fin.rev_eq_iff, eq_comm]
        simp [gluedGram, hrev]
    rw [hbasis, hglued]
    simp only [reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv,
      TauCeti.conjTranspose_evenGluedBasis_mul_gradedGram_mul]
  · have hodd : Odd (2 * r + 1) := ⟨r, rfl⟩
    let B : Matrix ((X ⊕ Unit) ⊕ Fin (2 * r + 1)) ((X ⊕ Unit) ⊕ Fin (2 * r + 1)) R :=
      fromBlocks (if Odd (2 * r + 1) then diagonal (1 ⊕ᵥ fun _ : Unit ↦ ((star π)⁻¹ : Rˣ).val)
          else 1) 0
        (of fun b : Fin (2 * r + 1) ↦
          0 ⊕ᵥ fun _ : Unit ↦ if b = b.rev then (u : R) * ((star π * π)⁻¹ : Rˣ).val else 0)
        (diagonal fun b : Fin (2 * r + 1) ↦
          (u : R) * if Odd (2 * r + 1) then 1 else
            if 2 * (b : ℕ) < 2 * r + 1 then (a⁻¹ : Rˣ).val else star (a : R))
    have hmid : 2 * r - r = r := by omega
    have hsub (a b : Fin r) : 2 * r - (a : ℕ) = 2 * r - b ↔ (a : ℕ) = b := by omega
    have hsub_ne (a b : Fin r) : (a : ℕ) ≠ 2 * r - b := by omega
    have hsub_ne' (a b : Fin r) : 2 * r - (a : ℕ) ≠ b := by omega
    have hsub_sub (b : Fin r) : 2 * r - (2 * r - (b : ℕ)) = b := by omega
    have hr_ne (b : Fin r) : r ≠ (b : ℕ) := by omega
    have hne_r (b : Fin r) : (b : ℕ) ≠ r := by omega
    have hsub_ne_r (b : Fin r) : 2 * r - (b : ℕ) ≠ r := by omega
    have hr_ne_sub (b : Fin r) : r ≠ 2 * r - (b : ℕ) := by omega
    have hbasis : reindex (TauCeti.oddGluedIndexEquiv X r) (TauCeti.oddGluedIndexEquiv X r) B =
        TauCeti.oddGluedBasis (X := X) r u π := by
      ext (a₁ | (x | i) | b₁) (a₂ | (y | j) | b₂) <;>
        (try fin_cases i) <;> (try fin_cases j) <;>
        simp [B, hodd, reindex_apply, diagonal_apply, Matrix.one_apply, Fin.ext_iff, Fin.val_rev,
          Units.coe_star_inv, _root_.mul_inv_rev, hmid, hsub, hsub_ne, hsub_ne', hsub_sub, hr_ne,
          hne_r, hsub_ne_r, hr_ne_sub]
    have hglued : reindex (TauCeti.oddGluedIndexEquiv X r) (TauCeti.oddGluedIndexEquiv X r)
          (gluedGram (X := X) (s := 2 * r + 1) (N : R) 0) =
        TauCeti.oddGluedGram (X := X) r (N : R) := by
      ext (a₁ | (x | i) | b₁) (a₂ | (y | j) | b₂) <;>
        (try fin_cases i) <;> (try fin_cases j) <;>
        simp [gluedGram, hodd, reindex_apply, diagonal_apply, Matrix.one_apply, Function.swap,
          Fin.ext_iff, Fin.val_rev, hmid, hsub, hsub_ne, hsub_ne', hsub_sub, hr_ne, hne_r,
          hsub_ne_r, hr_ne_sub]
    have hmul : (reindex (TauCeti.oddGluedIndexEquiv X r) (TauCeti.oddGluedIndexEquiv X r) B)ᴴ *
          reindex (TauCeti.oddGluedIndexEquiv X r) (TauCeti.oddGluedIndexEquiv X r)
            (TauCeti.gradedGram (X ⊕ Unit) (2 * r + 1) (N : R)) *
          reindex (TauCeti.oddGluedIndexEquiv X r) (TauCeti.oddGluedIndexEquiv X r) B =
        reindex (TauCeti.oddGluedIndexEquiv X r) (TauCeti.oddGluedIndexEquiv X r)
          (gluedGram (X := X) (s := 2 * r + 1) (N : R) 0) := by
      rw [hbasis, TauCeti.reindex_gradedGram_oddGlued, hglued, hN,
        TauCeti.conjTranspose_oddGluedBasis_mul_mul]
    have hinner : Bᴴ * TauCeti.gradedGram (X ⊕ Unit) (2 * r + 1) (N : R) * B =
        gluedGram (X := X) (s := 2 * r + 1) (N : R) 0 := by
      apply (reindex (TauCeti.oddGluedIndexEquiv X r) (TauCeti.oddGluedIndexEquiv X r)).injective
      simpa only [reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv] using hmul
    simpa only [gradedLatticeBasis, reindex_apply, conjTranspose_submatrix,
      submatrix_mul_equiv] using congrArg (reindex e e) hinner

variable [DecidableEq ι]

/-- Let `e` index `X ⊕ Unit` and a string of `s` vectors by `ι`. Let `J = New.gradedGram e N` be the
form that is the identity on `X ⊕ Unit` and pairs string vectors `b` and `s - 1 - b` to `1`, or to
`-N` if they are equal, carried from `S` to the star ring `R` by `f`. For units `a`, `π` and a
unitary `u` of `R`, the columns of `B = New.gradedLatticeBasis e a π u` are the basis vectors,
changed as follows. For odd `s`, the string vectors are multiplied by `u` and the vector `y` of
`Unit` becomes `y / π̄ + u z / (π π̄)`, with `z` the middle string vector. For even `s`, the first
half of the string is multiplied by `u a⁻¹` and the second half by `u ā`. If `N = π π̄` in `R`,
then `Bᴴ J B` is unimodular over every subring `O` of `R`: it is hermitian and lies in `GL(O)`. -/
lemma isUnimodular_gradedLatticeBasis_gram
    {s N : ℕ} (e : (X ⊕ Unit) ⊕ Fin s ≃ ι) {S : Type*}
    {O : Subring R} [CommRing S] [StarRing R] {f : S →+* R} {a π : Rˣ} {u : unitary R}
    (hN : f (N : S) = π * star (π : R)) :
    IsUnimodular O ((gradedLatticeBasis e a π u)ᴴ * (gradedGram e (N : S)).map f *
      gradedLatticeBasis e a π u) := by
  let : Fintype X := Fintype.ofInjective (e ∘ Sum.inl ∘ Sum.inl)
    ((e.injective.comp Sum.inl_injective).comp Sum.inl_injective)
  -- The Gram matrix is `gluedGram N 0`, reindexed by `e`; it and its inverse `gluedGram 0 N` have
  -- entries in `O`.
  let B : Matrix ι ι R := gradedLatticeBasis e a π u
  let J : Matrix ι ι R := (gradedGram e (N : S)).map f
  let H (p q : O) : Matrix ι ι O := reindex e e (gluedGram p q)
  have h_hermitian : (Bᴴ * J * B).IsHermitian :=
    isHermitian_conjTranspose_mul_mul B (isHermitian_map_gradedGram_natCast e f)
  have h_inv : H N 0 * H 0 N = 1 := by
    simp only [reindex_apply, submatrix_mul_equiv, gluedGram_mul_eq_one, submatrix_one_equiv, H]
  have h_gram : (H N 0).map O.subtype = Bᴴ * J * B := by
    simp only [B, J, H, gram_gradedLatticeBasis_eq_gluedGram e a u hN, reindex_apply,
      ← submatrix_map, map_gluedGram, map_natCast, map_zero]
  let w : GL ι O := .mkOfMulEqOne (H N 0) (H 0 N) h_inv
  exact ⟨h_hermitian, GeneralLinearGroup.map O.subtype w, ⟨w, rfl⟩, h_gram⟩

/-- The signs on a string of `s` vectors: `-1` at the first `⌊(s + 1) / 2⌋` indices and `1` at
the others. -/
def stringSign (s : ℕ) (b : Fin s) : ℤˣ := if (b : ℕ) < (s + 1) / 2 then -1 else 1

/-- Show `stringSign s a` evaluates to `-1` in `ℂ` when `a` is a fixed point of `Fin.rev`. -/
private lemma stringSign_mid {s : ℕ} (a : Fin s) (ha : a = a.rev) :
    ((stringSign s a : ℤ) : ℂ) = -1 := by
  rw [Fin.ext_iff, Fin.val_rev] at ha
  have h : (a : ℕ) < (s + 1) / 2 := by omega
  simp [stringSign, h]

/-- For `a ≠ a.rev`, `a.rev` lies in the first half of `Fin s` exactly when `a` does not. -/
private lemma rev_lt_half_iff {s : ℕ} (a : Fin s) (ha : a ≠ a.rev) :
    (a.rev : ℕ) < (s + 1) / 2 ↔ ¬ (a : ℕ) < (s + 1) / 2 := by
  have h_ne : (a : ℕ) ≠ s - 1 - a := fun h ↦ ha (Fin.ext (by rw [Fin.val_rev]; omega))
  have hlt := a.isLt
  rw [Fin.val_rev]
  omega

/-- For `a ≠ a.rev` the signs `stringSign s a` and `stringSign s a.rev` are opposite. -/
private lemma stringSign_mul_rev (a : Fin s) (ha : a ≠ a.rev) :
    ((stringSign s a : ℤ) : ℂ) * ((stringSign s a.rev : ℤ) : ℂ) = -1 := by
  simp only [stringSign, rev_lt_half_iff a ha]
  by_cases h_lt : (a : ℕ) < (s + 1) / 2
  · simp only [h_lt, ↓reduceIte, Units.val_neg, Units.val_one, Int.reduceNeg, Int.cast_neg,
      Int.cast_one, not_true_eq_false, mul_one]
  · simp only [h_lt, ↓reduceIte, Units.val_one, Int.cast_one, not_false_eq_true,
      Units.val_neg, Int.reduceNeg, Int.cast_neg, mul_neg, mul_one]

/-- A complex frame for a string of `s` vectors `e_b`, with `σ = stringSign s`. Column `b` is
`(σ b • e_b + e_{s - 1 - b}) / √2`. At the middle index `b = s - 1 - b` these two terms cancel,
as `σ b = -1`, and `e_b / √N` is added. -/
def stringFrame (s N : ℕ) : Matrix (Fin s) (Fin s) ℂ :=
  of fun a b : Fin s ↦
    (if a = b then ((stringSign s b / √2 : ℝ) : ℂ) else 0) +
      if a = b.rev then ((√2⁻¹ + if a = b then √N⁻¹ else 0 : ℝ) : ℂ) else 0

variable (N) in
/-- The entries of `stringFrame s N`: column `b` has `stringSign s b / √2` in row `b` and `1 / √2`
in row `b.rev`, with `1 / √N` added if `b = b.rev`. -/
private lemma stringFrame_apply (i b : Fin s) : stringFrame s N i b =
    (if i = b then ((stringSign s b : ℤ) : ℂ) * ((√2⁻¹ : ℝ) : ℂ) else 0) +
      if i = b.rev then ((√2⁻¹ : ℝ) : ℂ) + (if b = b.rev then ((√N⁻¹ : ℝ) : ℂ) else 0)
      else 0 := by
  by_cases hi : i = b
  · subst i
    simp only [stringFrame, of_apply, div_eq_mul_inv, Complex.ofReal_mul,
      Complex.ofReal_intCast, Real.sqrt_inv, Complex.ofReal_inv]
    split_ifs <;> simp only [Complex.ofReal_add, Complex.ofReal_inv, add_zero]
  · by_cases hj : i = b.rev
    · have hb : b ≠ b.rev := fun e ↦ hi (hj.trans e.symm)
      simp only [stringFrame, of_apply, ite_eq_right hi, ite_eq_left hj, ite_eq_right hb,
        add_zero]
    · simp only [stringFrame, of_apply, ite_eq_right hi, ite_eq_right hj]

variable (N) in
/-- The entries of `stringFrame s N` are real. -/
private lemma star_stringFrame_apply (i b : Fin s) :
    star (stringFrame s N i b) = stringFrame s N i b := by
  simp only [stringFrame_apply, star_add, apply_ite star, star_mul', star_intCast,
    Complex.star_def, Complex.conj_ofReal, star_zero]

/-- Entrywise Gram pairing of columns `a` and `b` of `stringFrame s N` for the string form pairing
`e_i` and `e_{i.rev}` to `1` (or `-N` when `i = i.rev`): it equals `stringSign s a` when `a = b`
and `0` otherwise. -/
private lemma sum_stringFrame_mul_rev {s N : ℕ} (hN : 0 < N) (a b : Fin s) :
    ∑ i : Fin s, stringFrame s N i a *
        ((if i = i.rev then -(N : ℂ) else 1) * stringFrame s N i.rev b) =
      if a = b then (stringSign s a : ℂ) else 0 := by
  -- Away from the middle, columns `a` and `a.rev` span a hyperbolic plane, are orthogonal as their
  -- signs are opposite, and have norms `± 1`; the middle column has norm `-N / N = -1`.
  let σ (b : Fin s) : ℂ := stringSign s b
  let t : ℂ := (√2⁻¹ : ℝ)
  let r : ℂ := (√N⁻¹ : ℝ)
  have ht : t * t = 2⁻¹ := by
    simp only [Real.sqrt_inv, Complex.ofReal_inv, ← mul_inv, ← Complex.ofReal_mul,
      Nat.ofNat_nonneg, Real.mul_self_sqrt, Complex.ofReal_ofNat, t]
  have hr : r * r * N = 1 := by
    simp only [Real.sqrt_inv, Complex.ofReal_inv, ← mul_inv, ← Complex.ofReal_mul,
      Nat.cast_nonneg, Real.mul_self_sqrt, Complex.ofReal_natCast, ne_eq, Nat.cast_eq_zero,
      hN.ne', not_false_eq_true, inv_mul_cancel₀, r]
  have hσ_rev (a : Fin s) (ha : a ≠ a.rev) : σ a * σ a.rev = -1 := stringSign_mul_rev a ha
  -- A column has two possible nonzero entries. At a fixed point of reversal they coincide.
  let revCoeff (b : Fin s) : ℂ := t + if b = b.rev then r else 0
  have h_col (b i : Fin s) : stringFrame s N i b =
      (if i = b then σ b * t else 0) + if i = b.rev then revCoeff b else 0 :=
    stringFrame_apply N i b
  simp only [h_col a, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Fintype.sum_ite_eq', Fin.rev_rev]
  by_cases hab : a = b
  · subst b
    by_cases ha : a = a.rev
    · simp only [h_col, ← ha, σ, stringSign_mid a ha, revCoeff, ↓reduceIte, neg_one_mul]
      linear_combination -hr
    · simp only [h_col, revCoeff, ha, Ne.symm ha, ↓reduceIte, add_zero, zero_add, one_mul]
      linear_combination 2 * σ a * ht
  · by_cases har : a = b.rev
    · subst a
      have hb : b ≠ b.rev := Ne.symm hab
      simp only [h_col, revCoeff, hb, hab, Fin.rev_rev, ↓reduceIte, add_zero, zero_add, one_mul]
      linear_combination t * t * hσ_rev b hb
    · have hrb : a.rev ≠ b := fun h ↦ har (Fin.rev_eq_iff.mp h)
      have hrr : a.rev ≠ b.rev := fun h ↦ hab (Fin.rev_inj.mp h)
      simp only [h_col, hab, har, hrb, hrr, ↓reduceIte, ite_self, add_zero, mul_zero]

/-- On a string of `s` vectors `e_b`, take the form that pairs `e_b` and `e_{s - 1 - b}` to `1`, or
to `-N` if they are equal, with `N` a positive integer. Let `σ = stringSign s` be `-1` at the first
`⌊(s + 1) / 2⌋` indices and `1` at the others. The frame `stringFrame s N` has column `b` equal to
`(σ b • e_b + e_{s - 1 - b}) / √2`, or to `e_b / √N` if `b = s - 1 - b`. Its Gram matrix is the
diagonal matrix `New.signMatrix σ` of the signs `σ b`. -/
lemma gram_stringFrame_eq_signMatrix {s N : ℕ} (hN : 0 < N) :
    (stringFrame s N)ᴴ *
        (of fun a b : Fin s ↦ if a = b.rev then (if a = b then -(N : ℂ) else 1) else 0) *
        stringFrame s N =
      signMatrix (stringSign s) := by
  ext a b
  rw [Matrix.mul_assoc]
  simpa only [← Fin.rev_eq_iff, Matrix.mul_apply, conjTranspose_apply, star_stringFrame_apply,
    of_apply, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, mul_ite, mul_neg, signMatrix, diagonal_apply] using sum_stringFrame_mul_rev hN a b

/-- The signed reversal acts on each column of the unit frame by its string sign. -/
private lemma signedReversal_mul_stringFrame_one :
    (of fun i j : Fin s ↦ if i = j.rev then (if i = j then -(1 : ℂ) else 1) else 0) *
        stringFrame s 1 = stringFrame s 1 * signMatrix (stringSign s) := by
  ext i b
  rw [signMatrix, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, of_apply, ← Fin.rev_eq_iff, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hi : i = b
  · subst i
    by_cases hb : b = b.rev
    · simp [stringSign_mid b hb, ← hb]
    · simp [stringFrame, hb, Ne.symm hb, div_eq_mul_inv]
      rw [mul_right_comm]
      simp [← Int.cast_mul]
  · by_cases hj : i = b.rev
    · subst i
      simp [stringFrame, hi, Ne.symm hi, div_eq_mul_inv, mul_comm]
    · have hr : i.rev ≠ b := fun h ↦ hj (Fin.rev_eq_iff.mp h)
      have hr' : i.rev ≠ b.rev := fun h ↦ hi (Fin.rev_inj.mp h)
      simp only [stringFrame, of_apply, hi, hj, hr, hr', ↓reduceIte, add_zero, mul_zero,
        ite_self, zero_mul]

/-- For `N = 1` the frame `stringFrame s N` is unitary. -/
lemma conjTranspose_stringFrame_one_mul_self : (stringFrame s 1)ᴴ * stringFrame s 1 = 1 := by
  have h := gram_stringFrame_eq_signMatrix (s := s) (N := 1) Nat.zero_lt_one
  rw [Matrix.mul_assoc, Nat.cast_one, signedReversal_mul_stringFrame_one, ← Matrix.mul_assoc] at h
  simpa only [Matrix.mul_assoc, signMatrix_mul_self, Matrix.mul_one] using
    congrArg (· * signMatrix (stringSign s)) h

/-- Let `e` index `X ⊕ Unit` and a string of `s` vectors by `ι`, and let `N` be a positive integer.
Let `J` be the image under `φ` of `New.gradedGram e N`, the form that is the identity on `X ⊕ Unit`
and pairs string vectors `b` and `s - 1 - b` to `1`, or to `-N` if they are equal. If exactly
`⌊(s + 1) / 2⌋` of the signs `ε i` are `-1`, then `yᴴ J y = diag(ε)` (`New.signMatrix ε`) for some
complex matrix `y`, which is unitary if `N = 1`. -/
lemma exists_conjTranspose_mul_gradedGram_mul_eq_signMatrix (e : (X ⊕ Unit) ⊕ Fin s ≃ ι)
    (φ : R →+* ℂ) (hN : 0 < N) {ε : ι → ℤˣ} (hε : negCount ε = (s + 1) / 2) :
    ∃ y : Matrix ι ι ℂ, yᴴ * (gradedGram e (N : R)).map φ * y = signMatrix ε ∧
      (N = 1 → yᴴ * y = 1) := by
  let : Fintype X := Fintype.ofInjective (e ∘ Sum.inl ∘ Sum.inl)
    ((e.injective.comp Sum.inl_injective).comp Sum.inl_injective)
  -- Up to a bijection `f` of the indices the signs are `1` on `X ⊕ Unit` and `stringSign s` on
  -- the string. The frame is the identity on `X ⊕ Unit` and `stringFrame s N` on the string.
  let σ : (X ⊕ Unit) ⊕ Fin s → ℤˣ := 1 ⊕ᵥ stringSign s
  have h_card : negCount σ = (s + 1) / 2 := by
    rw [negCount_sumElim]
    simp only [negCount, Pi.one_apply, units_ne_neg_self, card_eq_zero, stringSign,
      ite_eq_left_iff, not_lt, imp_false, not_le, card_fin_lt_of_le (show (s + 1) / 2 ≤ s by lia),
      zero_add]
  obtain ⟨f, rfl⟩ : ∃ f : ι ≃ (X ⊕ Unit) ⊕ Fin s, σ ∘ f = ε :=
    exists_equiv_comp_eq_of_negCount_eq (card_congr e.symm) (hε.trans h_card.symm)
  refine ⟨gradedBlocks e f.symm 1 (stringFrame s N), ?_, fun hN1 ↦ ?_⟩
  · rw [map_gradedGram, map_natCast, gradedGram]
    have h_sign : signMatrix (σ ∘ f) = (signMatrix σ).submatrix f f :=
      (Matrix.submatrix_diagonal_equiv (fun i ↦ (σ i : ℂ)) f).symm
    rw [h_sign, ← signMatrix_sum, signMatrix_one]
    simp [conjTranspose_submatrix, submatrix_mul_equiv, fromBlocks_conjTranspose,
      fromBlocks_multiply, gram_stringFrame_eq_signMatrix hN]
  · simp [hN1, conjTranspose_submatrix, submatrix_mul_equiv, fromBlocks_conjTranspose,
      fromBlocks_multiply, conjTranspose_stringFrame_one_mul_self]

end New.Seesaw

end
