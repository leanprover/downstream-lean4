module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NoncompactPart
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.SubmatrixGram
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import New.Appendix.DiscreteSeries.Positions
public import New.Appendix.DiscreteSeries.SteepParameters
import Lib.DiscreteSeries.FlenstedJensen.CoefficientDecay
import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Lib.General.LinearAlgebra.PolarDecomposition

/-!
# Localizing products of discrete series coefficients near the compact subgroups

This file treats a group `S` with a map `j : S →* U(ε) × U(η)` that satisfies
`New.DiscreteSeries.IsLaplaceDatum`. It proves facts about `New.HCParam.laplaceIntegrand`, the
product of the first discrete series coefficient, the conjugate of the second and `exp (-φ)`. It
shows that a coefficient with a large gap decays away from the maximal compact subgroup. It also
shows that, if `1 ≤ B` and both noncompact parts at `s` are small, the integrand takes the same
value at some `t` for which both components of `j t` are near `1`.

## Main definitions and results

* `New.DiscreteSeries.noncompactPart ε g`: the noncompact part `g - blockDiagPart ε g` of a
  matrix `g`.
* A coefficient with a large gap is small where the noncompact part of its argument is large
  (`New.DiscreteSeries.norm_dsCoeff_pow_four_le`).
* If `1 ≤ B` and both noncompact parts at `s` are small, then `laplaceIntegrand` takes the same
  value at some `t` for which both components of `j t` are near `1`
  (`New.DiscreteSeries.IsLaplaceDatum.exists_laplaceIntegrand_eq_and_norm_subOnePair_le`).

Notions from other files:
* `New.USign ε`: the unitary group `U(ε)` of the diagonal matrix `signMatrix ε` of the signs `ε`.
* `New.blockDiagPart ε g`: the compact part of `g`, which keeps the entries `g i j` with
  `ε i = ε j`.
* `New.HCParam.lowestKType l`, `New.HCParam.dsCoeff l`: the highest weight of the lowest `K`-type
  of the parameter `l`, and the matrix coefficient of that `K`-type.
* `New.DiscreteSeries.IsLaplaceDatum`: the properties of `j` and `φ` that Laplace's method uses.
* `New.HCParam.laplaceIntegrand`: the function to which Laplace's method applies.

## Relation to the literature

This file uses the discrete series coefficient that is known as Flensted-Jensen's function, the
coefficient of the lowest `K`-type of a discrete series
(defined in `Lib.DiscreteSeries.FlenstedJensen.Defs`).
-/

@[expose] public section

noncomputable section

section Localization

open Finset Matrix Complex ComplexConjugate Set ComplexOrder Int New.HCParam

namespace New.DiscreteSeries

open Norms.Frobenius

variable {n m X S : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  [DecidableEq X] [Group S] {ε : n → ℤˣ} {l : HCParam ε} {η : m → ℤˣ} {k : HCParam η}
  {j : S →* USign ε × USign η} {τ : X → m} {B : ℝ} {M : ℕ}

/-! ### The relation `g ε gᴴ = ε` row by row -/

variable (ε) in
/-- The noncompact part `A - blockDiagPart ε A` of a matrix `A` for the signs `ε`: it keeps the
entries `A i j` with `ε i ≠ ε j` and puts zero elsewhere. -/
def noncompactPart (A : Matrix n n ℂ) : Matrix n n ℂ := A - blockDiagPart ε A

/-- `New.blockDiagPart` agrees with Tau Ceti's `Matrix.compactPart`. -/
private lemma blockDiagPart_eq_compactPart {ι : Type} [Fintype ι] {ε : ι → ℤˣ}
    (A : Matrix ι ι ℂ) : blockDiagPart ε A = Matrix.compactPart ε A := by
  ext i j
  simp [blockDiagPart]

/-- `New.DiscreteSeries.noncompactPart` agrees with Tau Ceti's `Matrix.noncompactPart`. -/
private lemma noncompactPart_eq {ι : Type} [Fintype ι] {ε : ι → ℤˣ} (A : Matrix ι ι ℂ) :
    noncompactPart ε A = Matrix.noncompactPart ε A := by
  rw [noncompactPart, blockDiagPart_eq_compactPart]
  exact (eq_sub_of_add_eq' (Matrix.compactPart_add_noncompactPart ε A)).symm

/-- Let `g` be in `U(ε) = USign ε`, the unitary group of the diagonal matrix of the signs
`ε : n → ℤˣ`. Let `v`, `w` be integer vectors with `a (v i)² ≤ w i` for all `i` and `w i ≤ C` at
each index whose sign differs from that of some other index. Then, in Frobenius norms,
`a ‖v (g - 1)‖² + 2 re tr (w (g - 1)) ≤ 2 C ‖y‖²`. Here `v` and `w` act as the diagonal matrices
`intDiagonal v` and `intDiagonal w`, and `y = noncompactPart ε g` keeps the entries `g i j` with
`ε i ≠ ε j` and is zero elsewhere. -/
lemma norm_sq_add_re_trace_le (g : USign ε) (a C : ℝ) (v w : n → ℤ)
    (h_lower : ∀ i : n, a * v i ^ 2 ≤ w i) (h_upper : ∀ i j : n, ε i ≠ ε j → w i ≤ C) :
    a * ‖intDiagonal v * ((g : Matrix n n ℂ) - 1)‖ ^ 2 +
        2 * (intDiagonal w * ((g : Matrix n n ℂ) - 1)).trace.re ≤
      2 * C * ‖noncompactPart ε g‖ ^ 2 := by
  rw [noncompactPart_eq]
  have h := TauCeti.mul_frobenius_norm_diagonal_mul_sub_one_sq_add_two_mul_re_trace_le ε
    (mem_unitaryGroupOf_iff.1 g.property) a C (fun i ↦ v i) (fun i ↦ w i)
    (fun i _ ↦ h_lower i) fun i j hij ↦ h_upper i j fun h ↦ hij (by simp [h])
  simp only [RCLike.ofReal_intCast, RCLike.re_to_complex] at h
  exact h

/-- Let `g` be in `U(ε) = USign ε`, the unitary group of the diagonal matrix of the signs
`ε : n → ℤˣ`. Then `‖g - 1‖² = 2 ‖y‖² - 2 re tr (g - 1)` in Frobenius norms, where
`y = noncompactPart ε g` keeps the entries `g i j` with `ε i ≠ ε j` and is zero elsewhere. -/
lemma norm_sub_one_sq (g : USign ε) :
    ‖(g : Matrix n n ℂ) - 1‖ ^ 2 =
      2 * ‖noncompactPart ε g‖ ^ 2 - 2 * ((g : Matrix n n ℂ) - 1).trace.re := by
  rw [noncompactPart_eq]
  exact TauCeti.frobenius_norm_sub_one_sq_of_conjTranspose_mul_mul_eq ε
    (mem_unitaryGroupOf_iff.1 g.property)

/-- Conjugating `Aᴴ` by `signMatrix ε` preserves the Frobenius norm of `A`. -/
lemma norm_signMatrix_mul_conjTranspose_mul_signMatrix (A : Matrix n n ℂ) :
    ‖signMatrix ε * Aᴴ * signMatrix ε‖ = ‖A‖ := by
  rw [norm_signMatrix_conj, frobenius_norm_conjTranspose]

/-- For `g` in `U(ε)`, the noncompact parts of `g⁻¹` and of `g` have the same Frobenius norm. -/
lemma norm_noncompactPart_inv (g : USign ε) :
    ‖noncompactPart ε (g⁻¹ : USign ε)‖ = ‖noncompactPart ε g‖ := by
  rw [noncompactPart_eq, noncompactPart_eq]
  exact TauCeti.frobenius_norm_noncompactPart_eq_of_conjTranspose_mul_diagonal_mul_eq
    (mem_unitaryGroupOf_iff.1 g.property) (Units.mul_inv (g : GL n ℂ))

/-! ### The block on `X` -/

/-- A matrix `a` with `‖aᴴ * a - 1‖ ≤ 6 r ^ 2` for `0 ≤ r ≤ 1 / 6` is a unitary matrix `k₁` times
a matrix `z₁` with `‖z₁ - 1‖ ≤ r`, in Frobenius norm. -/
private lemma exists_unitary_mul_norm_sub_one_le {a : Matrix X X ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hr_small : r ≤ 6⁻¹) (h_gram : ‖aᴴ * a - 1‖ ≤ 6 * r ^ 2) :
    ∃ k₁ ∈ unitaryGroup X ℂ, ∃ z₁ : Matrix X X ℂ, a = k₁ * z₁ ∧ ‖z₁ - 1‖ ≤ r := by
  -- `a` is invertible as `aᴴ * a` is near `1`; its polar decomposition `a = k₁ * z₁` has
  -- `aᴴ * a = z₁ * z₁`, and `z₁` is at least as close to `1` as `z₁ * z₁`.
  have h_six : 6 * r ^ 2 ≤ r := by nlinarith
  have ha_unit : IsUnit a := by
    have h_small : ‖1 - aᴴ * a‖ < 1 := by linarith [norm_sub_rev (1 : Matrix X X ℂ) (aᴴ * a)]
    have h_unit : IsUnit (aᴴ * a) := by simpa using isUnit_one_sub_of_norm_lt_one h_small
    exact isUnit_of_mul_isUnit_right h_unit
  obtain ⟨k₁, hk₁, z₁, hz₁, h_polar⟩ := exists_unitary_mul_posSemidef ha_unit
  refine ⟨k₁, hk₁, z₁, h_polar, ?_⟩
  have hk₁_inv : k₁ᴴ * k₁ = 1 := mem_unitaryGroup_iff'.1 hk₁
  have h_sq : aᴴ * a = z₁ * z₁ := by
    rw [h_polar, conjTranspose_mul, hz₁.isHermitian.eq, mul_assoc, ← mul_assoc k₁ᴴ, hk₁_inv,
      one_mul]
  rw [h_sq] at h_gram
  linarith [hz₁.frobenius_norm_sub_one_le_norm_mul_self_sub_one]

section OnBlock

variable (e : X ⊕ Fin M ≃ n)

/-- The indicator function of the coordinates off `X`: under `e : X ⊕ Fin M ≃ n` it is `0` on the
image of `X` and `1` on the image of `Fin M`. -/
def offBlockIndicator (i : n) : ℤ := (e.symm i).elim 0 1

/-- The block of a matrix with rows and columns in `X`, seen in `n` through `e : X ⊕ Fin M ≃ n`. -/
abbrev onBlock (A : Matrix n n ℂ) : Matrix X X ℂ :=
  A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)

/-- The square of the Frobenius norm of `A` is at most the sum of those of its rows off `X`, its
columns off `X` and its block `onBlock e A` on `X`, with `X` seen in `n` through `e`. Multiplication
by `intDiagonal (offBlockIndicator e)` on the left (right) keeps the rows (columns) off `X`. -/
lemma norm_sq_le_rows_add_columns_add_block (A : Matrix n n ℂ) :
    ‖A‖ ^ 2 ≤
      ‖intDiagonal (offBlockIndicator e) * A‖ ^ 2 + ‖A * intDiagonal (offBlockIndicator e)‖ ^ 2 +
        ‖onBlock e A‖ ^ 2 := by
  -- Only the entries in both a row and a column off `X` are counted twice on the right.
  have h_count :
      ‖intDiagonal (offBlockIndicator e) * A‖ ^ 2 + ‖A * intDiagonal (offBlockIndicator e)‖ ^ 2 +
          ‖onBlock e A‖ ^ 2 =
        ‖A‖ ^ 2 + ∑ a : Fin M, ∑ b : Fin M, ‖A (e (.inr a)) (e (.inr b))‖ ^ 2 := by
    have h_rows : ‖intDiagonal (offBlockIndicator e) * A‖ ^ 2 =
        ∑ a : Fin M, ∑ x : X, ‖A (e (.inr a)) (e (.inl x))‖ ^ 2 +
          ∑ a : Fin M, ∑ b : Fin M, ‖A (e (.inr a)) (e (.inr b))‖ ^ 2 := by
      simp [frobenius_norm_sq_eq_sum_norm_sq, ← e.sum_comp, offBlockIndicator, sum_add_distrib]
    have h_cols : ‖A * intDiagonal (offBlockIndicator e)‖ ^ 2 =
        ∑ x : X, ∑ b : Fin M, ‖A (e (.inl x)) (e (.inr b))‖ ^ 2 +
          ∑ a : Fin M, ∑ b : Fin M, ‖A (e (.inr a)) (e (.inr b))‖ ^ 2 := by
      simp [frobenius_norm_sq_eq_sum_norm_sq, ← e.sum_comp, offBlockIndicator]
    have h_all : ‖A‖ ^ 2 =
        ‖onBlock e A‖ ^ 2 +
          ∑ a : Fin M, ∑ x : X, ‖A (e (.inr a)) (e (.inl x))‖ ^ 2 +
          ∑ x : X, ∑ b : Fin M, ‖A (e (.inl x)) (e (.inr b))‖ ^ 2 +
          ∑ a : Fin M, ∑ b : Fin M, ‖A (e (.inr a)) (e (.inr b))‖ ^ 2 := by
      simp [frobenius_norm_sq_eq_sum_norm_sq, ← e.sum_comp, sum_add_distrib, add_assoc]
    rw [h_rows, h_cols, h_all]
    ring
  rw [h_count, le_add_iff_nonneg_right]
  positivity

/-- Let `g` be in `U(ε)`, the signs being `+1` on `X`, and let `a = onBlock e g` be the block of `g`
on `X`. Then `‖aᴴ a - 1‖` is at most the square of the norm of the rows of `g - 1` off `X`, which
left multiplication by the diagonal matrix `intDiagonal (offBlockIndicator e)` keeps. -/
lemma norm_onBlock_gram_sub_one_le (hε : ∀ x : X, ε (e (.inl x)) = 1) (g : USign ε) :
    ‖(onBlock e g)ᴴ * onBlock e g - 1‖ ≤
      ‖intDiagonal (offBlockIndicator e) * ((g : Matrix n n ℂ) - 1)‖ ^ 2 := by
  refine (TauCeti.frobenius_norm_conjTranspose_submatrix_mul_self_sub_one_le hε
    (mem_unitaryGroupOf_iff.1 g.property)).trans ?_
  have h_rows : ‖intDiagonal (offBlockIndicator e) * ((g : Matrix n n ℂ) - 1)‖ ^ 2 =
      ‖(g : Matrix n n ℂ).submatrix (e ∘ .inr) (e ∘ .inl)‖ ^ 2 +
        ∑ a : Fin M, ∑ b : Fin M, ‖((g : Matrix n n ℂ) - 1) (e (.inr a)) (e (.inr b))‖ ^ 2 := by
    simp [frobenius_norm_sq_eq_sum_norm_sq, ← e.sum_comp, offBlockIndicator, sum_add_distrib]
  rw [h_rows, le_add_iff_nonneg_right]
  positivity

end OnBlock

/-- If `u` is unitary (`uᴴ * u = 1`) and `f : X ⊕ Y ≃ n` sends `X` to coordinates where `ε` is `1`,
then `u`, extended by `1` on the coordinates from `Y`, is an element `s` of `USign ε`: `s -
1 = inclMatrix ℂ (f ∘ .inl) * (u - 1) * (inclMatrix ℂ (f ∘ .inl))ᴴ`. Here `inclMatrix ℂ (f ∘ .inl)`
is the matrix of the inclusion of `X` in `n`. -/
lemma exists_unitary_sub_one_eq_inclMatrix {u : Matrix X X ℂ} {Y : Type}
    (f : X ⊕ Y ≃ n) (hε : ∀ x : X, ε (f (.inl x)) = 1) (hu : uᴴ * u = 1) :
    ∃ s : USign ε, (s : Matrix n n ℂ) - 1 =
      inclMatrix ℂ (f ∘ .inl) * (u - 1) * (inclMatrix ℂ (f ∘ .inl))ᴴ := by
  have hQ : formAdjoint ε 1 (inclMatrix ℂ (f ∘ Sum.inl)) * inclMatrix ℂ (f ∘ Sum.inl) = 1 := by
    rw [formAdjoint_inclMatrix (τ := f ∘ Sum.inl) hε, inclMatrix_gram_eq_one (by simp)]
  simpa only [formAdjoint_inclMatrix (τ := f ∘ Sum.inl) hε] using
    exists_unitary_sub_one_eq_of_isometry hQ (u := u) (by simpa [formAdjoint, signMatrix] using hu)

variable {e : X ⊕ Fin M ≃ n} {φ : S → ℂ}

/-! ### The phases at the logarithms -/

/-- For `‖A‖ ≤ 1 / 2` (Frobenius norm) and `0 ≤ r ≤ 1`, the geometric series of `(1 + r • A)⁻¹` may
be multiplied by `D` and `A` and traced term by term. -/
lemma hasSum_trace_geom {A : Matrix n n ℂ} (hA : ‖A‖ ≤ 2⁻¹) (D : Matrix n n ℂ) {r : ℝ}
    (hr : r ∈ Set.Icc 0 1) :
    HasSum (fun i : ℕ ↦ trace (D * ((-(r • A)) ^ i * A))) (trace (D * ((1 + r • A)⁻¹ * A))) := by
  have h_small : ‖-(r • A)‖ < 1 := by
    simpa using (norm_smul_le_of_le_one r hA hr).trans_lt two_inv_lt_one
  have h_geom : HasSum (fun i : ℕ ↦ D * ((-(r • A)) ^ i * A))
      (D * (Ring.inverse (1 - -(r • A)) * A)) :=
    ((hasSum_geom_series_inverse _ h_small).mul_right A).mul_left D
  simpa [← nonsing_inv_eq_ringInverse] using
    h_geom.mapL (traceLinearMap n ℂ ℂ).toContinuousLinearMap

/-- The difference `l.phase k (Y, Y') = tr (μ Y) - tr (μ' Y')` of the two phases, for the weights
`μ`, `μ'` of the lowest `K`-types of `l` and `k`, is compatible with subtraction of pairs. -/
lemma phase_sub (y z : Matrix n n ℂ × Matrix m m ℂ) :
    l.phase k (y - z) = l.phase k y - l.phase k z := by
  simp [phase, mul_sub, sub_sub_sub_comm]

/-- For a pair of matrices put `l.phase k (Y, Y') = tr (μ Y) - tr (μ' Y')`, where `μ` and `μ'` are
the diagonal matrices of the weights of the lowest `K`-types of the parameters `l` and `k`. Let
`j : S →* U(ε) × U(η)` and `φ : S → ℂ` satisfy `IsLaplaceDatum`, of which two conditions are used:
`φ` is additive, and `l.phase k (g - 1, g' - 1) = φ s` for `(g, g') = j s`. Then
`l.phase k ((g - 1) ^ (i + 1), (g' - 1) ^ (i + 1))` is `φ s` for `i = 0` and `0` for `i > 0`. -/
lemma IsLaplaceDatum.phase_pow_mul (hj : IsLaplaceDatum l k j τ B e φ) (s : S) (i : ℕ) :
    l.phase k (subOnePair j s ^ i * subOnePair j s) = 0 ^ i * φ s := by
  set x : Matrix n n ℂ × Matrix m m ℂ := subOnePair j s with hx
  -- For the induction, insert the factor `j t = 1 + subOnePair j t`; then put `t = 1`.
  suffices h_powers : ∀ t : S, l.phase k (x ^ i * x * (1 + subOnePair j t)) = 0 ^ i * φ s by
    rw [← h_powers 1, show subOnePair j 1 = 0 by simp, add_zero, mul_one]
  have h_step (t : S) : x * (1 + subOnePair j t) = subOnePair j (s * t) - subOnePair j t := by
    ext1 <;> simp [hx, sub_mul]
  intro t
  induction i generalizing t with
  | zero =>
    rw [pow_zero, one_mul, h_step, phase_sub, hj.phase_eq, hj.phase_eq, hj.phase_mul]
    ring
  | succ i ih =>
    have h_split : x ^ (i + 1) * x * (1 + subOnePair j t) =
        x ^ i * x * (1 + subOnePair j (s * t)) - x ^ i * x * (1 + subOnePair j t) := by
      rw [← mul_sub, add_sub_add_left_eq_sub, ← h_step, pow_succ, mul_assoc]
    rw [h_split, phase_sub, ih, ih]
    ring

/-- Let `l`, `k` be doubled Harish-Chandra parameters for the signs `ε`, `η`. For a pair of matrices
put `l.phase k (Y, Y') = tr (μ Y) - tr (μ' Y')`, where `μ` and `μ'` are the diagonal matrices of the
weights of the lowest `K`-types of `l` and `k`. Let `j : S →* U(ε) × U(η)` and `φ : S → ℂ` satisfy
`IsLaplaceDatum`. In particular the function `φ` is additive, and `l.phase k (g - 1, g' - 1) = φ s`
for `(g, g') = j s`, where `(g - 1, g' - 1) = subOnePair j s`. If `g - 1` and `g' - 1` have
Frobenius norm at most `1 / 2`, then `l.phase k (log g, log g')` is again `φ s`. Here
`log g = logOneAdd (g - 1)`, and `logOneAdd Y` is the logarithm of `1 + Y`. -/
lemma IsLaplaceDatum.phase_logOneAdd (hj : IsLaplaceDatum l k j τ B e φ) (s : S)
    (h_fst : ‖(subOnePair j s).1‖ ≤ 2⁻¹) (h_snd : ‖(subOnePair j s).2‖ ≤ 2⁻¹) :
    l.phase k ((subOnePair j s).map logOneAdd logOneAdd) = φ s := by
  -- In the geometric series of `phase ((1 + r • x)⁻¹ * x)` only the term `phase x = φ s` is left,
  -- by `phase_pow_mul`; integrate over `r`.
  let D := intDiagonal l.lowestKType
  let D' := intDiagonal k.lowestKType
  rw [phase, Prod.map_fst, Prod.map_snd,
    ← integral_trace_mul_inv_one_add_smul_mul h_fst,
    ← integral_trace_mul_inv_one_add_smul_mul h_snd,
    ← intervalIntegral.integral_sub
      (intervalIntegrable_trace_mul_inv_one_add_smul_mul h_fst D)
      (intervalIntegrable_trace_mul_inv_one_add_smul_mul h_snd D')]
  refine (intervalIntegral.integral_congr (g := fun _ ↦ φ s) fun r hr ↦ ?_).trans (by simp)
  rw [Set.uIcc_of_le zero_le_one] at hr
  refine ((hasSum_trace_geom h_fst D hr).sub (hasSum_trace_geom h_snd D' hr)).unique ?_
  convert hasSum_ite_eq (0 : ℕ) (φ s) with i
  trans (-r : ℂ) ^ i * (0 ^ i * φ s)
  · rw [← hj.phase_pow_mul s i]
    simp [D, D', phase, ← neg_smul, smul_pow, mul_sub]
  · cases i <;> simp

/-! ### Left translation by `U(X)` -/

omit [Fintype n] [DecidableEq X] in
/-- Let `A - 1` be a matrix `u` on `X` placed, by `inclMatrix`, in the rows and columns in the image
of `σ`. If a function `f` is constant on the image of `σ`, then `A i j = 0` for `f i ≠ f j`. -/
lemma apply_eq_zero_of_sub_one_eq_inclMatrix {R α : Type*} [Ring R] [StarRing R] {f : n → α}
    {c : α} {σ : X → n} (hσ : ∀ x : X, f (σ x) = c) {u : Matrix X X R} {A : Matrix n n R}
    (hA : A - 1 = inclMatrix R σ * (u * (inclMatrix R σ)ᴴ)) {i j : n} (hij : f i ≠ f j) :
    A i j = 0 := by
  rw [inclMatrix, conjTranspose_submatrix, conjTranspose_one] at hA
  exact Matrix.apply_eq_zero_of_sub_one_eq_submatrix_one_mul hA (by grind) (by grind)

omit [DecidableEq X] in
/-- Let `A - 1` be a matrix `u` on `X` placed, by `inclMatrix`, in the rows and columns in the image
of `σ`, where the sign is `+1`. Then `A` is block diagonal for the signs `ε`. -/
lemma mem_blockDiagAlg_of_sub_one_eq_inclMatrix {σ : X → n} (hσ_sign : ∀ x : X, ε (σ x) = 1)
    {u : Matrix X X ℂ} {A : Matrix n n ℂ} (hA : A - 1 = inclMatrix ℂ σ * (u * (inclMatrix ℂ σ)ᴴ)) :
    A ∈ blockDiagAlg ε :=
  mem_blockDiagAlg.2 fun _ _ ↦ apply_eq_zero_of_sub_one_eq_inclMatrix hσ_sign hA

omit [Fintype n] [DecidableEq X] in
/-- Let `A - 1` be a matrix `u` on `X` placed, by `inclMatrix`, in the rows and columns in the image
of `σ`, where the weight `w` is `0`. Then `A - 1` vanishes in the rows `i` with `w i ≠ 0`. -/
lemma sub_one_apply_eq_zero_of_weight_ne_zero {w : n → ℤ} {σ : X → n}
    (hσ_weight : ∀ x : X, w (σ x) = 0) {u : Matrix X X ℂ} {A : Matrix n n ℂ}
    (hA : A - 1 = inclMatrix ℂ σ * (u * (inclMatrix ℂ σ)ᴴ)) (i j : n) (hi : w i ≠ 0) :
    (A - 1) i j = 0 := by
  rw [hA, inclMatrix]
  exact submatrix_one_mul_apply_eq_zero _ (by grind) j

omit [DecidableEq X] in
/-- Let `A - 1` be a matrix `u` on `X` placed, by `inclMatrix`, in the rows and columns in the image
of `σ`, where the weight `w` is `0`. Then the diagonal matrix of `w` kills `A - 1`. -/
lemma intDiagonal_mul_sub_one_eq_zero {w : n → ℤ} {σ : X → n} (hσ_weight : ∀ x : X, w (σ x) = 0)
    {u : Matrix X X ℂ} {A : Matrix n n ℂ} (hA : A - 1 = inclMatrix ℂ σ * (u * (inclMatrix ℂ σ)ᴴ)) :
    intDiagonal w * (A - 1) = 0 := by
  rw [hA, ← Matrix.mul_assoc, inclMatrix,
    diagonal_mul_submatrix_one_eq_zero (fun x ↦ by simp [hσ_weight x]), Matrix.zero_mul]

omit [DecidableEq X] in
/-- Let `g₀ ∈ U(ε)` be such that `g₀ - 1` is a matrix `x` on `X` placed, by `inclMatrix`, in the
rows and columns in the image of `σ : X → n`, where the sign is `+1` and the weight `l.lowestKType`
of the lowest `K`-type of the parameter `l` is `0`. Then left translation by `g₀` preserves the
discrete series coefficient `l.dsCoeff`. -/
lemma dsCoeff_mul_eq_of_sub_one_eq_inclMatrix {σ : X → n} (hσ_sign : ∀ i : X, ε (σ i) = 1)
    (hσ_weight : ∀ i : X, l.lowestKType (σ i) = 0) {x : Matrix X X ℂ} {g₀ : USign ε}
    (hg₀ : (g₀ : Matrix n n ℂ) - 1 = inclMatrix ℂ σ * (x * (inclMatrix ℂ σ)ᴴ)) (g : USign ε) :
    l.dsCoeff (g₀ * g : USign ε) = l.dsCoeff g := by
  -- The matrix `g₀` is block diagonal both for the signs and for the weight.
  have hg₀_det : (g₀ : Matrix n n ℂ).det ≠ 0 := (g₀ : GL n ℂ).det_ne_zero
  have h_minors (y : Matrix n n ℂ) (hy : y.det ≠ 0) :
      weightMinors l.lowestKType (g₀ * y) = weightMinors l.lowestKType y := by
    rw [weightMinors_eq_principalMinorProd (by simp [hg₀_det, hy]),
      weightMinors_eq_principalMinorProd hy]
    exact principalMinorProd_mul_of_eq_one_of_ne_zero hg₀_det
      (fun i j hij ↦ apply_eq_zero_of_sub_one_eq_inclMatrix hσ_weight hg₀ (ne_of_gt hij))
      (fun i j hi ↦ sub_eq_zero.1 (sub_one_apply_eq_zero_of_weight_ne_zero hσ_weight hg₀ i j hi)) y
  have h_compact : blockDiagPart ε ((g₀ : Matrix n n ℂ) * g) = g₀ * blockDiagPart ε g :=
    blockDiagPart_mul_left (mem_blockDiagAlg_of_sub_one_eq_inclMatrix hσ_sign hg₀) _
  have h_quot : (blockDiagPart ε ((g₀ : Matrix n n ℂ) * g))⁻¹ * ((g₀ : Matrix n n ℂ) * g) =
      (blockDiagPart ε g)⁻¹ * g := by
    rw [h_compact, Matrix.mul_inv_rev, mul_assoc, nonsing_inv_mul_cancel_left _ _ hg₀_det.isUnit]
  have h_det (k : maxCompactU ε) : (blockDiagPart ε g * (k.val : Matrix n n ℂ)).det ≠ 0 := by
    simp [det_mul, (k.val : GL n ℂ).det_ne_zero]
  rw [Subgroup.coe_mul, Units.val_mul, dsCoeff, dsCoeff, h_quot, h_compact]
  simp only [flenstedJensen, mul_assoc (g₀ : Matrix n n ℂ), fun k ↦ h_minors _ (h_det k)]

/-- Left translation by a block diagonal element `g₀` of `U(ε)` preserves the Frobenius norm of the
noncompact part. -/
lemma norm_noncompactPart_mul_of_mem_blockDiagAlg {g₀ : USign ε}
    (hg₀ : (g₀ : Matrix n n ℂ) ∈ blockDiagAlg ε) (g : USign ε) :
    ‖noncompactPart ε (g₀ * g : USign ε)‖ = ‖noncompactPart ε g‖ := by
  have hg₀_unitary : (g₀ : Matrix n n ℂ)ᴴ * g₀ = 1 :=
    maxCompactU.conjTranspose_mul_self ⟨g₀, mem_maxCompactU.2 hg₀⟩
  have h_mul : noncompactPart ε (g₀ * g : USign ε) = g₀ * noncompactPart ε g := by
    rw [noncompactPart, noncompactPart, Subgroup.coe_mul, Units.val_mul,
      blockDiagPart_mul_left hg₀, mul_sub]
  rw [h_mul, frobenius_norm_mul_of_unitary hg₀_unitary]

/-! ### Decay away from the maximal compact subgroup -/

/-- For a complex square matrix `A` with its Frobenius norm, `1 + ‖A‖² ≤ |det (1 + Aᴴ A)|`. -/
lemma one_add_norm_sq_le_norm_det_one_add (A : Matrix n n ℂ) :
    1 + ‖A‖ ^ 2 ≤ ‖(1 + Aᴴ * A).det‖ := by
  calc
    1 + ‖A‖ ^ 2 = 1 + (Aᴴ * A).trace.re := by rw [trace_star_mul_self_eq_norm_sq, ofReal_re]
    _ ≤ (1 + Aᴴ * A).det.re :=
      A.posSemidef_conjTranspose_mul_self.one_add_re_trace_le_re_det_one_add
    _ ≤ _ := re_le_norm _

/-- The part of `gᴴ ε g = ε` that commutes with `ε` reads `aᴴ a = 1 + yᴴ y`, for the compact part
`a = blockDiagPart ε g` and the noncompact part `y = noncompactPart ε g`. -/
lemma conjTranspose_blockDiagPart_mul_blockDiagPart (g : USign ε) :
    (blockDiagPart ε g)ᴴ * blockDiagPart ε g =
      1 + (noncompactPart ε g)ᴴ * noncompactPart ε g := by
  rw [blockDiagPart_eq_compactPart, noncompactPart_eq]
  exact conjTranspose_compactPart_mul_compactPart_of_conjTranspose_mul_diagonal_mul_eq ε
    (mem_unitaryGroupOf_iff.1 g.property)

/-- Let the doubled Harish-Chandra parameter `l : HCParam ε` satisfy `l.HasLargeGap h`, i.e. have
gap `c = 500 (card n)³ + h`: its entries are distinct, have the parity of `card n - 1`, and differ
by at least `2 c` where the signs `ε` differ. Then for `g` in `USign ε`, the unitary group of
`diag ε`, `‖l.dsCoeff g‖ ^ 4` is at most `(1 + ‖y‖²)⁻¹ ^ h`, where the noncompact part
`y = noncompactPart ε g` keeps the entries `g i j` with `ε i ≠ ε j` and is zero elsewhere. -/
lemma norm_dsCoeff_pow_four_le {h : ℕ} [hg : l.HasLargeGap h] (g : USign ε) :
    ‖l.dsCoeff g‖ ^ 4 ≤ (1 + ‖noncompactPart ε g‖ ^ 2)⁻¹ ^ h := by
  set y : Matrix n n ℂ := noncompactPart ε g with hy
  have h_det : 1 + ‖y‖ ^ 2 ≤ ‖(blockDiagPart ε g).det‖ ^ 2 := by
    calc 1 + ‖y‖ ^ 2 ≤ ‖(1 + yᴴ * y).det‖ := one_add_norm_sq_le_norm_det_one_add y
      _ = ‖(blockDiagPart ε g).det‖ ^ 2 := by
          rw [hy, ← conjTranspose_blockDiagPart_mul_blockDiagPart, det_mul, det_conjTranspose,
            norm_mul, norm_star, sq]
  have h_coeff : ‖l.dsCoeff g‖ ^ 2 ≤ 1 / ‖(blockDiagPart ε g).det‖ ^ h :=
    (le_div_iff₀ (by simp)).2 (norm_dsCoeff_sq_mul_det_pow_le_one hg le_add_self g)
  calc ‖l.dsCoeff g‖ ^ 4 = (‖l.dsCoeff g‖ ^ 2) ^ 2 := by ring
    _ ≤ (1 / ‖(blockDiagPart ε g).det‖ ^ h) ^ 2 := by gcongr
    _ = (‖(blockDiagPart ε g).det‖ ^ 2)⁻¹ ^ h := by simp [sq, mul_pow]
    _ ≤ (1 + ‖y‖ ^ 2)⁻¹ ^ h := by gcongr

namespace IsLaplaceDatum

variable (hj : IsLaplaceDatum l k j τ B e φ) (hB : 1 ≤ B) (s : S)
include hj hB

/-- Let `l`, `k` be doubled Harish-Chandra parameters for the signs `ε`, `η`, and let
`j : S →* U(ε) × U(η)` (`U(ε) = USign ε`) satisfy `IsLaplaceDatum` for the splitting
`e : X ⊕ Fin M ≃ n` and the map `τ : X → m`. Then the weights `μ`, `μ'` of the lowest `K`-types of
`l` and `k` are `0` on the images of `X` under `e` and `τ`. Elsewhere `μ` is in `[-3 B, -B]`. `μ'`
is nonnegative, and at most `3 B` if `η` takes both signs. For `(g, g') = j s` the number
`φ s = tr (μ (g - 1)) - tr (μ' (g' - 1))` is imaginary. Assume `1 ≤ B`. The rows of
`g - 1 = (subOnePair j s).1` off `X` have squared norm at most `6 (‖y‖² + ‖y'‖²)`. Here
`y = noncompactPart ε g` and `y' = noncompactPart η g'` keep the entries at indices of opposite
signs. -/
lemma norm_intDiagonal_mul_subOnePair_sq_le :
    ‖intDiagonal (offBlockIndicator e) * (subOnePair j s).1‖ ^ 2 ≤
      6 * (‖noncompactPart ε (j s).1‖ ^ 2 + ‖noncompactPart η (j s).2‖ ^ 2) := by
  -- Sum the row relations of `g` with the weights `-l.lowestKType`, those of `g'` with the weights
  -- `k.lowestKType`, and add: the real parts of the traces cancel.
  have h_fst := norm_sq_add_re_trace_le (j s).1 B (3 * B) (offBlockIndicator e) (-l.lowestKType)
    (fun i ↦ by
      obtain ⟨x | a, rfl⟩ := e.surjective i
      · simp [offBlockIndicator, hj.weight_eq_zero]
      · simpa [offBlockIndicator, le_neg] using (hj.weight_mem a).2)
    (fun i _ _ ↦ by
      obtain ⟨x | a, rfl⟩ := e.surjective i
      · simpa [hj.weight_eq_zero] using zero_le_one.trans hB
      · simpa [neg_le] using (hj.weight_mem a).1)
  have h_snd := norm_sq_add_re_trace_le (j s).2 0 (3 * B) 0 k.lowestKType
    (fun i ↦ by simpa using (hj.weight_nonneg_and_le i i).1)
    fun i i' ↦ (hj.weight_nonneg_and_le i i').2
  have h_neg : (intDiagonal (-l.lowestKType) * ((j s).1 - 1)).trace.re =
      -(intDiagonal l.lowestKType * ((j s).1 - 1)).trace.re := by
    simp [← diagonal_neg]
  rw [h_neg] at h_fst
  rw [zero_mul, zero_add] at h_snd
  -- The two weighted traces differ by `φ s`, which is imaginary.
  have h_traces := hj.re_phase_eq_zero s
  rw [← hj.phase_eq s, phase, sub_re] at h_traces
  exact le_of_mul_le_mul_left (by linarith) (zero_lt_one.trans_le hB)

/-- In the setting of `IsLaplaceDatum.norm_intDiagonal_mul_subOnePair_sq_le`, let `(g, g') = j s`.
The columns of `g - 1 = (subOnePair j s).1` off `X` have squared norm at most `6 (‖y‖² + ‖y'‖²)`,
for the noncompact parts `y = noncompactPart ε g` and `y' = noncompactPart η g'`. -/
lemma norm_subOnePair_mul_intDiagonal_sq_le :
    ‖(subOnePair j s).1 * intDiagonal (offBlockIndicator e)‖ ^ 2 ≤
      6 * (‖noncompactPart ε (j s).1‖ ^ 2 + ‖noncompactPart η (j s).2‖ ^ 2) := by
  -- Apply the bound for the rows to `g⁻¹ = ε gᴴ ε`.
  have h_inv : intDiagonal (offBlockIndicator e) * (subOnePair j s⁻¹).1 =
      signMatrix ε * ((subOnePair j s).1 * intDiagonal (offBlockIndicator e))ᴴ * signMatrix ε := by
    change _ = formAdjoint ε ε _
    rw [formAdjoint_mul (η := ε), formAdjoint_intDiagonal, formAdjoint_sub_one]
    simp only [map_inv, Prod.fst_inv]
  calc ‖(subOnePair j s).1 * intDiagonal (offBlockIndicator e)‖ ^ 2
      = ‖intDiagonal (offBlockIndicator e) * (subOnePair j s⁻¹).1‖ ^ 2 := by
        rw [h_inv, norm_signMatrix_mul_conjTranspose_mul_signMatrix]
    _ ≤ 6 * (‖noncompactPart ε (j s⁻¹).1‖ ^ 2 + ‖noncompactPart η (j s⁻¹).2‖ ^ 2) :=
        hj.norm_intDiagonal_mul_subOnePair_sq_le hB s⁻¹
    _ = 6 * (‖noncompactPart ε (j s).1‖ ^ 2 + ‖noncompactPart η (j s).2‖ ^ 2) := by
        rw [map_inv, Prod.fst_inv, Prod.snd_inv, norm_noncompactPart_inv,
          norm_noncompactPart_inv]

end IsLaplaceDatum

/-- In the second factor of a Laplace datum, the sign `η` is `+1` on the image of `τ`. -/
private lemma IsLaplaceDatum.sign_right (hj : IsLaplaceDatum l k j τ B e φ) (x : X) :
    η (τ x) = 1 :=
  (hj.sign_weight_right x).1

/-- Left-multiplying `s` by an element `s₀` whose image under `j` acts as `u` on the `X`-blocks
(via `e ∘ Sum.inl` and `τ`) and fixes the remaining coordinates leaves `l.laplaceIntegrand k j φ`
unchanged. -/
private lemma IsLaplaceDatum.laplaceIntegrand_mul_eq (hj : IsLaplaceDatum l k j τ B e φ)
    {u : Matrix X X ℂ} {s₀ : S}
    (hs₀_fst : ((j s₀).1 : Matrix n n ℂ) - 1 =
      inclMatrix ℂ (e ∘ .inl) * ((u - 1) * (inclMatrix ℂ (e ∘ .inl))ᴴ))
    (hs₀_snd : ((j s₀).2 : Matrix m m ℂ) - 1 = inclMatrix ℂ τ * ((u - 1) * (inclMatrix ℂ τ)ᴴ))
    (s : S) :
    l.laplaceIntegrand k j φ (s₀ * s) = l.laplaceIntegrand k j φ s := by
  have hτ_weight (x : X) : k.lowestKType (τ x) = 0 := (hj.sign_weight_right x).2
  have h_phase : φ s₀ = 0 := by
    simp [← hj.phase_eq, phase, intDiagonal_mul_sub_one_eq_zero hj.weight_eq_zero hs₀_fst,
      intDiagonal_mul_sub_one_eq_zero hτ_weight hs₀_snd]
  have h_coeff_fst : l.dsCoeff (j (s₀ * s)).1 = l.dsCoeff (j s).1 := by
    rw [map_mul]
    exact dsCoeff_mul_eq_of_sub_one_eq_inclMatrix hj.sign_inl hj.weight_eq_zero hs₀_fst _
  have h_coeff_snd : k.dsCoeff (j (s₀ * s)).2 = k.dsCoeff (j s).2 := by
    rw [map_mul]
    exact dsCoeff_mul_eq_of_sub_one_eq_inclMatrix hj.sign_right hτ_weight hs₀_snd _
  rw [laplaceIntegrand, laplaceIntegrand, h_coeff_fst, h_coeff_snd, hj.phase_mul, h_phase, zero_add]

/-- Let `l`, `k` be doubled Harish-Chandra parameters for the signs `ε`, `η`, and let
`j : S →* U(ε) × U(η)` satisfy `IsLaplaceDatum`. Its image then contains `U(X)`, placed by
`e : X ⊕ Fin M ≃ n` in the first factor and by `τ : X → m` in the second, on indices where the sign
is `+1` and the weight of the lowest `K`-type is `0`; the bounds on the weights in terms of `B` are
not used. Let `u ∈ U(X)`. For each `s` there is `t` such that the block `onBlock e` on `X` of the
first component of `j t` is `u` times that of `j s`, while `laplaceIntegrand` and the norms of both
noncompact parts agree at `s` and `t`. -/
lemma IsLaplaceDatum.exists_laplaceIntegrand_eq_and_onBlock_eq (hj : IsLaplaceDatum l k j τ B e φ)
    {u : Matrix X X ℂ} (hu : u ∈ unitaryGroup X ℂ) (s : S) :
    ∃ t : S, l.laplaceIntegrand k j φ s = l.laplaceIntegrand k j φ t ∧
      onBlock e (j t).1 = u * onBlock e (j s).1 ∧
      ‖noncompactPart ε (j t).1‖ = ‖noncompactPart ε (j s).1‖ ∧
      ‖noncompactPart η (j t).2‖ = ‖noncompactPart η (j s).2‖ := by
  -- Take `t = s₀ s`, where `j s₀` is the diagonal copy of `u`.
  obtain ⟨s₀, hs₀⟩ := hj.exists_diagonal u hu
  obtain ⟨hs₀_fst, hs₀_snd⟩ :
      ((j s₀).1 : Matrix n n ℂ) - 1 =
          inclMatrix ℂ (e ∘ .inl) * ((u - 1) * (inclMatrix ℂ (e ∘ .inl))ᴴ) ∧
        ((j s₀).2 : Matrix m m ℂ) - 1 = inclMatrix ℂ τ * ((u - 1) * (inclMatrix ℂ τ)ᴴ) := by
    simpa [Matrix.mul_assoc] using hs₀
  refine ⟨s₀ * s, (hj.laplaceIntegrand_mul_eq hs₀_fst hs₀_snd s).symm, ?_, ?_, ?_⟩
  · rw [map_mul, Prod.fst_mul, Subgroup.coe_mul, Units.val_mul, eq_add_of_sub_eq hs₀_fst]
    ext x y
    simp [inclMatrix, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_apply, Matrix.one_apply, sub_mul]
  · rw [map_mul]
    exact norm_noncompactPart_mul_of_mem_blockDiagAlg
      (mem_blockDiagAlg_of_sub_one_eq_inclMatrix hj.sign_inl hs₀_fst) _
  · rw [map_mul]
    exact norm_noncompactPart_mul_of_mem_blockDiagAlg
      (mem_blockDiagAlg_of_sub_one_eq_inclMatrix hj.sign_right hs₀_snd) _

/-- Let `j` satisfy `IsLaplaceDatum`, of which only `tr (g - 1) = tr (g' - 1)` is used. For
`(g, g') = j s` with noncompact parts `y = noncompactPart ε g` and `y' = noncompactPart η g'`, one
has `‖g' - 1‖² = ‖g - 1‖² - 2 ‖y‖² + 2 ‖y'‖²`. -/
lemma IsLaplaceDatum.norm_snd_sq (hj : IsLaplaceDatum l k j τ B e φ) (s : S) :
    ‖(subOnePair j s).2‖ ^ 2 =
      ‖(subOnePair j s).1‖ ^ 2 - 2 * ‖noncompactPart ε (j s).1‖ ^ 2 +
        2 * ‖noncompactPart η (j s).2‖ ^ 2 := by
  linarith [norm_sub_one_sq (j s).1, norm_sub_one_sq (j s).2,
    congrArg Complex.re (hj.trace_eq s)]

/-- If at `t : S` the noncompact parts of `j t` satisfy `‖y‖² + ‖y'‖² ≤ r²` and the `X`-block of
`(subOnePair j t).1` has norm at most `r`, then both components of `subOnePair j t` have Frobenius
norm at most `4 r`. -/
private lemma IsLaplaceDatum.norm_subOnePair_le_four_mul
    (hj : IsLaplaceDatum l k j τ B e φ) {r : ℝ} (hB : 1 ≤ B) (hr : 0 ≤ r) (t : S)
    (ht : ‖noncompactPart ε (j t).1‖ ^ 2 + ‖noncompactPart η (j t).2‖ ^ 2 ≤ r ^ 2)
    (h_block : ‖onBlock e (subOnePair j t).1‖ ≤ r) :
    ‖(subOnePair j t).1‖ ≤ 4 * r ∧ ‖(subOnePair j t).2‖ ≤ 4 * r := by
  -- The rows and the columns off `X` contribute `6 r²` each, the block on `X` contributes `r²`.
  have h_fst : ‖(subOnePair j t).1‖ ^ 2 ≤ 13 * r ^ 2 := by
    have h_block_le : ‖onBlock e (subOnePair j t).1‖ ^ 2 ≤ r ^ 2 := by gcongr
    linarith [norm_sq_le_rows_add_columns_add_block e (subOnePair j t).1,
      hj.norm_intDiagonal_mul_subOnePair_sq_le hB t, hj.norm_subOnePair_mul_intDiagonal_sq_le hB t]
  have h_snd : ‖(subOnePair j t).2‖ ^ 2 ≤ 15 * r ^ 2 := by
    linarith [hj.norm_snd_sq t, sq_nonneg ‖noncompactPart ε (j t).1‖]
  have h_root {x : ℝ} (hx : x ^ 2 ≤ 15 * r ^ 2) : x ≤ 4 * r :=
    le_of_sq_le_sq (by linarith [sq_nonneg r]) (by positivity)
  exact ⟨h_root (by linarith [sq_nonneg r]), h_root h_snd⟩

/-- **Localization.** Let `l`, `k` be doubled Harish-Chandra parameters for the signs `ε`, `η`, with
weights `μ`, `μ'` of the lowest `K`-types, and let `j : S →* U(ε) × U(η)` satisfy `IsLaplaceDatum`:
its image contains `U(X)` diagonally on indices of weight `0`; for `(g, g') = j s` the traces of
`g - 1` and `g' - 1` agree and `φ s = tr (μ (g - 1)) - tr (μ' (g' - 1))` is imaginary and additive
in `s`; `μ` lies in `[-3 B, -B]` off `X` and `μ'` is nonnegative and, if `η` takes both signs, at
most `3 B`. Let `1 ≤ B`, so that `μ` is negative off `X`, and `0 ≤ r ≤ 1 / 6`. If the noncompact
parts `y`, `y'` of the components of `j s` have `‖y‖² + ‖y'‖² ≤ r²`, then `laplaceIntegrand` has the
same value at `s` and at some `t` such that both components of `subOnePair j t = j t - 1` have
Frobenius norm at most `4 r`. -/
lemma IsLaplaceDatum.exists_laplaceIntegrand_eq_and_norm_subOnePair_le
    (hj : IsLaplaceDatum l k j τ B e φ) (r : ℝ) (hB : 1 ≤ B)
    (hr : 0 ≤ r) (hr_small : r ≤ 6⁻¹) (s : S)
    (hs : ‖noncompactPart ε (j s).1‖ ^ 2 + ‖noncompactPart η (j s).2‖ ^ 2 ≤ r ^ 2) :
    ∃ t : S, l.laplaceIntegrand k j φ s = l.laplaceIntegrand k j φ t ∧
      ‖(subOnePair j t).1‖ ≤ 4 * r ∧
      ‖(subOnePair j t).2‖ ≤ 4 * r := by
  -- The block `a` of `(j s).1` on `X` is almost unitary, hence invertible as `r ≤ 1 / 6`. After
  -- translation by the inverse of its unitary part, the block on `X` is near `1`; the translation
  -- keeps the norms of the noncompact parts, so the rows and columns off `X` are still near those
  -- of `1`. The equality of the traces then bounds the second component.
  set a : Matrix X X ℂ := onBlock e (j s).1
  have h_gram : ‖aᴴ * a - 1‖ ≤ 6 * r ^ 2 :=
    calc ‖aᴴ * a - 1‖ ≤ ‖intDiagonal (offBlockIndicator e) * (subOnePair j s).1‖ ^ 2 :=
          norm_onBlock_gram_sub_one_le e hj.sign_inl (j s).1
      _ ≤ 6 * r ^ 2 := by linarith [hj.norm_intDiagonal_mul_subOnePair_sq_le hB s]
  -- Write `a = k₁ * z₁` with `k₁` unitary and `z₁` within `r` of `1`.
  obtain ⟨k₁, hk₁, z₁, h_polar, hz₁_near⟩ :=
    exists_unitary_mul_norm_sub_one_le hr hr_small h_gram
  have hk₁_inv : k₁ᴴ * k₁ = 1 := mem_unitaryGroup_iff'.1 hk₁
  obtain ⟨t, h_value, h_block, hy, hy'⟩ :
      ∃ t : S, l.laplaceIntegrand k j φ s = l.laplaceIntegrand k j φ t ∧
        onBlock e (j t).1 = star k₁ * a ∧
        ‖noncompactPart ε (j t).1‖ = ‖noncompactPart ε (j s).1‖ ∧
        ‖noncompactPart η (j t).2‖ = ‖noncompactPart η (j s).2‖ :=
    hj.exists_laplaceIntegrand_eq_and_onBlock_eq (Unitary.star_mem hk₁) s
  have h_on : onBlock e (subOnePair j t).1 = z₁ - 1 := by
    calc onBlock e (subOnePair j t).1 = onBlock e (j t).1 - 1 := by ext x y; simp [Matrix.one_apply]
      _ = k₁ᴴ * (k₁ * z₁) - 1 := by rw [h_block, ← h_polar, star_eq_conjTranspose]
      _ = z₁ - 1 := by rw [← mul_assoc, hk₁_inv, one_mul]
  rw [← hy, ← hy'] at hs
  exact ⟨t, h_value, hj.norm_subOnePair_le_four_mul hB hr t hs (by rwa [h_on])⟩

end New.DiscreteSeries

end Localization

end
