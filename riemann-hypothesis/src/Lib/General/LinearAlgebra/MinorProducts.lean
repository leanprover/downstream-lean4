module

import TauCeti.Analysis.Matrix.PosSemidef.Determinant
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.LinearAlgebra.Matrix.PrincipalMinorProd
import TauCeti.LinearAlgebra.Matrix.Triangular
public import Lib.DiscreteSeries.FlenstedJensen.Defs
import Lib.General.Analysis.HolomorphicIntegrals

/-!
# Products of principal minors and Fischer's inequality

For an integer vector `w` and an invertible complex matrix `x`, m_w(x) = `New.weightMinors w x` is
the product over all integers `t` of the principal minors `New.principalMinor` of `x` on
`{i | t ≤ w i}`. The factors with `t ≤ 0` are divided by `x.det`. The file develops the calculus of
m_w and the closure properties of the invertible triangular matrices `New.IsBorelMatrix o`.

## Main definitions and results

* `New.weightMinors_eq_det_zpow_mul_prod`: the finite form `x.det ^ a * ∏_{a < t ≤ b}` of minors,
  when `a ≤ w ≤ b`.
* `New.fischer_det_inequality`: for a positive semidefinite matrix in 2×2 block form,
  |det z| ≤ |det z₁₁| · |det z₂₂|.
* `New.fischer_inequality`: for positive semidefinite z, the principal minor
  (`New.principalMinor`) on a disjoint union of two index sets is at most, in absolute value, the
  product of the two principal minors.
-/

@[expose] public section

/-!
## The products m_w of principal minors and invertible triangular matrices

The matrices with `New.IsBorelMatrix o` (invertible, `b i j = 0` when `o j < o i`) are closed under
products and inverses. For injective `o` their diagonal entries are non-zero and multiply.
-/

namespace New

open Matrix Finset Complex ComplexConjugate Norms.L2Operator DiscreteSeries

variable {n : Type} [Fintype n]
  {w o : n → ℤ} {x b b' : Matrix n n ℂ} {p : n → Prop} {c : ℤ} {d : n → ℂ} [DecidablePred p]

/-! ### The functions `New.weightMinors w` -/

/-- Every entry `w i` of an integer vector lies between `-∑ j, |w j|` and `∑ j, |w j|`, so these
two sums can serve as the bounds `a`, `b` in `New.weightMinors_eq_det_zpow_mul_prod`. -/
theorem DiscreteSeries.neg_sum_abs_le_and_le_sum_abs (w : n → ℤ) (i : n) :
    -∑ j : n, |w j| ≤ w i ∧ w i ≤ ∑ j : n, |w j| :=
  abs_le.1 (single_le_sum (fun j _ ↦ abs_nonneg (w j)) (mem_univ i))

variable [DecidableEq n]

/-- The minor product `weightMinors w` is invariant under matrix transposition: `xᵀ`. -/
theorem weightMinors_transpose : weightMinors w xᵀ = weightMinors w x := by simp [weightMinors]

/-- Complex conjugation of `weightMinors w x` equals the minor product of `xᴴ`. -/
lemma conj_weightMinors : conj (weightMinors w x) = weightMinors w xᴴ := by
  have h_map (F : ℤ → ℂ) : conj (∏ᶠ t, F t) = ∏ᶠ t, conj (F t) := conjAe.toMulEquiv.map_finprod F
  simp [weightMinors, h_map, apply_ite conj]

/-- For invertible `x`, the product of principal minors `weightMinors` for the weight `-w` at `x` is
the one for `w` at `x⁻¹`. -/
theorem weightMinors_neg (hx : x.det ≠ 0) (w : n → ℤ) :
    weightMinors (-w) x = weightMinors w x⁻¹ := by
  -- Reindex the levels of `weightMinors (-w) x` by `t ↦ 1 - t`. The set `{i | 1 - t ≤ -w i}` is
  -- the complement of `{i | t ≤ w i}`, so the factors agree level by level by Jacobi's identity:
  -- the minor of `x⁻¹` on a set is the minor of `x` on the complement, divided by `x.det`.
  rw [weightMinors, weightMinors, ← finprod_comp_equiv (.subLeft (1 : ℤ))]
  refine finprod_congr fun t ↦ ?_
  have h_compl : principalMinor x (1 - t ≤ (-w) ·) = principalMinor x (¬t ≤ w ·) := by
    congr
    grind [Pi.neg_apply]
  rw [Equiv.subLeft_apply, h_compl, jacobi_complementary_minor hx, det_nonsing_inv,
    Ring.inverse_eq_inv']
  grind

/-- For invertible `x` and integers `a`, `b` with `a ≤ w i ≤ b` for all `i`: the product of
principal minors `m_w(x) = weightMinors w x` is `x.det ^ a` times the product over the levels
`a < t ≤ b` of the principal minor of `x` on `{i | t ≤ w i}`. -/
theorem weightMinors_eq_det_zpow_mul_prod (hx : x.det ≠ 0) (a b : ℤ)
    (hw : ∀ i : n, a ≤ w i ∧ w i ≤ b) :
    weightMinors w x = x.det ^ a * ∏ t ∈ Ioc a b, principalMinor x (t ≤ w ·) := by
  obtain ⟨h_sub_pos, h_sub_nonpos, h_sub⟩ : Ioc 0 a ⊆ Icc (-|a|) (|a| ⊔ b) ∧
      Ioc a 0 ⊆ Icc (-|a|) (|a| ⊔ b) ∧ Ioc a b ⊆ Icc (-|a|) (|a| ⊔ b) := by grind
  -- For `t ≤ a` the minor is `x.det` and for `b < t` it is `1`. So the factors of `weightMinors`
  -- are `1` outside the interval `[-|a|, max |a| b]`.
  have h_low (t : ℤ) (ht : t ≤ a) : principalMinor x (t ≤ w ·) = x.det := by
    grind [principalMinor_of_forall]
  have h_high (t : ℤ) (ht : b < t) : principalMinor x (t ≤ w ·) = 1 := by
    grind [principalMinor_of_forall_not]
  have h_supp : (fun t : ℤ ↦ principalMinor x (t ≤ w ·) / ite (t ≤ 0) x.det 1).mulSupport ⊆
      Icc (-|a|) (|a| ⊔ b) := by
    refine Function.mulSupport_subset_iff'.2 fun t ht ↦ ?_
    grind
  -- The factor at `t` is `x.det` if `0 < t ≤ a`; otherwise it is the minor if `a < t ≤ b`
  -- (else `1`), divided by `x.det` if `a < t ≤ 0`.
  have h_factor (t : ℤ) : principalMinor x (t ≤ w ·) / ite (t ≤ 0) x.det 1 =
      ite (t ∈ Ioc 0 a) x.det 1 / ite (t ∈ Ioc a 0) x.det 1 *
        ite (t ∈ Ioc a b) (principalMinor x (t ≤ w ·)) 1 := by
    grind
  -- The powers of `x.det` from `Ioc 0 a` and `Ioc a 0` (one is empty) combine to `x.det ^ a`.
  have h_pow : x.det ^ #(Ioc 0 a) / x.det ^ #(Ioc a 0) = x.det ^ a := by
    simp [← zpow_natCast, ← zpow_sub₀ hx]
  rw [weightMinors, finprod_eq_prod_of_mulSupport_subset _ h_supp,
    prod_congr rfl fun t _ ↦ h_factor t]
  simp only [prod_mul_distrib, prod_div_distrib, prod_ite_mem, inter_eq_right.2 h_sub_pos,
    inter_eq_right.2 h_sub_nonpos, inter_eq_right.2 h_sub, prod_const, h_pow]

/-- The product of principal minors `m_w` is complex analytic at every invertible matrix. -/
lemma analyticAt_weightMinors (hx : x.det ≠ 0) : AnalyticAt ℂ (weightMinors w) x := by
  -- Near `x` the determinant does not vanish, so there `weightMinors w` is a power of the
  -- determinant times a finite product of principal minors, which is differentiable.
  let S : ℤ := ∑ j, |w j|
  have h_det : ∀ᶠ y in nhds x, y.det ≠ 0 := ContinuousAt.eventually_ne (by fun_prop) hx
  have h_formula : (fun y ↦ y.det ^ (-S) * ∏ t ∈ Ioc (-S) S, principalMinor y (t ≤ w ·)) =ᶠ[nhds x]
      weightMinors w := h_det.mono fun _ hy ↦
    (weightMinors_eq_det_zpow_mul_prod hy _ _ (neg_sum_abs_le_and_le_sum_abs w)).symm
  refine (analyticAt_of_eventually_differentiableAt (h_det.mono fun y hy ↦ ?_)).congr h_formula
  -- Expand the determinants as polynomials in the entries; the product is indexed by a subtype
  -- for `fun_prop`.
  simp_rw [← (Ioc (-S) S).prod_coe_sort, principalMinor_eq_det, det_apply'] at hy ⊢
  fun_prop (disch := tauto)

/-- For the constant weight `c`, `weightMinors` of an invertible `x` is `x.det ^ c`. -/
@[simp]
theorem weightMinors_const (hx : x.det ≠ 0) (c : ℤ) :
    weightMinors (fun _ : n ↦ c) x = x.det ^ c := by
  simp [weightMinors_eq_det_zpow_mul_prod hx c c]

/-- The weight obtained from `w` by adding `c` on the indices satisfying `p`. -/
private abbrev shiftWeight (w : n → ℤ) (p : n → Prop) [DecidablePred p] (c : ℤ) : n → ℤ :=
  fun i ↦ w i + if p i then c else 0

/-- For `c ≥ 0`, a predicate `p` whose entries lie above the rest (`w j ≤ w i` for `p i`, `¬p j`)
with minimum `w m` on `p`, and `|w i| ≤ B`, removing the `c` levels `Ioc (w m) (w m + c)` from the
product of principal minors for `shiftWeight w p c` over `Ioc (-B) (B + c)` recovers the product
for `w` over `Ioc (-B) B`. -/
private lemma prod_principalMinor_sdiff_Ioc_add_ite (hc : 0 ≤ c)
    (h_top : ∀ i j : n, p i → ¬p j → w j ≤ w i) {m : n} (hm : p m)
    (h_min : ∀ i : n, p i → w m ≤ w i) {B : ℤ} (hB : ∀ i : n, |w i| ≤ B) :
    ∏ t ∈ Ioc (-B) (B + c) \ Ioc (w m) (w m + c),
        principalMinor x (t ≤ shiftWeight w p c ·) =
      ∏ t ∈ Ioc (-B) B, principalMinor x (t ≤ w ·) := by
  -- Close the gap: shift the levels above `w m + c` down by `c`.
  let down : ℤ → ℤ := fun t ↦ if t ≤ w m then t else t - c
  let up : ℤ → ℤ := fun t ↦ if t ≤ w m then t else t + c
  have h_level (t : ℤ) (ht : t ∈ Ioc (-B) (B + c) \ Ioc (w m) (w m + c)) :
      principalMinor x (t ≤ shiftWeight w p c ·) = principalMinor x (down t ≤ w ·) := by
    congr
    grind
  exact prod_nbij' down up (by grind) (by grind) (by grind) (by grind) h_level

/-- For invertible x, an integer c ≥ 0 and a set p of indices with w_j ≤ w_i for i in p, j not
in p: adding c to the entries of w on p multiplies m_w(x) = `weightMinors w x` (the product over
the levels t of the principal minors on {i | t ≤ w i}, normalised by det x) by the c-th power of
the principal minor on p. -/
theorem weightMinors_add_ite (hx : x.det ≠ 0) (hc : 0 ≤ c)
    (h_top : ∀ i j : n, p i → ¬p j → w j ≤ w i) :
    weightMinors (fun i : n ↦ w i + (if p i then c else 0)) x =
      weightMinors w x * principalMinor x p ^ c := by
  -- Let `w m` be the least weight on `p`. The level sets `{i | t ≤ w i + c·[p i]}` of the new
  -- weight are those of `w` for `t ≤ w m`, equal `p` for the `c` levels `w m < t ≤ w m + c`, and
  -- are those of `w` at level `t - c` above.
  by_cases! hp : ∀ i, ¬p i
  · simp [hp, principalMinor_of_forall_not]
  obtain ⟨m, hm, h_min⟩ : ∃ m ∈ ({i | p i} : Finset n), ∀ i ∈ ({i | p i} : Finset n), w m ≤ w i :=
    exists_min_image {i | p i} w (hp.imp (by simp))
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ i, |w i| ≤ B := Finite.exists_le (|w ·|)
  set w' : n → ℤ := shiftWeight w p c
  have h_middle :
      ∏ t ∈ Ioc (w m) (w m + c), principalMinor x (t ≤ w' ·) = principalMinor x p ^ c := by
    have h_eq (t : ℤ) (ht : t ∈ Ioc (w m) (w m + c)) :
        principalMinor x (t ≤ w' ·) = principalMinor x p := by
      congr
      grind
    simp [prod_eq_pow_card h_eq, ← zpow_natCast, hc]
  have h_rest : ∏ t ∈ Ioc (-B) (B + c) \ Ioc (w m) (w m + c), principalMinor x (t ≤ w' ·) =
      ∏ t ∈ Ioc (-B) B, principalMinor x (t ≤ w ·) :=
    prod_principalMinor_sdiff_Ioc_add_ite hc h_top (by simpa using hm)
      (fun i hi ↦ h_min i (by simpa using hi)) hB
  rw [weightMinors_eq_det_zpow_mul_prod hx (-B) (B + c) (by grind),
    weightMinors_eq_det_zpow_mul_prod hx (-B) B (by grind),
    ← prod_sdiff (by grind : Ioc (w m) (w m + c) ⊆ Ioc (-B) (B + c)), h_rest, h_middle, mul_assoc]

/-- For invertible `x` and `c ≥ 0`, the weight that is `c` on `p` and `0` elsewhere gives the
`c`-th power of the principal minor on `p`. -/
theorem DiscreteSeries.weightMinors_ite_eq_zpow (hx : x.det ≠ 0) (hc : 0 ≤ c) :
    weightMinors (fun i : n ↦ if p i then c else 0) x = principalMinor x p ^ c := by
  simpa [weightMinors_const hx] using weightMinors_add_ite (w := fun _ ↦ 0) hx hc (by simp)

/-- For any decidable predicate `p` on `n`, `New.principalMinor x p` agrees with Tau Ceti's
`Matrix.principalMinor` on the finset `{a | p a}`. -/
lemma principalMinor_eq_matrix_principalMinor (x : Matrix n n ℂ) (p : n → Prop)
    [DecidablePred p] :
    New.principalMinor x p = x.principalMinor {a | p a} := by
  let e : {a : n // p a} ≃ ({a | p a} : Finset n) :=
    Equiv.subtypeEquivRight fun a ↦ by simp
  rw [New.principalMinor, toBlock, Matrix.principalMinor_def]
  exact det_submatrix_equiv_self e (x.submatrix Subtype.val Subtype.val)

/-- For an invertible matrix, `weightMinors w x` agrees with Tau Ceti's `x.principalMinorProd w`. -/
lemma weightMinors_eq_principalMinorProd {x : Matrix n n ℂ} (hx : x.det ≠ 0) :
    weightMinors w x = x.principalMinorProd w := by
  let N : ℕ := univ.sup fun a ↦ (w a).natAbs
  have h_minor (t : ℤ) : New.principalMinor x (t ≤ w ·) = x.principalMinor {a | t ≤ w a} :=
    principalMinor_eq_matrix_principalMinor x (t ≤ w ·)
  have h_bound (a : n) : -(N : ℤ) ≤ w a ∧ w a ≤ N := by
    have ha : (w a).natAbs ≤ N := le_sup (f := fun a ↦ (w a).natAbs) (mem_univ a)
    omega
  -- The nonpositive levels contribute exactly N factors of the determinant.
  rw [weightMinors_eq_det_zpow_mul_prod hx _ _ h_bound, principalMinorProd_def,
    prod_div_distrib, ← prod_filter, Ioc_filter_le_of_le_right (Int.natCast_nonneg N), prod_const]
  rw [Int.card_Ioc, sub_neg_eq_add, zero_add, Int.toNat_natCast, _root_.zpow_neg,
    zpow_natCast, div_eq_mul_inv, mul_comm]
  exact congrArg (· * (x.det ^ N)⁻¹) (prod_congr rfl fun t _ ↦ h_minor t)

/-- For invertible `x` and a diagonal matrix with non-zero entries `d i`, multiplying `x` by the
diagonal on the left multiplies the product of principal minors `weightMinors w x` by
`∏ i, d i ^ w i`. -/
@[simp]
lemma weightMinors_diagonal_mul (hx : x.det ≠ 0) (hd : ∀ i : n, d i ≠ 0) :
    weightMinors w (diagonal d * x) = (∏ i : n, d i ^ w i) * weightMinors w x := by
  have h_det : (diagonal d * x).det ≠ 0 := by simp [prod_eq_zero_iff, hd, hx]
  -- A diagonal matrix is block triangular for the ordering by weight.
  rw [weightMinors_eq_principalMinorProd h_det, weightMinors_eq_principalMinorProd hx,
    (blockTriangular_diagonal (b := w) d).principalMinorProd_mul_left,
    principalMinorProd_diagonal hd]

@[simp]
theorem weightMinors_one : weightMinors w 1 = 1 := by simp [weightMinors]

/-- Shows that `weightMinors w` restricted to the diagonal torus is the character of
weight `w`. -/
@[simp]
theorem weightMinors_diagonal (hd : ∀ i : n, d i ≠ 0) :
    weightMinors w (diagonal d) = ∏ i : n, d i ^ w i := by
  simpa using weightMinors_diagonal_mul (x := 1) (by simp) hd

/-! ### Invertible triangular matrices -/

namespace IsBorelMatrix

/-- The product of two invertible block-triangular matrices for `o` is again `IsBorelMatrix o`. -/
theorem mul (hb : IsBorelMatrix o b) (hb' : IsBorelMatrix o b') :
    IsBorelMatrix o (b * b') := ⟨hb.1.mul hb'.1, by simp [hb.2, hb'.2]⟩

/-- The inverse of an invertible block-triangular matrix for `o` is again `IsBorelMatrix o`. -/
theorem inv (hb : IsBorelMatrix o b) : IsBorelMatrix o b⁻¹ := by
  let _ : Invertible b := b.invertibleOfIsUnitDet hb.2.isUnit
  exact ⟨blockTriangular_inv_of_blockTriangular hb.1, by simp [hb.2]⟩

/-- For injective `o`, every diagonal entry of a matrix with `New.IsBorelMatrix o` is nonzero. -/
theorem diag_ne_zero (ho : o.Injective) (hb : IsBorelMatrix o b) (i : n) :
    b i i ≠ 0 :=
  prod_ne_zero_iff.1 ((hb.1.det_eq_prod_diag ho).symm.trans_ne hb.2) i
    (mem_univ i)

/-- For injective `o`, diagonal entries of matrices with `New.IsBorelMatrix o` multiply. -/
theorem mul_apply_diag (ho : o.Injective) (hb : IsBorelMatrix o b)
    (hb' : IsBorelMatrix o b') (i : n) : (b * b') i i = b i i * b' i i :=
  Fintype.sum_eq_single i (by grind [IsBorelMatrix, BlockTriangular])

/-- For injective `o`, the diagonal entries of `b⁻¹` are the inverses of those of `b`. -/
theorem inv_apply_diag (ho : o.Injective) (hb : IsBorelMatrix o b) (i : n) :
    b⁻¹ i i = (b i i)⁻¹ := by
  -- Compare diagonal entries in `b⁻¹ * b = 1`.
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← mul_apply_diag ho hb.inv hb, nonsing_inv_mul _ hb.2.isUnit, Matrix.one_apply_eq]

end IsBorelMatrix

end New

/-! ## Fischer's inequality for principal minors of positive semidefinite matrices -/

section FischerInequality

open Matrix ComplexOrder Fin

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Fischer's inequality: for a positive semidefinite complex matrix z in 2×2 block form,
|det z| ≤ |det z₁₁| · |det z₂₂|, with z₁₁, z₂₂ the diagonal blocks. -/
theorem New.fischer_det_inequality {m : Type*} [Fintype m] [DecidableEq m]
    {z : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hz : z.PosSemidef) :
    ‖z.det‖ ≤ ‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖ := by
  have h₂₁ : z.toBlocks₁₂ᴴ = z.toBlocks₂₁ := congrArg toBlocks₂₁ hz.isHermitian.eq
  have hblocks : (fromBlocks z.toBlocks₁₁ z.toBlocks₁₂ z.toBlocks₁₂ᴴ z.toBlocks₂₂).PosSemidef := by
    rwa [h₂₁, fromBlocks_toBlocks]
  have hdet : z.det ≤ z.toBlocks₁₁.det * z.toBlocks₂₂.det := by
    simpa only [h₂₁, fromBlocks_toBlocks] using hblocks.det_fromBlocks_le
  rw [← norm_mul, ← Complex.re_eq_norm.mpr hz.det_nonneg]
  exact (Complex.le_def.mp hdet).1.trans (Complex.re_le_norm _)

/-- **Fischer's inequality.** Let `z` be positive semidefinite and let the index set `r` be the
disjoint union of `p` and `q`. Then the principal minor of `z` on `r` has norm at most the product
of the norms of the principal minors on `p` and `q`. -/
theorem New.fischer_inequality {z : Matrix n n ℂ} (hz : z.PosSemidef) (p q : n → Prop)
    {r : n → Prop} [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (h_disj : ∀ i : n, p i → ¬q i) (h_union : ∀ i : n, r i ↔ p i ∨ q i) :
    ‖principalMinor z r‖ ≤ ‖principalMinor z p‖ * ‖principalMinor z q‖ := by
  -- Reindex `r` as the disjoint union of `p` and `q`; the two diagonal blocks are then the
  -- principal submatrices on `p` and on `q`.
  let σ : {i // r i} ≃ {i // p i} ⊕ {i // q i} :=
    (Equiv.subtypeEquivRight h_union).trans (subtypeOrEquiv p q (by tauto))
  have h_reindexed : (reindex σ σ (z.toBlock r r)).PosSemidef := hz.submatrix _
  rw [principalMinor, ← det_reindex_self σ]
  exact fischer_det_inequality h_reindexed

end FischerInequality
