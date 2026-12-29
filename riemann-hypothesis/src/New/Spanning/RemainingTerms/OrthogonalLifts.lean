module

import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks
import TauCeti.LinearAlgebra.Matrix.Range
public import New.Spanning.RemainingTerms.BorderedDeterminant
public import Lib.General.NumberTheory.LatticeCovolumes
import Lib.Adelic.Adeles.StrongApproximation

/-!
# Orthogonal lifts and the two isotropic lists of a link

Let `γ` have cell rank `j`, let `Λ` be the lattice of a class, `A` the span of `e₁, …, e_ϱ`,
`I = A ∩ γ A`, and let `z` be the last vector of the frame, of norm `-N`. This file defines
orthogonal lifts of a basis `v` of the link of `γ`. These are vectors orthogonal to `A` and `γ A`
over the columns of `(0 | v)`, whose first columns form a basis of `I`. It proves that such lifts
exist and that they are isometric to `v` for `S.linkMetric` after a correction by their products
with `z` and `γ z`. It then adjoins two vectors `z'`, `z''` of norm `N` and computes the
discriminant of the isotropic lists `(e_a, z + z')` and `(γ e_a, γ z + z'')`, `a < j`. It also
shows that `torsionIndex k` divides the index of the classes of the `e_a` and `k e_a` in the
integral vectors of their span, for finite-adelic `k`.

Notions from other files:
* `framePair γ` has the columns `e₁, …, e_ϱ, z` and their images under `γ`;
  `isotropicFramePair γ` leaves out `z` and `γ z`.
* `linkMatrix γ` sends `t` to the middle coordinates of `t` and `γ⁻¹ t`; `link γ` is its image of
  the orthogonal complement of `A + γ A`.
* `HasCellRank j γ` says that `γ` has cell rank `j`: `NormOnePairOccursFrom j γ`, the leading
  `j`-minor of the products of the two frames is nonzero, and `S.termDisc γ ≠ 0` exactly when
  `j = ϱ + 1`.
* `isotropicRowsIndex j k` is the index, among the products of `Λ ∩ A` with the frame of `k`, of
  those from the `e_a`, `a < j`; `torsionIndex k` is the index of the lattice spanned by the
  `e_a` and `k e_a` in the integral vectors of their span.

## Main definitions and results

* `New.Filling.IsOrthogonalLift`, `New.Filling.exists_orthogonal_lift`: orthogonal lifts of a basis
  of the link, and their existence for `γ` of cell rank `j`.
* `New.Filling.abs_norm_det_gram_eq_abs_norm_subframeMinor_sq`,
  `New.Filling.isotropicRowsIndex_mul_dvd_submoduleIndex`: the discriminant of the two lists, and
  a divisor of the index attached to the classes of the `e_a` and `k e_a`, `a < j`.
-/

@[expose] public section

namespace New.Filling

open Matrix Fintype Equiv Fin Algebra Sum Submodule RingHom Pointwise

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {τ : Type}
  {S : Filling E 𝔰} {c c' : S.Classes} {j : Fin (𝔰.ϱ + 2)} {γ : S.G E}

/-! ### A basis of `I` and lifts of a basis of the link -/

/-- The indices `b ≥ j` of the basis vectors `e_b` of `A`. -/
abbrev IndexNotBelow (j : Fin (𝔰.ϱ + 2)) : Type := {a : Fin 𝔰.ϱ // ¬a.val < j}

/-- The vectors `z` and `k z`, as columns. -/
abbrev lastPair {R : Type} [CommRing R] [StarRing R] {T : 𝔰.Form R} (k : T.G) :
    Matrix 𝔰.BesselIndex (Unit ⊕ Unit) R :=
  (framePair k).submatrix id (.map (fun _ ↦ 𝔰.top) fun _ ↦ 𝔰.top)

/-- The matrix whose columns are the basis vectors `e*_b` with `b ≥ j`. -/
noncomputable def eStarCols (R : Type*) [Zero R] [One R] (j : Fin (𝔰.ϱ + 2)) :
    Matrix 𝔰.BesselIndex (IndexNotBelow j) R :=
  (diagonal 1).submatrix id (inr ∘ inr ∘ sumCompl (fun a : Fin 𝔰.ϱ ↦ a.val < j) ∘ inr)

/-- An orthogonal lift of `v` at cell rank `j`. The columns of `u` are orthogonal to the isotropic
space `A = ⟨e₁, …, e_ϱ⟩` and to `γ A`. The first ones, one for each index `b ≥ j`, are dual to the
vectors `e*_b` and are sent to zero by `linkMatrix γ` (the map to the middle coordinates of `t` and
`γ⁻¹ t`). The others are orthogonal to the `e*_b` and are sent to the columns of `v`. -/
structure IsOrthogonalLift (j : Fin (𝔰.ϱ + 2)) (γ : S.G E)
    (v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E)
    (u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E) : Prop where
  /-- The columns of `u` are orthogonal to `A` and `γ A`. -/
  orthogonal : (isotropicFramePair γ)ᴴ * S.ratGram * u = 0
  /-- The map `linkMatrix γ` kills the first columns of `u` and sends the others to those of `v`. -/
  linkMatrix_mul : linkMatrix γ * u = fromCols 0 v
  /-- The first columns of `u` are dual to the `e*_b` with `b ≥ j`, the others are orthogonal to
  them. -/
  dual : (eStarCols E j)ᴴ * S.ratGram * u = fromCols 1 0

/-- Let `γ` have cell rank `j`. For any `d`, some vector of `A ∩ γ A`, where `A` is the span of the
isotropic `e_a`, has the coordinates `d a` at the indices `a ≥ j`. It is given by its coefficients
`x` in the frame `e₁, …, e_ϱ, z` (the columns of `frameImage 1`, `z` at the index `𝔰.top`), those of
its image under `γ⁻¹` being `y`. -/
lemma HasCellRank.exists_isotropic_inter_vector (hj : S.HasCellRank j γ) (d : Fin 𝔰.ϱ → E) :
    ∃ x y : Fin (𝔰.ϱ + 1) → E, x 𝔰.top = 0 ∧ y 𝔰.top = 0 ∧
      (∀ a : Fin 𝔰.ϱ, j.val ≤ a.val → x a.castSucc = d a) ∧
      γ⁻¹.val.val *ᵥ frameImage 1 *ᵥ x = frameImage 1 *ᵥ y := by
  by_cases h_low : j.val ≤ 𝔰.ϱ
  · obtain ⟨h_form, -, -⟩ := hj
    obtain ⟨y, x, hx, hxy⟩ := exists_frameImage_eq_of_normOnePairOccursFrom h_form.inv (snoc d 0)
    have hx_top : x 𝔰.top = 0 := (hx 𝔰.top h_low).trans (snoc_last ..)
    have h_last : star (y 𝔰.top) * y 𝔰.top = star (x 𝔰.top) * x 𝔰.top :=
      star_mul_last_eq_of_frameImage_eq hxy
    have hy_top : y 𝔰.top = 0 := by simpa [hx_top] using h_last
    have h_frame : γ⁻¹.val.val *ᵥ frameImage 1 *ᵥ x = frameImage 1 *ᵥ y :=
      (frameImage_mulVec _ x).symm.trans hxy.symm
    refine ⟨x, y, hx_top, hy_top, fun a ha ↦ ?_, h_frame⟩
    simpa using hx a.castSucc ha
  · exact ⟨0, 0, rfl, rfl, fun a ha ↦ by omega, by simp⟩

/-- For filling data `S` of shape `𝔰` over a CM field `E`, let `γ` have cell rank `j`, let `A` be
the span of the isotropic basis vectors `e₁, …, e_ϱ`, let `w` lie in `link γ`, and let
`target : IndexNotBelow j → E`. Then there is a vector `u : 𝔰.BesselIndex → E` that is orthogonal
to `A` and `γ A` for `S.ratGram`, maps to `w` under `linkMatrix γ`, and has pairings
`(eStarCols E j)ᴴ * S.ratGram *ᵥ u = target` with the dual basis vectors `e*_a` for `a ≥ j`. -/
private lemma HasCellRank.exists_orthogonal_lift_vec (hj : S.HasCellRank j γ)
    {w : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E} (hw : w ∈ link γ)
    (target : IndexNotBelow j → E) :
    ∃ u : 𝔰.BesselIndex → E,
      ((isotropicFramePair γ)ᴴ * S.ratGram) *ᵥ u = 0 ∧
      linkMatrix γ *ᵥ u = w ∧
      ((eStarCols E j)ᴴ * S.ratGram) *ᵥ u = target := by
  -- A vector `t` meets the first two conditions, as `w` lies in the link.
  obtain ⟨t, ht, ht_link⟩ : ∃ t : 𝔰.BesselIndex → E,
      t ∈ ((isotropicFramePair γ)ᴴ * S.ratGram).mulVecLin.ker ∧ linkMatrix γ *ᵥ t = w :=
    mem_map.1 hw
  obtain ⟨ht_eStar, ht_inv_eStar⟩ := orthogonal_isotropicFramePair_iff.1 ht
  let d : Fin 𝔰.ϱ → E := fun a ↦ if ha : ¬a.val < j then target ⟨a, ha⟩ else 0
  -- A vector of `A ∩ γ A` corrects the coordinates at the indices `≥ j`.
  obtain ⟨x, y, hx_top, hy_top, hx, hframe⟩ : ∃ x y : Fin (𝔰.ϱ + 1) → E,
      x 𝔰.top = 0 ∧ y 𝔰.top = 0 ∧
        (∀ a : Fin 𝔰.ϱ, j.val ≤ a.val → x a.castSucc = d a - t (inl a)) ∧
        γ⁻¹.val.val *ᵥ frameImage 1 *ᵥ x = frameImage 1 *ᵥ y :=
    hj.exists_isotropic_inter_vector (d - t ∘ inl)
  refine ⟨t + frameImage 1 *ᵥ x, ?_, ?_, ?_⟩
  · refine LinearMap.mem_ker.1 (orthogonal_isotropicFramePair_iff.2 ?_)
    rw [mulVec_add, hframe]
    simpa [frameImage_one_mulVec, ht_eStar] using ht_inv_eStar
  · have h_link_zero : linkMatrix γ *ᵥ (frameImage 1 *ᵥ x) = 0 := by
      rw [linkMatrix_mulVec, hframe]
      simp [frameImage_one_mulVec, hx_top, hy_top, funext_iff, Sum.forall]
    rw [mulVec_add, h_link_zero, ht_link, add_zero]
  · ext a
    -- The product with `e*_a` reads off the coordinate at `e_a`, where `x` is `d - t`.
    simpa [d, not_lt.1 a.property, eStarCols, frameImage_one_mulVec, init, mulVec, dotProduct,
      Matrix.mul_apply, Matrix.one_apply, eq_sub_iff_add_eq'] using hx a.val (not_lt.1 a.property)

/-- Let `A` be the span of the isotropic basis vectors `e₁, …, e_ϱ`, and let `e*_b` be the isotropic
basis vector dual to `e_b`. If `γ` has cell rank `j` and the columns of `v` span its link, then `v`
has an orthogonal lift `u`: its columns are orthogonal to `A` and `γ A`, their images in the link
are the columns of `(0 | v)`, and their products with the `e*_b`, `b ≥ j`, form the matrix
`(1 | 0)`. -/
lemma exists_orthogonal_lift [Fintype τ] (hj : S.HasCellRank j γ)
    {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E} (hL : colSpan v = link γ) :
    ∃ u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E, IsOrthogonalLift j γ v u := by
  -- Choose the lift of each column with the prescribed link image and dual coordinates.
  have h_col (b : IndexNotBelow j ⊕ τ) : (fromCols 0 v).col b ∈ link γ := by
    apply hL.le
    exact b.rec (fun _ ↦ zero_mem _) (col_mem_range_mulVecLin v)
  choose u h_orth h_link h_dual using fun b ↦
    hj.exists_orthogonal_lift_vec (h_col b) ((fromCols 1 0).col b)
  exact ⟨of fun i b ↦ u b i, ext_col h_orth, ext_col h_link, ext_col h_dual⟩

section OrthogonalLift

namespace IsOrthogonalLift

variable {τ : Type} {v : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) τ E}
  {u : Matrix 𝔰.BesselIndex (IndexNotBelow j ⊕ τ) E} (hu : IsOrthogonalLift j γ v u)
include hu

/-- Let `u` be an orthogonal lift. In its row of the isotropic basis vector `e_i`, `i ≥ j`, it has
the identity in its first block of columns and zero in the second. -/
lemma apply_inl (i : IndexNotBelow j) (a : IndexNotBelow j) :
    u (inl i.val) (inl a) = if i = a then 1 else 0 := by
  simpa [eStarCols, Matrix.mul_apply, Matrix.one_apply] using congrFun₂ hu.dual i (inl a)

/-- If `u` is an orthogonal lift (`IsOrthogonalLift j γ v u`), its first columns `u.toCols₁` are
orthogonal, for the form `S.ratGram`, to the columns of `isotropicFramePair γ`, which span `A` and
`γ A`. -/
lemma orthogonal_toCols₁ : (isotropicFramePair γ)ᴴ * S.ratGram * u.toCols₁ = 0 :=
  congrArg toCols₁ hu.orthogonal

/-- The second columns `u.toCols₂` of an orthogonal lift are orthogonal, for the form
`S.ratGram`, to the columns of `isotropicFramePair γ`. -/
lemma orthogonal_toCols₂ : (isotropicFramePair γ)ᴴ * S.ratGram * u.toCols₂ = 0 :=
  congrArg toCols₂ hu.orthogonal

/-- The map `linkMatrix γ` kills the first columns of an orthogonal lift. -/
lemma linkMatrix_mul_toCols₁ : linkMatrix γ * u.toCols₁ = 0 :=
  congrArg toCols₁ hu.linkMatrix_mul

/-- The first columns of an orthogonal lift lie in `A`. -/
lemma toCols₁_eq_fromRows : u.toCols₁ = fromRows u.toCols₁.toRows₁ 0 := by
  ext (a | a | a) y
  · rfl
  · simpa [linkMatrix, Matrix.mul_apply, Matrix.one_apply] using
      congrFun₂ hu.linkMatrix_mul_toCols₁ (inl a) y
  · simpa [Matrix.mul_apply, Matrix.one_apply, splitGram, apply_ite star] using
      congrFun₂ hu.orthogonal_toCols₁ (inl a) y

/-- The first columns of an orthogonal lift are orthogonal to the frame `γ e_a`, `γ z`. This is
stated for their coordinates in `A` and the products of the `e_a` with that frame. -/
lemma conjTranspose_isotropicRows_mul_eq_zero :
    (isotropicRows (S.frameProducts γ))ᴴ * u.toCols₁.toRows₁ = 0 := by
  have h_last : zRowBlockDiagonal (S.ratMiddle E) * linkMatrix γ * u.toCols₁ = 0 := by
    rw [Matrix.mul_assoc, hu.linkMatrix_mul_toCols₁, Matrix.mul_zero]
  have h_middle : u.toCols₁.toRows₂.toRows₁ = 0 :=
    congrArg (fun M ↦ M.toRows₂.toRows₁) hu.toCols₁_eq_fromRows
  rw [← neg_eq_zero, ← Matrix.mul_neg,
    isotropicRows_conjTranspose_mul_eq hu.orthogonal_toCols₁ h_last, h_middle, Matrix.mul_zero]

/-- The first columns of an orthogonal lift are orthogonal to both frames `e_a`, `z` and `γ e_a`,
`γ z`. -/
lemma toCols₁_mul_framePair : u.toCols₁ᴴ * S.ratGram * framePair γ = 0 := by
  have h_image : u.toCols₁.toRows₁ᴴ * isotropicRows (S.frameProducts γ) = 0 := by
    simpa using congrArg conjTranspose hu.conjTranspose_isotropicRows_mul_eq_zero
  rw [hu.toCols₁_eq_fromRows]
  ext a (b | b)
  · cases b using lastCases <;> simp [Matrix.mul_apply, Matrix.one_apply, splitGram]
  · simpa [Matrix.mul_apply, Matrix.one_apply, frameGram, splitGram] using
      congrFun₂ h_image a b

/-- The first columns of an orthogonal lift are orthogonal to all its columns. -/
lemma toCols₁_mul_self : u.toCols₁ᴴ * S.ratGram * u = 0 := by
  simpa [hu.linkMatrix_mul_toCols₁] using
    (gram_linkMatrix_mul hu.orthogonal_toCols₁ hu.orthogonal 1 0).symm

/-- The isometry: the Gram matrix of the lifts of `v`, corrected by `N⁻¹` times their products with
`z` and `γ z`, is the Gram matrix of `v` for the positive form `S.linkMetric` on pairs of middle
coordinates. -/
lemma gram_add_border :
    u.toCols₂ᴴ * S.ratGram * u.toCols₂ + (S.N⁻¹ : E) •
        (((lastPair γ)ᴴ * S.ratGram * u.toCols₂)ᴴ * ((lastPair γ)ᴴ * S.ratGram * u.toCols₂)) =
      vᴴ * S.linkMetric * v := by
  -- On vectors orthogonal to `A` and `γ A` the form factors through `linkMatrix γ`.
  have h_link : linkMatrix γ * u.toCols₂ = v := congrArg toCols₂ hu.linkMatrix_mul
  have h_half : vᴴ * fromBlocks ((2⁻¹ : E) • S.ratMiddle E) 0 0 ((2⁻¹ : E) • S.ratMiddle E) * v =
      u.toCols₂ᴴ * S.ratGram * u.toCols₂ := by
    simpa [h_link, sub_neg_eq_add, ← add_smul, show (2⁻¹ + 2⁻¹ : E) = 1 by norm_num] using
      gram_linkMatrix_mul hu.orthogonal_toCols₂ hu.orthogonal_toCols₂ 2⁻¹ (-2⁻¹)
  have h_last :
      (lastPair γ)ᴴ * S.ratGram * u.toCols₂ = zRowBlockDiagonal (S.ratMiddle E) * v := by
    rw [framePair_last_eq_zRowBlockDiagonal_mul, Matrix.mul_assoc, h_link]
  rw [← h_half, h_last, linkMetric]
  simp [fromBlocks_smul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]

end IsOrthogonalLift

end OrthogonalLift

/-! ### The two lists and their index -/

/-- The vectors `e_a` and `k e_a` with `a < j`, as columns. -/
abbrev listPair {R : Type} [CommRing R] [StarRing R] {T : 𝔰.Form R} (j : Fin (𝔰.ϱ + 2)) (k : T.G) :
    Matrix 𝔰.BesselIndex (IndexBelow j ⊕ IndexBelow j) R :=
  (isotropicFramePair k).submatrix id (.map Subtype.val Subtype.val)

/-- Equivalence between `IndexBelow j ⊕ Unit` and `subframeIndices j`, sending `inl x` to
`x.val.castSucc` and `inr ()` to `𝔰.top`. -/
private def subframeIndexEquiv (j : Fin (𝔰.ϱ + 2)) :
    IndexBelow j ⊕ Unit ≃ subframeIndices j where
  toFun
    | inl x => ⟨x.val.castSucc, by simp [x.property]⟩
    | inr _ => ⟨𝔰.top, by simp⟩
  invFun a := a.val.lastCases (motive := fun x ↦ x ∈ subframeIndices j → IndexBelow j ⊕ Unit)
    (fun _ ↦ inr ()) (fun b hb ↦ inl ⟨b, by simpa using hb⟩) a.property
  left_inv := by rintro (x | ⟨⟩) <;> simp [lastCases_castSucc]
  right_inv := by rintro ⟨a, ha⟩; cases a using lastCases <;> simp [lastCases_castSucc]

/-- The underlying `Fin (𝔰.ϱ + 1)` index of `subframeIndexEquiv j x`. -/
private lemma subframeIndexEquiv_val (j : Fin (𝔰.ϱ + 2)) (x : IndexBelow j ⊕ Unit) :
    (subframeIndexEquiv j x).val = Sum.elim (·.val.castSucc) (fun _ ↦ 𝔰.top) x := by
  cases x <;> rfl

/-- Take the Gram matrix of the vectors `e_a`, `γ e_a` (`a < j`), `z`, `γ z`, and add `N` to the
diagonal entries of `z` and `γ z`. The norm to `ℚ` of its determinant has the absolute value
`(Nm δ_*)²`, where `δ_* = S.subframeMinor j γ` is the determinant of the products of the subframe
`(e_a, z)`, `a < j`, with its image under `γ`. -/
lemma abs_norm_det_gram_eq_abs_norm_subframeMinor_sq :
    |(norm ℚ ((fromCols (listPair j γ) (lastPair γ))ᴴ * S.ratGram *
        fromCols (listPair j γ) (lastPair γ) + fromBlocks 0 0 0 ((S.N : E) • 1)).det : ℝ)| =
      |(norm ℚ (S.subframeMinor j γ) : ℝ)| ^ 2 := by
  set G : Matrix ((IndexBelow j ⊕ IndexBelow j) ⊕ Unit ⊕ Unit)
    ((IndexBelow j ⊕ IndexBelow j) ⊕ Unit ⊕ Unit) E :=
    (fromCols (listPair j γ) (lastPair γ))ᴴ * S.ratGram *
    fromCols (listPair j γ) (lastPair γ) + fromBlocks 0 0 0 ((S.N : E) • 1)
  let index : IndexBelow j ⊕ Unit → Fin (𝔰.ϱ + 1) := fun x ↦ (subframeIndexEquiv j x).val
  let C : Matrix (IndexBelow j ⊕ Unit) (IndexBelow j ⊕ Unit) E :=
    (S.frameProducts γ).submatrix index index
  have hC : C.det = S.subframeMinor j γ :=
    det_submatrix_equiv_self (subframeIndexEquiv j)
      ((S.frameProducts γ).submatrix Subtype.val Subtype.val)
  -- Reorder the vectors list by list; the diagonal blocks cancel, leaving an antidiagonal matrix.
  let e : (IndexBelow j ⊕ Unit) ⊕ (IndexBelow j ⊕ Unit) ≃
      (IndexBelow j ⊕ IndexBelow j) ⊕ Unit ⊕ Unit :=
    sumSumSumComm (IndexBelow j) Unit (IndexBelow j) Unit
  have h_blocks : G.submatrix e e = fromBlocks 0 C Cᴴ 0 := by
    have h_gram : (framePair γ)ᴴ * S.ratGram * framePair γ =
        fromBlocks (single 𝔰.top 𝔰.top (-S.N : E)) (S.frameProducts γ) (S.frameProducts γ)ᴴ
          (single 𝔰.top 𝔰.top (-S.N : E)) := gram_framePair _ (by simp) γ
    have h_entry (x y : (IndexBelow j ⊕ Unit) ⊕ (IndexBelow j ⊕ Unit)) : G (e x) (e y) =
        ((framePair γ)ᴴ * S.ratGram * framePair γ) (.map index index x) (.map index index y) +
          fromBlocks 0 0 0 ((S.N : E) • 1) (e x) (e y) := by
      rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;> rfl
    ext x y
    rw [submatrix_apply, h_entry]
    rcases x with (a | a) | (a | a) <;> rcases y with (b | b) | (b | b) <;>
      simp [h_gram, C, e, index, subframeIndexEquiv_val, (castSucc_lt_last _).ne']
  have h_det : G.det = (-1) ^ card (IndexBelow j ⊕ Unit) * C.det * star C.det := by
    rw [← det_submatrix_equiv_self e G, h_blocks, det_fromBlocks_zero₁₁_zero₂₂, det_conjTranspose]
  rw [h_det, ← hC]
  simp [sq, abs_norm_eq_prod_norm_sq, mul_assoc]

section Index

variable {k : S.GFin} {σ μ : Type} [Fintype σ] [Fintype μ] [DecidableEq μ]
  {ι : Matrix 𝔰.BesselIndex σ (𝔸f E)} {B : Matrix 𝔰.BesselIndex μ (𝔸f E)}
  {q : Matrix μ 𝔰.BesselIndex (𝔸f E)}

/-- Let `O` be a subring of `R`, and call a vector integral if its entries lie in `O`. Suppose that
the columns of `P` lie in the `R`-span of those of `M`. Then the index of the `O`-span of the
columns of `M` in the integral vectors of the span of `P` divides the index of the integral vectors
in the module `preimageLattice O M` of the `y` with `M y` integral. -/
lemma submoduleIndex_colLattice_dvd_preimageLattice {R : Type*} [CommRing R] (O : Subring R)
    {μ α β : Type}
    [Fintype α] [Fintype β]
    {M : Matrix μ α R} {P : Matrix μ β R}
    (h_span : ∀ x : β, P.col x ∈ colSpan M) :
    submoduleIndex (colLattice O M)
        (intVectors O μ ⊓ (colSpan P).restrictScalars O) ∣
      submoduleIndex (intVectors O α) (preimageLattice O M) := by
  have h_le : colSpan P ≤ colSpan M := by
    rwa [colSpan, range_mulVecLin, span_le, Set.range_subset_iff]
  refine submoduleIndex_dvd_of_le (M.mulVecLin.restrictScalars O) (fun x hx ↦ ⟨x, hx, rfl⟩) ?_
  rintro x ⟨hx, hxP⟩
  obtain ⟨y, rfl⟩ := h_le hxP
  exact mem_sup_left ⟨y, hx, rfl⟩

/-- Let `k` be finite-adelic, acting on the standard lattice with Gram matrix
`latticeMiddle.splitGram`. The products of the vectors `k e₁, …, k e_ϱ, k z` with the `e_a` form the
conjugate transpose of the rows `isotropicRows` of the `e_a` in the matrix `frameGram k` of frame
products, and those with the `k e_a` vanish. -/
lemma toRows₂_gram_framePair_isotropicFramePair (k : S.GFin) :
    ((framePair k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * isotropicFramePair k).toRows₂ =
      fromCols (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k))ᴴ 0 := by
  refine Matrix.ext fun a b ↦ ?_
  rcases b with b | b
  · simp [frameGram, splitGram, Matrix.mul_apply, Matrix.one_apply, apply_ite star]
  · have h_form : k.val.valᴴ * (S.latticeMiddle (𝔸f E)).splitGram * k.val.val =
        (S.latticeMiddle (𝔸f E)).splitGram := mem_unitaryGroupOf_iff.1 k.property
    refine (congrFun₂ h_form _ _).trans ?_
    cases a using lastCases <;> simp

/-- Let `k` be finite-adelic. The products of the vectors `e₁, …, e_ϱ, z` with the `e_a` vanish,
and those with the `k e_a` form the conjugate transpose of the rows `isotropicRows` of the `e_a` in
the matrix of frame products of `k⁻¹`. -/
lemma toRows₁_gram_framePair_isotropicFramePair (k : S.GFin) :
    ((framePair k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * isotropicFramePair k).toRows₁ =
      fromCols 0 (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k⁻¹.val.val))ᴴ := by
  refine Matrix.ext fun a b ↦ ?_
  rcases b with b | b
  · cases a using lastCases <;>
      simp [splitGram, Matrix.mul_apply, Matrix.one_apply, apply_ite star]
  · rw [frameGram_inv]
    simp [frameGram, Matrix.mul_apply, Matrix.one_apply, apply_ite star]

/-- Let `(ι, B, q)` be a basis of `(Λ ∩ I^⊥)/(Λ ∩ I)`, with `B` indexed by `μ`. Suppose `Λ ∩ I` lies
in the lattice of the columns `e_a`, `k e_a` of `isotropicFramePair k` and is orthogonal to them.
Then the torsion index `S.torsionIndex k` divides the index of the classes `q e_a`, `q k e_a` in
the integral vectors of their span. Here `Λ` is the standard lattice of integral vectors, `I` is the
span of the columns of `ι`, and the vectors `k e_a` are assumed integral. -/
lemma torsionIndex_dvd_submoduleIndex
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram ι B q)
    (hk : IsIntMatrix (Ô E) (isotropicFramePair k))
    (h_orth : ιᴴ * (S.latticeMiddle (𝔸f E)).splitGram * isotropicFramePair k = 0)
    (hι : ∀ x : σ, ι.col x ∈ colLattice (Ô E) (isotropicFramePair k)) :
    S.torsionIndex k ∣ submoduleIndex (colLattice (Ô E) (q * isotropicFramePair k))
      (intVectors (Ô E) μ ⊓ (colSpan (q * isotropicFramePair k)).restrictScalars (Ô E)) := by
  obtain ⟨l, hl_int, hl⟩ := hq.exists_eq_add
  let P : Matrix μ (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) (𝔸f E) := q * isotropicFramePair k
  -- A vector in the span of the `e_a` and `k e_a` differs from the representative of its class by
  -- a vector of `I`.
  have h_class (y : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ → 𝔸f E) : isotropicFramePair k *ᵥ y =
      ι *ᵥ l *ᵥ isotropicFramePair k *ᵥ y + B *ᵥ P *ᵥ y := by
    simp only [mulVec_mulVec, ← add_mulVec]
    rw [← hl h_orth]
  -- For `y` with `isotropicFramePair k *ᵥ y` integral, the correction in `I` is in the lattice of
  -- the `e_a` and `k e_a`.
  have h_correction {y : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ → 𝔸f E}
      (hy : isotropicFramePair k *ᵥ y ∈ intVectors (Ô E) 𝔰.BesselIndex) :
      ι *ᵥ l *ᵥ isotropicFramePair k *ᵥ y ∈ colLattice (Ô E) (isotropicFramePair k) :=
    colLattice_le hι ⟨_, hl_int.mulVec hy, rfl⟩
  -- `B` maps the classes to representatives, which are congruent to the vectors modulo `ι`.
  refine submoduleIndex_dvd_of_le (B.mulVecLin.restrictScalars (Ô E)) ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    change B *ᵥ P *ᵥ y ∈ colLattice (Ô E) (isotropicFramePair k)
    rw [eq_sub_of_add_eq' (h_class y).symm]
    exact sub_mem ⟨y, hy, rfl⟩ (h_correction (hk.mulVec hy))
  · rintro _ ⟨hx, y, rfl⟩
    rw [mulVecLin_apply, h_class y]
    refine add_mem (mem_sup_right (h_correction hx))
      (mem_sup_left ⟨P *ᵥ y, ⟨?_, y, rfl⟩, rfl⟩)
    rw [← mulVec_mulVec]
    exact hq.isIntMatrix_coord.mulVec hx

/-- If a matrix `φ` maps the columns of `A` into `colLattice O C` and sends columns of `B`
onto all columns of `D`, then the index of `colLattice O C` in `colLattice O D` divides
that of `colLattice O A` in `colLattice O B`. -/
private lemma submoduleIndex_colLattice_dvd_of_mulVec {R : Type*} [CommRing R] (O : Subring R)
    {m n α β γ δ : Type}
    [Fintype n] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (φ : Matrix m n R) {A : Matrix n α R} {B : Matrix n β R}
    {C : Matrix m γ R} {D : Matrix m δ R}
    (hA : ∀ i, φ *ᵥ A.col i ∈ colLattice O C)
    (hD : ∀ i, ∃ j, φ *ᵥ B.col j = D.col i) :
    submoduleIndex (colLattice O C) (colLattice O D) ∣
      submoduleIndex (colLattice O A) (colLattice O B) :=
  submoduleIndex_dvd_of_le (mulVecBilin ℕ _ φ)
    (colLattice_le hA)
    (colLattice_le fun i ↦ by
      obtain ⟨j, hj⟩ := hD i
      exact mem_sup_left ⟨B.col j, col_mem_colLattice j, hj⟩)

omit [DecidableEq μ] in
/-- The first step of the chain in `isotropicRowsIndex_mul_dvd_submoduleIndex`: it adds the classes
of the `e_a` with `a ≥ j` to those of the `e_a` and `k e_a` with `a < j`. Taking products with the
frame `k e₁, …, k e_ϱ, k z` is defined on classes (`h_products`). It sends the class of `e_a` to the
products of `e_a` with that frame, and it kills the classes of the `k e_a`, which are orthogonal to
it. So the index of the step is a multiple of the index of the products of the `e_a` with `a < j`
among those of all `e_a`, which is `S.isotropicRowsIndex j k`. -/
private lemma isotropicRowsIndex_dvd_submoduleIndex_first
    (h_products : (framePair k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * B *
      (q * isotropicFramePair k) =
      (framePair k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * isotropicFramePair k) :
    S.isotropicRowsIndex j k ∣
      submoduleIndex (colLattice (Ô E) (q * listPair j k))
        (colLattice (Ô E) ((q * isotropicFramePair k).submatrix id
          (.map id (Subtype.val : IndexBelow j → Fin 𝔰.ϱ)))) := by
  let φ : Matrix (Fin (𝔰.ϱ + 1)) μ (𝔸f E) :=
    ((framePair k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * B).toRows₂
  let D := (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k))ᴴ
  have h_image : φ * (q * isotropicFramePair k) = fromCols D 0 :=
    (congrArg toRows₂ h_products).trans (toRows₂_gram_framePair_isotropicFramePair k)
  have h_col (x : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) : φ *ᵥ (q * isotropicFramePair k).col x =
      (fromCols D 0).col x :=
    congrArg (Matrix.col · x) h_image
  exact submoduleIndex_colLattice_dvd_of_mulVec (Ô E) φ
    (Sum.rec (fun a ↦ Set.mem_of_eq_of_mem (h_col (inl a.val)) (col_mem_colLattice a))
      fun a ↦ Set.mem_of_eq_of_mem (h_col (inr a.val)) (zero_mem _))
    fun a ↦ ⟨inl a, h_col (inl a)⟩

omit [DecidableEq μ] in
/-- The second step of the chain in `isotropicRowsIndex_mul_dvd_submoduleIndex`: it adds the
classes of the `k e_a` with `a ≥ j`. Taking products with the frame `e₁, …, e_ϱ, z` is defined on
classes. It kills the classes of the `e_a`, which are orthogonal to that frame, and it sends the
class of `k e_a` to its products with the frame, which are the products of `e_a` with the frame of
`k⁻¹`. So the index of the step is a multiple of `S.isotropicRowsIndex j k⁻¹`. -/
private lemma isotropicRowsIndex_dvd_submoduleIndex_second
    (h_products : (framePair k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * B *
      (q * isotropicFramePair k) =
      (framePair k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * isotropicFramePair k) :
    S.isotropicRowsIndex j k⁻¹ ∣
      submoduleIndex
        (colLattice (Ô E) ((q * isotropicFramePair k).submatrix id
          (.map id (Subtype.val : IndexBelow j → Fin 𝔰.ϱ))))
        (colLattice (Ô E) (q * isotropicFramePair k)) := by
  let φ : Matrix (Fin (𝔰.ϱ + 1)) μ (𝔸f E) :=
    ((framePair k)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * B).toRows₁
  let D := (isotropicRows ((S.latticeMiddle (𝔸f E)).frameGram k⁻¹.val.val))ᴴ
  have h_frame : φ * (q * isotropicFramePair k) = fromCols 0 D :=
    (congrArg toRows₁ h_products).trans (toRows₁_gram_framePair_isotropicFramePair k)
  have h_col (x : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) : φ *ᵥ (q * isotropicFramePair k).col x =
      (fromCols 0 D).col x :=
    congrArg (Matrix.col · x) h_frame
  exact submoduleIndex_colLattice_dvd_of_mulVec (Ô E) φ
    (Sum.rec (fun a ↦ Set.mem_of_eq_of_mem (h_col (inl a)) (zero_mem _))
      fun a ↦ Set.mem_of_eq_of_mem (h_col (inr a.val)) (col_mem_colLattice a))
    fun a ↦ ⟨inr a, h_col (inr a)⟩

/-- Let `k` be a finite-adelic element such that the frame `e₁, …, e_ϱ, z` and its image under `k`
(`framePair k`) are integral. Let `Λ` be the standard lattice of integral vectors and `I` the span
of the columns of `ι`. Let these columns be a basis of `Λ ∩ I`, orthogonal to the frame and its
image under `k` and in the lattice of the `e_a` and `k e_a`, and let `q` give the classes in
`(Λ ∩ I^⊥)/(Λ ∩ I)`. Suppose that the classes of the `e_a` and `k e_a` with `a < j` span those of
all `e_a` and `k e_a`. Consider the module `preimageLattice` of the coefficient vectors `y` for
which the combination `(q * listPair j k) y` of the classes with `a < j` is integral. Then the index
of the integral coefficient vectors in it (`0` if infinite) is a multiple of the product of
`S.isotropicRowsIndex j k`, `S.isotropicRowsIndex j k⁻¹` and the torsion index
`S.torsionIndex k`. -/
lemma isotropicRowsIndex_mul_dvd_submoduleIndex
    (hq : IsQuotientBasis (Ô E) (S.latticeMiddle (𝔸f E)).splitGram ι B q)
    (hk : IsIntMatrix (Ô E) (framePair k))
    (h_orth : ιᴴ * (S.latticeMiddle (𝔸f E)).splitGram * framePair k = 0)
    (hι : ∀ x : σ, ι.col x ∈ colLattice (Ô E) (isotropicFramePair k))
    (h_span : ∀ x : Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ,
      (q * isotropicFramePair k).col x ∈ colSpan (q * listPair j k)) :
    S.isotropicRowsIndex j k * S.isotropicRowsIndex j k⁻¹ * S.torsionIndex k ∣
      submoduleIndex (intVectors (Ô E) (IndexBelow j ⊕ IndexBelow j))
        (preimageLattice (Ô E) (q * listPair j k)) := by
  -- The chain `L₁ ⊆ L₂ ⊆ L₃ ⊆ L₄` adds in turn the classes of the `e_a`, those of the `k e_a`, and
  -- the integral vectors of their span. Each step has an index divisible by one of the factors.
  set J : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E) := (S.latticeMiddle (𝔸f E)).splitGram
  let P : Matrix μ (Fin 𝔰.ϱ ⊕ Fin 𝔰.ϱ) (𝔸f E) := q * isotropicFramePair k
  let L₁ : Submodule (Ô E) (μ → 𝔸f E) := colLattice (Ô E) (q * listPair j k)
  let L₂ : Submodule (Ô E) (μ → 𝔸f E) :=
    colLattice (Ô E) (P.submatrix id (.map id (Subtype.val : IndexBelow j → Fin 𝔰.ϱ)))
  let L₃ : Submodule (Ô E) (μ → 𝔸f E) := colLattice (Ô E) P
  let L₄ : Submodule (Ô E) (μ → 𝔸f E) :=
    intVectors (Ô E) μ ⊓ (colSpan P).restrictScalars (Ô E)
  have h_herm : Jᴴ = J := (S.isUnimodular_latticeMiddle.splitGram (R := Ô E)).1
  have h_pair : ιᴴ * J * isotropicFramePair k = 0 :=
    congrArg (fun M ↦ M.submatrix id (Sum.map castSucc castSucc)) h_orth
  -- The products with the two frames are defined on classes.
  have h_products : (framePair k)ᴴ * J * B * P = (framePair k)ᴴ * J * isotropicFramePair k :=
    hq.mul_basis_mul_coord (orthogonal_symm h_herm h_orth) h_pair
  have h_first : S.isotropicRowsIndex j k ∣ submoduleIndex L₁ L₂ :=
    isotropicRowsIndex_dvd_submoduleIndex_first h_products
  have h_second : S.isotropicRowsIndex j k⁻¹ ∣ submoduleIndex L₂ L₃ :=
    isotropicRowsIndex_dvd_submoduleIndex_second h_products
  have hk' : IsIntMatrix (Ô E) (isotropicFramePair k) := fun a b ↦ hk a _
  have h_torsion : S.torsionIndex k ∣ submoduleIndex L₃ L₄ :=
    torsionIndex_dvd_submoduleIndex hq hk' h_pair hι
  have h₁₂ : L₁ ≤ L₂ := colLattice_le fun x ↦ by
    rcases x with a | a
    · exact col_mem_colLattice (inl a.val)
    · exact col_mem_colLattice (inr a)
  have h₂₃ : L₂ ≤ L₃ := colLattice_le fun x ↦ col_mem_colLattice _
  have h₃₄ : L₃ ≤ L₄ :=
    le_inf (colLattice_le fun x a ↦ hq.isIntMatrix_coord.mul hk' a x) LinearMap.map_le_range
  have h_chain : submoduleIndex L₁ L₂ * submoduleIndex L₂ L₃ * submoduleIndex L₃ L₄ =
      submoduleIndex L₁ L₄ := by
    rw [AddSubgroup.relIndex_mul_relIndex _ _ _ h₁₂ h₂₃,
      AddSubgroup.relIndex_mul_relIndex _ _ _ (h₁₂.trans h₂₃) h₃₄]
  exact (mul_dvd_mul (mul_dvd_mul h_first h_second) h_torsion).trans
    (h_chain.dvd.trans (submoduleIndex_colLattice_dvd_preimageLattice (Ô E) h_span))

end Index

end New.Filling
