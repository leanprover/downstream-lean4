module

public import Lib.DiscreteSeries.Bruhat.FloorMeasures
import Lib.General.Measure.HaarModulus

/-!
# The big cell: Bruhat decomposition of terms with non-zero leading minors, and its freeness

The big cell of the Bruhat decomposition for the unipotent group `𝖴` = `New.Shape.Form.besselU`
(isometries that are block upper unitriangular in the basis below), over a ring with involution. The
existence of the decomposition is proved assuming an element `τ` with `τ + star τ = 1` (`TraceOne`).

* `New.Filling.exists_big_cell_decomp`: over a field with such a `τ`, if the leading minors
  `δ_1, …, δ_{n-1}` of `Z(γ)` are nonzero, then `γ ∈ 𝖴 w_p σ 𝖴` with `σ` fixing the hyperbolic
  pairs. Here `n = ϱ + 1`.
* `New.Filling.big_cell_factors_unique`: the element `u⁻¹ w_p σ u'` determines `p a` for `a < ϱ`,
  `σ`, `u` and `u'`. `New.Filling.big_cell_unique` is the case of one fixed `σ`.
* `New.Filling.exists_integral_big_cell_decomp`, `New.Filling.big_cell_factors_mem_intGL`: for a
  form that is unimodular over a subring `R` closed under `star` (`IsStarStable R`), the factors of
  an element of `GL(R)` whose leading minors are units of `R` lie in `GL(R)`.

`Z(γ)` = `New.Shape.Form.frameGram T γ` is the matrix of products of the frame
`(e_0, …, e_{ϱ-1}, z)` with its image, indexed by `Fin n`; its last index `𝔰.top` is the one of `z`.
`New.Floors.FloorGroups.weylElem j p` (`w_p`) sends `e_a` to `p a • e*_a` and `e*_a` to
`(star (p a))⁻¹ • e_a` on the first `j` hyperbolic pairs, and `New.Shape.Form.floorGroup j` is the
group of isometries that fix these pairs. The floor `j` is the `j`-th hyperbolic pair `(e_j, e*_j)`.

Notions from other files:
* `New.Shape.BesselIndex`: The index set of the basis: `inl a` for e_a, `inr (inl _)` for the middle
  vectors, among them z, and `inr (inr a)` for e*_a.
* `New.Shape.Form.splitGram`: The Gram matrix of ϱ hyperbolic planes and a middle space with Gram
  matrix T: identity blocks pair the first and last ϱ indices, T is the middle block, all else is
  zero.

## Relation to the literature

This is a case of the known Bruhat decomposition of a unitary group on its big cell. See
`Lib.DiscreteSeries.Bruhat.ComplexPlace`.
-/

@[expose] public section

open Matrix New.Floors FloorGroups Sum Function Fin

namespace New.Filling

section GroupIdentities

variable {G : Type*} [Group G]

private lemma group_split_eq (σ a b : G) :
    σ = a * ((σ⁻¹ * a)⁻¹ * b) * b⁻¹ := by
  rw [_root_.mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right]

private lemma group_step_eq {u u' w a fw τ b w' : G}
    (ha : w * a = a * w) (hfw : w * fw = fw * w) (hw' : w' = fw * w) :
    u⁻¹ * (w * (a * fw * τ * b⁻¹)) * u' = (a⁻¹ * u)⁻¹ * (w' * τ) * (b⁻¹ * u') := by
  rw [hw', _root_.mul_inv_rev, inv_inv]
  simp only [mul_assoc]
  rw [← mul_assoc w a, ha, mul_assoc a, ← mul_assoc w fw, hfw, mul_assoc]

private lemma group_cancel_sides {y y' v v' w₁ w₂ σ τ : G}
    (h : (y * v)⁻¹ * (w₁ * σ) * (y' * v') = v⁻¹ * (w₂ * τ) * v') :
    w₁ * (σ * y') = y * (w₂ * τ) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at h
  simpa only [← mul_assoc, mul_inv_cancel_right, mul_left_inj] using h

private lemma group_eq_inv_mul_of_one_mul {w₁ w₂ σ τ y' : G}
    (hw : w₁ = w₂) (h : w₁ * (σ * y') = 1 * (w₂ * τ)) : y' = σ⁻¹ * τ := by
  rw [hw, one_mul] at h
  exact eq_inv_mul_iff_mul_eq.2 (mul_left_cancel h)

end GroupIdentities

variable {A : Type} [CommRing A] [StarRing A] {𝔰 : Shape} {T : 𝔰.Form A} {γ σ : T.G} {p q : ℕ → Aˣ}

omit [StarRing A] in
/-- In the block decomposition `(e, (middle, e*))` of `T.splitGram`, the middle row block has `T`
on the middle columns and zeros on the isotropic blocks, restricting the matrix product sum to
`MiddleIndex`. -/
private lemma splitGram_mul_apply_inr_inl (M : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)
    (m : 𝔰.MiddleIndex) (j : 𝔰.BesselIndex) :
    (T.splitGram * M) (inr (inl m)) j = ∑ m' : 𝔰.MiddleIndex, T m m' * M (inr (inl m')) j := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Shape.Form.splitGram, hyperbolicGram, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromRows_apply_inl, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero]

/-- Let `σ` fix all hyperbolic pairs (`σ ∈ floorGroup ϱ`), and let `w_p` send `e_a` to `p a • e*_a`
and `e*_a` to `(star (p a))⁻¹ • e_a`. In the blocks `(e, (middle, e*))` the matrix of `w_p σ`
consists of the diagonal matrices of `w_p` in the places `(e, e*)` and `(e*, e)` and of the middle
block of `σ`. -/
theorem coe_weylElem_mul (hσ : σ ∈ floorGroup 𝔰.ϱ) :
    ((weylElem 𝔰.ϱ p * σ : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) =
      fromBlocks 0 (fromCols 0 (diagonal fun a : Fin 𝔰.ϱ ↦ star ((p a)⁻¹ : Aˣ).val))
        (fromRows 0 (diagonal fun a : Fin 𝔰.ϱ ↦ (p a).val))
        (fromBlocks (σ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A).toBlocks₂₂.toBlocks₁₁ 0 0 0) := by
  -- On each hyperbolic pair, both rows of σ agree with the identity before the Weyl action.
  ext i j
  rw [Subgroup.coe_mul, Units.val_mul]
  change ((weylOn (· < 𝔰.ϱ) (fun k ↦ (p k : A)) : T.G).val.val *ᵥ (fun k ↦ σ.val.val k j)) i = _
  rw [weylOn_mulVec_apply]
  rcases i with a | m | a
  · have ha : ¬2 * 𝔰.ϱ - (a : ℕ) < 𝔰.ϱ := by omega
    simp only [floorOf.eq_1, is_lt, Units.isUnit, and_self, ↓reduceIte, BesselIndex.level,
      oppositeIndex.eq_1, eStar, elim_inr, ha, ↓inverse_star_unit]
    rw [floorGroup_apply_row hσ (eStar a) j a.is_lt a.is_lt]
    rcases j with b | n | b <;> simp [Matrix.one_apply, diagonal_apply, eStar, mul_ite]
  · have hm : ¬floorOf (inr (inl m) : 𝔰.BesselIndex) < 𝔰.ϱ := by
      cases m <;> simp [Shape.n]
    simp only [hm, Units.isUnit, and_true, and_self, ↓reduceIte]
    rcases j with b | n | b
    · rw [mem_floorGroup.1 hσ _ (inl b) b.is_lt]; simp
    · rfl
    · rw [mem_floorGroup.1 hσ _ (eStar b) b.is_lt]; simp
  · simp only [floorOf.eq_2, is_lt, Units.isUnit, and_self, ↓reduceIte, BesselIndex.level,
      oppositeIndex.eq_2, elim_inl]
    rw [floorGroup_apply_row hσ (inl a) j a.is_lt a.is_lt]
    rcases j with b | n | b <;> simp [Matrix.one_apply, diagonal_apply, mul_ite]

/-- Let `w_p` be the Weyl element sending `e_a ↦ p a · e*_a` and `e*_a ↦ e_a / star (p a)` for
`a < ϱ` and fixing the other basis vectors, and let `σ` fix all hyperbolic pairs. Then `Z(w_p σ)`,
the matrix of products of the frame `(e_0, …, e_{ϱ-1}, z)` with its image under `w_p σ`, is
diagonal. Its diagonal entries are `p 0, …, p (ϱ - 1)` followed by the entry of `Z(σ)` at
`(z, z)`. -/
theorem frameGram_weylElem_mul (hσ : σ ∈ floorGroup 𝔰.ϱ) :
    T.frameGram (weylElem 𝔰.ϱ p * σ).val = diagonal (n := Fin (𝔰.ϱ + 1))
      (snoc (fun a : Fin 𝔰.ϱ ↦ (p a).val) (T.frameGram σ 𝔰.top 𝔰.top)) := by
  refine Matrix.ext fun i k ↦ ?_
  rw [frameGram, submatrix_apply, coe_weylElem_mul hσ, Shape.besselFrame]
  cases i using Fin.lastCases with
  | last =>
    rw [snoc_last]
    cases k using Fin.lastCases with
    | last =>
      rw [snoc_last, diagonal_apply_eq, snoc_last, frameGram, submatrix_apply, Shape.besselFrame,
        snoc_last, splitGram_mul_apply_inr_inl, splitGram_mul_apply_inr_inl]
      rfl
    | cast k =>
      rw [snoc_castSucc, diagonal_apply_ne _ (castSucc_lt_last k).ne', splitGram_mul_apply_inr_inl]
      exact Finset.sum_eq_zero fun m' _ ↦ by
        simp only [fromBlocks_apply₂₁, fromRows_apply_inl, Matrix.zero_apply, mul_zero]
  | cast i =>
    rw [snoc_castSucc]
    cases k using Fin.lastCases with
    | last =>
      rw [snoc_last, diagonal_apply_ne _ (castSucc_lt_last i).ne, splitGram_mul_apply_inl]
      simp only [eStar, fromBlocks_apply₂₂, fromBlocks_apply₂₁, Matrix.zero_apply]
    | cast k =>
      rw [snoc_castSucc, splitGram_mul_apply_inl]
      simp only [eStar, fromBlocks_apply₂₁, fromRows_apply_inr, diagonal_apply,
        Fin.castSucc_inj, snoc_castSucc]

/-- Let `w_p` (`weylElem ϱ p`) be the Weyl element sending `e_a ↦ p_a e*_a` and
`e*_a ↦ e_a / star (p_a)` for `a < ϱ` and fixing the other basis vectors. If `σ ∈ floorGroup ϱ`
(it fixes all hyperbolic pairs) and `l ≤ ϱ`, then the leading minor `δ_l` of `Z(w_p σ)` is the
product `p 0 ⋯ p (l - 1)`. Here `Z(w_p σ)` is the matrix of products of the frame with its image,
and `δ_l` is the determinant of its upper left block of order `l`. -/
theorem leadingMinor_weylElem_mul (hσ : σ ∈ floorGroup 𝔰.ϱ) (l : Fin (𝔰.ϱ + 1)) :
    leadingMinor (T.frameGram (weylElem 𝔰.ϱ p * σ).val) l.castSucc =
      ∏ a : Fin l, (p a).val := by
  rw [frameGram_weylElem_mul hσ, leadingMinor, submatrix_diagonal _ _ (castLE_injective _),
    det_diagonal]
  exact Finset.prod_congr rfl fun a _ ↦ snoc_castSucc (α := fun _ ↦ A) _ _ (a.castLE l.is_le)

/-- Let `Z(γ)` (`frameGram`) be the (ϱ+1)×(ϱ+1) matrix of the products h(f_j, γ f_l) of the frame
f = (e_0, …, e_{ϱ-1}, z) with its image under γ. Let `w_p` (`weylElem ϱ p`) be the Weyl element
sending e_a ↦ p_a e*_a and e*_a ↦ e_a/p̄_a for a < ϱ and fixing the other basis vectors. If
`σ ∈ floorGroup ϱ` (it fixes all hyperbolic pairs) and the entry of `Z(σ)` at `(z, z)` is `p ϱ`,
then for every `l : Fin (n + 1)`, i.e. 0 ≤ l ≤ ϱ + 1, the leading minor of order `l` of `Z(w_p σ)`
is `p 0 ⋯ p (l - 1)`. -/
theorem leadingMinor_weylElem_mul_of_last_entry (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (h_last : T.frameGram σ 𝔰.top 𝔰.top = p 𝔰.ϱ) (l : Fin (𝔰.n + 1)) :
    leadingMinor (T.frameGram (weylElem 𝔰.ϱ p * σ).val) l = ∏ a ∈ Finset.range l, (p a).val := by
  rw [frameGram_weylElem_mul hσ, h_last, Finset.prod_range]
  have h_diag : snoc (fun a : Fin 𝔰.ϱ ↦ (p a).val) (p 𝔰.ϱ).val = fun a : Fin 𝔰.n ↦ (p a).val :=
    funext (lastCases (snoc_last ..) (fun a ↦ snoc_castSucc ..))
  rw [h_diag, leadingMinor, submatrix_diagonal _ _ (castLE_injective l.is_le), det_diagonal]
  rfl

/-- If the Gram matrix of the form is unimodular over the subring `R` (hermitian and in `GL(R)`),
then an isometry whose matrix has its entries in `R` lies in `GL(R)`. -/
lemma mem_intGL_of_isIntMatrix {R : Subring A} [IsStarStable R] (hT : IsUnimodular R T.splitGram)
    (hγ : IsIntMatrix R (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)) :
    γ.val ∈ intGL 𝔰.BesselIndex R :=
  -- `γ - 1` is integral, so `γ` lies in the group of level `u = 1`, which is inside `GL(R)`
  (hT.mem_unitaryLevel (u := 1) R.one_mem (by rw [inv_one, one_smul]; exact hγ.sub .one)).1

/-- Let the form `h` be unimodular over `R`, let `τ + star τ = 1` and let `j < ϱ`. The pair
`v = (v₁, β)` of a vector of floors above `j` (the basis vectors outside the first `j + 1`
hyperbolic pairs) and a skew scalar gives the Heisenberg element `ν(v)` of floor `j`, the isometry
with `e*_j ↦ e*_j + v₁ + (β - τ h(v₁, v₁)) e_j`. If this maps `e*_j` to a vector with entries in
`R`, then it lies in `GL(R)`. -/
lemma heisenbergElem_mem_intGL [IsHermitianUnit T.splitGram]
    [TraceOne A] {R : Subring A} [IsStarStable R] (hT : IsUnimodular R T.splitGram) {j : Fin 𝔰.ϱ}
    {v : ({i : 𝔰.BesselIndex // j + 1 ≤ floorOf i} → A) × skewAdjoint A}
    (hv : (TraceOne.heisenbergElem (T := T) j v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ
      Pi.single (eStar j) 1 ∈ intVectors R 𝔰.BesselIndex) :
    (TraceOne.heisenbergElem (T := T) j v).val ∈ intGL 𝔰.BesselIndex R := by
  -- The image of `e*_j` is `e*_j + w + μ e_j`, so the coordinates `w` and `μ` are integral.
  let w : 𝔰.BesselIndex → A := inclMatrix A (↑) *ᵥ v.1
  let μ : A := v.2 - TraceOne.element * star w ⬝ᵥ T.splitGram *ᵥ w
  have hw_zero : w (inl j) = 0 := by
    simp only [w, inclMatrix_val_mulVec, floorOf.eq_1, Nat.not_le.2 (Nat.lt_succ_self j.val),
      ↓reduceDIte]
  rw [heisenbergElem_mulVec_single_eStar] at hv
  change Pi.single (eStar j) 1 + w + μ • Pi.single (inl j) 1 ∈ intVectors R 𝔰.BesselIndex at hv
  have hμ : μ ∈ R := by
    have h1 := hv (inl j)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, eStar, reduceCtorEq,
      ↓reduceIte, hw_zero, add_zero, zero_add, mul_one] at h1
    exact h1
  have hw : w ∈ intVectors R 𝔰.BesselIndex := fun i ↦
    (add_mem_cancel_left (single_mem_intVectors (eStar j) i)).1
      ((add_mem_cancel_right (mul_mem hμ (single_mem_intVectors (inl j) i))).1 (hv i))
  -- A basis vector `e` goes to `e + e(e*_j) w + (μ e(e*_j) - h(w, e)) e_j`, which is integral.
  refine mem_intGL_of_isIntMatrix hT fun a b ↦ ?_
  have he : Pi.single b 1 ∈ intVectors R 𝔰.BesselIndex := single_mem_intVectors b
  have h_form : star w ⬝ᵥ T.splitGram *ᵥ Pi.single b 1 ∈ R :=
    sum_mem fun i _ ↦ mul_mem (IsStarStable.star_mem (hw i)) (hT.isIntMatrix.mulVec he i)
  rw [← col_apply ((TraceOne.heisenbergElem (T := T) j v).val.val) b, ← mulVec_single_one,
    heisenbergElem_mulVec]
  exact add_mem (add_mem (he a) (mul_mem (he _) (hw a)))
    (mul_mem (sub_mem (mul_mem hμ (he _)) h_form) (single_mem_intVectors (inl j) a))

/-- If `x a` and its inverse lie in `R` for every `a` with `P a` (`Ring.inverse` is `0` at
non-units), then `weylOn P x` lies in `GL(R)`: this is the isometry that sends `e_a` to
`x a • e*_a` and `e*_a` to `(star (x a))⁻¹ • e_a` on those floors `a` where `P a` holds
and `x a` is a unit and fixes all other basis vectors. -/
lemma weylOn_mem_intGL {R : Subring A} [IsStarStable R]
    {P : ℕ → Prop} {x : ℕ → A} (hx : ∀ a : ℕ, P a → x a ∈ R ∧ Ring.inverse (x a) ∈ R) :
    (weylOn P x : T.G).val ∈ intGL 𝔰.BesselIndex R := by
  have h_integral (v : ℕ → A) (hv : ∀ a : ℕ, P a → v a ∈ R ∧ Ring.inverse (v a) ∈ R) :
      IsIntMatrix R (weylOn P v : T.G).val.val := by
    intro a b
    simp only [weylOn, of_apply]
    split_ifs with h_swap
    exacts [(hv _ h_swap.1).1,
      by rw [Ring.inverse_star]; exact IsStarStable.star_mem (hv _ h_swap.1).2,
      zero_mem R, one_mem R, zero_mem R]
  refine mem_intGL.2 ⟨h_integral x hx, ?_⟩
  change IsIntMatrix R (weylOn P (star x) : T.G).val.val
  exact h_integral (star x) fun a ha ↦
    ⟨IsStarStable.star_mem (hx a ha).1,
      by rw [Pi.star_apply, Ring.inverse_star]; exact IsStarStable.star_mem (hx a ha).2⟩

omit [StarRing A] in
/-- If the last column of a `(j + 1) × (j + 1)` matrix `M` has entry `x` at the bottom corner
and `0` elsewhere, then `M.det = x * (M.submatrix castSucc castSucc).det`. -/
private lemma det_eq_mul_submatrix_of_last_col {j : ℕ} {M : Matrix (Fin (j + 1)) (Fin (j + 1)) A}
    {x : A} (h_col : ∀ b : Fin (j + 1), M b (last j) = if b = last j then x else 0) :
    M.det = x * (M.submatrix castSucc castSucc).det := by
  rw [det_succ_column M (last j), Fin.sum_univ_castSucc]
  simp [h_col, ← two_mul, pow_mul]

/-- Let the form be integral over `R`, let `σ` fix the first `j` hyperbolic pairs and let `w_p`
exchange `e_a` and `e*_a` on them up to the scalars `p a`. Let `w_p σ` be integral, and let the
leading minor `δ_{j+1}` of `Z(w_p σ)`, the matrix of products of the frame
`(e_0, …, e_{ϱ-1}, z)` with its image, have an inverse in `R`. Then the pivot `⟨e_j, σ e_j⟩`,
which is the entry of `σ` at `(e*_j, e_j)`, has an inverse in `R` too. -/
lemma exists_pivot_mul_eq_one {R : Subring A} (hT : IsIntMatrix R T.splitGram) {j : Fin 𝔰.ϱ}
    (hσ : σ ∈ floorGroup j)
    (h_int : IsIntMatrix R ((weylElem j p * σ : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))
    {d : A} (hd : d ∈ R)
    (h_minor : leadingMinor (T.frameGram (weylElem j p * σ).val) j.succ.castSucc * d = 1) :
    ∃ y ∈ R, σ.val (eStar j) (inl j) * y = 1 := by
  -- The last column of the leading block `M` is zero above the pivot, so the pivot divides `det M`.
  let Z : Matrix (Fin 𝔰.n) (Fin 𝔰.n) A := T.frameGram (weylElem j p * σ).val
  let M : Matrix (Fin (j + 1)) (Fin (j + 1)) A :=
    Z.submatrix (castLE (Nat.le_succ_of_le j.is_lt)) (castLE (Nat.le_succ_of_le j.is_lt))
  let D : A := (M.submatrix castSucc castSucc).det
  let x : A := σ.val (eStar j) (inl j)
  have hD : D ∈ R := IsIntMatrix.det_mem fun a b ↦ hT.mul h_int _ _
  have h_col (c : Fin 𝔰.ϱ) (hc : c ≤ j) : Z c.castSucc j.castSucc = if c = j then x else 0 := by
    dsimp only [Z]
    rw [(commute_weylElem hσ).eq, frameGram, submatrix_apply, Shape.besselFrame, snoc_castSucc,
      snoc_castSucc, splitGram_mul_apply_inl, Subgroup.coe_mul, Units.val_mul,
      weylElem, mul_weylOn_apply]
    simp only [floorOf.eq_1, lt_self_iff_false, false_and, ↓reduceIte]
    split_ifs with h_eq
    · subst h_eq; rfl
    · rw [apply_eq_one_apply_of_mem_floorGroup hσ (eStar c) (inl j)
        (.inl ⟨lt_of_le_of_ne hc (Fin.val_ne_of_ne h_eq), c.is_lt⟩), Matrix.one_apply_ne]
      exact fun h ↦ Sum.inr_ne_inl h
  have h_entry (b : Fin (j + 1)) : M b (last j) = if b = last j then x else 0 := by
    change Z (b.castLE j.is_lt).castSucc j.castSucc = _
    rw [h_col (b.castLE j.is_lt) b.is_le]
    simp only [Fin.ext_iff, Fin.val_castLE, val_last]
  have h_det : M.det = x * D := det_eq_mul_submatrix_of_last_col h_entry
  exact ⟨D * d, mul_mem hD hd, by rwa [← mul_assoc, ← h_det]⟩

section IntegralDecomp

variable [IsHermitianUnit T.splitGram] [TraceOne A]

/-- For a shape `𝔰` and a form `T : 𝔰.Form A` over a commutative ring with involution `A`
satisfying `TraceOne A` whose Gram matrix `T.splitGram` is a Hermitian unit, the Heisenberg element
`TraceOne.heisenbergElem j v` of floor `j : Fin 𝔰.ϱ` lies in the unipotent group `T.besselU` for
every pair `v` of a vector on floors above `j` and a skew-adjoint scalar. -/
private lemma heisenbergElem_mem_besselU (j : Fin 𝔰.ϱ)
    (v : ({i : 𝔰.BesselIndex // j + 1 ≤ floorOf i} → A) × skewAdjoint A) :
    TraceOne.heisenbergElem (T := T) j v ∈ T.besselU :=
  unipotentBelow_le_besselU (heisenbergElem_mem_floorUnipotent j v).2

variable {R : Subring A} [IsStarStable R] (hT : IsUnimodular R T.splitGram)
include hT

/-- If `T : 𝔰.Form A` is a form over a commutative ring with involution `A` satisfying
`TraceOne A` whose Gram matrix `T.splitGram` is a Hermitian unit unimodular over a star-stable
subring `R`, `σ ∈ T.floorGroup j` lies in `intGL 𝔰.BesselIndex R` for `j : Fin 𝔰.ϱ`, and
`σ.val (eStar j) (inl j) = x.val` for a unit `x : Aˣ` with `(x⁻¹ : Aˣ).val ∈ R`, then there is
`a ∈ T.besselU` in `T.floorGroup j` and `intGL 𝔰.BesselIndex R` such that
`σ⁻¹ * (a * floorWeyl j x.val)` lies in `T.partialUnitriangularGroup (j + 1) ⊓ T.floorGroup j`. -/
private lemma exists_besselU_mul_floorWeyl_of_mem_intGL {j : Fin 𝔰.ϱ} (hσ : σ ∈ floorGroup j)
    (σ_int : σ.val ∈ intGL 𝔰.BesselIndex R) (x : Aˣ) (hx : σ.val (eStar j) (inl j) = x.val)
    (hx_inv : (x⁻¹ : Aˣ).val ∈ R) :
    ∃ a ∈ T.besselU, a ∈ T.floorGroup j ∧ a.val ∈ intGL 𝔰.BesselIndex R ∧
      σ⁻¹ * (a * floorWeyl j x.val) ∈ T.partialUnitriangularGroup (j + 1) ⊓ T.floorGroup j := by
  obtain ⟨v, hv⟩ : ∃ v, (σ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ Pi.single (inl j) ↑x⁻¹ =
      (TraceOne.heisenbergElem (T := T) j v : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) *ᵥ
        Pi.single (eStar j) 1 :=
    exists_col_eq_heisenbergElem (inl j) _ hσ rfl (by rw [hx]; exact x.mul_inv)
  let a : T.G := TraceOne.heisenbergElem j v
  have a_int : a.val ∈ intGL 𝔰.BesselIndex R :=
    heisenbergElem_mem_intGL hT <| Set.mem_of_eq_of_mem hv.symm <|
      σ_int.isIntMatrix.mulVec fun i ↦ by simp [Pi.single_apply, ite_mem, hx_inv]
  have h_cols (i : 𝔰.BesselIndex) : σ.val i (inl j) = a.val i (eStar j) * x := by
    simpa only [mulVec_single, mul_one, Pi.smul_apply, op_smul_eq_mul, col_apply,
      Units.mul_inv_eq_iff_eq_mul] using congrFun hv i
  -- so `σ` and `a w_j(x)` send `e_j` to the same vector, and `σ⁻¹ (a w_j(x))` fixes `e_j`
  have h_fix : σ⁻¹ * (a * floorWeyl j x.val) ∈
      T.partialUnitriangularGroup (j + 1) ⊓ T.floorGroup j := by
    refine inv_mul_mem_of_orbitPoint_eq (b := j.castSucc) hσ
      (mul_mem (heisenbergElem_mem_floorUnipotent j v).1 floorWeyl_mem_floorGroup) ?_
    funext i
    simp only [orbitPoint, inv_inv]
    rw [mulVec_single_one, mulVec_single_one, col_apply, col_apply,
      Shape.besselFrame, snoc_castSucc, Subgroup.coe_mul, Units.val_mul, floorWeyl,
      mul_weylOn_apply, h_cols i]
    simp [BesselIndex.level]
  exact ⟨a, heisenbergElem_mem_besselU j v, (heisenbergElem_mem_floorUnipotent j v).1, a_int, h_fix⟩

/-- One step of the normal form. Let the form be unimodular over `R`, let `σ` lie in `GL(R)` and
fix the first `j` hyperbolic pairs, and let its pivot `x`, the entry at `(e*_j, e_j)`, be a unit
of `R`. Then `σ = a w_j(x) σ' b⁻¹`, where `w_j(x) = floorWeyl j x` exchanges `e_j` and `e*_j` up to
the scalar `x`, `σ'` fixes one pair more, `a` and `b` are in the unipotent group `𝖴`, `a` fixes
the first `j` pairs, and `a`, `b`, `σ'` lie in `GL(R)`. -/
lemma exists_eq_mul_floorWeyl_mul_of_mem_intGL {j : Fin 𝔰.ϱ} (hσ : σ ∈ floorGroup j)
    (σ_int : σ.val ∈ intGL 𝔰.BesselIndex R) (x : Aˣ) (hx : σ.val (eStar j) (inl j) = x.val)
    (x_int : x.val ∈ R ∧ (x⁻¹ : Aˣ).val ∈ R) :
    ∃ a ∈ T.besselU, a ∈ T.floorGroup j ∧ ∃ b ∈ T.besselU, ∃ σ' ∈ T.floorGroup (j + 1),
      σ = a * floorWeyl j x.val * σ' * b⁻¹ ∧
      a.val ∈ intGL 𝔰.BesselIndex R ∧
      b.val ∈ intGL 𝔰.BesselIndex R ∧
      σ'.val ∈ intGL 𝔰.BesselIndex R := by
  -- Choose `a` via `exists_besselU_mul_floorWeyl_of_mem_intGL` so `g = σ⁻¹ (a w_j(x))` fixes
  -- `e_j`, then choose a Heisenberg element `b` to correct `e*_j`.
  obtain ⟨a, ha, ha_floor, a_int, h_fix⟩ :=
    exists_besselU_mul_floorWeyl_of_mem_intGL hT hσ σ_int x hx x_int.2
  let g : T.G := σ⁻¹ * (a * floorWeyl j x.val)
  have g_int : g.val ∈ intGL 𝔰.BesselIndex R :=
    mul_mem (inv_mem σ_int) (mul_mem a_int (weylOn_mem_intGL fun _ _ ↦ by
      rw [Ring.inverse_unit]; exact x_int))
  obtain ⟨v', hv'_col, hv'⟩ : ∃ v', g.val.val *ᵥ Pi.single (eStar j) 1 =
      (TraceOne.heisenbergElem j v').val.val *ᵥ Pi.single (eStar j) 1 ∧
        g⁻¹ * TraceOne.heisenbergElem j v' ∈ T.floorGroup (j + 1) :=
    exists_heisenbergElem_mem_floorGroup h_fix
  let b : T.G := TraceOne.heisenbergElem j v'
  -- The column of `b` at `e*_j` is the corresponding column of the integral matrix `g`.
  have b_int : b.val ∈ intGL 𝔰.BesselIndex R := by
    apply heisenbergElem_mem_intGL hT
    rw [← hv'_col, mulVec_single_one]
    exact fun i ↦ g_int.isIntMatrix i (eStar j)
  refine ⟨a, ha, ha_floor, b, heisenbergElem_mem_besselU j v', g⁻¹ * b, hv',
    group_split_eq σ (a * floorWeyl j x.val) b, a_int, b_int, mul_mem (inv_mem g_int) b_int⟩

/-- The normal form on the big cell, with integrality. Let the form be unimodular over `R`, let
`γ` lie in `GL(R)`, and let the leading minors `δ_1, …, δ_{n-1}` of `Z(γ)`, the matrix of
products of the frame with its image, have inverses in `R` (here `n = ϱ + 1`). Then for every
`j ≤ ϱ` we have `γ = u⁻¹ w_p σ u'`, where `u` and `u'` are in the unipotent group `𝖴`, `w_p`
exchanges `e_a` and `e*_a` up to the scalars `p a` for `a < j` and `σ` fixes these pairs; `u`,
`u'` and `σ` lie in `GL(R)` and the first `j` entries of `p` are units of `R`. -/
theorem exists_integral_big_cell_decomp (hγ : γ.val ∈ intGL 𝔰.BesselIndex R)
    (h_minor : ∀ l : Fin 𝔰.ϱ, ∃ d ∈ R, leadingMinor (T.frameGram γ) l.succ.castSucc * d = 1)
    (j : Fin 𝔰.n) :
    ∃ u ∈ T.besselU, ∃ u' ∈ T.besselU, ∃ p : ℕ → Aˣ, ∃ σ ∈ T.floorGroup j,
      γ = u⁻¹ * (weylElem j p * σ) * u' ∧
      u.val ∈ intGL 𝔰.BesselIndex R ∧
      u'.val ∈ intGL 𝔰.BesselIndex R ∧
      σ.val ∈ intGL 𝔰.BesselIndex R ∧
      ∀ a : ℕ, a < j → (p a).val ∈ R ∧ ((p a)⁻¹ : Aˣ).val ∈ R := by
  -- Induction on `j`: the pivot `⟨e_j, σ e_j⟩` is a unit of `R`, and two Heisenberg elements
  -- clear its column and row.
  induction j using Fin.induction with
  | zero =>
    exact ⟨1, one_mem _, 1, one_mem _, 1, γ,
      mem_floorGroup.2 fun _ _ h ↦ absurd h (Nat.not_lt_zero _),
      by simp [weylElem_zero],
      one_mem _, one_mem _, hγ, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ j ih =>
    obtain ⟨u, hu, u', hu', p, σ, hσ, rfl, u_int, u'_int, σ_int, p_int⟩ := ih
    obtain ⟨d, hd, h_one⟩ := h_minor j
    -- `w_p σ` is integral and has the same minors as `γ`, so the pivot is a unit of `R`
    rw [leadingMinor_frameGram_besselU_mul hu hu'] at h_one
    have w_int : (weylElem j p : T.G).val ∈ intGL 𝔰.BesselIndex R :=
      weylOn_mem_intGL fun a ha ↦ by rw [Ring.inverse_unit]; exact p_int a ha
    obtain ⟨y, hy, h_pivot⟩ : ∃ y ∈ R, σ.val (eStar j) (inl j) * y = 1 :=
      exists_pivot_mul_eq_one hT.isIntMatrix hσ (mul_mem w_int σ_int).isIntMatrix hd h_one
    let x : Aˣ := Units.mkOfMulEqOne (σ.val (eStar j) (inl j)) y h_pivot
    have x_int : x.val ∈ R ∧ (x⁻¹ : Aˣ).val ∈ R := ⟨σ_int.isIntMatrix _ _, hy⟩
    -- split `σ` at floor `j` as `a w_j(x) τ b⁻¹`, where `τ` fixes the first `j + 1` pairs
    obtain ⟨a, ha, ha_floor, b, hb, τ, hτ, h_split, a_int, b_int, τ_int⟩ :=
      exists_eq_mul_floorWeyl_mul_of_mem_intGL hT hσ σ_int x rfl x_int
    refine ⟨a⁻¹ * u, mul_mem (inv_mem ha) hu, b⁻¹ * u', mul_mem (inv_mem hb) hu', update p j x, τ,
      hτ, ?_, mul_mem (inv_mem a_int) u_int, mul_mem (inv_mem b_int) u'_int, τ_int, fun c hc ↦ ?_⟩
    · -- `weylElem j p` commutes with `a` and `w_j(x)`
      have h_w : (weylElem (j.succ : ℕ) (update p j x) : T.G) =
          floorWeyl j x.val * weylElem j p := by
        rw [Fin.val_succ, weylElem_succ, update_self, weylElem_update]
      rw [h_split, Fin.val_castSucc]
      exact group_step_eq (commute_weylElem ha_floor).eq
        (commute_weylElem (floorWeyl_mem_floorGroup (l := j) (c := x.val))).eq h_w
    · -- the new entry `x` and the first `j` entries of `p` are units of `R`
      obtain rfl | h_ne := eq_or_ne c j
      · rwa [update_self]
      · have h_lt : c < (j.castSucc : ℕ) := lt_of_le_of_ne (Nat.le_of_lt_succ hc) h_ne
        rw [update_of_ne h_ne]
        exact p_int c h_lt

end IntegralDecomp

/-- The normal form on the big cell over a field with an element `τ` such that `τ + star τ = 1`: if
the leading minors `δ_1, …, δ_{n-1}` of the matrix `Z(γ)` of products of the frame with its image
are nonzero (the index also allows `δ_0 = 1`), then `γ = u⁻¹ w_p σ u'`. Here `u`, `u'` are in the
unipotent group `𝖴`, `σ` fixes all hyperbolic pairs, and `w_p = weylElem ϱ p`, for units `p a`,
sends e_a ↦ p_a e*_a and e*_a ↦ e_a/p̄_a for a < ϱ and fixes the other basis vectors. -/
theorem exists_big_cell_decomp {A : Type} [Field A] [StarRing A] [TraceOne A] {T : 𝔰.Form A}
    [hT : IsHermitianUnit T.splitGram] {γ : T.G}
    (h_minor : ∀ l : Fin 𝔰.n, leadingMinor (T.frameGram γ) l.castSucc ≠ 0) :
    ∃ u ∈ T.besselU, ∃ u' ∈ T.besselU, ∃ p : ℕ → Aˣ, ∃ σ ∈ T.floorGroup 𝔰.ϱ,
      γ = u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u' := by
  -- Apply the integral normal form to the subring `R = A`, where nonzero minors are invertible.
  have : IsStarStable (⊤ : Subring A) := ⟨fun _ ↦ trivial⟩
  have h_all (x : GL 𝔰.BesselIndex A) : x ∈ intGL 𝔰.BesselIndex (⊤ : Subring A) :=
    mem_intGL.2 ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  have h_unimodular : IsUnimodular (⊤ : Subring A) T.splitGram :=
    ⟨hT.conjTranspose_eq, hT.isUnit.unit, h_all _, hT.isUnit.unit_spec⟩
  have h_inv (l : Fin 𝔰.ϱ) :
      ∃ d ∈ (⊤ : Subring A), leadingMinor (T.frameGram γ) l.succ.castSucc * d = 1 :=
    ⟨_, trivial, mul_inv_cancel₀ (h_minor l.succ)⟩
  obtain ⟨u, hu, u', hu', p, σ, hσ, h_eq, -⟩ :=
    exists_integral_big_cell_decomp h_unimodular (h_all γ.val) h_inv (last 𝔰.ϱ)
  exact ⟨u, hu, u', hu', p, σ, hσ, h_eq⟩

/-- Let `y'` be in the unipotent group `𝖴`, let `σ`, `τ` fix all hyperbolic pairs, and let
`w_p σ y' = y w_q τ`, where `w_p` sends `e_a` to `p a • e*_a`. Then the column of `y` at `e*_b`,
times `q b`, has the entry `p a * y' (e_a, e_b)` at `e*_a` and `0` at the other indices (compare
both sides at `e_b`). -/
private lemma big_cell_column_entry {τ y y' : T.G} (hσ : σ ∈ floorGroup 𝔰.ϱ)
    (hτ : τ ∈ floorGroup 𝔰.ϱ) (hy' : y' ∈ T.besselU)
    (h_eq : weylElem 𝔰.ϱ p * (σ * y') = y * (weylElem 𝔰.ϱ q * τ)) (b : Fin 𝔰.ϱ)
    (i : 𝔰.BesselIndex) :
    y.val i (eStar b) * q b =
      (Sum.elim 0 (Sum.elim 0 fun a : Fin 𝔰.ϱ ↦ p a * y'.val (inl a) (inl b)) :
        𝔰.BesselIndex → A) i := by
  trans (weylElem 𝔰.ϱ p * (σ * y')).val i (inl b)
  · rw [h_eq, (commute_weylElem hτ).eq, ← mul_assoc, Subgroup.coe_mul, Units.val_mul,
      weylElem, mul_weylOn_apply]
    simp [Subgroup.coe_mul, Matrix.mul_apply, Units.val_mul,
      mem_floorGroup.1 hτ _ (eStar b) b.is_lt, Matrix.one_apply, mul_ite, BesselIndex.level]
  · rw [← mul_assoc, Subgroup.coe_mul, Units.val_mul, coe_weylElem_mul hσ, Matrix.mul_apply]
    have below (k : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) : y'.val (inr k) (inl b) = 0 := by
      rw [mem_besselU.1 hy' (inr k) (inl b) (b.is_lt.le.trans (le_level_inr k)),
        Matrix.one_apply_ne Sum.inr_ne_inl]
    obtain a | m | a := i <;>
      simp [Fintype.sum_sum_type, diagonal_apply, below, ite_mul]

/-- Let `y`, `y'` be in the unipotent group `𝖴`, let `σ`, `τ` fix all hyperbolic pairs, and let
`w_p σ y' = y w_q τ`, where `w_p` sends `e_a` to `p a • e*_a`. Comparing the columns at `e_b` of
both sides gives that `y` fixes `e*_b` and that `p b = q b`, for `b < ϱ`. -/
lemma big_cell_column_eq {τ y y' : T.G} (hσ : σ ∈ floorGroup 𝔰.ϱ) (hτ : τ ∈ floorGroup 𝔰.ϱ)
    (hy : y ∈ T.besselU) (hy' : y' ∈ T.besselU)
    (h_eq : weylElem 𝔰.ϱ p * (σ * y') = y * (weylElem 𝔰.ϱ q * τ)) (b : Fin 𝔰.ϱ) :
    (∀ i : 𝔰.BesselIndex, y.val i (eStar b) = if i = eStar b then 1 else 0) ∧ p b = q b := by
  -- Apply both sides to `e_b`. The left side lies in the span of the `e*_a` with `a ≤ b` and has
  -- `p b` at `e*_b`; the right side `q b • y e*_b` has `0` at `e*_a` for `a < b`, `q b` at `e*_b`.
  let z : 𝔰.BesselIndex → A :=
    Sum.elim 0 (Sum.elim 0 fun a : Fin 𝔰.ϱ ↦ p a * y'.val (inl a) (inl b))
  have h_entry (i : 𝔰.BesselIndex) : y.val i (eStar b) * q b = z i :=
    big_cell_column_entry hσ hτ hy' h_eq b i
  have h_pq : p b = q b := by
    have h1 := h_entry (eStar b)
    dsimp only [z, eStar] at h1
    rw [Sum.elim_inr, Sum.elim_inr, mem_besselU.1 hy _ _ le_rfl,
      mem_besselU.1 hy' (inl b) (inl b) le_rfl, Matrix.one_apply_eq, Matrix.one_apply_eq,
      one_mul, mul_one] at h1
    exact Units.ext h1.symm
  refine ⟨fun i ↦ ?_, h_pq⟩
  -- On and below the diagonal use unipotence of `y`; above it use the column of `y'`.
  obtain h | h := le_or_gt (BesselIndex.level (eStar b)) (BesselIndex.level i)
  · rw [mem_besselU.1 hy i (eStar b) h, Matrix.one_apply]
  rw [ite_eq_right (ne_of_apply_ne BesselIndex.level h.ne),
    ← (q b).isUnit.mul_left_eq_zero, h_entry]
  obtain a | m | a := i
  · rfl
  · rfl
  have hba : b < a := lt_of_not_ge fun hab ↦ h.not_ge (Nat.sub_le_sub_left hab _)
  simp only [z, Sum.elim_inr, mem_besselU.1 hy' (inl a) (inl b) hba.le,
    Matrix.one_apply_ne (fun he ↦ hba.ne' (Sum.inl.inj he)), mul_zero]

/-- A unipotent element `y ∈ 𝖴` whose columns at every `e*_b` (`b < ϱ`) equal the corresponding
standard basis vectors is `1`. -/
private lemma eq_one_of_mem_besselU_of_col_eStar {y : T.G} (hy : y ∈ T.besselU)
    (h_col : ∀ (b : Fin 𝔰.ϱ) (i : 𝔰.BesselIndex),
      y.val i (eStar b) = if i = eStar b then 1 else 0) : y = 1 := by
  -- Multiplication by these columns of the identity selects the columns at `eStar`.
  refine eq_one_of_mem_besselU_of_fix (B := (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A).submatrix
    (Equiv.refl _) eStar) hy ?_ ?_
  · rw [mul_submatrix_one]
    exact Matrix.ext fun i b ↦ (h_col b i).trans Matrix.one_apply.symm
  · ext a b
    simp [Matrix.toRows₂, Matrix.submatrix, Matrix.one_apply, eStar]

/-- The factors of the normal form on the big cell are unique: if `u⁻¹ w_p σ u' = v⁻¹ w_q τ v'` with
`u`, `u'`, `v`, `v'` in the unipotent group `𝖴` and `σ`, `τ` fixing all hyperbolic pairs (`w_p`
exchanges `e_a` and `e*_a` up to the scalars `p a`), then `p` and `q` agree below `ϱ`, `σ = τ`,
`u = v` and `u' = v'`. -/
theorem big_cell_factors_unique {τ : T.G} (hσ : σ ∈ floorGroup 𝔰.ϱ) (hτ : τ ∈ floorGroup 𝔰.ϱ)
    {u u' v v' : T.G} (hu : u ∈ T.besselU) (hu' : u' ∈ T.besselU) (hv : v ∈ T.besselU)
    (hv' : v' ∈ T.besselU)
    (h_eq : u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u' = v⁻¹ * (weylElem 𝔰.ϱ q * τ) * v') :
    (∀ a : Fin 𝔰.ϱ, p a = q a) ∧ σ = τ ∧ u = v ∧ u' = v' := by
  -- Put `y = u v⁻¹` and `y' = u' v'⁻¹`; then `w_p σ y' = y w_q τ`.
  obtain ⟨y, rfl⟩ : ∃ y : T.G, y * v = u := mul_right_surjective v u
  obtain ⟨y', rfl⟩ : ∃ y' : T.G, y' * v' = u' := mul_right_surjective v' u'
  simp only [mul_mem_cancel_right hv, mul_mem_cancel_right hv'] at hu hu'
  replace h_eq : weylElem 𝔰.ϱ p * (σ * y') = y * (weylElem 𝔰.ϱ q * τ) := group_cancel_sides h_eq
  -- the columns at the `e_b` give `y e*_b = e*_b` and `p b = q b`
  have h_col (b : Fin 𝔰.ϱ) :
      (∀ i : 𝔰.BesselIndex, y.val i (eStar b) = if i = eStar b then 1 else 0) ∧ p b = q b :=
    big_cell_column_eq hσ hτ hu hu' h_eq b
  -- `y` fixes every `e*_b`, so `y = 1`
  obtain rfl : y = 1 := eq_one_of_mem_besselU_of_col_eStar hu fun b ↦ (h_col b).1
  -- then `w_p = w_q`, and `y' = σ⁻¹ τ` is unipotent and fixes the hyperbolic planes, so `y' = 1`
  have h_weyl : (weylElem 𝔰.ϱ p : T.G) = weylElem 𝔰.ϱ q :=
    weylElem_eq_of_agree fun a ha ↦ (h_col ⟨a, ha⟩).2
  have h_rest : y' = σ⁻¹ * τ := group_eq_inv_mul_of_one_mul h_weyl h_eq
  have h_floor : y' ∈ T.floorGroup 𝔰.ϱ := Set.mem_of_eq_of_mem h_rest (mul_mem (inv_mem hσ) hτ)
  obtain rfl : y' = 1 := eq_one_of_mem_floorGroup_inf (l := 𝔰.ϱ)
    (Subgroup.mem_inf.2 ⟨h_floor, (unipotentBelow_eq_besselU le_rfl).ge hu'⟩) (.inl le_rfl)
  exact ⟨fun a ↦ (h_col a).2, inv_mul_eq_one.1 h_rest.symm, one_mul v, one_mul v'⟩

/-- If `σ` fixes all hyperbolic pairs and `v₁ w_p σ v₂⁻¹ = w₁ w_q σ w₂⁻¹` with `v = (v₁, v₂)`,
`w = (w₁, w₂)` in `𝖴 × 𝖴`, then `v = w` and `p`, `q` agree below `ϱ`. So `(v, w_p)` can be
recovered from the element `v₁ w_p σ v₂⁻¹`. Here `𝖴` = `besselU` is the unipotent group and
`w_p` exchanges `e_a` and `e*_a` up to the scalars `p a`. -/
theorem big_cell_unique (hσ : σ ∈ floorGroup 𝔰.ϱ) {v w : T.besselU × T.besselU}
    (h_eq : (v.1 : T.G) * (weylElem 𝔰.ϱ p * σ) * (v.2 : T.G)⁻¹ =
      (w.1 : T.G) * (weylElem 𝔰.ϱ q * σ) * (w.2 : T.G)⁻¹) :
    (∀ a : Fin 𝔰.ϱ, p a = q a) ∧ v = w := by
  obtain ⟨h_pq, -, h_left, h_right⟩ := big_cell_factors_unique hσ hσ (inv_mem v.1.prop)
    (inv_mem v.2.prop) (inv_mem w.1.prop) (inv_mem w.2.prop) (by simpa only [inv_inv] using h_eq)
  exact ⟨h_pq, Prod.ext (Subtype.ext (inv_inj.1 h_left)) (Subtype.ext (inv_inj.1 h_right))⟩

/-- Let `T.splitGram` be unimodular over `R`, and let `w_p = weylElem ϱ p` send e_a ↦ p_a e*_a and
e*_a ↦ e_a/p̄_a for a < ϱ, fixing the other basis vectors. If `u⁻¹ w_p σ u'` lies in `GL(R)`, where
`u`, `u'` are in the unipotent group `𝖴` and `σ` fixes all hyperbolic pairs, and the inverses of
`p a`, `a < ϱ`, lie in `R`, then `u`, `σ` and `u'` lie in `GL(R)`. -/
theorem big_cell_factors_mem_intGL [IsHermitianUnit T.splitGram]
    [TraceOne A] {R : Subring A} [IsStarStable R]
    (hT : IsUnimodular R T.splitGram) {u u' : T.G} (hu : u ∈ T.besselU) (hu' : u' ∈ T.besselU)
    (hσ : σ ∈ floorGroup 𝔰.ϱ) (hp : ∀ a : Fin 𝔰.ϱ, ((p a)⁻¹ : Aˣ).val ∈ R)
    (h_int : (u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u').val ∈ intGL 𝔰.BesselIndex R) :
    u.val ∈ intGL 𝔰.BesselIndex R ∧ σ.val ∈ intGL 𝔰.BesselIndex R ∧
      u'.val ∈ intGL 𝔰.BesselIndex R := by
  -- The minors are the products of the first entries of `p`; so there is an integral normal form,
  -- and it is the given one.
  have h_minor (l : Fin 𝔰.ϱ) : ∃ d ∈ R, leadingMinor
      (T.frameGram (u⁻¹ * (weylElem 𝔰.ϱ p * σ) * u').val) l.succ.castSucc * d = 1 := by
    refine ⟨∏ a : Fin l.succ, ((p a)⁻¹ : Aˣ).val, prod_mem fun a _ ↦ hp (a.castLE l.is_lt), ?_⟩
    rw [leadingMinor_frameGram_besselU_mul hu hu', leadingMinor_weylElem_mul hσ l.succ,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ ↦ (p a).mul_inv
  obtain ⟨v, hv, v', hv', q, τ, hτ, h_eq, v_int, v'_int, τ_int, -⟩ :=
    exists_integral_big_cell_decomp hT h_int h_minor (last 𝔰.ϱ)
  obtain ⟨-, rfl, rfl, rfl⟩ := big_cell_factors_unique hσ hτ hu hu' hv hv' h_eq
  exact ⟨v_int, τ_int, v'_int⟩

end New.Filling
