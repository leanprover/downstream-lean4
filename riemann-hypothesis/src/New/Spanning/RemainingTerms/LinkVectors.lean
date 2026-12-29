module

import Mathlib.Algebra.Ring.IsFormallyReal
public import New.Spanning.Unfolding.TermStructure
public import New.Spanning.RemainingTerms.BorderedDeterminant

/-!
# The vectors `z⁺` and `Υ_γ⁻¹ z⁺`

Let `γ` be an element of the unitary group, with the link isometry `Υ_γ` of the positive space
`X₀ ⊥ E z⁺`. Let `z` be the last vector of the frame and let `A` be spanned by the others.

* `New.Filling.zPlus`, `New.Filling.invLinkZPlus`: the vectors `z⁺` and `Υ_γ⁻¹ z⁺` in `X₀ ⊥ E z⁺`.
* `New.Filling.linkVectors_mulVec_eq_zero_of_mem_map`: elements in the image of `linkedX₀ γ`
  (`X₀^γ = X₀ ∩ Υ_γ⁻¹ X₀`) are orthogonal to `z⁺` and `Υ_γ⁻¹ z⁺`.
* `New.Filling.gram_linkVectors`, `New.Filling.HasCellRank.det_gram_linkVectors_mul`: the Gram
  matrix of `z⁺` and `Υ_γ⁻¹ z⁺`, and its determinant in terms of the discriminant of the frames.
* `New.Filling.linkVectorPairs`: the negatives of the two vectors, as pairs in the graph of `Υ_γ`;
  there they represent the products with `z` and `γ z`
  (`New.Filling.linkVectorPairs_mul_linkMetric_mul`).

Notions from other files:
* `S.G E`: the unitary group of the form `S.ratGram` on the space with the basis `e₁, …, e_ϱ`, a
  basis of `X₀`, `z`, `e*₁, …, e*_ϱ`; the frame is `(e₁, …, e_ϱ, z)`.
* `S.positiveGram`: the Gram matrix of `X₀ ⊥ E z⁺`, where `z⁺` has the norm `N = S.N`.
* `linkIsometry γ`: the isometry `Υ_γ` of `X₀ ⊥ E z⁺`.
* `S.HasCellRank j γ`: the term `γ` has the cell rank `j`, the order of a distinguished leading
  minor of the products of the frame with its image under `γ`.
-/

@[expose] public section

noncomputable section

open Matrix Sum NumberField

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} {S : Filling E 𝔰} {γ : S.G E}
  {j : Fin (𝔰.ϱ + 2)}

/-- The basis vector `z⁺` of the positive space `X₀ ⊥ E z⁺` (of norm `S.N`), supported at the
`inr ()` coordinate of `𝔰.MiddleIndex`. -/
abbrev zPlus (E : Type) [Field E] (𝔰 : Shape) : 𝔰.MiddleIndex → E :=
  Pi.single (inr ()) 1

/-- The preimage `Υ_γ⁻¹ z⁺` of `z⁺` under the link isometry `Υ_γ = linkIsometry γ` on the positive
space `X₀ ⊥ E z⁺`. -/
abbrev invLinkZPlus (γ : S.G E) : 𝔰.MiddleIndex → E :=
  (linkIsometry γ).symm (zPlus E 𝔰)

/-- Pairing `z⁺` (`zPlus E 𝔰`) with any vector `b` of `X₀ ⊥ E z⁺` for `S.positiveGram` gives
`S.N * b (inr ())`. -/
private lemma dotProduct_single_inr_positiveGram_mulVec (b : 𝔰.MiddleIndex → E) :
    star (zPlus E 𝔰) ⬝ᵥ S.positiveGram *ᵥ b = S.N * b (inr ()) := by
  rw [dotProduct_positiveGram_mulVec_eq_sum_add]
  simp [zPlus]

/-- Pairing `Υ_γ⁻¹ z⁺` (`invLinkZPlus γ`) with any vector `b` of `X₀ ⊥ E z⁺` for `S.positiveGram`
gives `S.N * linkIsometry γ b (inr ())`. -/
private lemma dotProduct_invLinkZPlus_positiveGram_mulVec (γ : S.G E) (b : 𝔰.MiddleIndex → E) :
    star (invLinkZPlus γ) ⬝ᵥ S.positiveGram *ᵥ b = S.N * linkIsometry γ b (inr ()) := by
  rw [← dotProduct_positiveGram_mulVec_linkIsometry γ, invLinkZPlus,
    LinearEquiv.apply_symm_apply, dotProduct_single_inr_positiveGram_mulVec]

section LinkVectors

variable (γ)

/-- The two vectors `z⁺` and `Υ_γ⁻¹ z⁺` of the positive space `X₀ ⊥ E z⁺`, as columns. Here
`Υ_γ = linkIsometry γ` is the link isometry of `γ`, and `inr ()` is the index of `z⁺`. -/
def linkVectors : Matrix 𝔰.MiddleIndex (Fin 2) E :=
  (of ![zPlus E 𝔰, invLinkZPlus γ])ᵀ

/-- The products of a vector `a` of `X₀ ⊥ E z⁺` with `z⁺` and `Υ_γ⁻¹ z⁺` are `N` times the
`z⁺`-coordinates of `a` and of `Υ_γ a`, where `Υ_γ` is the link isometry of `γ`. -/
lemma linkVectors_mulVec (a : 𝔰.MiddleIndex → E) :
    ((linkVectors γ)ᴴ * S.positiveGram) *ᵥ a =
      ![S.N * a (inr ()), S.N * linkIsometry γ a (inr ())] := by
  rw [← mulVec_mulVec]
  funext i
  fin_cases i
  · exact dotProduct_single_inr_positiveGram_mulVec a
  · exact dotProduct_invLinkZPlus_positiveGram_mulVec γ a

/-- Vectors in the image under `inclPositive E 𝔰` of `X₀^γ = X₀ ∩ Υ_γ⁻¹ X₀` (`linkedX₀ γ`) are
orthogonal, for `S.positiveGram`, to `z⁺` and `Υ_γ⁻¹ z⁺` in `X₀ ⊥ E z⁺`. -/
theorem linkVectors_mulVec_eq_zero_of_mem_map {a : 𝔰.MiddleIndex → E}
    (ha : a ∈ (linkedX₀ γ).map (inclPositive E 𝔰)) :
    ((linkVectors γ)ᴴ * S.positiveGram) *ᵥ a = 0 := by
  obtain ⟨v, hv, rfl⟩ := ha
  change ((linkVectors γ)ᴴ * S.positiveGram) *ᵥ (v ⊕ᵥ 0) = 0
  simp [linkVectors_mulVec, mem_linkedX₀.1 hv]

end LinkVectors

/-- Let `γ` have a cell rank `j` (`HasCellRank`): it is in the normal form
`NormOnePairOccursFrom j γ`, the leading minor of order `j` of the products of the frame with its
image under `γ` is not zero, and `j` is the top index `ϱ + 1` exactly if the discriminant
`𝗀 = S.termDisc γ` of these two frames is not zero. If `𝗀 = 0`, then `Υ_γ⁻¹ z⁺` is a multiple of
`z⁺`. -/
theorem HasCellRank.exists_linkIsometry_symm_eq_smul (hγ : S.HasCellRank j γ)
    (h_disc : S.termDisc γ = 0) :
    ∃ μ : E, invLinkZPlus γ = μ • zPlus E 𝔰 := by
  -- Here `X₀^γ = X₀`, so the vector is orthogonal to `X₀`.
  have h_orth (v : 𝔰.κ → E) : star (invLinkZPlus γ) ⬝ᵥ S.positiveGram *ᵥ (v ⊕ᵥ 0) = 0 := by
    have h_products : ((linkVectors γ)ᴴ * S.positiveGram) *ᵥ (v ⊕ᵥ 0) = 0 :=
      linkVectors_mulVec_eq_zero_of_mem_map γ ⟨v, by simp [hγ.linkedX₀_eq_top h_disc], rfl⟩
    rw [← mulVec_mulVec] at h_products
    exact congrFun h_products 1
  use invLinkZPlus γ (inr ())
  ext (i | i)
  · have h_coord : star (invLinkZPlus γ) ⬝ᵥ S.positiveGram *ᵥ (Pi.single i 1 ⊕ᵥ 0) =
        star (invLinkZPlus γ (inl i)) := by
      rw [dotProduct_positiveGram_mulVec_eq_sum_add]
      simp [Pi.single_apply]
    rw [h_orth, eq_comm, star_eq_zero] at h_coord
    simp [zPlus, h_coord]
  · simp [zPlus]

/-- For a filling `S` of shape `𝔰` over `E` and a rational point `γ` in `S.G E` whose frame-product
matrix `S.frameProducts γ` has nonzero determinant `δ`, the `z⁺`-coordinate (`inr ()`) of
`Υ_γ⁻¹ z⁺` (`invLinkZPlus γ`), where `Υ_γ = linkIsometry γ` is the link isometry of `γ` and
`z⁺ = zPlus E 𝔰`, equals `-(S.N / δ)` times the leading minor
`leadingMinor (S.frameProducts γ) 𝔰.top.castSucc`. -/
private lemma linkIsometry_symm_single_inr_eq (γ : S.G E) (hδ : (S.frameProducts γ).det ≠ 0) :
    invLinkZPlus γ (inr ()) =
      -(S.N / (S.frameProducts γ).det) * leadingMinor (S.frameProducts γ) 𝔰.top.castSucc := by
  -- Let `δ` be the determinant of the products and `δ'` the minor before it. The link sends
  -- `y₀ + δ' z⁺` to `-(δ / N) z⁺` for some `y₀` in `X₀`, so `Υ_γ⁻¹ z⁺ = -(N / δ) (y₀ + δ' z⁺)`.
  obtain ⟨y, hy, hy_top⟩ : ∃ y : Fin (𝔰.ϱ + 1) → E,
      S.frameProducts γ *ᵥ y = Pi.single 𝔰.top (S.frameProducts γ).det ∧
      y 𝔰.top = leadingMinor (S.frameProducts γ) 𝔰.top.castSucc :=
    exists_mulVec_eq_single_det (S.frameProducts γ)
  have h_image : linkIsometry γ (-(S.N / (S.frameProducts γ).det) •
      (((frameImage γ *ᵥ y) ∘ 𝔰.indexX₀) ⊕ᵥ fun _ : Unit ↦ y 𝔰.top)) = zPlus E 𝔰 := by
    rw [map_smul, linkIsometry_frameImage_mulVec hy]
    ext (i | i) <;> simp [zPlus, Nat.cast_ne_zero.2 S.N_prime.ne_zero, hδ]
  rw [invLinkZPlus, ← h_image, LinearEquiv.symm_apply_apply, ← hy_top]
  rfl

/-- Let `γ` have the cell rank `j`: it is in the normal form `NormOnePairOccursFrom j γ`, the
leading minor `δ_j` of order `j` of the products of the frame with its image under `γ` is not zero,
and `j` is the top index exactly if the discriminant `𝗀` of these two frames is not zero. Then
`𝗀 = |δ_j|² (1 - |u|²)`, where `u` is the `z⁺`-coordinate of `Υ_γ⁻¹ z⁺` (`invLinkZPlus γ`),
`Υ_γ` is the link isometry of `γ`, and `|x|²` means `x x̄`. -/
lemma HasCellRank.termDisc_eq_mul_linkIsometry_symm (hγ : S.HasCellRank j γ) :
    S.termDisc γ =
      leadingMinor (S.frameProducts γ) j * star (leadingMinor (S.frameProducts γ) j) *
        (1 - star (invLinkZPlus γ (inr ())) * invLinkZPlus γ (inr ())) := by
  have hN : (S.N : E) ≠ 0 := Nat.cast_ne_zero.2 S.N_prime.ne_zero
  by_cases h_disc : S.termDisc γ = 0
  · -- The vector `invLinkZPlus γ` is `μ z⁺` and has the norm of `z⁺`, so `|μ| = 1`.
    obtain ⟨μ, hμ⟩ : ∃ μ : E, invLinkZPlus γ = μ • zPlus E 𝔰 :=
      hγ.exists_linkIsometry_symm_eq_smul h_disc
    have h_norm : star (invLinkZPlus γ) ⬝ᵥ S.positiveGram *ᵥ invLinkZPlus γ = S.N := by
      simpa [invLinkZPlus, zPlus] using
        dotProduct_invLinkZPlus_positiveGram_mulVec γ (invLinkZPlus γ)
    rw [hμ, dotProduct_positiveGram_mulVec_eq_sum_add] at h_norm
    simp [h_disc, hμ, zPlus, show star μ * μ = 1 by simpa [zPlus, hN] using h_norm]
  · obtain rfl : j = ⊤ := Fin.eq_last_of_not_lt (not_lt.2 (hγ.lt_iff_termDisc_ne_zero.2 h_disc))
    have hδ : (S.frameProducts γ).det ≠ 0 := mt termDisc_eq_zero_of_det_eq_zero h_disc
    have h_coord : invLinkZPlus γ (inr ()) = -(S.N / (S.frameProducts γ).det) *
        leadingMinor (S.frameProducts γ) 𝔰.top.castSucc :=
      linkIsometry_symm_single_inr_eq γ hδ
    have h_minor : leadingMinor (S.frameProducts γ) ⊤ = (S.frameProducts γ).det := rfl
    rw [h_coord, h_minor, termDisc, frameDisc, star_mul', star_neg, star_div₀, star_natCast]
    field_simp [star_ne_zero.2 hδ]

/-- The Gram matrix of `z⁺` and `Υ_γ⁻¹ z⁺` for the form `S.positiveGram` of the positive space
`X₀ ⊥ E z⁺`. Both diagonal entries are `N = S.N`, the norm of `z⁺`. The entries off the diagonal are
`N u` (row 1, column 2) and `N ū` (row 2, column 1), where `u` is the `z⁺`-coordinate of
`Υ_γ⁻¹ z⁺` (`invLinkZPlus γ`). -/
lemma gram_linkVectors (γ : S.G E) :
    (linkVectors γ)ᴴ * S.positiveGram * linkVectors γ =
      !![(S.N : E), S.N * invLinkZPlus γ (inr ());
        S.N * star (invLinkZPlus γ (inr ())), S.N] := by
  have h_first : ((linkVectors γ)ᴴ * S.positiveGram) *ᵥ zPlus E 𝔰 =
      ![(S.N : E), S.N * star (invLinkZPlus γ (inr ()))] := by
    ext i
    fin_cases i <;> simp [linkVectors, positiveGram, zPlus, mul_comm]
  have h_second : ((linkVectors γ)ᴴ * S.positiveGram) *ᵥ invLinkZPlus γ =
      ![S.N * invLinkZPlus γ (inr ()), S.N] := by
    simp [linkVectors_mulVec, invLinkZPlus, zPlus]
  ext i k
  fin_cases i <;> fin_cases k
  exacts [congrFun h_first 0, congrFun h_second 0, congrFun h_first 1, congrFun h_second 1]

/-- If `γ` has the cell rank `j` (`HasCellRank`), the Gram determinant of `z⁺` and `Υ_γ⁻¹ z⁺`,
times `|δ_j|²`, is `N² 𝗀`. Here `𝗀` is the discriminant of the frame and its image under `γ`, and
`δ_j` is the leading minor of order `j` of their products, which is not zero. -/
lemma HasCellRank.det_gram_linkVectors_mul (hγ : S.HasCellRank j γ) :
    ((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).det *
        (leadingMinor (S.frameProducts γ) j * star (leadingMinor (S.frameProducts γ) j)) =
      S.N ^ 2 * S.termDisc γ := by
  rw [gram_linkVectors, det_fin_two_of, hγ.termDisc_eq_mul_linkIsometry_symm]
  ring

/-! ### The two vectors as pairs in the link -/

/-- The index in `linkVectors γ = (z⁺, Υ_γ⁻¹ z⁺)` of the vector that represents the product with
`z` on each half of a pair: `Υ_γ⁻¹ z⁺` for the first half and `z⁺` for the second half, on which
this is the product with `γ z` before the pair is formed. -/
def zFormIndex : Unit ⊕ Unit → Fin 2 := Sum.elim (fun _ ↦ 1) fun _ ↦ 0

/-- The index map `zFormIndex` from `Unit ⊕ Unit` to `Fin 2` is injective. -/
lemma zFormIndex_injective : zFormIndex.Injective := by decide

/-- The two pairs in the link of `γ` (the graph of `Υ_γ`) with the sources `-Υ_γ⁻¹ z⁺` (column
`inl ()`) and `-z⁺` (column `inr ()`). -/
def linkVectorPairs (γ : S.G E) : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (Unit ⊕ Unit) E :=
  (of fun a : Unit ⊕ Unit ↦
    ((linkSourceEquiv γ).symm (-(linkVectors γ).col (zFormIndex a))).val)ᵀ

/-- Each column `(linkVectorPairs γ).col a` belongs to the link subspace `link γ`. -/
lemma col_linkVectorPairs_mem (γ : S.G E) (a : Unit ⊕ Unit) : (linkVectorPairs γ).col a ∈ link γ :=
  ((linkSourceEquiv γ).symm (-(linkVectors γ).col (zFormIndex a))).prop

/-- `linkSource E 𝔰` sends the column `a` of `linkVectorPairs γ` to
`-(linkVectors γ).col (zFormIndex a)`, the negated column of `linkVectors γ` at `zFormIndex a`. -/
lemma linkSource_col_linkVectorPairs (γ : S.G E) (a : Unit ⊕ Unit) :
    linkSource E 𝔰 ((linkVectorPairs γ).col a) = -(linkVectors γ).col (zFormIndex a) :=
  (linkSourceEquiv γ).apply_symm_apply _

/-- The link of `γ` (`link γ`) consists of the pairs of the classes of `t` and `γ⁻¹ t` modulo `A`,
for `t` orthogonal to `A` and `γ A`. Write such a pair as `p = (y₀ + λ' z, y₀' + λ z)`, so that `λ'`
is the `z`-coordinate of the first class and `λ` that of the second; its source `linkSource E 𝔰 p`
is `y₀ + λ z⁺`. The two columns of `linkVectorPairs γ` are the pairs with the sources `-Υ_γ⁻¹ z⁺`
(column `inl ()`) and `-z⁺` (column `inr ()`). The product of column `a` with `p`, for the form
`S.linkMetric` on pairs, is minus the product of column `zFormIndex a` of `linkVectors γ` with
`y₀ + λ z⁺`, for the form `S.positiveGram` of `X₀ ⊥ E z⁺`. -/
lemma conjTranspose_linkVectorPairs_mul_mulVec_apply {p : 𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex → E}
    (hp : p ∈ link γ) (a : Unit ⊕ Unit) :
    (((linkVectorPairs γ)ᴴ * S.linkMetric) *ᵥ p) a =
      -(((linkVectors γ)ᴴ * S.positiveGram) *ᵥ linkSource E 𝔰 p) (zFormIndex a) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  change star ((linkVectorPairs γ).col a) ⬝ᵥ S.linkMetric *ᵥ p =
    -(star ((linkVectors γ).col (zFormIndex a)) ⬝ᵥ S.positiveGram *ᵥ linkSource E 𝔰 p)
  rw [linkMetric_form_of_mem_link (col_linkVectorPairs_mem γ a) hp, linkSource_col_linkVectorPairs,
    star_neg, neg_dotProduct]

/-- Let the columns of `w` lie in the link of `γ`. Their products with the columns of
`linkVectorPairs γ` for `S.linkMetric` are the two rows `zRowBlockDiagonal (S.ratMiddle E)` applied
to them: the products with `z` on each half of a pair. -/
lemma linkVectorPairs_mul_linkMetric_mul {σ : Type} [Fintype σ]
    {w : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) σ E} (hw : colSpan w ≤ link γ) :
    (linkVectorPairs γ)ᴴ * S.linkMetric * w = zRowBlockDiagonal (S.ratMiddle E) * w := by
  ext a i
  have h_mem : w.col i ∈ link γ := col_mem_of_colSpan_le hw i
  change (((linkVectorPairs γ)ᴴ * S.linkMetric) *ᵥ w.col i) a =
    (zRowBlockDiagonal (S.ratMiddle E) *ᵥ w.col i) a
  rw [conjTranspose_linkVectorPairs_mul_mulVec_apply h_mem, linkVectors_mulVec,
    linkIsometry_linkSource h_mem]
  cases a <;> simp [zFormIndex, linkSource, linkTarget, Shape.middleGram, mulVec, dotProduct]

/-- The Gram matrix of the two columns of `linkVectorPairs γ` for `S.linkMetric` equals the Gram
matrix of `Υ_γ⁻¹ z⁺` and `z⁺` for `S.positiveGram`: that is, the Gram matrix of the columns of
`linkVectors γ`, reindexed by `zFormIndex`. -/
lemma gram_linkVectorPairs (γ : S.G E) :
    (linkVectorPairs γ)ᴴ * S.linkMetric * linkVectorPairs γ =
      ((linkVectors γ)ᴴ * S.positiveGram * linkVectors γ).submatrix zFormIndex zFormIndex := by
  ext a b
  change (((linkVectorPairs γ)ᴴ * S.linkMetric) *ᵥ (linkVectorPairs γ).col b) a =
    (((linkVectors γ)ᴴ * S.positiveGram) *ᵥ (linkVectors γ).col (zFormIndex b)) (zFormIndex a)
  rw [conjTranspose_linkVectorPairs_mul_mulVec_apply (col_linkVectorPairs_mem γ b),
    linkSource_col_linkVectorPairs,
    mulVec_neg, Pi.neg_apply, neg_neg]

end New.Filling
