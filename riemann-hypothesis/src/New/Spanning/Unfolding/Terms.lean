module

import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import New.Spanning.RemainingTerms.Box
public import New.Spanning.RemainingTerms.SiegelLemma
public import New.Spanning.Unfolding.BesselLevelStructure
import Lib.SiegelWeil.Mass

/-!
# Near terms in the filling theorem: frames, cell ranks, nearness and integrality

The terms `γ` of the count in the filling theorem are rational elements of the unitary group.
The data are `S : New.Filling E 𝔰` for a shape `𝔰`, with the size hypotheses
`New.Filling.IsAdmissible`, which compare all constants with powers of the large parameter `b`.
For the frame `(e₁, …, e_ϱ, z)`, `New.frameImage γ` is the matrix of its image under `γ`, and
`S.frameProducts γ` is the Gram matrix of the frame against its image, with leading minors
`New.leadingMinor`. This file describes how the flags of the frame and of its image under `γ` meet,
defines the cell rank and nearness of `γ`, proves a norm identity for `S.termDisc γ`, bounds the
Gram entries of near terms by powers of `S.b`, and shows that the Gram entries of terms are
algebraic integers.

## Main definitions and results

* `New.Filling.CharsAgree`, `New.PairOccursAt`, `New.Filling.HasCellRank`: the terms that respect
  the unipotent character, the vectors common to the two flags of a term, and its cell rank.
* `New.Filling.integralColumns`: the matrices over `E` whose columns lie in the part in `X₀` of the
  lattice of a class.
* `New.Filling.IsNear`: `γ` is near if some boxed point `y` (`New.Filling.boxedPoints`) has `γ⁻¹ y`
  boxed.
* `New.Filling.mul_dotProduct_comp_indexX₀_eq_sub` gives the norm identity over `E`.
  `New.Filling.map_termDisc_eq_norm` uses its sum of squares at an infinite place to show
  `S.termDisc γ` is real and nonnegative there. `New.Filling.termDisc_eq_zero_of_det_eq_zero` shows
  that the discriminant vanishes when the frame-product matrix is singular.
* `New.Filling.IsNear.norm_frameProducts_le`, `New.Filling.IsNear.norm_map_leadingMinor_sq_le`: for
  a near term, the Gram entries and the leading minors are bounded by powers of the size parameter
  `S.b`.

Notions from other files:
* `New.Filling.G`: for a commutative ring R with involution, the unitary group over R of ϱ
  hyperbolic pairs and the middle Gram matrix diag(1, …, 1, −N) on X₀ ⊕ Ez, in the basis e₁, …, e_ϱ;
  x_i (i in κ), z; e*₁, …, e*_ϱ.
* `New.Filling.termDisc`: 𝗀(γ) = |D_{ϱ+1}|² − N²|D_ϱ|², with D_l the leading minors of
  `New.Filling.frameProducts γ`.
* `New.Shape.Form.besselU`, `New.Shape.Form.besselU0`: the Bessel unipotent group 𝖴 of isometries
  that are block upper unitriangular and trivial on the middle block, and its elements that fix each
  vector of the frame.
* `New.Filling.mainSecondMoment`, `New.Filling.identitySecondMoment`: the numbers
  sourceDim² / (besselDegree · mass), with the mass of the genus of the standard lattice, and
  sourceDim times the order of the reduced image of the Bessel subgroup `besselS`.
-/

@[expose] public section

noncomputable section

section FlagsAndCellRanks

open NumberField Matrix Fintype

namespace New

variable {R : Type*} {E : Type} [CommRing R] [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
  [StarRing R] {T : 𝔰.Form R}

/-- For a square matrix T on the middle coordinates, the two-row block diagonal matrix with two
copies of the row of T indexed by z. -/
abbrev Filling.zRowBlockDiagonal (T : 𝔰.Form R) :
    Matrix (Unit ⊕ Unit) (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) R :=
  T.toRows₂.fromBlocks 0 0 T.toRows₂
/-- The module of the vectors x of X₀ for which there is a pair of middle vectors, both orthogonal
to z, that lies in the links (`New.link`) of both γ and γ' and whose first vector has
X₀-coordinates x. -/
def commonLink (γ γ' : T.G) : Submodule R (𝔰.κ → R) :=
  (link γ ⊓ link γ' ⊓ (Filling.zRowBlockDiagonal T).mulVecLin.ker).map
    (LinearMap.funLeft R R (Sum.inl ∘ .inl))

/-- The frame f = (e₁, …, e_ϱ, z) and its image γf satisfy fx = γfy for some coefficient vectors
x, y that vanish at indices above a and have x_a = c, y_a = c'. -/
def PairOccursAt (γ : T.G) (c c' : R) (a : Fin (𝔰.ϱ + 1)) : Prop :=
  ∃ x y : Fin (𝔰.ϱ + 1) → R,
    frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) *ᵥ x = frameImage γ.val.val *ᵥ y ∧
    x a = c ∧ y a = c' ∧ ∀ b : Fin (𝔰.ϱ + 1), b > a → x b = 0 ∧ y b = 0

/-- For some c with c c̄ = 1 and every index a ≥ j (counted from 0), the flags of f and γf share a
vector with leading coefficients c and 1 at a. -/
def NormOnePairOccursFrom (j : ℕ) (γ : T.G) : Prop :=
  ∃ c : R, c * star c = 1 ∧ ∀ a : Fin (𝔰.ϱ + 1), j ≤ a.val → PairOccursAt γ c 1 a

namespace Filling

/-! ### Forms, coordinates, cell ranks and nearness -/

/-- The Gram matrix over E of the form on the space: two dual isotropic blocks of rank ϱ around the
middle Gram matrix `S.ratMiddle E` of X₀⊕Ez. -/
abbrev ratGram : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E := (S.ratMiddle E).splitGram

/-- The block diagonal matrix diag(M, −M) over E on two copies of X₀⊕Ez, M = `S.ratMiddle E`. -/
abbrev linkForm : Matrix (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) (𝔰.MiddleIndex ⊕ 𝔰.MiddleIndex) E :=
  (S.ratMiddle E).fromBlocks 0 0 (-S.ratMiddle E)

/-- For a class c, the inverse of the matrix `New.Filling.classBasis` c; it takes rational
coordinates to coordinates in the basis of the lattice h_cΛ₀. -/
def classCoord (c : S.Classes) :
    Matrix (Fin 𝔰.ϱ ⊕ 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (Fin 𝔰.ϱ ⊕ 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (𝔸f E) :=
  (S.classBasis c)⁻¹.val

/-- The matrix whose columns are the standard basis vectors of X₀, written in the basis of the
middle part of the lattice h_cΛ₀ of the class c. It is `New.middleInclusionMatrix` times the inverse
of the chosen representative `c.out` of c in U(X₀)(𝔸_f), whose image in the unitary group of V is
h_c = `S.classRep c`. It depends on this choice of representative. -/
def classCoordX₀ (c : S.Classes) : Matrix (𝔰.κ ⊕ Unit) 𝔰.κ (𝔸f E) :=
  middleInclusionMatrix 𝔰 S.piN * ((c.out⁻¹ : Gf E 𝔰.κ) : Matrix 𝔰.κ 𝔰.κ (𝔸f E))

/-- The tuples, indexed by `ι`, of rational vectors of `Λ ∩ X₀`, for the lattice `Λ` of the class
`c`, as the columns of a matrix over `E`. A vector of `X₀` lies in `Λ` when its coordinates
`S.classCoordX₀ c` in a basis of the lattice are integral at every finite place. Sums and integer
multiples of such tuples are again such tuples. -/
def integralColumns (ι : Type) (c : S.Classes) : AddSubgroup (Matrix 𝔰.κ ι E) where
  carrier := {q | IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix q)}
  zero_mem' := by simp [IsIntMatrix]
  add_mem' hq hq' := by simpa [Matrix.map_add, Matrix.mul_add] using hq.add hq'
  neg_mem' hq := by simpa [Matrix.map_neg] using hq.neg

variable {S} in
lemma mem_integralColumns {ι : Type} {c : S.Classes} {q : Matrix 𝔰.κ ι E} :
    q ∈ S.integralColumns ι c ↔ IsIntMatrix (Ô E) (S.classCoordX₀ c * finAdeleMatrix q) :=
  .rfl

/-- The number `n_p = #R̄₀ n_X N ^ (-k f)` against which pairs of terms are counted: here `R̄₀` is
the reduced image of the Bessel subgroup `besselS`, `n_X` the number of classes and `f` the number
of infinite places. -/
abbrev pairCountScale : ℝ :=
  Nat.card (S.reducedImage besselS) * card S.Classes / S.N ^ (𝔰.k * numInfPlaces E)

/-- γ has cell rank j ≤ ϱ+1: `New.NormOnePairOccursFrom` j holds, the leading minor D_j of
`S.frameProducts γ` is nonzero, and `S.termDisc γ` is nonzero exactly when j = ϱ+1. -/
@[mk_iff]
structure HasCellRank (j : Fin (𝔰.ϱ + 1 + 1)) (γ : S.G E) : Prop where
  /-- For some c with c c̄ = 1 and every index a ≥ j, the flags of the frame f and of γf share a
  vector with leading coefficients c and 1 at a. -/
  normOnePairOccursFrom : NormOnePairOccursFrom j.val γ
  /-- The leading minor D_j of the products of the two frames is nonzero. -/
  leadingMinor_ne_zero : leadingMinor (S.frameProducts γ) j ≠ 0
  /-- The cell rank is the top one, ϱ+1, exactly when `S.termDisc γ` is nonzero. -/
  lt_iff_termDisc_ne_zero : 𝔰.ϱ < j.val ↔ S.termDisc γ ≠ 0

variable (γ : S.G E)

/-- The product over the infinite places v of E of the complex absolute values of the images under
the embeddings `Φ v` of `S.termDisc γ` = |D_{ϱ+1}|² − N²|D_ϱ|², where D_l is the leading minor of
order l of `S.frameProducts γ`. -/
def termDiscNorm : ℝ := ∏ v : InfinitePlace E, ‖Φ v (S.termDisc γ)‖

/-- The rational element γ is near: there is an archimedean point y such that both y and γ⁻¹y
lie in the set `New.Filling.boxedPoints` of boxed points. -/
def IsNear : Prop :=
  ∃ y ∈ S.boxedPoints, (S.ratToInf γ)⁻¹ * y ∈ S.boxedPoints

/-- The finite character `New.Filling.unipotentChar` takes the same value at u and at γ⁻¹uγ for
every rational u in 𝖴 ∩ γ𝖴γ⁻¹. -/
def CharsAgree : Prop :=
  ∀ u ∈ besselU, ∀ u' ∈ besselU, u * γ = γ * u' →
    S.unipotentChar (S.ratToFin u) = S.unipotentChar (S.ratToFin u')

end Filling

end New

end FlagsAndCellRanks

namespace New.Filling

open Subgroup Real NumberField Matrix Finset ComplexOrder Complex Fin Floors FloorGroups Nat

variable {R : Type} [CommRing R] [StarRing R] {𝔰 : Shape} {T : 𝔰.Form R} {s s' : T.G}
  {E : Type} [Field E] [CMType E] {S : Filling E 𝔰} {γ u : S.G E} {c c' : S.Classes}
  {r : S.ResidueGL} {x y : Fin (𝔰.ϱ + 1) → E}

/-! ### Frames and the Bessel subgroup -/

/-- The frame columns of a product s s' are s times those of s'. -/
lemma frameImage_mul : frameImage (s * s').val.val = s.val.val * frameImage s'.val.val := rfl

/-- Multiplying γ on the right by an element u of `New.Shape.Form.besselU0`, which fixes the frame
(e₁, …, e_ϱ, z), does not change the image of the frame. -/
lemma frameImage_mul_of_mem_besselU0 (hu : u ∈ besselU0) :
    frameImage (γ * u).val.val = frameImage γ.val.val := by
  obtain ⟨hu_bessel, hu_frame⟩ := mem_besselU0_iff.1 hu
  simp [submatrix_mul_besselFrame hu_bessel, hu_frame]

/-- The isometry s⁻¹s' fixes the frame (e₁, …, e_ϱ, z) if and only if s and s' map the frame to
the same vectors. -/
lemma frameImage_inv_mul_eq_iff :
    frameImage (s⁻¹ * s').val.val = frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R) ↔
      frameImage s.val.val = frameImage s'.val.val := by
  -- cancel the invertible matrix `s⁻¹` on the left
  refine Iff.trans ?_ s⁻¹.val.val.mul_right_inj_of_invertible
  rw [← frameImage_mul, ← frameImage_mul, inv_mul_cancel, eq_comm]
  rfl

/-- A unitary γ preserves the form on combinations of frame vectors: γf · y has the same product
with itself as f · y. -/
lemma form_frameImage_mulVec (γ : S.G E) (y : Fin (𝔰.ϱ + 1) → E) :
    star (frameImage γ.val.val *ᵥ y) ⬝ᵥ (S.ratMiddle E).splitGram *ᵥ frameImage γ.val.val *ᵥ y =
      star (frameImage 1 *ᵥ y) ⬝ᵥ (S.ratMiddle E).splitGram *ᵥ frameImage 1 *ᵥ y := by
  rw [frameImage_mulVec γ.val.val, U.form_mulVec_mulVec γ]

/-! ### Vectors shared by two frames and the norm identity -/

/-- Pairing the standard frame `e₁, …, e_ϱ, z` with a vector `v` reads off its coordinates
at the dual vectors `e*_a`, followed by its coordinate at `z` multiplied by `-N`. -/
lemma frameImage_one_conjTranspose_mulVec_ratGram (v : 𝔰.BesselIndex → E) :
    (frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E))ᴴ *ᵥ S.ratGram *ᵥ v =
      Fin.snoc (fun a : Fin 𝔰.ϱ ↦ v (eStar a)) (-(S.N * v 𝔰.z)) := by
  -- Multiply by blocks before expanding the individual coordinates.
  simp [funext_iff, forall_fin_succ', ratGram, Shape.middleGram, Shape.Form.splitGram,
    ↓fromBlocks_mulVec, mulVec, dotProduct, Matrix.one_apply]

/-- For the coefficients `x` of a combination of the frame `e_1, …, e_ϱ, z_N`, the product, for the
form `S.ratGram`, of this combination with `y` is the sum of `x̄_a y(e*_a)` over `a ≤ ϱ` minus
`N x̄_z y(z)`, where `x_z` is the last coefficient and `y(·)` are coordinates of `y`. -/
lemma form_frameImage_one
    (x : Fin (𝔰.ϱ + 1) → E) (y : 𝔰.BesselIndex → E) :
    star (frameImage 1 *ᵥ x) ⬝ᵥ S.ratGram *ᵥ y =
      ∑ a : Fin 𝔰.ϱ, star (x a.castSucc) * y (eStar a) - S.N * (star (x 𝔰.top) * y 𝔰.z) := by
  rw [star_mulVec, ← dotProduct_mulVec, S.frameImage_one_conjTranspose_mulVec_ratGram]
  simp [dotProduct, sum_univ_castSucc, sub_eq_add_neg, mul_left_comm]

/-- The product of an isotropic frame vector with the image of a frame vector is the coordinate of
the image at the dual isotropic vector. -/
lemma frameProducts_castSucc_apply (γ : S.G E) (i : Fin 𝔰.ϱ) (a : Fin (𝔰.ϱ + 1)) :
    S.frameProducts γ i.castSucc a = γ.val.val (.inr (.inr i)) (𝔰.besselFrame a) := by
  simp [frameGram, Matrix.mul_apply]

/-- The product of `z` with the image of a frame vector is `-N` times the coordinate of the image
along `z`. -/
lemma frameProducts_top_apply (γ : S.G E) (a : Fin (𝔰.ϱ + 1)) :
    S.frameProducts γ 𝔰.top a = -(S.N : E) * γ.val.val 𝔰.z (𝔰.besselFrame a) := by
  simp [frameGram, Shape.Form.splitGram, Shape.middleGram, Matrix.mul_apply]

/-- The Gram matrix of the frame sends the coefficients of a translated frame vector
to its pairings with the standard frame. -/
private lemma frameProducts_mulVec :
    let v := frameImage γ.val.val *ᵥ y
    S.frameProducts γ *ᵥ y = snoc (v ∘ eStar) (-(S.N * v 𝔰.z)) := by
  rw [frameProducts, frameGram_eq_frameImage, ← mulVec_mulVec, ← mulVec_mulVec]
  exact S.frameImage_one_conjTranspose_mulVec_ratGram _

/-- If `f · x = γ f · y`, then the `z`-coefficients of `x` and `y` have the same norm. -/
lemma star_mul_last_eq_of_frameImage_eq
    (hxy : frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ x =
      frameImage γ.val.val *ᵥ y) :
    star (x 𝔰.top) * x 𝔰.top = star (y 𝔰.top) * y 𝔰.top := by
  have h_norm := form_frameImage_mulVec γ y
  rw [← hxy, form_frameImage_one, form_frameImage_one] at h_norm
  simpa [frameImage_one_mulVec, S.N_prime.ne_zero] using h_norm

/-- If `γ f · y = f · x`, then its products with the frame vanish except the one with `z`, which
is `-N` times the `z`-coefficient of `x`. -/
lemma frameProducts_mulVec_of_frameImage_eq
    (hxy : frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ x =
      frameImage γ.val.val *ᵥ y) :
    S.frameProducts γ *ᵥ y = Pi.single 𝔰.top (-S.N * x 𝔰.top) := by
  rw [frameProducts_mulVec, ← hxy, frameImage_one_mulVec]
  funext i
  refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> simp [castSucc_ne_last]

/-- The middle form is anisotropic on the vectors without `z`-coordinate. -/
lemma eq_zero_of_ratMiddle_form_eq_zero (w : 𝔰.MiddleIndex → E) (hw : w (Sum.inr ()) = 0)
    (h_norm : star w ⬝ᵥ S.ratMiddle E *ᵥ w = 0) :
    w = 0 := by
  have hx : w ∘ Sum.inl = 0 := eq_zero_of_star_dotProduct_self (by
    simpa [middleGram, hw, dotProduct, mulVec, Matrix.one_apply] using h_norm)
  funext i
  cases i with
  | inl a => exact congrFun hx a
  | inr u => exact hw

section FrameProducts

variable {D : E} (h_prod : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top D)
include h_prod

/-- If `γ f · y` is orthogonal to `e₁, …, e_ϱ` and has product `D` with `z`, then it has no
`e*`-part. -/
lemma frameImage_mulVec_eStar_eq_zero (a : Fin 𝔰.ϱ) :
    (frameImage γ.val.val *ᵥ y) (eStar a) = 0 := by
  simpa [frameProducts_mulVec, castSucc_ne_last] using congrFun h_prod a.castSucc

/-- If `γ f · y` is orthogonal to `e₁, …, e_ϱ` and has product `D` with `z`, then `-N` times
its `z`-coordinate is `D`. -/
lemma neg_mul_frameImage_mulVec_z_eq :
    -(S.N * (frameImage γ.val.val *ᵥ y) 𝔰.z) = D := by
  simpa [frameProducts_mulVec] using congrFun h_prod 𝔰.top

end FrameProducts

/-- Let `S` be a filling over the CM field `E`, with the prime `N = S.N`, and let `γ ∈ S.G E`. Let
`y = frameImage γ *ᵥ c` be a combination of the image `γ f` of the frame `f = (e_1, …, e_ϱ, z)`
whose products with `f`, the vector `S.frameProducts γ *ᵥ c`, are `(0, …, 0, c')`. Let
`y₀ = y ∘ 𝔰.indexX₀` be the part of `y` in the definite summand `X₀`, and `c_z = c 𝔰.top` the
coefficient at `z`. Then `N ⟨y₀, y₀⟩ = c' c̄' - N² c_z c̄_z`. -/
theorem mul_dotProduct_comp_indexX₀_eq_sub
    {c : Fin (𝔰.ϱ + 1) → E} {c' : E}
    (h_products : S.frameProducts γ *ᵥ c = Pi.single 𝔰.top c') :
    S.N * (star ((frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) ⬝ᵥ (frameImage γ *ᵥ c) ∘ 𝔰.indexX₀) =
      c' * star c' - S.N ^ 2 * (c 𝔰.top * star (c 𝔰.top)) := by
  set t : 𝔰.BesselIndex → E := frameImage γ.val.val *ᵥ c
  have h_dual : ∀ a : Fin 𝔰.ϱ, t (eStar a) = 0 := frameImage_mulVec_eStar_eq_zero h_products
  -- The translated vector has the norm of the original frame vector. Its dual coordinates vanish,
  -- so only the definite part and the z-coordinate contribute.
  have h_norm : star (t ∘ 𝔰.indexX₀) ⬝ᵥ (t ∘ 𝔰.indexX₀) - S.N * (star (t 𝔰.z) * t 𝔰.z) =
      -(S.N * (star (c 𝔰.top) * c 𝔰.top)) := by
    have h_form : star t ⬝ᵥ S.ratGram *ᵥ t =
        star (frameImage 1 *ᵥ c) ⬝ᵥ S.ratGram *ᵥ frameImage 1 *ᵥ c := form_frameImage_mulVec γ c
    rw [form_frameImage_one, frameImage_one_mulVec] at h_form
    simpa [middleGram, h_dual, dotProduct, mulVec, splitGram, Matrix.one_apply, sub_eq_add_neg,
      mul_left_comm _ (S.N : E)] using h_form
  have h_last : -(S.N * t 𝔰.z) = c' := neg_mul_frameImage_mulVec_z_eq h_products
  rw [← h_last, star_neg, star_mul', star_natCast]
  linear_combination (S.N : E) * h_norm

/-- If `γ f · y` is orthogonal to `e₁, …, e_ϱ` and has product `D` with `z`, then at each
infinite place `N` times the squared length of its `X₀`-part is `|D|² - N² |y_z|²`. -/
lemma mul_sum_norm_sq_frameImage_mulVec_eq {D : E}
    (h_prod : S.frameProducts γ *ᵥ y = Pi.single 𝔰.top D) (v : InfinitePlace E) :
    S.N * ∑ i : 𝔰.κ, ‖Φ v ((frameImage γ.val.val *ᵥ y) (𝔰.indexX₀ i))‖ ^ 2 =
      ‖Φ v D‖ ^ 2 - (S.N * ‖Φ v (y 𝔰.top)‖) ^ 2 := by
  -- Each conjugate product in the field identity maps to a squared norm.
  simpa [dotProduct, ← ofReal_inj, conj_mul', mul_conj', mul_pow] using
    congrArg (Φ v) (mul_dotProduct_comp_indexX₀_eq_sub h_prod)

/-- Let γ be any rational element of the unitary group, and let D_l be the leading minors of the
matrix `S.frameProducts γ` of products of the frame (e₁, …, e_ϱ, z) with its image under γ. At every
infinite place v the image of `S.termDisc γ` = |D_{ϱ+1}|² − N²|D_ϱ|², where |x|² means x x̄, equals
its absolute value: it is real and nonnegative. -/
lemma map_termDisc_eq_norm (v : InfinitePlace E) :
    Φ v (S.termDisc γ) = ‖Φ v (S.termDisc γ)‖ := by
  -- Cramer's rule gives `y` with `S.frameProducts γ *ᵥ y = (0, …, 0, det (S.frameProducts γ))` and
  -- last coordinate the leading `ϱ × ϱ` minor; then the norm identity writes
  -- `Φ v (S.termDisc γ)` as `N` times a sum of squares.
  obtain ⟨y, hy, h_last⟩ : ∃ y : Fin (𝔰.ϱ + 1) → E,
      S.frameProducts γ *ᵥ y = Pi.single 𝔰.top (S.frameProducts γ).det ∧
      y 𝔰.top = leadingMinor (S.frameProducts γ) 𝔰.top.castSucc :=
    exists_mulVec_eq_single_det (S.frameProducts γ)
  set q : ℝ := ‖Φ v (S.frameProducts γ).det‖ ^ 2 - (S.N * ‖Φ v (y 𝔰.top)‖) ^ 2 with hq
  have h_eq : S.N * ∑ i : 𝔰.κ, ‖Φ v ((frameImage γ.val.val *ᵥ y) (𝔰.indexX₀ i))‖ ^ 2 = q :=
    mul_sum_norm_sq_frameImage_mulVec_eq hy v
  have h_nonneg : 0 ≤ q := h_eq.le.trans' (by positivity)
  have h_disc : Φ v (S.termDisc γ) = (q : ℂ) := by
    simp [hq, h_last, mul_pow, frameDisc, mul_conj']
  exact eq_coe_norm_of_nonneg (by rwa [h_disc, zero_le_real])

/-- At an infinite place, the squared norm of the frame-product determinant is the norm of the
discriminant plus `N²` times the squared norm of the preceding leading minor. -/
lemma norm_map_termDisc_add_sq_eq_norm_det_sq (v : InfinitePlace E) :
    ‖Φ v (S.termDisc γ)‖ + (S.N * ‖Φ v (leadingMinor (S.frameProducts γ) 𝔰.top.castSucc)‖) ^ 2 =
      ‖Φ v (S.frameProducts γ).det‖ ^ 2 := by
  apply eq_sub_iff_add_eq.mp
  rw [← Complex.ofReal_inj, ← map_termDisc_eq_norm]
  simp [frameDisc, Complex.mul_conj', mul_pow]

/-- If the matrix of products of the frame with its image under `γ` is singular, then
`S.termDisc γ` vanishes. -/
lemma termDisc_eq_zero_of_det_eq_zero (h_det : (S.frameProducts γ).det = 0) :
    S.termDisc γ = 0 := by
  -- At an infinite place the norm of the discriminant is then the negative of a square.
  let v : InfinitePlace E := Classical.ofNonempty
  have h_sum := norm_map_termDisc_add_sq_eq_norm_det_sq (γ := γ) v
  rw [h_det, map_zero, norm_zero, zero_pow (by decide)] at h_sum
  have h_norm : ‖Φ v (S.termDisc γ)‖ = 0 :=
    ((add_eq_zero_iff_of_nonneg_left (norm_nonneg _) (sq_nonneg _)).mp h_sum).1
  simpa using h_norm

/-- If `S.termDisc γ` is nonzero, then `γ` has cell rank `ϱ + 1` (`S.HasCellRank` at
`last (𝔰.ϱ + 1)`). First, `NormOnePairOccursFrom (ϱ + 1)` holds vacuously, since no frame index lies
beyond it. Second, the determinant of `S.frameProducts γ` is nonzero. -/
lemma hasCellRank_last (h_disc_ne : S.termDisc γ ≠ 0) : S.HasCellRank (last (𝔰.ϱ + 1)) γ := by
  have h_form : NormOnePairOccursFrom (last (𝔰.ϱ + 1)).val γ :=
    ⟨1, by simp, fun a ha ↦ absurd ha (by simp [a.is_le])⟩
  exact ⟨h_form, mt termDisc_eq_zero_of_det_eq_zero h_disc_ne, by simp [h_disc_ne]⟩

/-- Let `γ` be a rational element of the unitary group and `γ_v = S.ratToInf γ v` its rescaled image
at the infinite place `v`. Let `Z = realFrameGram γ_v` be the matrix of products of the frame
`(e₁, …, e_ϱ, z)` with its image under `γ_v`, and `D_ϱ` the leading principal minor of order `ϱ` of
`Z`. Then `gramDiscReal Z = |det Z|² - |D_ϱ|²` is `s²` times the complex absolute value of
`S.termDisc γ` under the embedding `Φ v`, where `s` is the product of the squared scales
`S.frameScaleSq v a` of the `n = ϱ + 1` frame vectors. -/
lemma gramDiscReal_realFrameGram_ratToInf (v : InfinitePlace E) :
    RealPlace.gramDiscReal (realFrameGram (S.ratToInf γ v)) =
      (∏ a : Fin 𝔰.n, S.frameScaleSq v a) ^ 2 * ‖Φ v (S.termDisc γ)‖ := by
  -- The minors scale by products of the `S.frameScaleSq v a`; the last factor,
  -- `S.frameScaleSq v 𝔰.ϱ = 1 / N`, accounts for the `N ^ 2` in `S.termDisc γ`.
  have h_det : (realFrameGram (S.ratToInf γ v)).det =
      (∏ a : Fin 𝔰.n, S.frameScaleSq v a : ℝ) * Φ v (S.frameProducts γ).det := by
    simpa [frameScaleSq] using S.det_submatrix_realFrameGram_ratToInf γ v id
  have h_minor : leadingMinor (realFrameGram (S.ratToInf γ v)) 𝔰.top.castSucc =
      (∏ a : Fin 𝔰.ϱ, S.frameScaleSq v a : ℝ) *
        Φ v (leadingMinor (S.frameProducts γ) 𝔰.top.castSucc) := by
    simp [leadingMinor, det_submatrix_realFrameGram_ratToInf, frameScaleSq]
  have h_disc : frameDisc 1 (realFrameGram (S.ratToInf γ v)) =
      ((∏ a : Fin 𝔰.n, S.frameScaleSq v a) ^ 2 : ℝ) * Φ v (S.termDisc γ) := by
    simp [frameDisc, h_det, h_minor, frameScaleSq, prod_univ_castSucc]
    field [Nat.Prime.ne_zero]
  rw [RealPlace.gramDiscReal, h_disc, re_ofReal_mul, ← ofReal_re ‖Φ v _‖, ← map_termDisc_eq_norm]

/-! ### Passing to the infinite and the finite places; the Bessel group; sizes of constants -/

/-- The image of an element of `New.Shape.Form.besselU0` at an infinite place lies in the
corresponding subgroup of the complex unitary group `𝔰.G₁`. -/
lemma ratToInf_mem_besselU0 (hu : u ∈ besselU0) (v : InfinitePlace E) :
    S.ratToInf u v ∈ besselU0 :=
  ⟨hu.left.ratToInf_mem_agreeWithOneOn v, hu.right.ratToInf_mem_agreeWithOneOn v⟩

/-- Dividing each coordinate by its basis scale intertwines the rational and infinite frame maps. -/
lemma frameImage_ratToInf_mulVec_div (γ : S.G E) (v : InfinitePlace E) (x : Fin (𝔰.ϱ + 1) → E) :
    frameImage (S.ratToInf γ v).val.val *ᵥ (fun k ↦ Φ v (x k) / S.basisScale v (𝔰.besselFrame k)) =
      fun i ↦ Φ v ((frameImage γ *ᵥ x) i) / S.basisScale v i := by
  funext i
  simp only [mulVec, dotProduct, submatrix_apply, id_eq, ratToInf_apply, map_sum, map_mul, sum_div]
  exact sum_congr rfl fun k _ ↦ by field_simp [basisScale_ne_zero]

/-- The image of γ at v is the conjugate of Φ_v γ by the diagonal `S.basisScale v`, so applied to
frame coordinates rescaled relative to a reference index a it gives the rescaled value of γf · y. -/
lemma frameImage_ratToInf_mulVec (γ : S.G E) (v : InfinitePlace E) (a i : 𝔰.BesselIndex)
    (y : Fin (𝔰.ϱ + 1) → E) :
    (frameImage (S.ratToInf γ v).val.val *ᵥ fun l : Fin (𝔰.ϱ + 1) ↦
        S.basisScale v a / S.basisScale v (𝔰.besselFrame l) * Φ v (y l)) i =
      S.basisScale v a / S.basisScale v i * Φ v ((frameImage γ.val.val *ᵥ y) i) := by
  simp only [div_mul_eq_mul_div, mul_div_assoc]
  exact congrFun ((Matrix.mulVec_smul _ (S.basisScale v a) _).trans
    (congrArg (S.basisScale v a • ·) (frameImage_ratToInf_mulVec_div γ v y))) i

/-- The property that a norm-one pair occurs from `j` passes from a rational element γ to its
rescaled image `S.ratToInf γ v` at any infinite place `v`. -/
lemma _root_.New.NormOnePairOccursFrom.ratToInf (v : InfinitePlace E) {j : ℕ}
    (h_pair : NormOnePairOccursFrom j γ) :
    NormOnePairOccursFrom j (S.ratToInf γ v) := by
  obtain ⟨c, hc, h_flag⟩ := h_pair
  refine ⟨Φ v c, by simpa using congrArg (Φ v) hc, fun a ha ↦ ?_⟩
  obtain ⟨x, y, hxy, hxa, hya, h_above⟩ := h_flag a ha
  -- `S.ratToInf γ v` is `Φ v γ` conjugated by the diagonal `S.basisScale v`, so rescale the
  -- coordinates of the common vector by `d`, which is `1` at the leading index.
  let d : 𝔰.BesselIndex → ℂ := fun i ↦ S.basisScale v (𝔰.besselFrame a) / S.basisScale v i
  have hd : d (𝔰.besselFrame a) = 1 := by simp [d, basisScale_ne_zero]
  refine ⟨d ∘ 𝔰.besselFrame * Φ v ∘ x, d ∘ 𝔰.besselFrame * Φ v ∘ y, ?_, ?_⟩
  · ext i
    calc (frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
          (d ∘ 𝔰.besselFrame * Φ v ∘ x)) i
        = d i * Φ v ((frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E) *ᵥ x) i) := by
          simpa [d, Function.comp_def, Pi.mul_def] using
            frameImage_ratToInf_mulVec (S := S) 1 v (𝔰.besselFrame a) i x
      _ = d i * Φ v ((frameImage γ.val.val *ᵥ y) i) := by rw [hxy]
      _ = (frameImage (S.ratToInf γ v).val.val *ᵥ (d ∘ 𝔰.besselFrame * Φ v ∘ y)) i :=
          (frameImage_ratToInf_mulVec γ v (𝔰.besselFrame a) i y).symm
  · simp +contextual [hd, hxa, hya, h_above]

/-- If γ is a term over (c, r, c'), then the matrix of h_c⁻¹ γ h_c' in the lattice basis is
integral over Ô E. -/
lemma termsOver.isIntMatrix_translateByClassReps :
    γ ∈ S.termsOver c r c' → IsIntMatrix (Ô E) (S.translateByClassReps c c' γ).val.val := by
  rintro ⟨g, -, hg⟩
  rw [← hg]
  exact g.property.isIntMatrix

/-- For a class c, the matrix classCoord c, which takes rational coordinates to coordinates in the
basis of the lattice h_cΛ₀, carries the form in rational coordinates to the form in lattice
coordinates. -/
lemma classCoord_conj_splitGram (c : S.Classes) :
    (S.classCoord c)ᴴ * (S.latticeMiddle (𝔸f E)).splitGram * S.classCoord c =
      (S.ratMiddle (𝔸f E)).splitGram := by
  have h_basis : (classBasis c).valᴴ * (S.ratMiddle (𝔸f E)).splitGram * (classBasis c).val =
      (S.latticeMiddle (𝔸f E)).splitGram :=
    gram_mul_of_gram_eq (mem_unitaryGroupOf_iff.1 (toBesselH 𝔰 (S.N : 𝔸f E) c.out).prop)
      (gram_besselLatticeBasis _ _ S.piN_mul_star)
  exact gram_inv_of_gram_eq h_basis

/-- The frame image of h_c⁻¹ γ h_c' in the lattice basis is the frame image of γ, read in the
adeles and written in the coordinates classCoord c of the lattice h_cΛ₀. -/
lemma frameImage_translateByClassReps :
    frameImage (S.translateByClassReps c c' γ).val.val =
      S.classCoord c * finAdeleMatrix (frameImage γ.val.val) := by
  -- the right factor `classBasis c'` of `S.translateByClassReps c c' γ` fixes the frame
  rw [coe_translateByClassReps]
  exact frameImage_mul_of_mem_agreeWithOneOn (by simp [classBasis, toBesselH, besselLatticeBasis,
    Matrix.mul_apply, Matrix.one_apply]) _

/-- Changing to the class lattice bases preserves the first-block coordinates of the frame. -/
lemma translateByClassReps_inl_besselFrame (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)) :
    (S.translateByClassReps c c' γ).val (.inl a) (𝔰.besselFrame b) =
      algebraMap E (𝔸f E) (γ.val (.inl a) (𝔰.besselFrame b)) := by
  simpa [classCoord, classBasis, toBesselH, besselLatticeBasis, Matrix.mul_apply, Matrix.one_apply]
    using congrFun₂ (frameImage_translateByClassReps (c := c) (c' := c') (γ := γ)) (.inl a) b

/-- The Gram matrix of the adelic element `h_c⁻¹ γ h_c'` in the lattice basis is that of `γ`. -/
lemma frameGram_translateByClassReps :
    (S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ) = finAdeleMatrix
      (S.frameProducts γ) := by
  -- `S.classCoord c` carries one form to the other (`classCoord_conj_splitGram`), and it fixes the
  -- frame
  have h_frame :
      ((1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex E).submatrix 𝔰.besselFrame id).map
          (algebraMap E (𝔸f E)) * (S.classCoord c)ᴴ =
        (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (𝔸f E)).submatrix 𝔰.besselFrame id := by
    simp [classCoord, ← ext_iff, classBasis, toBesselH, besselLatticeBasis,
      fromBlocks_conjTranspose, Matrix.one_apply, Matrix.mul_apply, forall_fin_succ']
  simp [frameGram_eq_frameImage, frameImage_translateByClassReps, ← classCoord_conj_splitGram c,
    ← Matrix.mul_assoc, map_splitGram_ratMiddle, h_frame]

/-- If γ is near, that is, γ joins two boxed archimedean points, then so is u γ u' for rational u
and u' in the group besselU0 of Bessel unipotent elements that fix the frame. -/
lemma IsNear.mul_of_mem_besselU0 {u' : (S.ratMiddle E).G} (h_near : S.IsNear γ)
    (hu : u ∈ besselU0) (hu' : u' ∈ besselU0) :
    S.IsNear (u * γ * u') := by
  -- if y witnesses that γ is near, then the image of u times y does so for u γ u'
  obtain ⟨y, hy, hy'⟩ := h_near
  refine ⟨S.ratToInf u * y,
    (mul_mem_boxedPoints_iff fun v ↦ ratToInf_mem_besselU0 hu v).2 hy, ?_⟩
  change (S.ratToInf (u * γ * u'))⁻¹ * (S.ratToInf u * y) ∈ S.boxedPoints
  simpa [mul_assoc, mul_mem_boxedPoints_iff, ratToInf_mem_besselU0, hu'] using hy'

/-- An isometry that fixes every vector of the frame (e₁, …, e_ϱ, z) lies in `besselS`. -/
lemma mem_besselS_of_frameImage_eq_one (h_fix : frameImage s.val.val = frameImage 1) :
    s ∈ besselS :=
  mem_besselS_iff_frameImage.2 fun i a _ ↦ congrFun₂ h_fix i a

/-- For filling data with size parameter `b`, the powers `b ^ e` with `e ≤ 10 ^ 5 n ^ 9 f` are at
most `τ = S.tailScale = b ^ (k f / 4)`. Here `n = ϱ + 1` is the number of frame vectors, `k` is the
rank of `X₀` and `f` is the number of infinite places. -/
lemma pow_le_tailScale {e : ℕ} (he : e ≤ 10 ^ 5 * 𝔰.n ^ 9 * numInfPlaces E) :
    S.b ^ e ≤ S.tailScale := by
  -- compare the exponents
  have h_exponent : (e : ℝ) ≤ 𝔰.k * numInfPlaces E / 4 := by
    have hk : 1000 * (2 * 𝔰.ϱ + 2) ^ 9 ≤ 𝔰.k := S.pow_le_k
    rify at he hk
    grw [he, ← hk]
    -- `(2 ϱ + 2) ^ 9 = 2 ^ 9 (ϱ + 1) ^ 9`, and `10 ^ 5 ≤ 1000 * 2 ^ 9 / 4`
    have h_eq : (1000 : ℝ) * (2 * 𝔰.ϱ + 2) ^ 9 * numInfPlaces E / 4 =
        128000 * ((𝔰.ϱ + 1) ^ 9 * numInfPlaces E) := by ring
    rw [h_eq]
    linarith
  simpa [tailScale] using rpow_le_rpow_of_exponent_le S.one_le_b h_exponent

/-- The size parameter `S.b` is positive. -/
lemma b_pos : 0 < S.b := one_pos.trans_le S.one_le_b

/-- The fourth power of `tailScale` `τ = b ^ (k f / 4)` is `b ^ (k f)`, where `k = 𝔰.k` and
`f = numInfPlaces E` is the number of infinite places of `E`. -/
lemma tailScale_pow_four :
    S.tailScale ^ 4 = S.b ^ (𝔰.k * numInfPlaces E) := by
  rw [tailScale, ← rpow_mul_natCast b_pos.le, ← rpow_natCast]
  push_cast
  ring_nf

/-- The ratio of `mainSecondMoment` to `identitySecondMoment` is at least `τ ^ 44 = b ^ (11 k f)`,
where `τ = tailScale`. -/
lemma tailScale_pow_mul_identitySecondMoment_le [S.IsAdmissible] :
    S.tailScale ^ 44 * S.identitySecondMoment ≤ S.mainSecondMoment := by
  rw [pow_mul _ 4 11, tailScale_pow_four, ← pow_mul']
  exact IsAdmissible.mul_identitySecondMoment_le

/-- The prime-product parameter `S.M` is at least `2`. -/
lemma two_le_M : 2 ≤ S.M := by simp [two_le_iff, Nat.Prime.ne_one, Nat.Prime.ne_zero]

/-- The size parameter `S.b` is at least `2`. -/
lemma two_le_b : 2 ≤ S.b := by linarith [S.thousand_le_b]

/-- The tail scale `S.tailScale` is at least `2`. -/
lemma two_le_tailScale : 2 ≤ S.tailScale :=
  two_le_b.trans (by simpa using pow_le_tailScale (S := S) (e := 1) NeZero.one_le)

/-- The tail scale `S.tailScale` is at least `1`. -/
lemma one_le_tailScale : 1 ≤ S.tailScale := one_le_two.trans two_le_tailScale

/-- The number `S.tailScale = b ^ (k f / 4)` is nonnegative, as the size parameter `b` is. Here
`k = |κ|` and `f` is the number of infinite places of `E`. -/
lemma tailScale_nonneg (S : Filling E 𝔰) : 0 ≤ S.tailScale :=
  zero_le_one.trans one_le_tailScale

/-- The identity second-moment contribution `S.identitySecondMoment` is nonnegative. -/
lemma identitySecondMoment_nonneg : 0 ≤ S.identitySecondMoment := by simp [identitySecondMoment]

/-- The main second-moment contribution `S.mainSecondMoment` is nonnegative. -/
lemma mainSecondMoment_nonneg : 0 ≤ S.mainSecondMoment :=
  div_nonneg (sq_nonneg _) (mul_pos S.besselDegree_pos (mass_pos ..)).le

/-- The number `pairCountScale`, which is the size of the reduced image of the Bessel subgroup times
the number of classes, divided by `N ^ (k f)`, is positive. -/
lemma pairCountScale_pos : 0 < S.pairCountScale := by
  have hN : 0 < S.N := S.N_prime.pos
  positivity [Nat.card_pos (α := S.reducedImage besselS)]

/-- For a natural number `C ≤ 10 ^ 5`, `C * 𝔰.n ^ 2 ≤ 𝔰.n ^ 3`. This holds because the filling data
`S` forces `𝔰.n ≥ 10 ^ 5`. -/
lemma mul_sq_le_cube (S : Filling E 𝔰) {C : ℕ} (hC : C ≤ 10 ^ 5) : C * 𝔰.n ^ 2 ≤ 𝔰.n ^ 3 := by
  rw [pow_succ' _ 2]
  exact Nat.mul_le_mul_right _ (hC.trans (S.ten_pow_five_le_varrho.trans 𝔰.ϱ.le_succ))

/-- Let the data be admissible, with size parameter `b = S.b`, and let `γ` be near: some archimedean
point `y` has both `y` and `γ⁻¹ y` in `boxedPoints`. Then the products of the frame vectors with
their images under `γ`, the entries of `S.frameProducts γ`, have absolute value at most
`b ^ (134 n)`, `n = ϱ + 1`, at every infinite place `w`. -/
lemma IsNear.norm_frameProducts_le [S.IsAdmissible] (w : InfinitePlace E)
    (i j : Fin (𝔰.ϱ + 1)) (h_near : S.IsNear γ) :
    ‖Φ w (S.frameProducts γ i j)‖ ≤ S.b ^ (134 * 𝔰.n) := by
  obtain ⟨y, hy, hy'⟩ := h_near
  have h_box : ‖frameVector (y w) i‖ ≤ S.frameBoxRadius := mem_frameBox_of_mem_boxedPoints hy w i
  have h_box' : ‖frameVector (((S.ratToInf γ)⁻¹ * y) w) j‖ ≤ S.frameBoxRadius :=
    mem_frameBox_of_mem_boxedPoints hy' w j
  have hb : 0 < S.b := b_pos
  have hN : 0 < S.N := S.N_prime.pos
  -- The entry `(i, j)` of `realFrameGram (S.ratToInf γ w)` is that of `S.frameProducts γ` times
  -- `|S.realM w| ^ ((ϱ - i) + (ϱ - j)) / N`, and it is bounded by the product of the norms of the
  -- frame vectors `i` of `y` and `j` of `γ⁻¹ y`.
  have h_entry : |S.realM w| ^ (𝔰.ϱ - i + (𝔰.ϱ - j)) * ‖Φ w (S.frameProducts γ i j)‖ ≤
      S.N * ‖frameVector (y w) i‖ * ‖frameVector (((S.ratToInf γ)⁻¹ * y) w) j‖ := by
    simpa [field, ← pow_add] using norm_realFrameGram_le_mul (S.ratToInf γ w) (y w) i j
  -- Both norms are at most `frameBoxRadius = b ^ (37 n)`, and `N ≤ b ^ (60 n)`.
  grw [← one_le_abs_realM, one_pow, one_mul, h_box, frameBoxRadius, h_box', frameBoxRadius, N_le,
    ← pow_add, ← pow_add] at h_entry
  exact h_entry.trans_eq (by ring)

/-- For admissible data with size parameter `b = S.b` and a near term `γ` (see `IsNear`), the
leading minors of the matrix `S.frameProducts γ` of products of the frame with its image under `γ`
have squared absolute value at most `b ^ (270 n²)`, `n = ϱ + 1`, at every infinite place `w`. -/
lemma IsNear.norm_map_leadingMinor_sq_le [S.IsAdmissible] (l : Fin (𝔰.ϱ + 1 + 1))
    (w : InfinitePlace E) (h_near : S.IsNear γ) :
    ‖Φ w (leadingMinor (S.frameProducts γ) l)‖ ^ 2 ≤ S.b ^ (270 * 𝔰.n ^ 2) := by
  have hb : 0 < S.b := b_pos
  -- the minor is a sum of at most `l ^ l` products of `l` entries, each bounded by
  -- `norm_frameProducts_le`
  have h_det : ‖Φ w (leadingMinor (S.frameProducts γ) l)‖ ≤
      (l : ℝ) ^ l.val * S.b ^ (134 * 𝔰.n * l.val) := by
    grw [← place_apply, leadingMinor, det_le (by bound [h_near.norm_frameProducts_le w]),
      Nat.factorial_le_pow]
    simp [← pow_mul]
  -- by `l ≤ ϱ + 1 ≤ b` the left side is at most a power of `b`; compare the exponents
  have hl : (l : ℝ) ≤ S.b := by grw [l.is_le, S.succ_le_b]
  have h_exponent : (l.val + 134 * 𝔰.n * l.val) * 2 ≤ 270 * 𝔰.n ^ 2 := by
    nlinarith only [S.ten_pow_five_le_varrho, l.is_le]
  grw [h_det, hl, ← pow_add, ← pow_mul]
  exact pow_le_pow_right₀ S.one_le_b h_exponent

/-- For `γ` in the Bessel subgroup and classes `c`, `c'` with representatives `h_c`, `h_c'`, the
finite adelic element `h_c⁻¹ γ h_c'` lies in the Bessel subgroup. -/
lemma translateByClassReps_mem_besselS {γ : S.G E} (hγ : γ ∈ besselS) (c c' : S.Classes) :
    S.translateByClassReps c c' γ ∈ besselS := by
  obtain ⟨u, hu, η, rfl⟩ := exists_besselU_mul_toBesselH hγ
  refine mul_mem (mul_mem (inv_mem (classRep_mem_besselS c)) ?_) (classRep_mem_besselS c')
  rw [map_mul, ratToFin_toBesselH]
  exact mem_besselS.2 ⟨_, ratToFin_mem_besselU_iff.2 hu, _, inclHFin_mem_besselH _, rfl⟩

/-- If `γ` is a term over `(c, r, c')` and `u` is a term over `(c, r', d)`
with the same frame image `frameImage γ = frameImage u`, then `r⁻¹ * r'` lies in
`S.reducedImage besselS`, the reduced image of the Bessel subgroup. So `r` and `r'` lie in one left
coset of it. -/
lemma termsOver.inv_mul_mem_reducedImage (hγ : γ ∈ S.termsOver c r c')
    {r' : S.ResidueGL} {d : S.Classes} (hu : u ∈ S.termsOver c r' d)
    (h_same_frame : frameImage γ.val.val = frameImage u.val.val) :
    r⁻¹ * r' ∈ S.reducedImage besselS := by
  obtain ⟨m, hm, h_pos⟩ := mul (inv hγ) hu
  have h_fix : γ⁻¹ * u ∈ besselS :=
    mem_besselS_of_frameImage_eq_one (frameImage_inv_mul_eq_iff.2 h_same_frame)
  refine ⟨m, show (m : S.GFin) ∈ besselS from ?_, hm⟩
  simpa only [h_pos] using translateByClassReps_mem_besselS h_fix c' d

/-- Under `S.IsAdmissible`, let `γ ∈ S.termsOver c r c'` and `u ∈ S.termsOver c r d`. Suppose they
have the same `frameImage`, the image of the frame `(e₁, …, e_ϱ, z)`. Then `c' = d` and `γ⁻¹ * u`
lies in `S.classUnipotent₀ c'`, the integral unipotent elements fixing every frame vector. -/
lemma termsOver.eq_and_mem_classUnipotent₀ [S.IsAdmissible] (hγ : γ ∈ S.termsOver c r c')
    {d : S.Classes} (hu : u ∈ S.termsOver c r d)
    (h_same_frame : frameImage γ.val.val = frameImage u.val.val) :
    c' = d ∧ γ⁻¹ * u ∈ S.classUnipotent₀ c' := by
  -- `γ⁻¹ * u` fixes the frame, so it lies in `besselS`, and it is a term over `(c', 1, d)`
  have h_fix : frameImage (γ⁻¹ * u).val.val = frameImage 1 :=
    frameImage_inv_mul_eq_iff.2 h_same_frame
  have h_frame : γ⁻¹ * u ∈ besselFixer :=
    fun i ↦ Set.forall_mem_range.2 fun a ↦ congrFun₂ h_fix i a
  have h_over : γ⁻¹ * u ∈ S.termsOver c' 1 d := by simpa using mul (inv hγ) hu
  obtain ⟨h_class, h_mem⟩ :=
    eq_and_mem_classUnipotent_of_besselS (mem_besselS_of_mem_besselFixer h_frame) h_over
  -- fixing every frame vector is the extra condition of `classUnipotent₀`
  exact ⟨h_class, h_mem, h_mem.1, h_frame⟩

/-- If `γ` is a term over `(c, r, c')`, so that `h_c⁻¹ γ h_c'` is integral, then the products of
the frame with its image under `γ` are algebraic integers. -/
lemma isIntegral_frameProducts (hγ : γ ∈ S.termsOver c r c')
    (i j : Fin (𝔰.ϱ + 1)) : IsIntegral ℤ (S.frameProducts γ i j) := by
  -- the adelic entry is that of a product of two integral matrices
  have h_int : (S.latticeMiddle (𝔸f E)).frameGram (S.translateByClassReps c c' γ) i j ∈ Ô E :=
    S.isUnimodular_latticeMiddle.splitGram.isIntMatrix.mul
      (termsOver.isIntMatrix_translateByClassReps hγ) _ _
  simpa [frameGram_translateByClassReps] using h_int

end New.Filling

end
