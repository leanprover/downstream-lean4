module

import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.Analysis.Matrix.LDL
import TauCeti.Analysis.Matrix.DeterminantBound.L2OpNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Determinant.ComplementaryMinor
public import Aesop.BuiltinRules
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.RingTheory.SimpleRing.Principal
public import Lib.General.Groups.CongruenceSubgroups

/-!
# Determinants of positive semidefinite matrices, principal minors and hermitian involutions

The file proves inequalities and identities for complex matrices. The norm of a matrix is the `L²`
operator norm, and `≤` between matrices is the positive semidefinite order. It also studies a
hermitian involution `J` and its unitary group `New.U J`, the group of invertible matrices `g` with
`gᴴ * J * g = J`, with real coordinates on skew-hermitian matrices. For signs `ε i = ±1`,
`New.signMatrix ε` is their diagonal matrix and `New.USign ε` its unitary group.

## Main definitions and results

* `New.norm_det_le_norm_det_of_posSemidef`: `0 ≤ P ≤ Q` implies `|det P| ≤ |det Q|`.
* `New.principalMinor`: the principal minor on the indices satisfying a predicate `p`.
* `New.principalMinor_blockDiagonal'`: principal minors factor over blocks of possibly
  different sizes.
* `New.jacobi_complementary_minor`: Jacobi's theorem, the principal minors of `x⁻¹` from the
  complementary principal minors of `x`.
* `New.IsHermitianInvolution J`: `J` is hermitian and `J * J = 1`. Examples are `1` and the diagonal
  matrices of signs `New.signMatrix ε`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Haar.TotalMass` for sources.
-/

@[expose] public section

/-! ## Positive semidefinite matrices -/

section PosSemidefDet

open Matrix ComplexOrder MatrixOrder Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ}

/-- If `P` and `Q - P` are positive semidefinite complex square matrices, that is `0 ≤ P ≤ Q` in
the Loewner order, then `|det P| ≤ |det Q|`. -/
lemma New.norm_det_le_norm_det_of_posSemidef (hP : P.PosSemidef) (h_le : (Q - P).PosSemidef) :
    ‖P.det‖ ≤ ‖Q.det‖ :=
  CStarAlgebra.norm_le_norm_of_le_of_nonneg (hP.det_le_det h_le) hP.det_nonneg

end PosSemidefDet

/-!
## Principal minors and Jacobi's complementary minor theorem

* `New.principalMinor_eq_det`: the principal minor of `x` on the indices satisfying `p` is the
  determinant of the matrix with the rows of `x` on `p` and those of `1` off `p`. Most identities of
  this section are reduced to determinants in this way.
* `New.U.principalMinor_coe_inv`, `New.U.principalMinor_compl`: inverse and complementary minors in
  `New.USign ε`. This is the group of `g` in `GL n ℂ` with `gᴴ J g = J`, for the diagonal matrix
  `J = New.signMatrix ε` of signs `ε i = ±1`.
-/

section PrincipalMinors

open Matrix ComplexOrder ComplexConjugate MatrixOrder Fintype Norms.L2Operator CStarAlgebra

namespace New

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### Definition and the operator norm bound -/

/-- The principal minor of the complex matrix `y` on the set of indices satisfying `p`. -/
noncomputable def principalMinor (y : Matrix n n ℂ) (p : n → Prop) [DecidablePred p] : ℂ :=
  (toBlock y p p).det

variable {x b : Matrix n n ℂ} {p : n → Prop} [DecidablePred p] {ε : n → ℤˣ} (g : USign ε)

/-- The absolute value of the principal minor of a complex square matrix `x` on the indices
satisfying `p` is at most `‖x‖ ^ k`, where `‖x‖` is the operator norm and `k` is the number of
these indices. -/
theorem norm_principalMinor_le_pow : ‖principalMinor x p‖ ≤ ‖x‖ ^ card {i // p i} := by
  exact (x.toBlock p p).norm_det_le_l2_opNorm_pow.trans
    (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_submatrix_le x
      Subtype.val_injective Subtype.val_injective) _)

-- lets `aesop` reduce an equality of two determinants to an equality of the two matrices
attribute [local aesop 1%] congr

/-! ### Principal minors as determinants -/

/-- A principal minor is a full determinant: with `D` the diagonal projection onto the indices
satisfying `p`, the matrix `1 - D * (1 - x)` has the rows of `x` on `p` and the rows of `1` off
`p`, and its determinant is the principal minor of `x` on `p`. -/
@[local simp low]
theorem principalMinor_eq_det :
    principalMinor x p = (1 - diagonal (fun i : n ↦ if p i then 1 else 0) * (1 - x)).det := by
  -- The matrix is block triangular, with diagonal blocks the block of `x` on `p` and `1`.
  set A : Matrix n n ℂ := 1 - diagonal (fun i ↦ if p i then 1 else 0) * (1 - x)
  have h_tri (i : n) (hi : ¬p i) (j : n) (hj : p j) : A i j = 0 := by
    aesop (add simp Matrix.one_apply)
  have h_on : A.toBlock p p = x.toBlock p p := by aesop
  have h_off : A.toBlock (¬p ·) (¬p ·) = 1 := by
    aesop (add simp [Matrix.one_apply, toBlock])
  simp [twoBlockTriangular_det A p h_tri, h_on, h_off, principalMinor]

/-- A principal minor of the block diagonal matrix with blocks `x` and `y` is the product of the
principal minors of `x` and `y` on the indices of each block that satisfy `p`. -/
lemma principalMinor_fromBlocks {y : Matrix m m ℂ} {p : n ⊕ m → Prop} [DecidablePred p] :
    principalMinor (fromBlocks x 0 0 y) p =
      principalMinor x (fun i : n ↦ p (Sum.inl i)) *
        principalMinor y (fun j : m ↦ p (Sum.inr j)) := by
  -- by `principalMinor_eq_det` all three minors are determinants; the left matrix is block diagonal
  simp only [principalMinor_eq_det, ← det_fromBlocks_zero₂₁ _ 0]
  congr 1
  -- the two matrices agree entrywise
  aesop (add simp Matrix.one_apply)

/-- A principal minor of a block diagonal matrix is the product of the principal minors on the
selected indices in each block. The blocks may have different sizes. -/
theorem principalMinor_blockDiagonal' {o : Type*} {κ : o → Type*}
    [Fintype o] [DecidableEq o] [∀ t, Fintype (κ t)] [∀ t, DecidableEq (κ t)]
    (u : ∀ t, Matrix (κ t) (κ t) ℂ) (p : (Σ t, κ t) → Prop) [DecidablePred p] :
    principalMinor (blockDiagonal' u) p =
      ∏ t, principalMinor (u t) (fun i ↦ p ⟨t, i⟩) := by
  let D (t : o) : Matrix (κ t) (κ t) ℂ := diagonal fun i ↦ if p ⟨t, i⟩ then 1 else 0
  have hD : blockDiagonal' D = diagonal (fun i : Σ t, κ t ↦ if p i then (1 : ℂ) else 0) :=
    blockDiagonal'_diagonal _
  have h_block : 1 - blockDiagonal' D * (1 - blockDiagonal' u) =
      blockDiagonal' (fun t ↦ 1 - D t * (1 - u t)) := by
    rw [← blockDiagonal'_one, ← blockDiagonal'_sub, ← blockDiagonal'_mul, ← blockDiagonal'_sub]
    rfl
  rw [principalMinor_eq_det, ← hD, h_block, det_blockDiagonal']
  simp only [principalMinor_eq_det, D]

/-- Jacobi's complementary minor theorem: for a complex square matrix `x` with `det x ≠ 0`, the
principal minor of `x⁻¹` on the indices satisfying `p` equals the principal minor of `x` on the
complementary indices divided by `det x`. -/
theorem jacobi_complementary_minor (hx : x.det ≠ 0) :
    principalMinor x⁻¹ p = principalMinor x (fun i : n ↦ ¬p i) / x.det := by
  have h := det_submatrix_comp_inr_eq_sign_mul_det_mul_det_submatrix_comp_inl_nonsing_inv
    x hx.isUnit (Equiv.sumCompl p) 1 1
  rw [eq_div_iff hx, mul_comm]
  simpa [principalMinor, toSquareBlockProp, toBlock, Function.comp_def] using h.symm

/-- The principal minor map on complex matrices is continuous. -/
@[fun_prop]
theorem continuous_principalMinor : Continuous fun y : Matrix n n ℂ ↦ principalMinor y p := by
  simp only [principalMinor_eq_det]
  fun_prop

/-! ### Special cases, products and reindexing -/

/-- When the predicate `p` holds for all indices, the principal minor equals the determinant. -/
theorem principalMinor_of_forall (hp : ∀ i : n, p i) : principalMinor x p = x.det := by
  simp [principalMinor_eq_det, hp]

/-- When the predicate `p` holds for no indices, the principal minor equals 1. -/
theorem DiscreteSeries.principalMinor_of_forall_not (hp : ∀ i : n, ¬p i) :
    principalMinor x p = 1 := by
  simp [principalMinor_eq_det, hp]

/-- Every principal minor of the identity matrix is `1`. -/
@[simp]
theorem principalMinor_one : principalMinor 1 p = 1 := by simp

/-- The principal minor on `p` of a diagonal matrix is the product of its diagonal entries at the
indices satisfying `p`, since the `p × p` submatrix is diagonal with those entries. -/
@[simp]
theorem principalMinor_diagonal (d : n → ℂ) :
    principalMinor (diagonal d) p = ∏ i : n, if p i then d i else 1 := by
  simp [principalMinor_eq_det, ← diagonal_one, diagonal_sub, diagonal_mul_diagonal,
    ite_mul, sub_ite]

/-- A principal minor of the transpose equals the same principal minor of the matrix. -/
@[simp]
theorem principalMinor_transpose : principalMinor xᵀ p = principalMinor x p := det_transpose _

/-- A principal minor of the conjugate transpose is the complex conjugate of the same principal
minor of the matrix. -/
@[simp]
theorem principalMinor_conjTranspose : principalMinor xᴴ p = conj (principalMinor x p) :=
  det_conjTranspose _

/-- Suppose `x i j * b j k` has a zero factor whenever `i`, `k` satisfy `p` and `j` does not. This
holds, for instance, when `x i j = 0` whenever `i` satisfies `p` and `j` does not. It also holds
when `b j k = 0` whenever `j` does not satisfy `p` and `k` does. Then the principal minor on `p` of
`x * b` is the product of those of `x` and `b`. -/
theorem principalMinor_mul (h_zero : ∀ i j k : n, p i → ¬p j → p k → x i j = 0 ∨ b j k = 0) :
    principalMinor (x * b) p = principalMinor x p * principalMinor b p := by
  -- the block of `x * b` on `p` is the product of the blocks plus a cross term, zero by `h_zero`
  have h_cross : x.toBlock p (¬p ·) * b.toBlock (¬p ·) p = 0 := by
    aesop (add simp [Matrix.mul_apply, Matrix.ext_iff.symm]) (add simp sum_eq_zero)
  simp [principalMinor, toBlock_mul_eq_add p p, ← det_mul, h_cross]

/-- Principal minors are invariant under reindexing both rows and columns by an equivalence
`e`. -/
theorem principalMinor_submatrix (e : m ≃ n) :
    principalMinor (x.submatrix e e) (fun i : m ↦ p (e i)) = principalMinor x p :=
  det_submatrix_equiv_self e.subtypeEquivOfSubtype (x.toBlock p p)

/-- A principal minor of the block diagonal matrix with blocks `u τ` is the product over `τ` of the
principal minors of `u τ` on the indices `i` for which `(τ, i)` satisfies `p`. -/
@[simp]
theorem principalMinor_blockDiagonal (u : m → Matrix n n ℂ) (p : m × n → Prop) [DecidablePred p] :
    principalMinor ((blockDiagonal u).submatrix Prod.swap Prod.swap) p =
      ∏ τ : m, principalMinor (u τ) fun i : n ↦ p (τ, i) := by
  let e : (Σ _ : m, n) ≃ m × n := Equiv.sigmaEquivProd m n
  have h_block : ((blockDiagonal u).submatrix Prod.swap Prod.swap).submatrix e e =
      blockDiagonal' u := by
    rw [← blockDiagonal'_submatrix_eq_blockDiagonal]
    rfl
  rw [← principalMinor_submatrix e, h_block]
  exact principalMinor_blockDiagonal' u (fun i ↦ p (e i))

/-! ### Indefinite unitary groups, and the bound for the determinant -/

/-- Multiplying on the left or right by a diagonal matrix `diagonal d` multiplies every principal
minor on `p` by the principal minor of `diagonal d`. -/
private lemma principalMinor_diagonal_mul_and_mul_diagonal (d : n → ℂ) (y : Matrix n n ℂ) :
    principalMinor (diagonal d * y) p = principalMinor (diagonal d) p * principalMinor y p ∧
      principalMinor (y * diagonal d) p = principalMinor y p * principalMinor (diagonal d) p := by
  have h_off {i j : n} (hi : p i) (hj : ¬p j) : diagonal d i j = 0 ∧ diagonal d j i = 0 := by
    aesop (add simp [diagonal_apply])
  exact ⟨principalMinor_mul fun _ _ _ hi hj _ ↦ .inl (h_off hi hj).1,
    principalMinor_mul fun _ _ _ _ hj hk ↦ .inr (h_off hk hj).2⟩

/-- For `g` in `USign ε = U (signMatrix ε)`, the unitary group of the diagonal matrix of signs
`ε i = ±1`, each principal minor of the inverse of `g` is the complex conjugate of the same
principal minor of `g`. -/
theorem U.principalMinor_coe_inv : principalMinor ↑g⁻¹ p = conj (principalMinor g p) := by
  -- `g⁻¹ = J gᴴ J` with `J` diagonal, so the minor is multiplicative, and `J * J = 1`.
  set J : Matrix n n ℂ := signMatrix ε
  have h_mul (y : Matrix n n ℂ) :
      principalMinor (J * y) p = principalMinor J p * principalMinor y p ∧
        principalMinor (y * J) p = principalMinor y p * principalMinor J p :=
    principalMinor_diagonal_mul_and_mul_diagonal (fun i ↦ (ε i : ℂ)) y
  have h_sq : principalMinor J p * principalMinor J p = 1 := by
    rw [← (h_mul _).1, signMatrix_mul_self, principalMinor_one]
  rw [coe_inv (signMatrix_mul_self _), (h_mul _).2, (h_mul _).1, principalMinor_conjTranspose]
  linear_combination conj (principalMinor g p) * h_sq

/-- For `g` in `USign ε = U (signMatrix ε)`, the unitary group of the diagonal matrix of signs
`ε i = ±1`, the principal minor on the complement of `p` is `det g` times the conjugate of the
principal minor on `p`. -/
theorem U.principalMinor_compl :
    principalMinor g (fun i : n ↦ ¬p i) = g.val.val.det * conj (principalMinor g p) := by
  -- Jacobi's identity for `g⁻¹`, whose minor on `p` is the conjugate of that of `g`.
  have h_inv : principalMinor (g.val.val : Matrix n n ℂ)⁻¹ p = conj (principalMinor g p) := by
    rw [← coe_units_inv, ← InvMemClass.coe_inv, principalMinor_coe_inv]
  rw [← h_inv, jacobi_complementary_minor g.val.det_ne_zero, mul_div_cancel₀ _ g.val.det_ne_zero]

end New

end PrincipalMinors

namespace New

/-!
## Hermitian involutions and coordinates on skew-hermitian matrices

* `New.skewOfReal`, `New.skewCoords`: real coordinates on skew-hermitian matrices. The `n²`
  coordinates are held in a real `n × n` matrix.
-/

section HermitianInvolution

open Matrix Complex

variable {n : Type*} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ) (ε : n → ℤˣ)

/-- The complex matrix J is a hermitian involution: J* = J and J² = 1. -/
class IsHermitianInvolution where
  /-- The matrix `J` is hermitian. -/
  isHermitian : J.IsHermitian
  /-- The matrix `J` is an involution: `J² = 1`. -/
  mul_self : J * J = 1

instance : IsHermitianInvolution (signMatrix ε) where
  isHermitian := by simp [signMatrix, IsHermitian]
  mul_self := signMatrix_mul_self ε

instance : IsHermitianInvolution (n := n) 1 where
  isHermitian := by simp
  mul_self := by simp

/-- A hermitian involution has nonzero determinant. -/
theorem IsHermitianInvolution.det_ne_zero [IsHermitianInvolution J] : J.det ≠ 0 :=
  det_ne_zero_of_left_inverse mul_self

/-- The skew-hermitian matrix `x` with real coordinates `y`: its entries are `I * y a a` on the
diagonal and `((1 + I) * y a b - (1 - I) * y b a) / √2` off it. The factor `√2` makes
`(y a b, y b a)` an orthogonal change of `(Re x a b, Im x a b)`, so Lebesgue measure in `y` is
Lebesgue measure in `Im x a a` and `Re x a b`, `Im x a b` for one of each pair `(a, b)`, `(b, a)`,
`a ≠ b`. -/
noncomputable def skewOfReal : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℂ where
  toFun y := of fun a b ↦ ((1 + I) * y a b - (1 - I) * y b a) / if a = b then 2 else √2
  map_add' := by
    simp [funext_iff]
    grind
  map_smul' := by
    simp [funext_iff]
    grind

/-- The real coordinates of a complex matrix `x`: the entries `Re x a b + Im x a b`, divided by `√2`
off the diagonal. It is a left inverse of `New.skewOfReal`, and a two-sided one on skew-hermitian
`x`. -/
noncomputable def skewCoords : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℝ where
  toFun x := of fun a b ↦ ((x a b).re + (x a b).im) / if a = b then 1 else √2
  map_add' := by
    simp [funext_iff]
    grind
  map_smul' := by
    simp [funext_iff]
    grind

end HermitianInvolution

/-!
## Norms and determinants in the unitary group of a hermitian involution

* `New.U.norm_det`: the determinant of `g` in `New.U J` has absolute value `1`.
-/

section UnitaryNorm

open Matrix CStarRing Norms.L2Operator IsHermitianInvolution

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The L² operator norm of diag(x, b) is the larger of the norms of x and b. -/
@[simp]
theorem norm_fromBlocks_zero_zero {m : Type*} [Fintype m] [DecidableEq m]
    (x : Matrix n n ℂ) (b : Matrix m m ℂ) :
    ‖fromBlocks x 0 0 b‖ = ‖x‖ ⊔ ‖b‖ := by
  -- `(x, b) ↦ fromBlocks x 0 0 b` is an injective star homomorphism of C⋆-algebras, so an isometry
  let φ : Matrix n n ℂ × Matrix m m ℂ →⋆ₙₐ[ℂ] Matrix (n ⊕ m) (n ⊕ m) ℂ :=
    { toFun p := fromBlocks p.1 0 0 p.2
      map_smul' := by simp [fromBlocks_smul]
      map_zero' := fromBlocks_zero
      map_add' := by simp [fromBlocks_add]
      map_mul' := by simp [fromBlocks_multiply]
      map_star' := by simp [star_eq_conjTranspose, fromBlocks_conjTranspose] }
  exact NonUnitalStarAlgHom.norm_map φ (fun p q h ↦ by simpa [φ, Prod.ext_iff] using h) (x, b)

variable {J : Matrix n n ℂ}
  [IsHermitianInvolution (n := n) J] (g : U J)

/-- A hermitian involution is a unit. -/
theorem IsHermitianInvolution.isUnit : IsUnit J := .of_mul_eq_one _ mul_self

/-- A hermitian involution is a unitary matrix. -/
theorem IsHermitianInvolution.mem_unitary : J ∈ unitary (Matrix n n ℂ) := by
  simp [Unitary.mem_iff, isHermitian.star_eq, mul_self]

/-- For a hermitian involution `J`, the determinant of an element of `U J`, the group of `g` with
`gᴴ * J * g = J`, has absolute value `1`. -/
@[simp]
theorem U.norm_det : ‖g.val.val.det‖ = 1 :=
  -- `U.det` is the determinant as a homomorphism into the complex numbers of absolute value `1`
  norm_coe_unitary (U.det (det_ne_zero J).isUnit g)

/-- For a hermitian involution `J` and `g` in `U J`, the group of `g` with `gᴴ * J * g = J`, the
inverse of `g` has the operator norm of `g`. -/
theorem U.norm_inv : ‖g⁻¹.val.val‖ = ‖g.val.val‖ :=
  Matrix.norm_val_inv_of_mem_unitaryGroupOf IsHermitianInvolution.mem_unitary g.property

/-- For a hermitian involution `J` in positive dimension, every element of `U J`, the group of `g`
with `gᴴ * J * g = J`, has operator norm at least `1`. -/
theorem U.one_le_norm [Nonempty n] : 1 ≤ ‖g.val.val‖ :=
  Matrix.one_le_norm_val_of_mem_unitaryGroupOf IsHermitianInvolution.mem_unitary g.property

end UnitaryNorm

end New
