module

import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Lib.General.LinearAlgebra.MatrixPolynomials
public import Lib.GLn.SchurModule.SchurMatrix
import TauCeti.LinearAlgebra.Matrix.Determinant.Block.FixedColumns

/-!
# Products of determinants and first-column coordinates under substitution

This file studies polynomials in the entries of variable matrices `x_τ`, one for each `τ : Φ`, with
rows indexed by `N` and columns by `L`. It studies how these polynomials transform under the
two-sided linear substitutions `New.Rows.twoSidedSubst`, `x_τ ↦ c_τᵀ x_τ g_τᵀ`. It treats products
of determinants of constant matrices stacked over `x_τ`. It also treats the coordinates of a
polynomial in its first `p` columns, where `p` is a number of columns.

## Main definitions and results

* `New.Rows.stackedDetProd`, `New.Rows.twoSidedSubst_stackedDetProd`: a product of determinants of
  constant matrices stacked over `x_τ` (`New.Rows.stackedDet`). The substitution sends the product
  for the matrices `M τ k * (g τ)ᵀ` to a scalar multiple of the product for the matrices `M τ k`.
* `New.Rows.firstColsCoord`, `New.Rows.twoSidedSubst_firstColsCoord`: the coordinates of a
  polynomial in its first `p` columns; if the substitution with column matrices
  `fromBlocks 1 0 0 (g τ)` (fixing the first `p` columns) sends `F'` to a multiple of `F`, the
  coordinates of `F'` and `F` are related by the Schur matrix (`New.schur`).

Notions from other files:
* `New.nablaBasis`, `New.schur`: products of minors indexed by families of standard fillings
  (`New.WeylIndexFamily`), and the matrix of a substitution of rows in these polynomials.
-/

@[expose] public section

noncomputable section

section StackedDeterminants

open Matrix MvPolynomial Finset Fintype

variable {Φ a L N : Type} [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N] [Fintype L]
  [DecidableEq L]

omit [Fintype N] [DecidableEq N] in
/-- Let `Z` be a matrix over a field with rows indexed by `L` and columns by `N`, and let `e`
identify `L` with `a ⊕ N`. There are a matrix `Y` and a constant `γ` such that for all `X` the
determinant of the square matrix `(X | Z)`, with columns ordered by `e`, is `γ * det (Y X)ᵀ`. -/
lemma New.exists_det_fromCols_eq_mul_det {K : Type*} [Field K]
    (e : L ≃ a ⊕ N) (Z : Matrix L N K) :
    ∃ (Y : Matrix a L K) (γ : K), ∀ X : Matrix L a K,
      ((fromCols X Z).submatrix id e).det = γ * (Y * X)ᵀ.det := by
  obtain ⟨γ, Y, hY⟩ := Matrix.exists_det_fromCols_submatrix_eq_mul_det e Z
  exact ⟨Y, γ, fun X ↦ by rw [det_transpose, hY]⟩

namespace New.Rows

/-- The substitution `x_τ ↦ c_τᵀ x_τ g_τᵀ` on polynomials, with coefficients in a commutative
semiring `A`, in the entries of `N × L` matrices `x_τ`. -/
abbrev twoSidedSubst {A : Type*} [CommSemiring A] (c : Φ → Matrix N N A) (g : Φ → Matrix L L A) :
    MvPolynomial (Φ × N × L) A →ₐ[A] MvPolynomial (Φ × N × L) A :=
  aeval (R := A) fun ((τ, a, b) : Φ × N × L) ↦
    ∑ i : N, ∑ j : L, (c τ i a * g τ b j) • X (R := A) (τ, i, j)

/-- Rewrites a polynomial in matrix entries `x_{τ,i,j}` over a commutative ring `A` as a polynomial
in the first `p` columns, with coefficients polynomials in the entries of the columns indexed by
`L`. -/
def inFirstCols {A : Type} [CommRing A] {p : ℕ} :
    MvPolynomial (Φ × N × (Fin p ⊕ L)) A →ₐ[A]
      MatrixPoly ((_ : Φ) × N) (MvPolynomial (Φ × N × L) A) :=
  aeval (R := A) fun ((τ, a, b) : Φ × N × (Fin p ⊕ L)) ↦
    Sum.elim (fun i : Fin p ↦ X ⟨⟨τ, a⟩, i.val⟩) (fun l : L ↦ C (X (τ, a, l))) b

omit [DecidableEq L] in
/-- Under `twoSidedSubst c g`, the stacked matrix `(B * (g τ)ᵀ; x_τ)` (columns ordered by `e`)
factors as `diag(1, c τ)ᵀ * A * ((g τ).submatrix e e)ᵀ`, where `A` is the stacked matrix `(B; x_τ)`
with columns ordered by `e`. -/
private lemma twoSidedSubst_stackedDet_eq_det_mul (e : a ⊕ N ≃ L) (c : Φ → Matrix N N ℂ)
    (g : Φ → Matrix L L ℂ) (τ : Φ) (B : Matrix a L ℂ) :
    let A : Matrix (a ⊕ N) (a ⊕ N) (MvPolynomial (Φ × N × L) ℂ) :=
      ((B.map C).fromRows (of fun i j ↦ X (τ, i, j))).submatrix id e
    twoSidedSubst c g (stackedDet τ (B * (g τ)ᵀ) e) =
      (C.mapMatrix (fromBlocks 1 0 0 (c τ))ᵀ * (A * C.mapMatrix ((g τ).submatrix e e)ᵀ)).det := by
  intro A
  rw [stackedDet, AlgHom.map_det]
  congr 1
  ext (i | i) j : 2
  · simp [A, Matrix.mul_apply, Matrix.one_apply, ← e.sum_comp]
  · simp [A, Matrix.mul_apply, mul_sum, mul_add, mul_assoc, mul_comm (X _), ← e.sum_comp, ← C_mul']

/-- Substituting `x_τ ↦ c_τᵀ x_τ g_τᵀ` in a single stacked determinant `det (B * g_τᵀ; x_τ)`
multiplies `det (B; x_τ)` by `det c_τ * det g_τ`. -/
private lemma twoSidedSubst_stackedDet (e : a ⊕ N ≃ L) (c : Φ → Matrix N N ℂ)
    (g : Φ → Matrix L L ℂ) (τ : Φ) (B : Matrix a L ℂ) :
    twoSidedSubst c g (stackedDet τ (B * (g τ)ᵀ) e) =
      ((c τ).det * (g τ).det) • stackedDet τ B e := by
  -- If `A` is the matrix on the right, the matrix on the left is `diag(1, c)ᵀ · A · gᵀ`.
  simp only [twoSidedSubst_stackedDet_eq_det_mul, det_mul, ← RingHom.map_det]
  simpa [stackedDet, ← C_mul', mul_assoc] using .inl (mul_comm _ _)

section StackedDetProd

variable (e : a ⊕ N ≃ L) [Fintype Φ] {ι : Φ → Type} [∀ τ : Φ, Fintype (ι τ)]
  (M : (τ : Φ) → ι τ → Matrix a L ℂ)

/-- The product over `τ` and `k` of the determinants of `M τ k` stacked over the variable matrix
`x_τ` (`New.Rows.stackedDet`), columns ordered by `e`. -/
def stackedDetProd : MvPolynomial (Φ × N × L) ℂ :=
  ∏ τ : Φ, ∏ k : ι τ, stackedDet τ (M τ k) e

/-- Write `det (A; x_τ)` for the determinant of a constant matrix `A` stacked over the variable
matrix `x_τ`; `stackedDetProd` is a product of these. Substituting `x_τ ↦ c_τᵀ x_τ g_τᵀ` in the
product of the `det (M τ k * g_τᵀ; x_τ)` gives the product of the `det (M τ k; x_τ)`, each factor
at `τ` multiplied by `det c_τ * det g_τ`. -/
lemma twoSidedSubst_stackedDetProd (c : Φ → Matrix N N ℂ) (g : Φ → Matrix L L ℂ) :
    twoSidedSubst c g (stackedDetProd e fun (τ : Φ) (k : ι τ) ↦ M τ k * (g τ)ᵀ) =
      (∏ τ : Φ, ((c τ).det * (g τ).det) ^ Fintype.card (ι τ)) • stackedDetProd e M := by
  simp only [stackedDetProd, map_prod, twoSidedSubst_stackedDet, prod_smul, prod_const, card_univ]

end StackedDetProd

/-- The coordinate `l` of `F` in the first `p` columns: regard `F` as a polynomial in these
columns (`New.Rows.inFirstCols`), pair it with the basis polynomial `l` of weight `κ` (a product of
minors, `nablaBasis`) by the form `⟨P, Q⟩ = P(∂) Q (0)` (`fockPairing`) and divide by the hook
number. This is the integer `⟨f, f⟩` for the product `f` of the leading principal minors with
exponents `κ`, at the ranks `rankAt (fun _ ↦ N) τ = card N`. The result is a polynomial in the
entries of the columns `L`. If `F` is the polynomial (`toPoly`) of a vector `ζ (z)` of the Weyl
module of weight `κ`, with `z` the columns `L`, these are the coordinates of `ζ (z)`. -/
def firstColsCoord {p : ℕ} [Fintype Φ] (κ : Φ → ℕ → ℕ) (F : MvPolynomial (Φ × N × (Fin p ⊕ L)) ℂ)
    (l : WeylIndexFamily (fun _ : Φ ↦ N) κ) : MvPolynomial (Φ × N × L) ℂ :=
  (hookNumber κ (rankAt fun _ : Φ ↦ N) : ℂ)⁻¹ •
    fockPairing (MvPolynomial (Φ × N × L) ℂ) (inFirstCols F)
      (nablaBasis (MvPolynomial (Φ × N × L) ℂ) (fun _ : Φ ↦ N) κ l)

omit [DecidableEq L] [DecidableEq N] in
/-- Under `inFirstCols`, the substitution `(c, diag(1, g))` splits into `twoSidedSubst c g` on
coefficients followed by `rowSubst cᵀ` on the first `p` columns. -/
private lemma inFirstCols_comp_twoSidedSubst_fromBlocks {p : ℕ} (c : Φ → Matrix N N ℂ)
    (g : Φ → Matrix L L ℂ) :
    (inFirstCols (p := p)).comp (twoSidedSubst c fun τ : Φ ↦ fromBlocks 1 0 0 (g τ)) =
      ((rowSubst fun τ : Φ ↦ ((c τ).map C)ᵀ).restrictScalars ℂ).comp
        ((mapAlgHom (twoSidedSubst c g)).comp inFirstCols) := by
  classical
  exact algHom_ext <| by simp [inFirstCols, rowSubst, ← C_mul', Matrix.one_apply]

omit [DecidableEq L] [DecidableEq N] in
/-- Under `inFirstCols`, the substitution `(c, diag(1, g))` splits into `twoSidedSubst c g` on the
coefficients and `rowSubst cᵀ` on the first `p` columns; taking the Fock pairing with `nablaBasis`
passes to the adjoint `rowSubst c`, yielding the `l`-th Schur combination of `twoSidedSubst c g`
applied to the basis pairings of `F'`. -/
private lemma fockPairing_inFirstCols_twoSidedSubst {p : ℕ} [Fintype Φ]
    (c : Φ → Matrix N N ℂ) (g : Φ → Matrix L L ℂ) [DecidableEq Φ]
    (F' : MvPolynomial (Φ × N × (Fin p ⊕ L)) ℂ) (κ : Φ → ℕ → ℕ)
    (l : WeylIndexFamily (fun _ : Φ ↦ N) κ) :
    fockPairing (MvPolynomial (Φ × N × L) ℂ)
        (inFirstCols (twoSidedSubst c (fun τ : Φ ↦ fromBlocks 1 0 0 (g τ)) F'))
        (nablaBasis (MvPolynomial (Φ × N × L) ℂ) (fun _ : Φ ↦ N) κ l) =
      ∑ l' : WeylIndexFamily (fun _ : Φ ↦ N) κ, schur κ c l l' • twoSidedSubst c g
        (fockPairing (MvPolynomial (Φ × N × L) ℂ) (inFirstCols F')
          (nablaBasis (MvPolynomial (Φ × N × L) ℂ) (fun _ : Φ ↦ N) κ l')) := by
  classical
  let R : Type := MvPolynomial (Φ × N × L) ℂ
  let φ : R →+* R := twoSidedSubst c g
  have h_split : (inFirstCols (p := p)).comp (twoSidedSubst c fun τ ↦ fromBlocks 1 0 0 (g τ)) =
      ((rowSubst fun τ ↦ ((c τ).map C)ᵀ).restrictScalars ℂ).comp
        ((mapAlgHom (twoSidedSubst c g)).comp inFirstCols) :=
    inFirstCols_comp_twoSidedSubst_fromBlocks c g
  let v : WeylIndexFamily (fun _ : Φ ↦ N) κ → MatrixPoly ((_ : Φ) × N) R := nablaBasis R _ κ
  -- `φ` passes through the pairing with a basis vector, since it fixes that vector.
  have h_pass (l' : WeylIndexFamily (fun _ : Φ ↦ N) κ) (G : MatrixPoly ((_ : Φ) × N) R) :
      twoSidedSubst c g (fockPairing R G (v l')) = fockPairing R (map φ G) (v l') := by
    simpa [φ, v] using map_fockPairing φ G (v l')
  have h_schur : rowSubst (fun τ ↦ (c τ).map C) (v l) = ∑ l', (C (schur κ c l l') : R) • v l' := by
    simp [R, v, ← sum_schur_smul_nablaBasis, schur_map]
  change fockPairing R (inFirstCols (twoSidedSubst c (fun τ ↦ fromBlocks 1 0 0 (g τ)) F')) (v l) =
    ∑ l', schur κ c l l' • twoSidedSubst c g (fockPairing R (inFirstCols F') (v l'))
  rw [← inFirstCols.comp_apply, h_split]
  simp [φ, fockPairing_rowSubst, h_schur, h_pass, C_mul']

omit [DecidableEq L] in
omit [DecidableEq N] in
/-- Let `F`, `F'` be polynomials in the entries of matrices `x_τ` with columns `Fin p ⊕ L`, and
suppose that the substitution `x_τ ↦ c_τᵀ x_τ diag(1, g_τ)ᵀ` (`twoSidedSubst`) sends `F'` to
`s • F`. Let `b_l` be the products of minors of weight `κ` in the first `p` columns (`nablaBasis`),
indexed by families `l` of standard fillings. The coordinate `firstColsCoord κ F l` is the Fock
pairing of `F` with `b_l` in these columns, divided by the hook number; it is a polynomial in the
entries `z_τ` of the columns `L`. The Schur matrix is given by
`b_l (c y) = ∑ l', schur κ c l l' * b_l' (y)`. Then the combination of the coordinates of `F'` by
its row `l` goes to `s` times the coordinate `l` of `F` under `z_τ ↦ c_τᵀ z_τ g_τᵀ`. -/
lemma twoSidedSubst_firstColsCoord {p : ℕ} [Fintype Φ] (c : Φ → Matrix N N ℂ)
    (g : Φ → Matrix L L ℂ) [DecidableEq Φ] {F F' : MvPolynomial (Φ × N × (Fin p ⊕ L)) ℂ}
    {s : ℂ} (h_subst : twoSidedSubst c (fun τ : Φ ↦ fromBlocks 1 0 0 (g τ)) F' = s • F)
    (κ : Φ → ℕ → ℕ) (l : WeylIndexFamily (fun _ : Φ ↦ N) κ) :
    twoSidedSubst c g
        (∑ l' : WeylIndexFamily (fun _ : Φ ↦ N) κ, schur κ c l l' • firstColsCoord κ F' l') =
      s • firstColsCoord κ F l := by
  have h_smul : s • firstColsCoord κ F l = firstColsCoord κ (s • F) l := by
    simp [firstColsCoord, smul_comm s]
  rw [h_smul, ← h_subst, firstColsCoord, fockPairing_inFirstCols_twoSidedSubst]
  simp only [firstColsCoord, map_sum, map_smul, smul_sum, smul_comm (schur ..)]

end New.Rows

end StackedDeterminants

end
