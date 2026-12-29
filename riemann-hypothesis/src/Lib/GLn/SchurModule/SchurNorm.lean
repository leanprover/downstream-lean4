module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Finset.Slice
public import Mathlib.Analysis.Matrix.Order -- shake: keep (opened namespace `MatrixOrder`)
public import Lib.GLn.SchurModule.SchurOrthogonality
public import Lib.GLn.SchurModule.GramMatrix
import Lib.Base
import Lib.GLn.SchurModule.WeylKernel

/-!
# Norm bound for Schur matrices and basic facts on the weight representations

Let `S(z) = New.schur κ z` be the Schur matrix of rectangular complex matrices `z τ` of size
`n' τ × n τ`, assuming `New.FitsRanks n n' κ`. Let `G` and `G'` be the integral Gram matrices
`New.weylGram` for `n` and for `n'`. The file gives a formula for `S(w)ᴴ G' S(z)` and bounds the
norm of `S(z)` for these forms. It then proves base change, integrality and invariance of the Gram
pairing for the matrices `New.weylRep` and the action `New.Space.weightRep` of the rational unitary
group of `New.stdSpace`.

## Main definitions and results

* `New.GL.schur_conjTranspose_weylGram_schur`: `S(w)ᴴ G' S(z) = ∏ det(wᴴ z) ^ d · G S(wᴴ z)`, with
  `d = New.schurDetExp n n' κ` the number of columns of height `#(n τ)` if `#(n τ) < #(n' τ)`, and
  `0` otherwise.
* `New.weylNormSq_schur_le`: there are numbers `ρ τ i ≥ 0` (in the proof, the squares of the sorted
  singular values). Their sum over `i < #(n τ)` is at most the sum of the squared absolute values of
  the entries of `z τ`. The Schur matrix multiplies the squared norm by at most the product of the
  `ρ τ i`, to the powers given by the weight `New.diagramWeight`.
* `New.stdSpace_weightRep_apply`, `New.map_weightRep`: γ acts by `New.weylRep` at the matrices
  Φ_τ(γ̄), also after a ring map σ out of ℂ. Here Φ_τ is the embedding that the CM type chooses at
  τ.
* `New.gramForm_conjWeylRep`, `New.gramForm_map_weightRep`: the Gram pairing `New.gramForm` is
  invariant under the compact unitary groups, and under rational γ after any ring endomorphism σ of
  ℂ.

Notions from other files:
* `New.schur`: The Schur matrix S_κ(z) of matrices z_τ of size n'_τ×n_τ. Row i holds chosen
  coordinates of b'_i(zy) in the family b_j(y)·∏_τ det(y_τ)^{d_τ}. Here b'_i and b_j are the
  standard basis polynomials in the rows n' and n, and d is given by `New.schurDetExp`.
* `New.conjWeylRep`: The action of ∏_τ U(s) on coordinate vectors of weight κ by `New.weylRep` at
  the complex conjugate matrices; `New.Space.weightRep` is its restriction to rational points.

## Relation to the literature

Known result: The contravariant form on Weyl's lattice, the Fischer product, and irreducibility
under U(n). This file treats only the contravariant form: its adjoint formula, its invariance under
U(n), and a bound of operator norms by singular values. Source: Jantzen, Representations of
Algebraic Groups, 2nd ed. 2003; Goodman, Wallach, Symmetry, Representations, and Invariants, 2009,
ch. 5; Howe, Perspectives on invariant theory, 1995.
-/

@[expose] public section

/-!
## Adjoint formula for Schur matrices and the norm bound

The Hermitian forms are `New.weylNormSq` (`ξ ↦ re (ξ* G ξ)`), and `z τ` has size `n' τ × n τ`.
`New.FitsRanks n n' κ` is assumed: `#(n τ) ≤ #(n' τ)`, and `κ τ` has no column of height strictly
between the two.
-/

namespace New

open Finset Matrix ComplexOrder MatrixOrder «GL» Complex

variable {Φ : Type} {n n' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}
  [Fintype Φ] [∀ τ : Φ, DecidableEq (n τ)]
  [DecidableEq Φ] [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)]

/-- The adjoint formula: let `w`, `z` be families of complex `n' τ × n τ` matrices, and assume
`FitsRanks n n' κ`: at each `τ`, `#(n τ) ≤ #(n' τ)` and `κ τ h = 0` for `#(n τ) < h < #(n' τ)`. Let
`G` and `G'` be the integer Gram matrices `weylGram` for `n` and `n'`, taken in `ℂ`, and let
`S = schur κ` be the Schur matrix map between the Weyl coordinate spaces for `n` and `n'`. Then
`S(w)ᴴ G' S(z) = (∏ τ, det ((w τ)ᴴ z τ) ^ d τ) • G S(wᴴ z)`, where `d τ = schurDetExp n n' κ τ` is
`κ τ (#(n τ))` if `#(n τ) < #(n' τ)` and `0` otherwise. -/
lemma GL.schur_conjTranspose_weylGram_schur (hF : FitsRanks n n' κ)
    (w z : ∀ τ : Φ, Matrix (n' τ) (n τ) ℂ) :
    (schur κ w)ᴴ * ((weylGram n' κ).map (Int.cast : ℤ → ℂ) * schur κ z) =
      (∏ τ : Φ, ((w τ)ᴴ * z τ).det ^ schurDetExp n n' κ τ) •
        (weylGramOver * schur κ fun τ : Φ ↦ (w τ)ᴴ * z τ) := by
  -- Apply both sides to a vector `ξ`. By `vecMul_schur_eq_iff` and `toPoly_schur` the claim becomes
  -- an identity of polynomials: substituting `zᵀ` and then the conjugate `w'` of `w` is
  -- substituting `zᵀ * w'`, which multiplies `D` by the product of determinants.
  refine ext_iff_mulVec.mpr fun ξ ↦ ?_
  let w' (τ : Φ) : Matrix (n' τ) (n τ) ℂ := (w τ).map (starRingEnd ℂ)
  let D : MatrixPoly ((τ : Φ) × n τ) ℂ := detPow ℂ n (schurDetExp n n' κ)
  have h_sub : rowSubst w' (rowSubst (fun τ ↦ (z τ)ᵀ) (toPoly n κ ξ * D)) =
      (∏ τ, ((w' τ)ᵀ * z τ).det ^ schurDetExp n n' κ τ) •
        (rowSubst (fun τ ↦ (z τ)ᵀ * w' τ) (toPoly n κ ξ) * D) := by
    have h_det (τ : Φ) : ((z τ)ᵀ * w' τ).det = ((w' τ)ᵀ * z τ).det := by
      rw [← det_transpose, transpose_mul, transpose_transpose]
    simp [D, rowSubst_rowSubst, h_det]
  -- Rewritten by `vecMul_schur_eq_iff` and `nablaCombination_weylGramOver_mulVec`, the two sides
  -- applied to `ξ` are the two sides of `h_sub` (with `rowSubst` of the product split).
  simpa [conjTranspose, hF, transpose_map, -transpose_map_starRingEnd, vecMul_schur_eq_iff,
    nablaCombination_weylGramOver_mulVec, ← mulVec_mulVec, mulVec_transpose, smul_mulVec] using
    h_sub

/-- Sorting: for numbers `d a ≥ 0`, `a ∈ S`, there is a sequence `ρ 0, ρ 1, …` whose first `#S`
terms sum to `∑ a ∈ S, d a`. Also, the product of `d` over any `A ⊆ S` is at most the product of the
first `#A` terms. -/
lemma exists_enum_prod_le {ι : Type*} (d : ι → NNReal) (S : Finset ι) :
    ∃ ρ : ℕ → NNReal,
      ∑ i ∈ range #S, ρ i = ∑ a ∈ S, d a ∧ ∀ A ⊆ S, ∏ a ∈ A, d a ≤ ∏ i ∈ range #A, ρ i := by
  classical
  induction S using induction_on_max_value d with
    | empty => simp
    | insert a S ha h_max ih =>
      obtain ⟨ρ, h_sum, h_prod⟩ := ih
      -- Put the largest value `d a` in front of the list for `S`.
      let ρ' : ℕ → NNReal
        | 0 => d a
        | i + 1 => ρ i
      refine ⟨ρ', by simp [ρ', sum_range_succ', add_comm, h_sum, ha], fun A h_A_subset ↦ ?_⟩
      obtain rfl | ⟨c, hc⟩ : A = ∅ ∨ A.Nonempty := A.eq_empty_or_nonempty
      · simp
      -- Remove from `A` one element `b` (namely `a`, if present) so that the rest lies in `S`.
      obtain ⟨b, hb, h_sub, h_le⟩ : ∃ b ∈ A, A.erase b ⊆ S ∧ d b ≤ d a := by
        by_cases haA : a ∈ A
        · exact ⟨a, haA, fun x hx ↦ (mem_insert.mp (h_A_subset (mem_of_mem_erase hx))).resolve_left
            (ne_of_mem_erase hx), le_rfl⟩
        · exact ⟨c, hc, fun x hx ↦ (mem_insert.mp (h_A_subset (mem_of_mem_erase hx))).resolve_left
            fun hxa ↦ haA (hxa ▸ mem_of_mem_erase hx),
            h_max c ((mem_insert.mp (h_A_subset hc)).resolve_left fun hca ↦ haA (hca ▸ hc))⟩
      rw [← prod_erase_mul A d hb, ← card_erase_add_one hb, prod_range_succ']
      exact mul_le_mul' (h_prod _ h_sub) h_le

/-- Product of the diagonal entries `d τ a` along the rows selected by a column filling `T`. -/
private noncomputable abbrev fillingDiagonalEntry (d : ∀ τ : Φ, n τ → NNReal)
    (T : ColumnFilling n κ) : NNReal :=
  ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h), ∏ s : Fin h, d τ (fillingRows T τ h j s)

/-- The quadratic form `η* G S(D) η` for diagonal matrices `D τ` with entries `d τ a ≥ 0`
diagonalises in the filling basis `F = fillingMatrixOver ℂ n κ`: the Gram matrix factors as
`G = Fᴴ * F`, and in the filling basis `S(D)` acts diagonally with entries
`fillingDiagonalEntry d T`. -/
private lemma dotProduct_weylGram_schur_diagonal (d : ∀ τ : Φ, n τ → NNReal)
    (η : WeylIndexFamily n κ → ℂ) :
    star η ⬝ᵥ (weylGramOver * schur κ fun τ : Φ ↦ diagonal fun a : n τ ↦ (d τ a : ℂ)) *ᵥ η =
      ∑ T : ColumnFilling n κ,
        (fillingDiagonalEntry d T : ℂ) * (‖(fillingMatrixOver ℂ n κ *ᵥ η) T‖ : ℂ) ^ 2 := by
  let F : Matrix (ColumnFilling n κ) (WeylIndexFamily n κ) ℂ := fillingMatrixOver ℂ n κ
  have h_gram : (weylGramOver : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℂ) = Fᴴ * F := by
    simp [weylGramOver_eq_transpose_mul, F, conjTranspose, transpose_map, fillingMatrixOver,
      Function.comp_def]
  rw [h_gram, Matrix.mul_assoc, fillingMatrixOver_mul_schur, minorsMatrix_diagonal,
    ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, ← mulVec_mulVec, dotProduct]
  refine sum_congr rfl fun T _ ↦ ?_
  rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, conj_mul']
  simp only [fillingDiagonalEntry, NNReal.coe_prod, ofReal_prod, F]

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (n' τ)]
    [∀ τ : Φ, DecidableEq (n' τ)] in
/-- Product over all places `τ` and column heights `h < #(n τ)` of the leading `h`-fold
singular-value bound `(∏ i < h, ρ τ i) ^ κ τ h`, bounding the diagonal action on columns of height
below `#(n τ)` in the tensor model (`dotProduct_weylGram_schur_diagonal_le`). -/
noncomputable abbrev columnBoundProd (n : Φ → Type) [∀ τ : Φ, Fintype (n τ)]
    (κ : Φ → ℕ → ℕ) (ρ : Φ → ℕ → NNReal) : NNReal :=
  ∏ τ : Φ, ∏ h : Fin (rankAt n τ), (∏ i ∈ range h, ρ τ i) ^ κ τ h

/-- Let `d τ a ≥ 0`, and let `ρ τ 0 ⋯ ρ τ (h - 1)` bound every product of `h` of the `d τ a`. For
the diagonal matrices `D τ` with entries `d τ a`, the form `η* G S(D) η` is at most `η* G η` times
the product `columnBoundProd n κ ρ` of these bounds over the columns of the diagram of height
`h < #(n τ)`, each taken at its height. Here `G` is the Gram matrix, `S = schur κ`, and `κ τ h` is
the number of columns of height `h` at `τ`. -/
lemma dotProduct_weylGram_schur_diagonal_le (d : ∀ τ : Φ, n τ → NNReal) (ρ : Φ → ℕ → NNReal)
    (h_prod : ∀ (τ : Φ) (A : Finset (n τ)), ∏ a ∈ A, d τ a ≤ ∏ i ∈ range #A, ρ τ i)
    (η : WeylIndexFamily n κ → ℂ) :
    star η ⬝ᵥ (weylGramOver * schur κ fun τ : Φ ↦ diagonal fun a : n τ ↦ (d τ a : ℂ)) *ᵥ η ≤
      (columnBoundProd n κ ρ : NNReal) * weylNormSq η := by
  -- The form is restricted from tensors, where `D` acts diagonally in an orthonormal basis.
  have h_form :
      star η ⬝ᵥ (weylGramOver * schur κ fun τ : Φ ↦ diagonal fun a : n τ ↦ (d τ a : ℂ)) *ᵥ η =
        ∑ T : ColumnFilling n κ,
          (fillingDiagonalEntry d T : ℂ) * (‖(fillingMatrixOver ℂ n κ *ᵥ η) T‖ : ℂ) ^ 2 :=
    dotProduct_weylGram_schur_diagonal d η
  have h_norm : (weylNormSq η : ℂ) =
      ∑ T : ColumnFilling n κ, (‖(fillingMatrixOver ℂ n κ *ᵥ η) T‖ : ℂ) ^ 2 := by
    simpa [coe_weylNormSq, fillingDiagonalEntry] using
      dotProduct_weylGram_schur_diagonal (fun _ _ ↦ 1) η
  -- A column of height `h` has `h` distinct rows.
  have h_entry (T : ColumnFilling n κ) :
      fillingDiagonalEntry d T ≤ columnBoundProd n κ ρ := by
    simp only [fillingDiagonalEntry, columnBoundProd, ← Fin.prod_const]
    gcongr with τ _ h _ j
    simpa [prod_image (fillingRows_injective T τ h j).injOn,
      card_image_of_injective _ (fillingRows_injective T τ h j)] using
      h_prod τ (univ.image (fillingRows T τ h j))
  rw [h_form, h_norm, mul_sum]
  exact sum_le_sum fun T _ ↦
    mod_cast mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (h_entry T)) (sq_nonneg _)

/-- For a complex `m × k` matrix `M`, there exist nonnegative eigenvalues `d`, a unitary matrix
`U`, and a sequence `ρ : ℕ → NNReal` such that `U * diagonal d * Uᴴ = Mᴴ * M`, the sum of `ρ`
over `range #k` equals `∑ a, ∑ b, ‖M a b‖ ^ 2`, and `∏ a ∈ A, d a ≤ ∏ i < #A, ρ i` for every
`A : Finset k`. -/
private lemma exists_sorted_eigenvalues_conjTranspose_mul_self {m k : Type} [Fintype m]
    [Fintype k] [DecidableEq k] (M : Matrix m k ℂ) :
    ∃ (d : k → NNReal) (ρ : ℕ → NNReal) (U : unitaryGroup k ℂ),
      (U : Matrix k k ℂ) * (diagonal (fun a : k ↦ (d a : ℂ)) * star (U : Matrix k k ℂ)) =
        Mᴴ * M ∧
      (((range #(univ : Finset k)).sum ρ : NNReal) : ℝ) = ∑ a : m, ∑ b : k, ‖M a b‖ ^ 2 ∧
      ∀ A : Finset k, ∏ a ∈ A, d a ≤ ∏ i ∈ range #A, ρ i := by
  have h_herm : (Mᴴ * M).IsHermitian := M.isHermitian_conjTranspose_mul_self
  let d (a : k) : NNReal := ⟨h_herm.eigenvalues a, M.eigenvalues_conjTranspose_mul_self_nonneg a⟩
  have hd (a : k) : d a = h_herm.eigenvalues a := rfl
  obtain ⟨ρ, h_sum, h_prod⟩ := exists_enum_prod_le d univ
  have h_trace : ∑ a, (d a : ℝ) = ∑ a, ∑ b, ‖M a b‖ ^ 2 := by
    simpa [← ofReal_inj, hd, conj_mul'] using h_herm.trace_eq_sum_eigenvalues.symm.trans sum_comm
  refine ⟨d, ρ, h_herm.eigenvectorUnitary, ?_, ?_, fun A ↦ h_prod A (subset_univ A)⟩
  · simpa [mul_assoc, hd, Function.comp_def] using h_herm.spectral_theorem.symm
  · exact (by exact_mod_cast h_sum : (((range #(univ : Finset k)).sum ρ : NNReal) : ℝ) =
      ∑ a : k, (d a : ℝ)).trans h_trace

section FitsRanks

variable (hF : FitsRanks n n' κ)
include hF

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (n' τ)] in
/-- Count the boxes of the diagram by rows and by columns. Assume `FitsRanks n n' κ`. The exponent
`diagramWeight (rankAt n') κ (τ, i)` is the number of columns of height `h` with
`i < h < #(n' τ)`. For `i < #(n τ)` these are the `schurDetExp n n' κ τ` columns of height `#(n τ)`
(none if `#(n τ) = #(n' τ)`) and the columns of height `h` with `i < h < #(n τ)`. -/
lemma prod_pow_diagramWeight_eq (ρ : Φ → ℕ → NNReal) :
    ∏ τ : Φ, ∏ i ∈ range (rankAt n τ), ρ τ i ^ diagramWeight (rankAt n') κ (τ, i) =
      (∏ τ : Φ, (∏ i ∈ range (rankAt n τ), ρ τ i) ^ schurDetExp n n' κ τ) *
        columnBoundProd n κ ρ := by
  classical
  rw [columnBoundProd, ← prod_mul_distrib]
  refine prod_congr rfl fun τ _ ↦ ?_
  -- Separate the columns of full height from those of smaller height.
  have h_weight (i : ℕ) (hi : i ∈ range (rankAt n τ)) :
      diagramWeight (rankAt n') κ (τ, i) =
        schurDetExp n n' κ τ + ∑ h ∈ Ioo i (rankAt n τ), κ τ h := by
    rw [diagramWeight_eq_of_fitsRanks hF, add_apply, diagramWeight_apply]
    simp [sum_apply, Finsupp.single_apply, ite_and, mem_range.mp hi, add_comm]
  rw [prod_congr rfl fun i hi ↦ congrArg (fun m ↦ ρ τ i ^ m) (h_weight i hi)]
  simp only [pow_add, prod_mul_distrib, prod_pow]
  congr 1
  -- Each column of height `h` contains exactly the rows `i < h`.
  rw [Fin.prod_univ_eq_prod_range (fun h ↦ (∏ i ∈ range h, ρ τ i) ^ κ τ h)]
  simp only [← prod_pow_eq_pow_sum, ← prod_pow]
  apply prod_comm'
  intro i h
  simp only [mem_range, mem_Ioo]
  omega

omit [∀ τ, Fintype (n' τ)] [∀ τ, DecidableEq (n' τ)] hF in
/-- Conjugating the Weyl Gram form of `schur κ g` by `schur κ (fun τ ↦ star (U τ))` conjugates
each matrix `g τ` to `U τ * (g τ * star (U τ))`. -/
private lemma dotProduct_weylGram_schur_conj
    (U g : ∀ τ : Φ, Matrix (n τ) (n τ) ℂ) {ξ η : WeylIndexFamily n κ → ℂ}
    (hη : η = schur κ (fun τ ↦ star (U τ)) *ᵥ ξ) :
    star η ⬝ᵥ (weylGramOver * schur κ g) *ᵥ η =
      star ξ ⬝ᵥ (weylGramOver * schur κ fun τ ↦ U τ * (g τ * star (U τ))) *ᵥ ξ := by
  -- By `schur_conjTranspose_weylGram_schur`, conjugation by `schur κ U` passes inside `schur κ`.
  subst hη
  simp [Matrix.star_mulVec_dotProduct, schur_conjTranspose_weylGram_schur, mul_assoc,
    ← star_eq_conjTranspose (star _)]

/-- Let `Φ` be a finite type, `n` and `n'` families of finite index types, and `κ` a weight with
`FitsRanks n n' κ`: at each `τ`, `#(n τ) ≤ #(n' τ)` and `κ τ h = 0` for `#(n τ) < h < #(n' τ)`.
Let `z τ` be complex `n' τ × n τ` matrices, `d τ a ≥ 0` and `ρ τ i ≥ 0` numbers with
`∏ a ∈ A, d τ a ≤ ∏ i < #A, ρ τ i` for every finite subset `A` of `n τ`, and `U τ` unitary
matrices such that `(z τ)ᴴ * z τ = U τ * D τ * (U τ)ᴴ`, where `D τ` is diagonal with entries
`d τ a`. Then for every complex coordinate vector `ξ` on `WeylIndexFamily n κ`, the squared Gram
norm `weylNormSq (schur κ z *ᵥ ξ)` is at most `c * (N * weylNormSq ξ)`, where
`c = ∏ τ, (∏ a, d τ a) ^ schurDetExp n n' κ τ` and
`N = ∏ τ, ∏ h < #(n τ), (∏ i < h, ρ τ i) ^ κ τ h`. -/
private lemma weylNormSq_schur_le_of_unitary_diag
    (z : ∀ τ : Φ, Matrix (n' τ) (n τ) ℂ) (d : ∀ τ : Φ, n τ → NNReal) (ρ : Φ → ℕ → NNReal)
    (U : ∀ τ : Φ, unitaryGroup (n τ) ℂ)
    (h_spec : ∀ τ : Φ,
      (U τ : Matrix (n τ) (n τ) ℂ) *
        (diagonal (fun a : n τ ↦ (d τ a : ℂ)) * star (U τ : Matrix (n τ) (n τ) ℂ)) =
      (z τ)ᴴ * z τ)
    (h_prod : ∀ (τ : Φ) (A : Finset (n τ)), ∏ a ∈ A, d τ a ≤ ∏ i ∈ range #A, ρ τ i)
    (ξ : WeylIndexFamily n κ → ℂ) :
    (weylNormSq (schur κ z *ᵥ ξ) : ℂ) ≤
      (∏ τ : Φ, (∏ a : n τ, d τ a) ^ schurDetExp n n' κ τ : NNReal) *
        ((columnBoundProd n κ ρ : NNReal) * weylNormSq ξ) := by
  let D (τ : Φ) : Matrix (n τ) (n τ) ℂ := diagonal fun a : n τ ↦ (d τ a : ℂ)
  -- The columns of height `#(n τ)` give powers of `det (zᴴ z)`, the product of all eigenvalues.
  let c : NNReal := ∏ τ : Φ, (∏ a : n τ, d τ a) ^ schurDetExp n n' κ τ
  have h_det_single (τ : Φ) : ((z τ)ᴴ * z τ).det = ∏ a : n τ, (d τ a : ℂ) := by
    rw [← h_spec τ, ← mul_assoc]
    exact (det_units_conj (Unitary.toUnits (U τ)) (D τ)).trans det_diagonal
  have h_det : ∏ τ : Φ, ((z τ)ᴴ * z τ).det ^ schurDetExp n n' κ τ = c := by
    simp [c, h_det_single]
  let η : WeylIndexFamily n κ → ℂ := schur κ (fun τ ↦ star (U τ : Matrix (n τ) (n τ) ℂ)) *ᵥ ξ
  have h_norm : (weylNormSq η : ℂ) = weylNormSq ξ := by
    simpa [coe_weylNormSq] using dotProduct_weylGram_schur_conj (κ := κ)
      (fun τ ↦ (U τ : Matrix (n τ) (n τ) ℂ)) (fun _ ↦ 1) (η := η) rfl
  let N : NNReal := columnBoundProd n κ ρ
  -- Pass from `ξ` and `zᴴ z` to `η` and the diagonal `D`.
  calc (weylNormSq (schur κ z *ᵥ ξ) : ℂ)
    _ = c * star η ⬝ᵥ (weylGramOver * schur κ D) *ᵥ η := by
      rw [dotProduct_weylGram_schur_conj (κ := κ)
        (fun τ ↦ (U τ : Matrix (n τ) (n τ) ℂ)) D (η := η) rfl, ← h_det]
      simp [D, h_spec, coe_weylNormSq, Matrix.star_mulVec_dotProduct,
        schur_conjTranspose_weylGram_schur hF, smul_mulVec]
    _ ≤ c * (N * weylNormSq ξ) := by
      rw [← h_norm]
      exact mul_le_mul_of_nonneg_left (dotProduct_weylGram_schur_diagonal_le d ρ h_prod η)
        (mod_cast c.coe_nonneg)

/-- Let `z τ` be complex `n' τ × n τ` matrices, and assume `FitsRanks n n' κ`: at each `τ`,
`#(n τ) ≤ #(n' τ)` and `κ τ h = 0` for `#(n τ) < h < #(n' τ)`. There are numbers `ρ τ i ≥ 0` (in the
proof, the squares of the sorted singular values of `z τ`) with two properties. (a)
`∑ i < #(n τ), ρ τ i` is at most `∑ a b, ‖z τ a b‖ ^ 2`. (b) For every complex coordinate vector `ξ`
on `WeylIndexFamily n κ`, the squared Gram norm `weylNormSq` of the Schur matrix image
`schur κ z *ᵥ ξ` is at most `∏ τ, ∏ i < #(n τ), ρ τ i ^ λ(τ, i)` times `weylNormSq ξ`, where
`λ(τ, i) = diagramWeight (rankAt n') κ (τ, i)` is the sum of `κ τ h` over `i < h < #(n' τ)`. -/
lemma weylNormSq_schur_le (z : ∀ τ : Φ, Matrix (n' τ) (n τ) ℂ) :
    ∃ ρ : Φ → ℕ → NNReal,
      -- (a)
      (∀ τ : Φ, (range (rankAt n τ)).sum (ρ τ) ≤ ∑ a : n' τ, ∑ b : n τ, ‖z τ a b‖ ^ 2) ∧
      -- (b)
      ∀ ξ : WeylIndexFamily n κ → ℂ,
        weylNormSq (schur κ z *ᵥ ξ) ≤
          (∏ τ : Φ, ∏ i ∈ range (rankAt n τ), ρ τ i ^ diagramWeight (rankAt n') κ (τ, i)) *
            weylNormSq ξ := by
  -- Write `zᴴ z = U D Uᴴ` with `U` unitary and `D` diagonal with entries `d ≥ 0`; the `ρ τ i` are
  -- these eigenvalues, sorted. On tensors a column of height `h` contributes at most
  -- `ρ τ 0 ⋯ ρ τ (h - 1)`.
  choose d ρ U h_spec h_sum h_prod using
    fun τ ↦ exists_sorted_eigenvalues_conjTranspose_mul_self (z τ)
  refine ⟨ρ, fun τ ↦ (h_sum τ).le, fun ξ ↦ ?_⟩
  let c : NNReal := ∏ τ : Φ, (∏ a : n τ, d τ a) ^ schurDetExp n n' κ τ
  let N : NNReal := columnBoundProd n κ ρ
  have h_bound : (weylNormSq (schur κ z *ᵥ ξ) : ℂ) ≤ c * (N * weylNormSq ξ) :=
    weylNormSq_schur_le_of_unitary_diag hF z d ρ U h_spec h_prod ξ
  have h_le : c * N ≤
      ∏ τ : Φ, ∏ i ∈ range (rankAt n τ), ρ τ i ^ diagramWeight (rankAt n') κ (τ, i) := by
    rw [prod_pow_diagramWeight_eq hF]
    exact mul_le_mul' (prod_le_prod fun τ _ ↦ pow_le_pow_left (h_prod τ univ) _) le_rfl
  calc weylNormSq (schur κ z *ᵥ ξ)
    _ ≤ c * (N * weylNormSq ξ) := mod_cast h_bound
    _ ≤ _ := by
      rw [← mul_assoc, ← NNReal.coe_mul]
      exact mul_le_mul_of_nonneg_right (mod_cast h_le) (weylNormSq_nonneg ξ)

end FitsRanks

end New

/-!
## Base change, integrality and invariant metric of weight representations

`New.weylRep κ e g` is ∏_τ det(g_τ)^e_τ times the Schur matrix of g.
-/

section WeightRepBasic

open Matrix ComplexConjugate Units

namespace New

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {T R S : Type} [CommRing R] [CommRing S] [Fintype T] [DecidableEq T]
  {κ : NumberField.InfinitePlace E → ℕ → ℕ} {e : NumberField.InfinitePlace E → ℤ}
  (γ : U (stdSpace E n).J) (v : WeylIndex n κ → ℂ)

/-- Base change: applying a ring map f entrywise to the matrices g_τ applies f entrywise to the
matrix `New.weylRep` κ e g (∏_τ det(g_τ)^{e_τ} times the Schur matrix of g). -/
lemma weylRep_map {κ : T → ℕ → ℕ} {e : T → ℤ} (f : R →+* S) (g : T → GL n R) :
    weylRep κ e (fun τ : T ↦ GeneralLinearGroup.map f (g τ)) = (weylRep κ e g).map f := by
  change ((∏ τ, (GeneralLinearGroup.map f (g τ)).det ^ e τ : Sˣ) : S) •
      schur κ (fun τ ↦ (g τ : Matrix n n R).map f) =
    (((∏ τ, (g τ).det ^ e τ : Rˣ) : R) • schur κ (fun τ ↦ (g τ : Matrix n n R))).map f
  rw [Matrix.map_smul' (hf := map_mul f), schur_map .refl]
  refine congrArg (· • _) ?_
  change ((∏ τ, (GeneralLinearGroup.map f (g τ)).det ^ e τ : Sˣ) : S) =
    ((Units.map f (∏ τ, (g τ).det ^ e τ) : Sˣ) : S)
  simp only [GeneralLinearGroup.map_det, map_prod, map_zpow]

/-- Integrality: if every g_τ is an invertible matrix over the subring A (with inverse over A,
`New.intGL`), then every entry of `New.weylRep` κ e g lies in A. -/
lemma weylRep_entry_mem {κ : T → ℕ → ℕ} {e : T → ℤ} (A : Subring R) {g : T → GL n R}
    (h_mem_intGL : ∀ τ : T, g τ ∈ intGL n A) (i j : WeylIndexFamily (fun _ : T ↦ n) κ) :
    weylRep κ e g i j ∈ A := by
  -- Each `g τ` is the image of an invertible matrix over `A`, and `weylRep` commutes with
  -- ring maps.
  choose g₀ hg₀ using (h_mem_intGL : ∀ τ : T, ∃ g₀ : GL n A,
    GeneralLinearGroup.map A.subtype g₀ = g τ)
  simp [← funext hg₀, weylRep_map]

/-- The component at the infinite place w of the rational embedding of γ, as a matrix, is γ with
the embedding Φ_w chosen by the CM type applied to its entries. -/
lemma stdSpace_ratEmbed_apply (w : NumberField.InfinitePlace E) :
    (((stdSpace E n).ratEmbed γ).1 w).val.val = (Φ w).mapMatrix γ := by
  ext i j
  rw [← G.adeleMatrix_fst]
  change ((1 * (γ.val.val.map toAdele) * 1 : Matrix n n (𝔸 E)) i j).1 w = _
  simp

/-- On the definite space `New.stdSpace`, γ acts by `New.weylRep` at the family of matrices
Φ_τ(γ̄). -/
lemma stdSpace_weightRep_apply :
    (stdSpace E n).weightRep κ e γ v =
      weylRep κ e (fun τ : NumberField.InfinitePlace E ↦
        GeneralLinearGroup.map ((Φ τ).comp conj) γ) *ᵥ v := by
  refine congrArg (fun g ↦ weylRep κ e g *ᵥ v) ?_
  ext
  simp [stdSpace_ratEmbed_apply, starRingEnd_apply (R := E)]

/-- The Gram pairing on coordinate vectors of weight κ is invariant under the product of the
compact groups U(n), acting in weight (κ, e). -/
lemma gramForm_conjWeylRep {κ : T → ℕ → ℕ} {e : T → ℤ} (x : T → USign 1) (ξ η : WeylIndex n κ → ℂ) :
    gramForm (n := n) (conjWeylRep κ e x ξ) (conjWeylRep κ e x η) = gramForm ξ η := by
  -- `conjWeylRep` acts through the entrywise conjugates `g τ` of the `x τ`, again unitary.
  let g (τ : T) : Matrix n n ℂ := (x τ : Matrix n n ℂ).map conj
  have h_unitary (τ : T) : (g τ)ᴴ * g τ = 1 := by
    simpa [U.map, g, star_eq_conjTranspose] using
      mem_unitaryGroupOf_iff.mp (U.map conj (by simp) rfl (x τ)).prop
  have h_det (τ : T) : (g τ).det * conj (g τ).det = 1 := by
    simpa [mul_comm] using congrArg det (h_unitary τ)
  have h_rep (ζ : WeylIndex n κ → ℂ) :
      conjWeylRep κ e x ζ = (∏ τ, (g τ).det ^ e τ) • schur κ g *ᵥ ζ := by
    change (((∏ τ, (GeneralLinearGroup.map conj (x τ).val).det ^ e τ : ℂˣ) : ℂ) •
        schur κ g) *ᵥ ζ = _
    simp only [smul_mulVec, Units.coe_prod, Units.val_zpow_eq_zpow_val]
    rfl
  -- The determinant factor has absolute value one.
  have h_factor : (∏ τ, (g τ).det ^ e τ) * ∏ τ, conj (g τ).det ^ e τ = 1 := by
    simp [← Finset.prod_mul_distrib, ← mul_zpow, h_det]
  -- By `GL.schur_conjTranspose_weylGram_schur` the Schur matrix of unitary matrices keeps the Gram
  -- matrix.
  have h_gram : (schur κ g)ᴴ * ((weylGram _ κ).map (↑) * schur κ g) = (weylGram _ κ).map (↑) := by
    simp [GL.schur_conjTranspose_weylGram_schur .refl, h_unitary]
  simp [h_rep, gramForm, star_mulVec, dotProduct_mulVec, h_gram, ← mul_assoc, h_factor]

/-- After a ring map σ out of ℂ, γ acts by `New.weylRep` at the matrices σ(Φ_τ(γ̄)). -/
lemma map_weightRep (σ : ℂ →+* R) (γ : U (stdSpace E n).J) (v : WeylIndex n κ → ℂ) :
    σ ∘ (stdSpace E n).weightRep κ e γ v =
      weylRep κ e (fun τ : NumberField.InfinitePlace E ↦
        GeneralLinearGroup.map ((σ.comp (Φ τ)).comp conj) γ) *ᵥ σ ∘ v := by
  ext
  simp [stdSpace_weightRep_apply, σ.map_mulVec, weylRep_map]

/-- The Gram pairing of the σ-conjugates of two coordinate vectors, σ a ring endomorphism of ℂ,
is unchanged when a rational unitary matrix γ acts on both vectors first. -/
lemma gramForm_map_weightRep (σ : ℂ →+* ℂ) (γ : U (stdSpace E n).J) (u v : WeylIndex n κ → ℂ) :
    gramForm (σ ∘ (stdSpace E n).weightRep κ e γ u) (σ ∘ (stdSpace E n).weightRep κ e γ v) =
      gramForm (σ ∘ u) (σ ∘ v) := by
  -- The images `x τ` of `γ` under the embeddings `σ ∘ Φ τ` are unitary, and after `σ` the element
  -- `γ` acts as `x` does in `conjWeylRep`, because embeddings of the CM field commute with
  -- conjugation.
  let x (τ : NumberField.InfinitePlace E) : USign (1 : n → ℤˣ) :=
    U.map (σ.comp (Φ τ)) (by simp) (by simp [stdSpace]) γ
  have h_rep (w : WeylIndex n κ → ℂ) :
      σ ∘ (stdSpace E n).weightRep κ e γ w = conjWeylRep κ e x (σ ∘ w) := by
    rw [map_weightRep]
    refine congrArg (fun g ↦ weylRep κ e g *ᵥ σ ∘ w) ?_
    ext τ i j
    exact map_star_complex (σ.comp (Φ τ)) _
  rw [h_rep, h_rep, gramForm_conjWeylRep]

end New

end WeightRepBasic
