module

import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.PicardGroup
import TauCeti.NumberTheory.NumberField.CMField.AdelicLattice
import TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Topology.Algebra.InfiniteSum.ENNReal
public import Lib.Adelic.Reduction.FirstMinimumShortBases
public import Lib.Adelic.Reduction.MinkowskiTheorems
import Lib.Adelic.Adeles.LocalFactors
import Lib.Adelic.Adeles.StrongApproximation
import Lib.Adelic.Witt.WittTheorem
import Lib.General.Analysis.PackingAndSobolev
import Lib.General.LinearAlgebra.HermiteForm
import Lib.General.LinearAlgebra.PolarDecomposition
import Lib.General.NumberTheory.LatticeCovolumes

/-!
# Discriminants of sublattices, Siegel's lemma and a height zeta function of subspaces

Let `E` be a CM field containing a primitive 5040th root of unity, `𝔸f E` its finite adeles and
`Ô E` their integers. A lattice is given by an adelic basis: a matrix over `E`, embedded by
`New.Filling.finAdeleMatrix`, times a matrix over the finite adeles. Subspaces `T` of `E^κ` have
heights relative to the lattice `E^κ ∩ u Ô^κ` of a finite adelic unitary matrix `u : New.Gf E κ`.
Here `d T = New.Filling.sublatticeDiscriminant u.val.val_inv T` is the discriminant of `T ∩ u Ô^κ`;
the first argument proves `u u⁻¹ = 1`.

## Main definitions and results

* `New.Filling.sublatticeBasis`, `New.Filling.sublatticeDiscriminant`: a basis and the discriminant
  of the points of a subspace `V` that `H` makes integral.
* `New.Filling.siegel_lemma`: a subspace of codimension `s` is cut out by `s` short vectors.
* `New.Filling.tsum_sublatticeDiscriminant_inv_le`: an explicit bound for `∑ (d T)⁻¹ ^ (#κ + 1)`
  over the subspaces `T` of `E^κ` of codimension `s`. It follows from `New.Filling.siegel_lemma`:
  each `T` is charged to its tuple of vectors, and a packing bound sums over the lattice.

Notions from other files:
* `New.CMType E`: `E` is a CM number field (it extends `NumberField E` and `IsCMField E`) with a
  chosen complex embedding `Φ v` inducing each infinite place `v`.
* `New.IsPrimitiveMatrix O X`: `X` has entries in `O` and a left inverse with entries in `O`.
* `New.genIndex a`: the inverse of the factor by which a unit `a` scales Haar measure, `0` for a
  non-unit.

## Relation to the literature

Known result: Siegel's lemma over number fields (Bombieri–Vaaler). It is stated for lattices in the
genus of the standard hermitian lattice over a stably unramified CM field
(`HasEnoughRootsOfUnity E 5040`: `E` contains a primitive `5040`-th root of unity). A subspace is
cut out by lattice vectors; a power of the product of their norms is bounded by an explicit
constant, depending on the degree, the codimension and the root discriminant, times its
discriminant. Source: E. Bombieri, J. Vaaler, On Siegel's lemma, Invent. Math. 73 (1983).

## References

* [Bombieri and Vaaler, *On Siegel's Lemma* (Theorem 9, p. 27)][bombieri-vaaler1983]
-/

@[expose] public section

noncomputable section

namespace New.Filling

/-! ## Adelic matrices, bases along a kernel, and discriminants of subspaces -/

section GramLiouville

open NumberField Matrix Module

variable {E P σ τ m n k : Type} [Field E] [NumberField E] [IsCMField E] [Fintype P]

/-- For a matrix over `E`, the matrix over the finite adeles of `E` obtained by embedding each
entry. -/
abbrev finAdeleMatrix (M : Matrix m n E) : Matrix m n (𝔸f E) := M.map ((↑) : E → 𝔸f E)

/-- `finAdeleMatrix` commutes with conjugate transpose (`finAdeleMatrix Mᴴ = (finAdeleMatrix M)ᴴ`).
-/
lemma finAdeleMatrix_conjTranspose (M : Matrix m n E) :
    finAdeleMatrix Mᴴ = (finAdeleMatrix M)ᴴ := by aesop

/-- A complex embedding of a CM field commutes with conjugation, hence with the conjugate
transpose of matrices. -/
lemma map_conjTranspose (M : Matrix m n E) (φ : E →+* ℂ) : Mᴴ.map φ = (M.map φ)ᴴ := by aesop

omit [IsCMField E] in
@[simp]
lemma finAdeleMatrix_smul (M : Matrix m n E) (a : E) :
    finAdeleMatrix (a • M) = (a : 𝔸f E) • finAdeleMatrix M := by aesop

/-- The Gram matrix of an adelic combination of rational columns. -/
lemma gram_finAdeleMatrix_mul_self [Fintype m] [Fintype n] (x : Matrix m n E)
    (A : Matrix n τ (𝔸f E)) :
    (finAdeleMatrix x * A)ᴴ * (finAdeleMatrix x * A) = Aᴴ * finAdeleMatrix (xᴴ * x) * A := by
  simp [finAdeleMatrix_conjTranspose, Matrix.mul_assoc]

/-! ### Splitting along a kernel -/

/-- If the column span of `y` lies in the kernel of `A`, then `A * y = 0`. -/
lemma mul_eq_zero_of_colSpan_le_ker [Field k] [Fintype τ] {y : Matrix P τ k} {A : Matrix σ P k}
    (h_le : colSpan y ≤ A.mulVecLin.ker) : A * y = 0 := by
  simpa [IsMemLE.le_iff_mem_imp_mem, ext_iff_mulVec] using h_le

variable [Fintype σ] [DecidableEq σ] [Field k]

/-- The columns of `y` lie in `L` and in the kernel of `A`, and together with the columns of `x`
they form a basis of `L`. `colSpan` is the span of the columns, and `HasLeftInv` says that there is
a left inverse. -/
structure IsKernelExtension (A : Matrix σ P k) (x : Matrix P σ k) (L : Submodule k (P → k)) {s : ℕ}
    (y : Matrix P (Fin s) k) : Prop where
  /-- The columns of `x` and `y` together are independent. -/
  hasLeftInv : HasLeftInv (fromCols x y)
  /-- The columns of `x` and `y` together span `L`. -/
  colSpan_fromCols : colSpan (fromCols x y) = L
  /-- The columns of `y` lie in `L`. -/
  colSpan_le : colSpan y ≤ L
  /-- The columns of `y` lie in the kernel of `A`. -/
  mul_eq_zero : A * y = 0
  /-- Only the trivial combination of the columns of `y` lies in the span of those of `x`. -/
  eq_zero_of_mulVec_mem : ∀ t : Fin s → k, y *ᵥ t ∈ colSpan x → t = 0

/-- If `A * x` is invertible and a subspace `L` contains the columns of `x`, then these columns
extend to a basis of `L` by the columns of a matrix `y`, a basis of `L ⊓ ker A`. -/
lemma exists_isKernelExtension {A : Matrix σ P k} {x : Matrix P σ k} (h_det : (A * x).det ≠ 0)
    {L : Submodule k (P → k)} (hL : colSpan x ≤ L) :
    ∃ s : ℕ, ∃ y : Matrix P (Fin s) k, IsKernelExtension A x L y := by
  classical
  -- Take for `y` a basis of `L ⊓ ker A`, with left inverse `l`. As `A * y = 0`, the matrix
  -- `C = (A * x)⁻¹ * A` reads off the `x`-coordinates of a combination of the columns of `x` and
  -- `y`, and `l - l * x * C` its `y`-coordinates.
  obtain ⟨y, ⟨l, hl⟩, hy⟩ := exists_hasLeftInv_colSpan_eq (L ⊓ A.mulVecLin.ker)
  have hyL : colSpan y ≤ L := hy.le.trans inf_le_left
  have hAy : A * y = 0 := mul_eq_zero_of_colSpan_le_ker (hy.le.trans inf_le_right)
  let C : Matrix σ P k := (A * x)⁻¹ * A
  have hCx : C * x = 1 := by simp [C, Matrix.mul_assoc, h_det]
  have hCy : C * y = 0 := by simp [C, Matrix.mul_assoc, hAy]
  refine ⟨_, y, {
    hasLeftInv := ⟨_, fromRows_mul_fromCols_eq_one hCx hCy hl⟩
    colSpan_fromCols :=
      (Matrix.range_mulVecLin_fromCols x y).trans (le_antisymm (sup_le hL hyL) fun v hv ↦ ?_)
    colSpan_le := hyL
    mul_eq_zero := hAy
    eq_zero_of_mulVec_mem := ?_ }⟩
  · have h_ker : A *ᵥ (v - x *ᵥ C *ᵥ v) = 0 := by simp [C, mulVec_sub, ← A.mul_assoc, h_det]
    have h_rest : v - x *ᵥ C *ᵥ v ∈ colSpan y :=
      hy.ge ⟨sub_mem hv (hL ⟨C *ᵥ v, rfl⟩), h_ker⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨C *ᵥ v, rfl⟩, _, h_rest, by simp⟩
  · rintro t ⟨r, hr : x *ᵥ r = y *ᵥ t⟩
    have hr0 : r = 0 := by simpa [mulVec_mulVec, hCx, hCy] using congrArg (C *ᵥ ·) hr
    simpa [hr0, mulVec_mulVec, hl] using congrArg (l *ᵥ ·) hr.symm

/-! ### The discriminant of the integral points of a subspace -/

variable {L : Matrix σ P (𝔸f E)} {H : Matrix P σ (𝔸f E)}

omit [IsCMField E] in
/-- Let `E` be a number field and let the finite adelic matrix `H` have a left inverse `L`.
A subspace `V` of `E^σ` of dimension `s` has a basis `y` (the
columns of a left invertible matrix over `E`) and an `a ∈ GL_s(𝔸_f)` such that `H y a` is
primitive: it has entries in `Ô` and a left inverse with entries in `Ô`. -/
lemma exists_isPrimitiveMatrix_mul_finAdeleMatrix (hLH : L * H = 1) (V : Submodule E (σ → E))
    {s : ℕ} (hs : finrank E V = s) :
    ∃ y : Matrix σ (Fin s) E, ∃ a : GL (Fin s) (𝔸f E),
      HasLeftInv y ∧ colSpan y = V ∧ IsPrimitiveMatrix (Ô E) (H * (finAdeleMatrix y * a.val)) := by
  classical
  subst hs
  obtain ⟨y, hY, hy⟩ := exists_hasLeftInv_colSpan_eq V
  have h_left : HasLeftInv (H * finAdeleMatrix y) :=
    HasLeftInv.mul ⟨L, hLH⟩ (hY.map (algebraMap E (𝔸f E)))
  obtain ⟨a, -, ha⟩ := isValuationPair_Ô.exists_isPrimitiveMatrix_mul h_left
  exact ⟨y, a, hY, hy, by rwa [← H.mul_assoc]⟩

open scoped Classical in
/-- Let `H` have a left inverse `L`. This is a chosen matrix `m = y a`, with the columns of `y` a
basis of `V` over `E`, `a` invertible over `𝔸_f` and `H m` primitive over `Ô` (integral, with an
integral left inverse); it exists by `exists_isPrimitiveMatrix_mul_finAdeleMatrix`. -/
@[irreducible]
def sublatticeBasis {E P σ : Type} [Field E] [NumberField E] [Fintype P]
    [Fintype σ] [DecidableEq σ] {L : Matrix σ P (𝔸f E)}
    {H : Matrix P σ (𝔸f E)} (hLH : L * H = 1) (V : Submodule E (σ → E)) :
    {m : Matrix σ (Fin (finrank E V)) (𝔸f E) //
      IsPrimitiveMatrix (Ô E) (H * m) ∧
      ∃ y : Matrix σ (Fin (finrank E V)) E, ∃ a : GL (Fin (finrank E V)) (𝔸f E),
        HasLeftInv y ∧ colSpan y = V ∧ m = finAdeleMatrix y * a.val} :=
  Nonempty.some <| by
    obtain ⟨y, a, hy_inv, hy_span, h_prim⟩ := exists_isPrimitiveMatrix_mul_finAdeleMatrix hLH V rfl
    exact ⟨finAdeleMatrix y * a.val, h_prim, y, a, hy_inv, hy_span, rfl⟩

omit [IsCMField E] in
lemma isPrimitiveMatrix_mul_sublatticeBasis (hLH : L * H = 1) (V : Submodule E (σ → E)) :
    IsPrimitiveMatrix (Ô E) (H * (sublatticeBasis hLH V).val) :=
  (sublatticeBasis hLH V).property.left

omit [IsCMField E] in
/-- The chosen basis is `y a`, with the columns of `y` a basis of `V` over `E` and `a` invertible
over `𝔸_f`. -/
lemma exists_sublatticeBasis_eq_finAdeleMatrix_mul (hLH : L * H = 1) (V : Submodule E (σ → E)) :
    ∃ y : Matrix σ (Fin (finrank E V)) E, ∃ a : GL (Fin (finrank E V)) (𝔸f E),
      HasLeftInv y ∧ colSpan y = V ∧ (sublatticeBasis hLH V).val = finAdeleMatrix y * a.val :=
  (sublatticeBasis hLH V).property.right

/-- The discriminant `√[det mᴴ m]` of the lattice of adelic points of `V` that `H` makes integral,
for its basis `m = New.Filling.sublatticeBasis hLH V`. Here `[·]` is the generalised index
`New.genIndex`, which is `|N(z)|` at a nonzero `z ∈ E` for the norm `N` from `E` to `ℚ`. So for a
lattice with a basis `x` over `E` the discriminant is `√|N(det xᴴ x)|`. -/
def sublatticeDiscriminant (hLH : L * H = 1) (V : Submodule E (σ → E)) : ℝ :=
  √(genIndex ((sublatticeBasis hLH V).valᴴ * (sublatticeBasis hLH V).val).det)

variable {κ : Type} [Fintype κ] {r : ℕ}

/-- Let `E` be a CM field, with `ᴴ` the conjugate transpose for its complex conjugation. If the
columns of `x` are independent over `E` (`x` has a left inverse), then their Gram determinant
`det (xᴴ * x)` for the standard hermitian form is not zero. -/
lemma det_gram_ne_zero {x : Matrix κ (Fin r) E} (hx : HasLeftInv x) : (xᴴ * x).det ≠ 0 := by
  exact NumberField.IsCMField.det_transpose_map_complexConj_mul_ne_zero
    (Matrix.mulVec_injective_iff.1 hx.injective_mulVec)

/-- The generalised index of the Gram determinant of the adelic basis
`finAdeleMatrix x * a.val` is positive when the columns of `x` are
independent and `a` is invertible. -/
lemma genIndex_det_gram_finAdeleMatrix_mul_pos {x : Matrix κ (Fin r) E} (hx : HasLeftInv x)
    (a : GL (Fin r) (𝔸f E)) :
    0 < genIndex ((finAdeleMatrix x * a.val)ᴴ * (finAdeleMatrix x * a.val)).det := by
  have h_unit : IsUnit (finAdeleMatrix (xᴴ * x)).det := by
    simpa only [RingHom.map_det, RingHom.mapMatrix_apply] using
      (det_gram_ne_zero hx).isUnit.map (algebraMap E (𝔸f E))
  rw [gram_finAdeleMatrix_mul_self, det_mul, det_mul, det_conjTranspose]
  exact genIndex_pos ((a.det.isUnit.star.mul h_unit).mul a.det.isUnit).unit

/-- The discriminant of the lattice of integral adelic points of a subspace is positive. -/
lemma sublatticeDiscriminant_pos (hLH : L * H = 1) (V : Submodule E (σ → E)) :
    0 < sublatticeDiscriminant hLH V := by
  obtain ⟨y, a, hy, -, hm⟩ := exists_sublatticeBasis_eq_finAdeleMatrix_mul hLH V
  rw [sublatticeDiscriminant, hm]
  exact Real.sqrt_pos.2 (genIndex_det_gram_finAdeleMatrix_mul_pos hy a)

omit [IsCMField E] in
/-- The index of `K ∩ M` in `M` (`0` if infinite), where `M` is the `Ô`-span of the columns of
`Y H m` and `m = New.Filling.sublatticeBasis hLH V` is the basis of the points of `V` that `H`
makes integral. -/
abbrev sublatticeIndex (hLH : L * H = 1) (V : Submodule E (σ → E)) (Y : Matrix τ P (𝔸f E))
    (K : Submodule (Ô E) (τ → 𝔸f E)) : ℕ :=
  submoduleIndex K (colLattice (Ô E) (Y * (H * (sublatticeBasis hLH V).val)))

/-- Let `E` be a CM field and let the finite adelic matrix `H` have a left inverse `L`.
The columns of `m = sublatticeBasis hLH V` are an `Ô`-basis of the adelic points of the
subspace `V` that `H` makes integral. Let the matrix `x` over `E` have `dim V` columns, all in
`V`, with `det xᴴ x ≠ 0`. Then for every invertible finite adelic `w` there is an invertible
finite adelic `A` with `x w = m A`. -/
lemma exists_finAdeleMatrix_mul_eq_sublatticeBasis_mul (hLH : L * H = 1) {V : Submodule E (σ → E)}
    {x : Matrix σ (Fin (finrank E V)) E} (hx : colSpan x ≤ V) (hx_det : (xᴴ * x).det ≠ 0)
    (w : GL (Fin (finrank E V)) (𝔸f E)) :
    ∃ A : GL (Fin (finrank E V)) (𝔸f E),
      finAdeleMatrix x * w.val = (sublatticeBasis hLH V).val * A.val := by
  classical
  obtain ⟨y, a, -, hy, hm⟩ : ∃ y : Matrix σ (Fin (finrank E V)) E,
      ∃ a : GL (Fin (finrank E V)) (𝔸f E),
      HasLeftInv y ∧ colSpan y = V ∧ (sublatticeBasis hLH V).val = finAdeleMatrix y * a.val :=
    exists_sublatticeBasis_eq_finAdeleMatrix_mul hLH V
  -- The columns of `x` lie in `V`, the span of those of `y`.
  obtain ⟨B, rfl⟩ : ∃ B : Matrix (Fin (finrank E V)) (Fin (finrank E V)) E, y * B = x :=
    exists_mul_eq_of_range_le fun i ↦ hy.ge (hx ⟨Pi.single i 1, x.mulVec_single_one i⟩)
  have hB_det : B.det ≠ 0 := fun h ↦ hx_det (by rw [gram_mul_standard, det_mul, h, mul_zero])
  obtain ⟨b, hb⟩ : IsUnit (finAdeleMatrix B) :=
    ((isUnit_iff_isUnit_det B).2 hB_det.isUnit).map (algebraMap E (𝔸f E)).mapMatrix
  exact ⟨a⁻¹ * b * w, by simp [hm, hb, Matrix.mul_assoc]⟩

/-- If `H x w` is integral, the coordinates of `x w` in the saturated lattice basis are integral. -/
lemma exists_integral_sublatticeBasis_factor (hLH : L * H = 1) {V : Submodule E (σ → E)}
    {x : Matrix σ (Fin (finrank E V)) E} (hx : colSpan x ≤ V) (hx_det : (xᴴ * x).det ≠ 0)
    (w : GL (Fin (finrank E V)) (𝔸f E))
    (h_int : IsIntMatrix (Ô E) (H * (finAdeleMatrix x * w.val))) :
    ∃ A : GL (Fin (finrank E V)) (𝔸f E), IsIntMatrix (Ô E) A.val ∧
      finAdeleMatrix x * w.val = (sublatticeBasis hLH V).val * A.val := by
  obtain ⟨A, hA⟩ := exists_finAdeleMatrix_mul_eq_sublatticeBasis_mul hLH hx hx_det w
  obtain ⟨l, hl_int, hl⟩ := (isPrimitiveMatrix_mul_sublatticeBasis hLH V).right
  refine ⟨A, ?_, hA⟩
  rw [hA, ← Matrix.mul_assoc] at h_int
  simpa only [← Matrix.mul_assoc, hl, Matrix.one_mul] using hl_int.mul h_int

variable [HasEnoughRootsOfUnity E 5040]

/-- Let `E` be a CM field containing a primitive `5040`-th root of unity, and let the finite adelic
matrix `H` have a left inverse `L`. Let `m = sublatticeBasis hLH V` be the chosen `Ô`-basis of the
adelic points of the subspace `V` that `H` makes integral. Let `δ = √[det mᴴ m]` be its discriminant
`sublatticeDiscriminant`. Here `[a]` is the generalised index `genIndex a`: for a unit `a`, the
inverse of the factor by which multiplication by `a` scales Haar measure, and `0` otherwise. If
`x w = m A` for a matrix `x` over `E` and square finite adelic matrices `w` and `A`, then
`δ² [det A]² = [det xᴴ x] [det w]²`. -/
lemma sublatticeDiscriminant_sq_mul_genIndex_sq (hLH : L * H = 1) {V : Submodule E (σ → E)}
    {x : Matrix σ (Fin (finrank E V)) E}
    {w A : Matrix (Fin (finrank E V)) (Fin (finrank E V)) (𝔸f E)}
    (hA : finAdeleMatrix x * w = (sublatticeBasis hLH V).val * A) :
    sublatticeDiscriminant hLH V ^ 2 * genIndex A.det ^ 2 =
      genIndex (finAdeleMatrix (xᴴ * x)).det * genIndex w.det ^ 2 := by
  set m : Matrix σ (Fin (finrank E V)) (𝔸f E) := (sublatticeBasis hLH V).val
  have h_gram : Aᴴ * (mᴴ * m) * A = wᴴ * finAdeleMatrix (xᴴ * x) * w := by
    rw [← gram_mul_standard, ← gram_finAdeleMatrix_mul_self, hA]
  have h_nonneg : 0 ≤ genIndex (mᴴ * m).det :=
    (Real.sqrt_pos.mp (sublatticeDiscriminant_pos hLH V)).le
  rw [sublatticeDiscriminant, Real.sq_sqrt h_nonneg, ← genIndex_det_conj, ← genIndex_det_conj,
    h_gram]

/-- `V` has a basis given by the columns of a matrix `y` over `E` with a left inverse. For some
`a ∈ GL_s(𝔸f E)`, the matrix `H * (finAdeleMatrix y * a)` is primitive over `Ô E` and
`sublatticeDiscriminant hLH V ^ 2 = genIndex (det a) ^ 2 * |N_{E/ℚ}(det (yᴴ * y))|`. -/
lemma exists_basis_sublatticeDiscriminant (hLH : L * H = 1) (V : Submodule E (σ → E))
    {s : ℕ} (hs : finrank E V = s) :
    ∃ (y : Matrix σ (Fin s) E) (a : GL (Fin s) (𝔸f E)), HasLeftInv y ∧ colSpan y = V ∧
      IsPrimitiveMatrix (Ô E) (H * (finAdeleMatrix y * a.val)) ∧
      sublatticeDiscriminant hLH V ^ 2 =
        genIndex a.val.det ^ 2 * |(Algebra.norm ℚ (yᴴ * y).det : ℝ)| := by
  subst s
  obtain ⟨y, a, hy, hV, hm⟩ := exists_sublatticeBasis_eq_finAdeleMatrix_mul hLH V
  refine ⟨y, a, hy, hV, ?_, ?_⟩
  · rw [← hm]
    exact isPrimitiveMatrix_mul_sublatticeBasis hLH V
  · have h := sublatticeDiscriminant_sq_mul_genIndex_sq hLH (V := V) (w := a.val) (A := 1)
      (by simpa using hm.symm)
    -- The generalised index of an element of `E` is the absolute value of its norm.
    simpa [← genIndex_algebraMap, RingHom.map_det, mul_comm] using h

/-- Let `E` be a CM field containing a primitive `5040`-th root of unity, and let the finite adelic
matrix `H` have a left inverse `L`. Let `δ` be the discriminant `sublatticeDiscriminant` of the
lattice `Λ` of adelic points of `V` that `H` makes integral. Let `Y` be a finite adelic matrix and
`K` an `Ô`-module in the target of `Y`. The index `i = sublatticeIndex hLH V Y K` is that of
`K ∩ Y H Λ` in `Y H Λ`, the image of `Λ` under `Y H`. Let `x` have `s = dim V` columns, all in `V`,
with `det xᴴ x ≠ 0`, and let `w ∈ GL_s(𝔸_f)`. Suppose `H x w` is integral and the columns of
`Y H x w` lie in `K`. Then `(δ i)² ≤ [det xᴴ x] [det w]²`, with `[·]` the generalised index
`genIndex`; also `δ > 0`, and the index is finite. -/
lemma sublatticeDiscriminant_mul_index_sq_le (hLH : L * H = 1) (V : Submodule E (σ → E)) {s : ℕ}
    (hs : finrank E V = s) {x : Matrix σ (Fin s) E} (hx : colSpan x ≤ V)
    (hx_det : (xᴴ * x).det ≠ 0) (w : GL (Fin s) (𝔸f E))
    (h_int : IsIntMatrix (Ô E) (H * (finAdeleMatrix x * w.val))) (Y : Matrix τ P (𝔸f E))
    {K : Submodule (Ô E) (τ → 𝔸f E)}
    (h_mem : ∀ j : Fin s, (Y * (H * (finAdeleMatrix x * w.val))).col j ∈ K) :
    (sublatticeDiscriminant hLH V * sublatticeIndex hLH V Y K) ^ 2 ≤
        genIndex (finAdeleMatrix (xᴴ * x)).det * genIndex w.val.det ^ 2 ∧
      0 < sublatticeDiscriminant hLH V ∧
      1 ≤ sublatticeIndex hLH V Y K := by
  -- Write `x w = m A` with `m` the chosen basis. The right side is `δ² [det A]²`, and `[det A]` is
  -- the index of the column lattice of `A` in `Ô ^ s`. It bounds `i`, since `Y H m` maps that
  -- lattice into `K` and `Ô ^ s` onto the span of the columns of `Y H m`.
  subst hs
  obtain ⟨A, hA_int, hA⟩ := exists_integral_sublatticeBasis_factor hLH hx hx_det w h_int
  rw [← sublatticeDiscriminant_sq_mul_genIndex_sq hLH hA]
  rw [hA] at h_mem
  set m : Matrix σ (Fin (finrank E V)) (𝔸f E) := (sublatticeBasis hLH V).val
  let n : ℕ := submoduleIndex (colLattice (Ô E) A.val) (intVectors (Ô E) (Fin (finrank E V)))
  have hn : (n : ℝ) = genIndex A.val.det := submoduleIndex_colLattice_intVectors hA_int
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.1 (hn.trans_ne (genIndex_pos A.det).ne')
  have h_maps :
      colLattice (Ô E) A.val ≤ K.comap ((Y * (H * m)).mulVecLin.restrictScalars (Ô E)) :=
    colLattice_le fun j ↦ show (Y * (H * m) * A.val).col j ∈ K by
      simpa only [Matrix.mul_assoc] using h_mem j
  have h_dvd : sublatticeIndex hLH V Y K ∣ n := submoduleIndex_dvd_of_le _ h_maps le_sup_left
  obtain ⟨hi_ne, hi_le⟩ := ne_zero_and_le_of_dvd hn_ne h_dvd
  refine ⟨?_, sublatticeDiscriminant_pos hLH V, hi_ne.pos⟩
  grw [mul_pow, hi_le, hn]

end GramLiouville

/-!
## Siegel's lemma and convergence of the height zeta function

`(stdSpace E κ).move (1, u)` is `E^κ` with the form `∑ x_i x̄_i` and the point `u`.
`.baseLattice` is its lattice `E^κ ∩ u Ô^κ`, `.archCoords` the vector of complex coordinates at all
infinite places, and `numInfPlaces E` the number of infinite places.
-/

section SiegelLemma

open NumberField Matrix Module Finset Fintype ENNReal Space AddSubgroup RingHom New.Core
  Prod

section Steps

variable {E κ : Type} [Field E] [CMType E] [Fintype κ]

/-- Let `E` be a CM field with a chosen CM type (`CMType E`), and let `ᴴ` be the conjugate
transpose for its complex conjugation. If `x` is a left invertible `κ × t` matrix over `E` and
`t + s = #κ`, the hermitian orthogonal `ker xᴴ` of its columns has dimension `s`. -/
lemma finrank_ker_conjTranspose {t s : ℕ} (hts : t + s = Fintype.card κ) {x : Matrix κ (Fin t) E}
    (hx : HasLeftInv x) : Module.finrank E xᴴ.mulVecLin.ker = s := by
  rw [Matrix.finrank_ker_mulVecLin, rank_conjTranspose_of_field,
    (x.rank_eq_card_iff_mulVec_injective).2 hx.injective_mulVec, Fintype.card_fin, ← hts,
    Nat.add_sub_cancel_left]

variable [DecidableEq κ]

omit [DecidableEq κ] in
/-- Let `E` be a CM field with a chosen CM type (`CMType E`), and let `x`, `y`, `B` be matrices over
`E`. If the columns of `y` span the hermitian orthogonal `ker xᴴ` of the columns of `x` and `B` is
invertible, then the hermitian orthogonal of the columns of `y Bᵀ` is the column span of `x`. -/
lemma ker_conjTranspose_mul_transpose {t s : ℕ} {x : Matrix κ (Fin t) E} {y : Matrix κ (Fin s) E}
    (hy : colSpan y = xᴴ.mulVecLin.ker) {B : Matrix (Fin s) (Fin s) E} (hB : B.det ≠ 0) :
    (y * Bᵀ)ᴴ.mulVecLin.ker = colSpan x := by
  classical
  have hxy : xᴴ * y = 0 := mul_eq_zero_of_colSpan_le_ker hy.le
  have hyx : yᴴ * x = 0 := by simpa using congrArg conjTranspose hxy
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · simp [IsMemLE.le_iff_mem_imp_mem, hyx, Matrix.mul_assoc]
  -- Both spaces have codimension equal to the rank of y.
  have h_rank : finrank E (colSpan y) = finrank E xᴴ.mulVecLin.ker :=
    congrArg (fun V : Submodule E (κ → E) ↦ finrank E V) hy
  have hB' : IsUnit Bᵀ.det := by simpa using hB
  simp only [colSpan, finrank_range_mulVecLin, Matrix.finrank_ker_mulVecLin,
    rank_conjTranspose_of_field] at h_rank ⊢
  rw [rank_mul_eq_left_of_isUnit_det _ _ hB', h_rank, Nat.sub_sub_self (rank_le_card_height x)]

/-- In a finite adelic unitary translate of the standard lattice, complementary orthogonal
subspaces cut out saturated lattices of equal discriminant. -/
lemma sublatticeDiscriminant_eq_of_orthogonal [HasEnoughRootsOfUnity E 5040] (u : Gf E κ)
    {V W : Submodule E (κ → E)} (hdim : finrank E V + finrank E W = card κ)
    (hVW : ∀ v ∈ V, ∀ w ∈ W, star v ⬝ᵥ w = 0) :
    sublatticeDiscriminant u.val.val_inv V = sublatticeDiscriminant u.val.val_inv W := by
  let m := (sublatticeBasis u.val.val_inv V).val
  let w := (sublatticeBasis u.val.val_inv W).val
  have hm_prim : IsPrimitiveMatrix (Ô E) (u.val.inv * m) :=
    isPrimitiveMatrix_mul_sublatticeBasis u.val.val_inv V
  have hw_prim := isPrimitiveMatrix_mul_sublatticeBasis u.val.val_inv W
  have h_gram {i j : ℕ} (A : Matrix κ (Fin i) (𝔸f E)) (B : Matrix κ (Fin j) (𝔸f E)) :
      (u.val.inv * A)ᴴ * (u.val.inv * B) = Aᴴ * B := by
    simpa using U.gram_invariant u⁻¹ A B
  -- As `xᴴ y = 0`, also `(u⁻¹ m)ᴴ (u⁻¹ w) = 0`.
  have h_perp : (u.val.inv * m)ᴴ * (u.val.inv * w) = 0 := by
    obtain ⟨x, b, -, hx, hm⟩ := exists_sublatticeBasis_eq_finAdeleMatrix_mul u.val.val_inv V
    obtain ⟨y, a, -, hy, hw⟩ := exists_sublatticeBasis_eq_finAdeleMatrix_mul u.val.val_inv W
    have hxy : xᴴ * y = 0 := by
      ext i j
      exact hVW _ (hx.le (x.col_mem_range_mulVecLin i)) _ (hy.le (y.col_mem_range_mulVecLin j))
    rw [h_gram, show m = _ from hm, show w = _ from hw]
    simpa [finAdeleMatrix_conjTranspose, Matrix.mul_assoc] using
      congrArg (fun M ↦ b.valᴴ * finAdeleMatrix M * a.val) hxy
  have h_index :
      submoduleIndex (intVectors (Ô E) _) (preimageLattice (Ô E) (u.val.inv * m)) = 1 := by
    rw [hm_prim.preimageLattice_eq_intVectors]
    exact relIndex_eq_one.2 le_rfl
  -- In Jacobi's identity the lattice index is `1` since `u⁻¹ m` is primitive, and the unitary
  -- `u⁻¹` drops out of the Gram matrices.
  have h_disc : genIndex ((u.val.inv * w)ᴴ * (u.val.inv * w)).det =
      genIndex ((u.val.inv * m)ᴴ * (u.val.inv * m)).det := by
    set F : Matrix κ (Fin (finrank E V)) (𝔸f E) := u.val.inv * m
    -- Take the extra columns to be zero, with `c = 1`; the Gram matrix is then block diagonal.
    have h_block : (fromCols F 0)ᴴ * (1 : Matrix κ κ (𝔸f E)) * fromCols F (0 : Matrix κ κ (𝔸f E)) +
        fromBlocks 0 0 0 ((1 : (𝔸f E)ˣ) • 1) =
          fromBlocks (Fᴴ * F) 0 0 (1 : Matrix κ κ (𝔸f E)) := by
      rw [Matrix.mul_one, conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols]
      simp [fromBlocks_add]
    simpa [↓h_index, ↓h_block] using genIndex_det_orthogonal_mul_submoduleIndex_sq
      (show IsUnimodular (Ô E) (1 : Matrix κ κ (𝔸f E)) by simp [IsUnimodular])
      hm_prim.1 hm_prim.hasLeftInv hw_prim (by rwa [Matrix.mul_one]) (by simp [hdim])
      (0 : Matrix κ κ (𝔸f E)) 1
  rw [h_gram, h_gram] at h_disc
  exact congrArg Real.sqrt h_disc.symm

omit [DecidableEq κ] in
/-- Let `r v` make the columns of `y` orthonormal at each infinite place `v`, with embedding `Φ v`,
and let `a` be invertible over `𝔸_f`. Then `ideleAbs` of the determinant of `mkAdelicGL (r, a)`,
times `√([det a]² |N(det yᴴ y)|)`, is `1`. Here `[·]` is the generalised index `genIndex`:
at a unit it is the inverse of the factor by which the unit scales Haar measure on the finite
adeles, and at a non-unit it is `0`. `N` is the norm from `E` to `ℚ`. -/
lemma ideleAbs_det_mul_sqrt_eq_one {s : ℕ} {y : Matrix κ (Fin s) E}
    {r : InfinitePlace E → GL (Fin s) ℂ}
    (hr : ∀ v : InfinitePlace E, (y.map (Φ v) * (r v).val)ᴴ * (y.map (Φ v) * (r v).val) = 1)
    (a : GL (Fin s) (𝔸f E)) :
    ideleAbs (mkAdelicGL (r, a)).det *
      √(genIndex a.val.det ^ 2 * |(Algebra.norm ℚ (yᴴ * y).det : ℝ)|) = 1 := by
  -- The infinite part cancels the norm of `det yᴴ y`, the finite part the index of `det a`.
  have hr_det (v : InfinitePlace E) : ‖(r v).val.det‖ ^ 2 * ‖Φ v (yᴴ * y).det‖ = 1 := by
    have h_one : (r v).valᴴ * (yᴴ * y).map (Φ v) * (r v).val = 1 := by
      simpa [← map_conjTranspose, Matrix.map_mul, Matrix.mul_assoc] using hr v
    have h_det : star (r v).val.det * Φ v (yᴴ * y).det * (r v).val.det = 1 := by
      simpa [← mapMatrix_apply, ← map_det] using congrArg Matrix.det h_one
    simpa [sq, mul_right_comm] using congrArg (‖·‖) h_det
  have ha : genIndex a.val.det = (finIdeleAbs a.det)⁻¹ := genIndex_eq_inv_finIdeleAbs a.det
  have ha_pos : 0 < finIdeleAbs a.det := by simp [finIdeleAbs]
  have h_pos : 0 < ∏ v, ‖(r v).val.det‖ ^ 2 := prod_pos fun v _ ↦ by
    simp [GeneralLinearGroup.det_ne_zero]
  have h_norm : |(Algebra.norm ℚ (yᴴ * y).det : ℝ)| = (∏ v, ‖(r v).val.det‖ ^ 2)⁻¹ ^ 2 := by
    rw [abs_norm_eq_prod_norm_sq, prod_pow]
    congr 1
    exact eq_inv_of_mul_eq_one_right (by simp [← prod_mul_distrib, hr_det])
  rw [ideleAbs_det_mkAdelicGL, ha, h_norm, ← mul_pow, Real.sqrt_sq (by positivity)]
  field_simp

/-- Let `r v` make the columns of `y` orthonormal at each infinite place `v`, with embedding `Φ v`.
Then the Euclidean length of `y c` over all infinite places is that of the vectors `(r v)⁻¹ (Φ v c)`
taken together. -/
lemma norm_archCoords_mulVec (u : Gf E κ) {s : ℕ} {y : Matrix κ (Fin s) E}
    {r : InfinitePlace E → GL (Fin s) ℂ}
    (hr : ∀ v : InfinitePlace E, (y.map (Φ v) * (r v).val)ᴴ * (y.map (Φ v) * (r v).val) = 1)
    (c : Fin s → E) :
    ‖((stdSpace E κ).move (1, u)).archCoords (y *ᵥ c)‖ =
      √(∑ v : InfinitePlace E, ∑ i : Fin s, ‖((r v)⁻¹.val *ᵥ Φ v ∘ c) i‖ ^ 2) := by
  -- At the place `v` the vector `y c` is the image of `(r v)⁻¹ c` under the isometry `y (r v)`.
  have h_coord (v : InfinitePlace E) (i : κ) :
      (((stdSpace E κ).move (1, u)).vecAtPoint (y *ᵥ c) i).1 v = (y.map (Φ v) *ᵥ Φ v ∘ c) i := by
    rw [vecAtPoint_move]
    simp [Space.vecAtPoint, mulVec_eq_sum, fst_sum, Matrix.one_apply]
  have h_iso (v : InfinitePlace E) : ∑ i : κ, ‖(y.map (Φ v) *ᵥ Φ v ∘ c) i‖ ^ 2 =
      ∑ i : Fin s, ‖((r v)⁻¹.val *ᵥ Φ v ∘ c) i‖ ^ 2 := by
    rw [← sum_norm_sq_mulVec_of_isometry (hr v), mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv,
      Matrix.mul_one]
  simp only [PiLp.norm_eq_of_L2, sum_prod_type, archCoords, AddMonoidHom.mk'_apply, h_coord, h_iso]

/-- The length `frameLength` of a rational vector `c` at the adelic matrix `mkAdelicGL (r, a)`, with
infinite part `r` and finite part `a`, is the Euclidean length of the vectors `(r v)⁻¹ (Φ v c)` over
all infinite places `v`, with embedding `Φ v`. -/
lemma frameLength_mkAdelicGL {s : ℕ} (r : InfinitePlace E → GL (Fin s) ℂ) (a : GL (Fin s) (𝔸f E))
    (c : Fin s → E) :
    frameLength (mkAdelicGL (r, a)) c =
      √(∑ v : InfinitePlace E, ∑ i : Fin s, ‖((r v)⁻¹.val *ᵥ Φ v ∘ c) i‖ ^ 2) := by
  have h_coord (z : InfinitePlace E → GL (Fin s) ℂ) (v : InfinitePlace E) (i : Fin s) :
      (((mkAdelicGL (z, a⁻¹)).val *ᵥ toAdele ∘ c) i).1 v = ((z v).val *ᵥ Φ v ∘ c) i := by
    simp [mulVec_eq_sum, fst_sum]
  simp only [frameLength, PiLp.norm_eq_of_L2, sum_prod_type, ← map_inv, Prod.inv_mk, h_coord,
    Pi.inv_apply]

/-- Let `u` be a finite adelic unitary matrix. If `u⁻¹ y Bᵀ` is integral, its `i`-th column shows
that the rational vector `y (B i)` lies in the lattice `((stdSpace E κ).move (1, u)).baseLattice`,
which is `E^κ ∩ u Ô^κ`. -/
lemma mulVec_mem_baseLattice (u : Gf E κ) {s : ℕ} {y : Matrix κ (Fin s) E}
    {B : Matrix (Fin s) (Fin s) E}
    (h_int : IsIntMatrix (Ô E) (u.val.inv * (finAdeleMatrix y * finAdeleMatrix Bᵀ))) (i : Fin s) :
    y *ᵥ B i ∈ ((stdSpace E κ).move (1, u)).baseLattice := by
  -- The finite part of the `j`-th coordinate of `u⁻¹ y (B i)` is the entry `(j, i)` of `u⁻¹ y Bᵀ`;
  -- `vecAtPoint_move` must fire before `vecAtPoint` is unfolded.
  intro j
  change (((stdSpace E κ).move (1, u)).vecAtPoint (y *ᵥ B i) j).2 ∈ Ô E
  simpa [↓vecAtPoint_move, mulVec, Matrix.mul_apply, Space.vecAtPoint, dotProduct, snd_sum] using
    h_int j i

/-- Let `u` be a finite adelic unitary matrix. A nonzero vector of the lattice
`((stdSpace E κ).move (1, u)).baseLattice`, which is `E^κ ∩ u Ô^κ`, has Euclidean length at least
`1` over all infinite places. -/
lemma one_le_norm_archCoords (u : Gf E κ) {x : κ → E}
    (hx_mem : x ∈ ((stdSpace E κ).move (1, u)).baseLattice) (hx_ne : x ≠ 0) :
    1 ≤ ‖((stdSpace E κ).move (1, u)).archCoords x‖ :=
  (one_le_firstMinimum fun _ _ ↦ rfl).trans (firstMinimum_le hx_mem hx_ne)

/-- Minkowski's second theorem for the adelic matrix `(r, a)`, with infinite part `r` and finite
part `a`: there is an invertible `B` over `E` such that `a⁻¹ Bᵀ` is integral and the rows `B i`
satisfy `|det (r, a)| * ∏ (len (B i)) ^ (2 f) ≤ (2 f s rd) ^ (f s)`. Here `len c` is the length
`frameLength (mkAdelicGL (r, a)) c`: the Euclidean norm of the vectors `(r v)⁻¹ (Φ v c)` at all
infinite places `v` taken together, with `Φ v` the embedding at `v`. Further, `|·|` is the idele
absolute value, `f` the number of infinite places and `rd` the root discriminant. -/
lemma exists_det_ne_zero_prod_frameLength_le {s : ℕ} (r : InfinitePlace E → GL (Fin s) ℂ)
    (a : GL (Fin s) (𝔸f E)) :
    ∃ B : Matrix (Fin s) (Fin s) E, B.det ≠ 0 ∧
      IsIntMatrix (Ô E) (a.inv * finAdeleMatrix Bᵀ) ∧
      ideleAbs (mkAdelicGL (r, a)).det *
          ∏ i : Fin s, frameLength (mkAdelicGL (r, a)) (B i) ^ (2 * numInfPlaces E) ≤
        (2 * (numInfPlaces E * s) * rootDiscr E) ^ (numInfPlaces E * s) := by
  have h_basis := minkowski_second_theorem (mkAdelicGL (r, a))
  rw [Fintype.card_fin] at h_basis
  obtain ⟨B, hB_indep, hB_int, -, h_mink⟩ := h_basis
  have hB_unit : IsUnit (of B) := linearIndependent_row_iff_isUnit.1 hB_indep
  refine ⟨of B, ((isUnit_iff_isUnit_det _).1 hB_unit).ne_zero, fun j i ↦ ?_, h_mink⟩
  rw [← show (((mkAdelicGL (r, a))⁻¹.val *ᵥ toAdele ∘ B i) j).2 =
    (a.inv * finAdeleMatrix (of B)ᵀ) j i from snd_sum]
  exact hB_int i j

end Steps

variable {E : Type} [Field E] [CMType E] [HasEnoughRootsOfUnity E 5040] {κ : Type} [Fintype κ]
  [DecidableEq κ]

/-- A form of Siegel's lemma. A subspace `T` of `E^κ` of codimension `s`
is (a) the hermitian orthogonal of `s` vectors `X i` that are (b) nonzero and in `E^κ ∩ u Ô^κ`, with
(c) `(∏ ‖X i‖) ^ (2 f) ≤ (8 f s rd) ^ (f s) * d`. The length is Euclidean over all `f` infinite
places together and `rd` is the root discriminant.

The proof follows [Bombieri and Vaaler, *On Siegel's Lemma*
(Theorem 8, p. 26)][bombieri-vaaler1983]. -/
lemma siegel_lemma (u : Gf E κ) {T : Submodule E (κ → E)} {s : ℕ}
    (hs : Module.finrank E T + s = Fintype.card κ) :
    ∃ X : Matrix (Fin s) κ E,
      -- (a) `T` is the hermitian orthogonal of the rows of `X`
      Xᵀᴴ.mulVecLin.ker = T ∧
      -- (b) the rows are nonzero lattice vectors
      (∀ i : Fin s, X i ∈ ((stdSpace E κ).move (1, u)).baseLattice ∧ X i ≠ 0) ∧
      -- (c) the bound for the product of their lengths
      (∏ i : Fin s, ‖((stdSpace E κ).move (1, u)).archCoords (X i)‖) ^ (2 * numInfPlaces E) ≤
        (8 * (numInfPlaces E * s) * rootDiscr E) ^ (numInfPlaces E * s) *
          sublatticeDiscriminant u.val.val_inv T := by
  -- Use the saturated basis of the orthogonal complement to apply Minkowski's theorem.
  obtain ⟨x, hx_inv, hx⟩ := exists_hasLeftInv_colSpan_eq T
  let W := xᴴ.mulVecLin.ker
  have hdim : finrank E W = s := finrank_ker_conjTranspose hs hx_inv
  have h_disc : sublatticeDiscriminant u.val.val_inv T =
      sublatticeDiscriminant u.val.val_inv W := by
    apply sublatticeDiscriminant_eq_of_orthogonal u (hdim ▸ hs)
    intro v hv w hw
    obtain ⟨c, rfl⟩ := hx.ge hv
    change star (x *ᵥ c) ⬝ᵥ w = 0
    rw [star_mulVec, ← dotProduct_mulVec, show xᴴ *ᵥ w = 0 from hw, dotProduct_zero]
  obtain ⟨y, a, hy_inv, hy, hy_prim, h_basis⟩ :=
    exists_basis_sublatticeDiscriminant u.val.val_inv W hdim
  set m := (sublatticeBasis u.val.val_inv T).val
  have h_jacobi :
      √(genIndex a.val.det ^ 2 * |(Algebra.norm ℚ (yᴴ * y).det : ℝ)|) =
        √(genIndex (mᴴ * m).det) := by
    rw [← h_basis, ← h_disc]
    exact Real.sqrt_sq (show 0 ≤ sublatticeDiscriminant u.val.val_inv T from Real.sqrt_nonneg _)
  -- At each infinite place make the columns of `y` orthonormal by `r v`.
  have h_orth (v : InfinitePlace E) :
      ∃ r : GL (Fin s) ℂ, (y.map (Φ v) * r.val)ᴴ * (y.map (Φ v) * r.val) = 1 :=
    (exists_orthonormal_mul id (hy_inv.map (Φ v))).imp fun _ ↦ And.right
  choose r hr using h_orth
  have h_normalization : ideleAbs (mkAdelicGL (r, a)).det * √(genIndex (mᴴ * m).det) = 1 := by
    rw [← h_jacobi]
    exact ideleAbs_det_mul_sqrt_eq_one hr a
  -- Minkowski's second theorem for `(r, a)`: a rational basis `B i` with `a⁻¹ B i` integral and a
  -- bounded product of the lengths of the `r⁻¹ B i`, which are those of the `y B i`.
  obtain ⟨B, hB_det, haB, h_mink⟩ := exists_det_ne_zero_prod_frameLength_le r a
  simp only [frameLength_mkAdelicGL, ← norm_archCoords_mulVec u hr] at h_mink
  refine ⟨fun i ↦ y *ᵥ B i, ?_, fun i ↦ ⟨?_, fun h_zero : y *ᵥ B i = 0 ↦ ?_⟩, ?_⟩
  · exact (ker_conjTranspose_mul_transpose hy hB_det).trans hx
  · -- `u⁻¹ y Bᵀ = (u⁻¹ y a) (a⁻¹ Bᵀ)` is a product of integral matrices.
    obtain ⟨hy_int, -⟩ := hy_prim
    exact mulVec_mem_baseLattice u (by simpa [Matrix.mul_assoc] using hy_int.mul haB) i
  · have hBi : B i = 0 := hy_inv.injective_mulVec (by simpa using h_zero)
    exact hB_det (det_eq_zero_of_row_eq_zero i (congrFun hBi))
  · -- Insert the determinant and discriminant factors before applying the Minkowski bound.
    have h_rootDiscr_pos : 0 < rootDiscr E := rootDiscr_pos E
    calc
      _ = (ideleAbs (mkAdelicGL (r, a)).det *
            ∏ i : Fin s, ‖((stdSpace E κ).move (1, u)).archCoords (y *ᵥ B i)‖ ^
              (2 * numInfPlaces E)) * √(genIndex (mᴴ * m).det) := by
        rw [mul_right_comm (ideleAbs (mkAdelicGL (r, a)).det), h_normalization, one_mul, prod_pow]
      _ ≤ (8 * (numInfPlaces E * s) * rootDiscr E) ^ (numInfPlaces E * s) *
          √(genIndex (mᴴ * m).det) := by
        grw [h_mink]
        gcongr
        norm_num

/-- Siegel's lemma, raised to the power `k + 1` with `k = #κ`, as a bound for one term of the height
zeta function. A subspace `T` of `E^κ` of codimension `s` is the hermitian orthogonal of `s` nonzero
vectors `X i` of `E^κ ∩ u Ô^κ` with `(d T)⁻¹ ^ (k + 1) ≤ ∏ (‖X i‖⁻¹ ^ (2 n) C)`, where
`n = f (k + 1)`, `C = (8 f k rd) ^ n`, `f` is the number of infinite places and `rd` the root
discriminant. -/
lemma exists_inv_sublatticeDiscriminant_pow_le_prod (u : Gf E κ) {T : Submodule E (κ → E)} {s : ℕ}
    (hs : Module.finrank E T + s = Fintype.card κ) :
    ∃ X : Matrix (Fin s) κ E,
      Xᵀᴴ.mulVecLin.ker = T ∧
      (∀ i : Fin s, X i ∈ ((stdSpace E κ).move (1, u)).baseLattice ∧ X i ≠ 0) ∧
      (sublatticeDiscriminant u.val.val_inv T ^ (Fintype.card κ + 1))⁻¹ ≤
        ∏ i : Fin s, ‖((stdSpace E κ).move (1, u)).archCoords (X i)‖⁻¹ ^
            (2 * (numInfPlaces E * (Fintype.card κ + 1))) *
          (8 * (numInfPlaces E * Fintype.card κ) * rootDiscr E) ^
            (numInfPlaces E * (Fintype.card κ + 1)) := by
  obtain ⟨X, h_ker, hX, h_siegel⟩ := siegel_lemma u hs
  refine ⟨X, h_ker, hX, ?_⟩
  set d : ℝ := sublatticeDiscriminant u.val.val_inv T
  set P : ℝ := ∏ i, ‖((stdSpace E κ).move (1, u)).archCoords (X i)‖
  set n : ℕ := numInfPlaces E * (card κ + 1) with hn
  set C : ℝ := (8 * (numInfPlaces E * card κ) * rootDiscr E) ^ n with hC
  have h_rootDiscr_nonneg : 0 ≤ rootDiscr E := (rootDiscr_pos E).le
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hP : 1 ≤ P := one_le_prod₀ fun i _ ↦ one_le_norm_archCoords u (hX i).left (hX i).right
  have h_pow : P ^ (2 * n) ≤ C ^ s * d ^ (card κ + 1) :=
    calc
      _ = (P ^ (2 * numInfPlaces E)) ^ (card κ + 1) := by rw [hn, ← pow_mul, mul_assoc]
      _ ≤ ((8 * (numInfPlaces E * card κ) * rootDiscr E) ^ (numInfPlaces E * s) * d) ^
          (card κ + 1) := by
        grw [h_siegel]
        gcongr
        omega
      _ = C ^ s * d ^ (card κ + 1) := by
        rw [hC, hn, mul_pow, ← pow_mul, ← pow_mul, mul_right_comm _ s]
  calc
    _ ≤ C ^ s / P ^ (2 * n) := by
      rw [le_div_iff₀' (by positivity)]
      exact mul_inv_le_of_le_mul₀ (by positivity) (by positivity) h_pow
    _ = _ := by simp [P, field, prod_pow, prod_mul_distrib]

omit [HasEnoughRootsOfUnity E 5040] in
/-- The nonzero vectors of the moved lattice have norms and mutual distances at least one.
For `f` infinite places, `k = #κ` and `n = f (k + 1)`, the exponent `2 n` exceeds the real dimension
`2 f k` by at least two. Their inverse norm powers are summable with sum at most `5 ^ (2 n)`. -/
private lemma summable_and_tsum_inv_norm_archCoords_le (u : Gf E κ) :
    let V := (stdSpace E κ).move (1, u)
    let L : Set (κ → E) := {x ∈ V.baseLattice | x ≠ 0}
    let n := numInfPlaces E * (card κ + 1)
    let w (x : L) := ‖V.archCoords x.val‖⁻¹ ^ (2 * n)
    Summable w ∧ ∑' x, w x ≤ 5 ^ (2 * n) := by
  intro V L n w
  have h_long (x : L) : 1 ≤ ‖V.archCoords x.val‖ :=
    one_le_norm_archCoords u x.property.left x.property.right
  have h_sep (x y : L) (hxy : x ≠ y) : 1 ≤ ‖V.archCoords x.val - V.archCoords y.val‖ := by
    simpa using h_long ⟨x - y,
      sub_mem x.property.left y.property.left, sub_ne_zero.2 (Subtype.coe_injective.ne hxy)⟩
  simpa only [w, div_one] using tsum_inv_pow_le_of_separated one_pos h_sep h_long (n := 2 * n)
    (by simp [n, finrank_real_of_complex, mul_add, NeZero.one_le])

/-- The height zeta function of the subspaces of codimension `s` converges at `k + 1`, `k = #κ`.
Then `∑ (d T)⁻¹ ^ (k + 1) ≤ (200 f k rd) ^ (f (k + 1) s)`, the sum over all subspaces `T` of `E^κ`
of codimension `s`. Here `rd` is the root discriminant of `E` and `f = numInfPlaces E` the number of
infinite places. -/
lemma tsum_sublatticeDiscriminant_inv_le (u : Gf E κ) (s : ℕ) :
    ∑' T : {T : Submodule E (κ → E) // Module.finrank E T + s = Fintype.card κ},
        ENNReal.ofReal (sublatticeDiscriminant u.val.val_inv T.val ^ (Fintype.card κ + 1))⁻¹ ≤
      ENNReal.ofReal
        ((200 * (numInfPlaces E * Fintype.card κ) * rootDiscr E) ^
          (numInfPlaces E * (Fintype.card κ + 1) * s)) := by
  -- By `siegel_lemma`, in the form `exists_inv_sublatticeDiscriminant_pow_le_prod`, each `T` is the
  -- orthogonal of a tuple `X` of nonzero lattice vectors whose weight bounds the term of `T`; the
  -- sum over tuples is a power of a sum over the lattice.
  let V : Space E κ 1 := (stdSpace E κ).move (1, u)
  let L : Set (κ → E) := {x ∈ V.baseLattice | x ≠ 0}
  let n : ℕ := numInfPlaces E * (card κ + 1)
  let C : ℝ := (8 * (numInfPlaces E * card κ) * rootDiscr E) ^ n
  let wt (x : L) : ℝ := ‖V.archCoords x.val‖⁻¹ ^ (2 * n) * C
  have h_rootDiscr_nonneg : 0 ≤ rootDiscr E := (rootDiscr_pos E).le
  have h_wt (x : L) : 0 ≤ wt x := by positivity
  -- Multiplying the lattice packing bound by the discriminant factor gives 200 = 5² · 8.
  obtain ⟨h_summable, h_packing⟩ := summable_and_tsum_inv_norm_archCoords_le u
  change _ ≤ 5 ^ (2 * n) at h_packing
  have h_sum : ∑' x, ENNReal.ofReal (wt x) ≤
      .ofReal ((200 * (numInfPlaces E * card κ) * rootDiscr E) ^ n) := by
    rw [← ofReal_tsum_of_nonneg h_wt (h_summable.mul_right C), tsum_mul_right]
    grw [h_packing, pow_mul, ← mul_pow]
    exact le_of_eq (by ring_nf)
  have h_term (T : {T : Submodule E (κ → E) // finrank E T + s = card κ}) :
      ∃ X : Fin s → L, (of fun i ↦ (X i).val)ᵀᴴ.mulVecLin.ker = T.val ∧
        (sublatticeDiscriminant u.val.val_inv T.val ^ (card κ + 1))⁻¹ ≤ ∏ i, wt (X i) := by
    obtain ⟨X, h_ker, hX, h_le⟩ := exists_inv_sublatticeDiscriminant_pow_le_prod u T.property
    exact ⟨fun i ↦ ⟨X i, hX i⟩, h_ker, h_le⟩
  choose tuple h_ker h_le using h_term
  -- A subspace is recovered from its tuple as the orthogonal.
  have h_inj : Function.Injective tuple := fun T T' h_eq ↦
    Subtype.ext (by rw [← h_ker T, ← h_ker T', h_eq])
  calc
    _ ≤ ∑' T, ∏ i, ENNReal.ofReal (wt (tuple T i)) := by
      gcongr with T
      grw [← ofReal_prod_of_nonneg fun i _ ↦ h_wt _, h_le]
    _ ≤ ∑' X : Fin s → L, ∏ i, ENNReal.ofReal (wt (X i)) :=
      tsum_comp_le_tsum_of_injective h_inj fun X : Fin s → L ↦ ∏ i, ENNReal.ofReal (wt (X i))
    _ = ∏ _ : Fin s, ∑' x, ENNReal.ofReal (wt x) := by
      rw [ENNReal.prod_tsum]
    _ ≤ _ := by grw [h_sum, Fin.prod_const, ← ofReal_pow (by positivity), ← pow_mul]

end SiegelLemma

end New.Filling

end
