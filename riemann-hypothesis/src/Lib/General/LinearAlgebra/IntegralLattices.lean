module

import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.SmithNormalForm.ValuationPair
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.RepresentationTheory.HeckeAlgebra.GelfandTrick
public import Lib.Adelic.Hecke.Basic
public import Lib.General.Groups.BesselGroups
public import TauCeti.RingTheory.Valuation.Pair

/-!
# Integral matrices over subrings: Smith normal form, Gelfand's condition and lattices

This file studies matrices over a commutative ring `A` that are integral with respect to a subring
`R`. The model is the ring of integral adeles inside the finite adeles. `New.IsIntMatrix R M` says
that all entries of `M` lie in `R`. The property `New.IsValuationPair R` says that of two elements
of `A` one divides the other over `R`, piece by piece along an idempotent of `R`. The file also
defines column lattices and indices of lattices, and studies principal congruence subgroups of
unitary groups.

## Main definitions and results

* `New.IsValuationPair.smith_normal_form`: a square matrix over `A` is diagonalized by row and
  column operations over a subring `R` that satisfies `New.IsValuationPair`.
* `New.exists_invTransposeGL_inv_eq`: for such a subring `O` of `R`, `gᵀ` lies in the double coset
  `GL n O * g * GL n O`.
* `New.IsHeckeFunction.heckeFun_adjoint`, `New.IsHeckeFunction.heckeFun_comm`: adjoints and
  commutativity of Hecke operators for `K = GL n O`, with `O` a valuation subring of a field.
* `New.submoduleIndex`, `New.denomIndex`: the relative index of two `R`-modules, and the index of
  the denominator of `a`. An infinite index is read as `0`.
* `New.colLattice`, `New.preimageLattice`: the span of the columns of `M`, and the vectors `M` makes
  integral.
* `New.HasLeftInv`, `New.IsPrimitiveMatrix`: a matrix has a left inverse, or has both its entries
  and those of a left inverse in a specified subring.
* `New.colSpan`: the submodule spanned by the columns of a matrix.
* `New.unitaryLevel`: the principal congruence subgroup of the unitary group `New.U J`.

Notions from other files:
* `New.intGL n O`: for a subring `O` of `R`, the subgroup of `GL n R` of matrices that have,
  together with their inverse, all entries in `O`.
* `New.U J`: the unitary group of `J`, the `g` in `GL n R` with `gᴴ * J * g = J`.
* `New.heckeFun π K f`: the operator `∑ f g • π g`, summed over chosen representatives `g` of
  `G ⧸ K` (zero if infinitely many terms are nonzero).
* `New.IsHeckeFunction K f`: `f` is left and right `K`-invariant and supported on finitely many
  cosets `g K`.
* `New.levelSpace π K`: the vectors of the representation `π` that are fixed by `K`.

## Relation to the literature

Known result: Commutativity of the spherical Hecke algebra of GL_n. This file proves the case that
is used, by Gelfand's trick: over a valuation subring of a field the Hecke operators commute on
fixed vectors of a representation. Source: J. Tits, Reductive groups over local fields, Corvallis
1979, 3.3.3; T. Tamagawa, On the zeta functions of a division algebra, Ann. Math. 77 (1963)
387–405, §1, Lemma 10 and Thm 2 (pp. 392–393), commutativity stated at the start of §2 (p. 395);
there over a p-adic field or division algebra, and by induction on n rather than Gelfand's trick.

Part of a known result: the valuation pairs and integral matrices of this file are groundwork for
Witt's extension theorem for unimodular hermitian lattices and for the Iwasawa decomposition (see
`Lib.Adelic.Witt.IwasawaDecomposition`).
-/

@[expose] public section

noncomputable section

/-- A submatrix of a product can be computed by restricting the summation index to an injective
selection when every summand off its range vanishes. -/
lemma Matrix.submatrix_mul_of_eq_zero_outside {R m n k a b c : Type*}
    [AddCommMonoid R] [Mul R] [Fintype n] [Fintype b]
    (A : Matrix m n R) (B : Matrix n k R) (u : a → m) (e : b → n) (v : c → k)
    (he : Function.Injective e)
    (h_zero : ∀ i j t, t ∉ Set.range e → A (u i) t * B t (v j) = 0) :
    (A * B).submatrix u v = A.submatrix u e * B.submatrix e v := by
  ext i j
  exact (Fintype.sum_of_injective e he _ _ (h_zero i j) fun _ ↦ rfl).symm

/-!
## Generalised inverses and matrix factorisations over a field

* `New.exists_mul_add_mul_eq_one`: if the kernel of `x` lies in the column space of `y`, then
  `y * e + b * x = 1` for some matrices `e` and `b`.

`x.mulVecLin.range` is the column space of `x`.
-/

section GeneralizedInverse

open Matrix

variable {k l m n : Type*} [Field k] [Fintype n] {x : Matrix m n k}

/-- Let `f` be a linear map between vector spaces over a field. Then `f` has a generalised inverse:
a linear map `s` with f(s(f x)) = f x for all x. -/
lemma New.exists_generalized_inverse {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module k M]
    [Module k N] (f : M →ₗ[k] N) :
    ∃ s : N →ₗ[k] M, ∀ x : M, f (s (f x)) = f x := by
  -- extend a right inverse of `f`, viewed as a map onto its range, to all of `N`
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  obtain ⟨s, rfl⟩ := g.exists_extend
  exact ⟨s, fun x ↦ congrArg Subtype.val (LinearMap.congr_fun hg ⟨f x, x, rfl⟩)⟩

/-- Let `x` and `y` be matrices over a field. If the kernel of `x` lies in the column space of `y`,
then `y * e + b * x = 1` for some matrices `e` and `b`. -/
lemma New.exists_mul_add_mul_eq_one [Fintype l] [Fintype m] [DecidableEq n] {y : Matrix n l k}
    (h_range : x.mulVecLin.ker ≤ y.mulVecLin.range) :
    ∃ (e : Matrix l n k) (b : Matrix n m k), y * e + b * x = 1 := by
  classical
  -- Take a generalised inverse `b` of `x`. Then `v - b (x v)` is killed by `x`, so it lies in the
  -- column space of `y`; that is, the columns of `1 - b x` lie there.
  obtain ⟨b, hb⟩ : ∃ b : (m → k) →ₗ[k] n → k, ∀ v : n → k, x *ᵥ b (x *ᵥ v) = x *ᵥ v :=
    exists_generalized_inverse x.toLin'
  have h_ker (v : n → k) : v - b (x *ᵥ v) ∈ x.mulVecLin.ker := by simp [mulVec_sub, hb]
  obtain ⟨e, he⟩ : ∃ e : Matrix l n k, y * e = 1 - b.toMatrix' * x := by
    refine exists_mul_eq_of_range_le fun j ↦ ?_
    rw [← mulVec_single_one, sub_mulVec, one_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    exact h_range (h_ker (Pi.single j 1))
  exact ⟨e, b.toMatrix', add_eq_of_eq_sub he⟩

end GeneralizedInverse

/-!
## Valuation pairs and cutting along idempotents

Cutting along an idempotent `e` of `A` replaces a matrix `g` by `e g + (1 - e)`.
-/

namespace New

variable {A : Type*} [CommRing A] (R : Subring A) {n : Type*} [Fintype n] [DecidableEq n] {e : A}

/-- For all `a b : A` there is an idempotent `e` of `R` such that `a` and `b` are `R`-multiples of
`(1 - e) a + e b`. For a valuation ring take `e = 0` or `e = 1`. -/
abbrev IsValuationPair : Prop :=
  ∀ a b : A, ∃ e : R, e.val * e = e ∧ R ∙ a ⊔ R ∙ b ≤ R ∙ (a - e * (a - b))

variable {R} in
/-- The ambient-ring idempotence condition is equivalent to idempotence inside the subring. -/
lemma isValuationPair_iff : IsValuationPair R ↔ R.IsValuationPair := by
  simp only [IsValuationPair, Subring.isValuationPair_iff, IsIdempotentElem, Subtype.ext_iff,
    Subring.coe_mul]

/-- A valuation subring `O` of a field `F` satisfies `New.IsValuationPair`: of two elements of `F`
one is an `O`-multiple of the other. -/
lemma isValuationPair_valuationSubring {F : Type*} [Field F] (O : ValuationSubring F) :
    IsValuationPair O.toSubring :=
  isValuationPair_iff.mpr O.isValuationPair_toSubring

/-- If `R ⊆ A` satisfies `New.IsValuationPair`, so does `R` as a subring of itself. -/
lemma IsValuationPair.top : IsValuationPair R → IsValuationPair (⊤ : Subring R) :=
  fun hR ↦ isValuationPair_iff.mpr (isValuationPair_iff.mp hR).top_subring

/-- For an idempotent e of the commutative ring A, the endomorphism g ↦ e·g + (1−e)·1 of GL_n(A). -/
def cutGL (he : IsIdempotentElem e) : GL n A →* GL n A :=
  Units.map
    { toFun g := e • g + (1 - e) • 1
      map_one' := by simp
      map_mul' := by simp [he.eq, mul_add, add_mul, smul_smul, mul_sub, sub_mul] }

/-- For a self-adjoint idempotent e of A, the endomorphism g ↦ e·g + (1−e)·1 of the unitary group of
the identity form, the g in GL_n(A) with gᴴg = 1. -/
def U.cutAt (he : IsIdempotentElem e) [StarRing A] (hs : star e = e) :
    U (1 : Matrix n n A) →* U (1 : Matrix n n A) :=
  ((cutGL he).comp (U 1).subtype).codRestrict (U 1) <| by
    simp_all [Matrix.mem_unitaryGroupOf_iff, Matrix.star_eq_conjTranspose,
      cutGL, he.eq, mul_add, add_mul, smul_smul, mul_sub]

end New

/-! ## Smith normal form over valuation pairs -/

section Smith

open Matrix Submodule Fintype GeneralLinearGroup

/-- Smith normal form: if the subring `R` of `A` satisfies `New.IsValuationPair`, every square
matrix `y` over `A` is `k * diagonal d * k'`, where `d : n → A` and `k`, `k'` and their inverses
have entries in `R`. No divisibility among the entries of `d` is stated. -/
lemma New.IsValuationPair.smith_normal_form {A n : Type*} [CommRing A] {R : Subring A} [Fintype n]
    [DecidableEq n] (hR : IsValuationPair R) (y : Matrix n n A) :
    ∃ k ∈ intGL n R, ∃ k' ∈ intGL n R, ∃ d : n → A, y = k.val * diagonal d * k'.val := by
  simpa only [intGL, MonoidHom.mem_range, exists_exists_eq_and]
    using (isValuationPair_iff.mp hR).exists_eq_mul_diagonal_mul y

end Smith

/-!
## The inverse transpose and Gelfand's condition for GL_n at a place

The automorphism `g ↦ (gᵀ)⁻¹` of `GL n R`, written `transposeGL g⁻¹` (here `transposeGL g` is the
transpose `gᵀ` as an element of `GL n R`), preserves `GL n O`. When `O` satisfies
`New.IsValuationPair`, it sends `g⁻¹` into the double coset `GL n O * g * GL n O`. This is Gelfand's
condition for `K = GL n O`, where `O` is a valuation subring of a field.
-/

namespace New

open QuotientGroup Matrix Units

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] {O : Subring R}

/-- The automorphism g ↦ (gᵀ)⁻¹ of the group GL_n(R). -/
noncomputable def invTransposeGL : GL n R ≃* GL n R :=
  ⟨Equiv.mk (fun g ↦ transposeGL g⁻¹) (fun g ↦ transposeGL g⁻¹), by simp [← val_inj]⟩

/-- A matrix lies in `intGL n O` exactly when its transpose does. -/
lemma transposeGL_mem_intGL_iff (k : GL n R) : transposeGL k ∈ intGL n O ↔ k ∈ intGL n O := by
  rw [mem_intGL, mem_intGL]
  exact and_congr forall_comm forall_comm

/-- The inverse-transpose automorphism `invTransposeGL` evaluates to `(g⁻¹)ᵀ`. -/
lemma invTransposeGL_apply (g : GL n R) : invTransposeGL g = transposeGL g⁻¹ := rfl

/-- Inverse transpose inverts the determinant, viewed as a unit over any commutative ring. -/
lemma det_invTransposeGL (g : GL n R) : (invTransposeGL g).val.det = g.det⁻¹.val :=
  det_transpose _

/-- The inverse-transpose of `k` lies in `intGL n O` exactly when `k` does. -/
@[simp]
lemma invTransposeGL_mem_intGL (k : GL n R) : invTransposeGL k ∈ intGL n O ↔ k ∈ intGL n O := by
  rw [invTransposeGL_apply, transposeGL_mem_intGL_iff, inv_mem_iff]

/-- If `O ⊆ R` satisfies `New.IsValuationPair`, the transpose `invTransposeGL g⁻¹` of any
`g ∈ GL n R` is `(kᵀ)⁻¹ * g * k` for some `k` in the subgroup `intGL n O` of integral points. -/
lemma exists_invTransposeGL_inv_eq (hO : IsValuationPair O) (g : GL n R) :
    ∃ k ∈ intGL n O, invTransposeGL g⁻¹ = invTransposeGL k * g * k := by
  -- `invTransposeGL g⁻¹` is the transpose of `g`. In Smith normal form `g = k * d * l` with `d`
  -- diagonal, the transpose is `lᵀ * d * kᵀ = (lᵀ * k⁻¹) * g * (l⁻¹ * kᵀ)`, and `lᵀ * k⁻¹` is the
  -- inverse transpose of `l⁻¹ * kᵀ`.
  obtain ⟨k, hk, l, hl, d, h_smith⟩ := hO.smith_normal_form g.val
  refine ⟨l⁻¹ * transposeGL k, mul_mem (inv_mem hl) ((transposeGL_mem_intGL_iff k).2 hk),
    Units.ext ?_⟩
  simp [invTransposeGL, transposeGL, h_smith, mul_assoc, -coe_units_inv]

variable {A W W' F : Type*} [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] [Field F]
  {O : ValuationSubring F} {π : Representation A (GL n F) W} {π' : Representation A (GL n F) W'}
  {f f' : GL n F → A} {v : W}

/-! ### Gelfand's trick -/

/-- `IsHeckeFunction K f` implies Tau Ceti's `K.IsHeckeFunction f`. -/
private lemma IsHeckeFunction.toTauCeti {K : Subgroup (GL n F)} (hf : IsHeckeFunction K f) :
    K.IsHeckeFunction f :=
  Subgroup.isHeckeFunction_iff.2 ⟨hf.1, fun g k hk ↦ (hf.2 g k hk).symm⟩

/-- `heckeFun π K f v` agrees with Tau Ceti's `π.heckeOp K f v`. -/
private lemma heckeFun_eq_heckeOp {K : Subgroup (GL n F)} (hf : HasFiniteCosets K f) :
    heckeFun π K f v = π.heckeOp K f v := by
  rw [heckeFun_eq_sum_toFinset hf, Representation.heckeOp_def]
  exact (finsum_eq_sum_of_support_subset _ (s := hf.toFinset) fun q hq ↦
    hf.mem_toFinset.2 fun h0 ↦ hq (by simp [h0])).symm

/-- `invTransposeGL g⁻¹` lies in the double coset `K g K` for `K = GL n O`. -/
private lemma exists_invTransposeGL_inv_mem_doubleCoset (g : GL n F) :
    ∃ a ∈ intGL n O.toSubring, ∃ b ∈ intGL n O.toSubring, invTransposeGL g⁻¹ = a * g * b :=
  let ⟨k, hk, h⟩ := exists_invTransposeGL_inv_eq (isValuationPair_valuationSubring O) g
  ⟨invTransposeGL k, (invTransposeGL_mem_intGL k).2 hk, k, hk, h⟩

/-- Inversion followed by a scalar homomorphism preserves spherical Hecke functions. -/
lemma IsHeckeFunction.dual (hf : IsHeckeFunction (intGL n O.toSubring) f) (σ : A →+* A) :
    IsHeckeFunction (intGL n O.toSubring) (fun g ↦ σ (f g⁻¹)) := by
  have h := hf.toTauCeti.dual σ invTransposeGL exists_invTransposeGL_inv_mem_doubleCoset
  exact ⟨h.finite_support, fun g k hk ↦ ⟨h.mul_right g hk, h.mul_left g hk⟩⟩

/-- The adjoint of `f` is `g ↦ σ (f g⁻¹)`. Let `O` be a valuation subring of a field `F` and
`K = GL n O` in `GL n F`. Let `π`, `π'` be representations of `GL n F` over a commutative semiring
`A` on `W`, `W'`. For `f : GL n F → A`, `heckeFun π K f` is the operator `∑ f g • π g` over
representatives `g` of the cosets `g K`. Let `f` be left and right `K`-invariant and supported on
finitely many cosets `g K`. Let `B` be a `GL n F`-invariant pairing of `W` with `W'` that is
`σ`-semilinear in the first argument and linear in the second, and let `v`, `v'` be vectors fixed by
`K`. Then (a) `g ↦ σ (f g⁻¹)` is again left and right `K`-invariant and supported on finitely many
cosets, and (b) `B (heckeFun π K f v) v' = B v (heckeFun π' K (g ↦ σ (f g⁻¹)) v')`. -/
lemma IsHeckeFunction.heckeFun_adjoint (hf : IsHeckeFunction (intGL n O.toSubring) f) {σ : A →+* A}
    {Z : Type*} [AddCommMonoid Z] [Module A Z] (B : W →ₛₗ[σ] W' →ₗ[A] Z) {v' : W'}
    (hv : v ∈ levelSpace (A := A) π (intGL n O.toSubring))
    (hB : ∀ (g : GL n F) (x : W) (y : W'), B (π g x) (π' g y) = B x y)
    (hv' : v' ∈ levelSpace π' (intGL n O.toSubring)) :
    letI K : Subgroup (GL n F) := intGL n O.toSubring
    IsHeckeFunction K (fun g : GL n F ↦ σ (f g⁻¹)) ∧
      B (heckeFun π K f v) v' = B v (heckeFun π' K (fun g : GL n F ↦ σ (f g⁻¹)) v') := by
  have hdual := hf.dual σ
  refine ⟨hdual, ?_⟩
  rw [heckeFun_eq_heckeOp hf.1, heckeFun_eq_heckeOp hdual.1]
  exact hf.toTauCeti.heckeOp_adjoint invTransposeGL exists_invTransposeGL_inv_mem_doubleCoset B
    (fun k hk ↦ by simpa using hv ⟨k, hk⟩) (fun k hk ↦ by simpa using hv' ⟨k, hk⟩) hB

/-- Gelfand's trick. Let `O` be a valuation subring of a field `F`, `K = GL n O` in `GL n F`, and
`π` a representation of `GL n F` over a commutative semiring `A` on `W`. For `f : GL n F → A`,
`heckeFun π K f` is the operator `∑ f g • π g` over representatives `g` of the cosets `g K`. If `f`
and `f'` are left and right `K`-invariant and each is supported on finitely many cosets `g K`, then
their operators commute on every vector `v` fixed by `K`.

This is the commutativity of the spherical Hecke algebra (Gelfand, Satake) for `GL n` and
`K = GL n O`, stated for its action on `K`-fixed vectors. -/
lemma IsHeckeFunction.heckeFun_comm (hf : IsHeckeFunction (intGL n O.toSubring) f)
    (hf' : IsHeckeFunction (intGL n O.toSubring) f')
    (hv : v ∈ levelSpace (A := A) π (intGL n O.toSubring)) :
    letI T : (GL n F → A) → Module.End A W := heckeFun π (intGL n O.toSubring)
    T f (T f' v) = T f' (T f v) := by
  simp only [heckeFun_eq_heckeOp hf.1, heckeFun_eq_heckeOp hf'.1]
  exact hf.toTauCeti.heckeOp_comm hf'.toTauCeti (fun k hk ↦ by simpa using hv ⟨k, hk⟩)
    invTransposeGL exists_invTransposeGL_inv_mem_doubleCoset

end New

/-!
## Lattices over adelic pairs: indices, column lattices, unitary levels

* `New.IsAdelic`: the properties of `Ô ⊂ 𝔸f` that are used, as a class on `R ⊂ A`.
-/

section AdelicRingDefs

open Matrix

namespace New

variable {A : Type*} [CommRing A] (R : Subring A) {l m : Type*} {n : Type*} (M N : Matrix m n A)

/-! ### Integral vectors and matrices -/

/-- The R-module R^n of vectors in A^n with all entries in R. -/
def intVectors (n : Type*) : Submodule R (n → A) where
  carrier := {v : n → A | ∀ i : n, v i ∈ R}
  add_mem' := by aesop
  zero_mem' := by simp
  smul_mem' := by simp_all [mul_mem, R.smul_def]

/-- All entries of the matrix M lie in R. -/
def IsIntMatrix : Prop := ∀ (i : m) (j : n), M i j ∈ R

variable {R M N}

/-- The index of M ∩ M' in M', as additive groups (0 if infinite). -/
abbrev submoduleIndex (M M' : Submodule R (m → A)) : ℕ := M.toAddSubgroup.relIndex M'.toAddSubgroup

namespace IsIntMatrix

/-- If the entries of a matrix over `A` lie in the subring `R`, it is the image of a matrix over
`R` under the inclusion of coefficients. -/
lemma exists_integral_lift (hM : IsIntMatrix R M) :
    ∃ M₀ : Matrix m n R, M₀.map Subtype.val = M :=
  ⟨of fun i j ↦ ⟨M i j, hM i j⟩, rfl⟩

/-- The sum of two matrices with integral entries has integral entries. -/
lemma add (hM : IsIntMatrix R M) (hN : IsIntMatrix R N) : IsIntMatrix R (M + N) :=
  fun i j ↦ R.add_mem (hM i j) (hN i j)

/-- The difference of two matrices with integral entries has integral entries. -/
lemma sub (hM : IsIntMatrix R M) (hN : IsIntMatrix R N) : IsIntMatrix R (M - N) :=
  fun i j ↦ R.sub_mem (hM i j) (hN i j)

/-- A matrix with integral entries, multiplied by an element of `R`, has integral entries. -/
lemma smul {a : A} (ha : a ∈ R) (hM : IsIntMatrix R M) : IsIntMatrix R (a • M) :=
  fun i j ↦ R.mul_mem ha (hM i j)

/-- The transpose of a matrix with integral entries has integral entries. -/
lemma transpose (hM : IsIntMatrix R M) : IsIntMatrix R Mᵀ :=
  fun i j ↦ hM j i

/-- The identity matrix has integral entries. -/
lemma one [DecidableEq n] : IsIntMatrix R (1 : Matrix n n A) :=
  fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

end IsIntMatrix

/-- Let `R` be a subring of the commutative ring `A` and `g` a unit of `A`. An element `x` of `A` is
an `R`-multiple of `g` if and only if `g⁻¹ * x` lies in `R`. -/
lemma Filling.mem_span_unit_iff {g : Aˣ} {x : A} : x ∈ R ∙ g.val ↔ g⁻¹.val * x ∈ R := by
  simp [← g.inv_mul_eq_iff_eq_mul]

variable [Fintype n]

/-- A matrix with integral entries sends a vector with entries in `R` to a vector with entries
in `R`. -/
lemma IsIntMatrix.mulVec {v : n → A} (hM : IsIntMatrix R M) (hv : v ∈ intVectors R n) :
    M *ᵥ v ∈ intVectors R m :=
  fun i ↦ R.sum_mem fun j _ ↦ R.mul_mem (hM i j) (hv j)

/-- An integral row multiplied on the right by a matrix with entries in `R` has entries in `R`. -/
lemma IsIntMatrix.vecMul {M : Matrix n m A} {v : n → A} (hM : IsIntMatrix R M)
    (hv : v ∈ intVectors R n) : v ᵥ* M ∈ intVectors R m := by
  simpa only [mulVec_transpose] using hM.transpose.mulVec hv

/-- The product of two matrices with integral entries has integral entries. -/
lemma IsIntMatrix.mul {N : Matrix n l A} (hM : IsIntMatrix R M) (hN : IsIntMatrix R N) :
    IsIntMatrix R (M * N) :=
  fun i j ↦ hM.mulVec (v := N.col j) (fun k ↦ hN k j) i

/-- Right multiplication by an integral matrix with an integral right inverse preserves and
reflects integrality. -/
lemma IsIntMatrix.mul_right_iff [Fintype l] [DecidableEq n] {P : Matrix n l A} {Q : Matrix l n A}
    (hP : IsIntMatrix R P) (hQ : IsIntMatrix R Q) (hPQ : P * Q = 1) (M : Matrix m n A) :
    IsIntMatrix R (M * P) ↔ IsIntMatrix R M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul hP⟩
  simpa only [Matrix.mul_assoc, hPQ, Matrix.mul_one] using h.mul hQ

variable [DecidableEq n] (R M) (g : Aˣ) [StarRing A] [TopologicalSpace A]

/-- The subring R is stable under the involution of A. -/
class IsStarStable : Prop where
  /-- The conjugate of an element of `R` lies in `R`. -/
  star_mem {a : A} : a ∈ R → star a ∈ R

/-! ### Adelic pairs, indices, lattices and levels -/

/-- The properties of the pair Ô ⊂ 𝔸_f abstracted to R ⊂ A: R is open, compact and stable under
conjugation, locally a valuation ring, contains a skew element i with −i·i = 1 and an element of
trace 1, and −1 is a norm from R. -/
class IsAdelic (R : outParam (Subring A)) : Prop extends IsStarStable R where
  /-- `R` is open and compact in `A`. -/
  isOpen_isCompact : IsOpen (R : Set A) ∧ IsCompact (R : Set A)
  /-- Any two elements `a`, `b` of `A` are `R`-multiples of `(1 - e) * a + e * b` for some
  idempotent `e` of `R`, as in a product of valuation rings. -/
  isValuationPair : IsValuationPair R
  /-- Some `i ∈ R` has `-i * i = 1` and `star i = -i`, and some `τ ∈ R` has `τ + star τ = 1`. -/
  exists_skew_unit : ∃ i ∈ R, ∃ τ ∈ R, -i * i = 1 ∧ star i = -i ∧ τ + star τ = 1
  /-- `-1` is the norm `star c * c` of some `c ∈ R`. -/
  exists_norm_neg_one : ∃ c ∈ R, star c * c = -1

/-- The denominator of a: the index in R of the additive subgroup of the r ∈ R with ar ∈ R
(0 if infinite). -/
def denomIndex (a : A) : ℕ :=
  (R.toAddSubgroup.comap (AddMonoidHom.mulLeft a)).relIndex R.toAddSubgroup

/-- The R-module spanned by the columns of M. -/
def colLattice : Submodule R (m → A) := (intVectors R n).map (M.mulVecLin.restrictScalars R)

/-- The R-module of vectors v over A such that Mv has entries in R. -/
def preimageLattice : Submodule R (n → A) := (intVectors R m).comap (M.mulVecLin.restrictScalars R)

/-- The subgroup of the unitary group U(J) over A of elements lying in GL_n(R) and congruent to
1 modulo the unit g of A, that is, with g⁻¹(k − 1) integral. -/
def unitaryLevel (J : Matrix n n A) : Subgroup (U J) :=
  ((congruenceGL (R ∙ (g : A)) id).subgroupOf (U J)).copy
      {k : U J | k.val ∈ intGL n R ∧ IsIntMatrix R (g⁻¹ • ((k.val : Matrix n n A) - 1))} <| by
    ext k
    change k.val ∈ intGL n R ∧ (∀ i j : n, (g⁻¹ • ((k.val : Matrix n n A) - 1)) i j ∈ R) ↔
      k.val ∈ intGL n R ∧ ∀ i j : n, ((k.val : Matrix n n A) - 1) i j ∈ R ∙ (g : A)
    -- An entry `a` lies in `R ∙ g` if and only if `g⁻¹ * a ∈ R`.
    simp only [Filling.mem_span_unit_iff, Matrix.smul_apply, Units.smul_def, smul_eq_mul]

/-- The property of a square matrix T over A that it is hermitian and lies in GL_n(R). -/
def IsUnimodular (T : Matrix n n A) : Prop := Tᴴ = T ∧ ∃ u ∈ intGL n R, u.val = T

/-- The matrix J is hermitian and invertible. -/
class Floors.IsHermitianUnit (J : Matrix n n A) : Prop where
  /-- `J` is hermitian. -/
  conjTranspose_eq : Jᴴ = J
  /-- `J` is invertible. -/
  isUnit : IsUnit J

end New

end AdelicRingDefs

/-! ## Left invertible and primitive matrices -/

section PrimitiveMatrices

open Matrix

namespace New

variable {R n k : Type*} [DecidableEq k] [CommRing R] [Fintype n]
  (O : Subring R) (X : Matrix n k R)

/-- The n × k matrix X over R has a left inverse over R. -/
abbrev HasLeftInv : Prop := ∃ L : Matrix k n R, L * X = 1

/-- A matrix with a left inverse acts injectively on column vectors. -/
lemma HasLeftInv.injective_mulVec [Fintype k] {X : Matrix n k R} (hX : HasLeftInv X) :
    Function.Injective X.mulVec := by
  obtain ⟨L, hL⟩ := hX
  exact Function.LeftInverse.injective (g := L.mulVec) fun v ↦ by simp [hL]

/-- Applying a ring homomorphism entrywise preserves a matrix's left inverse. -/
lemma HasLeftInv.map {S : Type*} [CommRing S] {X : Matrix n k R} (hX : HasLeftInv X)
    (φ : R →+* S) : HasLeftInv (X.map φ) := by
  obtain ⟨L, hL⟩ := hX
  exact ⟨L.map φ, by rw [← Matrix.map_mul, hL, Matrix.map_one _ φ.map_zero φ.map_one]⟩

/-- If the image of `L` is a left inverse of the image of `X` under a local ring homomorphism,
then `L * X` is invertible. Multiplying `L` on the left by its inverse undoes `X`. -/
lemma HasLeftInv.of_map_mul_eq_one {S : Type*} [CommRing S] [Fintype k]
    (f : R →+* S) [IsLocalHom f] {X : Matrix n k R} (L : Matrix k n R)
    (h : L.map f * X.map f = 1) : HasLeftInv X := by
  have hu : IsUnit (L * X) := (Matrix.isUnit_map_iff f _).1 <| by
    rw [Matrix.map_mul, h]
    exact isUnit_one
  exact ⟨hu.unit⁻¹.val * L, by rw [Matrix.mul_assoc, hu.val_inv_mul]⟩

/-- A rectangular matrix has a left inverse exactly when its image under a surjective local ring
homomorphism does. Surjectivity lifts the entries of the proposed inverse. -/
lemma hasLeftInv_map_iff_of_surjective {S : Type*} [CommRing S] [Fintype k]
    (f : R →+* S) [IsLocalHom f] (hf : Function.Surjective f) {X : Matrix n k R} :
    HasLeftInv (X.map f) ↔ HasLeftInv X := by
  refine ⟨?_, fun h ↦ h.map f⟩
  rintro ⟨L, hL⟩
  obtain ⟨M, rfl⟩ := Matrix.map_surjective hf L
  exact HasLeftInv.of_map_mul_eq_one f M hL

/-- The submodule of R^n spanned by the columns of the matrix X. -/
abbrev colSpan [Fintype k] : Submodule R (n → R) := X.mulVecLin.range

/-- If `v` has a left inverse, the number of its columns is the dimension of their span. -/
lemma HasLeftInv.card_eq_finrank_colSpan {E : Type} [Field E] {σ τ : Type} [Fintype τ]
    [DecidableEq τ] [Fintype σ] {v : Matrix σ τ E} (h : HasLeftInv v) :
    Fintype.card τ = Module.finrank E (colSpan v) := by
  simp [v.mulVecLin.finrank_range_of_inj h.injective_mulVec]

/-- The product of two rectangular matrices with left inverses has a left inverse. -/
lemma HasLeftInv.mul {m : Type*} [Fintype k] [DecidableEq m] {X : Matrix n k R}
    {Y : Matrix k m R} (hX : HasLeftInv X) (hY : HasLeftInv Y) : HasLeftInv (X * Y) := by
  obtain ⟨L, hL⟩ := hX
  obtain ⟨M, hM⟩ := hY
  refine ⟨M * L, ?_⟩
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc L, hL, Matrix.one_mul, hM]

/-- If `Y * X` has a left inverse `L`, then `L * Y` is a left inverse of `X`. -/
lemma HasLeftInv.of_mul {l : Type*} [Fintype l] {Y : Matrix l n R} {X : Matrix n k R}
    (h : HasLeftInv (Y * X)) : HasLeftInv X := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L * Y, (Matrix.mul_assoc L Y X).trans hL⟩

/-- The matrix X has entries in the subring O and a left inverse with entries in O. -/
def IsPrimitiveMatrix : Prop := IsIntMatrix O X ∧ ∃ L : Matrix k n R, IsIntMatrix O L ∧ L * X = 1

/-- If `L` is an integral left inverse of `Y * X`, then `L * Y` is one of `X`. -/
lemma IsPrimitiveMatrix.of_mul {l : Type*} [Fintype l] {O : Subring R} {Y : Matrix l n R}
    {X : Matrix n k R} (h : IsPrimitiveMatrix O (Y * X)) (hY : IsIntMatrix O Y)
    (hX : IsIntMatrix O X) : IsPrimitiveMatrix O X := by
  obtain ⟨-, L, hL, hLX⟩ := h
  exact ⟨hX, L * Y, hL.mul hY, (Matrix.mul_assoc L Y X).trans hLX⟩

/-- A primitive matrix has a left inverse over the ambient ring. -/
lemma IsPrimitiveMatrix.hasLeftInv {O : Subring R} {X : Matrix n k R}
    (hX : IsPrimitiveMatrix O X) : HasLeftInv X :=
  hX.2.imp fun _ hL ↦ hL.2

/-- Selecting distinct columns preserves primitivity. The matching rows of an integral left
inverse give an integral left inverse of the selected columns. -/
lemma IsPrimitiveMatrix.submatrix_cols {j : Type*} [DecidableEq j] {O : Subring R}
    {X : Matrix n k R} (hX : IsPrimitiveMatrix O X) {p : j → k} (hp : Function.Injective p) :
    IsPrimitiveMatrix O (X.submatrix id p) := by
  obtain ⟨hX, L, hL, hLX⟩ := hX
  refine ⟨fun i t ↦ hX i (p t), L.submatrix p id, fun t i ↦ hL (p t) i, ?_⟩
  rw [← submatrix_mul L X p id p Function.bijective_id, hLX, submatrix_one p hp]

end New

end PrimitiveMatrices

namespace New

/-!
## Integral matrices, congruence subgroups of U(J), unimodular forms

`New.unitaryLevel R u J` is the group of integral isometries of `J` congruent to `1` modulo `u`. A
shape `𝔰` gives a number `ϱ` of hyperbolic planes and the index set of a middle space. For a Gram
matrix `T : 𝔰.Form A` of the middle space, `T.splitGram` is the Gram matrix of its orthogonal sum
with the `ϱ` planes.

* `New.IsUnimodular.mem_unitaryLevel`: let `J` be unimodular, let `R` be stable under the
  involution, and let `u` lie in `R`. Then the congruence alone gives membership in the level.
-/

section UnimodularForms

open Matrix BesselIndex

variable {A l n μ : Type*} [CommRing A] {R : Subring A} {M : Matrix l μ A}
  [Fintype n] [DecidableEq n] {𝔰 : Shape} {k : GL n A}

/-- An element of GL_n(R) has integral entries as a matrix. -/
lemma _root_.Membership.mem.isIntMatrix (hk : k ∈ intGL n R) : IsIntMatrix R k.val :=
  (mem_intGL.1 hk).1

/-- The inverse of an element of GL_n(R) has integral entries as a matrix. -/
lemma _root_.Membership.mem.isIntMatrix_inv (hk : k ∈ intGL n R) : IsIntMatrix R k⁻¹.val :=
  (inv_mem hk).isIntMatrix

/-- For `k` in GL_n(R), the vector `k w` has entries in `R` if and only if `w` has. -/
lemma mulVec_mem_intVectors_iff (hk : k ∈ intGL n R) {w : n → A} :
    k *ᵥ w ∈ intVectors R n ↔ w ∈ intVectors R n :=
  ⟨fun hw ↦ by simpa using hk.isIntMatrix_inv.mulVec hw, hk.isIntMatrix.mulVec⟩

/-- If `k` and its inverse have entries in `R`, the row `w k` is integral if and only if `w` is. -/
lemma vecMul_mem_intVectors_iff (hk : k ∈ intGL n R) {w : n → A} :
    w ᵥ* k.val ∈ intVectors R n ↔ w ∈ intVectors R n := by
  rw [← mulVec_transpose k.val w]
  exact mulVec_mem_intVectors_iff ((transposeGL_mem_intGL_iff k).2 hk)

variable {u : Aˣ} [StarRing A] {J : Matrix n n A} {T : 𝔰.Form A} {x : U J}

/-- If `R` is stable under the involution, the conjugate transpose of a matrix with entries in `R`
has entries in `R`. -/
lemma IsIntMatrix.conjTranspose [IsStarStable R] (hM : IsIntMatrix R M) : IsIntMatrix R Mᴴ :=
  fun i j ↦ IsStarStable.star_mem (hM j i)

/-- An isometry `x` of `J` lies in the principal congruence subgroup of level `u` if and only if
`x` lies in GL_n(R) and `u⁻¹ (x - 1)` has entries in `R`. -/
lemma mem_unitaryLevel_def :
    x ∈ unitaryLevel R u J ↔ x.val ∈ intGL n R ∧
      IsIntMatrix R (u⁻¹ • ((x.val : Matrix n n A) - 1)) := .rfl

/-- The integral points of U(J), the level `1`, normalise the principal congruence subgroup of U(J)
of level u. -/
lemma conj_mem_unitaryLevel {y : U J} (hy : y ∈ unitaryLevel R 1 J) (hx : x ∈ unitaryLevel R u J) :
    y * x * y⁻¹ ∈ unitaryLevel R u J := by
  obtain ⟨hy_int, -⟩ := mem_unitaryLevel_def.1 hy
  obtain ⟨hx_int, hx_cong⟩ := mem_unitaryLevel_def.1 hx
  refine mem_unitaryLevel_def.2 ⟨mul_mem (mul_mem hy_int hx_int) (inv_mem hy_int), ?_⟩
  -- `u⁻¹ • (y x y⁻¹ - 1)` is `y (u⁻¹ • (x - 1)) y⁻¹`, a product of integral matrices.
  simpa [Matrix.mul_sub, Matrix.sub_mul] using
    (hy_int.isIntMatrix.mul hx_cong).mul hy_int.isIntMatrix_inv

/-- Let `T.G` be the unitary group of `T.splitGram`, the Gram matrix `T` of a middle space with `ϱ`
hyperbolic planes added. Its basis indices (`SplitIndex`) are `ϱ` first, the middle and `ϱ` last
indices, graded by the natural number `level`. An element `x` lies in the Bessel unipotent group
`T.besselU` if and only if its entries `(i, j)` with `level j ≤ level i` are those of the identity
matrix. -/
lemma mem_besselU {x : T.G} :
    x ∈ T.besselU ↔
      ∀ i j : SplitIndex 𝔰.ϱ 𝔰.MiddleIndex, level j ≤ level i →
        x.val i j =
          (1 : Matrix (SplitIndex 𝔰.ϱ 𝔰.MiddleIndex) (SplitIndex 𝔰.ϱ 𝔰.MiddleIndex) A) i j :=
  .rfl

section

omit [StarRing A]

/-- The negative of a matrix with integral entries has integral entries. -/
lemma IsIntMatrix.neg (hM : IsIntMatrix R M) : IsIntMatrix R (-M) :=
  fun i j ↦ R.neg_mem (hM i j)

/-- Adding `ϱ` hyperbolic planes respects inverses: if `T'` is a right inverse of `T`, then
`T'.splitGram` is a right inverse of `T.splitGram`. -/
lemma splitGram_mul_splitGram_eq_one {T' : 𝔰.Form A} (h_inv : T * T' = 1) :
    T.splitGram * T'.splitGram = 1 := by
  simp [splitGram, Floors.hyperbolicGram_mul, h_inv]

/-- If the Gram matrix `T` of the middle space has entries in `R`, then so has the Gram matrix
`T.splitGram` with `ϱ` hyperbolic planes added: its entries are `0`, `1` or entries of `T`. -/
lemma IsIntMatrix.isInt_splitGram (hT : IsIntMatrix R T) : IsIntMatrix R T.splitGram := by
  aesop (add simp [IsIntMatrix, splitGram, Matrix.one_apply])

end

/-! ### Congruence subgroups and unimodular forms -/

/-- The principal congruence subgroup of level `1` is the group of isometries of `J` in GL_n(R). -/
lemma unitaryLevel_one : unitaryLevel R 1 J = (intGL n R).subgroupOf (U J) := by
  ext x
  simpa [mem_unitaryLevel_def, Subgroup.mem_subgroupOf] using fun hx ↦ hx.isIntMatrix.sub .one

namespace IsUnimodular

/-- A unimodular matrix has entries in `R`. -/
lemma isIntMatrix (hJ : IsUnimodular R J) : IsIntMatrix R J := by
  obtain ⟨-, g, hg, rfl⟩ := hJ
  exact hg.isIntMatrix

/-- A unimodular matrix (hermitian and in GL_n(R)) has a unit as determinant, and its inverse has
entries in `R`. -/
lemma isUnit_det_and_isIntMatrix_inv (hJ : IsUnimodular R J) :
    IsUnit J.det ∧ IsIntMatrix R J⁻¹ := by
  obtain ⟨-, g, hg, rfl⟩ := hJ
  exact ⟨isUnits_det_units g, by simpa using hg.isIntMatrix_inv⟩

/-- Let J be unimodular (hermitian and in GL_n(R)) over a conjugation-stable subring R, and let
u ∈ R be a unit of A. An isometry x of J with u⁻¹(x − 1) integral lies in the principal congruence
subgroup of level u. -/
lemma mem_unitaryLevel [IsStarStable R] (hJ : IsUnimodular R J) (hu : u.val ∈ R)
    (h_cong : IsIntMatrix R (u⁻¹ • ((x.val : Matrix n n A) - 1))) :
    x ∈ unitaryLevel R u J := by
  obtain ⟨hJ_det, hJ_inv⟩ := hJ.isUnit_det_and_isIntMatrix_inv
  have hx_int : IsIntMatrix R (x.val : Matrix n n A) := by
    simpa [← Units.smul_def] using (h_cong.smul hu).add .one
  refine mem_unitaryLevel_def.2 ⟨mem_intGL.2 ⟨hx_int, ?_⟩, h_cong⟩
  -- Since `x` is an isometry, its inverse is a product of integral matrices.
  rw [val_inv_of_mem_unitaryGroupOf ((isUnit_iff_isUnit_det J).2 hJ_det) x.property]
  exact (hJ_inv.mul hx_int.conjTranspose).mul hJ.isIntMatrix

/-- If the Gram matrix T of the middle space is unimodular (hermitian and invertible over the
subring R), then so is the Gram matrix `T.splitGram` of the space obtained by adding ϱ hyperbolic
planes. -/
lemma splitGram (hT : IsUnimodular R T) : IsUnimodular R T.splitGram := by
  obtain ⟨hT_herm, g, hg, rfl⟩ := hT
  -- The inverse of `splitGram g` is `splitGram` of the inverse of `g`.
  let g' : GL 𝔰.BesselIndex A :=
    ⟨Shape.Form.splitGram g.val, Shape.Form.splitGram g⁻¹.val,
      splitGram_mul_splitGram_eq_one g.mul_inv, splitGram_mul_splitGram_eq_one g.inv_mul⟩
  have hg' : g' ∈ intGL _ R :=
    mem_intGL.2 ⟨hg.isIntMatrix.isInt_splitGram, hg.isIntMatrix_inv.isInt_splitGram⟩
  refine ⟨?_, g', hg', rfl⟩
  simpa [New.splitGram, fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_fromCols_eq_fromRows_conjTranspose] using hT_herm

end IsUnimodular

end UnimodularForms

/-!
## Functions of integral matrices and column lattices

* `New.liftIntegralFn`: a function of matrices over `B`, pulled back along `π : R → B` to integral
  matrices over `A` and extended by zero.
* `New.liftIntegralFn_mul`: multiplying the argument on both sides by invertible matrices over `R`
  corresponds to multiplying the argument of the function by their images under `π`.
-/

section ColumnLattices

open Matrix

variable {A : Type*} [CommRing A] {R : Subring A} {m n : Type*} [Fintype n] {M : Matrix m n A}

open scoped Classical in
/-- For π : R → B, the ℂ-linear map sending a function f on matrices over B to the function on
matrices S over A that is f(πS) for S integral, else 0. -/
noncomputable def liftIntegralFn {B : Type*} (π : R → B) [Fintype m] :
    (Matrix m n B → ℂ) →ₗ[ℂ] Matrix m n A → ℂ :=
  IsLinearMap.mk'
    (fun (f : Matrix m n B → ℂ) (S : Matrix m n A) ↦
      if h : ∀ (i : m) (j : n), S i j ∈ R then f (of fun i j ↦ π ⟨S i j, h i j⟩) else 0)
    ⟨by aesop, by aesop⟩

/-- The lift of `f` along `π` takes the value `f (π M₀)` at a matrix `M₀` over `R`, viewed as a
matrix over `A`. -/
lemma liftIntegralFn_map_subtype {B : Type*} (π : R → B) [Fintype m] (f : Matrix m n B → ℂ)
    (M₀ : Matrix m n R) : liftIntegralFn π f (M₀.map R.subtype) = f (M₀.map π) :=
  dite_eq_left fun i j ↦ (M₀ i j).property

/-- The lift of `f` along `π` vanishes at a matrix with an entry outside `R`. -/
lemma liftIntegralFn_of_not_isIntMatrix {B : Type*} (π : R → B) [Fintype m]
    (f : Matrix m n B → ℂ) (hM : ¬IsIntMatrix R M) : liftIntegralFn π f M = 0 :=
  dite_eq_right hM

/-- If `R` is open in `A`, then `Rⁿ` is open in `Aⁿ` for the product topology. -/
lemma isOpen_intVectors [TopologicalSpace A] (hR : IsOpen (R : Set A)) :
    IsOpen (intVectors R n : Set (n → A)) := by
  -- `Rⁿ` is the product set of copies of `R`.
  simpa [intVectors, Set.pi] using isOpen_set_pi Set.finite_univ fun (_ : n) _ ↦ hR

/-- The `R`-span of the columns of `M` lies in every `R`-module that contains the columns. -/
lemma colLattice_le {L : Submodule R (m → A)} (h_col : ∀ j : n, M.col j ∈ L) :
    colLattice R M ≤ L := by
  rintro _ ⟨v, hv, rfl⟩
  -- `M *ᵥ v` is the combination of the columns of `M` with the coefficients `v j ∈ R`.
  have h_sum : M *ᵥ v = ∑ j : n, (⟨v j, hv j⟩ : R) • M.col j := by
    ext i
    simp [mulVec, dotProduct, R.smul_def, mul_comm]
  simpa [h_sum] using L.sum_mem fun j _ ↦ L.smul_mem ⟨v j, hv j⟩ (h_col j)

variable [DecidableEq n]

/-- If `M * a` is primitive, the vectors sent to integral vectors by `M` are exactly the
`R`-linear combinations of the columns of the square matrix `a`. -/
lemma IsPrimitiveMatrix.preimageLattice_eq_colLattice [Fintype m] {a : Matrix n n A}
    (h : IsPrimitiveMatrix R (M * a)) : preimageLattice R M = colLattice R a := by
  obtain ⟨h_int, l, hl_int, hl⟩ := h
  refine le_antisymm ?_ (colLattice_le h_int.transpose)
  -- Conversely, if `M v` is integral then `v = a (l M v)`, as `l * M` is inverse to `a`.
  intro v (hv : M *ᵥ v ∈ intVectors R m)
  have hv_int : l *ᵥ M *ᵥ v ∈ intVectors R n := hl_int.mulVec hv
  have h_inv : a * (l * M) = 1 := mul_eq_one_comm.1 (by rw [Matrix.mul_assoc, hl])
  exact ⟨l *ᵥ M *ᵥ v, hv_int, by simp [h_inv]⟩

/-- A primitive matrix has precisely the integral vectors as its preimage lattice. -/
lemma IsPrimitiveMatrix.preimageLattice_eq_intVectors [Fintype m] (h : IsPrimitiveMatrix R M) :
    preimageLattice R M = intVectors R n := by
  have h_one : IsPrimitiveMatrix R (M * (1 : Matrix n n A)) := by simpa using h
  rw [h_one.preimageLattice_eq_colLattice]
  ext v
  simp [colLattice]

/-- If `b M a` has entries in `R` for some `a` in GL_n(R) and `b` in GL_m(R), then so has
`M = b⁻¹ (b M a) a⁻¹`. -/
lemma IsIntMatrix.of_intGL_mul_mul [Fintype m] [DecidableEq m] {a : GL n A} {b : GL m A}
    (ha : a ∈ intGL n R) (hb : b ∈ intGL m R) (h_int : IsIntMatrix R (b.val * M * a.val)) :
    IsIntMatrix R M := by
  simpa [Matrix.mul_assoc, ← Matrix.mul_assoc b⁻¹.val, -coe_units_inv] using
    hb.isIntMatrix_inv.mul (h_int.mul ha.isIntMatrix_inv)

/-- For a ring homomorphism π : R → B, a ∈ GL_n(R), b ∈ GL_m(R) and an m × n matrix M over A, the
value of `New.liftIntegralFn` π f (the function that is f(πS) at integral S, else 0) at bMa equals
the value at M of the lift of S ↦ f(π(b)Sπ(a)). -/
lemma liftIntegralFn_mul {B : Type*} [CommRing B] (π : R →+* B) [Fintype m] [DecidableEq m]
    (f : Matrix m n B → ℂ) (a : GL n R) (b : GL m R) :
    liftIntegralFn π f ((b.map R.subtype).val * M * (a.map R.subtype).val) =
      liftIntegralFn π (fun S : Matrix m n B ↦ f ((b.map π).val * S * (a.map π).val)) M := by
  by_cases hM : IsIntMatrix R M
  · -- An integral `M` comes from a matrix over `R`, and both `R.subtype` and `π` respect products.
    obtain ⟨M₀, rfl⟩ : ∃ M₀ : Matrix m n R, M₀.map R.subtype = M := hM.exists_integral_lift
    simp only [GeneralLinearGroup.val_map_apply, ← Matrix.map_mul, liftIntegralFn_map_subtype]
  · -- If `M` is not integral, neither is `b M a`, so both sides are `0`.
    rw [liftIntegralFn_of_not_isIntMatrix π _ hM, liftIntegralFn_of_not_isIntMatrix π _]
    exact fun h_int ↦ hM (h_int.of_intGL_mul_mul ⟨a, rfl⟩ ⟨b, rfl⟩)

omit [Fintype n] in
/-- The standard basis vector `Pi.single j 1` has entries in `R`. -/
lemma single_mem_intVectors (j : n) : Pi.single j 1 ∈ intVectors R n :=
  fun i ↦ by by_cases hij : i = j <;> simp [hij]

omit [DecidableEq n] in
/-- Each column of `M` lies in the column lattice of `M`. -/
lemma col_mem_colLattice (j : n) : M.col j ∈ colLattice R M := by
  classical
  exact ⟨Pi.single j 1, single_mem_intVectors j, by simp⟩

omit [DecidableEq n] in
/-- The column lattice is the span of the columns over the subring. -/
lemma colLattice_eq_span : colLattice R M = Submodule.span R (Set.range M.col) := by
  classical
  exact le_antisymm (colLattice_le fun j ↦ Submodule.subset_span ⟨j, rfl⟩)
    (Submodule.span_le.2 (Set.range_subset_iff.2 col_mem_colLattice))

omit [DecidableEq n] in
/-- If the lattice of the columns of `C` lies in that of the columns of `B`, then `C = B U` for
some matrix `U` with entries in `R`. -/
lemma exists_isIntMatrix_mul_eq {l : Type*} [Fintype l] {B : Matrix m n A} {C : Matrix m l A}
    (h_le : colLattice R C ≤ colLattice R B) :
    ∃ U : Matrix n l A, IsIntMatrix R U ∧ B * U = C := by
  classical
  rw [colLattice_eq_span, colLattice_eq_span] at h_le
  obtain ⟨U, hU⟩ := Matrix.exists_mul_map_eq_of_span_le h_le
  exact ⟨U.map R.subtype, fun i j ↦ (U i j).property, hU⟩

omit [DecidableEq n] in
/-- If `B` is block upper triangular for a linear order `wt`, `i` is the only index of its weight,
and `v` vanishes at every index of strictly higher weight, then `(B *ᵥ v) i = B i i * v i`. -/
private lemma mulVec_apply_of_blockTriangular {α : Type*} [LinearOrder α] {wt : n → α}
    {B : Matrix n n A} (hB : B.BlockTriangular wt) {i : n} (hi : ∀ j, wt j = wt i → j = i)
    {v : n → A} (hv : ∀ j, wt i < wt j → v j = 0) :
    (B *ᵥ v) i = B i i * v i := by
  refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)
  obtain h_lt | h_gt := lt_or_gt_of_ne (mt (hi j) hj)
  · exact mul_eq_zero_of_left (hB h_lt) _
  · exact mul_eq_zero_of_right _ (hv j h_gt)

/-- If `i` is the only index of its weight in a block upper triangular basis `b`, its diagonal
entry `c = b i i` is a unit. The `i`-th coordinates of column lattice vectors which vanish in
higher weights are exactly the multiples of `c` by elements of the subring `R`. -/
lemma exists_unit_leadingCoord_colLattice {α : Type*} [LinearOrder α] {wt : n → α}
    {b : GL n A} (hb : b.val.BlockTriangular wt) (i : n) (hi : ∀ j, wt j = wt i → j = i) :
    ∃ c : Aˣ, c.val = b.val i i ∧ ∀ t : A,
      (∃ v ∈ colLattice R b.val, (∀ j, wt i < wt j → v j = 0) ∧ v i = t) ↔
        c⁻¹.val * t ∈ R := by
  have h_col (j : n) (hj : wt i < wt j) : b.val j i = 0 := hb hj
  have h_inv : b⁻¹.val.BlockTriangular wt := by
    simpa using blockTriangular_inv_of_blockTriangular hb
  -- On the filtered lattice the inverse basis reads this coordinate from its diagonal.
  have h_row (v : n → A) (hv : ∀ j, wt i < wt j → v j = 0) :
      (b⁻¹.val *ᵥ v) i = b⁻¹.val i i * v i :=
    mulVec_apply_of_blockTriangular h_inv hi hv
  have h_unit : b.val i i * b⁻¹.val i i = 1 := by
    have h_one : (b⁻¹.val * b.val) i i = b⁻¹.val i i * b.val i i := h_row (b.val.col i) h_col
    rw [mul_comm, ← h_one, Units.inv_mul, one_apply_eq]
  let c : Aˣ := .mkOfMulEqOne (b.val i i) (b⁻¹.val i i) h_unit
  refine ⟨c, rfl, fun t ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨v, ⟨w, hw, heq⟩, hv, rfl⟩
    change b.val *ᵥ w = v at heq
    have h_coeff : b⁻¹.val *ᵥ v = w := by simp [← heq, mulVec_mulVec]
    change b⁻¹.val i i * v i ∈ R
    rw [← h_row v hv, h_coeff]
    exact hw i
  · intro ht
    -- A multiple of the i-th basis column realizes every allowed coordinate.
    refine ⟨(c⁻¹.val * t) • b.val.col i, ?_, fun j hj ↦ by simp [h_col j hj], ?_⟩
    · exact (colLattice R b.val).smul_mem (⟨c⁻¹.val * t, ht⟩ : R) (col_mem_colLattice i)
    · change c⁻¹.val * t * c.val = t
      rw [mul_right_comm, Units.inv_mul, one_mul]

end ColumnLattices

end New

/-!
## A duality step for common vectors of two flags

`New.exists_mulVec_eq_of_annihilator`: a duality statement. If every linear form that kills certain
columns of two matrices `P`, `P'` takes the same value on `P X` and `P' Y`, then `X` and `Y` can be
changed in the coordinates of those columns so that the two vectors become equal. It is used to pass
from a vector common to two flags at one level to a common vector one level higher.
-/

section ClimbStep

open Matrix Submodule Pi

/-- Let `s`, `s'` be sets of column indices. Suppose that every row vector `l` such that `l P`
vanishes on `s` and `l P'` vanishes on `s'` has `l P X = l P' Y`. Then `P x = P' y` for some `x`
equal to `X` outside `s` and some `y` equal to `Y` outside `s'`. -/
lemma New.exists_mulVec_eq_of_annihilator {F ι α : Type*} [Field F] [Fintype ι] [Fintype α]
    (P P' : Matrix ι α F) (s s' : Set α) (X Y : α → F)
    (h_agree : ∀ l : ι → F,
      (∀ b ∈ s, (l ᵥ* P) b = 0) → (∀ b ∈ s', (l ᵥ* P') b = 0) → l ᵥ* P ⬝ᵥ X = l ᵥ* P' ⬝ᵥ Y) :
    ∃ x y : α → F, P *ᵥ x = P' *ᵥ y ∧
      (∀ b : α, b ∉ s → x b = X b) ∧ ∀ b : α, b ∉ s' → y b = Y b := by
  classical
  -- By duality `P *ᵥ X - P' *ᵥ Y` lies in the span `W` of the columns of `P` in `s` and of `P'` in
  -- `s'`: otherwise a linear form killing `W` would separate `P *ᵥ X` from `P' *ᵥ Y`. Here `W` is
  -- written as the space of the `P' *ᵥ u - P *ᵥ v` with `u` zero off `s'` and `v` zero off `s`.
  let W : Submodule F (ι → F) :=
    map (P'.toLin'.coprod (-P).toLin') ((spanSubset F s').prod (spanSubset F s))
  have h_mem : P *ᵥ X - P' *ᵥ Y ∈ W := by
    by_contra h_not
    obtain ⟨f, hf_ne, hf_ker⟩ := exists_le_ker_of_notMem h_not
    -- The form `f` is the product with a row vector `l`.
    obtain ⟨l, rfl⟩ := (dotProductEquiv F ι).surjective f
    obtain ⟨hl', hl⟩ : (∀ b ∈ s', (l ᵥ* P') b = 0) ∧ ∀ b ∈ s, (l ᵥ* P) b = 0 := by
      simpa [W, map_span_le, spanSubset, dotProduct_mulVec] using hf_ker
    exact hf_ne (by simpa [dotProduct_mulVec, sub_eq_zero] using h_agree l hl hl')
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, huv⟩ := h_mem
  have hu_zero : ∀ b ∉ s', u b = 0 := mem_spanSubset_iff.1 hu
  have hv_zero : ∀ b ∉ s, v b = 0 := mem_spanSubset_iff.1 hv
  replace huv : P' *ᵥ u - P *ᵥ v = P *ᵥ X - P' *ᵥ Y := by simpa [sub_eq_add_neg] using huv
  refine ⟨v + X, u + Y, ?_, fun b hb ↦ by simp [hv_zero b hb], fun b hb ↦ by simp [hu_zero b hb]⟩
  simp only [mulVec_add]
  linear_combination -huv

end ClimbStep

end
