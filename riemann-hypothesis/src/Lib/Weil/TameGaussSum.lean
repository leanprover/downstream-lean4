module

import TauCeti.NumberTheory.GaussSum.Local
public import Lib.Adelic.Adeles.LocalFactors
import Lib.Adelic.Hecke.ClassSums

/-!
# Tame local characters, integral frames and the local Gauss sum

`F` is a ring satisfying `New.SemilocalField`, modelled on a finite product of non-archimedean local
fields. Its integers are `O`, of volume one, and `ϖ` is a uniformiser. `New.invOnUnits χ` is `χ⁻¹`
on the units of `O` and zero elsewhere. `New.TameLocalChar χ` says that on `O`, `New.invOnUnits χ`
is a primitive character `η` of a finite ring `R` composed with a surjection `π` from `O` onto `R`
with kernel `ϖ O`. The file proves basic facts on such characters, introduces integral frames, and
shows that the Fourier transform of `New.invOnUnits χ` over `O` is γ·χ(ϖ t) when ϖ t is an integral
unit and zero otherwise, for some constant γ with ‖γ‖² = 1 / card R.

The quadratic Gauss sum that gives the product rule of the Weil representation at the finite places
is a different one; it is in `Lib.Weil.Construction.FiniteCocycle`.

## Main definitions and results

* `New.Exchange.IntegralFrame`: an integral basis in three blocks of columns `K, I, L` with its dual
  basis; `New.Exchange.IntegralFrame.blockRelations` lists the relations between the blocks.
* `New.Exchange.exists_local_gauss_sum`: the Fourier transform of the inverse of a tamely ramified
  character χ, cut off to the units, equal to γ·χ(ϖ t) when ϖ t is an integral unit and zero
  otherwise, for some γ with ‖γ‖² = 1 / card R.
* `New.Exchange.IntegralFrame.stdDatum`: the function x ↦ G(x (K I)) on integral matrices x, zero
  elsewhere.

Notions from other files:
* `New.SemilocalField`: Conditions met by a finite product of non-archimedean local fields: a
  locally compact ring with Haar measure, compact open subring O of volume one, a topologically
  nilpotent invertible ϖ in O, and `New.IsValuationPair O`.
* `New.HasIntegralConductor`: The additive character ψ is continuous and has conductor O: ψ is
  trivial on tO exactly when t lies in O.
* `New.IsIntegralUnit` x: x lies in O and has an inverse in O. `New.IsIntMatrix` O M: every entry of
  the matrix M lies in O.

## Relation to the literature

Known result: Gauss sums of a character of the determinant over matrix rings. Only one-dimensional
ramified characters are treated, and the exact value is not computed. For matrices over a finite
ring, the eigen-relation, the vanishing at singular index and the modulus are proved in another file
(`New.Exchange.exists_matrixFourier_eq_mul_inv_det`). This file proves the scalar case
over the integers of a product of local fields, with the modulus. Source: T. Kondo, On Gaussian sums
attached to the general linear groups over finite fields, J. Math. Soc. Japan 15 (1963) 244–255; for
the scalar case over finite rings, E. Lamprecht, Math. Nachr. 9 (1953), see K. Conrad, Gauss and
Jacobi sums on finite fields and Z/mZ, §4; for the local scalar case, Tate's thesis §2.5.

See also `Lib.Weil.MixedModel.ZeroTerm`.
-/

@[expose] public section

/-! ## First facts on tame local characters -/

namespace New.TameLocalChar

open SemilocalField

variable {F : Type} [SemilocalField F] {χ : MulChar F ℂ} [h : TameLocalChar χ]

/-- For a tame character χ and s in O, the function `invOnUnits χ` (χ⁻¹ on the units of O, zero
elsewhere) is unchanged by adding ϖ s: it is invariant under translation by ϖ O. -/
lemma invOnUnits_uniformizer_mul_add {s : F} (hs : s ∈ O) (x : F) :
    invOnUnits χ ((ϖ : Fˣ) * s + x) = invOnUnits χ x := by
  have h_mem : ((ϖ : Fˣ) : F) * s ∈ O := mul_mem ϖ_mem hs
  by_cases hx : x ∈ O
  · -- On `O` the function factors through the reduction `h.reduction`, which kills `ϖ * s`.
    have h_zero : h.reduction ⟨(ϖ : Fˣ) * s, h_mem⟩ = 0 :=
      (h.reduction_surjective_and_eq_zero_iff.right _).mpr (by simpa using hs)
    have h_factor : ∀ z : O, invOnUnits χ (z : F) = h.resChar (h.reduction z) :=
      h.isPrimitive_resChar_and_invOnUnits_eq.right
    calc
      _ = h.resChar (h.reduction (⟨(ϖ : Fˣ) * s, h_mem⟩ + ⟨x, hx⟩)) :=
        h_factor (⟨(ϖ : Fˣ) * s, h_mem⟩ + ⟨x, hx⟩)
      _ = invOnUnits χ x := by rw [map_add, h_zero, zero_add, ← h_factor]
  · -- Off `O` both sides vanish, since `ϖ * s + x` is not in `O` either.
    simp [invOnUnits, IsIntegralUnit, add_mem_cancel_left h_mem, hx]

/-- A tame character χ has absolute value 1 at every unit t of O. -/
lemma norm_eq_one {t : F} (ht : IsIntegralUnit t) : ‖χ t‖ = 1 := by
  -- `(χ t)⁻¹` is the value of `h.resChar` at a unit of the finite residue ring, so a root of unity.
  have h_inv_eq : (χ t)⁻¹ = h.resChar (h.reduction ⟨t, ht.left⟩) := by
    rw [← h.isPrimitive_resChar_and_invOnUnits_eq.right, invOnUnits, ite_eq_left ht]
  have h_unit : IsUnit (h.reduction ⟨t, ht.left⟩) := .map _ (isIntegralUnit_iff_isUnit.1 ht)
  have h_ord : IsOfFinOrder (χ t)⁻¹ := by
    rw [h_inv_eq]
    exact h.resChar.toMonoidHom.isOfFinOrder h_unit.isOfFinOrder
  simpa using h_ord.norm_eq_one

/-- For a tame character χ, the function `invOnUnits χ` (χ⁻¹ on the units of O, zero elsewhere) is
locally constant. -/
lemma isLocallyConstant_invOnUnits : IsLocallyConstant (invOnUnits χ) := by
  -- The function is unchanged by adding an element of `ϖ * O`, a neighbourhood of zero.
  have h_nhds : {y : F | ((ϖ⁻¹ : Fˣ) : F) * y ∈ O} ∈ nhds 0 :=
    (isOpen_O.preimage_of_continuous (f := fun y ↦ ((ϖ⁻¹ : Fˣ) : F) * y)).mem_nhds (by simp)
  refine isLocallyConstant_of_eventually_add (.mono h_nhds fun y hy x ↦ ?_)
  simpa [add_comm] using h.invOnUnits_uniformizer_mul_add hy x

end New.TameLocalChar

/-! ## Integral frames and the local Gauss sum -/

namespace New.Exchange

open Matrix MeasureTheory SemilocalField Fintype

attribute [local instance low] Fintype.ofFinite

/-- An integral invertible matrix over F cut into column blocks (K I L), with its integral inverse
cut into row blocks `dualK`, `dualI`, `dualL`; the blocks K and L have `p` columns, I has `n`. -/
structure IntegralFrame (F : Type*) [SemilocalField F] (m n p : Type) [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] where
  /-- The first block of columns of the basis. -/
  K : Matrix m p F
  /-- The last block of columns of the basis. -/
  L : Matrix m p F
  /-- The middle block of columns of the basis. -/
  I : Matrix m n F
  /-- The block of rows of the dual basis that is dual to `K`. -/
  dualK : Matrix p m F
  /-- The block of rows of the dual basis that is dual to `L`. -/
  dualL : Matrix p m F
  /-- The block of rows of the dual basis that is dual to `I`. -/
  dualI : Matrix n m F
  /-- The matrix `P` with column blocks `K, I, L` and the matrix `Q` with row blocks
  `dualK, dualI, dualL` have entries in `O` and are inverse to each other. -/
  isIntMatrix_and_mul_eq_one :
      let P : Matrix m (p ⊕ n ⊕ p) F := fromCols K (fromCols I L)
      let Q : Matrix (p ⊕ n ⊕ p) m F := fromRows dualK (fromRows dualI dualL)
      IsIntMatrix O P ∧ IsIntMatrix O Q ∧ P * Q = 1 ∧ Q * P = 1

-- `Type _` lets each declaration fix the universe of `F`: some need `Type`, others stay general.
variable {F : Type _} [SemilocalField F] {m n p a : Type} [Fintype m] [DecidableEq m] [Fintype n]

/-- Selecting rows of `M` and then multiplying by `N` selects the same rows of `M * N`. -/
@[simp] lemma submatrix_id_mul {c : Type*} (f : c → a) (M : Matrix a n F) (N : Matrix n p F) :
    M.submatrix f id * N = (M * N).submatrix f id := rfl

variable [DecidableEq n] [Fintype p] [DecidableEq p]

open scoped Classical in
/-- Dividing by `invOnUnits χ x` multiplies by `χ x` if `x` is a unit of `O`; otherwise it is a
division by zero, which gives zero. -/
lemma div_invOnUnits (χ : MulChar F ℂ) (γ : ℂ) (x : F) :
    γ / invOnUnits χ x = if IsIntegralUnit x then γ * χ x else 0 := by
  rw [invOnUnits]
  split_ifs <;> simp

/-- The kernel of the reduction map `hχ.reduction` of a tame local character is the principal
ideal generated by the uniformiser `ϖ`. -/
private lemma TameLocalChar.ker_reduction {χ : MulChar F ℂ} (hχ : TameLocalChar χ) :
    RingHom.ker hχ.reduction = Ideal.span {⟨((ϖ : Fˣ) : F), ϖ_mem⟩} := by
  ext x
  rw [RingHom.mem_ker, hχ.reduction_surjective_and_eq_zero_iff.2, Ideal.mem_span_singleton]
  refine ⟨fun hx ↦ ⟨⟨(ϖ : Fˣ)⁻¹.val * x.val, hx⟩, Subtype.ext (by simp [← mul_assoc])⟩, ?_⟩
  rintro ⟨y, rfl⟩
  simp [← mul_assoc, y.property]

open scoped Classical in
/-- The local Gauss sum. Let `F` be semilocal, with Haar measure giving `O` volume one. Let `χ` be
tame, that is, `χ⁻¹` on the units of `O` is the pullback of a primitive character of the finite
residue ring `R = O / ϖ`, and let `ψ` be a continuous additive character of conductor `O`, so that
`ψ` is trivial on `t O` exactly when `t ∈ O`. Then there is `γ` such that (a)
`‖γ‖ ^ 2 = (card R)⁻¹`, and (b) for every `t`, the integral over `O` of the product of
`invOnUnits χ x` (which is `χ⁻¹` on the units and `0` elsewhere) and `ψ (t x)` equals `γ χ(ϖ t)`
if `ϖ t` is a unit of `O`, and `0` otherwise.

The proof uses [Conrad, *Gauss and Jacobi sums on finite fields and Z/mZ*
(§4, Theorem 4.17)][conrad-gauss-jacobi]; [Conrad, *Gauss and Jacobi sums on finite fields and
Z/mZ* (§4, Lemma 4.16)][conrad-gauss-jacobi]. -/
lemma exists_local_gauss_sum {χ : MulChar F ℂ} (hχ : TameLocalChar χ) {ψ : AddChar F ℂ}
    (hψ : HasIntegralConductor ψ) :
    ∃ γ : ℂ,
      -- (a) the size of the Gauss sum
      ‖γ‖ ^ 2 = (Nat.card hχ.ResidueRing : ℝ)⁻¹ ∧
      -- (b) the Fourier transform of `invOnUnits χ` on the integers
      ∀ t : F,
        ∫ x : F in (O : Subring F), invOnUnits χ x * ψ (t * x) =
          if IsIntegralUnit ((ϖ : Fˣ) * t) then γ * χ ((ϖ : Fˣ) * t) else 0 := by
  have hker : RingHom.ker hχ.reduction = Ideal.span {⟨((ϖ : Fˣ) : F), ϖ_mem⟩} :=
    TameLocalChar.ker_reduction hχ
  obtain ⟨γ, hγ, h_int⟩ := TauCeti.exists_setIntegral_mul_addChar_eq (μ := volume) isOpen_O volume_O
    ϖ_mem hχ.reduction_surjective_and_eq_zero_iff.1 hker
    hχ.isPrimitive_resChar_and_invOnUnits_eq.1.exists_unit hψ.2
  refine ⟨γ, by rwa [Nat.card_eq_fintype_card], fun t ↦ ?_⟩
  rw [h_int (invOnUnits χ) hχ.isPrimitive_resChar_and_invOnUnits_eq.2 t]
  by_cases ht : ((ϖ : Fˣ) : F) * t ∈ O
  · simp only [ht, ↓reduceDIte, MulChar.inv_apply_eq_inv',
      ← hχ.isPrimitive_resChar_and_invOnUnits_eq.2, ← div_eq_mul_inv, div_invOnUnits]
  · simp [ht]

/-- The six blocks of an integral frame have entries in `O`, and each block of the dual basis
is a left inverse of its own block of the basis and vanishes on the other two. -/
structure IntegralFrame.BlockRelations (A : IntegralFrame F m n p) : Prop where
  /-- The block `dualL` has entries in `O`. -/
  isIntMatrix_dualL : IsIntMatrix O A.dualL
  /-- The block `dualI` has entries in `O`. -/
  isIntMatrix_dualI : IsIntMatrix O A.dualI
  /-- The block `K` has entries in `O`. -/
  isIntMatrix_K : IsIntMatrix O A.K
  /-- The block `L` has entries in `O`. -/
  isIntMatrix_L : IsIntMatrix O A.L
  /-- The block `dualK` has entries in `O`. -/
  isIntMatrix_dualK : IsIntMatrix O A.dualK
  /-- The block `I` has entries in `O`. -/
  isIntMatrix_I : IsIntMatrix O A.I
  /-- `dualK` is a left inverse of `K`. -/
  dualK_mul_K : A.dualK * A.K = 1
  /-- The rows of `dualI` vanish on the columns of `K`. -/
  dualI_mul_K : A.dualI * A.K = 0
  /-- The rows of `dualL` vanish on the columns of `K`. -/
  dualL_mul_K : A.dualL * A.K = 0
  /-- The rows of `dualK` vanish on the columns of `I`. -/
  dualK_mul_I : A.dualK * A.I = 0
  /-- `dualI` is a left inverse of `I`. -/
  dualI_mul_I : A.dualI * A.I = 1
  /-- The rows of `dualL` vanish on the columns of `I`. -/
  dualL_mul_I : A.dualL * A.I = 0
  /-- The rows of `dualK` vanish on the columns of `L`. -/
  dualK_mul_L : A.dualK * A.L = 0
  /-- The rows of `dualI` vanish on the columns of `L`. -/
  dualI_mul_L : A.dualI * A.L = 0
  /-- `dualL` is a left inverse of `L`. -/
  dualL_mul_L : A.dualL * A.L = 1

/-- The relations `New.Exchange.IntegralFrame.BlockRelations` hold in every integral frame: its six
blocks have entries in `O`, and each block of the dual basis is a left inverse of its own block
of the basis and vanishes on the other two. They are read off block by block from
`A.isIntMatrix_and_mul_eq_one`. -/
lemma IntegralFrame.blockRelations (A : IntegralFrame F m n p) : A.BlockRelations := by
  obtain ⟨hP, hQ, -, hQP⟩ := A.isIntMatrix_and_mul_eq_one
  simp only [IsIntMatrix, Sum.forall, fromCols_apply_inl, fromCols_apply_inr,
    fromRows_apply_inl, fromRows_apply_inr, forall_and] at hP hQ
  simp only [← Matrix.ext_iff, Sum.forall, fromRows_mul, mul_fromCols,
    fromRows_apply_inl, fromRows_apply_inr,
    fromCols_apply_inl, fromCols_apply_inr, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, ↓reduceIte, forall_and] at hQP
  constructor <;>
    first
    | exact fun i j ↦ by simp [hP, hQ]
    | exact ext fun i j ↦ by simp [Matrix.one_apply, hQP]

open scoped Classical in
/-- For an integral frame A with blocks K, I, L and a function G on `a × (p ⊕ n)` matrices, the
function of an `a × m` matrix x equal to G(x·(K I)) if x has entries in O and 0 otherwise. -/
noncomputable def IntegralFrame.stdDatum (A : IntegralFrame F m n p) (G : Matrix a (p ⊕ n) F → ℂ)
    (x : Matrix a m F) : ℂ :=
  if IsIntMatrix O x then G (x * A.K.fromCols A.I) else 0

end New.Exchange

/-!
## Multiplicativity of the character cut off to units

`New.invOnUnits_mul`: `New.invOnUnits χ` is multiplicative on `O`, since a product in `O` is a unit
exactly when both factors are.
-/

/-- For x and y in O, `invOnUnits χ (x y) = invOnUnits χ x * invOnUnits χ y`. -/
lemma New.invOnUnits_mul {F : Type} [V : SemilocalField F] {χ : MulChar F ℂ} {x y : F}
    (hx : x ∈ V.O) (hy : y ∈ V.O) :
    invOnUnits χ (x * y) = invOnUnits χ x * invOnUnits χ y := by
  classical
  -- A product in `O` is a unit of `O` exactly when both factors are.
  simp only [invOnUnits, isIntegralUnit_mul_iff hx hy, map_mul, mul_inv, ite_zero_mul_ite_zero]
