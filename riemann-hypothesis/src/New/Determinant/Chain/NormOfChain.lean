module

public import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Algebra.Order.Star.Real
public import TauCeti.Analysis.InnerProductSpace.ArrowTriangle.Basic
public import New.Spanning.Multiplicities.EqualMultiplicities
public import New.Determinant.Chain.Moduli
public import New.Determinant.Chain.TriangleLifts
public import New.Determinant.Chain.TriangleNorms
public import New.UpperBound.Objects.RowChain
import Lib.PadicComparison.Descent.TestCategory
import New.Determinant.Chain.ChainNorms

/-!
# The volume of ι on the target forms as a product of volumes of theta lifts

The volume of a linear map `u` between finite-dimensional Hilbert spaces is
`det (u* u) = u.normDet ^ 2`. For data `D`, the good forms (`New.Data.goodForms`) are the image of
the idempotent `New.Data.e₀`, and the target forms are the good forms on `Y₀`. `D.goodLift ϑ j` is
the restriction of the lift `D.singleLift ϑ j` to the good forms on `W_j`; its range is the space of
lifts.

* `New.Data.liftDeterminant`, `New.Data.chainDeterminant`: the volumes of the lift on the good forms
  and of `ι` on the target forms.
* `New.Data.exists_normDet_goodLift_sq_eq`: the volume of one lift in terms of the determinant on
  the target forms of the series of Rallis' formula.
* `New.Data.exists_adjoint_chain_comp_eq_smul_rallisProduct`: on the target forms `ι* ι` is the
  product `New.Data.rallisProduct` of these series times `c_Q ^ m`, up to a factor `c ϑ`, where the
  absolute value of `c ϑ` is a product of ratios of Hecke values, a power of the norm of the modulus
  of `ϑ` and a positive constant.
* `New.Data.exists_div_chainDeterminant_one_eq`: the resulting formula for
  `chainDeterminant ϑ / chainDeterminant 1`;
  `New.Data.exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq` joins it with the
  positivity of the volumes.
* `New.Data.range_goodLift_le`: the space of lifts is spanned by lifts of good eigenforms.

Notions from other files:
* `New.Data.MFoldTwist`: a twist `ϑ` whose first `m` powers are twists.
* `New.Data.principalForms`: the forms of the fixed parameter on a space that are fixed by the
  principal level at the chosen places.
* `New.Data.singleLift`: the lift from principal forms on `W_j` to algebraic forms on `V_j`.
* `New.DescentPair.twistFactor`: the constant `c_Q` in the norm of one lift.
* `New.Data.lowerChainAtLevel`: the map `ι` from forms of principal level on `Y₀` to algebraic forms
  on `Y_m` of the last level of the twist.
* `New.Data.HasAbsUpToNormPower`: `D.HasAbsUpToNormPower c f` says that `‖c ϑ‖²` is `(f ϑ)²` times a
  constant, possibly zero, and a fixed integral power of the norm of the modulus of `ϑ`.
* `New.Data.quotientRatio`: `D.quotientRatio i j ϑ` is the product of the ratios of Hecke values of
  `D.untwistedLiftChar j / D.untwistedLiftChar i` at the twist `ϑ ^ (j - i)`.

## Relation to the literature

See `New.Determinant.Chain.ChainNorms` for related work.
-/

@[expose] public section

noncomputable section

namespace New.Data

open TauCeti.ArrowTriangle

open Finset LinearMap Module

section

variable {P : Parameters} (D : Data P)

/-- Let `u : U →ₗ[ℂ] V` be a linear map between finite-dimensional complex inner product spaces `U`
and `V`, and `S` an endomorphism of `U` with `⟪u x, u y⟫ = a ⟪x, S y⟫` for all `x`, `y`. Then
`u.normDet ^ 2`, the volume det(u* u), equals `a ^ finrank ℂ U * S.det`. -/
lemma _root_.New.normDet_sq_eq_pow_mul_det {U V : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [Module.Finite ℂ U] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [Module.Finite ℂ V] (u : U →ₗ[ℂ] V) (S : End ℂ U) {a : ℂ}
    (h_gram : ∀ x y : U, inner ℂ (u x) (u y) = a * inner ℂ x (S y)) :
    u.normDet ^ 2 = a ^ finrank ℂ U * S.det := by
  -- The hypothesis says `u* u = a S`; take determinants, using `det (u* u) = normDet u ^ 2`.
  have h_adjoint_comp : u.adjoint ∘ₗ u = a • S :=
    ext fun y ↦ ext_inner_left ℂ fun x ↦ by simp [adjoint_inner_right, inner_smul_right, h_gram]
  simpa [← normDet_sq] using congrArg LinearMap.det h_adjoint_comp

/-- The volume `liftDeterminant ϑ j` = det(u* u) = `u.normDet ^ 2` of the lift u = `singleLift` at
`j` for the twist ϑ^j, restricted to the good forms on U(W_j) (`New.Data.goodLift`). -/
def liftDeterminant (ϑ : D.MFoldTwist) (j : ℕ) : ℂ := ((D.goodLift (ϑ.pow j) j).normDet : ℂ) ^ 2

/-- For `1 ≤ j ≤ m` and every tame character `ϑ`, the volume `det(u* u) = u.normDet ^ 2` is
positive, where `u` is the lift from `W_j` for `ϑ`, restricted to the good forms: the lift is
injective. -/
theorem normDet_goodLift_sq_pos (ϑ : D.TameChar) (j : D.LiftIndex) :
    0 < (D.goodLift ϑ j).normDet ^ 2 := by
  rw [sq_pos_iff, Ne, normDet_eq_zero_iff_ker_ne_bot, not_not, ker_eq_bot]
  exact (D.singleLift_injective ϑ).comp (Submodule.injective_subtype _)

open scoped ComplexOrder in
/-- For `1 ≤ j ≤ m` the volume of the lift from `W_j` for the twist `ϑ ^ j`, restricted to the good
forms, is a positive real number. -/
theorem liftDeterminant_pos (ϑ : D.MFoldTwist) (j : D.LiftIndex) : 0 < D.liftDeterminant ϑ j := by
  rw [liftDeterminant]
  exact_mod_cast D.normDet_goodLift_sq_pos (ϑ.pow j) j

/-- The map ι_ϑ (`New.Data.lowerChainAtLevel`) restricted to the target forms, that is to the good
forms on Y₀. It takes values in the algebraic forms on Y_m whose weight has `columnsY` columns of
each height and last entry `lastEntry m`, and whose level is given by `lastResidueLevel` (trivial at
the chosen places, block upper triangular at the places of the twist) with the character
`lastLevelChar` made of the tame characters of the lifts on the diagonal blocks. -/
abbrev Θ (ϑ : D.MFoldTwist) :
    D.targetForms →ₗ[ℂ] (D.levelPlaces ϑ.toTameChar).LevelForm (lastResidueLevel ϑ.toTameChar)
      (lastLevelChar ϑ.toTameChar) D.columnsY (D.lastEntry D.m) :=
        D.lowerChainAtLevel ϑ ∘ₗ D.targetForms.subtype

/-- The volume `chainDeterminant ϑ` = det(u*u) of u = ι_ϑ (`New.Data.lowerChainAtLevel`), the map
from forms of principal level on Y₀ to forms on Y_m, restricted to the target forms (the good forms
on Y₀). -/
def chainDeterminant (ϑ : D.MFoldTwist) : ℂ := ((D.Θ ϑ).normDet : ℂ) ^ 2

open scoped ComplexOrder in
/-- For every m-fold twist `ϑ : D.MFoldTwist`, `D.chainDeterminant ϑ` is a positive real number.
This is the volume det(u* u) of the map u = ι_ϑ from forms on Y₀ to forms on Y_m, restricted to the
target forms. So this map is injective. -/
theorem chainDeterminant_pos (ϑ : D.MFoldTwist) : 0 < D.chainDeterminant ϑ := by
  rw [chainDeterminant, ← Complex.ofReal_pow, Complex.zero_lt_real, sq_pos_iff, Ne,
    normDet_eq_zero_iff_ker_ne_bot, not_not, ker_eq_bot]
  exact (D.lowerChainAtLevel_injective ϑ).comp D.targetForms.injective_subtype

/-- For `j : D.LiftIndex`, so `1 ≤ j ≤ m`, there is a constant `A ≠ 0` with the following property.
For every tame character `ϑ`, let `u = D.goodLift ϑ j` be the lift `singleLift` restricted to the
good forms on `W_j = D.spaceW j`. Then its volume `normDet ^ 2 = det(u* u)` is `(A c_Q) ^ targetDim`
times a determinant, where `targetDim` is the dimension of the target forms. That determinant is the
one of `rallisOnGood`, the series of Rallis' formula for the `j`-th lift for `ϑ`, acting as a
spherical Hecke operator on the target forms, the good forms on `Y₀ = D.spaceY 0`. Here `c_Q` is the
constant `New.DescentPair.twistFactor` of `D.descentPair ϑ j`, the pair of spaces and the data of
that lift. -/
lemma exists_normDet_goodLift_sq_eq (j : D.LiftIndex) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ ϑ : D.TameChar,
      ((D.goodLift ϑ j).normDet : ℂ) ^ 2 =
        (A * (D.descentPair ϑ j).twistFactor) ^ D.targetDim *
          (D.rallisOnGood (D.spaceY 0) ϑ j).det := by
  obtain ⟨A, hA, h_norm⟩ := D.exists_adjoint_singleLift_comp_eq j
  refine ⟨A, hA, fun ϑ ↦ ?_⟩
  -- The series has the same determinant on the target forms and on the good forms on `W_j`.
  rw [D.targetDim_eq_finrank_goodForms_spaceW j, D.det_rallisOnGood_eq (D.spaceY 0) (D.spaceW j)]
  refine normDet_sq_eq_pow_mul_det _ _ fun x y ↦ ?_
  calc inner ℂ (D.goodLift ϑ j x) (D.goodLift ϑ j y)
      = inner ℂ x.val (((D.singleLift ϑ j).adjoint ∘ₗ D.singleLift ϑ j) y.val) :=
        (adjoint_inner_right (D.singleLift ϑ j) x.val (D.singleLift ϑ j y.val)).symm
    _ = A * (D.descentPair ϑ j).twistFactor * inner ℂ x (D.rallisOnGood (D.spaceW j) ϑ j y) := by
        rw [h_norm, LinearMap.smul_apply, inner_smul_right]
        rfl

/-- The product, in the order `j = 1, …, m`, of the operators `rallisOnGood` on the target forms for
the twists `ϑ ^ j` and the indices `j`. The `j`-th one is the series of Rallis' formula for the
`j`-th lift at `ϑ ^ j`, which acts as a spherical Hecke operator. -/
def rallisProduct (ϑ : D.MFoldTwist) : End ℂ D.targetForms :=
  ((List.range D.m).map fun i : ℕ ↦ D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1)).prod

/-- The `i`-th Rallis operator on `D.targetForms` for the twist `ϑ ^ (i + 1)`, divided by the number
of matrices modulo `D.twistModulus ϑ 1` indexed by `D.Y 1 × D.RowIndex`. -/
private def scaledRallisFactor (ϑ : D.MFoldTwist) (i : ℕ) : End ℂ D.targetForms :=
  (D.matrixCount ϑ : ℂ)⁻¹ • D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1)

/-- By Rallis' formula, the Gram form of the first lift in place `i < D.m` of the triangle, times
`triangleGLCard false ϑ 0`, is a constant `C i` times the Gram form of
`D.scaledRallisFactor ϑ i`. -/
private lemma exists_inner_triangleFirstLift_eq :
    ∃ C : ℕ → ℂ, ∀ (i : ℕ), i < D.m → ∀ (ϑ : D.MFoldTwist)
      (x : D.principalForms (D.spaceY 0)) (y : D.targetForms),
      triangleGLCard false ϑ 0 *
          inner ℂ (D.triangleLift false ϑ i 0 (D.triangleNegEquiv false i x.val))
            (D.triangleLift false ϑ i 0 (D.triangleNegEquiv false i y.val.val)) =
        C i * inner ℂ x (D.scaledRallisFactor ϑ i y).val := by
  choose! C _ hC_sum using D.exists_hasSum_inner_triangleFirstLift false
  refine ⟨C, fun i hi ϑ x y ↦ ?_⟩
  have h_series := D.hasSum_inner_rallisOperator (ϑ.pow (i + 1)) (i + 1) (D.spaceY 0) x y.val
  rw [(hC_sum i hi ϑ y.val x.val).unique
      ((h_series.div_const _).mul_left (C i)),
    div_eq_inv_mul, ← inner_smul_right]
  rfl

/-- The product of `D.scaledRallisFactor ϑ i` over `0 ≤ i < D.m` is `D.rallisProduct ϑ` scaled by
the `(-m)`-th power of the matrix count modulo `D.twistModulus ϑ 1`. -/
private lemma prod_scaledRallisFactor_eq (ϑ : D.MFoldTwist) :
    ((List.range' 0 D.m).map (D.scaledRallisFactor ϑ)).prod =
      (D.matrixCount ϑ : ℂ)⁻¹ ^ D.m • D.rallisProduct ϑ := by
  unfold scaledRallisFactor
  simpa [rallisProduct, Function.comp_def, ← List.range_eq_range'] using
    (List.smul_prod ((List.range D.m).map fun i ↦
      D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1))
      (D.matrixCount ϑ : ℂ)⁻¹).symm

/-- The squared norm of the weighted chain of lifts. The triangle of lifts is a triangular array of
spaces of forms, with theta lifts `triangleLift` from position `(i, n)` to position `(i, n + 1)`;
the flag `false` picks one of the two triangles, the one whose characters are twisted by powers of
`ϑ`. The chain of its first `m` lifts from `Y₀`, each times its weight `triangleGLCard`
(`TauCeti.ArrowTriangle.weightedChain`), is taken on the target forms. Its Gram form is `κ ϑ`
times a ratio of group orders, divided by the `m`-th power of the number of matrices modulo
`D.twistModulus ϑ 1` indexed by `D.Y 1 × D.RowIndex`, times the form of `New.Data.rallisProduct`.
Here `triangleGLCard false ϑ n` is the order of the general linear group in the `n`-th place of the
triangle over the residue ring of its modulus, and `D.twistModulus ϑ 1` is the product of the chosen
places and the places of the twist. The statement `HasAbsUpToNormPower κ f` says
`‖κ ϑ‖² = C (normQ ϑ)^k (f ϑ)²` with `C` and `k` independent of `ϑ`; here `f` is the product over
`1 ≤ i < j ≤ m` of `quotientRatio i j`, the ratios of Hecke values of the quotient of the `j`-th and
`i`-th lift characters at `ϑ ^ (j - i)`. -/
lemma exists_inner_weightedChain_eq :
    ∃ κ : D.MFoldTwist → ℂ,
      D.HasAbsUpToNormPower κ (∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j) ∧
      ∀ (ϑ : D.MFoldTwist) (x y : D.targetForms),
        let u := weightedChain (fun ϑ n ↦ (D.triangleGLCard false ϑ n : ℝ))
          (D.triangleLift false) ϑ 0 D.m
        inner ℂ (u x.val.val) (u y.val.val) =
          κ ϑ * (triangleGLCard false ϑ 0 * triangleGLCard false ϑ 1 ^ D.m /
            triangleGLCard false ϑ D.m) /
            D.matrixCount ϑ ^ D.m * inner ℂ x (D.rallisProduct ϑ y) := by
  -- The triangle multiplies the Gram forms of the first lifts from
  -- `exists_inner_triangleFirstLift_eq`.
  obtain ⟨C, h_first⟩ := D.exists_inner_triangleFirstLift_eq
  obtain ⟨d, h_triangle, h_moduli⟩ := D.exists_isTriangle false
  obtain ⟨κ, hκ, h_inner⟩ := h_triangle.exists_inner_weightedChain_eq
    (s := fun y : D.targetForms ↦ y.val) (h_moduli rfl)
    D.scaledRallisFactor (fun i ↦ HasAbsUpToNormPower.const (C i))
    (by simpa only [RCLike.ofReal_natCast] using! h_first) D.m 0 (zero_add D.m)
  refine ⟨κ, hκ, fun ϑ x y ↦ ?_⟩
  rw [div_eq_mul_inv _ ((D.matrixCount ϑ : ℂ) ^ D.m), mul_assoc _ ((D.matrixCount ϑ : ℂ) ^ D.m)⁻¹,
    ← inv_pow, ← inner_smul_right, ← LinearMap.smul_apply, ← D.prod_scaledRallisFactor_eq ϑ]
  simpa using! h_inner ϑ x.val y

/-- The Gram form of the chain. For an `m`-fold twist `ϑ` let `Θ = D.Θ ϑ` be the chain of lifts from
forms on `Y₀` to forms on `Y_m`, restricted to the target forms. There are numbers `c ϑ`, a real `C`
(possibly `0`) and an integer `k` such that for all `ϑ`
* `‖c ϑ‖ ^ 2 = C (Nm Q) ^ k (∏_{1 ≤ i < j ≤ m} quotientRatio i j ϑ) ^ 2` (`HasAbsUpToNormPower`),
* `⟪Θ x, Θ y⟫ = c ϑ * c_Q ^ m * ⟪x, R y⟫` for all target forms `x` and `y`.

Here `Q` is the set of places of `ϑ` and `Nm Q = ϑ.normQ` the product of their norms `q_w`. The
operator `R = D.rallisProduct ϑ` is the product over `1 ≤ j ≤ m` of the series of Rallis' formula
for the `j`-th lift at `ϑ ^ j`. The number `c_Q = (D.descentPair ϑ 1).twistFactor` is
`(Nm Q) ^ (r t) ∏_{w ∈ Q} ∏_{t < i ≤ t + r} (1 - q_w ^ (-i))`, and `quotientRatio i j ϑ` is the
product of the ratios of Hecke values of the quotient of the `j`-th and `i`-th lift characters at
`ϑ ^ (j - i)`. -/
theorem exists_inner_chain_eq :
    ∃ c : D.MFoldTwist → ℂ,
      D.HasAbsUpToNormPower c (∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j) ∧
      ∀ (ϑ : D.MFoldTwist) (x y : D.targetForms), inner ℂ (D.Θ ϑ x) (D.Θ ϑ y) =
        c ϑ * (D.descentPair ϑ 1).twistFactor ^ D.m * inner ℂ x (D.rallisProduct ϑ y) := by
  obtain ⟨κ, hκ, h_weighted⟩ := D.exists_inner_weightedChain_eq
  -- The index of the last level is `γ * N ^ l * gramFactor ^ m * N_m / (N_0 * N_1 ^ m)`, with `N`
  -- the norm of the modulus and `N_n` the orders `triangleGLCard`.
  obtain ⟨γ, l, h_index⟩ := D.exists_stdLevelIndex_lastLevel_eq
  simp only [Fintype.card_eq_nat_card] at h_index
  -- The constant is `κ * indexFactor`; as `indexFactor` is a fixed number times a power of the norm
  -- of the modulus, `HasAbsUpToNormPower indexFactor 1` holds.
  let indexConst : ℂ :=
    Fintype.card (WeylIndex (D.Y D.m) D.columnsY) * γ * (D.descentPair .one 1).chosenFactor ^ D.m
  let indexFactor (ϑ : D.MFoldTwist) : ℂ :=
    indexConst * Nat.card (D.twistModulus ϑ 0).ResidueRing ^ l
  have h_index_factor : D.HasAbsUpToNormPower indexFactor 1 :=
    .of_norm_sq_eq_mul_card_zpow 0 (‖indexConst‖ ^ 2) (l * 2) fun ϑ ↦ by
      simp [indexFactor, mul_pow, zpow_mul]
  refine ⟨κ * indexFactor, by simpa using hκ.mul h_index_factor, fun ϑ x y ↦ ?_⟩
  let matrixCard : ℂ := D.matrixCount ϑ
  -- On the target the inner product is the index times a dimension times the Petersson product.
  have h_chain : inner ℂ (D.Θ ϑ x) (D.Θ ϑ y) =
      stdLevelIndex (lastLevel ϑ.toTameChar) * Fintype.card (WeylIndex (D.Y D.m) D.columnsY) *
        (κ ϑ * (triangleGLCard false ϑ 0 * triangleGLCard false ϑ 1 ^ D.m /
          triangleGLCard false ϑ D.m) / matrixCard ^ D.m * inner ℂ x (D.rallisProduct ϑ y)) := by
    rw [← h_weighted ϑ x y]
    exact D.inner_lowerChainAtLevel ϑ x.val y.val
  -- The chosen places and the ranks do not depend on `ϑ`.
  have h_factor : (D.descentPair ϑ 1).gramFactor / matrixCard =
      (D.descentPair .one 1).chosenFactor * (D.descentPair ϑ 1).twistFactor :=
    (D.descentPair ϑ 1).gramFactor_div_card
  -- The orders `triangleGLCard` cancel.
  rw [h_chain, h_index, (div_eq_iff (NeZero.out : matrixCard ≠ 0)).1 h_factor]
  simp [indexFactor, matrixCard, mul_pow, field]

/-- Let `ij = (i, j)` be a pair with `1 ≤ i < j ≤ m` and `χ_j = D.untwistedLiftChar j` the character
of the `j`-th lift without twist. Then `quotientRatio i j`, the product of the ratios of Hecke
values of `χ_j / χ_i`, is a ramified ratio: for some fixed `1 ≤ n ≤ m` and some ramified pair (a
character ramified at the chosen places and an integer `z`, the ratios taken at `1, …, z`), its
value at a twist `ϑ` is the product of the ratios of Hecke values of that pair at `ϑ ^ n`. -/
lemma isRamifiedRatio_of_mem_sigma {ij : Σ _ : ℕ, ℕ}
    (hij : ij ∈ (Ioc 0 D.m).sigma fun i : ℕ ↦ Ioc i D.m) :
    D.IsRamifiedRatio (D.quotientRatio ij.1 ij.2) := by
  obtain ⟨h_lt, h_le⟩ : ij.1 < ij.2 ∧ ij.2 ≤ D.m := mem_Ioc.1 (mem_sigma.1 hij).2
  exact isRamifiedRatio_quotientRatio h_lt h_le

/-- There are at most `m²` pairs `1 ≤ i < j ≤ m`. -/
lemma card_sigma_Ioc_le (m : ℕ) : #((Ioc 0 m).sigma fun i : ℕ ↦ Ioc i m) ≤ m * m := by
  simpa using sum_le_card_nsmul (Ioc 0 m) (fun i ↦ #(Ioc i m)) m (by simp)

/-- At the trivial twist the product of the ratios `quotientRatio i j` over `1 ≤ i < j ≤ m` is
`1`. -/
lemma prod_quotientRatio_one :
    ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j 1 = 1 := by
  rw [prod_sigma']
  exact prod_eq_one fun x hx ↦ (D.isRamifiedRatio_of_mem_sigma hx).apply_one

/-- At every m-fold twist `ϑ : D.MFoldTwist`, the product of the ratios `D.quotientRatio i j ϑ` over
`1 ≤ i < j ≤ m` is nonnegative. -/
lemma prod_quotientRatio_nonneg (ϑ : D.MFoldTwist) :
    0 ≤ ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ := by
  rw [prod_sigma']
  exact prod_nonneg fun x hx ↦ (D.isRamifiedRatio_of_mem_sigma hx).nonneg ϑ

/-- Let `c` satisfy `HasAbsUpToNormPower c f`, that is `‖c ϑ‖² = C (normQ ϑ)^k (f ϑ)²` with `C` and
`k` independent of `ϑ`, where `f` is the product of the ratios of Hecke values `quotientRatio i j`
over `1 ≤ i < j ≤ m`, and let `c 1 ≠ 0`. Then `‖c ϑ / c 1‖` is `normQ ϑ ^ (e / 2)` times the product
of the `quotientRatio i j ϑ`, for an integer `e` independent of the twist `ϑ`. -/
lemma HasAbsUpToNormPower.exists_norm_div_eq_mul_prod_quotientRatio {D : Data P}
    {c : D.MFoldTwist → ℂ}
    (h_modulus : D.HasAbsUpToNormPower c (∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j))
    (hc : c 1 ≠ 0) :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist, ‖c ϑ / c 1‖ =
      (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ := by
  simpa only [Finset.prod_apply] using h_modulus.exists_norm_div_eq
    (by simp [prod_quotientRatio_one]) (by simp [prod_quotientRatio_nonneg]) hc

/-- If `inner ℂ (D.Θ 1 y) (D.Θ 1 y) = 0` for every target form `y`, then `D.targetForms` is trivial
(since `D.Θ 1` is injective), so every endomorphism of `D.targetForms` vanishes. -/
private lemma end_eq_zero_of_inner_chain_one_eq_zero
    (h_zero : ∀ y : D.targetForms, inner ℂ (D.Θ 1 y) (D.Θ 1 y) = 0)
    (S : End ℂ D.targetForms) : S = 0 := by
  have h_injective : Function.Injective (D.Θ 1) :=
    (D.lowerChainAtLevel_injective 1).comp D.targetForms.injective_subtype
  have h_forms_zero (y : D.targetForms) : y = 0 := by
    have h_image : D.Θ 1 y = 0 := inner_self_eq_zero.1 (h_zero y)
    exact (map_eq_zero_iff (D.Θ 1) h_injective).1 h_image
  exact LinearMap.ext fun y ↦ h_forms_zero (S y)

/-- If `D.Θ ϑ` satisfies `inner ℂ (D.Θ ϑ x) (D.Θ ϑ y) = a * inner ℂ x (D.rallisProduct ϑ y)` for
all target forms `x` and `y`, then `(D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ = a • D.rallisProduct ϑ`. -/
private lemma adjoint_chain_comp_eq_smul_rallisProduct (ϑ : D.MFoldTwist) {a : ℂ}
    (h_gram : ∀ x y : D.targetForms,
      inner ℂ (D.Θ ϑ x) (D.Θ ϑ y) = a * inner ℂ x (D.rallisProduct ϑ y)) :
    (D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ = a • D.rallisProduct ϑ := by
  have h_inner (x y : D.targetForms) :
      inner ℂ x (((D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ) y) =
        inner ℂ x ((a • D.rallisProduct ϑ) y) := by
    rw [comp_apply, adjoint_inner_right, h_gram, LinearMap.smul_apply, inner_smul_right]
  exact LinearMap.ext fun y ↦ ext_inner_left ℂ fun x ↦ h_inner x y

/-- **Norm of the chain.** For an `m`-fold twist `ϑ` let `Θ = D.Θ ϑ` be the chain of lifts from
forms on `Y₀` to forms on `Y_m`, restricted to the target forms. There are a constant `C > 0`, an
integer `e` and numbers `c ϑ` such that for all `ϑ`
* `‖c ϑ‖ = C (Nm Q) ^ (e / 2) ∏_{1 ≤ i < j ≤ m} quotientRatio i j ϑ`, and
* `Θ* Θ = c ϑ * c_Q ^ m * R`.

Here `Q` is the set of places of `ϑ` and `Nm Q = ϑ.normQ` the product of their norms `q_w`. The
operator `R = D.rallisProduct ϑ` is the product over `1 ≤ j ≤ m` of the series of Rallis' formula
for the `j`-th lift at `ϑ ^ j`. The number `c_Q = (D.descentPair ϑ 1).twistFactor` is
`(Nm Q) ^ (r t) ∏_{w ∈ Q} ∏_{t < i ≤ t + r} (1 - q_w ^ (-i))`, and `quotientRatio i j ϑ` is the
product of the ratios of Hecke values of the quotient of the `j`-th and `i`-th lift characters at
`ϑ ^ (j - i)`. -/
theorem exists_adjoint_chain_comp_eq_smul_rallisProduct :
    ∃ (C : ℝ) (e : ℤ) (c : D.MFoldTwist → ℂ),
      0 < C ∧
      (∀ ϑ : D.MFoldTwist, ‖c ϑ‖ = C * ((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ)) ∧
      ∀ ϑ : D.MFoldTwist, (D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ =
        (c ϑ * (D.descentPair ϑ 1).twistFactor ^ D.m) • D.rallisProduct ϑ := by
  -- The Gram form of the chain gives the operator identity. If `c 1 ≠ 0`, divide by `c 1` to get
  -- the modulus of `c`; if `c 1 = 0`, the target forms are zero and any factor serves.
  obtain ⟨c, h_modulus, h_gram⟩ := D.exists_inner_chain_eq
  let ratio (ϑ : D.MFoldTwist) : ℝ := ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ
  by_cases hc_one : c 1 = 0
  · have h_end : ∀ S : End ℂ D.targetForms, S = 0 :=
      D.end_eq_zero_of_inner_chain_one_eq_zero fun y ↦ by rw [h_gram, hc_one, zero_mul, zero_mul]
    have h_norm (ϑ : D.MFoldTwist) :
        ‖(ratio ϑ : ℂ)‖ = 1 * ((ϑ.normQ : ℝ) ^ ((0 : ℤ) / 2 : ℝ) * ratio ϑ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (D.prod_quotientRatio_nonneg ϑ), Int.cast_zero,
        zero_div, Real.rpow_zero, one_mul, one_mul]
    refine ⟨1, 0, fun ϑ ↦ ratio ϑ, one_pos, h_norm, fun ϑ ↦ ?_⟩
    rw [h_end ((D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ), h_end (D.rallisProduct ϑ), smul_zero]
  · obtain ⟨e, h_div⟩ : ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
        ‖c ϑ / c 1‖ = (ϑ.normQ : ℝ) ^ (e / 2 : ℝ) * ratio ϑ :=
      h_modulus.exists_norm_div_eq_mul_prod_quotientRatio hc_one
    have h_pos : 0 < ‖c 1‖ := norm_pos_iff.2 hc_one
    have h_norm (ϑ : D.MFoldTwist) :
        ‖c ϑ‖ = ‖c 1‖ * ((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) * ratio ϑ) :=
      calc ‖c ϑ‖ = ‖c 1‖ * (‖c ϑ‖ / ‖c 1‖) := (mul_div_cancel₀ ‖c ϑ‖ h_pos.ne').symm
        _ = ‖c 1‖ * ((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) * ratio ϑ) := by rw [← norm_div, h_div]
    exact ⟨‖c 1‖, e, c, h_pos, h_norm,
      fun ϑ ↦ D.adjoint_chain_comp_eq_smul_rallisProduct ϑ (h_gram ϑ)⟩

/-- There are a constant `C > 0` and an integer `e` such that for every `m`-fold twist `ϑ` `det (Θ*
Θ) = (C (Nm Q) ^ (e / 2) ∏_{1 ≤ i < j ≤ m} quotientRatio i j ϑ) ^ d ∏_{1 ≤ j ≤ m} λ_j`. Here
`Θ = D.Θ ϑ` is the chain of lifts from forms on `Y₀` to forms on `Y_m`, restricted to the target
forms (the good forms on `Y₀`, of dimension `d = D.targetDim`), and `det (Θ* Θ)` is
`D.chainDeterminant ϑ`. The number `λ_j = D.liftDeterminant ϑ j` is `det (u* u)` for the `j`-th
single lift `u` at `ϑ ^ j` on the good forms (`goodLift`), `Nm Q = ϑ.normQ` is the product of the
norms of the places of `ϑ`, and `quotientRatio i j ϑ` is the product of the ratios of Hecke values
of the quotient of the `j`-th and `i`-th lift characters at `ϑ ^ (j - i)`. -/
lemma exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant :
    ∃ (C : ℝ) (e : ℤ), 0 < C ∧ ∀ ϑ : D.MFoldTwist,
      D.chainDeterminant ϑ =
        ((C * ((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ) : ℝ) : ℂ) ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, D.liftDeterminant ϑ j := by
  -- Compare the determinant of the chain Gram operator with those of the single lifts.
  -- Both contain the same Rallis determinants and modulus factor c_Q.
  obtain ⟨C, e, c, hC, hc, h_chain_gram⟩ := D.exists_adjoint_chain_comp_eq_smul_rallisProduct
  choose A hA h_single_gram using fun i : Fin D.m ↦ D.exists_normDet_goodLift_sq_eq ⟨i + 1, by simp⟩
  have h_normalizers_ne : ∏ i, A i ≠ 0 := prod_ne_zero_iff.2 fun i _ ↦ hA i
  refine ⟨C * ‖∏ i, A i‖⁻¹, e, by positivity, fun ϑ ↦ ?_⟩
  let cQ : ℂ := (D.descentPair ϑ 1).twistFactor
  let rallisDet (i : ℕ) : ℂ := (D.rallisOnGood (D.spaceY 0) (ϑ.pow (i + 1)) (i + 1)).det
  -- The powers of `ϑ` have the same modulus `Q`, hence the same `c_Q`.
  have h_liftDet (i : Fin D.m) :
      D.liftDeterminant ϑ (i + 1) = (A i * cQ) ^ D.targetDim * rallisDet i :=
    h_single_gram i (ϑ.pow (i + 1))
  have h_rallis_det : (D.rallisProduct ϑ).det = ∏ i : Fin D.m, rallisDet i := by
    simp [rallisProduct, rallisDet, map_list_prod, Function.comp_def, prod_range,
      ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  have h_reindex_lifts : ∏ j ∈ Icc 1 D.m, D.liftDeterminant ϑ j = ∏ i : Fin D.m,
    D.liftDeterminant ϑ (i + 1) := by
    rw [← prod_range fun i ↦ D.liftDeterminant ϑ (i + 1), range_eq_Ico, prod_Ico_add',
      zero_add, Ico_add_one_right_eq_Icc]
  have h_chain_factorization : D.chainDeterminant ϑ =
      (c ϑ * (∏ i, A i)⁻¹) ^ D.targetDim * ∏ j ∈ Icc 1 D.m, D.liftDeterminant ϑ j := by
    calc D.chainDeterminant ϑ = ((D.Θ ϑ).adjoint ∘ₗ D.Θ ϑ).det := by
          simpa [chainDeterminant] using (D.Θ ϑ).normDet_sq
      _ = (c ϑ * cQ ^ D.m) ^ D.targetDim * ∏ i : Fin D.m, rallisDet i := by
        rw [h_chain_gram, det_smul, h_rallis_det]
      _ = (c ϑ * (∏ i, A i)⁻¹) ^ D.targetDim * ∏ i, ((A i * cQ) ^ D.targetDim * rallisDet i) := by
        simp_rw [prod_mul_distrib, prod_pow, prod_mul_distrib, Fin.prod_const]
        rw [← mul_assoc, ← mul_pow]
        field_simp
      _ = _ := by simp_rw [h_reindex_lifts, h_liftDet]
  -- The determinants are squares of real numbers, so they equal their norms.
  rw [mul_right_comm, ← hc]
  simpa [chainDeterminant, liftDeterminant] using
    congrArg (fun z : ℂ ↦ (‖z‖ : ℂ)) h_chain_factorization

/-- There is an integer `e` such that, for every twist `ϑ` whose first `m` powers are twists, the
ratio `chainDeterminant ϑ / chainDeterminant 1` is `(normQ ϑ ^ (e / 2) * ∏_{1 ≤ i < j ≤ m}
quotientRatio i j ϑ) ^ targetDim` times the product over `1 ≤ j ≤ m` of the ratios
`liftDeterminant ϑ j / liftDeterminant 1 j`. -/
theorem exists_div_chainDeterminant_one_eq :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
      D.chainDeterminant ϑ / D.chainDeterminant 1 =
        (((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ : ℝ) : ℂ) ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, D.liftDeterminant ϑ j / D.liftDeterminant 1 j := by
  obtain ⟨C, e, hC, h_absolute_volume⟩ := D.exists_chainDeterminant_eq_pow_mul_prod_liftDeterminant
  refine ⟨e, fun ϑ ↦ ?_⟩
  -- Divide by the untwisted volume: the character-independent normalization cancels,
  -- leaving the pairwise exchange ratios and the single-lift ratios.
  have h_untwisted_volume :
      D.chainDeterminant 1 = C ^ D.targetDim * ∏ j ∈ Icc 1 D.m, D.liftDeterminant 1 j := by
    simp [h_absolute_volume, D.prod_quotientRatio_one, toAutChar_one_and_toTwist_one_and_Q_one]
  rw [h_absolute_volume ϑ, h_untwisted_volume, prod_div_distrib, Complex.ofReal_mul, mul_pow,
    mul_assoc, mul_div_mul_left _ _ (by simp [hC.ne']), mul_div_assoc]

open scoped ComplexOrder in
/-- **Factorization of the determinant.** For the data `D`, let `ϑ` be an `m`-fold twist
(`MFoldTwist`): a twist whose tame part has `ψ_wⁿ` nontrivial for all `w` in `Q` and `1 ≤ n ≤ m`.
Let `Θ = D.Θ ϑ` be the chain of lifts restricted to the target forms, and `u = goodLift` the lift at
`1 ≤ j ≤ m` for `ϑ ^ j`, restricted to the good forms on W_j. Then the volumes
`chainDeterminant ϑ` = det(Θ* Θ) and `liftDeterminant ϑ j` = det(u* u), with * the adjoint, are
positive. The ratio `chainDeterminant ϑ / chainDeterminant 1` is `(normQ ϑ ^ (e / 2) * ∏_{i < j}
quotientRatio i j ϑ) ^ targetDim` times the product of the ratios
`liftDeterminant ϑ j / liftDeterminant 1 j`, with an integer `e` independent of `ϑ`. -/
theorem exists_chainDeterminant_pos_and_div_chainDeterminant_one_eq :
    ∃ e : ℤ, ∀ ϑ : D.MFoldTwist,
      0 < D.chainDeterminant ϑ ∧
      (∀ j : D.LiftIndex, 0 < D.liftDeterminant ϑ j) ∧
      D.chainDeterminant ϑ / D.chainDeterminant 1 =
        (((ϑ.normQ : ℝ) ^ (e / 2 : ℝ) *
            ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j ϑ : ℝ) : ℂ) ^ D.targetDim *
          ∏ j ∈ Icc 1 D.m, D.liftDeterminant ϑ j / D.liftDeterminant 1 j := by
  obtain ⟨e, h_factor⟩ := D.exists_div_chainDeterminant_one_eq
  exact ⟨e, fun ϑ ↦ ⟨D.chainDeterminant_pos ϑ, D.liftDeterminant_pos ϑ, h_factor ϑ⟩⟩

/-- Let `θ` be a family of twists indexed by the isomorphisms `ι : ℂ ≃ ℚ̄_l` for primes `l`, with
small ratios: `normQ (θ ι)`, the product of the norms of the places of the twist, is prime to `l`,
and for every ramified pair the inverse ratios of L-values at the powers `(θ ι) ^ (±j)`,
`1 ≤ j ≤ m`, have height at most `D.x₁`, the second cut-off of the data. Then the inverses of `normQ
^ (e / 2) * ∏_{1 ≤ i < j ≤ m} quotientRatio i j` at the `θ ι` form a family of height at most
`m² * D.t * D.x₁`. -/
lemma HasSmallRatios.heightLe_inv_rpow_mul_prod_quotientRatio {D : Data P}
    {θ : PrimePadicIso → D.MFoldTwist} (hθ : D.HasSmallRatios θ) (e : ℤ) :
    HeightLe (fun ι : PrimePadicIso ↦
      ((((θ ι).normQ : ℝ) ^ (e / 2 : ℝ) *
        ∏ i ∈ Ioc 0 D.m, ∏ j ∈ Ioc i D.m, D.quotientRatio i j (θ ι) : ℝ) : ℂ)⁻¹)
      (D.m * D.m * (D.t * D.x₁)) := by
  have h_height := hθ.heightLe_inv_rpow_mul_prod e
    (s := (Ioc 0 D.m).sigma fun i : ℕ ↦ Ioc i D.m) fun x hx ↦ D.isRamifiedRatio_of_mem_sigma hx
  simp only [prod_sigma']
  -- There are at most `m²` pairs, and a height bound may be increased.
  refine h_height.mono ?_ fun ι ↦ le_rfl
  grw [card_sigma_Ioc_le, Nat.cast_mul]

open scoped Classical in
/-- Let `f` be a representation of the group algebra of `D.chosenGL`, the product of the finite
general linear groups at the chosen places, on a `ℂ`-module `U`. Let `c` be a good tuple family:
one of the finitely many admissible labellings of the chosen places by polynomials over their
residue fields. Then the range of the idempotent `tupleIdem D.RowIndex c` under `f` lies in the
range of `New.Data.e₀`, the sum of these idempotents over all good tuple families. -/
lemma range_tupleIdem_le {U : Type*} [AddCommMonoid U] [Module ℂ U]
    {f : MonoidAlgebra ℂ D.chosenGL →ₐ[ℂ] End ℂ U}
    {c : (x : Σ i : Fin 2, D.ChosenPlace i) → Polynomial (ResField (D.chosenPlace x))}
    (hc : c ∈ D.goodTupleFamilies) :
    (f (tupleIdem D.RowIndex c)).range ≤ (f D.e₀).range := by
  -- the idempotent of `c` is its product with the central idempotent `e₀`
  have h_mul : D.e₀ * tupleIdem D.RowIndex c = tupleIdem D.RowIndex c := by
    rw [← (D.isCentralProj_e₀.2 : IsClassFunction D.e₀.coeff).commute]
    exact tupleIdem_orthogonal.mul_sum_of_mem hc
  rw [← h_mul, map_mul]
  exact range_comp_le_range _ _

open scoped Classical in
/-- Let `ϑ` be a tame character and `1 ≤ j ≤ m`. The range of `D.goodLift ϑ j`, the lift
`singleLift` restricted to the good forms on `W_j = D.spaceW j`, is spanned by the lifts of good
eigenforms whose lifts lie in the range of the idempotent of a good tuple family. A good tuple
family `c` is one of the finitely many admissible labellings of the chosen places by polynomials
over their residue fields. `tupleIdem D.RowIndex c` is the tensor product of the idempotents
labelled by these polynomials in the group algebra of the finite groups at the chosen places, which
acts on forms by `groupAlgAction`. A good form is a form of principal level at the chosen places
that lies in the image of `e₀`, the sum of these idempotents over all good tuple families.
Precisely, let a subspace `N` of the forms `FormV` on the larger space of the pair
`D.descentPair ϑ j` contain the lift `singleLift ϑ j y` for every good form `y` in `eigenPart p`
whose lift lies in the range of some `tupleIdem D.RowIndex c`. Here `eigenPart p` is the joint
eigenspace of the Hecke operators for a system `p`. Then `N` contains the range of
`goodLift ϑ j`. -/
lemma range_goodLift_le {ϑ : D.TameChar} {j : D.LiftIndex}
    {N : Submodule ℂ (D.descentPair ϑ j).FormV}
    (h_eigen : ∀ p : FinPlace D.E × ℕ → ℂ,
      ∀ y ∈ D.goodForms (D.spaceW j) ⊓ D.eigenPart (D.spaceW j) p, ∀ c ∈ D.goodTupleFamilies,
      D.singleLift ϑ j y ∈ (DescentPair.groupAlgAction (D.descentPair ϑ j)
        (tupleIdem D.RowIndex c)).range →
      D.singleLift ϑ j y ∈ N) :
    (D.goodLift ϑ j).range ≤ N := by
  -- Good forms are the values of `e₀`, and Hecke eigenforms span; so it suffices to lift `e₀ y`
  -- with `y` an eigenform. Split `e₀` into the idempotents of the good tuples `c`: each piece of
  -- `y` is a good eigenform, and its lift lies in the range of the same idempotent
  -- (`singleLift_asAlgebraHom`).
  rw [goodLift, range_comp, Submodule.range_subtype, goodForms, ← range_comp,
    range_le_iff_comap, eq_top_iff, ← D.iSup_eigenPart_eq_top]
  refine iSup_le fun p y hy ↦ ?_
  change D.singleLift ϑ j ((D.principalRep (D.spaceW j)).asAlgebraHom D.e₀ y) ∈ N
  simp only [e₀, map_sum, LinearMap.coe_sum, Finset.sum_apply]
  refine sum_mem fun c hc ↦ ?_
  -- The piece of `y` at `c` is a good eigenform.
  refine h_eigen p _ ⟨D.range_tupleIdem_le hc ⟨y, rfl⟩, principalRep_mem_eigenPart _ _ hy _⟩ c hc ?_
  exact ⟨D.singleLift ϑ j y, (D.singleLift_asAlgebraHom y).symm⟩

end

end New.Data

end
