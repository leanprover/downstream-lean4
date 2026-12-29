module

public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.PicardGroup
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.Analysis.Calculus.FDeriv.Rays
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.RepresentationTheory.DiscreteSeries.CircleMean
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
import TauCeti.RepresentationTheory.DiscreteSeries.LowerLiePart
public import Lib.DiscreteSeries.Rigidity.RepresentationsAndCasimirs
import Lib.DiscreteSeries.FlenstedJensen.RightDerivatives
import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Lib.General.Analysis.HolomorphicIntegrals
import Lib.General.Analysis.MeanValueAndTaylor
import Lib.General.LinearAlgebra.PolarDecomposition
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Exponentials in U(diag ε) and holomorphic extension of coefficients of highest vectors

The group is `New.USign ε = U(diag ε)` with compact subgroup `New.maxCompactU ε = U(diag ε) ∩ U(n)`.
Every element of the compact subgroup is an exponential, and every element of the group is a product
of two exponentials, so each element is joined to `1` by an analytic path in the group. A function
`F` on a product of copies of this group is holomorphic of weight `u` for the order `o`
(`New.IsHolOfWeight ε o u F ε'`) if it extends analytically to products `h * b` of tuples by
`F' (h * b) = (∏ τ, diagChar (u τ) (b τ)) * F h`. Here each `b τ` is triangular for `o`, and `h τ`,
`b τ` are block diagonal for `ε'` (no condition for `ε' = 1`). For injective `o`, products of
principal minors `New.weightMinors` of dominant weights (`weightMinors l g` is the product over
integers `t` of the principal minor of `g` on `{i | t ≤ l i}`, divided by `det g` when `t ≤ 0`) and
coefficients of highest vectors are such functions. For dominant weights the file computes their
weighted means over circles and, for a single copy of the group, their integrals against
`conj (weightMinors w)` over `New.maxCompactU ε`.

## Main definitions and results

* `New.exists_expU_eq_maxCompactU`: an element of the compact subgroup
  `New.maxCompactU ε = U(diag ε) ∩ U(n)` is the exponential of a block diagonal element of the Lie
  algebra (take the logarithm by the functional calculus).
* `New.exists_eq_expU_mul_expU`: every element of the group is a product of two exponentials, by the
  polar decomposition `New.exists_polar`.
* `New.isHolOfWeight_weightMinors`, `New.HCParam.IsKHighest.isHolOfWeight_coeffMap`: products of
  principal minors `New.weightMinors` and coefficients of highest vectors are holomorphic of a
  weight (`New.IsHolOfWeight`).
* `New.IsHolOfWeight.integral_mul_conj_weightMinors`: the integral of `F` against
  `conj (weightMinors w)` over the compact group `New.maxCompactU ε`.

Notions from other files:
* `New.unitaryLie J`, `New.expU`: the Lie algebra of U(J), made of the matrices `X` with
  `Xᴴ J + J X = 0`, and its exponential map to U(J).
* `New.blockDiagAlg ε`: the matrices that commute with `diag ε` (`New.signMatrix ε`), that is the
  block diagonal matrices for the signs `ε`.
* `New.IsBorelMatrix o b`: `b` is invertible and `b i j = 0` whenever `o j < o i`.
* `New.diagChar w b`: the product `∏ i, b i i ^ w i` of powers of the diagonal entries.
* `New.IsKDominant ε o w`: `w j ≤ w i` whenever `ε i = ε j` and `o i < o j`.

## Relation to the literature

Known result: the coefficient of the highest vector of a holomorphic discrete series representation
and its reproducing property. Here the setting is powers of U(p,q), using functions on the group
that extend holomorphically to the group times a Borel subgroup instead of the bounded domain.
Source: Harish-Chandra, Representations of semisimple Lie groups IV-VI, Amer. J. Math. 77 (1955), 78
(1956); A. Knapp (1986); A. Koranyi, A simplified approach to the holomorphic discrete series, arXiv
2312.16350.
-/

@[expose] public section

/-! ## Exponentials in U(diag ε) and its maximal compact subgroup -/

section ExpSurjective

open Matrix Complex Norms.L2Operator spectrum

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- Every `k` in `K = U(diag ε) ∩ U(n)` is `exp X` for some `X` in the Lie algebra of `U(diag ε)`
that commutes with `diag ε`. -/
theorem New.exists_expU_eq_maxCompactU (k : maxCompactU ε) :
    ∃ X : unitaryLie (signMatrix ε),
      expU X = (k : USign ε) ∧ (X : Matrix n n ℂ) ∈ blockDiagAlg ε := by
  -- A unitary matrix is the exponential of its logarithm `cfc (arg · * I) k`; the logarithm is
  -- skew-Hermitian and, like `k`, commutes with `signMatrix ε`.
  let A : Matrix n n ℂ := (k : USign ε)
  let L : Matrix n n ℂ := cfc (fun z : ℂ ↦ z.arg * I) A
  have h_unitary : A ∈ unitaryGroup n ℂ := maxCompactU.mem_unitaryGroup k
  have h_normal : IsStarNormal A := isStarNormal_of_mem_unitary h_unitary
  have h_comm : Commute A (signMatrix ε) :=
    (DiscreteSeries.mem_blockDiagAlg_iff_commute.1 (mem_maxCompactU.1 k.property)).symm
  have h_log_comm : Commute L (signMatrix ε) :=
    h_comm.cfc (h_normal.commute_star_left h_comm) _
  have h_skew : Lᴴ = -L := by
    dsimp only [L]
    rw [← star_eq_conjTranspose, ← cfc_star (R := ℂ), ← cfc_neg]
    refine cfc_congr fun z _ ↦ ?_
    simp only [star_mul', star_def, conj_I, conj_ofReal, mul_neg, mul_comm]
  have h_lie : L ∈ unitaryLie (signMatrix ε) := by
    change Lᴴ * signMatrix ε + signMatrix ε * L = 0
    rw [h_skew, neg_mul, h_log_comm.eq, neg_add_cancel]
  -- the spectrum lies on the unit circle, where `exp (arg z * I) = z`
  have h_exp : ∀ z ∈ spectrum ℂ A, cexp (z.arg * I) = z := fun z hz ↦ by
    have h_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 (subset_circle_of_unitary h_unitary hz)
    have h := norm_mul_exp_arg_mul_I z
    rwa [h_norm, Complex.ofReal_one, one_mul] at h
  have h_exp_log : NormedSpace.exp L = A := by
    rw [← CFC.complex_exp_eq_normedSpace_exp,
      ← cfc_comp' (hf := (finite_spectrum A).continuousOn _) cexp, cfc_congr h_exp, cfc_id' ℂ A]
  exact ⟨⟨L, h_lie⟩, Subtype.ext (Units.ext h_exp_log),
    DiscreteSeries.mem_blockDiagAlg_iff_commute.2 h_log_comm.symm⟩

/-- Every element of `U(diag ε)` is a product of two exponentials. -/
theorem New.exists_eq_expU_mul_expU (g : USign ε) :
    ∃ X Y : unitaryLie (signMatrix ε), g = expU X * expU Y := by
  -- in the polar decomposition `g = k * expU Y` the factor `k` is an exponential too
  obtain ⟨k, _, -, g_eq, Y, exp_Y⟩ := exists_polar g
  obtain ⟨X, exp_X, -⟩ := exists_expU_eq_maxCompactU k
  exact ⟨X, Y, by rw [exp_X, exp_Y, g_eq]⟩

end ExpSurjective

/-!
## Holomorphic functions of weight u: coefficients of highest vectors and circle means

The extension of coefficients and the circle mean both use a local factorisation `y = a * b` near
`1` with `b` triangular, which the inverse function theorem gives (`New.exists_borel_chart`).
-/

namespace New

open Matrix Finset Complex Topology Circle Filter DiscreteSeries MeasureTheory Metric
  ComplexConjugate Norms.L2Operator ContinuousLinearMap U

variable {n Φ : Type} [Fintype n] [DecidableEq n] [Fintype Φ] (ε ε' : n → ℤˣ) (o : n → ℤ)

/-- The part of a matrix strictly below the diagonal for the order `o`, inside the blocks of `ε`. -/
@[simp]
noncomputable abbrev lowerMask : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
  entryMask fun i j ↦ o j < o i ∧ ε i = ε j

/-- The real linear map `X ↦ N - J Nᴴ J` on complex matrices, where `J = diag ε` and `N` is
`lowerMask ε' o X` plus `c` times the diagonal of `X`. -/
noncomputable def lowerLiePart (c : ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  (1 - mulLeftRight ℝ (Matrix n n ℂ) (signMatrix ε) (signMatrix ε) * starL' (A := Matrix n n ℂ) ℝ) *
    (lowerMask ε' o + c • entryMask Eq).restrictScalars ℝ

/-- The values of `lowerLiePart` lie in the Lie algebra of `U(diag ε)`. -/
lemma lowerLiePart_mem_unitaryLie (c : ℂ) (Z : Matrix n n ℂ) :
    lowerLiePart ε ε' o c Z ∈ unitaryLie (signMatrix ε) := by
  let N : Matrix n n ℂ := lowerMask ε' o Z + c • entryMask Eq Z
  convert (unitaryLie (signMatrix ε)).smul_mem (2 : ℝ) (unitaryLiePart ε N).property using 1
  change N - signMatrix ε * Nᴴ * signMatrix ε =
    (2 : ℝ) • (2⁻¹ : ℝ) • (N - (signMatrix ε)⁻¹ * Nᴴ * signMatrix ε)
  rw [smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, inv_eq_left_inv (signMatrix_mul_self ε)]

omit [DecidableEq n] in
private lemma lowerMask_apply (Z : Matrix n n ℂ) (i j : n) :
    lowerMask ε o Z i j = if o j < o i ∧ ε i = ε j then Z i j else 0 := rfl

private lemma signMatrix_mul_conjTranspose_mul_apply (A : Matrix n n ℂ) (i j : n) :
    (signMatrix ε * Aᴴ * signMatrix ε) i j =
      ((ε i : ℤ) : ℂ) * conj (A j i) * ((ε j : ℤ) : ℂ) := by
  rw [signMatrix, mul_diagonal, diagonal_mul, conjTranspose_apply, star_def]

private lemma lowerLiePart_zero_eq (Z : Matrix n n ℂ) :
    lowerLiePart ε ε' o 0 Z =
      lowerMask ε' o Z - signMatrix ε * (lowerMask ε' o Z)ᴴ * signMatrix ε := by
  rw [lowerLiePart, mul_apply_eq_comp, sub_apply, one_apply_eq_self, mul_apply_eq_comp,
    mulLeftRight_apply]
  have hN : (lowerMask ε' o + (0 : ℂ) • entryMask Eq).restrictScalars ℝ Z = lowerMask ε' o Z := by
    change lowerMask ε' o Z + (0 : ℂ) • entryMask Eq Z = lowerMask ε' o Z
    rw [zero_smul, add_zero]
  rw [hN]
  change lowerMask ε' o Z - signMatrix ε * starL' ℝ (lowerMask ε' o Z) * signMatrix ε = _
  rw [starL'_apply, star_eq_conjTranspose]

private lemma lowerLiePart_zero_eq_tauCeti (Z : Matrix n n ℂ) :
    lowerLiePart ε ε' o 0 Z = TauCeti.DiscreteSeries.lowerLiePart ε ε' o 0 Z := by
  have h_mask : lowerMask ε' o Z = TauCeti.DiscreteSeries.lowerMask ε' o Z := by
    ext i j
    rw [lowerMask_apply, TauCeti.DiscreteSeries.lowerMask_apply]
  rw [lowerLiePart_zero_eq, TauCeti.DiscreteSeries.lowerLiePart_apply, h_mask]
  simp [signMatrix, TauCeti.Fock.signMatrix_eq_diagonal]

/-- A chart at `1` adapted to the triangular matrices. Let `E` send `0` to `1` with strict
derivative the identity. Let `L` be real linear, with every `E (L Z)` block diagonal for `ε`, and
let `L Z` and `Z` have the same entries below the diagonal inside the blocks (`lowerMask` keeps
these entries). Then there is `ψ` with `ψ 1 = 0` and derivative the identity at `1` such that each
block diagonal `y` near `1` is the product of the block diagonal matrices `E (L (ψ y))` and
`1 + (1 - L) (ψ y)`, the second being invertible and triangular for the order `o`. -/
theorem exists_borel_chart (L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) {E : Matrix n n ℂ → Matrix n n ℂ}
    (E_deriv : HasStrictFDerivAt E (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 0)
    (E_zero : E 0 = 1) (hL_mem : ∀ Z : Matrix n n ℂ, E (L Z) ∈ blockDiagAlg ε)
    (hL_lower : ∀ Z : Matrix n n ℂ, lowerMask ε o (L Z) = lowerMask ε o Z) :
    ∃ ψ : Matrix n n ℂ → Matrix n n ℂ,
      (HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 1 ∧ ψ 1 = 0) ∧
      ∀ᶠ y : Matrix n n ℂ in 𝓝 1, y ∈ blockDiagAlg ε →
        letI a : Matrix n n ℂ := E (L (ψ y))
        letI b : Matrix n n ℂ := 1 + (1 - L) (ψ y)
        IsBorelMatrix o b ∧ (a ∈ blockDiagAlg ε ∧ b ∈ blockDiagAlg ε) ∧ y = a * b := by
  -- `ψ` is the local inverse of `f`, which maps `0` to `1` with derivative `L + (1 - L) = id`.
  let f (x : Matrix n n ℂ) : Matrix n n ℂ := E (L x) * (1 + (1 - L) x)
  have f_zero : f 0 = 1 := by dsimp only [f]; rw [map_zero, E_zero, map_zero, add_zero, mul_one]
  have f_deriv : HasStrictFDerivAt f
      (ContinuousLinearEquiv.refl ℝ (Matrix n n ℂ)).toContinuousLinearMap 0 := by
    have first : HasStrictFDerivAt (fun x ↦ E (L x)) (.comp (.id ℝ (Matrix n n ℂ)) L) 0 :=
      .comp 0 (by rw [map_zero]; exact E_deriv) L.hasStrictFDerivAt
    refine (first.mul' (.const_add 1 (1 - L).hasStrictFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun Z ↦ ?_)
    rw [add_apply, smul_apply, smul_apply, map_zero, E_zero, map_zero, add_zero, smul_eq_mul,
      Matrix.one_mul, MulOpposite.op_one, one_smul, sub_apply, one_apply_eq_self,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, sub_add_cancel]
    rfl
  let ψ : Matrix n n ℂ → Matrix n n ℂ := f_deriv.localInverse f _ 0
  have ψ_one : ψ 1 = 0 := by rw [← f_zero]; exact f_deriv.localInverse_apply_image
  have ψ_deriv : HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 1 := by
    rw [← f_zero]; exact f_deriv.to_localInverse.hasFDerivAt
  have right_inverse : ∀ᶠ y : Matrix n n ℂ in 𝓝 1, f (ψ y) = y := by
    rw [← f_zero]; exact f_deriv.eventually_right_inverse
  refine ⟨ψ, ⟨ψ_deriv, ψ_one⟩, ?_⟩
  -- Near `1`, `y = f x` is invertible, hence so are both factors.
  filter_upwards [right_inverse, Units.nhds 1] with y
  generalize ψ y = x
  rintro rfl h_unit h_mem
  obtain ⟨det_a, det_b⟩ : (E (L x)).det ≠ 0 ∧ (1 + (1 - L) x).det ≠ 0 := by
    have h_det := (isUnit_iff_isUnit_det _).1 h_unit
    rwa [det_mul, isUnit_iff_ne_zero, mul_ne_zero_iff] at h_det
  have b_mem : 1 + (1 - L) x ∈ blockDiagAlg ε := by
    have h_mul := mul_mem (blockDiagAlg.inv_mem (hL_mem x)) h_mem
    rwa [← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 det_a), Matrix.one_mul]
      at h_mul
  refine ⟨⟨fun i j hij ↦ ?_, det_b⟩, ⟨hL_mem x, b_mem⟩, rfl⟩
  -- Below the diagonal, `x - L x` vanishes inside the blocks by `hL_lower` and outside by `b_mem`.
  by_cases h_sign : ε i = ε j
  · have h_ne : i ≠ j := fun h_eq ↦ hij.ne (congrArg o h_eq.symm)
    have h_eq := congr_fun₂ (hL_lower x).symm i j
    simp only [lowerMask_apply, hij, h_sign, and_self, ↓reduceIte] at h_eq
    rw [Matrix.add_apply, Matrix.one_apply_ne h_ne, zero_add, sub_apply, one_apply_eq_self,
      Matrix.sub_apply, h_eq, sub_self]
  · exact mem_blockDiagAlg.1 b_mem i j h_sign

/-- Every block diagonal matrix near `1` is a product `(1 + lowerMask ε o Z) * b`, where
`b` is block diagonal, invertible and upper triangular for `o`. The parameters `Z` and `b`
can be taken in prescribed neighbourhoods of `0` and `1`. The order `o` may have ties. -/
theorem eventually_exists_lowerMask_mul_borel {P Q : Set (Matrix n n ℂ)}
    (hP : P ∈ 𝓝 0) (hQ : Q ∈ 𝓝 1) :
    ∀ᶠ y : Matrix n n ℂ in 𝓝 1, y ∈ blockDiagAlg ε →
      ∃ Z ∈ P, ∃ b ∈ Q, 1 + lowerMask ε o Z ∈ blockDiagAlg ε ∧ b ∈ blockDiagAlg ε ∧
        IsBorelMatrix o b ∧ y = (1 + lowerMask ε o Z) * b := by
  let L := (lowerMask ε o).restrictScalars ℝ
  have h_mem (Z : Matrix n n ℂ) : 1 + L Z ∈ blockDiagAlg ε :=
    add_mem (one_mem _) (mem_blockDiagAlg.2 fun i j h_sign ↦ by simp [L, h_sign])
  have h_idem (Z : Matrix n n ℂ) : lowerMask ε o (L Z) = lowerMask ε o Z := by
    ext i j
    simp +contextual [L]
  obtain ⟨ψ, ⟨hψ, hψ_one⟩, h_chart⟩ :=
    exists_borel_chart ε o L (E := fun Z ↦ 1 + Z) (.const_add 1 (hasStrictFDerivAt_id 0))
      (add_zero 1) h_mem h_idem
  have hZ : ∀ᶠ y in 𝓝 1, ψ y ∈ P := hψ.continuousAt (hψ_one ▸ hP)
  have h_borel : ∀ᶠ y in 𝓝 1, 1 + (1 - L) (ψ y) ∈ Q :=
    (continuousAt_const.add
      ((1 - L).continuous.continuousAt.comp hψ.continuousAt)).preimage_mem_nhds
      (by simpa [hψ_one] using hQ)
  filter_upwards [h_chart, hZ, h_borel] with y hy hZy hby hy_mem
  obtain ⟨hb, ⟨ha_mem, hb_mem⟩, hy_eq⟩ := hy hy_mem
  exact ⟨ψ y, hZy, _, hby, ha_mem, hb_mem, hb, hy_eq⟩

variable {ε ε' : n → ℤˣ} {o : n → ℤ} {M X : Type*} [AddCommGroup M] [Module ℂ M]
  [NormedAddCommGroup X] [NormedSpace ℂ X]

private lemma diagChar_one (w : n → ℤ) : diagChar w (1 : Matrix n n ℂ) = 1 := by
  simp only [diagChar, Matrix.one_apply_eq, _root_.one_zpow, prod_const_one]

private lemma isBorelMatrix_one : IsBorelMatrix o (1 : Matrix n n ℂ) :=
  ⟨blockTriangular_one, by rw [det_one]; exact one_ne_zero⟩

/-- Let `D` be a continuous family of `ℂ`-linear maps from `E` to `X`. If
`t ↦ f (t • Y)` has derivative `D (t • Y) Y` at every real `t`, for all `Y`, then `f` is complex
differentiable at `0` with derivative `D 0`. -/
theorem hasFDerivAt_of_rays
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → X)
    (D : E → E →L[ℂ] X) (hD_cont : Continuous D)
    (h_ray : ∀ (Y : E) (t : ℝ), HasDerivAt (fun s : ℝ ↦ f (s • Y)) (D (t • Y) Y) t) :
    HasFDerivAt f (D 0) 0 :=
  HasFDerivAt.of_rays hD_cont.continuousAt <| Filter.Eventually.of_forall fun Y t _ ↦ by
    simpa only [zero_add] using (h_ray Y t).hasDerivWithinAt

/-- The product of principal minors `weightMinors w` is continuous along a continuous family of
invertible matrices. -/
@[fun_prop]
theorem DiscreteSeries.continuous_weightMinors {X : Type*} {w : n → ℤ} [TopologicalSpace X]
    {f : X → Matrix n n ℂ} (hf : Continuous f) (h_det : ∀ a : X, (f a).det ≠ 0) :
    Continuous fun a : X ↦ weightMinors w (f a) :=
  continuous_iff_continuousAt.2 fun a ↦
    (analyticAt_weightMinors (h_det a)).continuousAt.comp hf.continuousAt

/-- For an integer vector `w`, let `w.kTypeNormSq` be the integral of the squared norm of
`weightMinors w k` (a product of principal minors of `k`) for the Haar measure of
`K = U(diag ε) ∩ U(n)`. It is positive. -/
@[simp]
theorem kTypeNormSq_pos (w : HCParam ε) : 0 < w.kTypeNormSq := by
  -- The integrand is continuous, nonnegative and nonzero at `k = 1`.
  have h_cont : Continuous fun k : maxCompactU ε ↦ ‖weightMinors w (k : USign ε)‖ ^ 2 :=
    (DiscreteSeries.continuous_weightMinors (continuous_U_iff_matrix.1 continuous_subtypeVal)
      fun k ↦ GeneralLinearGroup.det_ne_zero k.val.val).norm.pow 2
  unfold HCParam.kTypeNormSq
  exact integral_pos_of_integrable_nonneg_ne_zero (x := 1) h_cont
    (h_cont.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun k ↦ sq_nonneg _) (by
      change ‖weightMinors w (1 : Matrix n n ℂ)‖ ^ 2 ≠ 0
      rw [weightMinors_one, norm_one, one_pow]
      exact one_ne_zero)

/-- For `|s| = 1` the matrix `diag (s ^ o)` is invertible and triangular for the order `o`. -/
@[simp]
theorem isBorelMatrix_diagonal (s : Circle) :
    IsBorelMatrix o (diagonal fun i : n ↦ (s : ℂ) ^ o i) :=
  ⟨blockTriangular_diagonal _, by
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (Circle.coe_ne_zero s)⟩

/-- Let `ε'` be `1` or `ε`. An element of `U(diag ε)` that is block diagonal for `ε'` is joined to
`1` by a real analytic path of such elements. -/
theorem exists_analytic_path (hε : ε' = 1 ∨ ε' = ε) (g : USign ε)
    (hg : (g : Matrix n n ℂ) ∈ blockDiagAlg ε') :
    ∃ c : ℝ → USign ε,
      c 0 = 1 ∧
      c 1 = g ∧
      (∀ t : ℝ, AnalyticAt ℝ (fun s : ℝ ↦ (c s : Matrix n n ℂ)) t) ∧
      ∀ t : ℝ, (c t : Matrix n n ℂ) ∈ blockDiagAlg ε' := by
  have analytic (X : unitaryLie (signMatrix ε)) (t : ℝ) :
      AnalyticAt ℝ (fun s : ℝ ↦ (expU (s • X) : Matrix n n ℂ)) t :=
    (NormedSpace.exp_analytic _).comp (f := fun s : ℝ ↦ s • (X : Matrix n n ℂ))
      (analyticAt_id.smul analyticAt_const)
  obtain rfl | rfl := hε
  · -- No condition on the path: write `g` as a product of two exponentials.
    obtain ⟨X, Y, rfl⟩ := exists_eq_expU_mul_expU g
    exact ⟨fun t ↦ expU (t • X) * expU (t • Y),
      by dsimp only; rw [zero_smul, zero_smul, expU_zero, mul_one],
      by dsimp only; rw [one_smul, one_smul],
      fun t ↦ (analytic X t).mul (analytic Y t), fun _ ↦ mem_blockDiagAlg_one⟩
  · -- Here `g` lies in the compact subgroup, so it is the exponential of a block diagonal `X`.
    obtain ⟨X, exp_X, X_mem⟩ := exists_expU_eq_maxCompactU ⟨g, mem_maxCompactU.2 hg⟩
    refine ⟨fun t ↦ expU (t • X),
      by dsimp only; rw [zero_smul, expU_zero],
      by dsimp only; rw [one_smul, exp_X],
      analytic X, fun t ↦ ?_⟩
    rw [mem_blockDiagAlg_iff_commute] at X_mem ⊢
    exact (X_mem.smul_right t).exp_right

/-- A function on a product of copies of `U(diag ε)` that is holomorphic of weight `u` (with no
block condition) is continuous. -/
theorem IsHolOfWeight.continuous {u : Φ → n → ℤ} {F : (Φ → USign ε) → ℂ}
    (hF : IsHolOfWeight ε o u F) : Continuous F := by
  -- Taking `b = 1`: `F` agrees with its extension `F'`, which is analytic at every `h`.
  obtain ⟨F', hF'⟩ := hF
  have at_one (h : Φ → USign ε) : AnalyticAt ℂ F' (fun τ ↦ h τ) ∧ F' (fun τ ↦ h τ) = F h := by
    have h_at := hF' h 1 (fun _ ↦ isBorelMatrix_one)
      (fun _ ↦ ⟨mem_blockDiagAlg_one, mem_blockDiagAlg_one⟩)
    simpa only [Pi.one_apply, Matrix.mul_one, diagChar_one, prod_const_one, one_mul] using h_at
  refine .congr (continuous_iff_continuousAt.2 fun h ↦ ?_) fun h ↦ (at_one h).2
  exact (at_one h).1.continuousAt.comp_of_eq
    (continuous_pi fun τ ↦ continuous_U_iff_matrix.1 (continuous_apply τ)).continuousAt rfl

/-- A function `F` that is holomorphic of weight `u` (with no block condition) transforms by the
character `u` under right translation by `diagTorus ε t = diag t`, for `t` with `|t i| = 1`. -/
theorem IsHolOfWeight.apply_mul_diagTorus {u : Φ → n → ℤ} {F : (Φ → USign ε) → ℂ}
    (hF : IsHolOfWeight ε o u F) (h : Φ → USign ε) (t : n → Circle) :
    F (h * fun _ : Φ ↦ diagTorus ε t) = (∏ τ : Φ, ∏ i : n, (t i : ℂ) ^ u τ i) * F h := by
  -- Evaluate the extension `F'` at `h * diagTorus ε t` in two ways: with `b = diagTorus ε t` and
  -- with `b = 1`.
  obtain ⟨F', hF'⟩ := hF
  let z (τ : Φ) : Matrix n n ℂ := h τ * diagTorus ε t
  have h_borel : IsBorelMatrix o (diagTorus ε t : Matrix n n ℂ) :=
    ⟨blockTriangular_diagonal _, by
      change (diagonal fun i : n ↦ (t i : ℂ)).det ≠ 0
      rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ ↦ Circle.coe_ne_zero (t i)⟩
  have as_triangular : F' z = (∏ τ : Φ, ∏ i : n, (t i : ℂ) ^ u τ i) * F h := by
    have h_eq := (hF' h (fun _ ↦ diagTorus ε t) (fun _ ↦ h_borel)
      (fun _ ↦ ⟨mem_blockDiagAlg_one, mem_blockDiagAlg_one⟩)).right
    refine h_eq.trans (congrArg (· * F h) (Finset.prod_congr rfl fun τ _ ↦ ?_))
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [show (diagTorus ε t : Matrix n n ℂ) i i = t i from diagonal_apply_eq _ i]
  have as_unitary : F' z = F (h * fun _ ↦ diagTorus ε t) := by
    have h_eq := (hF' (fun τ ↦ h τ * diagTorus ε t) 1 (fun _ ↦ isBorelMatrix_one)
      (fun _ ↦ ⟨mem_blockDiagAlg_one, mem_blockDiagAlg_one⟩)).right
    simpa only [z, Subgroup.coe_mul, Units.val_mul, Pi.mul_def, Pi.one_apply, Matrix.mul_one,
      diagChar_one, prod_const_one, one_mul] using h_eq
  rw [← as_unitary, as_triangular]

/-- For injective `o`, weights `u τ` that are dominant within the blocks of `ε'` for the order `o`,
and invertible `a`, the function `g ↦ ∏ τ, weightMinors (u τ) (a * g τ)`, a product of principal
minors, is holomorphic of weight `u`: it extends analytically to products `g * b`, with `g` and `b`
block diagonal for `ε'` and `b` triangular, picking up the factor `∏ τ, diagChar (u τ) (b τ)`. -/
theorem isHolOfWeight_weightMinors {u : Φ → n → ℤ} (ho : o.Injective) (a : Matrix n n ℂ)
    (hu : ∀ τ : Φ, IsKDominant ε' o (u τ)) (ha_det : a.det ≠ 0) :
    IsHolOfWeight ε o u (fun g : Φ → USign ε ↦ ∏ τ : Φ, weightMinors (u τ) (a * g τ)) ε' := by
  -- The same formula, read on tuples of matrices, is the extension.
  refine ⟨fun z ↦ ∏ τ, weightMinors (u τ) (a * z τ), fun h b b_borel h_block ↦ ?_⟩
  have det_ah (τ : Φ) : (a * h τ).det ≠ 0 := by
    rw [det_mul]; exact mul_ne_zero ha_det (GeneralLinearGroup.det_ne_zero (h τ).val)
  have det_ahb (τ : Φ) : (a * (h τ * b τ)).det ≠ 0 := by
    rw [← mul_assoc, det_mul]; exact mul_ne_zero (det_ah τ) (b_borel τ).2
  have minors_mul (τ : Φ) : weightMinors (u τ) (a * (h τ * b τ)) =
      diagChar (u τ) (b τ) * weightMinors (u τ) (a * h τ) := by
    rw [← mul_assoc, (hu τ).weightMinors_mul_borel ho (det_ah τ) (h_block τ).2 (b_borel τ),
      mul_comm]
  refine ⟨Finset.analyticAt_fun_prod univ fun τ _ ↦ ?_,
    by simp only [minors_mul, prod_mul_distrib]⟩
  exact (analyticAt_weightMinors (det_ahb τ)).comp_of_eq
    (analyticAt_const.mul ((proj (R := ℂ) (φ := fun _ : Φ ↦ Matrix n n ℂ) τ).analyticAt _)) rfl

/-- Let `o` be injective. An element of `U(diag ε)` that is triangular for the order `o` is
diagonal, with entries `exp (θ i * I)` of norm one. -/
theorem IsBorelMatrix.exists_eq_diagonal_exp (ho : o.Injective) {t : USign ε}
    (ht : IsBorelMatrix o t) :
    ∃ θ : n → ℝ, (t : Matrix n n ℂ) = diagonal fun i : n ↦ cexp (θ i * I) := by
  -- The inverse of `t` is triangular and equals `signMatrix * tᴴ * signMatrix`: so `t` vanishes on
  -- both sides of the diagonal, and the diagonal entries have norm one.
  have norm_one (i : n) : ‖(t : Matrix n n ℂ) i i‖ = 1 := by
    have norm_inv : ‖(t : Matrix n n ℂ) i i‖⁻¹ = ‖(t : Matrix n n ℂ) i i‖ := by
      rw [← _root_.norm_inv, ← ht.inv_apply_diag ho i, inv_coe_eq_mul_conjTranspose_mul t,
        signMatrix_mul_conjTranspose_mul_apply, norm_mul, norm_mul, Complex.norm_intCast,
        abs_unit_intCast, Complex.norm_conj, one_mul, mul_one]
    have h_ne : ‖(t : Matrix n n ℂ) i i‖ ≠ 0 := norm_ne_zero_iff.2 (ht.diag_ne_zero ho i)
    have h_mul : ‖(t : Matrix n n ℂ) i i‖ * ‖(t : Matrix n n ℂ) i i‖ = 1 :=
      (congrArg (‖(t : Matrix n n ℂ) i i‖ * ·) norm_inv.symm).trans (mul_inv_cancel₀ h_ne)
    exact (mul_self_eq_one_iff.1 h_mul).resolve_right
      (ne_of_gt (lt_of_lt_of_le (neg_lt_zero.2 one_pos) (norm_nonneg _)))
  refine ⟨fun i ↦ arg ((t : Matrix n n ℂ) i i), ext fun i j ↦ ?_⟩
  obtain rfl | hij := eq_or_ne i j
  · rw [diagonal_apply_eq]
    have h := norm_mul_exp_arg_mul_I ((t : Matrix n n ℂ) i i)
    rw [norm_one i, Complex.ofReal_one, one_mul] at h
    exact h.symm
  · rw [diagonal_apply_ne _ hij]
    obtain h_lt | h_gt := (ho.ne hij).lt_or_gt
    · have h0 := ht.inv.1 h_lt
      rw [inv_coe_eq_mul_conjTranspose_mul t, signMatrix_mul_conjTranspose_mul_apply] at h0
      have h_ne_j : ((ε j : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Units.ne_zero (ε j))
      have h_ne_i : ((ε i : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Units.ne_zero (ε i))
      have h_conj : conj ((t : Matrix n n ℂ) i j) = 0 :=
        (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right h_ne_i)).resolve_left h_ne_j
      exact (map_eq_zero (starRingEnd ℂ)).1 h_conj
    · exact ht.1 h_gt

/-- Let `x` be a highest vector of weight `u` in the `gl n`-module `ρ` for the blocks of `ε'` and
the order `-o`, with `o` injective: `E a a` acts on `x` by `u a`, and `E a b` kills it if
`ε' a = ε' b` and `o a < o b`. Then a matrix `Y` that is block diagonal for `ε'` and upper
triangular for `o` acts on `x` by the scalar `∑ a, u a * Y a a`. -/
theorem HCParam.IsKHighest.apply_triangular (ho : o.Injective) {ρ : GlModule n M} {u : n → ℤ}
    {x : M} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x) (Y : Matrix n n ℂ)
    (hY_block : Y ∈ blockDiagAlg ε') (hY_tri : Y.BlockTriangular o) :
    ρ Y x = (∑ a : n, u a * Y a a) • x := by
  obtain ⟨h_weight, h_kill⟩ := hx
  have off_diag (a b : n) (hab : b ≠ a) : Y a b • ρ.E a b x = 0 := by
    by_cases h_sign : ε' a = ε' b
    · obtain h_lt | h_gt := (ho.ne hab).lt_or_gt
      · rw [hY_tri h_lt, zero_smul]
      · rw [h_kill a b h_sign (neg_lt_neg h_gt), smul_zero]
    · rw [mem_blockDiagAlg.1 hY_block a b h_sign, zero_smul]
  have row (a : n) : ∑ b : n, Y a b • ρ.E a b x = (u a * Y a a) • x := by
    rw [Fintype.sum_eq_single a (off_diag a), h_weight, smul_smul, mul_comm]
  rw [ρ.apply_eq_sum Y, LinearMap.sum_apply, sum_smul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  exact row a

/-- A matrix `t` of `U(diag ε)` that is the diagonal matrix of the numbers `exp (θ i * I)` is the
exponential `expU Y` of an element `Y` of the Lie algebra `unitaryLie (signMatrix ε)` whose matrix
is the diagonal matrix of the numbers `θ i * I`. -/
private lemma exists_expU_eq_of_eq_diagonal_exp {t : USign ε} {θ : n → ℝ}
    (hθ : (t : Matrix n n ℂ) = diagonal fun i : n ↦ cexp (θ i * I)) :
    ∃ Y : unitaryLie (signMatrix ε),
      (Y : Matrix n n ℂ) = diagonal (fun a ↦ (θ a : ℂ) * I) ∧ expU Y = t := by
  refine ⟨⟨diagonal fun a ↦ (θ a : ℂ) * I, ?_⟩, rfl, ?_⟩
  · change (diagonal fun a ↦ (θ a : ℂ) * I)ᴴ * signMatrix ε +
      signMatrix ε * (diagonal fun a ↦ (θ a : ℂ) * I) = 0
    ext i j
    rw [Matrix.add_apply, Matrix.zero_apply, signMatrix, mul_diagonal, diagonal_mul,
      conjTranspose_apply, star_def]
    obtain rfl | hij := eq_or_ne i j
    · rw [diagonal_apply_eq, map_mul, conj_ofReal, conj_I, mul_neg, neg_mul, mul_comm,
        neg_add_cancel]
    · rw [diagonal_apply_ne _ hij.symm, diagonal_apply_ne _ hij, map_zero, zero_mul, mul_zero,
        add_zero]
  · refine Subtype.ext (Units.ext ?_)
    change NormedSpace.exp (diagonal fun a ↦ (θ a : ℂ) * I) = (t : Matrix n n ℂ)
    rw [hθ, exp_diagonal, Pi.exp_def, exp_eq_exp_ℂ]

namespace HCParam.IsKHighest

section CoeffMap

variable (ho : o.Injective) {ρ : GlModule n M} {u : n → ℤ} {x : M} {c : USign ε → M →ₗ[ℂ] X}
  (hx : (toHCParam ε' (-o)).IsKHighest ρ u x) (hc : ρ.IsCoeffMap c)

include ho hx hc

/-- Let `x` be a highest vector of weight `u` for the order `-o` and the blocks of `ε'` (see
`New.HCParam.IsKHighest.apply_triangular`), with `o` injective, and let `c` be a coefficient map for
`ρ` (`s ↦ c (h * expU (s • Y)) v` has derivative `c (h * expU (s • Y)) (ρ Y v)` for `Y` in the Lie
algebra). Right multiplication by an element `t` of `U(diag ε)` that is triangular for `o`
multiplies `c h x` by `diagChar u t = ∏ i, t i i ^ u i`. -/
theorem coef_mul_triangular (h t : USign ε) (ht : IsBorelMatrix o t) :
    c (h * t) x = diagChar u t • c h x := by
  -- `t` is diagonal with entries `exp (θ i * I)`, so `t = exp Y` with `Y` diagonal.
  obtain ⟨θ, hθ⟩ := ht.exists_eq_diagonal_exp ho
  obtain ⟨Y, hY, exp_Y⟩ := exists_expU_eq_of_eq_diagonal_exp hθ
  let lam : ℂ := ∑ a : n, u a * (θ a * I)
  have act_Y : ρ Y x = lam • x := by
    rw [hx.apply_triangular ho Y (hY ▸ diagonal_mem_blockDiagAlg _)
      (hY ▸ blockTriangular_diagonal _)]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hY, diagonal_apply_eq]
  -- Along `expU (s • Y)` the coefficient grows by the weight `lam` of `Y`; the factor `cexp` undoes
  -- it, so `f` is constant.
  let f (s : ℝ) : X := cexp ((1 - s) * lam) • c (h * expU (s • Y)) x
  have deriv_zero (s : ℝ) : HasDerivAt f 0 s := by
    have factor : HasDerivAt (fun s : ℝ ↦ cexp ((1 - s) * lam)) (cexp ((1 - s) * lam) * -lam) s :=
      ((hasDerivAt_mul_const lam).comp_const_sub 1 (s : ℂ)).cexp.comp_ofReal
    refine (factor.smul (hc h Y x s)).congr_deriv ?_
    rw [act_Y, map_smul, smul_smul, ← add_smul, mul_neg, mul_comm (cexp _) lam, add_neg_cancel,
      zero_smul]
  have f_const : f 1 = f 0 := is_const_of_deriv_eq_zero
    (fun s ↦ (deriv_zero s).differentiableAt) (fun s ↦ (deriv_zero s).deriv) 1 0
  have hf1 : f 1 = c (h * t) x := by
    dsimp only [f]
    rw [Complex.ofReal_one, sub_self, zero_mul, Complex.exp_zero, one_smul, one_smul, exp_Y]
  have hf0 : f 0 = diagChar u t • c h x := by
    dsimp only [f]
    rw [Complex.ofReal_zero, sub_zero, one_mul, zero_smul, expU_zero, mul_one, diagChar]
    congr 1
    rw [exp_sum]
    exact Finset.prod_congr rfl fun a _ ↦ by
      rw [Complex.exp_intCast_mul, hθ, diagonal_apply_eq]
  rw [← hf1, ← hf0, f_const]

/-- Under the hypotheses of `New.HCParam.IsKHighest.coef_mul_triangular` (`x` highest of weight
`u`, `c` a coefficient map), the vector `diagChar u b • c h x` depends only on the product `h * b`
of `h` in `U(diag ε)` and an invertible triangular matrix `b`. -/
theorem diagChar_smul_coeffMap_eq {h h' : USign ε} {b b' : Matrix n n ℂ} (hb : IsBorelMatrix o b)
    (hb' : IsBorelMatrix o b') (h_eq : (h' : Matrix n n ℂ) * b' = h * b) :
    diagChar u b' • c h' x = diagChar u b • c h x := by
  -- write `h' = h * t`; then `t = b * b'⁻¹` is triangular
  obtain ⟨t, rfl⟩ : ∃ t : USign ε, h * t = h' := mul_left_surjective h h'
  obtain rfl : t * b' = b := by
    rw [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc] at h_eq
    exact h.val.isUnit.mul_left_cancel h_eq
  have ht : IsBorelMatrix o t := by
    have h_prod := hb.mul hb'.inv
    rwa [mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 hb'.2)] at h_prod
  have char_mul : diagChar u (t * b') = diagChar u b' * diagChar u t := by
    simpa only [diagChar, Matrix.diagChar_def] using
      (ht.1.diagChar_mul hb'.1 ho u).trans (mul_comm _ _)
  rw [hx.coef_mul_triangular ho hc h t ht, smul_smul, char_mul]

end CoeffMap

end HCParam.IsKHighest

/-- The exponential of `lowerLiePart ε ε' o 0 Z = N - J Nᴴ J` is block diagonal for `ε'`. Here
`J = diag ε` and `N` is the part of `Z` below the diagonal for `o` inside the blocks of `ε'`. -/
lemma exp_lowerLiePart_zero_mem_blockDiagAlg (Z : Matrix n n ℂ) :
    NormedSpace.exp (lowerLiePart ε ε' o 0 Z) ∈ blockDiagAlg ε' := by
  rw [lowerLiePart_zero_eq_tauCeti, mem_blockDiagAlg]
  exact TauCeti.Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero.mp
    (TauCeti.DiscreteSeries.exp_lowerLiePart_mem_blockDiagonalSubalgebra ε ε' o 0 Z)

/-- Let `x` be highest of weight `u` for the order `-o` and the blocks of `ε'`, with `o` injective.
Then `lowerLiePart ε ε' o 0 Y = N - J Nᴴ J` acts on `x` as `N = lowerMask ε' o Y`: the strictly
upper triangular part `J Nᴴ J` kills `x`. -/
lemma HCParam.IsKHighest.apply_lowerLiePart_zero (ho : o.Injective) {ρ : GlModule n M}
    {u : n → ℤ} {x : M} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x) (Y : Matrix n n ℂ) :
    ρ (lowerLiePart ε ε' o 0 Y) x = ρ (lowerMask ε' o Y) x := by
  let U : Matrix n n ℂ := signMatrix ε * (lowerMask ε' o Y)ᴴ * signMatrix ε
  have eq_lower_sub : lowerLiePart ε ε' o 0 Y = lowerMask ε' o Y - U :=
    lowerLiePart_zero_eq ε ε' o Y
  -- The signed adjoint is supported strictly above the diagonal within each sign block.
  have U_zero {i j : n} (h : ¬ (o i < o j ∧ ε' j = ε' i)) : U i j = 0 := by
    simp [U, signMatrix_mul_conjTranspose_mul_apply, h]
  have U_block : U ∈ blockDiagAlg ε' :=
    mem_blockDiagAlg.2 fun _ _ hij ↦ U_zero fun h ↦ hij h.2.symm
  have U_tri : U.BlockTriangular o := fun _ _ hij ↦ U_zero fun h ↦ hij.not_gt h.1
  have U_diag (a : n) : U a a = 0 := U_zero fun h ↦ lt_irrefl _ h.1
  have U_apply : ρ U x = 0 := by
    rw [hx.apply_triangular ho U U_block U_tri]
    simp only [U_diag, mul_zero, sum_const_zero, zero_smul]
  rw [eq_lower_sub, map_sub, LinearMap.sub_apply, U_apply, sub_zero]

/-- The matrices `lowerLiePart ε ε' o 0 Z` and `Z` have the same entries below the diagonal for `o`
inside the blocks of `ε'`. -/
lemma lowerMask_lowerLiePart_zero (Z : Matrix n n ℂ) :
    lowerMask ε' o (lowerLiePart ε ε' o 0 Z) = lowerMask ε' o Z := by
  rw [lowerLiePart_zero_eq_tauCeti]
  ext i j
  simpa only [lowerMask_apply, TauCeti.DiscreteSeries.lowerMask_apply] using
    congrFun₂ (TauCeti.DiscreteSeries.lowerMask_lowerLiePart ε ε' o 0 Z) i j

/-- Let `x` be highest for the order `-o` and the blocks of `ε'`, with `o` injective, and let `c` be
a continuous coefficient map for `ρ` (its derivative along `exp (s • Y)` is given by `ρ Y`). Write
`v Z = lowerLiePart ε ε' o 0 Z = N - J Nᴴ J`, with `J = diag ε` and `N` the part of `Z` below the
diagonal inside the blocks of `ε'`. Then `Z ↦ c (h * exp (v Z)) x` is complex differentiable at `0`,
although `v` is only real linear. -/
theorem HCParam.IsKHighest.differentiableAt_coeffMap_expU (ho : o.Injective) {ρ : GlModule n M}
    {u : n → ℤ} {x : M} {c : USign ε → M →ₗ[ℂ] X} (hx : (toHCParam ε' (-o)).IsKHighest ρ u x)
    (hc : ρ.IsCoeffMap c) (hc_cont : ∀ y : M, Continuous fun h : USign ε ↦ c h y) (h : USign ε) :
    DifferentiableAt ℂ (fun Z : Matrix n n ℂ ↦
      c (h * expU ⟨lowerLiePart ε ε' o 0 Z, lowerLiePart_mem_unitaryLie ε ε' o 0 Z⟩) x) 0 := by
  let v (Z : Matrix n n ℂ) : unitaryLie (signMatrix ε) :=
    ⟨lowerLiePart ε ε' o 0 Z, lowerLiePart_mem_unitaryLie ε ε' o 0 Z⟩
  -- The upper part of `v Y` kills `x`, so the derivative along real rays is complex linear.
  let D (Z : Matrix n n ℂ) : Matrix n n ℂ →L[ℂ] X :=
    ((c (h * expU (v Z)) ∘ₗ ρ.ρ.flip x) ∘ₗ
      (lowerMask ε' o : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)).toContinuousLinearMap
  have D_cont : Continuous D :=
    continuous_clm_apply.2 fun Y ↦ (hc_cont _).comp
      (continuous_const.mul
        (continuous_expU.comp ((lowerLiePart ε ε' o 0).continuous.subtype_mk _)))
  have D_apply (Y Z : Matrix n n ℂ) : D Z Y = c (h * expU (v Z)) (ρ (v Y : Matrix n n ℂ) x) := by
    rw [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.flip_apply, ContinuousLinearMap.coe_coe, ← hx.apply_lowerLiePart_zero ho]
  have ray (Y : Matrix n n ℂ) (t : ℝ) :
      HasDerivAt (fun t : ℝ ↦ c (h * expU (v (t • Y))) x) (D (t • Y) Y) t := by
    have v_smul (s : ℝ) : v (s • Y) = s • v Y :=
      Subtype.ext (map_smul (lowerLiePart ε ε' o 0) s Y)
    simpa only [D_apply, v_smul] using hc h (v Y) x t
  exact (hasFDerivAt_of_rays (fun Z ↦ c (h * expU (v Z)) x) D D_cont ray).differentiableAt

variable (ε ε' o) in
/-- The factorisations `(h, b)` of `blockDiagPart ε' y` with `h` in `U(diag ε)` and `b` invertible
and triangular for `o`, both block diagonal for `ε'`. -/
private abbrev borelFactors (y : Matrix n n ℂ) : Set (USign ε × Matrix n n ℂ) :=
  {(h, b) | IsBorelMatrix o b ∧ (↑h ∈ blockDiagAlg ε' ∧ b ∈ blockDiagAlg ε') ∧
    blockDiagPart ε' y = h * b}

/-- Let `x` be highest of weight `u` for the order `-o` and the blocks of `ε'`, with `o` injective,
and let `c` be a continuous coefficient map for `ρ`. If `extend` agrees with
`(h, b) ↦ diagChar u b • c h x` on every factorisation in `borelFactors ε ε' o y`, then at every
`y` with `(borelFactors ε ε' o y).Nonempty`, `extend` is complex differentiable at `y` and
`borelFactors ε ε' o` remains nonempty on a neighbourhood of `y`. -/
private lemma HCParam.IsKHighest.differentiableAt_borelExtension (ho : o.Injective)
    {ρ : GlModule n M} {u : n → ℤ} {x : M} {c : USign ε → M →ₗ[ℂ] X}
    (hx : (toHCParam ε' (-o)).IsKHighest ρ u x) (hc : ρ.IsCoeffMap c)
    (hc_cont : ∀ y : M, Continuous fun h : USign ε ↦ c h y) {extend : Matrix n n ℂ → X}
    (extend_eq : ∀ y, ∀ p ∈ borelFactors ε ε' o y, diagChar u p.2 • c p.1 x = extend y)
    {y : Matrix n n ℂ} (hy : (borelFactors ε ε' o y).Nonempty) :
    DifferentiableAt ℂ extend y ∧ ∀ᶠ y' in 𝓝 y, (borelFactors ε ε' o y').Nonempty := by
  -- The chart `Z ↦ exp (v Z) * (1 + Z - v Z)` at `1`, with local inverse `ψ`.
  let v : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := lowerLiePart ε ε' o 0
  obtain ⟨ψ, ⟨ψ_deriv, ψ_one⟩, chart⟩ := exists_borel_chart ε' o v hasStrictFDerivAt_exp_zero
    NormedSpace.exp_zero exp_lowerLiePart_zero_mem_blockDiagAlg lowerMask_lowerLiePart_zero
  -- the real derivative of `ψ` at `1` is the identity, which is complex linear
  have ψ_complex : HasFDerivAt ψ (ContinuousLinearMap.id ℂ (Matrix n n ℂ)) 1 :=
    .of_isLittleO ψ_deriv.isLittleO
  obtain ⟨⟨h, b⟩, hb : IsBorelMatrix o b, ⟨h_mem, b_mem⟩, y_eq : blockDiagPart ε' y = h * b⟩ := hy
  -- `shift` takes the block diagonal part of `h⁻¹ * y' * b⁻¹`, so sends `y` to `1`.
  let shift : Matrix n n ℂ →L[ℂ] Matrix n n ℂ :=
    blockDiagPart ε' ∘L mulLeftRight ℂ (Matrix n n ℂ) (h : Matrix n n ℂ)⁻¹ b⁻¹
  have h_det : IsUnit (h : Matrix n n ℂ).det :=
    isUnit_iff_ne_zero.2 (GeneralLinearGroup.det_ne_zero h.val)
  have b_det : IsUnit b.det := isUnit_iff_ne_zero.2 hb.2
  have shift_y : shift y = 1 := by
    change blockDiagPart ε' ((h : Matrix n n ℂ)⁻¹ * y * b⁻¹) = 1
    rw [blockDiagPart_mul_right (blockDiagAlg.inv_mem b_mem),
      blockDiagPart_mul_left (blockDiagAlg.inv_mem h_mem), y_eq,
      ← Matrix.mul_assoc, nonsing_inv_mul _ h_det, Matrix.one_mul, mul_nonsing_inv _ b_det]
  let unit (Z : Matrix n n ℂ) : USign ε := h * expU ⟨v Z, lowerLiePart_mem_unitaryLie ε ε' o 0 Z⟩
  let tri (Z : Matrix n n ℂ) : Matrix n n ℂ := 1 + (1 - v) Z
  have factor : ∀ᶠ y' in 𝓝 y, IsBorelMatrix o (tri (ψ (shift y'))) ∧
      (unit (ψ (shift y')), tri (ψ (shift y')) * b) ∈ borelFactors ε ε' o y' := by
    filter_upwards [shift.cont.tendsto' y 1 shift_y chart] with y' hy'
    obtain ⟨tri_borel, ⟨exp_mem, tri_mem⟩, shift_eq⟩ := hy' (blockDiagPart_mem _)
    refine ⟨tri_borel, tri_borel.mul hb, ⟨mul_mem h_mem exp_mem, mul_mem tri_mem b_mem⟩, ?_⟩
    have h_mul := congrArg (fun z : Matrix n n ℂ ↦ (h : Matrix n n ℂ) * z * b) shift_eq
    change (h : Matrix n n ℂ) * blockDiagPart ε' ((h : Matrix n n ℂ)⁻¹ * y' * b⁻¹) * b =
      (h : Matrix n n ℂ) *
        (NormedSpace.exp (v (ψ (shift y'))) * tri (ψ (shift y'))) * b at h_mul
    rw [blockDiagPart_mul_right (blockDiagAlg.inv_mem b_mem),
      blockDiagPart_mul_left (blockDiagAlg.inv_mem h_mem),
      ← Matrix.mul_assoc (h : Matrix n n ℂ), ← Matrix.mul_assoc (h : Matrix n n ℂ),
      mul_nonsing_inv _ h_det, Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ b_det,
      Matrix.mul_one] at h_mul
    rw [h_mul]
    dsimp only [unit]
    rw [Subgroup.coe_mul, Units.val_mul]
    change (h : Matrix n n ℂ) * (NormedSpace.exp (v (ψ (shift y'))) * tri (ψ (shift y'))) * b =
      (h : Matrix n n ℂ) * NormedSpace.exp (v (ψ (shift y'))) * (tri (ψ (shift y')) * b)
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  refine ⟨?_, factor.mono fun y' hy' ↦ Set.nonempty_of_mem hy'.2⟩
  let inChart (Z : Matrix n n ℂ) : X :=
    (diagChar u (1 + Z) * diagChar u b) • c (unit Z) x
  have comp_diff : DifferentiableAt ℂ (inChart ∘ ψ) (shift y) := by
    rw [shift_y]
    refine .comp 1 ?_ ψ_complex.differentiableAt
    rw [ψ_one]
    have h_entry (i : n) : AnalyticAt ℂ (fun Z : Matrix n n ℂ ↦ (1 + Z) i i) 0 :=
      analyticAt_const.add
        ((ContinuousLinearMap.mk
          ({ toFun Z := Z i i
             map_add' _ _ := rfl
             map_smul' _ _ := rfl } : Matrix n n ℂ →ₗ[ℂ] ℂ)
          ((continuous_apply i).comp (continuous_apply i))).analyticAt 0)
    have h_char : DifferentiableAt ℂ
        (fun Z : Matrix n n ℂ ↦ diagChar u (1 + Z) * diagChar u b) 0 :=
      ((Finset.analyticAt_fun_prod univ fun i _ ↦
        (h_entry i).zpow (by rw [add_zero, Matrix.one_apply_eq]; exact one_ne_zero)).mul
          analyticAt_const).differentiableAt
    exact .smul h_char (hx.differentiableAt_coeffMap_expU ho hc hc_cont h)
  -- Near `y` we have `extend = inChart ∘ ψ ∘ shift`, because `v Z` has zero diagonal.
  have tri_diag (Z : Matrix n n ℂ) (i : n) : tri Z i i = (1 + Z) i i := by
    dsimp only [tri, v]
    simp [Matrix.add_apply, Matrix.sub_apply, lowerLiePart_zero_eq_tauCeti]
  refine (comp_diff.comp y shift.differentiableAt).congr_of_eventuallyEq (factor.mono ?_)
  rintro y' ⟨tri_borel, h_factor⟩
  change extend y' = inChart (ψ (shift y'))
  simp only [← extend_eq y' _ h_factor, inChart, diagChar, tri_borel.mul_apply_diag ho hb,
    tri_diag, mul_zpow, prod_mul_distrib]

/-- Let `o` be injective. For each `τ` let `x τ` be a `K`-highest vector of weight `u τ` in the
`gl n`-module `ρ τ` for the parameter `-o` and signs `ε'`: each `E a a` acts on it by `u τ a`, and
`E a b` kills it when `ε' a = ε' b` and `o a < o b`. Let `c τ` be a continuous coefficient map for
`ρ τ`: the maps `c τ h : M → X` are linear, and `t ↦ c τ (h * exp (t • Y)) v` has derivative
`c τ (h * exp (t • Y)) (ρ τ Y v)` for `Y` in the Lie algebra of `U(diag ε)`. Let `ℓ` be a continuous
multilinear form. Then `h ↦ ℓ fun τ ↦ c τ (h τ) (x τ)` is holomorphic of weight `u`: it extends
analytically to products `h * b` with `b` invertible and triangular for `o` and `h`, `b` block
diagonal for `ε'`, with factor `∏ τ, diagChar (u τ) (b τ)`. -/
theorem HCParam.IsKHighest.isHolOfWeight_coeffMap (ho : o.Injective) {ρ : Φ → GlModule n M}
    {u : Φ → n → ℤ} {x : Φ → M} {c : Φ → USign ε → M →ₗ[ℂ] X}
    (hx : ∀ τ : Φ, (toHCParam ε' (-o)).IsKHighest (ρ τ) (u τ) (x τ))
    (hc : ∀ τ : Φ, (ρ τ).IsCoeffMap (c τ)) (ℓ : ContinuousMultilinearMap ℂ (fun _ : Φ ↦ X) ℂ)
    (hc_cont : ∀ (τ : Φ) (y : M), Continuous fun h : USign ε ↦ c τ h y) :
    IsHolOfWeight ε o u (fun h : Φ → USign ε ↦ ℓ fun τ : Φ ↦ c τ (h τ) (x τ)) ε' := by
  -- Extend `h ↦ c τ h (x τ)` by `extend τ (h * b) = diagChar (u τ) b • c τ h (x τ)`, show that this
  -- is well defined and complex differentiable (in the chart of `exists_borel_chart`), and compose
  -- with `ℓ`.
  have well_defined (τ : Φ) (y : Matrix n n ℂ) :
      ∃ z : X, ∀ p ∈ borelFactors ε ε' o y, diagChar (u τ) p.2 • c τ p.1 (x τ) = z := by
    refine ((borelFactors ε ε' o y).pairwise_eq_iff_exists_eq _).1 ?_
    rintro ⟨h', b'⟩ ⟨hb', -, y_eq'⟩ ⟨h, b⟩ ⟨hb, -, y_eq⟩ -
    exact (hx τ).diagChar_smul_coeffMap_eq ho (hc τ) hb hb' (y_eq'.symm.trans y_eq)
  choose extend extend_eq using well_defined
  have differentiable (τ : Φ) (y : Matrix n n ℂ) (hy : (borelFactors ε ε' o y).Nonempty) :
      DifferentiableAt ℂ (extend τ) y ∧ ∀ᶠ y' in 𝓝 y, (borelFactors ε ε' o y').Nonempty :=
    (hx τ).differentiableAt_borelExtension ho (hc τ) (hc_cont τ) (extend_eq τ) hy
  refine ⟨fun z ↦ ℓ fun τ ↦ extend τ (z τ), fun h b hb h_block ↦ ?_⟩
  have mem (τ : Φ) : (h τ, b τ) ∈ borelFactors ε ε' o (h τ * b τ) :=
    ⟨hb τ, h_block τ, blockDiagPart_of_mem (mul_mem (h_block τ).1 (h_block τ).2)⟩
  refine ⟨analyticAt_of_eventually_differentiableAt ?_, by
    simp only [← extend_eq _ _ (h _, b _) (mem _), ℓ.map_smul_univ, smul_eq_mul]⟩
  have all_near : ∀ᶠ y in 𝓝 (fun τ ↦ h τ * b τ), ∀ τ, DifferentiableAt ℂ (extend τ) (y τ) :=
    nhds_pi.le (eventually_pi fun τ ↦
      (differentiable τ _ ⟨_, mem τ⟩).2.mono fun y hy ↦ (differentiable τ y hy).1)
  exact all_near.mono fun y hy ↦ ℓ.analyticAt.differentiableAt.comp y
    (differentiableAt_pi.2 fun τ ↦
      (hy τ).comp y (proj (R := ℂ) (φ := fun _ : Φ ↦ Matrix n n ℂ) τ).differentiableAt)

variable (ε o) in
/-- The translates of `x` by the circle `diag (s ^ o)` factor through an entire curve `A` from `1`
and a fixed block diagonal triangular `b`: `diag (s ^ o) * x = A s * (diag (s ^ o) * b)` for
`|s| = 1`. The diagonal of `b` gives the product of minors `weightMinors w x`. -/
structure IsCircleFactorization (w : n → ℤ) (x : Matrix n n ℂ) (A : ℂ → Matrix n n ℂ)
    (b : Matrix n n ℂ) : Prop where
  /-- `b` is block diagonal for `ε`. -/
  mem_blockDiagAlg : b ∈ blockDiagAlg ε
  /-- `b` is invertible and triangular for the order `o`. -/
  isBorelMatrix : IsBorelMatrix o b
  /-- `A` is entire. -/
  analyticAt : ∀ s : ℂ, AnalyticAt ℂ A s
  /-- `A` starts at the identity. -/
  apply_zero : A 0 = 1
  /-- The product of minors `weightMinors w x` is `∏ i, b i i ^ w i`. -/
  weightMinors_eq : weightMinors w x = diagChar w b
  /-- The factorisation on the unit circle. -/
  diagonal_mul_eq : ∀ s : Circle,
    diagonal (fun i : n ↦ (s : ℂ) ^ o i) * x = A s * (diagonal (fun i : n ↦ (s : ℂ) ^ o i) * b)

omit [Fintype n] in
private theorem signMatrix_eq_tauCeti (ε : n → ℤˣ) :
    signMatrix ε = TauCeti.Fock.signMatrix ε := by
  ext i j
  simp [signMatrix, TauCeti.Fock.signMatrix_eq_diagonal]

private theorem mem_blockDiagAlg_iff_tauCeti {x : Matrix n n ℂ} :
    x ∈ blockDiagAlg ε ↔ x ∈ TauCeti.Fock.blockDiagonalSubalgebra ε := by
  rw [blockDiagAlg, TauCeti.Fock.blockDiagonalSubalgebra_def, signMatrix_eq_tauCeti]

private def toTauCetiUSign (g : USign ε) : TauCeti.Fock.unitaryGroup ε :=
  ⟨g.val, by simpa only [TauCeti.Fock.unitaryGroup, ← signMatrix_eq_tauCeti] using g.property⟩

private def ofTauCetiUSign (g : TauCeti.Fock.unitaryGroup ε) : USign ε :=
  ⟨g.val, by simpa only [USign, U, signMatrix_eq_tauCeti] using g.property⟩

/-- Let `o` be injective, `w` dominant within the blocks of `ε` (`w j ≤ w i` whenever `ε i = ε j`
and `o i < o j`) and `P` a neighbourhood of `1`. Then each block diagonal `x` (commuting with
`diag ε`) near `1` has a circle factorisation (`New.IsCircleFactorization`), and its entire curve
`A` maps the closed unit disc into `P`. Such a factorisation is an entire curve `A` from `1` and a
fixed block diagonal `b`, triangular for `o`, with `diag (s ^ o) * x = A s * (diag (s ^ o) * b)` for
`|s| = 1`, where the diagonal of `b` gives `weightMinors w x`. -/
lemma eventually_exists_isCircleFactorization (ho : o.Injective) {w : n → ℤ}
    {P : Set (Matrix n n ℂ)} (hw : IsKDominant ε o w) (hP : P ∈ 𝓝 1) :
    ∀ᶠ x : Matrix n n ℂ in 𝓝 1, x ∈ blockDiagAlg ε →
      ∃ (A : ℂ → Matrix n n ℂ) (b : Matrix n n ℂ),
        IsCircleFactorization ε o w x A b ∧ ∀ s ∈ closedBall (0 : ℂ) 1, A s ∈ P := by
  have hdet : ∀ᶠ x : Matrix n n ℂ in 𝓝 1, x.det ≠ 0 :=
    (continuous_id.matrix_det.tendsto (1 : Matrix n n ℂ)).eventually
      (isOpen_ne.mem_nhds (by simp))
  let e : (n → n → ℂ) ≃L[ℂ] Matrix n n ℂ := (Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv
  filter_upwards [TauCeti.DiscreteSeries.eventually_exists_isCircleFactorization ho
    (TauCeti.isKDominant_iff.2 hw) hP, hdet] with x hx hx_det hx_mem
  obtain ⟨A, b, hfac, hA_mem⟩ := hx (mem_blockDiagAlg_iff_tauCeti.1 hx_mem)
  refine ⟨A, (b : Matrix n n ℂ),
    { mem_blockDiagAlg := mem_blockDiagAlg_iff_tauCeti.2 hfac.mem_blockDiagonalSubalgebra
      isBorelMatrix :=
        ⟨TauCeti.mem_blockTriangularGroup_iff.1 hfac.mem_blockTriangularGroup,
          GeneralLinearGroup.det_ne_zero b⟩
      analyticAt := fun s ↦ (e.toContinuousLinearMap.analyticAt _).comp
        (AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦ hfac.analyticAt i j s)
      apply_zero := hfac.apply_zero
      weightMinors_eq := by
        rw [weightMinors_eq_principalMinorProd hx_det, hfac.principalMinorProd_eq,
          Matrix.diagChar_def, diagChar]
      diagonal_mul_eq := hfac.diagonal_mul_eq }, hA_mem⟩

namespace IsHolOfWeight

private theorem toTauCeti {u : Φ → n → ℤ} {F : (Φ → USign ε) → ℂ}
    (hF : IsHolOfWeight ε o u F ε') :
    TauCeti.DiscreteSeries.IsHolOfWeight ε o u (fun g ↦ F (fun τ ↦ ofTauCetiUSign (g τ))) ε' := by
  obtain ⟨F', hF'⟩ := hF
  let e : (Φ → n → n → ℂ) ≃L[ℂ] (Φ → Matrix n n ℂ) :=
    (LinearEquiv.piCongrRight fun _ : Φ ↦ Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv
  rw [TauCeti.DiscreteSeries.isHolOfWeight_iff]
  refine ⟨F', fun h b hmem ↦ ?_⟩
  have hb (τ : Φ) : IsBorelMatrix o ((b τ : GL n ℂ) : Matrix n n ℂ) :=
    ⟨TauCeti.mem_blockTriangularGroup_iff.1 (b τ).property, GeneralLinearGroup.det_ne_zero _⟩
  have hblk (τ : Φ) :
      ((ofTauCetiUSign (h τ) : USign ε) : Matrix n n ℂ) ∈ blockDiagAlg ε' ∧
        ((b τ : GL n ℂ) : Matrix n n ℂ) ∈ blockDiagAlg ε' :=
    ⟨mem_blockDiagAlg_iff_tauCeti.2 (hmem τ).1, mem_blockDiagAlg_iff_tauCeti.2 (hmem τ).2⟩
  obtain ⟨han, heq⟩ := hF' (fun τ ↦ ofTauCetiUSign (h τ)) (fun τ ↦ (b τ : GL n ℂ)) hb hblk
  refine ⟨han.comp (e.toContinuousLinearMap.analyticAt _), ?_⟩
  simpa only [ofTauCetiUSign, Matrix.diagChar_def, diagChar] using heq

/-- The mean over the circle `diag (s ^ o)` of a function of weight `u`. Let `o` be injective and
`ε'` be `1` or `ε`, and let `F` on `(USign ε)^Φ`, the tuples in the unitary group of `diag ε`, be
holomorphic of weight `u` for `o` and `ε'` (`IsHolOfWeight`), with each `u τ` `K`-dominant:
`u τ j ≤ u τ i` whenever `ε' i = ε' j` and `o i < o j`. Let each `g τ` commute with `diag ε'` and
let `q` be analytic on a neighbourhood of the closed unit disc. Then the mean over `|s| = 1` of
`F (diag (s ^ o) * g) * ((∏ τ, ∏ i, (s ^ o i) ^ u τ i)⁻¹ * q s)` is
`q 0 * (∏ τ, weightMinors (u τ) (g τ)) * F 1`, where `weightMinors l g` is the product over all
integers `t` of the principal minor of `g` on `{i | t ≤ l i}`, divided by `det g` when `t ≤ 0`. -/
theorem circle_mean_weightMinors (ho : o.Injective) {u : Φ → n → ℤ}
    {F : (Φ → USign ε) → ℂ} {g : Φ → USign ε} (hF : IsHolOfWeight ε o u F ε')
    (_hε : ε' = 1 ∨ ε' = ε) (hu : ∀ τ : Φ, IsKDominant ε' o (u τ))
    (hg : ∀ τ : Φ, (g τ : Matrix n n ℂ) ∈ blockDiagAlg ε')
    (q : ℂ → ℂ) (hq : AnalyticOnNhd ℂ q (closedBall 0 1)) :
    ∫ θ : UnitAddCircle,
        F (fun τ : Φ ↦ diagTorus ε (fun i : n ↦ θ.toCircle ^ o i) * g τ) *
          ((∏ τ : Φ, ∏ i : n, ((θ.toCircle : ℂ) ^ o i) ^ u τ i)⁻¹ * q θ.toCircle) =
      q 0 * (∏ τ : Φ, weightMinors (u τ) (g τ)) * F 1 := by
  have hmean := hF.toTauCeti.integral_haarAddCircle_eq_mul_prod_principalMinorProd_mul ho
    (fun τ ↦ TauCeti.isKDominant_iff.2 (hu τ))
    (g := fun τ ↦ toTauCetiUSign (g τ))
    (fun τ ↦ mem_blockDiagAlg_iff_tauCeti.1 (hg τ))
    (hq.differentiableOn.diffContOnCl_ball subset_rfl)
  have hvol : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume :=
    Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _
  have harg (θ : UnitAddCircle) :
      (fun τ : Φ ↦ ofTauCetiUSign (TauCeti.Fock.diagTorus ε (fun i ↦ θ.toCircle ^ o i) *
        toTauCetiUSign (g τ))) =
        fun τ : Φ ↦ diagTorus ε (fun i ↦ θ.toCircle ^ o i) * g τ := by
    ext τ i j
    simp [ofTauCetiUSign, toTauCetiUSign, TauCeti.Fock.val_diagTorus, diagTorus]
  have h1 : (fun τ : Φ ↦ ofTauCetiUSign ((1 : Φ → TauCeti.Fock.unitaryGroup ε) τ)) = 1 := by
    ext τ i j
    simp [ofTauCetiUSign]
  have hmin : (∏ τ : Φ, ((toTauCetiUSign (g τ) : GL n ℂ) : Matrix n n ℂ).principalMinorProd (u τ)) =
      ∏ τ : Φ, weightMinors (u τ) (g τ) :=
    Finset.prod_congr rfl fun τ _ ↦
      (weightMinors_eq_principalMinorProd (GeneralLinearGroup.det_ne_zero (g τ).val)).symm
  simpa only [hvol, harg, h1, hmin] using hmean

private def maxCompactUEquivTauCeti (ε : n → ℤˣ) :
    maxCompactU ε ≃ₜ* TauCeti.Fock.maxCompact ε where
  toFun k := ⟨k.val.val,
    (TauCeti.Fock.mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε
      (toTauCetiUSign k.val).property).2
      (mem_blockDiagAlg_iff_tauCeti.1 (mem_maxCompactU.1 k.property))⟩
  invFun k :=
    let g : TauCeti.Fock.unitaryGroup ε :=
      ⟨k.val, TauCeti.Fock.maxCompact_le_unitaryGroup ε k.property⟩
    ⟨ofTauCetiUSign g, mem_maxCompactU.2 (mem_blockDiagAlg_iff_tauCeti.2
      ((TauCeti.Fock.mem_maxCompact_iff_mem_blockDiagonalSubalgebra ε g.property).1 k.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun :=
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun :=
    (continuous_subtypeVal.subtype_mk _).subtype_mk _

private theorem map_haarK_eq_haarProb (ε : n → ℤˣ) :
    (haarK ε).map (maxCompactUEquivTauCeti ε) = TauCeti.haarProb (TauCeti.Fock.maxCompact ε) := by
  let e := maxCompactUEquivTauCeti ε
  have : Measure.IsHaarMeasure (haarK ε) := Measure.isHaarMeasure_haarMeasure ⊤
  have : IsProbabilityMeasure (haarK ε) :=
    ⟨by rw [haarK, ← TopologicalSpace.PositiveCompacts.coe_top, Measure.haarMeasure_self]⟩
  have : Measure.IsHaarMeasure ((haarK ε).map e) :=
    e.isHaarMeasure_map (haarK ε)
  have he : Measurable (e : maxCompactU ε → TauCeti.Fock.maxCompact ε) := e.continuous.measurable
  have : IsProbabilityMeasure ((haarK ε).map e) :=
    ⟨by rw [Measure.map_apply he .univ, Set.preimage_univ, measure_univ]⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Let `o` be injective. Let `F` on a single copy of `U(diag ε)` be continuous and holomorphic of
weight `w`, with blocks given by `ε` and `w` dominant within the blocks (`w j ≤ w i` whenever
`ε i = ε j` and `o i < o j`). Then the integral of `F k * conj (weightMinors w k)` against the Haar
probability measure `haarK ε` of `K = U(diag ε) ∩ U(n)` is `w.kTypeNormSq * F 1`, where
`w.kTypeNormSq = ∫ ‖weightMinors w k‖ ^ 2`. A case of Schur's orthogonality relations for `K`:
integration against `conj (weightMinors w) / w.kTypeNormSq` fixes the highest vectors of weight
`w`. -/
theorem integral_mul_conj_weightMinors {F : (Unit → USign ε) → ℂ} (ho : o.Injective)
    {w : HCParam ε} (hw : IsKDominant ε o w) (hF : IsHolOfWeight ε o (fun _ : Unit ↦ w) F ε)
    (_F_cont : Continuous F) :
    ∫ k : maxCompactU ε, F (fun _ : Unit ↦ k) * conj (weightMinors w k) ∂haarK ε =
      w.kTypeNormSq * F 1 := by
  let e := maxCompactUEquivTauCeti ε
  have hmp : MeasurePreserving e (haarK ε) (TauCeti.haarProb (TauCeti.Fock.maxCompact ε)) :=
    ⟨e.continuous.measurable, map_haarK_eq_haarProb ε⟩
  have hrep := hF.toTauCeti.integral_mul_conj_principalMinorProd ho (TauCeti.isKDominant_iff.2 hw)
  have h1 : (fun τ : Unit ↦ ofTauCetiUSign ((1 : Unit → TauCeti.Fock.unitaryGroup ε) τ)) = 1 := by
    ext _ i j
    simp [ofTauCetiUSign]
  have hnorm : (w.kTypeNormSq : ℂ) = (TauCeti.Fock.kTypeNormSq ε w : ℂ) := by
    congr 1
    rw [HCParam.kTypeNormSq, TauCeti.Fock.kTypeNormSq_def,
      ← hmp.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    dsimp only
    rw [weightMinors_eq_principalMinorProd (GeneralLinearGroup.det_ne_zero k.val.val)]
    rfl
  rw [hnorm, ← h1, ← hrep,
    ← hmp.integral_comp e.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
  dsimp only
  rw [weightMinors_eq_principalMinorProd (GeneralLinearGroup.det_ne_zero k.val.val)]
  rfl

end IsHolOfWeight

end New
