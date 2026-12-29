module

import TauCeti.LinearAlgebra.Matrix.Charpoly.Inverse
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.KDominant
public import Lib.General.LinearAlgebra.MinorProducts
public import Lib.Adelic.QuotientMeasure.Basic -- shake: keep (needed public by an exposed definition)
import Lib.DiscreteSeries.FlenstedJensen.RightDerivatives

/-!
# Maximal compact subgroup, block diagonal matrices and equivariance of minors

For signs `ε`, let `J = New.signMatrix ε`. `New.USign ε` is the unitary group of `J`,
`New.maxCompactU ε` is its subgroup of unitary matrices, `New.blockDiagAlg ε` is the algebra of
matrices that commute with `J`, and `New.blockDiagPart ε x` is the block diagonal part of `x`.

## Main definitions and results

* `New.fderiv_eq_on_blockDiagAlg`: a complex derivative at `1` is determined on `New.blockDiagAlg ε`
  by the derivatives along one-parameter subgroups of `New.maxCompactU ε`.
* `New.blockDiagAlg.inv_mem`: the inverse of an element of `New.blockDiagAlg ε` lies in
  `New.blockDiagAlg ε`.
* `New.IsKDominant.weightMinors_mul_borel`, `New.IsKDominant.weightMinors_oppBorel_mul`: let `o` be
  an injective order, `w` dominant within each block of `ε` (`New.IsKDominant`), `x` invertible and
  `b` invertible and block diagonal (`New.blockDiagAlg ε`). Multiplying `x` on the right by an upper
  triangular `b`, or on the left by a lower triangular `b`, multiplies `weightMinors w x` by
  `diagChar w b`.

Notions from other files:
* `New.weightMinors w g`: the coefficient of a highest vector of weight `w`, that is the product
  over all integers `t` of the principal minor of `g` on `{i | t ≤ w i}`, each factor with `t ≤ 0`
  divided by `det g`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension` for sources.
-/

@[expose] public section

namespace New

section MaximalCompact

open Matrix MeasureTheory Measure DiscreteSeries NormedSpace Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

deriving instance IsMulRightInvariant for haarK

/-- Let `Φ` have the complex derivative `D` at `1`, and let `φ` be a complex linear form. If for
every `Y` in the Lie algebra `unitaryLie (signMatrix ε)` of `U(diag ε)` whose one-parameter group
`expU (t • Y)` lies in `New.maxCompactU ε` the derivative of `t ↦ Φ (exp (t • Y))` at `0` is `φ Y`,
then `D` and `φ` agree on the block diagonal matrices `New.blockDiagAlg ε`. -/
theorem fderiv_eq_on_blockDiagAlg {Φ : Matrix n n ℂ → ℂ} {D : Matrix n n ℂ →L[ℂ] ℂ}
    (hΦ : HasFDerivAt Φ D 1) (φ : Matrix n n ℂ →ₗ[ℂ] ℂ)
    (h_deriv : ∀ Y : unitaryLie (signMatrix ε),
      (∀ t : ℝ, expU (t • Y) ∈ maxCompactU ε) →
      deriv (fun t : ℝ ↦ Φ (exp (t • Y.val))) (0 : ℝ) = φ Y.val)
    {x : Matrix n n ℂ} (hx_mem : x ∈ blockDiagAlg ε) :
    D x = φ x := by
  -- Every `x` is `Y₁ + i Y₂` with `Y₁, Y₂` in the Lie algebra of `U(diag ε)`, block diagonal if
  -- `x` is; both sides are `ℂ`-linear, so it is enough to compare them on such `Y`.
  have h_lie (Y : unitaryLie (signMatrix ε)) (hY : Y.val ∈ blockDiagAlg ε) :
      D Y.val = φ Y.val := by
    have h_mem (t : ℝ) : expU (t • Y) ∈ maxCompactU ε := by
      rw [mem_maxCompactU, mem_blockDiagAlg_iff_commute]
      exact ((mem_blockDiagAlg_iff_commute.mp hY).smul_right t).exp_right
    -- chain rule along the curve `t ↦ exp (t • Y)`, which starts at `1` with velocity `Y`
    rw [← h_deriv Y h_mem]
    exact ((hΦ.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ)
      (by simpa using hasDerivAt_exp_smul_const Y.val (0 : ℝ)) (by simp)).deriv.symm
  have h_part (y : Matrix n n ℂ) (hy : y ∈ blockDiagAlg ε) :
      D (unitaryLiePart ε y).val = φ (unitaryLiePart ε y).val := by
    refine h_lie _ (mem_blockDiagAlg.mpr fun i j h_sign ↦ ?_)
    simp [unitaryLiePart, signMatrix, inv_diagonal, mem_blockDiagAlg.mp hy i j h_sign,
      mem_blockDiagAlg.mp hy j i h_sign.symm]
  rw [eq_unitaryLiePart_add_I_smul ε x, map_add, map_add, map_smul, map_smul, h_part x hx_mem,
    h_part _ (Subalgebra.smul_mem _ hx_mem _)]

/-- The inverse `x⁻¹` (`Matrix.inv`) of an element `x` of `blockDiagAlg ε` lies in
`blockDiagAlg ε`. -/
@[simp]
theorem blockDiagAlg.inv_mem {x : Matrix n n ℂ} (hx : x ∈ blockDiagAlg ε) :
    x⁻¹ ∈ blockDiagAlg ε := Matrix.nonsing_inv_mem hx

end MaximalCompact

/-!
## Holomorphic functions of a weight and products of minors

`New.IsHolOfWeight ε o u F` says that `F`, a function of a family of elements of `U(diag ε)` indexed
by `Φ`, extends analytically to the products `h * b` with `b` invertible and triangular for the
order `o` (`New.IsBorelMatrix`) and block diagonal for optional signs `ε'` (by default `1`, which
imposes no condition). The extension is `F h` times `∏ τ, New.diagChar (u τ) (b τ)`, where
`New.diagChar w b = ∏ i, b i i ^ w i`.
-/

section MinorEquivariance

open Matrix Finset DiscreteSeries Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o w : n → ℤ}

attribute [fun_prop] analyticAt_fst analyticAt_snd analyticAt_weightMinors
  ContinuousLinearMap.analyticAt

/-- A finite linear combination with complex coefficients of functions holomorphic of weight `u` for
the order `o` is holomorphic of weight `u`. Here `New.IsHolOfWeight ε o u F` says that some `F'` is
analytic at every product `g * b`, with each `b τ` invertible and upper triangular for `o`, block
diagonal for optional signs `ε'` (by default `1`, no condition), and equals
`(∏ τ, diagChar (u τ) (b τ)) * F g` there, where `diagChar w b = ∏ i, b i i ^ w i`. -/
theorem IsHolOfWeight.sum {Φ : Type} [Fintype Φ] {u : Φ → n → ℤ} {ι : Type*} {T : Finset ι}
    {f : ι → (Φ → USign ε) → ℂ} (c : ι → ℂ)
    (hf : ∀ i : ι, IsHolOfWeight ε o u (f i)) :
    IsHolOfWeight ε o u fun g : Φ → USign ε ↦ ∑ i ∈ T, c i * f i g := by
  -- the same linear combination of the extensions `f' i` of the `f i` is an extension
  choose f' hf' using hf
  refine ⟨∑ i ∈ T, c i • f' i, fun g b hb_borel hb_mem ↦ ⟨?_, ?_⟩⟩
  · exact analyticAt_sum T fun i _ ↦ (hf' i g b hb_borel hb_mem).left.const_smul
  · simp [Finset.sum_apply, (hf' _ g b hb_borel hb_mem).right, mul_sum, mul_left_comm]

/-- For an injective order `o`, the product of holomorphic functions of weights `u` and `v` is
holomorphic of weight `u + v`. Here `New.IsHolOfWeight ε o u F` says that some `F'` is analytic at
every product `h * b`, with each `b τ` invertible and upper triangular for `o`, block diagonal for
optional signs `ε'` (by default `1`, no condition), and equals `(∏ τ, diagChar (u τ) (b τ)) * F h`
there, where `diagChar w b = ∏ i, b i i ^ w i`. -/
theorem IsHolOfWeight.mul {Φ : Type} [Fintype Φ] {u v : Φ → n → ℤ} {F G : (Φ → USign ε) → ℂ}
    (ho : o.Injective) (hF : IsHolOfWeight ε o u F) (hG : IsHolOfWeight ε o v G) :
    IsHolOfWeight ε o (u + v) (F * G) := by
  -- multiply the extensions; `diagChar · b` is multiplicative, as `b` has nonzero diagonal
  obtain ⟨F', hF'⟩ := hF
  obtain ⟨G', hG'⟩ := hG
  refine ⟨F' * G', fun h b hb_borel hb_mem ↦ ?_⟩
  obtain ⟨hF_an, hF_eq⟩ := hF' h b hb_borel hb_mem
  obtain ⟨hG_an, hG_eq⟩ := hG' h b hb_borel hb_mem
  refine ⟨hF_an.mul hG_an, ?_⟩
  have h_char (τ : Φ) :
      diagChar ((u + v) τ) (b τ) = diagChar (u τ) (b τ) * diagChar (v τ) (b τ) :=
    diagChar_add _ _ ((hb_borel τ).diag_ne_zero ho)
  simp_rw [Pi.mul_apply, hF_eq, hG_eq, h_char, prod_mul_distrib]
  ring

private lemma det_mul_ne_zero {x y : Matrix n n ℂ} (hx : x.det ≠ 0) (hy : y.det ≠ 0) :
    (x * y).det ≠ 0 :=
  (det_mul x y).trans_ne (mul_ne_zero hx hy)

/-- Let `o` be injective and `w` dominant within each block of `ε` (`New.IsKDominant ε o w`:
`w j ≤ w i` whenever `ε i = ε j` and `o i < o j`). Here `weightMinors w g` is the product over
integers `t` of the principal minor of `g` on `{i | t ≤ w i}`, divided by `det g` when `t ≤ 0`.
Right multiplication of an invertible `x` by an invertible block diagonal `b`, upper triangular for
`o` (`New.IsBorelMatrix o b`), multiplies `weightMinors w x` by
`diagChar w b = ∏ i, b i i ^ w i`. -/
theorem IsKDominant.weightMinors_mul_borel (ho : o.Injective) (hw : IsKDominant ε o w)
    {x b : Matrix n n ℂ} (hx : x.det ≠ 0) (hb : b ∈ blockDiagAlg ε)
    (hb_borel : IsBorelMatrix o b) :
    weightMinors w (x * b) = weightMinors w x * diagChar w b := by
  rw [weightMinors_eq_principalMinorProd (det_mul_ne_zero hx hb_borel.2),
    weightMinors_eq_principalMinorProd hx]
  -- Tau Ceti's `Matrix.diagChar` is `New.diagChar`.
  exact (TauCeti.IsKDominant.principalMinorProd_mul_right (TauCeti.isKDominant_iff.2 hw)
    ho (mem_blockDiagAlg.mp hb) hb_borel.1 (hb_borel.diag_ne_zero ho) x).trans
    (by rw [Matrix.diagChar_def, diagChar])

/-- Let `o` be injective and `w` dominant within each block of `ε` for `o`, not `-o`
(`New.IsKDominant ε o w`: `w j ≤ w i` whenever `ε i = ε j` and `o i < o j`). Left multiplication of
an invertible `x` by an invertible block diagonal `b`, lower triangular for `o`
(`New.IsBorelMatrix (-o) b`), multiplies the product of principal minors `weightMinors w` by
`diagChar w b = ∏ i, b i i ^ w i`. -/
lemma IsKDominant.weightMinors_oppBorel_mul (ho : o.Injective) (hw : IsKDominant ε o w)
    {x b : Matrix n n ℂ} (hx : x.det ≠ 0) (hb : b ∈ blockDiagAlg ε)
    (hb_borel : IsBorelMatrix (-o) b) :
    weightMinors w (b * x) = diagChar w b * weightMinors w x := by
  have hb_dual : b.BlockTriangular (OrderDual.toDual ∘ o) :=
    fun i j hij ↦ hb_borel.1 (neg_lt_neg (OrderDual.toDual_lt_toDual.mp hij))
  rw [weightMinors_eq_principalMinorProd (det_mul_ne_zero hb_borel.2 hx),
    weightMinors_eq_principalMinorProd hx]
  exact (TauCeti.IsKDominant.principalMinorProd_mul_left (TauCeti.isKDominant_iff.2 hw)
    ho (mem_blockDiagAlg.mp hb) hb_dual (hb_borel.diag_ne_zero (neg_injective.comp ho)) x).trans
    (by rw [Matrix.diagChar_def, diagChar])

/-- For a weight that decreases weakly along the injective order `o`, multiplying by an invertible
lower triangular `b'` on the left and an upper triangular `b` on the right multiplies
`weightMinors v` (the product of the leading minors of size `i` along `o` to the powers
`v i - v (i + 1)`, with `v (n + 1) = 0`) by the characters of the two diagonals. -/
theorem IsKDominant.weightMinors_mul_mul_of_isBorelMatrix {v : n → ℤ} (ho : o.Injective)
    (hv : IsKDominant 1 o v) {b' y b : Matrix n n ℂ} (hb' : IsBorelMatrix (-o) b')
    (hy : y.det ≠ 0) (hb : IsBorelMatrix o b) :
    weightMinors v (b' * y * b) = diagChar v b' * diagChar v b * weightMinors v y := by
  rw [hv.weightMinors_mul_borel ho (det_mul_ne_zero hb'.2 hy) mem_blockDiagAlg_one hb,
    hv.weightMinors_oppBorel_mul ho hy mem_blockDiagAlg_one hb', mul_right_comm]

end MinorEquivariance

end New
