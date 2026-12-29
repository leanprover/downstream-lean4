module

public import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
public import Lib.DiscreteSeries.FlenstedJensen.Defs
public import Lib.General.Analysis.GaussianIntegral

/-!
# Matrices near the identity: Jacobi's formula and norm estimates

This file collects known facts on complex matrices near the identity.
It applies Jacobi's formula at the identity to real curves of complex matrices.
Estimates in the Hilbert–Schmidt norm, which is the norm of all matrices in this file, control the
inverse and the logarithm of `1 + X`.
A matrix at distance less than `1` from the identity is accretive.

## Main definitions and results

* `New.hasDerivAt_det_of_eq_one`: along a differentiable curve of complex matrices through the
  identity, the derivative of the determinant there is the trace of the velocity.
* `New.DiscreteSeries.logOneAdd` and `exp_logOneAdd`: the logarithm of `1 + X` for `‖X‖ ≤ 1 / 2`.

Notions from other files:
* `entryMask r X` keeps the entries `(i, j)` of `X` with `r i j` and replaces the others by `0`.
* A matrix `A` is accretive (`A.IsAccretive`) if `A + Aᴴ` is positive definite.
-/

@[expose] public section

noncomputable section

/-! ## Jacobi's formula for the derivative of the determinant -/

/-- Jacobi's formula at the identity: if `γ s = 1` and `γ` has derivative `Y` at `s`, then
`det ∘ γ` has derivative `Y.trace` at `s`. -/
lemma New.hasDerivAt_det_of_eq_one {n : Type*} [Fintype n] [DecidableEq n] {γ : ℝ → Matrix n n ℂ}
    {Y : Matrix n n ℂ} {s : ℝ} (hγ_one : γ s = 1) (hγ_deriv : HasDerivAt γ Y s) :
    HasDerivAt (fun t : ℝ ↦ (γ t).det) Y.trace s := by
  open scoped Matrix.Norms.Frobenius in
  have hdet := (Matrix.hasFDerivAt_det_one (n := n) (𝕜 := ℂ)).restrictScalars ℝ
  exact hdet.comp_hasDerivAt_of_eq s hγ_deriv hγ_one.symm

/-!
## Matrices near the identity in the Hilbert–Schmidt norm

The main results are the bound `‖tr (X Y)‖ ≤ ‖X‖ ‖Y‖`, invariance under unitary left factors, the
inverse of `1 + X` for small `X`, the formula `det (exp M) = exp (tr M)`, and the logarithm of
`1 + X`, written as the integral of `(1 + s X)⁻¹ X` over `[0, 1]`. A matrix at distance less than
`1` from the identity is accretive.
-/

section FrobeniusNormTools

open Matrix Finset Norms.Frobenius Complex intervalIntegral ComplexConjugate MatrixOrder WithLp

namespace New.DiscreteSeries

/-- If `‖x‖ ≤ σ` in a real seminormed space and `ρ ∈ [0, 1]`, then `‖ρ • x‖ ≤ σ`. -/
lemma norm_smul_le_of_le_one {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {σ : ℝ} (ρ : ℝ) (hx : ‖x‖ ≤ σ) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : ‖ρ • x‖ ≤ σ := by
  grw [norm_smul_of_nonneg hρ.1, hρ.2, one_mul, hx]

variable {n : Type*} [Fintype n] [DecidableEq n] {P X Y : Matrix n n ℂ} {ρ : ℝ}

/-- An integral weight as a diagonal matrix. -/
@[simp] abbrev intDiagonal (w : n → ℤ) : Matrix n n ℂ := diagonal fun i ↦ (w i : ℂ)

/-- The Cauchy–Schwarz inequality for the trace form: `‖tr (X * Y)‖` is at most the product of the
Hilbert–Schmidt norms of `X` and `Y`. -/
lemma norm_trace_mul_le_norm_mul_norm (X Y : Matrix n n ℂ) : ‖(X * Y).trace‖ ≤ ‖X‖ * ‖Y‖ := by
  -- The trace is the Frobenius inner product of Xᴴ and Y.
  calc ‖(X * Y).trace‖ = ‖inner ℂ Xᴴ Y‖ := by
        rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_conjTranspose]
    _ ≤ ‖Xᴴ‖ * ‖Y‖ := norm_inner_le_norm (𝕜 := ℂ) Xᴴ Y
    _ = ‖X‖ * ‖Y‖ := by rw [frobenius_norm_conjTranspose]

/-- If `‖X‖ ≤ ρ` and `‖Y‖ ≤ σ`, then `‖(X * Y).trace‖ ≤ ρ * σ`. -/
lemma norm_trace_mul_le {X Y : Matrix n n ℂ} {ρ σ : ℝ} (hX : ‖X‖ ≤ ρ) (hY : ‖Y‖ ≤ σ) :
    ‖(X * Y).trace‖ ≤ ρ * σ := by
  grw [norm_trace_mul_le_norm_mul_norm, hX, hY]
  exact (norm_nonneg X).trans hX

/-- The trace of `Xᴴ * X` equals the squared Hilbert–Schmidt norm of `X`. -/
lemma trace_star_mul_self_eq_norm_sq : (Xᴴ * X).trace = ((‖X‖ ^ 2 : ℝ) : ℂ) := by
  rw [← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- Left multiplication by a unitary matrix preserves the Hilbert–Schmidt norm. -/
lemma frobenius_norm_mul_of_unitary (hX : Xᴴ * X = 1) (Y : Matrix n n ℂ) : ‖X * Y‖ = ‖Y‖ :=
  UnitaryGroup.frobenius_norm_mul_left ⟨X, mem_unitaryGroup_iff'.2 hX⟩ Y

/-- If `‖X‖ < 1`, then the determinant of `1 + X` is nonzero. -/
lemma det_one_add_ne_zero (hX : ‖X‖ < 1) : (1 + X).det ≠ 0 := by
  have h_unit : IsUnit (1 - -X) := isUnit_one_sub_of_norm_lt_one (by rwa [norm_neg])
  simpa [isUnit_iff_isUnit_det] using h_unit

/-- If `‖X‖ < 1`, then `(1 + X)⁻¹` is a right inverse of `1 + X`. -/
lemma one_add_mul_inv_one_add (hX : ‖X‖ < 1) : (1 + X) * (1 + X)⁻¹ = 1 :=
  mul_nonsing_inv _ (det_one_add_ne_zero hX).isUnit

/-- If `‖X‖ < 1`, then `(1 + X)⁻¹` is a left inverse of `1 + X`. -/
lemma inv_one_add_mul_one_add (hX : ‖X‖ < 1) : (1 + X)⁻¹ * (1 + X) = 1 :=
  nonsing_inv_mul _ (det_one_add_ne_zero hX).isUnit

/-- If `X` has Hilbert–Schmidt norm at most `1 / 2`, then `(1 + X)⁻¹` is within `2 * ‖X‖` of `1`. -/
lemma norm_inv_one_add_sub_one_le (hX : ‖X‖ ≤ 2⁻¹) : ‖(1 + X)⁻¹ - 1‖ ≤ 2 * ‖X‖ := by
  set V : Matrix n n ℂ := (1 + X)⁻¹ - 1
  have h_inv : (V + 1) * (1 + X) = 1 := by
    simp [V, inv_one_add_mul_one_add (hX.trans_lt two_inv_lt_one)]
  have h_eq : V = -(X + V * X) := by linear_combination (norm := noncomm_ring) h_inv
  have h_bound : ‖X + V * X‖ ≤ ‖X‖ + ‖V‖ * 2⁻¹ :=
    norm_add_le_of_le le_rfl (norm_mul_le_of_le le_rfl hX)
  rw [← norm_neg, ← h_eq] at h_bound
  linarith

/-- A matrix commuting with `X` also commutes with `(1 + s • X)⁻¹` for every real scalar `s`. -/
lemma commute_inv_one_add_smul (hY : Commute Y X) (s : ℝ) : Commute Y (1 + s • X)⁻¹ := by
  simpa using Matrix.Commute.zpow_right ((Commute.one_right Y).add_right (hY.smul_right s)) (-1)

open MeasureTheory in
/-- An element commuting with the values of an algebra-valued function almost everywhere on an
interval commutes with its integral. -/
lemma commute_intervalIntegral {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    {c : A} {G : ℝ → A} {a b : ℝ}
    (hc : ∀ᵐ s ∂volume.restrict (Set.uIoc a b), Commute c (G s)) :
    Commute c (∫ s in a..b, G s) := by
  by_cases hG : IntervalIntegrable G volume a b
  · calc c * ∫ s in a..b, G s = ∫ s in a..b, c * G s :=
          ((ContinuousLinearMap.mul ℝ _ c).intervalIntegral_comp_comm hG).symm
      _ = ∫ s in a..b, G s * c := intervalIntegral.integral_congr_ae_restrict hc
      _ = (∫ s in a..b, G s) * c :=
          ((ContinuousLinearMap.mul ℝ _).flip c).intervalIntegral_comp_comm hG
  · rw [intervalIntegral.integral_undef hG]
    exact Commute.zero_right c

/-- If `L` has derivative `L'` at `s` and `L s` commutes with `L t` for all `t ∈ S`, then
`exp (-L t)` has derivative `exp (-L s) * -L'` at `s` within `S`. -/
lemma hasDerivWithinAt_exp_neg_of_commute {L : ℝ → Matrix n n ℂ} {L' : Matrix n n ℂ} {S : Set ℝ}
    {s : ℝ} (hL : HasDerivAt L L' s) (h_comm : ∀ t ∈ S, Commute (L s) (L t)) :
    HasDerivWithinAt (fun t : ℝ ↦ NormedSpace.exp (-L t)) (NormedSpace.exp (-L s) * -L') S s := by
  -- On `S` we have `exp (-L t) = exp (-L s) * exp (L s - L t)`; differentiate `exp` at `0`.
  have h_zero : HasFDerivAt (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ)
      (1 : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) (L s - L s) := by
    -- `using!`: the two instances of the topology on matrices agree only up to defeq.
    simpa using! hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix n n ℂ)
  have h_near : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (-L s) * NormedSpace.exp (L s - L t))
      (NormedSpace.exp (-L s) * -L') s := (h_zero.comp_hasDerivAt s (hL.const_sub _)).const_mul _
  refine h_near.hasDerivWithinAt.congr (fun t ht ↦ ?_) (by simp)
  rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl _).sub_right (h_comm t ht)).neg_left,
    neg_add_eq_sub, sub_sub_cancel_left]

/-- The logarithm of `1 + X`, as the integral of `(1 + s • X)⁻¹ * X` over `[0, 1]`. -/
def logOneAdd (X : Matrix n n ℂ) : Matrix n n ℂ := ∫ s : ℝ in 0..1, (1 + s • X)⁻¹ * X

section LogOneAdd

variable (hX : ‖X‖ ≤ 2⁻¹)
include hX

/-- For `‖X‖ ≤ 1 / 2` and `s ∈ [0, 1]`, `(1 + s • X).det` is nonzero. -/
lemma det_one_add_smul_ne_zero {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : (1 + s • X).det ≠ 0 :=
  det_one_add_ne_zero ((norm_smul_le_of_le_one s hX hs).trans_lt two_inv_lt_one)

/-- For `‖X‖ ≤ 1 / 2` the integrand of `logOneAdd X` is continuous at every point of `[0, 1]`. -/
lemma continuousAt_inv_one_add_smul_mul {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ContinuousAt (fun t : ℝ ↦ (1 + t • X)⁻¹ * X) s := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  fun_prop (disch := exact det_one_add_smul_ne_zero hX hs)

/-- For `‖X‖ ≤ 1 / 2` the integrand of `logOneAdd X` is continuous on `[0, 1]`. -/
lemma continuousOn_inv_one_add_smul_mul :
    ContinuousOn (fun s : ℝ ↦ (1 + s • X)⁻¹ * X) (Set.uIcc 0 1) :=
  fun _ hs ↦ (continuousAt_inv_one_add_smul_mul hX (by simpa using hs)).continuousWithinAt

/-- For `‖X‖ ≤ 1 / 2` and `0 ≤ s ≤ 1` the integral of `(1 + u • X)⁻¹ * X` over `[0, t]` has
derivative `(1 + s • X)⁻¹ * X` at `t = s`. -/
lemma hasDerivAt_integral_inv_one_add_smul_mul {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ ∫ u : ℝ in 0..t, (1 + u • X)⁻¹ * X) ((1 + s • X)⁻¹ * X) s := by
  have h_meas : MeasureTheory.AEStronglyMeasurable (fun u : ℝ ↦ (1 + u • X)⁻¹ * X) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    fun_prop
  exact integral_hasDerivAt_right ((continuousOn_inv_one_add_smul_mul hX).mono
      (Set.uIcc_subset_uIcc_left (by simpa using hs))).intervalIntegrable
    ⟨Set.univ, Filter.univ_mem, h_meas.restrict⟩ (continuousAt_inv_one_add_smul_mul hX hs)

/-- For `‖X‖ ≤ 1 / 2` the function `s ↦ tr (D * (1 + s • X)⁻¹ * X)` is integrable on `[0, 1]`. -/
lemma intervalIntegrable_trace_mul_inv_one_add_smul_mul (D : Matrix n n ℂ) :
    IntervalIntegrable (fun s : ℝ ↦ (D * ((1 + s • X)⁻¹ * X)).trace) MeasureTheory.volume 0 1 :=
  (continuous_id.matrix_trace.comp_continuousOn'
    (continuousOn_const.mul (continuousOn_inv_one_add_smul_mul hX))).intervalIntegrable

/-- For `‖X‖ ≤ 1 / 2` the integral of `s ↦ tr (D * (1 + s • X)⁻¹ * X)` over `[0, 1]` is
`tr (D * logOneAdd X)`, where `logOneAdd X` is the integral of `(1 + s • X)⁻¹ * X`. -/
lemma integral_trace_mul_inv_one_add_smul_mul (D : Matrix n n ℂ) :
    ∫ s : ℝ in 0..1, (D * ((1 + s • X)⁻¹ * X)).trace = (D * logOneAdd X).trace :=
  -- The continuous linear form `M ↦ tr (D * M)` commutes with the integral.
  (traceLinearMap n ℂ ℂ ∘ₗ .mulLeft ℂ D).toContinuousLinearMap.intervalIntegral_comp_comm
    (continuousOn_inv_one_add_smul_mul hX).intervalIntegrable

/-- For `‖X‖ ≤ 1 / 2` and `0 ≤ s ≤ 1` the matrix `(1 + s • X)⁻¹ * X` times `1 + s • X` is `X`. -/
lemma inv_one_add_smul_mul_mul_one_add_smul {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 + s • X)⁻¹ * X * (1 + s • X) = X := by
  rw [← (commute_inv_one_add_smul (.refl X) s).eq, mul_assoc,
    nonsing_inv_mul _ (det_one_add_smul_ne_zero hX hs).isUnit, mul_one]

/-- If `‖X‖ ≤ 1 / 2` and `t ↦ NormedSpace.exp (-L t)` has derivative
`NormedSpace.exp (-L s) * -((1 + s • X)⁻¹ * X)` at `s ∈ [0, 1]`, then
`t ↦ NormedSpace.exp (-L t) * (1 + t • X)` has derivative `0` at `s`. -/
private lemma hasDerivWithinAt_exp_neg_mul_one_add_smul {L : ℝ → Matrix n n ℂ} {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (h_exp : HasDerivWithinAt (fun t ↦ NormedSpace.exp (-L t))
      (NormedSpace.exp (-L s) * -((1 + s • X)⁻¹ * X)) (Set.Icc 0 1) s) :
    HasDerivWithinAt (fun t ↦ NormedSpace.exp (-L t) * (1 + t • X)) 0 (Set.Icc 0 1) s := by
  have h_line : HasDerivAt (fun t : ℝ ↦ 1 + t • X) X s := by
    -- `using!`: the two instances of the topology on matrices agree only up to defeq.
    simpa only [one_smul] using! ((hasDerivAt_id' s).smul_const X).const_add (1 : Matrix n n ℂ)
  have h_cancel : (1 + s • X)⁻¹ * X * (1 + s • X) = X :=
    inv_one_add_smul_mul_mul_one_add_smul hX hs
  refine (h_exp.fun_mul h_line.hasDerivWithinAt).congr_deriv ?_
  simp [mul_assoc, h_cancel]

/-- If the Hilbert–Schmidt norm of `X` is at most `1 / 2`, then `logOneAdd X`, the integral of
`(1 + s • X)⁻¹ * X` over `[0, 1]`, is a logarithm of `1 + X`. -/
lemma exp_logOneAdd : NormedSpace.exp (logOneAdd X) = 1 + X := by
  -- Put `G s = (1 + s X)⁻¹ X` and `L t = ∫ G over [0, t]`. All these matrices commute, so
  -- `exp (-L t) * (1 + t X)` has derivative zero on `[0, 1]`.
  let G (s : ℝ) : Matrix n n ℂ := (1 + s • X)⁻¹ * X
  let L (t : ℝ) : Matrix n n ℂ := ∫ s in 0..t, G s
  have hL_comm {Y : Matrix n n ℂ} (hY : Commute Y X) (t : ℝ) : Commute Y (L t) :=
    commute_intervalIntegral (.of_forall fun s ↦ (commute_inv_one_add_smul hY s).mul_right hY)
  have hLL (s t : ℝ) : Commute (L s) (L t) := hL_comm (hL_comm (.refl X) s).symm t
  have h_exp (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt
      (fun t ↦ NormedSpace.exp (-L t)) (NormedSpace.exp (-L s) * -G s) (Set.Icc 0 1) s :=
    hasDerivWithinAt_exp_neg_of_commute (hasDerivAt_integral_inv_one_add_smul_mul hX hs)
      fun t _ ↦ hLL s t
  have h_deriv (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasDerivWithinAt
      (fun t ↦ NormedSpace.exp (-L t) * (1 + t • X)) 0 (Set.Icc 0 1) s :=
    hasDerivWithinAt_exp_neg_mul_one_add_smul hX hs (h_exp s hs)
  have h_const : NormedSpace.exp (-L 1) * (1 + (1 : ℝ) • X) =
      NormedSpace.exp (-L 0) * (1 + (0 : ℝ) • X) :=
    eq_of_norm_sub_le_zero (norm_image_sub_le_of_norm_deriv_le_segment_01' h_deriv (by simp))
  have h_exp_inv : NormedSpace.exp (logOneAdd X) * NormedSpace.exp (-logOneAdd X) = 1 := by
    simp [← Matrix.exp_add_of_commute _ _ (Commute.refl (logOneAdd X)).neg_right]
  exact left_inv_eq_right_inv h_exp_inv (by simpa [L, G, logOneAdd] using h_const)

/-- If `‖X‖ ≤ 1 / 2`, then `det (1 + X) = exp (tr (logOneAdd X))`. -/
lemma det_one_add_eq_exp_trace_logOneAdd : (1 + X).det = cexp (logOneAdd X).trace := by
  rw [← exp_logOneAdd hX, Matrix.det_exp, ← Complex.exp_eq_exp_ℂ]

/-- If `X` has Hilbert–Schmidt norm at most `1 / 2`, then `logOneAdd X`, the integral of
`(1 + s • X)⁻¹ * X` over `[0, 1]`, has norm at most `2 * ‖X‖`. -/
lemma norm_logOneAdd_le : ‖logOneAdd X‖ ≤ 2 * ‖X‖ := by
  have h_integrand (s : ℝ) (hs : s ∈ Set.uIoc (0 : ℝ) 1) : ‖(1 + s • X)⁻¹ * X‖ ≤ 2 * ‖X‖ := by
    have h_smul : ‖s • X‖ ≤ 2⁻¹ := norm_smul_le_of_le_one s hX (by grind)
    have h_near : ‖(1 + s • X)⁻¹ - 1‖ ≤ 1 := by linarith [norm_inv_one_add_sub_one_le h_smul]
    calc ‖(1 + s • X)⁻¹ * X‖ = ‖X + ((1 + s • X)⁻¹ - 1) * X‖ := by simp [sub_one_mul]
      _ ≤ 2 * ‖X‖ := by grw [norm_add_le, norm_mul_le, h_near, one_mul, two_mul]
  simpa [logOneAdd] using norm_integral_le_of_norm_le_const h_integrand

end LogOneAdd

/-- If `P` is an orthogonal projection and `X` has Hilbert–Schmidt norm at most `ρ`, then so has
`P * X`. -/
lemma norm_proj_mul_le (hP : IsStarProjection P) (hX : ‖X‖ ≤ ρ) : ‖P * X‖ ≤ ρ :=
  (hP.frobenius_norm_mul_le_left X).trans hX

/-- Conjugating by a sign matrix preserves the Frobenius norm. -/
lemma norm_signMatrix_conj (ε : n → ℤˣ) (A : Matrix n n ℂ) :
    ‖signMatrix ε * A * signMatrix ε‖ = ‖A‖ := by
  let S : Matrix.unitaryGroup n ℂ := ⟨signMatrix ε, mem_unitaryGroup_iff'.2 (by
    rw [star_eq_conjTranspose, conjTranspose_signMatrix, signMatrix_mul_self])⟩
  rw [UnitaryGroup.frobenius_norm_mul_right S, UnitaryGroup.frobenius_norm_mul_left S]

/-- The diagonal matrix whose entry at `i` is `1` if `p i` holds and `0` otherwise. It is the
coordinate projection onto the indices satisfying `p`. -/
def coordProj (p : n → Prop) [DecidablePred p] : Matrix n n ℂ :=
  diagonal fun i : n ↦ if p i then 1 else 0

lemma isStarProjection_coordProj (p : n → Prop) [DecidablePred p] :
    IsStarProjection (coordProj p) := by
  simp [isStarProjection_iff', coordProj, star_eq_conjTranspose, Pi.star_def, ← ite_and, apply_ite]

/-- Replacing some entries of a matrix by `0` does not increase its Hilbert–Schmidt norm. -/
lemma norm_entryMask_le {n : Type} [Fintype n] {X : Matrix n n ℂ} {r : n → n → Prop}
    [DecidableRel r] : ‖entryMask r X‖ ≤ ‖X‖ := by
  simp only [frobenius_norm_def]
  gcongr with i _ j _
  by_cases hij : r i j <;> simp [hij]

/-- If `X` has Hilbert–Schmidt distance less than `1` from the identity, then the real spectrum of
`X + star X` is positive. -/
lemma pos_of_mem_spectrum_add_star (h_near : ‖X - 1‖ < 1) {x : ℝ}
    (hx : x ∈ spectrum ℝ (X + star X)) : 0 < x := by
  -- Subtract the scalar matrix `2` from `X + star X` and bound its spectrum by its norm.
  have hshift : x - 2 ∈ spectrum ℝ ((X - 1) + star (X - 1)) := by
    have h := (spectrum.add_mem_iff (r := x - 2) (s := 2) (a := X + star X)).mp
      (by simpa using hx)
    convert h using 2
    simp only [← one_add_one_eq_two, map_add, map_one, star_sub, star_one]
    abel
  have hnorm := spectrum.norm_le_norm_of_mem hshift
  have hlt : ‖(X - 1) + star (X - 1)‖ < 2 :=
    (norm_add_le ..).trans_lt (by rw [norm_star]; linarith)
  rw [Real.norm_eq_abs] at hnorm
  linarith [neg_le_abs (x - 2)]

open scoped ComplexOrder in
/-- A matrix `X` at Hilbert–Schmidt distance less than `1` from the identity is accretive, that is,
`X + Xᴴ` is positive definite. -/
lemma isAccretive_of_norm_sub_one_lt (h_near : ‖X - 1‖ < 1) : X.IsAccretive := by
  rw [Matrix.IsAccretive, ← star_eq_conjTranspose]
  exact ((StarOrderedRing.isStrictlyPositive_iff_spectrum_pos _ (.add_star_self X)).2
    fun _ hx ↦ pos_of_mem_spectrum_add_star h_near hx).posDef

end New.DiscreteSeries

end FrobeniusNormTools

end
