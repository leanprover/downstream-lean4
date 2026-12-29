module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Laplace.VolumeBound
public import New.Appendix.DiscreteSeries.Localization
public import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
import Lib.DiscreteSeries.Haar.TotalMass
import New.Appendix.DiscreteSeries.GaussianShape

/-!
# Lower bounds for periods by Laplace's method

This file proves lower bounds for periods of discrete series coefficients. Let
`j : S →* U(ε) × U(η)` be a homomorphism and write `θ` for the function `laplaceIntegrand` on `S`.
Laplace's method bounds the volume of a large ball by a power of `β` times `‖∫ θ‖`, where `β` bounds
the dimensions and the entries of the parameters.

## Main definitions and results

* The values of `θ` lie in a cone about the positive real axis, up to an exponentially small error
  (`IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add`). With the decay of the coefficients, `θ` is
  integrable and the volume of a large ball is at most a power of `β` times `‖∫ θ‖`
  (`IsLaplaceDatum.laplace_method`). The file `PositionGroup` applies this to the group of a
  stationary position.

Notions from other files:
* `USign ε` is the unitary group `U(ε)` of the diagonal form with signs `ε`, and
  `U.sum (signMatrix_sum ε η)` is the block embedding `(g, g') ↦ g ⊕ g'` of `U(ε) × U(η)`.
* `l.dsCoeff g` is the discrete series coefficient with doubled Harish-Chandra parameter
  `l = 2λ : HCParam ε`, given by Flensted-Jensen's integral and normalised to take the value `1`
  at the identity; `l.lowestKType` is the highest weight of its lowest `K`-type. On the maximal
  compact subgroup it is the coefficient at the highest weight vector of this `K`-type
  (`New.dsCoeff_of_mem_maxCompactU`).
* A parameter `l = 2λ` indexed by `n` has gap `A` if its entries are distinct and congruent to
  `card n - 1` mod 2, and `|λ a - λ b| ≥ A` whenever `ε a ≠ ε b`; `l.HasLargeGap h` says that `l`
  has gap `500 (card n)³ + h`.
* `l.laplaceIntegrand k j φ s` is the coefficient of `l` at the first component of `j s`, times the
  conjugate of the coefficient of `k` at the second, times `exp (-φ s)`.
* `IsLaplaceDatum l k j τ B e φ` collects the hypotheses of Laplace's method. Let `μ`, `μ'` be the
  weights `l.lowestKType`, `k.lowestKType` and let `j s = (g, g')`.
  - The parameter `l` is steep (`IsSteep`) for the splitting `e : X ⊕ Fin M ≃ n`: on `X` the sign is
    `+1` and `μ` is `0`; on the other `M` indices the signs are `+, -, +, …` and `μ` decreases
    strictly in `[-3 B, -B]`.
  - The weight `μ'` is nonnegative, at most `3 B` if `η` takes both signs, and `0` on the image of
    `τ : X → m`, where the sign is `+1`.
  - The phase `φ s = tr (μ (g - 1)) - tr (μ' (g' - 1))` is additive and imaginary, and
    `tr (g - 1) = tr (g' - 1)`.
  - For each unitary `u` indexed by `X` there is an `s` such that `g - 1` and `g' - 1` are `u - 1`
    extended by zero along `e` and along `τ`.

## Relation to the literature

This file is the step of Laplace's method that makes restriction periods explicitly large. Near 1 a
discrete series coefficient of U(p,q) is an explicit phase times a number close to the interval
[0,1], up to a tenth of its size and an exponentially small error, so that the losses at the
archimedean places are at most powers of the weights. The integral formula for coefficients,
non-vanishing of periods and fixed-rank asymptotics for coherent states are known in the literature.
Related work: Nelson–Venkatesh, The orbit method and analysis of automorphic forms, 2021; H. He, On
the Gan–Gross–Prasad conjecture for U(p,q), 2017; B. Sun, Matrix coefficients of cohomologically
induced representations, 2007.
-/

@[expose] public section

section LaplaceMethod

open Matrix Fintype Complex Real MeasureTheory ComplexConjugate New.HCParam

namespace New.DiscreteSeries

/-- Let `a, c, t ∈ [0, 1]`. If `u` is within `a / 10 + t` of `a` and `v` within `c / 10 + t` of `c`,
then `u v` is within `0.21 a c + 4 t` of `a c`. -/
lemma norm_mul_sub_mul_le {a c t : ℝ} {u v : ℂ} (ha : a ∈ Set.Icc 0 1) (hc : c ∈ Set.Icc 0 1)
    (ht : t ∈ Set.Icc 0 1) (hu : ‖u - a‖ ≤ a / 10 + t) (hv : ‖v - c‖ ≤ c / 10 + t) :
    ‖u * v - ↑(a * c)‖ ≤ 0.21 * (a * c) + 4 * t := by
  calc ‖u * v - ↑(a * c)‖
      = ‖a * (v - c) + (u - a) * c + (u - a) * (v - c)‖ := by rw [ofReal_mul]; ring_nf
    _ ≤ ‖a * (v - c)‖ + ‖(u - a) * c‖ + ‖(u - a) * (v - c)‖ := norm_add₃_le
    _ ≤ a * (c / 10 + t) + (a / 10 + t) * c + (a / 10 + t) * (c / 10 + t) := by
        simp only [norm_mul, Complex.norm_of_nonneg ha.1, Complex.norm_of_nonneg hc.1]
        gcongr <;> linarith [ha.1, hc.1, ht.1]
    _ ≤ 0.21 * (a * c) + 4 * t := by nlinarith [ha.1, hc.1, ht.1, ha.2, hc.2, ht.2]

/-- A complex number `z` within `0.21 p + 4 t` of a real number `p ≥ 0` lies in the cone
`‖z‖ ≤ 2 re z + 12 t`. -/
lemma norm_le_two_mul_re_add {p t : ℝ} {z : ℂ} (hp : 0 ≤ p) (hz : ‖z - p‖ ≤ 0.21 * p + 4 * t) :
    ‖z‖ ≤ 2 * z.re + 12 * t := by
  have h_norm : ‖z‖ ≤ p + ‖z - p‖ := by
    simpa [abs_of_nonneg hp] using norm_le_insert' z p
  have h_re : -‖z - p‖ ≤ z.re - p := neg_le_of_abs_le (abs_re_le_norm (z - p))
  linarith

private lemma laplace_radius_bounds {T ρ : ℝ} (hT : 1 ≤ T) (hρ : T * ρ = 1e-13) :
    0 < ρ ∧ ρ ≤ 1e-13 := by
  have hpos : 0 < ρ := (mul_pos_iff_of_pos_left (zero_lt_one.trans_le hT)).1
    (by rw [hρ]; norm_num)
  exact ⟨hpos, (le_mul_of_one_le_left hpos.le hT).trans_eq hρ⟩

/-- If `T ≥ 1`, `T ρ = 10⁻¹³` and `h ≥ 10³⁰ T³`, then `(1 + ρ²) ^ (-h) ≤ exp (-100 T) ^ 4`. -/
lemma inv_one_add_sq_pow_le_exp_pow_four {T ρ : ℝ} {h : ℕ} (hT : 1 ≤ T) (hρ : T * ρ = 1e-13)
    (hh : 10 ^ 30 * T ^ 3 ≤ h) : (1 + ρ ^ 2)⁻¹ ^ h ≤ rexp (-100 * T) ^ 4 := by
  -- Take logarithms: `log (1 + ρ²) ≥ 2 ρ² / (ρ² + 2)`, `h ≥ 10³⁰ T³` and `ρ² T² = 10⁻²⁶`.
  have h_gap : 400 * T ≤ 10 ^ 30 * T ^ 3 * (2 * ρ ^ 2 / (ρ ^ 2 + 2)) := by
    have h_sq : T ^ 2 * ρ ^ 2 = 1e-13 ^ 2 := by rw [← mul_pow, hρ]
    field_simp
    nlinarith
  have h_logs : 400 * T ≤ h * (1 + ρ ^ 2).log :=
    h_gap.trans (mul_le_mul hh (le_log_one_add_of_nonneg (sq_nonneg ρ)) (by positivity)
      (Nat.cast_nonneg h))
  rw [← log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_inv,
    Real.log_exp, Nat.cast_ofNat]
  linarith

/-- If `N ≥ 1`, `t ≥ 1` and `h ≥ 10³⁰ (N t)³`, then `h ≥ 18 N`. -/
lemma eighteen_mul_le_of_mul_pow_three_le {N h : ℕ} {t : ℝ} (hN : 1 ≤ N) (ht : 1 ≤ t)
    (hh : 10 ^ 30 * (N * t) ^ 3 ≤ h) : 18 * N ≤ h := by
  have h_cube : N * t ≤ (N * t) ^ 3 :=
    le_self_pow₀ (one_le_mul_of_one_le_of_one_le (mod_cast hN) ht) three_ne_zero
  exact_mod_cast (by nlinarith : (18 * N : ℝ) ≤ h)

section Modulus

variable {n m X S : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  [DecidableEq X] [Group S] {ε : n → ℤˣ} {η : m → ℤˣ} {l : HCParam ε} {k : HCParam η} {τ : X → m}
  {B T ρ : ℝ} {M h : ℕ} {e : X ⊕ Fin M ≃ n} {j : S →* USign ε × USign η} {φ : S → ℂ}

namespace IsLaplaceDatum

variable (h_datum : IsLaplaceDatum l k j τ B e φ)
include h_datum

/-- Under `IsLaplaceDatum` the phase `φ` is imaginary, so the factor `exp (-φ s)` of
`laplaceIntegrand` has modulus one, and the modulus at `s` is the product of the moduli of the
discrete series coefficients at the two components of `j s`. -/
lemma norm_laplaceIntegrand (s : S) :
    ‖l.laplaceIntegrand k j φ s‖ = ‖l.dsCoeff (j s).1‖ * ‖k.dsCoeff (j s).2‖ := by
  simp [laplaceIntegrand, Complex.norm_exp, h_datum.re_phase_eq_zero]

open Norms.Frobenius in
/-- **Away from the maximal compact subgroup.** Let `j` and `φ` satisfy `IsLaplaceDatum` (so `φ` is
imaginary), let `T ≥ 1` and `T ρ = 10⁻¹³`, and let both doubled parameters `l`, `k` have gap
`500 · (dimension)³ + h` with `h ≥ 10³⁰ T³`. If the noncompact parts `y`, `y'` of the components of
`j s` (the entries that join indices of opposite signs) have `‖y‖² + ‖y'‖² ≥ ρ²` in the Frobenius
norm, then `laplaceIntegrand` has modulus at most `exp (-100 T)` at `s`. -/
lemma norm_laplaceIntegrand_le_of_far (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) (hT : 1 ≤ T)
    (hρ : T * ρ = 1e-13)
    (hh : 10 ^ 30 * T ^ 3 ≤ h) {s : S}
    (h_far : ρ ^ 2 ≤ ‖noncompactPart ε (j s).1‖ ^ 2 + ‖noncompactPart η (j s).2‖ ^ 2) :
    ‖l.laplaceIntegrand k j φ s‖ ≤ rexp (-100 * T) := by
  set y : ℝ := ‖noncompactPart ε (j s).1‖
  set y' : ℝ := ‖noncompactPart η (j s).2‖
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (exp_nonneg _) four_ne_zero).1 ?_
  calc ‖l.laplaceIntegrand k j φ s‖ ^ 4 = ‖l.dsCoeff (j s).1‖ ^ 4 * ‖k.dsCoeff (j s).2‖ ^ 4 := by
        rw [h_datum.norm_laplaceIntegrand, mul_pow]
    _ ≤ (1 + y ^ 2)⁻¹ ^ h * (1 + y' ^ 2)⁻¹ ^ h := by
        gcongr
        exacts [norm_dsCoeff_pow_four_le (hg := hl) _, norm_dsCoeff_pow_four_le (hg := hk) _]
    _ ≤ (1 + ρ ^ 2)⁻¹ ^ h := by
        rw [← mul_pow, ← mul_inv]
        gcongr
        linarith [mul_nonneg (sq_nonneg y) (sq_nonneg y')]
    _ ≤ rexp (-100 * T) ^ 4 := inv_one_add_sq_pow_le_exp_pow_four hT hρ hh

end IsLaplaceDatum

/-- The matrix of the block sum `U.sum (signMatrix_sum ε η) g` of `g.1` in `U(ε)` and `g.2` in
`U(η)` is the block diagonal matrix `fromBlocks g.1 0 0 g.2`. -/
lemma coe_sum_eq_fromBlocks (g : USign ε × USign η) :
    (U.sum (signMatrix_sum ε η) g : Matrix (n ⊕ m) (n ⊕ m) ℂ) =
      fromBlocks (g.1 : Matrix n n ℂ) 0 0 (g.2 : Matrix m m ℂ) :=
  rfl

open Norms.L2Operator in
/-- The operator norm of the block sum `g.1 ⊕ g.2` of elements of the unitary groups `U(ε)` and
`U(η)` is the larger of the two norms. -/
lemma norm_coe_sum_eq_max (g : USign ε × USign η) :
    ‖(U.sum (signMatrix_sum ε η) g : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖ =
      max ‖(g.1 : Matrix n n ℂ)‖ ‖(g.2 : Matrix m m ℂ)‖ := by
  rw [coe_sum_eq_fromBlocks, norm_fromBlocks_zero_zero]

open Norms.L2Operator in
/-- The distance to `1`, in the operator norm, of the block sum `g.1 ⊕ g.2` of elements of the
unitary groups `U(ε)` and `U(η)` is the larger of the two distances to `1`. -/
lemma norm_sum_sub_one (g : USign ε × USign η) :
    ‖(U.sum (signMatrix_sum ε η) g : Matrix (n ⊕ m) (n ⊕ m) ℂ) - 1‖ =
      max ‖(g.1 : Matrix n n ℂ) - 1‖ ‖(g.2 : Matrix m m ℂ) - 1‖ := by
  rw [← norm_fromBlocks_zero_zero, coe_sum_eq_fromBlocks]
  congr 1
  ext (a | a) (b | b) <;> simp [Matrix.one_apply]

end Modulus

/-- Let `j s = (g, g')` in `U(ε) × U(η)`. If `s ↦ g` is proper and `s ↦ g'` is continuous, then the
block diagonal sum `s ↦ g ⊕ g'` is a proper map to `U(ε ⊕ η)`. -/
lemma isProperMap_sum {n m S : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [Monoid S] {ε : n → ℤˣ} {η : m → ℤˣ} {j : S →* USign ε × USign η} [TopologicalSpace S]
    (hj : IsProperMap fun s : S ↦ (j s).1) (hj' : Continuous fun s : S ↦ (j s).2) :
    IsProperMap ((U.sum (signMatrix_sum ε η)).comp j) := by
  have hj_cont : Continuous fun s : S ↦ (j s).1 := hj.continuous
  have h_cont : Continuous ((U.sum (signMatrix_sum ε η)).comp j) := by
    rw [continuous_U_iff_matrix]
    change Continuous fun s ↦ fromBlocks ((j s).1 : Matrix n n ℂ) 0 0 ((j s).2 : Matrix m m ℂ)
    fun_prop
  -- Composing with the upper left block gives back the proper map `s ↦ g`.
  let block (x : USign (Sum.elim ε η)) : Matrix n n ℂ :=
    (x : Matrix (n ⊕ m) (n ⊕ m) ℂ).toBlocks₁₁
  have h_comp : IsProperMap (block ∘ (U.sum (signMatrix_sum ε η)).comp j) := by
    change IsProperMap ((fun g : USign ε ↦ (g : Matrix n n ℂ)) ∘ fun s : S ↦ (j s).1)
    exact isClosedEmbedding_U.isProperMap.comp hj
  exact isProperMap_of_comp_of_t2 h_cont (by fun_prop [toBlocks₁₁]) h_comp

/-- The embedding `a ↦ diag(a, 1)` of unitary groups is proper. -/
@[fun_prop]
theorem isProperMap_inl {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    {ε : n → ℤˣ} {η : m → ℤˣ} : IsProperMap (U.inl ε η) :=
  isProperMap_sum (j := MonoidHom.inl (USign ε) (USign η)) isProperMap_id continuous_const

open Norms.L2Operator in
/-- Let `j` and `φ`, defined on a group `S`, satisfy `IsLaplaceDatum` (so `φ` is imaginary). Let the
doubled parameters `l`, `k` have gap `500 · (dimension)³ + h` and entries bounded by `L`, with
`card n + card m + L ≤ β`. Suppose `j s = (g, g')` and the block diagonal sum `g ⊕ g'` is within
`(200 β⁵)⁻¹` of `1` in the operator norm. Then `laplaceIntegrand` at `s` has norm at least `1 / 4`,
as each coefficient has norm at least `1 / 2`. -/
lemma IsLaplaceDatum.one_div_four_le_norm_laplaceIntegrand {n m X S : Type} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X] [DecidableEq X] [Group S] [Nonempty n]
    [Nonempty m] {ε : n → ℤˣ} {η : m → ℤˣ} {l : HCParam ε} {k : HCParam η} {τ : X → m} {B β : ℝ}
    {L M h : ℕ} {e : X ⊕ Fin M ≃ n} {j : S →* USign ε × USign η} {φ : S → ℂ}
    (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) (hl_le : ∀ a : n, |l a| ≤ L)
    (hk_le : ∀ a : m, |k a| ≤ L) (hβ_le : card n + card m + L ≤ β) {s : S}
    (hs : ‖(U.sum (signMatrix_sum ε η) (j s) : Matrix (n ⊕ m) (n ⊕ m) ℂ) - 1‖ ≤ (200 * β ^ 5)⁻¹) :
    1 / 4 ≤ ‖l.laplaceIntegrand k j φ s‖ := by
  have hn_pos : (1 : ℝ) ≤ card n := Nat.one_le_cast.2 Fintype.card_pos
  have hm_pos : (1 : ℝ) ≤ card m := Nat.one_le_cast.2 Fintype.card_pos
  obtain ⟨h_fst, h_snd⟩ : ‖((j s).1 : Matrix n n ℂ) - 1‖ ≤ (200 * β ^ 5)⁻¹ ∧
      ‖((j s).2 : Matrix m m ℂ) - 1‖ ≤ (200 * β ^ 5)⁻¹ := by
    rwa [norm_sum_sub_one, max_le_iff] at hs
  have hl_half : 2⁻¹ ≤ ‖l.dsCoeff (j s).1‖ := half_le_norm_dsCoeff hl_le (by linarith) h_fst
  have hk_half : 2⁻¹ ≤ ‖k.dsCoeff (j s).2‖ := half_le_norm_dsCoeff hk_le (by linarith) h_snd
  calc (1 / 4 : ℝ) = 2⁻¹ * 2⁻¹ := by norm_num
    _ ≤ ‖l.dsCoeff (j s).1‖ * ‖k.dsCoeff (j s).2‖ := by gcongr
    _ = ‖l.laplaceIntegrand k j φ s‖ := (h_datum.norm_laplaceIntegrand s).symm

variable {n m X S : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype X]
  [DecidableEq X] [Group S] [Nonempty n] [Nonempty m] {ε : n → ℤˣ} {η : m → ℤˣ} {l : HCParam ε}
  {k : HCParam η} {τ : X → m} {B β T : ℝ} {L M h : ℕ} {e : X ⊕ Fin M ≃ n}
  {j : S →* USign ε × USign η} {φ : S → ℂ}

section Cone

open Norms.Frobenius

/-- The scale in the cone estimates is at least one when the first dimension is nonzero
and `log β ≥ 1`. -/
private lemma one_le_laplace_scale {n m : Type*} [Fintype n] [Fintype m] [Nonempty n]
    {β T : ℝ} (h_log_β : 1 ≤ β.log) (hT : T = (card n + card m : ℝ) ^ 2 * β.log) :
    1 ≤ T := by
  have h_card : (1 : ℝ) ≤ card n + card m := mod_cast Nat.add_pos_left Fintype.card_pos _
  rw [hT]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_card) h_log_β

/-- For `1 ≤ d`, `d + 1 ≤ D`, `D + L ≤ β`, `log β ≥ 1`, and `T = D² log β`, both `d²` and
`d² log (d + L + 1)` are at most `T`. -/
private lemma sq_and_sq_mul_log_le_laplace_scale {L : ℕ} {D β T d : ℝ}
    (hβ_le : D + L ≤ β) (h_log_β : 1 ≤ β.log) (hT : T = D ^ 2 * β.log)
    (hd : 1 ≤ d) (hd' : d + 1 ≤ D) :
    d ^ 2 ≤ T ∧ d ^ 2 * (d + L + 1).log ≤ T := by
  have h_sq : d ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h_log : (d + L + 1).log ≤ β.log := log_le_log (by positivity) (by linarith)
  rw [hT]
  exact ⟨h_sq.trans (le_mul_of_one_le_right (sq_nonneg _) h_log_β),
    mul_le_mul h_sq h_log (log_nonneg (by linarith)) (sq_nonneg _)⟩

omit [Nonempty n] [Nonempty m] in
/-- Near the identity (`‖(j s).1 - 1‖ ≤ 2⁻¹` and `‖(j s).2 - 1‖ ≤ 2⁻¹`), the phase `φ s` equals
the difference of the two matrix-logarithm traces, so `l.laplaceIntegrand k j φ s` factors as the
product of the two normalised discrete-series coefficients. -/
private lemma IsLaplaceDatum.laplaceIntegrand_eq_mul_div_cexp_of_near
    (h_datum : IsLaplaceDatum l k j τ B e φ) (hk : k.HasLargeGap h) {s : S}
    (h_fst : ‖((j s).1 : Matrix n n ℂ) - 1‖ ≤ 2⁻¹)
    (h_snd : ‖((j s).2 : Matrix m m ℂ) - 1‖ ≤ 2⁻¹) :
    l.laplaceIntegrand k j φ s =
      (l.dsCoeff (j s).1 /
        cexp (intDiagonal l.lowestKType * logOneAdd (subOnePair j s).1).trace) *
      ((-k).dsCoeff (j s).2 /
        cexp (intDiagonal (-k).lowestKType * logOneAdd (subOnePair j s).2).trace) := by
  -- The phase at the matrix logarithms `logOneAdd` of the two components of `j s` is still `φ s`.
  have h_phase : l.phase k ((subOnePair j s).map logOneAdd logOneAdd) = φ s :=
    h_datum.phase_logOneAdd s h_fst h_snd
  rw [laplaceIntegrand, ← h_phase, dsCoeff_neg hk]
  -- Unfold the phase as a difference of traces and use `exp (x - y) = exp x / exp y`.
  simp [phase, intDiagonal, field, ← diagonal_neg, Complex.exp_sub, Complex.exp_neg]

/-- **The cone near the identity.** Let `j` and `φ` satisfy `IsLaplaceDatum`: in particular `φ` is
additive, and for `(g, g') = j s` it is `φ s = tr (μ (g - 1)) - tr (μ' (g' - 1))`. Let both
parameters have gap `500 · (dimension)³ + h` and entries bounded by `L`, let
`card n + card m + L ≤ β` and `log β ≥ 1`, put `T = (card n + card m)² log β` and let `δ T ≤ 10⁻¹²`.
If `g - 1` and `g' - 1` have Frobenius norm at most `δ`, then `z = laplaceIntegrand s` lies in the
cone `‖z‖ ≤ 2 re z + 12 exp (-100 T)`. -/
lemma IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add_of_near
    (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) (hl_le : ∀ a : n, |l a| ≤ L)
    (hk_le : ∀ a : m, |k a| ≤ L) (hβ_le : card n + card m + L ≤ β) (h_log_β : 1 ≤ β.log)
    (hT : T = (card n + card m : ℝ) ^ 2 * β.log) {δ : ℝ} (hδ : δ * T ≤ 1e-12)
    {s : S} (h_fst : ‖((j s).1 : Matrix n n ℂ) - 1‖ ≤ δ)
    (h_snd : ‖((j s).2 : Matrix m m ℂ) - 1‖ ≤ δ) :
    ‖l.laplaceIntegrand k j φ s‖ ≤ 2 * (l.laplaceIntegrand k j φ s).re + 12 * rexp (-100 * T) := by
  -- The phases cancel, so the value is close to a product of two numbers in `[0, 1]`.
  have hn_pos : (1 : ℝ) ≤ card n := Nat.one_le_cast.2 Fintype.card_pos
  have hm_pos : (1 : ℝ) ≤ card m := Nat.one_le_cast.2 Fintype.card_pos
  have hT_one : 1 ≤ T := one_le_laplace_scale h_log_β hT
  have hδ_half : δ ≤ 2⁻¹ := by nlinarith only [hT_one, hδ]
  obtain ⟨hn_sq, hn_log⟩ := sq_and_sq_mul_log_le_laplace_scale hβ_le h_log_β hT hn_pos (by linarith)
  obtain ⟨hm_sq, hm_log⟩ := sq_and_sq_mul_log_le_laplace_scale hβ_le h_log_β hT hm_pos (by linarith)
  set ratio_l : ℂ := l.dsCoeff (j s).1 /
    cexp (intDiagonal l.lowestKType * logOneAdd (subOnePair j s).1).trace
  set ratio_k : ℂ := (-k).dsCoeff (j s).2 /
    cexp (intDiagonal (-k).lowestKType * logOneAdd (subOnePair j s).2).trace
  have h_prod : l.laplaceIntegrand k j φ s = ratio_l * ratio_k :=
    h_datum.laplaceIntegrand_eq_mul_div_cexp_of_near hk (h_fst.trans hδ_half) (h_snd.trans hδ_half)
  obtain ⟨a, ha, ha_near⟩ : ∃ a ∈ Set.Icc (0 : ℝ) 1, ‖ratio_l - a‖ ≤ a / 10 + rexp (-100 * T) :=
    exists_norm_dsCoeff_div_cexp_sub_le hl hl_le h_fst hT_one hn_sq hn_log hδ
  obtain ⟨c, hc, hc_near⟩ : ∃ c ∈ Set.Icc (0 : ℝ) 1, ‖ratio_k - c‖ ≤ c / 10 + rexp (-100 * T) :=
    exists_norm_dsCoeff_div_cexp_sub_le hk.neg (by simpa using hk_le) h_snd hT_one hm_sq hm_log hδ
  have h_exp : rexp (-100 * T) ∈ Set.Icc 0 1 := ⟨exp_nonneg _, exp_le_one_iff.2 (by linarith)⟩
  rw [h_prod]
  exact norm_le_two_mul_re_add (mul_nonneg ha.1 hc.1)
    (norm_mul_sub_mul_le ha hc h_exp ha_near hc_near)

/-- **The cone.** Let `j` and `φ` satisfy `IsLaplaceDatum` with `B ≥ 1`: the weight of the lowest
`K`-type of `l` is `0` on `X` and decreases in `[-3 B, -B]` elsewhere, that of `k` is nonnegative
and `0` on `X`, the difference `φ` of the two phases is additive and imaginary, and the image of `j`
contains `U(X)`, placed in the two factors by `e` and `τ`. Let the entries of `l` and `k` be bounded
by `L`, let `card n + card m + L ≤ β` and `log β ≥ 1`, and put `T = (card n + card m)² log β`. Let
both doubled parameters have gap `500 · (dimension)³ + h` with `h ≥ 10³⁰ T³`. Then every value `z`
of `laplaceIntegrand` at an `s`, with `j s = (g, g')`, satisfies
`‖z‖ ≤ 2 re z + 12 exp (-100 T)`. -/
lemma IsLaplaceDatum.norm_laplaceIntegrand_le_mul_re_add (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hl : l.HasLargeGap h)
    (hk : k.HasLargeGap h) (hB : 1 ≤ B) (hl_le : ∀ a : n, |l a| ≤ L) (hk_le : ∀ a : m, |k a| ≤ L)
    (hβ_le : card n + card m + L ≤ β) (h_log_β : 1 ≤ β.log)
    (hT : T = (card n + card m : ℝ) ^ 2 * β.log) (hh : 10 ^ 30 * T ^ 3 ≤ h) (s : S) :
    ‖l.laplaceIntegrand k j φ s‖ ≤ 2 * (l.laplaceIntegrand k j φ s).re + 12 * rexp (-100 * T) := by
  have hT_one : 1 ≤ T := one_le_laplace_scale h_log_β hT
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, T * ρ = 1e-13 := ⟨1e-13 / T, by field_simp⟩
  rcases le_total (‖noncompactPart ε (j s).1‖ ^ 2 + ‖noncompactPart η (j s).2‖ ^ 2) (ρ ^ 2) with
    h_near | h_far
  · -- By localization the value at `s` is also taken at a `t` with `j t` within `4 ρ` of `1`.
    obtain ⟨hρ_pos, hρ_le⟩ := laplace_radius_bounds hT_one hρ
    obtain ⟨t, hθ, h_fst, h_snd⟩ : ∃ t : S,
        l.laplaceIntegrand k j φ s = l.laplaceIntegrand k j φ t ∧
        ‖(subOnePair j t).1‖ ≤ 4 * ρ ∧ ‖(subOnePair j t).2‖ ≤ 4 * ρ :=
      h_datum.exists_laplaceIntegrand_eq_and_norm_subOnePair_le ρ hB hρ_pos.le
        (hρ_le.trans (by norm_num)) s h_near
    rw [hθ]
    exact h_datum.norm_laplaceIntegrand_le_mul_re_add_of_near hl hk hl_le hk_le hβ_le h_log_β hT
      (by linarith : 4 * ρ * T ≤ 1e-12) h_fst h_snd
  · -- Away from the maximal compact subgroups the gap makes the value itself small.
    have h_small : ‖l.laplaceIntegrand k j φ s‖ ≤ rexp (-100 * T) :=
      h_datum.norm_laplaceIntegrand_le_of_far hl hk hT_one hρ hh h_far
    linarith [exp_nonneg (-100 * T),
      neg_le_of_abs_le (abs_re_le_norm (l.laplaceIntegrand k j φ s))]

end Cone

open Norms.L2Operator

/-- **Decay.** Let `j` and `φ` satisfy `IsLaplaceDatum` (so `φ` is imaginary). Let `l` and `k`
satisfy `HasLargeGap h`, i.e. have gap `500 · (dimension)³ + h`. Let `c ≤ h` and `j s = (g, g')`,
and write `g ⊕ g'` for the block diagonal sum `U.sum (signMatrix_sum ε η) (j s)` in `U(ε ⊕ η)`. Then
the norm of `laplaceIntegrand` at `s` is at most `(2 / ‖g ⊕ g'‖) ^ c`, where `‖g ⊕ g'‖` is the
operator norm. -/
lemma IsLaplaceDatum.norm_laplaceIntegrand_le_pow (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) {c : ℕ} (hc : c ≤ h) (s : S) :
    ‖l.laplaceIntegrand k j φ s‖ ≤
      (2 / ‖(U.sum (signMatrix_sum ε η) (j s) : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖) ^ c := by
  -- Use the decay of the coefficient at the larger component; the other one is at most `1`.
  rw [h_datum.norm_laplaceIntegrand, norm_coe_sum_eq_max]
  rcases max_choice ‖((j s).1 : Matrix n n ℂ)‖ ‖((j s).2 : Matrix m m ℂ)‖ with h_max | h_max
  · rw [h_max]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_dsCoeff_le_one hk _)).trans
      (norm_dsCoeff_le_pow hl (hc.trans le_add_self) _)
  · rw [h_max]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_dsCoeff_le_one hl _)).trans
      (norm_dsCoeff_le_pow hk (hc.trans le_add_self) _)

/-- If `‖z‖ ≤ 2 re z + 12 E²` and `‖z‖ ≤ G²` with `E, G ≥ 0`, then `‖z‖ ≤ 2 re z + 6 E G`: this is
the geometric mean of the bounds `12 E²` and `3 G²` for `‖z‖ - 2 re z`. -/
lemma norm_le_two_mul_re_add_mul {z : ℂ} {E G : ℝ} (hE : 0 ≤ E) (hG : 0 ≤ G)
    (h_cone : ‖z‖ ≤ 2 * z.re + 12 * E ^ 2) (h_decay : ‖z‖ ≤ G ^ 2) :
    ‖z‖ ≤ 2 * z.re + 6 * E * G := by
  by_contra h_gt
  have h_nonneg : 0 ≤ 6 * E * G := by positivity
  have h_sq : (‖z‖ - 2 * z.re) * (‖z‖ - 2 * z.re) ≤ 12 * E ^ 2 * (3 * G ^ 2) :=
    mul_le_mul (by linarith) (by linarith [neg_le_of_abs_le (abs_re_le_norm z)]) (by linarith)
      (by positivity)
  linarith [mul_self_lt_mul_self h_nonneg (by linarith : 6 * E * G < ‖z‖ - 2 * z.re)]

/-- **Decay and the cone.** Let `j` and `φ` satisfy `IsLaplaceDatum` with `B ≥ 1`. Let the entries
of `l` and `k` be bounded by `L`, let `log β ≥ 1` and `card n + card m + L ≤ β`, and put
`N = (card n + card m)²`. Let both doubled parameters have gap `500 · (dimension)³ + h`, with
`h ≥ 10³⁰ (N log β)³`. Write `j s = (g, g')` and `z` for the value at `s` of `laplaceIntegrand`.
Put `G = (2 / ‖g ⊕ g'‖) ^ (9 N)` in the operator norm. Then `‖z‖ ≤ G` and
`‖z‖ ≤ 2 re z + 6 β ^ (-50 N) G`. -/
lemma IsLaplaceDatum.norm_laplaceIntegrand_le_two_mul_re_add
    (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) (hB : 1 ≤ B) (hl_le : ∀ a : n, |l a| ≤ L)
    (hk_le : ∀ a : m, |k a| ≤ L) (hβ_le : card n + card m + L ≤ β) (hβ : 1 ≤ β.log)
    (hh : 10 ^ 30 * ((card n + card m) ^ 2 * β.log) ^ 3 ≤ h) (s : S) :
    ‖l.laplaceIntegrand k j φ s‖ ≤
      (2 / ‖(U.sum (signMatrix_sum ε η) (j s) : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖) ^
        (9 * (card n + card m) ^ 2) ∧
    ‖l.laplaceIntegrand k j φ s‖ ≤ 2 * (l.laplaceIntegrand k j φ s).re +
      6 * β⁻¹ ^ (50 * (card n + card m) ^ 2) *
        (2 / ‖(U.sum (signMatrix_sum ε η) (j s) : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖) ^
          (9 * (card n + card m) ^ 2) := by
  -- Combine the constant error of the cone with the decay `‖z‖ ≤ (2 / ‖g ⊕ g'‖) ^ (18 N)`.
  set N : ℕ := (card n + card m) ^ 2 with hN
  have hN_cast : (N : ℝ) = (card n + card m) ^ 2 := by simp [hN]
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ_le
  have h_gap : 18 * N ≤ h := eighteen_mul_le_of_mul_pow_three_le
    (Nat.one_le_pow _ _ (Nat.add_pos_left card_pos _)) hβ (by rwa [hN_cast])
  have h_err : rexp (-100 * ((card n + card m : ℝ) ^ 2 * β.log)) = (β⁻¹ ^ (50 * N)) ^ 2 := by
    rw [← hN_cast, ← pow_mul, ← exp_log (inv_pos.2 hβ_pos), ← Real.exp_natCast_mul, Real.log_inv]
    push_cast
    ring_nf
  have h_cone : ‖l.laplaceIntegrand k j φ s‖ ≤
      2 * (l.laplaceIntegrand k j φ s).re + 12 * (β⁻¹ ^ (50 * N)) ^ 2 :=
    (h_datum.norm_laplaceIntegrand_le_mul_re_add hl hk hB hl_le hk_le hβ_le hβ rfl hh s).trans_eq
      (by rw [h_err])
  set G := (2 / ‖(U.sum (signMatrix_sum ε η) (j s) : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖) ^ (9 * N)
  have h_square_exp : 9 * N * 2 = 18 * N := by omega
  have h_decay_sq : ‖l.laplaceIntegrand k j φ s‖ ≤ G ^ 2 := by
    simpa only [G, ← pow_mul, h_square_exp] using
      h_datum.norm_laplaceIntegrand_le_pow hl hk h_gap s
  exact ⟨h_datum.norm_laplaceIntegrand_le_pow hl hk (by omega) s,
    norm_le_two_mul_re_add_mul (by positivity) (by positivity) h_cone h_decay_sq⟩

variable [MeasurableSpace S] [MeasurableMul S] (ν : Measure S) [ν.IsMulRightInvariant]

/-- **Laplace's method.** Let `j : S →* U(ε) × U(η)` and `φ` satisfy `IsLaplaceDatum` with `B ≥ 1`:
the weight of the lowest `K`-type of `l` is `0` at the indices `e (inl x)`, `x : X`, and decreases
in `[-3 B, -B]` elsewhere, that of `k` is nonnegative and `0` on the image of `τ`, the difference
`φ` of the two phases is additive and imaginary, and the image of `j` contains `U(X)`, placed in the
two factors by `e` and `τ`. Let the first component of `j` be proper and the second continuous, and
let `ν` be a right invariant measure on `S` that is finite on compact sets. Let the entries of the
Harish-Chandra parameters `l = 2λ`, `k` (doubled) be bounded by `L`, let `β ≥ 10¹²` bound
`card n + card m + L`, and let both have gap `500 · (dimension)³ + h` with
`h ≥ 10³⁰ ((card n + card m)² log β)³`. Then the function `θ = laplaceIntegrand` is integrable, and
the volume of the set of `s` at which both components of `j s` have operator norm at most `β + 1` is
at most `β ^ (20 (card n + card m)²) ‖∫ θ‖`. -/
theorem IsLaplaceDatum.laplace_method [TopologicalSpace S] [BorelSpace S]
    [IsFiniteMeasureOnCompacts ν] (h_datum : IsLaplaceDatum l k j τ B e φ)
    (hj : IsProperMap fun s : S ↦ (j s).1) (hj' : Continuous fun s : S ↦ (j s).2)
    (hl : l.HasLargeGap h) (hk : k.HasLargeGap h) (hB : 1 ≤ B) (hl_le : ∀ a : n, |l a| ≤ L)
    (hk_le : ∀ a : m, |k a| ≤ L) (hβ : 10 ^ 12 ≤ β) (hβ_le : card n + card m + L ≤ β)
    (hh : 10 ^ 30 * ((card n + card m) ^ 2 * β.log) ^ 3 ≤ h) :
    Integrable (l.laplaceIntegrand k j φ) ν ∧
    ν {s : S | ‖((j s).1 : Matrix n n ℂ)‖ ≤ β + 1 ∧ ‖((j s).2 : Matrix m m ℂ)‖ ≤ β + 1} ≤
      ENNReal.ofReal (β ^ (20 * (card n + card m) ^ 2) *
        ‖∫ s : S, l.laplaceIntegrand k j φ s ∂ν‖) := by
  -- Integrate the pointwise bounds (cone and decay) via Tau Ceti's volume bound, taking
  -- `f = l.laplaceIntegrand k j φ` and the proper map `J : s ↦ g ⊕ g'`, where `j s = (g, g')`.
  have h_log : 1 ≤ β.log := (le_log_iff_exp_le (by positivity)).2
    (exp_one_lt_three.le.trans (by linarith))
  let J : S →* USign (Sum.elim ε η) := (U.sum (signMatrix_sum ε η)).comp j
  have hJ : IsProperMap J := isProperMap_sum hj hj'
  have hQ : signMatrix (Sum.elim ε η) ∈ unitary (Matrix (n ⊕ m) (n ⊕ m) ℂ) :=
    IsHermitianInvolution.mem_unitary
  have hθ_cont : Continuous (l.laplaceIntegrand k j φ) := by
    have hj_cont : Continuous fun s : S ↦ (j s).1 := hj.continuous
    obtain rfl : (fun s : S ↦ l.phase k (subOnePair j s)) = φ := funext h_datum.phase_eq
    fun_prop [laplaceIntegrand, phase]
  have h_decay_cone : ∀ s : S,
      ‖l.laplaceIntegrand k j φ s‖ ≤
        (2 / ‖(J s : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖) ^ (9 * card (n ⊕ m) ^ 2) ∧
      ‖l.laplaceIntegrand k j φ s‖ ≤ 2 * (l.laplaceIntegrand k j φ s).re +
        6 * β⁻¹ ^ (50 * card (n ⊕ m) ^ 2) *
          (2 / ‖(J s : Matrix (n ⊕ m) (n ⊕ m) ℂ)‖) ^ (9 * card (n ⊕ m) ^ 2) := by
    rw [card_sum]
    exact h_datum.norm_laplaceIntegrand_le_two_mul_re_add hl hk hB hl_le hk_le hβ_le h_log hh
  have h_near : ∀ s : S, ‖(J s : Matrix (n ⊕ m) (n ⊕ m) ℂ) - 1‖ ≤ (200 * β ^ 5)⁻¹ →
      1 / 4 ≤ ‖l.laplaceIntegrand k j φ s‖ :=
    fun s hs ↦ h_datum.one_div_four_le_norm_laplaceIntegrand hl hk hl_le hk_le hβ_le hs
  obtain ⟨hθ_int, h_vol⟩ :=
    unitaryGroupOf.integrable_and_measure_setOf_norm_le_le_pow_mul_norm_integral ν hQ
      hJ.continuous (measure_ball_ne_top_of_isProperMap ν hJ 1) hθ_cont.aestronglyMeasurable hβ
      (fun s ↦ (h_decay_cone s).1) (fun s ↦ (h_decay_cone s).2) h_near
  refine ⟨hθ_int, (measure_mono fun s hs ↦ ?_).trans (by simpa only [card_sum] using h_vol)⟩
  simpa [J, norm_coe_sum_eq_max] using hs

end New.DiscreteSeries

end LaplaceMethod
