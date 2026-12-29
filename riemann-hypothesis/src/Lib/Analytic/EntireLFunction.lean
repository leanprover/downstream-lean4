module

import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Lib.General.NumberTheory.ImaginaryQuadraticField
public import TauCeti.Analysis.LaplaceTransform.Basic
public import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.MeasureTheory.Integral.Exp.Complex

/-!
# Polar functions and logarithmic derivatives of Dirichlet L-functions

This part defines `New.IsPolar`, the condition that a Laplace-type transform of an error term
continues meromorphically with at most simple poles in the right half-plane. It also expresses
`∑ χ(n) Λ(n) n^{-s}` through the logarithmic derivative of `New.entireL χ` and identifies the
residues of that logarithmic derivative with the orders of the zeros of `New.entireL χ`.

## Main definitions and results

* `New.IsPolar`: `∫₀^∞ E(v) e^{(1-s)v} dv` (the Laplace transform `TauCeti.HasLaplace` of
  `E(v) e^v`) converges for `re s > 2` and continues to a function of `s` meromorphic on `re s > 0`
  with at most simple poles of residue (trailing coefficient) `r ρ` there.
* `New.isPolar_of_tendsto`: `IsPolar` from the limits of `(z - ρ) Φ(z)`.
* `New.LSeriesHasSum_mul_vonMangoldt`: `∑ χ(n) Λ(n) n^{-s}` in terms of the logarithmic derivative
  of `New.entireL χ`.
* `New.tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt`: the residues of that logarithmic
  derivative are the orders of the zeros of `New.entireL χ`.

Notions from other files:
* `New.entireL`: The entire function equal to L(s, χ) if χ is not principal, and to the continuation
  of (s − 1)L(s, χ) if χ is principal.

## Relation to the literature

Known; see `Lib.Analytic.Landau` for sources.
-/

@[expose] public section

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology ComplexOrder AnalyticOnNhd Real

namespace New

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

/-! ### Polar functions and Laplace integrals -/

/-- The transform `∫₀^∞ E(v) e^{(1-s)v} dv`, the Laplace transform of `E(v) e^v`, converges
absolutely for `re s > 2` and continues from there to a function `Φ` meromorphic on `re s > 0`
whose poles there are at most simple (order at least `-1`); for `re ρ > 0`, `r ρ` is the residue at
`ρ`, which is the trailing coefficient at a pole and `0` where there is no pole. For `E(v) = R(e^v)`
the transform is `∫₁^∞ R(y) y^{-s} dy`. -/
def IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) : Prop :=
  ∃ Φ : ℂ → ℂ, MeromorphicOn Φ {s | 0 < s.re} ∧
    -- (a) `Φ` is the transform of `E` far to the right
    (∀ s : ℂ, 2 < s.re → TauCeti.HasLaplace (fun v ↦ ((E v * Real.exp v : ℝ) : ℂ)) s (Φ s)) ∧
    -- (b) at most simple poles in `re ρ > 0`, with residues `r ρ`
    ∀ ρ : ℂ, 0 < ρ.re → -1 ≤ meromorphicOrderAt Φ ρ ∧
      r ρ = if meromorphicOrderAt Φ ρ < 0 then meromorphicTrailingCoeffAt Φ ρ else 0

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

/-- If `E` is measurable and `|E v| ≤ C e^v` for `v ≥ 0`, the transform
`∫₀^∞ E(v) e^{(1-s)v} dv` converges for `re s > 2`. -/
lemma integrableOn_laplace_of_abs_le {C : ℝ} (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ ↦ E v * Complex.exp ((1 - s) * v)) (Ioi 0) := by
  have h_growth : ∀ᵐ v ∂volume.restrict (Ioi 0), ‖(E v : ℂ)‖ ≤ C * Real.exp (1 * v) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ by
      simpa [Real.norm_eq_abs] using hE_growth v hv.le
  have h_decay : 1 < (s - 1).re := by simp; linarith
  simpa [IntegrableOn, neg_sub, smul_eq_mul, mul_comm] using
    TauCeti.integrable_cexp_neg_mul_smul_of_norm_le_mul_exp (s := s - 1)
      (Complex.continuous_ofReal.measurable.comp hE).aestronglyMeasurable h_growth h_decay

/-- Let `Φ` be meromorphic on `re s > 0`. If its value at `s` is the Laplace transform of `E`
at `s - 1` for `re s > 2`, and `(z - ρ) Φ(z) → r ρ` at every `ρ` with positive real part, then
`IsPolar E r`. The transform hypothesis includes absolute convergence. -/
lemma isPolar_of_tendsto {r Φ : ℂ → ℂ} (hΦ : MeromorphicOn Φ {s | 0 < s.re})
    (h_transform : ∀ s : ℂ, 2 < s.re →
      TauCeti.HasLaplace (fun v : ℝ ↦ (E v : ℂ)) (s - 1) (Φ s))
    (hΦ_res : ∀ ρ : ℂ, 0 < ρ.re → Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 (r ρ))) :
    IsPolar E r := by
  refine ⟨Φ, hΦ, fun s hs ↦ ?_, fun ρ hρ ↦ ?_⟩
  · convert (h_transform s hs).cexp_mul_smul (s := s) (w := 1) using 1
    funext v
    simp only [one_mul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]
    exact mul_comm _ _
  -- Tau Ceti's residue API: the limit bounds the order below by `-1` and is the residue.
  have h_order : -1 ≤ meromorphicOrderAt Φ ρ :=
    TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul (hΦ_res ρ hρ)
  have h_res := TauCeti.Contour.residue_eq_of_tendsto_sub_mul (hΦ ρ hρ) (hΦ_res ρ hρ)
  refine ⟨h_order, ?_⟩
  rw [← h_res]
  split_ifs with h_neg
  · -- A pole of order at least `-1` is simple, and there the residue is the trailing coefficient.
    have h_cover : (-1 : WithTop ℤ) ⋖ 0 := WithTop.coe_covBy_coe.2 (Order.covBy_succ (-1 : ℤ))
    have h_one : meromorphicOrderAt Φ ρ = (-1 : ℤ) := (h_cover.le_of_lt h_neg).antisymm h_order
    exact TauCeti.Contour.residue_eq_meromorphicTrailingCoeffAt_of_order_eq_neg_one h_one
  · exact TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg (hΦ ρ hρ) (not_lt.1 h_neg)

/-- If the summands indexed by the characters modulo `q` have norm at most `C`, then subtracting
`1` from their sum and dividing by `q.totient` gives norm at most `C + 1`. -/
lemma norm_sum_dirichletCharacter_sub_one_div_totient_le {q : ℕ} [NeZero q]
    {f : DirichletCharacter ℂ q → ℂ} {C : ℝ} (hf : ∀ χ, ‖f χ‖ ≤ C) :
    ‖((∑ χ, f χ) - 1) / (q.totient : ℂ)‖ ≤ C + 1 := by
  have h_card : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have h_mean : ‖(∑ χ, f χ) / (q.totient : ℂ)‖ ≤ C := by
    rw [← h_card, ← Fintype.expect_eq_sum_div_card]
    exact (RCLike.norm_expect_le (K := ℂ)).trans
      (Finset.expect_le ⟨1, Finset.mem_univ _⟩ fun χ _ ↦ hf χ)
  have hφ : (1 : ℝ) ≤ q.totient := mod_cast Nat.totient_pos.2 (NeZero.pos q)
  rw [sub_div]
  refine norm_sub_le_of_le h_mean ?_
  simpa only [norm_div, norm_one, Complex.norm_natCast] using div_le_self zero_le_one hφ

/-! ### The logarithmic derivative of a Dirichlet L-function -/

@[fun_prop]
lemma analyticAt_entireL (s : ℂ) : AnalyticAt ℂ (entireL χ) s := by
  refine Differentiable.analyticAt ?_ s
  rw [entireL]
  split_ifs with hχ
  exacts [differentiable_LFunctionTrivChar₁ N, differentiable_LFunction hχ]

/-- Away from `s = 1`, removing the possible pole preserves nonvanishing: for a Dirichlet character
`χ` and a complex number `s ≠ 1`, the entire function `entireL χ`, which is `L(s, χ)` or
`(s - 1) L(s, χ)`, is nonzero at `s` if and only if `L(s, χ)` is. -/
lemma entireL_ne_zero_iff (hs : s ≠ 1) : entireL χ s ≠ 0 ↔ χ.LFunction s ≠ 0 := by
  rw [entireL]
  split_ifs with hχ
  · subst χ
    rw [LFunctionTrivChar₁, Function.update_of_ne hs, mul_ne_zero_iff]
    exact and_iff_right (sub_ne_zero.2 hs)
  · rfl

/-- `entireL χ` has no zero in `re s ≥ 1`. -/
lemma entireL_ne_zero (hs : 1 ≤ s.re) : entireL χ s ≠ 0 := by
  obtain rfl | hs_ne := eq_or_ne s 1
  · rw [entireL]
    split_ifs with hχ
    · exact LFunctionTrivChar₁_apply_one_ne_zero N
    · exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
  · exact (entireL_ne_zero_iff χ hs_ne).2 (LFunction_ne_zero_of_one_le_re χ (.inr hs_ne) hs)

open scoped Classical in
/-- For `re s > 1`, the series `∑ χ(n) Λ(n) n^{-s}` has the sum `-L'/L(s, χ)`, written through
`entireL χ`, which is `L(s, χ)`, or `(s - 1) L(s, χ)` for principal `χ`. The term `1 / (s - 1)` is
present only for `χ = 1`.

Reference: [Strömbergsson, *Analytic Number Theory -- Lecture Notes Based on Davenport's Book*
(§11.2, proof of Lemma 11.2, (398), p. 174)][strombergsson2023]. -/
lemma LSeriesHasSum_mul_vonMangoldt (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ n * Λ n) s
      ((if χ = 1 then 1 else 0) / (s - 1) - logDeriv (entireL χ) s) := by
  refine LSeriesHasSum_iff.2 ⟨χ.LSeriesSummable_twist_vonMangoldt hs, ?_⟩
  -- The series is `-L' / L`; for `χ = 1` the factor `s - 1` of `entireL` adds `1 / (s - 1)` to the
  -- logarithmic derivative.
  have hs_ne : s ≠ 1 := ne_of_apply_ne re hs.ne'
  change LSeries ((fun n : ℕ ↦ χ n) * fun n : ℕ ↦ (Λ n : ℂ)) s = _
  rw [neg_eq_iff_eq_neg.mp (χ.logDeriv_LFunction_eq_neg_LSeries hs).symm, entireL]
  obtain rfl | hχ := eq_or_ne χ 1
  · rw [ite_eq_left rfl, ite_eq_left rfl, logDeriv_apply, logDeriv_apply,
      deriv_LFunctionTrivChar₁_apply_of_ne_one N hs_ne, LFunctionTrivChar₁,
      Function.update_of_ne hs_ne, LFunctionTrivChar]
    field [sub_ne_zero.2 hs_ne, LFunction_ne_zero_of_one_le_re 1 (.inr hs_ne) hs.le]
  · simp [hχ]

/-- Since `entireL χ` is entire and nonzero at `s = 1`, its order of vanishing at any `s`
is finite, making `analyticOrderNatAt` exact for the logarithmic derivative residue. -/
lemma analyticOrderAt_entireL_ne_top (s : ℂ) : analyticOrderAt (entireL χ) s ≠ ⊤ := by
  -- An entire function of infinite order at a point is zero, but `entireL χ 1 ≠ 0`.
  exact fun h_top ↦ entireL_ne_zero χ le_rfl
    (congrFun ((analyticOrderAt_eq_top_iff_eq_zero s (by fun_prop)).1 h_top) 1)

/-- For `s : ℂ`, `analyticOrderNatAt (entireL χ) s = 0` if and only if `entireL χ s ≠ 0`, since
the order is finite (`analyticOrderAt_entireL_ne_top`), so `Nat.cast` is faithful. -/
lemma analyticOrderNatAt_entireL_eq_zero_iff (s : ℂ) :
    analyticOrderNatAt (entireL χ) s = 0 ↔ entireL χ s ≠ 0 := by
  rw [← (analyticAt_entireL χ s).analyticOrderAt_eq_zero,
    ← Nat.cast_analyticOrderNatAt (analyticOrderAt_entireL_ne_top χ s), Nat.cast_eq_zero]

/-- The logarithmic derivative of `entireL χ`, which is `L(s, χ)`, or `(s - 1) L(s, χ)` for
principal `χ`, has at most a simple pole at `s`. Its residue is the order of vanishing of
`entireL χ` at `s`. -/
lemma tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt (s : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - s) * logDeriv (entireL χ) z) (𝓝[≠] s)
      (𝓝 (analyticOrderNatAt (entireL χ) s : ℂ)) := by
  let n := analyticOrderNatAt (entireL χ) s
  have h_ord : meromorphicOrderAt (entireL χ) s = ((n : ℤ) : WithTop ℤ) := by
    rw [(analyticAt_entireL χ s).meromorphicOrderAt_eq,
      ← Nat.cast_analyticOrderNatAt (analyticOrderAt_entireL_ne_top χ s)]
    rfl
  have h_meromorphic := (analyticAt_entireL χ s).meromorphicAt
  rw [← Int.cast_natCast,
    ← TauCeti.Contour.residue_logDeriv_eq_meromorphicOrderAt h_meromorphic h_ord]
  exact TauCeti.Contour.tendsto_sub_mul_nhds_residue h_meromorphic.logDeriv
    (TauCeti.Contour.neg_one_le_meromorphicOrderAt_logDeriv h_meromorphic)

end New
