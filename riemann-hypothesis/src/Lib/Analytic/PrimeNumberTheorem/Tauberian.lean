module

import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.Analysis.LaplaceTransform.QuantitativeTauberian
public import Lib.Speed
import Lib.Analytic.EntireLFunction

/-!
# A Tauberian theorem with a power of the logarithm

Let `R` be measurable and Lipschitz on `v ≥ 0`, and let its transform `∫₀^∞ R(v) e^{(1 - s) v} dv`
be `(F s - F 1) / (s - 1)` in `re s > 2`. Suppose that for all large `l` the function `F` is
holomorphic and at most `l ^ A` on `re s ≥ 1 - l ^ (-A)`, `|s| ≤ e ^ l`. Then `R(v) = O(v ^ (-B))`
for every `B`.

This file wraps `TauCeti.eventually_norm_le_inv_pow_of_hasLaplace_dslope`, converting the unit-step
Lipschitz hypothesis on `[0, ∞)` and the shifted transform equation into `LipschitzOnWith` and
`TauCeti.HasLaplace`.
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology

open scoped Real

namespace New

/-- **Tauberian theorem.** Let `R` be measurable and Lipschitz on `v ≥ 0` (it suffices to test steps
of length at most `1`), with transform `∫₀^∞ R(v) e^{(1 - s) v} dv = (F s - F 1) / (s - 1)` in
`re s > 2`. Suppose that for all large `l` the function `F` is holomorphic and at most `l ^ A` on
`re s ≥ 1 - l ^ (-A)`, `|s| ≤ e ^ l`. Then `|R(u)| ≤ u ^ (-B)` for every `B` and all large `u`. -/
theorem eventually_abs_le_inv_pow_of_transform {R : ℝ → ℝ} {F : ℂ → ℂ} {L : ℝ} (hR : Measurable R)
    (h_lip : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ u + 1 → |R v - R u| ≤ L * (v - u))
    (h_transform : ∀ s : ℂ, 2 < s.re →
      (F s - F 1) / (s - 1) = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v)) {A : ℕ}
    (hF : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ rexp l →
      DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ l ^ A) (B : ℕ) :
    ∀ᶠ u : ℝ in atTop, |R u| ≤ 1 / u ^ B := by
  have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (h_lip 0 1 le_rfl zero_le_one (by simp))
  have h_lip_R : LipschitzOnWith (NNReal.mk L hL) R (Ici (0 : ℝ)) := by
    refine (convex_Ici _).lipschitzOnWith_of_locally_dist_le fun x hx ↦ ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x zero_lt_one),
      self_mem_nhdsWithin] with y hy hy0
    simp only [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mk]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h_lip x y hx hxy (by linarith [hy.2])
    · rw [abs_sub_comm (R y), abs_sub_comm y, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h_lip y x hy0 hyx (by linarith [hy.1])
  have h_lip_C : LipschitzOnWith (NNReal.mk L hL) (fun v : ℝ ↦ (R v : ℂ)) (Ioi (0 : ℝ)) := by
    simpa only [one_mul, Function.comp_def] using
      Complex.isometry_ofReal.lipschitzWith.comp_lipschitzOnWith (h_lip_R.mono Ioi_subset_Ici_self)
  have hR_le (v : ℝ) (hv : 0 ≤ v) : |R v| ≤ (|R 0| + L) * rexp v := by
    have h_diff : |R v - R 0| ≤ L * v := by
      simpa only [Real.dist_eq, NNReal.coe_mk, sub_zero, abs_of_nonneg hv] using
        h_lip_R.dist_le_mul v hv 0 le_rfl
    have h_abs : |R v| ≤ |R 0| + L * v := by
      calc |R v| = |(R v - R 0) + R 0| := by ring_nf
        _ ≤ |R v - R 0| + |R 0| := abs_add_le _ _
        _ ≤ |R 0| + L * v := by linarith
    have h1 : 1 ≤ rexp v := Real.one_le_exp hv
    have h2 : v ≤ rexp v := (Real.add_one_le_exp v).trans' (by linarith)
    nlinarith [abs_nonneg (R 0)]
  have hLaplace (z : ℂ) (hz : 1 < z.re) :
      TauCeti.HasLaplace (fun v : ℝ ↦ (R v : ℂ)) z (dslope F 1 (1 + z)) := by
    have hz' : 2 < (1 + z).re := by simp; linarith
    have h_eq (v : ℝ) : cexp (-z * v) • (R v : ℂ) = R v * cexp ((1 - (1 + z)) * v) := by
      simp [smul_eq_mul, mul_comm]
    refine TauCeti.HasLaplace.intro ?_ ?_
    · simp_rw [h_eq]
      exact integrableOn_laplace_of_abs_le hR hR_le hz'
    · have hz_ne : 1 + z ≠ 1 := fun h ↦ by
        simp only [add_eq_left.mp h, zero_re] at hz
        linarith
      simp_rw [h_eq]
      rw [← h_transform (1 + z) hz', dslope_of_ne _ hz_ne, slope_def_field]
  filter_upwards [TauCeti.eventually_norm_le_inv_pow_of_hasLaplace_dslope h_lip_C hLaplace hF B]
    with u hu
  simpa only [Complex.norm_real, Real.norm_eq_abs, one_div] using hu

end New
