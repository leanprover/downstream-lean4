module

import TauCeti.Analysis.Analytic.ContinuousMap
import TauCeti.Analysis.Analytic.DilationEquation.Linear
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.WeaklyHolomorphic
import TauCeti.Analysis.Matrix.HuaIntegral.Basic
import TauCeti.MeasureTheory.Integral.Bochner.PointwiseOperator
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import TauCeti.Analysis.MvPolynomial.Jacobian
public import Lib.Speed

/-!
# Strong operator integrals, analyticity of parameter integrals, and Hua's integral bound

In the strong integral, operator-valued functions are integrated vector by vector, so no
measurability in the operator norm is needed. In the results on analytic families, E is a
finite-dimensional complex normed space, K a compact space and f : E → K → ℂ a family of
functions on K with parameter in E. The file also contains the Schwarz lemma in normed spaces,
holomorphy of dominated parameter integrals, a uniqueness result for analytic functions along
submersions, and Hua's bound for negative powers of determinants.

## Main definitions and results

* `New.strongIntegral`: the operator `x ↦ ∫ y, F y x ∂μ`, when this map is a bounded operator.
* `New.DiscreteSeries.IsAnalyticFamily`: the map x ↦ f(x, ·) into the Banach space C(K, ℂ) is
  analytic at a point.
* `New.DiscreteSeries.IsAnalyticFamily.analyticAt_integral`: then x ↦ ∫ f(x, k) dμ(k) is analytic,
  for a finite Borel measure μ.
* `New.analyticAt_of_eventually_differentiableAt`: a map between finite-dimensional complex spaces
  that is differentiable near p is analytic at p.
* `New.analyticAt_integral`: an integral of holomorphic functions of a parameter in
  a finite-dimensional space, dominated by an integrable function, is holomorphic.
* `New.lintegral_norm_det_add_inv_pow_le`: Hua's bound for the integral of a negative power of
  `|det (G + Yᴴ Y)|`, where `Y = S X + c`, for at least seven columns; a corollary of Tau Ceti's
  `TauCeti.lintegral_norm_det_add_conjTranspose_mul_inv_pow_le`.

## Relation to the literature

Known result: an upper bound for Hua's determinant integral. The integral is bounded only from
above, with an affine change of the rows, instead of being computed exactly. Source: Hua, Harmonic
Analysis of Functions of Several Complex Variables in the Classical Domains, AMS 1963.
-/

@[expose] public section

open MeasureTheory

/-! ## The strong integral of a family of bounded operators -/

section OperatorIntegral

open Function

variable {Y X Z : Type*} [MeasurableSpace Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  (μ : Measure Y) (F : Y → X →L[ℂ] Z)

/-- The strong integral of a family `F` of bounded operators. If some bounded operator agrees
with the map `x ↦ ∫ y, F y x ∂μ`, this is that operator;
`invFun (⇑)` picks a preimage under the coercion from operators to functions. Otherwise it is an
unspecified operator. The first case holds when every `y ↦ F y x` is integrable and the spaces are
complete (`ContinuousLinearMap.exists_apply_eq_integral` and `New.strongIntegral_apply`). -/
noncomputable def New.strongIntegral : X →L[ℂ] Z := invFun (⇑) fun x ↦ ∫ y : Y, F y x ∂μ

lemma New.rep_apply_apply {G : Type*} [Monoid G] (ρ : G →* X →L[ℂ] X) (g h : G) (v : X) :
    ρ g (ρ h v) = ρ (g * h) v := by
  simp

/-- A complex-linear bounded operator `L` may be applied to the derivative of a curve
`f : ℝ → X`: if `f` has derivative `f'` at `t`, then `L ∘ f` has derivative `L f'` at `t`. -/
lemma HasDerivAt.map_clm {f : ℝ → X} {f' : X} {t : ℝ} (hf : HasDerivAt f f' t) (L : X →L[ℂ] Z) :
    HasDerivAt (fun s : ℝ ↦ L (f s)) (L f') t :=
  (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf

/-- For Banach spaces `X`, `Z` and a family `F` of bounded operators such that `y ↦ F y x` is
integrable for every `x`, the strong integral sends `x` to `∫ y, F y x ∂μ`. -/
lemma New.strongIntegral_apply [CompleteSpace X] [CompleteSpace Z]
    (h_int : ∀ x : X, Integrable (fun y : Y ↦ F y x) μ) (x : X) :
    strongIntegral μ F x = ∫ y : Y, F y x ∂μ := by
  obtain ⟨A, hA⟩ := ContinuousLinearMap.exists_apply_eq_integral h_int
  exact congrFun (invFun_eq ⟨A, funext hA⟩) x

end OperatorIntegral

/-!
## Analytic maps into C(K, ℂ) and analyticity of differentiable maps

Point evaluations detect holomorphy on each complex coordinate line. Osgood's lemma then gives
analyticity in all coordinates.
The strong integral `New.strongIntegral` serves here as the functional f ↦ ∫ f dμ on C(K, ℂ)
(`New.strongIntegral_eval`).
-/

namespace New

open Metric ContinuousMap Module Real Finset

variable {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {p : E} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]
  {f : E → K → ℂ}

/-- Let μ be a finite Borel measure on a compact R₁ space K. The strong integral of the evaluation
functionals `evalCLM ℂ k : g ↦ g k` (see `New.strongIntegral`) sends a continuous f : K → ℂ to
∫ f dμ. -/
lemma strongIntegral_eval {mK : MeasurableSpace K} [BorelSpace K] (μ : Measure K)
    [IsFiniteMeasure μ] (f : C(K, ℂ)) :
    strongIntegral μ (evalCLM ℂ) f = ∫ k : K, f k ∂μ :=
  strongIntegral_apply μ (evalCLM ℂ) (fun g ↦ (g.memLp μ ℂ).integrable le_rfl) f

/-- f : E → K → ℂ agrees near a with a map from E to the Banach space C(K, ℂ) that is analytic
at a. -/
def DiscreteSeries.IsAnalyticFamily (f : E → K → ℂ) (a : E) : Prop :=
  ∃ g : E → C(K, ℂ), AnalyticAt ℂ g a ∧ ∀ᶠ x : E in nhds a, g x = f x

/-- Let E be a complex normed space, K a compact space and μ a finite Borel
measure on K. If x ↦ f(x, ·) is analytic at p ∈ E as a map to C(K, ℂ) (`IsAnalyticFamily f p`), then
its integral against μ is an analytic function of x at p. -/
lemma DiscreteSeries.IsAnalyticFamily.analyticAt_integral {mK : MeasurableSpace K} [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] (hf : IsAnalyticFamily f p) :
    AnalyticAt ℂ (fun x : E ↦ ∫ k : K, f x k ∂μ) p := by
  obtain ⟨g, hg, h_eq⟩ := hf
  -- The integral is the continuous functional `strongIntegral μ (evalCLM ℂ)` applied to `g`.
  refine (((strongIntegral μ (evalCLM ℂ)).analyticAt (g p)).comp hg).congr
    (h_eq.mono fun x hx ↦ ?_)
  simp [strongIntegral_eval, hx]

variable [FiniteDimensional ℂ E]

/-- Let `E` be a finite-dimensional complex normed space and `K` a compact space. If for all
`x` near `p` and all `k : K`, `f : E → K → ℂ` is jointly continuous at `(x, k)` and `f (·, k)`
is complex differentiable at `x`, then `x ↦ f x` is analytic at `p` as a map to `C(K, ℂ)`. -/
lemma isAnalyticFamily_of_differentiable
    (hf : ∀ᶠ x : E in nhds p, ∀ k : K,
      ContinuousAt f.uncurry (x, k) ∧ DifferentiableAt ℂ (fun z : E ↦ f z k) x) :
    DiscreteSeries.IsAnalyticFamily f p := by
  obtain ⟨U, hU, hU_open, hp⟩ := _root_.eventually_nhds_iff.1 hf
  let g (x : E) := ContinuousMap.mkD (f x) 0
  have hc : ContinuousOn f.uncurry (U ×ˢ Set.univ) :=
    fun ⟨x, k⟩ hx ↦ (hU x hx.1 k).1.continuousWithinAt
  have hg : ContinuousOn g U := ContinuousMap.continuousOn_mkD_of_uncurry f 0 hc
  have heq (x : E) (hx : x ∈ U) (k : K) : g x k = f x k :=
    ContinuousMap.mkD_apply_of_continuous (hc.comp_continuous (Continuous.prodMk_right x)
      (fun _ ↦ ⟨hx, Set.mem_univ _⟩))
  refine ⟨g, hg.analyticAt_of_lineDifferentiableAt (hU_open.mem_nhds hp) fun y hy v ↦ ?_,
    Filter.eventually_of_mem (hU_open.mem_nhds hp) fun x hx ↦ funext (heq x hx)⟩
  let line (z : ℂ) := y + z • v
  have hline : Differentiable ℂ line := by fun_prop
  have hopen : IsOpen (line ⁻¹' U) := hU_open.preimage hline.continuous
  refine (TauCeti.differentiableOn_of_continuousOn_of_forall_comp (evalCLM ℂ)
    (fun _ hh ↦ ContinuousMap.ext hh) (hg.comp hline.continuous.continuousOn
      (Set.mapsTo_preimage _ _)) (fun k ↦ ?_) hopen).differentiableAt
    (hopen.mem_nhds (show y + (0 : ℂ) • v ∈ U by rw [zero_smul, add_zero]; exact hy))
  exact DifferentiableOn.congr
    (fun z hz ↦ ((hU (line z) hz k).2.comp z (hline z)).differentiableWithinAt)
    (fun z hz ↦ heq (line z) hz k)

/-- Let E be a finite-dimensional complex normed space and F a complex normed space. If ι : K → F is
continuous, K is compact, and Θ is analytic at (p, ι k) for every k, then x ↦ Θ(x, ι ·) is
analytic at p ∈ E as a map to C(K, ℂ), that is, an `IsAnalyticFamily` at p. -/
lemma DiscreteSeries.IsAnalyticFamily.of_analyticAt {ι : K → F} (hι : Continuous ι)
    (Θ : E × F → ℂ) (hΘ : ∀ k : K, AnalyticAt ℂ Θ (p, ι k)) :
    IsAnalyticFamily (fun (x : E) (k : K) ↦ Θ (x, ι k)) p := by
  obtain ⟨q, r, h_series, h_point⟩ := TauCeti.exists_hasFPowerSeriesOnBall_compact hι hΘ
  refine ⟨_, h_series.analyticAt, ?_⟩
  filter_upwards [eball_mem_nhds p h_series.r_pos] with x hx
  -- Evaluating the continuous-map series and the scalar series at the same point gives equal sums.
  funext k
  exact ((evalCLM ℂ k).comp_hasFPowerSeriesOnBall h_series).unique (h_point k) hx

/-- Let E and F be finite-dimensional complex normed spaces. A map f : E → F that is complex
differentiable at every point near p is analytic at p. -/
lemma analyticAt_of_eventually_differentiableAt [FiniteDimensional ℂ F] {f : E → F}
    (hf : ∀ᶠ z : E in nhds p, DifferentiableAt ℂ f z) :
    AnalyticAt ℂ f p :=
  have := FiniteDimensional.completeSpace ℂ F
  TauCeti.analyticAt_iff_eventually_differentiableAt_of_finiteDimensional.2 hf

/-- A complex polynomial P in finitely many variables is differentiable at every x, with
derivative v ↦ ∑ᵢ (∂P/∂Xᵢ)(x)·vᵢ, given by the formal partial derivatives. -/
@[fun_prop]
lemma hasFDerivAt_mvPolynomial_eval {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℂ) (x : ι → ℂ) :
    HasFDerivAt (𝕜 := ℂ) (P.eval ·) (∑ i : ι, (P.pderiv i).eval x • .proj i) x :=
  P.hasFDerivAt_eval x

end New

/-! ## The Schwarz lemma, holomorphic parameter integrals, Mellin integrals -/

section HolomorphicIntegral

open Complex Metric Module Set

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [MeasurableSpace X] {μ : Measure X}

/-- A map differentiable at zero agrees with its derivative if it commutes with scaling
by a scalar of norm greater than one. -/
lemma New.eq_fderiv_of_smul {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (P : V → W) (hP : DifferentiableAt 𝕜 P 0) {a : 𝕜} (ha : 1 < ‖a‖)
    (h_scale : ∀ x, P (a • x) = a • P x) (w : V) : P w = fderiv 𝕜 P 0 w :=
  congrFun (hP.eq_fderiv_of_comp_smul_eq_smul ha h_scale) w

/-- Schwarz lemma, at the centre of a ball: if a map f between complex normed spaces is complex
differentiable and of norm at most B on the open ball of radius r about c, then
‖f(z) − f(c)‖ ≤ (2B/r)·‖z − c‖ for z in that ball. -/
lemma New.norm_sub_le_of_holomorphic_bdd {f : E → F} {c : E} {r B : ℝ}
    (hf_diff : DifferentiableOn ℂ f (ball c r)) (hf_bound : ∀ w ∈ ball c r, ‖f w‖ ≤ B) {z : E}
    (hz : z ∈ ball c r) :
    ‖f z - f c‖ ≤ 2 * B / r * ‖z - c‖ := by
  have hc : c ∈ ball c r := mem_ball_self (pos_of_mem_ball hz)
  have h_maps : MapsTo f (ball c r) (closedBall (f c) (2 * B)) := fun w hw ↦
    mem_closedBall_iff_norm.2
      ((norm_sub_le_of_le (hf_bound w hw) (hf_bound c hc)).trans_eq (two_mul B).symm)
  simpa [dist_eq_norm] using dist_le_div_mul_dist_of_mapsTo_ball hf_diff h_maps hz

/-- Holomorphy of a parameter integral over a finite-dimensional parameter space `E`.
Suppose each `f w : X → F` is a.e. strongly measurable for `μ`. If for all `w` near `z` and all
`x`, the map `f · x` is complex differentiable at `w` and satisfies `‖f w x‖ ≤ g x` for an
integrable `g`, then `w ↦ ∫ f w x dμ` is analytic at `z`. -/
lemma New.analyticAt_integral {f : E → X → F} {z : E} {g : X → ℝ}
    [FiniteDimensional ℂ E] (hg : Integrable g μ) (hf : ∀ w : E, AEStronglyMeasurable (f w) μ)
    (h_dom : ∀ᶠ w : E in nhds z, ∀ x : X, DifferentiableAt ℂ (f · x) w ∧ ‖f w x‖ ≤ g x) :
    AnalyticAt ℂ (fun u : E ↦ ∫ x : X, f u x ∂μ) z := by
  obtain ⟨U, hU, h_open, hz⟩ := _root_.eventually_nhds_iff.1 h_dom
  have h_analytic : AnalyticOnNhd ℂ (fun w : E ↦ ∫ x : X, f w x ∂μ) U :=
    TauCeti.analyticOnNhd_integral_of_dominated h_open (fun w _ ↦ hf w)
      (fun _ hw ↦ ⟨U, h_open.mem_nhds hw, g, hg,
        ae_of_all μ fun x v hv ↦ (hU v hv x).2⟩)
      (ae_of_all μ fun x w hw ↦ (hU w hw x).1.differentiableWithinAt)
  exact h_analytic z hz

/-- A Mellin integral that converges at two points converges between them. Let N > 0 be a
measurable function on X and T a complex-valued function on X. If the norm of T·N^s has finite
integral and T·N^t is integrable for μ, then T·N^z is integrable for real z in [s, t], and
z ↦ ∫ T·N^z dμ is real-analytic on (s, t). -/
lemma New.analyticOnNhd_integral_mul_rpow {T : X → ℂ} {N : X → ℝ} {s t : ℝ}
    (hN_pos : ∀ a : X, 0 < N a) (hN : Measurable N)
    (hs : HasFiniteIntegral (fun a : X ↦ T a * (N a ^ s : ℝ)) μ)
    (ht : Integrable (fun a : X ↦ T a * (N a ^ t : ℝ)) μ) :
    (∀ z ∈ Icc s t, Integrable (fun a : X ↦ T a * (N a ^ z : ℝ)) μ) ∧
      AnalyticOnNhd ℝ (fun z : ℝ ↦ ∫ a : X, T a * (N a ^ z : ℝ) ∂μ) (Ioo s t) := by
  -- For complex `z` the integrand is entire in `z`; in the strip `s ≤ re z ≤ t` it is dominated
  -- by the sum of the norms of the two integrands at the ends.
  simp_rw [ofReal_cpow (hN_pos _).le] at hs ht ⊢
  have h_ne (a : X) : (N a : ℂ) ≠ 0 := ofReal_ne_zero.2 (hN_pos a).ne'
  have h_factor (z : ℂ) (a : X) : T a * N a ^ (t : ℂ) * N a ^ (z - t) = T a * N a ^ z := by
    rw [mul_assoc, ← cpow_add _ _ (h_ne a), add_sub_cancel]
  have h_meas (z : ℂ) : AEStronglyMeasurable (fun a ↦ T a * N a ^ z) μ :=
    (ht.aestronglyMeasurable.fun_mul
      (hN.complex_ofReal.pow_const (z - t)).aestronglyMeasurable).congr (.of_forall (h_factor z))
  have hs_int : Integrable (fun a ↦ T a * N a ^ (s : ℂ)) μ := ⟨h_meas s, hs⟩
  let bound (a : X) : ℝ := ‖T a * N a ^ (s : ℂ)‖ + ‖T a * N a ^ (t : ℂ)‖
  have h_bound : Integrable bound μ := hs_int.norm.add ht.norm
  have h_strip (z : ℂ) (hz : z.re ∈ Icc s t) (a : X) :
      DifferentiableAt ℂ (fun w ↦ T a * N a ^ w) z ∧ ‖T a * N a ^ z‖ ≤ bound a := by
    have ha : 0 < N a := hN_pos a
    refine ⟨by fun_prop (disch := simp [h_ne]), ?_⟩
    simpa only [bound, norm_mul, norm_cpow_eq_rpow_re_of_pos ha, ofReal_re, ← mul_add] using
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_add_rpow_of_mem_Icc ha hz) (norm_nonneg (T a))
  have h_dom (z : ℝ) (hz : z ∈ Icc s t) : ∀ᵐ a ∂μ, ‖T a * N a ^ (z : ℂ)‖ ≤ bound a :=
    ae_of_all μ fun a ↦ (h_strip z hz a).2
  refine ⟨fun z hz ↦ h_bound.mono' (h_meas z) (h_dom z hz), fun z hz ↦ ?_⟩
  -- Use holomorphy of dominated integrals, then restrict to the real line.
  have h_near : ∀ᶠ w in nhds (z : ℂ), w.re ∈ Icc s t := continuous_re.tendsto z (by simpa)
  exact (analyticAt_integral h_bound h_meas (h_near.mono h_strip)).restrictScalars.comp
    (ofRealCLM.analyticAt z)

end HolomorphicIntegral

/-!
## Submodules as complex normed spaces

A submodule of a complex normed space is a normed space over ℂ, for the seminormed group structure
that comes from its normed group structure.
-/

noncomputable instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Submodule ℂ E) :
    @NormedSpace ℂ V _ NormedAddCommGroup.toSeminormedAddCommGroup := V.normedSpace

/-! ## Analytic functions vanishing on the image of a submersion -/

/-- Let E, F be complex Banach spaces, G entire on F, and f : E → F strictly differentiable at a
with surjective derivative. If G ∘ f vanishes near a, then G = 0. -/
lemma New.eq_zero_of_submersion {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {G : F → ℂ}
    {f : E → F} {f' : E →L[ℂ] F} {a : E} (hG : AnalyticOnNhd ℂ G Set.univ)
    (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (h_vanish : ∀ᶠ x : E in nhds a, G (f x) = 0) (y : F) : G y = 0 := by
  -- The map `f` sends neighbourhoods of `a` onto neighbourhoods of `f a`.
  have h_near : ∀ᶠ z in nhds (f a), G z = 0 := by
    rwa [← hf.map_nhds_eq_of_surj hf', Filter.eventually_map]
  exact congrFun (hG.eq_of_eventuallyEq analyticOnNhd_const h_near) y

/-!
## Hua's integral bound

The integrals are lower Lebesgue integrals with values in `[0, ∞]`.
-/

section HuaIntegral

open ComplexOrder Fintype Matrix

/-- For fixed matrices `S`, `c`, `G` the map `A ↦ det (G + (S A + c)ᴴ (S A + c))` is measurable. -/
lemma New.measurable_det_add_conjTranspose_mul {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (S : Matrix ι ι ℂ) (c : Matrix ι κ ℂ) (G : Matrix κ κ ℂ) :
    Measurable fun A : ι → κ → ℂ ↦ (G + (S * of A + c)ᴴ * (S * of A + c)).det :=
  Continuous.measurable (by fun_prop)

/-- Hua's bound over matrices. Let `v = S A + c` with `S` invertible, where the rows of `A`
run through `ℂ ^ κ` and `#κ ≥ 7`, and let `G` be positive definite. The integral of
`C |det (G + vᴴ v)| ^ (-(#κ + #ι))` is at most `C |det S| ^ (-2 #κ) |det G| ^ (-#κ)`. -/
lemma New.lintegral_norm_det_add_inv_pow_le {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {S : Matrix ι ι ℂ} (hS : S.det ≠ 0) (c : Matrix ι κ ℂ) {G : Matrix κ κ ℂ}
    (hG : G.PosDef) {C : ℝ} (hκ : 7 ≤ card κ) :
    ∫⁻ A : ι → κ → ℂ,
        ENNReal.ofReal (C * ‖(G + (S * of A + c)ᴴ * (S * of A + c)).det‖⁻¹ ^ (card κ + card ι)) ≤
      ENNReal.ofReal (C * (‖S.det‖⁻¹ ^ (2 * card κ) * ‖G.det‖⁻¹ ^ card κ)) := by
  have ofReal_mul_factor (x : ℝ) (hx : 0 ≤ x) :
      ENNReal.ofReal (C * x) = ENNReal.ofReal C * ENNReal.ofReal x := by
    rw [mul_comm C, ENNReal.ofReal_mul hx, mul_comm]
  simp (disch := positivity) only [ofReal_mul_factor]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact hG.lintegral_norm_det_add_conjTranspose_mul_inv_pow_le_of_seven_le_card hS c hκ

end HuaIntegral
