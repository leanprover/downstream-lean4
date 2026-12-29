module

public import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.MeasureTheory.Function.Lp.LeftTranslation
public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Basic
import TauCeti.MeasureTheory.Integral.MeanInequalities
public import TauCeti.MeasureTheory.Integral.Prod.Basic
public import Lib.Speed

/-!
# Fubini and convolution lemmas; idempotent kernels

General lemmas of measure and integration, and the notion of an idempotent kernel on a group.

* `New.IsBoundedMeasurable`: a strongly measurable function whose norm is bounded by a constant.
* `MeasureTheory.MeasurePreserving.fubini`: integrability on a product together with Tau Ceti's
  Fubini identity `MeasureTheory.MeasurePreserving.integral_integral_comp`.
* `New.integral_skew_product`: integrability and Fubini's theorem after a substitution that
  preserves the measure on the space where it acts.
* `New.integral_smul_integral_swap`, `New.integral_smul_integral_eq_integral_conv_smul`: the
  integral `∫ x, k x • ∫ g, α g • F (j x * g)`, for `g` in a group, in the opposite order and as a
  pairing with a convolution; `New.integral_conv` is the conjunction of the two.
* `MeasureTheory.Integrable.tendsto_integral_norm_mul_left_sub`: left translations converge to the
  original integrable function in `L¹` as the translation tends to the identity.
* `New.IsIdempotentKernel`: a continuous integrable function `e` on a group with
  `e g⁻¹ = conj (e g)`, `e 1 ≠ 0` and `∫ e z * e ((z * x)⁻¹ * y) dz = e x⁻¹ / e 1 * e y`; in
  particular `e * e = e` (`New.IsIdempotentKernel.convolution_self`).

## Relation to the literature

The results of this file are standard. The lemmas on iterated integrals and on convolution on a
group are forms of Fubini's theorem. `New.sq_lintegral_le` specializes Tau Ceti's Cauchy–Schwarz
inequality for lower integrals to a pointwise bound.
-/

@[expose] public section

open MeasureTheory ENNReal ComplexConjugate

namespace New

variable {Z W X : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  {μ : Measure Z} {ν : Measure W} [NormedAddCommGroup X] {F : Z → X}

/-- The function `F : Z → X` is strongly measurable, and its norm is bounded by one constant on all
of `Z`. -/
structure IsBoundedMeasurable (F : Z → X) where
  /-- `F` is strongly measurable. -/
  stronglyMeasurable : StronglyMeasurable F
  /-- The norm of `F` is bounded by a constant. -/
  bounded : ∃ C : ℝ, ∀ y : Z, ‖F y‖ ≤ C

attribute [fun_prop] IsBoundedMeasurable.stronglyMeasurable

/-- A continuous function with bounded norm is bounded and strongly measurable when open sets are
measurable and either the domain or the codomain is second countable. -/
lemma IsBoundedMeasurable.of_continuous [TopologicalSpace Z] [OpensMeasurableSpace Z]
    [SecondCountableTopologyEither Z X]
    (h_bound : ∃ C : ℝ, ∀ y : Z, ‖F y‖ ≤ C) (h_cont : Continuous F := by fun_prop) :
    IsBoundedMeasurable F := ⟨h_cont.stronglyMeasurable, h_bound⟩

namespace IsBoundedMeasurable

variable (hF : IsBoundedMeasurable F)
include hF

/-- The composition of a bounded strongly measurable function with a measurable map is bounded and
strongly measurable. -/
lemma comp {j : W → Z} (hj : Measurable j) :
    IsBoundedMeasurable fun w : W ↦ F (j w) where
  stronglyMeasurable := hF.stronglyMeasurable.comp_measurable hj
  bounded := hF.bounded.imp fun _C hC w ↦ hC (j w)

/-- A bounded strongly measurable function lies in `L^∞` for every measure. -/
lemma memLp_top : MemLp F ∞ μ :=
  let ⟨C, hC⟩ := hF.bounded
  memLp_top_of_bound hF.stronglyMeasurable.aestronglyMeasurable C (.of_forall hC)

end IsBoundedMeasurable

/-- A bounded measurable function that is integrable for `ν` is square integrable for `ν`. -/
theorem IsBoundedMeasurable.memLp_two {G E : Type*} [MeasurableSpace G] [NormedAddCommGroup E]
    {ν : Measure G} {f : G → E} (hf : IsBoundedMeasurable f)
    (h_int : Integrable f ν) : MemLp f 2 ν :=
  (memLp_two_iff_integrable_sq_norm h_int.1).2
    ((h_int.norm.mul_of_top_left hf.memLp_top.norm).congr (.of_forall fun _ ↦ (sq _).symm))

/-- If `F` is strongly measurable and bounded, `c` is `ν`-integrable and `j` is measurable, then
`a ↦ c a * F (j a)` is `ν`-integrable. -/
lemma IsBoundedMeasurable.integrable_mul_comp {𝕜 : Type*} [NormedRing 𝕜]
    {F : Z → 𝕜} (hF : IsBoundedMeasurable F) {c : W → 𝕜}
    (hc : Integrable c ν) (j : W → Z) (hj : Measurable j := by fun_prop) :
    Integrable (fun a : W ↦ c a * F (j a)) ν :=
  hc.mul_of_top_left (hF.comp hj).memLp_top

/-- Cauchy–Schwarz inequality for lower integrals of functions with values in `[0, ∞]`: if `f`,
`g` are almost everywhere measurable and `h² ≤ f g` pointwise, then `(∫ h)² ≤ ∫ f * ∫ g`. -/
lemma sq_lintegral_le {f g h : Z → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (h_sq : ∀ x : Z, h x ^ 2 ≤ f x * g x) :
    lintegral μ h ^ 2 ≤ lintegral μ f * lintegral μ g :=
  MeasureTheory.sq_lintegral_le hf hg (.of_forall h_sq)

variable [SFinite μ] [SFinite ν]

/-- Fubini's theorem along a map `T` carrying `ν × μ` (both s-finite) to `ρ`: for a `ρ`-integrable
`f`, the function `f ∘ T` is integrable and `∫∫ f (T (k, g)) dμ(g) dν(k) = ∫ f dρ`. -/
lemma _root_.MeasureTheory.MeasurePreserving.fubini {Y : Type*} [MeasurableSpace Y]
    [NormedSpace ℝ X] {ρ : Measure Y} {T : W × Z → Y} {f : Y → X}
    (hT : MeasurePreserving T (ν.prod μ) ρ) (hf : Integrable f ρ) :
    Integrable (f ∘ T) (ν.prod μ) ∧
    ∫ k : W, ∫ g : Z, f (T (k, g)) ∂μ ∂ν = integral ρ f :=
  ⟨hT.integrable_comp_of_integrable hf, hT.integral_integral_comp hf⟩

/-- Let `μ`, `ν` be s-finite, `T` jointly measurable with each `T k` preserving `μ`, and `f`
integrable for `ν × μ`. Then `g ↦ ∫ f (k, T k g) dν(k)` is `μ`-integrable, and its integral is
`∫∫ f (k, g) dμ(g) dν(k)`. -/
lemma integral_skew_product [NormedSpace ℝ X] {T : W → Z → Z} (hT_map : ∀ k : W, μ.map (T k) = μ)
    {f : W × Z → X} (hf : Integrable f (ν.prod μ)) (hT : Measurable T.uncurry := by fun_prop) :
    Integrable (fun g : Z ↦ ∫ k : W, f (k, T k g) ∂ν) μ ∧
    ∫ g : Z, ∫ k : W, f (k, T k g) ∂ν ∂μ = ∫ k : W, ∫ g : Z, f (k, g) ∂μ ∂ν :=
  ⟨MeasureTheory.integrable_integral_skew_product (.id ν) (.of_forall hT_map) hf hT,
    MeasureTheory.integral_integral_skew_product (.id ν) (.of_forall hT_map) hf hT⟩

/-- Let `μ`, `ν` be s-finite, `T` jointly measurable with each `T k` preserving `μ`, and `f`
integrable for `ν × μ`. Then `∫∫ f (k, T k g) dν(k) dμ(g) = ∫∫ f (k, g) dμ(g) dν(k)`. -/
lemma integral_integral_skew_product [NormedSpace ℝ X] {T : W → Z → Z}
    (hT_map : ∀ k : W, μ.map (T k) = μ) {f : W × Z → X} (hf : Integrable f (ν.prod μ))
    (hT : Measurable T.uncurry := by fun_prop) :
    ∫ g : Z, ∫ k : W, f (k, T k g) ∂ν ∂μ = ∫ k : W, ∫ g : Z, f (k, g) ∂μ ∂ν :=
  (integral_skew_product hT_map hf hT).2

omit [SFinite μ] [SFinite ν] in
/-- For integrable `k` and `α`, strongly measurable bounded `F` and measurable `j : W → Z` into a
type with measurable multiplication, the function `(x, g) ↦ (k x * α g) • F (j x * g)` is
integrable on the product. -/
lemma integrable_mul_smul_comp_mul {𝕜 : Type*} [NormedRing 𝕜] [Mul Z] [MeasurableMul₂ Z]
    [Module 𝕜 X] [IsBoundedSMul 𝕜 X] (j : W → Z)
    {k : W → 𝕜} {α : Z → 𝕜} (hk : Integrable k ν) (hα : Integrable α μ)
    (hF : IsBoundedMeasurable F) (hj : Measurable j := by fun_prop) :
    Integrable (fun z : W × Z ↦ (k z.1 * α z.2) • F (j z.1 * z.2)) (ν.prod μ) :=
  have h_meas : Measurable fun z : W × Z ↦ j z.1 * z.2 := by fun_prop
  (hk.mul_prod hα).smul_of_top_left (hF.comp h_meas).memLp_top

/-- For integrable `k` and `α`, strongly measurable bounded `F` and measurable `j : W → Z` into a
type with measurable multiplication, the iterated integral of `k x • α g • F (j x * g)` does not
depend on the order of integration. The scalar field can be `ℝ` or `ℂ`. -/
lemma integral_smul_integral_swap {𝕜 : Type*} [RCLike 𝕜] [Mul Z] [MeasurableMul₂ Z]
    [NormedSpace ℝ X] [NormedSpace 𝕜 X]
    (j : W → Z) {k : W → 𝕜} {α : Z → 𝕜} (hk : Integrable k ν)
    (hα : Integrable α μ) (hF : IsBoundedMeasurable F) (hj : Measurable j := by fun_prop) :
    ∫ x : W, k x • ∫ g : Z, α g • F (j x * g) ∂μ ∂ν =
      ∫ g : Z, α g • ∫ x : W, k x • F (j x * g) ∂ν ∂μ := by
  have h_swap : ∫ x : W, ∫ g : Z, (k x * α g) • F (j x * g) ∂μ ∂ν =
      ∫ g : Z, ∫ x : W, (k x * α g) • F (j x * g) ∂ν ∂μ :=
    integral_integral_swap (integrable_mul_smul_comp_mul j hk hα hF hj)
  -- Move the scalar factors under the inner integrals.
  simpa [← integral_smul, smul_smul, mul_comm] using h_swap

/-- Let `μ` be left invariant on the group `Z`, `j : W → Z` measurable, `k` and `α` integrable and
`F` strongly measurable and bounded. Then `∫ k(x) ∫ α(g) F(j(x) g) dμ(g) dν(x)` equals
`∫ β(g) F(g) dμ(g)`, where `β(g) = ∫ k(x) α(j(x)⁻¹ g) dν(x)` is the convolution of `k`, carried
along `j`, and `α`. -/
lemma integral_smul_integral_eq_integral_conv_smul {𝕜 : Type*} [RCLike 𝕜] [Group Z]
    [MeasurableMul₂ Z] [MeasurableInv Z] [μ.IsMulLeftInvariant] [NormedSpace ℝ X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (j : W → Z)
    {k : W → 𝕜} {α : Z → 𝕜} (hk : Integrable k ν) (hα : Integrable α μ)
    (hF : IsBoundedMeasurable F) (hj : Measurable j := by fun_prop) :
    ∫ x : W, k x • ∫ g : Z, α g • F (j x * g) ∂μ ∂ν =
      ∫ g : Z, (∫ x : W, k x * α ((j x)⁻¹ * g) ∂ν) • F g ∂μ := by
  -- Fubini's theorem after the substitution `g ↦ (j x)⁻¹ * g`, which preserves `μ`.
  have h_skew :
      ∫ g : Z, ∫ x : W, (k x * α ((j x)⁻¹ * g)) • F (j x * ((j x)⁻¹ * g)) ∂ν ∂μ =
        ∫ x : W, ∫ g : Z, (k x * α g) • F (j x * g) ∂μ ∂ν :=
    integral_integral_skew_product (fun x : W ↦ map_mul_left_eq_self μ (j x)⁻¹)
      (integrable_mul_smul_comp_mul j hk hα hF hj)
  simpa [← integral_smul, ← integral_smul_const, smul_smul] using h_skew.symm

/-- For left invariant `μ`, the double integral `∫ k(x) ∫ α(g) F(j(x) g) dμ(g) dν(x)` equals both
the integral in the opposite order and the integral of `F` against the convolution of `k`, carried
along `j`, and `α`. -/
lemma integral_conv {𝕜 : Type*} [RCLike 𝕜] [Group Z] [MeasurableMul₂ Z] [MeasurableInv Z]
    [μ.IsMulLeftInvariant] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (j : W → Z) {k : W → 𝕜} {α : Z → 𝕜} (hk : Integrable k ν)
    (hα : Integrable α μ) (hF : IsBoundedMeasurable F) (hj : Measurable j := by fun_prop) :
    ∫ x : W, k x • ∫ g : Z, α g • F (j x * g) ∂μ ∂ν =
      ∫ g : Z, α g • ∫ x : W, k x • F (j x * g) ∂ν ∂μ ∧
    ∫ x : W, k x • ∫ g : Z, α g • F (j x * g) ∂μ ∂ν =
      ∫ g : Z, (∫ x : W, k x * α ((j x)⁻¹ * g) ∂ν) • F g ∂μ :=
  ⟨integral_smul_integral_swap j hk hα hF hj,
    integral_smul_integral_eq_integral_conv_smul j hk hα hF hj⟩

open scoped Topology in
/-- Left translates of an integrable function converge in L¹ as the translating element tends to
the identity. -/
lemma _root_.MeasureTheory.Integrable.tendsto_integral_norm_mul_left_sub
    {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] [NormedAddCommGroup V] {μ : Measure G}
    [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    {f : G → V} (hf : Integrable f μ) :
    Filter.Tendsto (fun u : G ↦ ∫ x : G, ‖f (u⁻¹ * x) - f x‖ ∂μ) (𝓝 1) (𝓝 0) := by
  exact hf.tendsto_integral_norm_comp_inv_mul_sub

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasureSpace G] {e : G → ℂ}

/-- The function `e` is a continuous integrable idempotent kernel on the group `G`: `e g⁻¹` is the
conjugate of `e g`, `e 1 ≠ 0`, and `∫ e z * e (x⁻¹ z⁻¹ y) dz = e x⁻¹ * e y / e 1`, the integral
being against `volume` on `G`. -/
abbrev IsIdempotentKernel (e : G → ℂ) := TauCeti.IsIdempotentKernel e volume

/-- Compressing the point mass at `x` by the idempotent kernel rescales the kernel. -/
lemma IsIdempotentKernel.convolution_eq (he : IsIdempotentKernel e) (x y : G) :
    ∫ z : G, e z * e ((z * x)⁻¹ * y) = e x⁻¹ / e 1 * e y :=
  he.integral_mul_mul_inv_mul x y

/-- Let `e : G → ℂ` be an idempotent kernel on the group `G` (`IsIdempotentKernel`): it is
continuous and integrable for `volume`, `e g⁻¹` is the conjugate of `e g`, `e 1 ≠ 0`, and
`∫ e z * e ((z * x)⁻¹ * y) dz = e x⁻¹ * e y / e 1` for all `x`, `y`. Then for every `y`,
`∫ e z * e (z⁻¹ * y) dz = e y`, that is `e * e = e`; this is the defining identity at `x = 1`. -/
lemma IsIdempotentKernel.convolution_self (h : IsIdempotentKernel e) (y : G) :
    ∫ z : G, e z * e (z⁻¹ * y) = e y :=
  h.integral_mul_inv_mul y

end New
