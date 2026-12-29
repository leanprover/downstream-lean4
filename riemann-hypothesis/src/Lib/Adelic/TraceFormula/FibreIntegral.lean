module

import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
public import TauCeti.RepresentationTheory.Smooth.SliceDescent
import TauCeti.Topology.Algebra.Support
public import Lib.Adelic.TraceFormula.TestFunction

/-!
# Integration over the fibres of a conjugation map

A group `Γ` acts on a group `G` by conjugation through `j : Γ → G`. Let `X` be a slice of a closed
set `C ⊆ G` (`TauCeti.IsSlice`). The map `(g, y) ↦ g y g⁻¹` from `Γ × X` onto `C` is open in the
sense of `TauCeti.IsSlice.eventually_exists_conj`, and its fibres are the orbits of a closed
subgroup `H` of `Γ`.
The file proves two steps of the descent of invariant distributions from `C` to `X`.

* Step 1, images. Integration over the fibres takes a test function `Ψ` on `Γ × G` to a test
  function on `C`. A test function on `G` that extends it is an image of `Ψ` (`IsImage`), and one
  exists (`TauCeti.IsSlice.exists_isImage`).
* Step 2, Haar measure. An invariant distribution on `C` kills the image of `Ψ` as soon as the
  integrals of `Ψ (·, y)` over `Γ` vanish for all `y ∈ X`
  (`IsInvariantDistribution.eq_zero_of_isImage`).

Functions on `Γ × X` and on `C` are handled as restrictions of test functions on `Γ × G` and on `G`.

Notions from other files:
* `TestFunction G`: the locally constant functions of compact support from `G` to `ℂ`.
* `TestFunction.translate (a, b) f`: the test function `x ↦ f (a⁻¹ * x * b)`.
* `compactMean ρ L x`: the mean of the orbit of the vector `x` under a compact subgroup `L`.

## Relation to the literature

Known result: descent of invariant distributions to a slice, after Harish-Chandra.
-/

@[expose] public section

open Set Topology Filter MeasureTheory Pointwise

namespace New
/-! ### Conjugation of test functions -/

variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group Γ] [TopologicalSpace Γ]

/-- The action of `Γ` on the test functions on `G` by conjugation through `j : Γ → G`. -/
def TestFunction.conjugate (j : Γ →ₜ* G) : Representation ℂ Γ (TestFunction G) :=
  TestFunction.translate.comp (j.toMonoidHom.prod j.toMonoidHom)

/-- The conjugate of the test function `f` by `g ∈ Γ` through `j : Γ → G` takes the value
`f ((j g)⁻¹ * x * j g)` at `x`. -/
lemma TestFunction.conjugate_apply (j : Γ →ₜ* G) (g : Γ) (f : TestFunction G) (x : G) :
    (conjugate j g f).val x = f.val ((j g)⁻¹ * x * j g) := rfl

/-- The action of `Γ` on the test functions on `G` by conjugation through `j` is smooth: every test
function is fixed by the elements of a neighbourhood of `1`. -/
instance TestFunction.isSmoothRep_conjugate (j : Γ →ₜ* G) :
    IsSmoothRep (conjugate j) where
  eventually_fixed f :=
    ((j.continuous.prodMk j.continuous).tendsto' 1 1 (Prod.ext (map_one j) (map_one j))).eventually
      (IsSmoothRep.eventually_fixed (ρ := TestFunction.translate) f)

/-! ### Test functions on products and on closed subsets -/

section Space

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- The value of a test function at a point, as a linear form. -/
def TestFunction.eval (x : Y) : TestFunction Y →ₗ[ℂ] ℂ :=
  (LinearMap.proj x).comp (TestFunction Y).subtype

/-- `TestFunction.eval x f` is the value `f.val x`. -/
lemma TestFunction.eval_apply (x : Y) (f : TestFunction Y) : eval x f = f.val x := rfl

/-- A test function is locally constant. -/
lemma TestFunction.isLocallyConstant (f : TestFunction Y) : IsLocallyConstant f.val :=
  f.property.1

/-- A test function has compact support. -/
lemma TestFunction.hasCompactSupport (f : TestFunction Y) : HasCompactSupport f.val :=
  f.property.2.1

/-- A test function is integrable for every measure that is finite on compact sets. -/
lemma TestFunction.integrable [MeasurableSpace Y] [OpensMeasurableSpace Y] (f : TestFunction Y)
    (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] : Integrable f.val μ :=
  (isLocallyConstant f).continuous.integrable_of_hasCompactSupport (hasCompactSupport f)

/-- For a test function `Ψ` on `Y × Z`, the function `y ↦ Ψ (y, z)` is integrable for every measure
that is finite on compact sets. -/
lemma TestFunction.integrable_prodMk_left [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (Ψ : TestFunction (Y × Z)) (μ : Measure Y) [IsFiniteMeasureOnCompacts μ] (z : Z) :
    Integrable (fun y : Y ↦ Ψ.val (y, z)) μ :=
  TestFunction.integrable ⟨fun y : Y ↦ Ψ.val (y, z),
    (isLocallyConstant Ψ).comp_continuous (.prodMk_left z),
    HasCompactSupport.comp_prodMk_left (hasCompactSupport Ψ) z, subset_univ _⟩ μ

/-- Convert a `TestFunction` to Tau Ceti's `LocallyConstant.compactlySupported`. -/
private def TestFunction.toCompactlySupported (f : TestFunction Y) :
    LocallyConstant.compactlySupported ℂ Y ℂ :=
  ⟨⟨f.val, isLocallyConstant f⟩, LocallyConstant.mem_compactlySupported.2 (hasCompactSupport f)⟩

/-- Convert Tau Ceti's `LocallyConstant.compactlySupported` to a `TestFunction`. -/
private def TestFunction.ofCompactlySupported :
    LocallyConstant.compactlySupported ℂ Y ℂ →ₗ[ℂ] TestFunction Y where
  toFun f := ⟨f.val, f.val.isLocallyConstant, LocallyConstant.mem_compactlySupported.1 f.property,
    subset_univ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Space

/-! ### Invariant distributions -/
open New.TestFunction

/-- `I` is an invariant distribution on `C`: a linear form on the test functions on `G` that is
invariant under conjugation by `Γ` and depends only on the restriction to `C`. -/
structure IsInvariantDistribution (j : Γ →ₜ* G) (C : Set G) (I : TestFunction G →ₗ[ℂ] ℂ) :
    Prop where
  /-- `I` is invariant under conjugation by `Γ`. -/
  map_conjugate : ∀ (g : Γ) (f : TestFunction G), I (conjugate j g f) = I f
  /-- `I` kills the test functions that vanish on `C`. -/
  eq_zero : ∀ f : TestFunction G, (∀ y ∈ C, f.val y = 0) → I f = 0

section Mean

variable {j : Γ →ₜ* G} {C : Set G} {I : TestFunction G →ₗ[ℂ] ℂ}
  {K L : Subgroup Γ} [CompactSpace K] [CompactSpace L]

/-- An invariant distribution `I` on `C`, for conjugation by `Γ` through `j`, takes the same value
at a test function and at the mean of its conjugates over a compact subgroup `L` of `Γ`. -/
lemma IsInvariantDistribution.map_compactMean [IsTopologicalGroup Γ]
    (hI : IsInvariantDistribution j C I)
    (f : TestFunction G) : I (compactMean (conjugate j) L f) = I f :=
  map_compactMean_of_const I fun l _ ↦ hI.map_conjugate l f

/-- Let `κ` be a finite family in `Γ` and `φ` a test function on `G`. Suppose that, for each `k` in
the compact subgroup `K`, the right translates of `φ` by the elements `j (κ i * k)` sum to zero.
Then the mean `ψ` of the conjugates of `φ` over `K` satisfies `∑ i, ψ (x * j (κ i)) = 0`. -/
lemma TestFunction.sum_compactMean_conjugate_eq_zero [IsTopologicalGroup Γ]
    {ι : Type} [Fintype ι] {κ : ι → Γ}
    {φ : TestFunction G} (h_sum : ∀ k ∈ K, ∑ i : ι, translate (1, j (κ i * k)) φ = 0) (x : G) :
    ∑ i : ι, (compactMean (conjugate j) K φ).val (x * j (κ i)) = 0 := by
  -- The sum of the values at the points `x * j (κ i)` kills every conjugate of `φ` under `K`.
  have h_mean : (∑ i : ι, eval (x * j (κ i))) (compactMean (conjugate j) K φ) = 0 := by
    refine map_compactMean_of_const _ fun k hk ↦ ?_
    have h_eval : ∑ i : ι, eval ((j k)⁻¹ * x) (translate (1, j (κ i * k)) φ) = 0 := by
      rw [← map_sum, h_sum k hk, map_zero]
    rw [LinearMap.sum_apply, ← h_eval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [eval_apply, conjugate_apply, translate_apply, inv_one, one_mul, map_mul, mul_assoc]
  simpa only [LinearMap.sum_apply, eval_apply] using h_mean

end Mean

/-! ### Images and descent of invariant distributions -/

variable {G Γ : Type} [Group G] [TopologicalSpace G]
  [Group Γ] [TopologicalSpace Γ] [MeasurableSpace Γ]

/-- The integral of `Ψ` over the orbit `{(g h, h⁻¹ y h) | h ∈ H}` of `(g, y)`, for a measure `ν` on
`H`; here `h` acts on `y` through `j`. -/
noncomputable def fiberIntegral (j : Γ →ₜ* G) {H : Subgroup Γ} (ν : Measure H)
    (Ψ : TestFunction (Γ × G)) (g : Γ) (y : G) : ℂ :=
  ∫ h : H, Ψ.val (g * h, (j h)⁻¹ * y * j h) ∂ν

/-- `f` is an image of `Ψ`: its value at `g y g⁻¹`, for `g ∈ Γ` and `y ∈ X`, is the integral of `Ψ`
over the `H`-orbit of `(g, y)`. -/
def IsImage (j : Γ →ₜ* G) {H : Subgroup Γ} (ν : Measure H) (X : Set G) (Ψ : TestFunction (Γ × G))
    (f : TestFunction G) : Prop :=
  ∀ g : Γ, ∀ y ∈ X, f.val (j g * y * (j g)⁻¹) = fiberIntegral j ν Ψ g y

section Main

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ]
  {H : Subgroup Γ} [BorelSpace Γ]
  {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G]
  [WeaklyLocallyCompactSpace G] {j : Γ →ₜ* G} {C X : Set G}

/-- **Images.** Let `X` be a slice of `C` for conjugation by `Γ`: the map `(g, y) ↦ g y g⁻¹` from
`Γ × X` onto `C` is open, and its fibres are the orbits of the closed subgroup `H` of `Γ`. For a
Haar measure `ν` on `H`, every test function `Ψ` on `Γ × G` has an image: a test function `f` on `G`
whose value at `g y g⁻¹`, for `y ∈ X`, is the integral of `Ψ` over the orbit of `(g, y)`. -/
theorem _root_.TauCeti.IsSlice.exists_isImage (hX : TauCeti.IsSlice j.toMonoidHom H X C)
    (ν : Measure H) [ν.IsHaarMeasure]
    (Ψ : TestFunction (Γ × G)) : ∃ f : TestFunction G, IsImage j ν X Ψ f := by
  obtain ⟨f, hf⟩ := hX.exists_eq_fiberIntegral j.continuous ν (toCompactlySupported Ψ)
  refine ⟨ofCompactlySupported f, fun g y hy ↦ ?_⟩
  exact (hf g y hy).trans (TauCeti.fiberIntegral_apply ..)

/-- **Descent to a slice.** Let `μ` and `ν` be Haar measures on `Γ` and on `H`. Let `X` be a slice
of `C` with the fibres of `Γ × X → C` the orbits of `H`, and let `I` be an invariant distribution
on `C`: a linear form on the test functions on `G` that is invariant under conjugation by `Γ` and
depends only on the restriction to `C`. If the integral of `Ψ (·, y)` over `Γ` vanishes for each
`y ∈ X`, then `I f = 0` for every image `f` of `Ψ`: a test function whose value at `g y g⁻¹`, for
`g ∈ Γ` and `y ∈ X`, is the integral of `Ψ` over the orbit of `(g, y)`. -/
theorem IsInvariantDistribution.eq_zero_of_isImage
    {I : TestFunction G →ₗ[ℂ] ℂ} (hI : IsInvariantDistribution j C I)
    (hX : TauCeti.IsSlice j.toMonoidHom H X C) (hH : IsClosed (H : Set Γ))
    (μ : Measure Γ) [μ.IsHaarMeasure] {ν : Measure H} [ν.IsHaarMeasure]
    {Ψ : TestFunction (Γ × G)} (hΨ : ∀ y ∈ X, ∫ g : Γ, Ψ.val (g, y) ∂μ = 0)
    {f : TestFunction G} (hf : IsImage j ν X Ψ f) : I f = 0 := by
  refine hX.map_eq_zero_of_integral_eq_zero_of_eq_fiberIntegral j.continuous
    hH μ ν (I.comp ofCompactlySupported)
    (fun γ g ↦ ?_)
    (fun g hg ↦ hI.eq_zero (ofCompactlySupported g) hg)
    (toCompactlySupported Ψ) hΨ (toCompactlySupported f)
    (fun g y hy ↦ (hf g y hy).trans (TauCeti.fiberIntegral_apply ..).symm)
  have h_eq : ofCompactlySupported
      (TauCeti.compactlySupportedRep ℂ (ConjAct G) G ℂ (ConjAct.toConjAct (j γ)) g) =
      conjugate j γ (ofCompactlySupported g) := by
    ext x
    change ((TauCeti.compactlySupportedRep ℂ (ConjAct G) G ℂ (ConjAct.toConjAct (j γ)) g :
      LocallyConstant G ℂ) x) = (g : LocallyConstant G ℂ) ((j γ)⁻¹ * x * j γ)
    simp only [TauCeti.compactlySupportedRep_apply_coe, ConjAct.smul_def,
      ConjAct.ofConjAct_toConjAct, map_inv, inv_inv]
  exact (congrArg I h_eq).trans (hI.map_conjugate γ (ofCompactlySupported g))

end Main

end New
