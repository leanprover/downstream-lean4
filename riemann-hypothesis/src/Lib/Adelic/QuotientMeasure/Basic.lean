module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sheaves.Presheaf
public import Lib.Speed
public import TauCeti.MeasureTheory.Measure.Count.Topology
public import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import Lib.General.Measure.IdempotentKernel

/-!
# Quotient measures via cutoffs: unfolding, covolume, unimodularity, periodic means

A group `H` with a measure `ν` acts on a measure space `(X, μ)`. Integration over `H \ X` is done on
`X` itself. A cutoff (`New.IsCutoff ν β`) is a measurable `β : X → [0, ∞]` with
`∫ β (h • x) dν(h) = 1` for every `x`. For a discrete subgroup `Γ` of a group `G` with counting
measure, and a Haar measure `μ` on `G`, `Γ.quotMeasure μ` integrates over `Γ \ G`, and its total
mass is the covolume of `Γ`.

## Main definitions and results

* `New.orbitMeasure`: the measure `β μ` on `X`, for the chosen weight `β = New.chosenCutoff ν`. It
  is meant for `H`-invariant integrands, and for actions where a cutoff exists (`New.HasCutoff`);
  then `β` is a cutoff (`New.isCutoff_chosenCutoff`).
* `New.IsCutoff.measurePreserving`, `New.measurePreserving_orbitMeasure`: the map `(x, h) ↦ h • x`
  carries `(β μ) × ν` to `μ`; the other results on unfolding follow from this and Fubini's theorem.
* `New.identDistrib_orbitMeasure_of_unfold`, `New.identDistrib_orbitMeasure`: invariant functions
  have the same distribution for every measure that unfolds to `μ`. So the choice of cutoff does not
  matter when `ν` is inversion invariant and `μ` is invariant, both s-finite.
* `New.integral_quotMeasure_tsum`: `∫_{Γ\G} ∑_γ f(γ g) = ∫_G f`.
* `New.isMulRightInvariant_of_finite_covolume`: a group with a discrete subgroup of finite covolume
  is unimodular.
* `New.quotMean_tsum_eq_integral`: the mean of `x ↦ ∑ γ, F (γ + x)` is `∫ F dμ` divided by the
  covolume.

## Relation to the literature

Known result: Invariant integration on a quotient (Weil's formula), unfolding and unimodularity.
Here the quotient integral is integration against a measurable weight of total mass one on each
orbit, so no orbit space or section is needed to define it; existence is proved for proper actions
and for discrete subgroups. Source: O. Kallenberg, Invariant measures and disintegrations with
applications to Palm and related kernels, Probab. Theory Related Fields 139 (2007) 285-310, §2:
Lemma 2.1 and proper actions (pp. 287–288), the kernel (1) and Thm 2.4 (p. 289); there the weight
is normalised through a left Haar measure, while for existence here ν is right-invariant, so that
the orbit integrals can be made exactly one; see also D. Gentner, G. Last, Math. Z. 267 (2011), §2;
for the classical form, N. Bourbaki, Intégration VII, 1963.

## References

* [Kallenberg, *Invariant measures and disintegrations with applications to Palm and related
  kernels* (§2, Lemma 2.1, p. 287)][kallenberg2007]
-/

@[expose] public section

/-!
## Cutoff weights and the quotient measure

* `Subgroup.IsCocompact`: every element of `G` has a translate by the subgroup in a fixed compact
  set.

The definitions have additive versions, except `Subgroup.FixesLeft`.
-/

section QuotientMeasureDefs

open MeasureTheory Measure

variable {H X G : Type*} [MeasurableSpace H] [MeasurableSpace X] [SMul H X] (ν : Measure H)
  (μ : Measure X) [Group G] (N : Subgroup G)

/-- The subgroup N of G is cocompact: there is a compact C ⊂ G such that every g has a translate
γg in C with γ ∈ N. -/
@[to_additive /-- The additive subgroup N of G is cocompact: there is a compact C ⊂ G such that
every g has a translate γ + g in C with γ ∈ N. -/]
abbrev Subgroup.IsCocompact [TopologicalSpace G] : Prop :=
  ∃ C : Set G, IsCompact C ∧ ∀ g : G, ∃ γ ∈ N, γ * g ∈ C

/-- The function F on G is left invariant under the subgroup N: F(γg) = F(g) for all γ ∈ N and g
∈ G. -/
@[simp]
abbrev Subgroup.FixesLeft {W : Sort*} (F : G → W) : Prop := ∀ γ ∈ N, ∀ g : G, F (γ * g) = F g

namespace New

/-- The property that β: X → [0, ∞] is measurable and ∫_H β(hx) dν(h) = 1 for every x in X. -/
@[to_additive IsAddCutoff /-- The property that β: X → [0, ∞] is measurable and
∫_H β(h +ᵥ x) dν(h) = 1 for every x in X, for an additive action of H on X. -/]
def IsCutoff (β : X → ENNReal) : Prop := Measurable β ∧ ∀ x : X, ∫⁻ h : H, β (h • x) ∂ν = 1

/-- A chosen weight for the action of `H`, with measure `ν`, on `X`. It is a cutoff when the action
has one (`New.isCutoff_chosenCutoff`); otherwise it is an unspecified function. -/
@[to_additive chosenAddCutoff /-- A chosen weight for the additive action of `H`, with measure
`ν`, on `X`. It is a cutoff when the action has one (`New.isAddCutoff_chosenAddCutoff`); otherwise
it is an unspecified function. -/]
noncomputable abbrev chosenCutoff : X → ENNReal := Classical.epsilon (IsCutoff ν)

/-- The measure βμ on X for the weight β = `New.chosenCutoff ν`. When a cutoff exists
(`New.HasCutoff`), ν is inversion invariant and μ is H-invariant, both s-finite, integrating an
H-invariant function against it gives the integral over H\X, for every choice of cutoff. -/
@[to_additive addOrbitMeasure /-- The measure βμ on X for the weight
β = `New.chosenAddCutoff ν`, for an additive action of H on X; the additive version of
`New.orbitMeasure`. -/]
noncomputable abbrev orbitMeasure : Measure X := μ.withDensity (chosenCutoff ν)

/-- The hypothesis that the action of H, with measure ν, on X admits a cutoff: a measurable
weight with integral one over each orbit. -/
@[to_additive HasAddCutoff /-- The hypothesis that the additive action of H, with measure ν, on X
admits a cutoff: a measurable weight with integral one over each orbit. -/]
abbrev HasCutoff (X : Type*) [MeasurableSpace X] [SMul H X] : Prop :=
  Fact (∃ β : X → ENNReal, IsCutoff (X := X) ν β)

/-- If the action of `H`, with measure `ν`, on `X` has a cutoff, the chosen weight is a cutoff. -/
@[to_additive isAddCutoff_chosenAddCutoff]
lemma isCutoff_chosenCutoff [h_cutoff : HasCutoff ν X] :
    IsCutoff ν (chosenCutoff ν : X → ENNReal) :=
  Classical.epsilon_spec h_cutoff.out

private lemma IsCutoff.toTauCeti {β : X → ENNReal} (hβ : IsCutoff ν β) :
    IsOrbitCutoff ν β := ⟨hβ.1, hβ.2⟩

/-- Shortcut: the `SMul` instance of a subgroup `N` on its ambient group `G`. -/
@[to_additive]
instance (priority := high) smulSubgroupSelf : SMul N G := inferInstance

/-- The measure on G that computes integrals over N\G, when N with counting measure has a cutoff
(for example when N is discrete) and μ is invariant under N. It is μ weighted by a cutoff chosen for
the action of N, with counting measure, on G. By default μ is `volume`. -/
@[to_additive /-- The measure on G that computes integrals over the quotient of G by the additive
subgroup N, when N with counting measure has a cutoff (for example when N is discrete) and μ is
invariant under N. It is μ weighted by a cutoff chosen for the action of N, with counting measure,
on G. By default μ is `volume`. -/]
noncomputable abbrev _root_.Subgroup.quotMeasure [MeasurableSpace G]
    (μ : Measure G := by volume_tac) : Measure G :=
  orbitMeasure (@count N _) μ

end New

end QuotientMeasureDefs

/-!
## Independence of the cutoff and unfolding

* `New.lintegral_orbitMeasure_lintegral`: unfolding for lower integrals,
  `∫_{H\X} ∫_H f(h • x) = ∫_X f`.
-/

section QuotientMeasure

open MeasureTheory Measure ProbabilityTheory

variable {H X W Y : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace Y] [NormedAddCommGroup W] [NormedSpace ℝ W] [BorelSpace W]
  {F : X → Y} {f : X → W}

namespace New

to_additive_name_hint Quot AddQuot

/-- The additive action sends (βμ) × ν to μ weighted by the orbit integral. -/
lemma measurePreserving_vadd_sum [AddGroup H] [AddAction H X] [MeasurableNeg H]
    [hv : MeasurableVAdd₂ H X] {ν : Measure H} [hν : SFinite ν] {μ : Measure X} [SFinite μ]
    [hμ : VAddInvariantMeasure H X μ] {β : X → ENNReal} (hβ : Measurable β) :
    MeasurePreserving (fun p : X × H ↦ p.2 +ᵥ p.1) ((μ.withDensity β).prod ν)
      (μ.withDensity fun x ↦ ∫⁻ h, β (h +ᵥ x) ∂ν.neg) := by
  let ν' : Measure (Multiplicative H) := ν
  have : MeasurableInv (Multiplicative H) := ⟨measurable_neg (G := H)⟩
  have : MeasurableSMul₂ (Multiplicative H) X := ⟨hv.measurable_vadd⟩
  have : SMulInvariantMeasure (Multiplicative H) X μ := ⟨hμ.measure_preimage_vadd⟩
  have : SFinite ν' := hν
  exact measurePreserving_smul_prod_withDensity (ν := ν') hβ

/-- If `(z, l) ↦ σ l • T z` carries `m × ρ` to `μ` and `σ` carries `ρ` to `ν`,
an invariant measurable `F` under the cutoff-weighted measure `orbitMeasure ν μ`
has the same distribution as `F ∘ T` under `m`. -/
lemma identDistrib_orbitMeasure_of_unfold [SMul H X] [MeasurableSMul₂ H X] {ν : Measure H}
    {μ : Measure X} {Z L : Type*} [MeasurableSpace Z] [MeasurableSpace L] {ρ : Measure L}
    [SFinite ρ] [c : HasCutoff ν X] {σ : L → H} (hσ_pres : MeasurePreserving σ ρ ν) {T : Z → X}
    {m : Measure Z}
    (h_unfold : MeasurePreserving (fun p : Z × L ↦ σ p.2 • T p.1) (m.prod ρ) μ) (hF : Measurable F)
    (hT : Measurable T) (h_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib F (F ∘ T) (orbitMeasure ν μ) m := by
  exact (isCutoff_chosenCutoff ν).toTauCeti.identDistrib_withDensity_of_measurePreserving
    hσ_pres h_unfold hF hT h_inv

/-- An invariant function has the same distribution under the chosen additive orbit measure as
under any measure that unfolds to the original measure along the action. -/
lemma identDistrib_addOrbitMeasure_of_unfold [VAdd H X] [hv : MeasurableVAdd₂ H X] {ν : Measure H}
    {μ : Measure X} {Z L : Type*} [MeasurableSpace Z] [MeasurableSpace L] {ρ : Measure L}
    [SFinite ρ] [c : HasAddCutoff ν X] {σ : L → H} (hσ_pres : MeasurePreserving σ ρ ν) {T : Z → X}
    {m : Measure Z}
    (h_unfold : MeasurePreserving (fun p : Z × L ↦ σ p.2 +ᵥ T p.1) (m.prod ρ) μ) (hF : Measurable F)
    (hT : Measurable T) (h_inv : ∀ (h : H) (x : X), F (h +ᵥ x) = F x) :
    IdentDistrib F (F ∘ T) (addOrbitMeasure ν μ) m := by
  let ν' : Measure (Multiplicative H) := ν
  have : MeasurableSMul₂ (Multiplicative H) X := ⟨hv.measurable_vadd⟩
  have : HasCutoff ν' X := c
  exact identDistrib_orbitMeasure_of_unfold (ν := ν') hσ_pres h_unfold hF hT h_inv

attribute [to_additive existing identDistrib_addOrbitMeasure_of_unfold]
  identDistrib_orbitMeasure_of_unfold

variable [Group H] [MulAction H X] [MeasurableInv H] [MeasurableSMul₂ H X]
  {ν : Measure H} [SFinite (α := H) ν]
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ] {β : X → ENNReal}

@[to_additive]
instance {S : Subgroup H} : MeasurableSMul₂ S X := ⟨.smul (by fun_prop) measurable_snd⟩

/-! ### Unfolding with a given cutoff -/

/-- Let a group H act measurably on X, ν an s-finite measure on H, μ an s-finite H-invariant
measure on X, β : X → [0,∞] measurable. Then (x,h) ↦ hx pushes (βμ) × ν forward to the measure
with density x ↦ ∫ β(h⁻¹x) dν(h) with respect to μ. -/
@[to_additive existing] alias measurePreserving_smul_prod := measurePreserving_smul_prod_withDensity

/-- Unfolding: for an inversion invariant s-finite measure `ν` on `H`, an s-finite invariant measure
`μ` on `X` and a cutoff `β`, the map `(x, h) ↦ h • x` carries `(β μ) × ν` to `μ`. -/
@[to_additive]
lemma IsCutoff.measurePreserving [IsInvInvariant ν] (hβ : IsCutoff ν β) :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((μ.withDensity β).prod ν) μ := by
  -- The density in `measurePreserving_smul_prod` is `1`: `ν` is invariant under inversion and the
  -- integral of `β` over each orbit is `1`.
  have ⟨hβ_meas, hβ_one⟩ := hβ
  simpa [hβ_one] using measurePreserving_smul_prod (ν := ν) (μ := μ) hβ_meas

/-- Independence of the cutoff. Let `ν` be an s-finite, inversion-invariant measure on the group `H`
and `μ` an s-finite, `H`-invariant measure on `X`. If `β` is a cutoff (measurable, with
`∫⁻ h, β (h • x) ∂ν = 1` for every `x`), then every measurable `H`-invariant `F` has the same
distribution under `μ.withDensity β` as under `orbitMeasure ν μ`, which is `μ` weighted by a fixed
chosen cutoff and stands in on `X` for the quotient measure on `H \ X`. -/
lemma identDistrib_orbitMeasure [IsInvInvariant ν] (hβ : IsCutoff ν β) (hF : Measurable F)
    (h_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib F F (orbitMeasure ν μ) (μ.withDensity β) :=
  (isCutoff_chosenCutoff (h_cutoff := ⟨β, hβ⟩) ν).toTauCeti.identDistrib_withDensity hβ.toTauCeti
    hF h_inv

/-- A cutoff `β` for an inversion invariant s-finite measure `ν` on `H` is finite almost everywhere
for every s-finite `H`-invariant measure `μ` on `X`. -/
lemma IsCutoff.ae_cutoff_lt_top [IsInvInvariant ν] (hβ : IsCutoff ν β) :
    ∀ᵐ x : X ∂μ, β x < ⊤ :=
  hβ.toTauCeti.ae_lt_top

/-- Let a group `H` act measurably on `X`, with `ν` an s-finite, inversion-invariant measure on `H`
and `μ` an s-finite, `H`-invariant measure on `X`. Let `β` be a cutoff, meaning a measurable
`β : X → [0, ∞]` with `∫ β (h • x) dν(h) = 1` for every `x`. Then for any measurable, `H`-invariant
`f` with values in a real normed space, the integral of `f` against the quotient measure
`orbitMeasure ν μ` (the measure `μ` weighted by a chosen cutoff) equals `∫ β(y) • f(y) dμ`. -/
lemma IsCutoff.integral_orbitMeasure [IsInvInvariant ν] (hβ : IsCutoff ν β)
    (h_inv : ∀ (h : H) (y : X), f (h • y) = f y) (hf : Measurable f := by fun_prop) :
    ∫ y : X, f y ∂orbitMeasure ν μ = ∫ y : X, (β y).toReal • f y ∂μ := by
  rw [(identDistrib_orbitMeasure hβ hf h_inv).integral_eq,
    integral_withDensity_eq_integral_toReal_smul hβ.1 hβ.ae_cutoff_lt_top]

/-! ### Unfolding with the chosen cutoff -/

/-- Unfolding for the quotient measure (Weil's formula): let `ν` be an s-finite, inversion-invariant
measure on `H`, and `μ` an s-finite, `H`-invariant measure on `X`. Suppose the action of `H` on `X`
has a cutoff, meaning a measurable weight on `X` whose `ν`-integral over each orbit is one. Then
`(x, h) ↦ h • x` carries `orbitMeasure ν μ × ν` to `μ`. Here `orbitMeasure ν μ` is `μ` weighted by a
chosen cutoff, a measure on `X` standing in for the quotient measure on `H \ X`. -/
@[to_additive measurePreserving_addOrbitMeasure]
lemma measurePreserving_orbitMeasure [IsInvInvariant ν] [c : HasCutoff ν X] :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((orbitMeasure ν μ).prod ν) μ :=
  (isCutoff_chosenCutoff ν).measurePreserving

/-- Unfold the orbit measure in the second factor of a product, keeping the first variable fixed. -/
@[to_additive measurePreserving_prod_addOrbitMeasure]
lemma measurePreserving_prod_orbitMeasure [IsInvInvariant ν] [HasCutoff ν X]
    {Z : Type*} [MeasurableSpace Z] (m : Measure Z) [SFinite m] :
    MeasurePreserving (fun p : (Z × X) × H ↦ (p.1.1, p.2 • p.1.2))
      ((m.prod (orbitMeasure ν μ)).prod ν) (m.prod μ) :=
  ((MeasurePreserving.id m).prod measurePreserving_orbitMeasure).comp
    (measurePreserving_prodAssoc m (orbitMeasure ν μ) ν)

/-- Let the action of H on X have a cutoff for the inversion invariant measure ν and let the
invariant measure μ be positive on nonempty open sets. An H-stable property that holds almost
everywhere for the quotient measure `New.orbitMeasure` holds on a dense subset of X. -/
lemma dense_of_ae_orbitMeasure [IsInvInvariant ν] [c : HasCutoff ν X] [TopologicalSpace X]
    [BorelSpace X] [μ.IsOpenPosMeasure]
    {p : X → Prop} (h_stable : ∀ (h : H) (x : X), p x → p (h • x))
    (h_ae : ∀ᵐ x : X ∂orbitMeasure ν μ, p x) :
    Dense {x : X | p x} := by
  -- The closure of `{x | p x}` is measurable, so unfolding shows that it has full measure for `μ`.
  have h_full : ∀ᵐ x ∂μ, x ∈ closure {x | p x} := by
    rw [← (measurePreserving_orbitMeasure (ν := ν)).hasLaw.ae_iff (by measurability)]
    have h_ae_prod : ∀ᵐ z : X × H ∂(orbitMeasure ν μ).prod ν, p z.1 :=
      quasiMeasurePreserving_fst.ae h_ae
    exact h_ae_prod.mono fun z hz ↦ subset_closure (h_stable z.2 z.1 hz)
  exact .of_closure (dense_of_ae h_full)

/-- A nonnegative integrable invariant function with zero integral for the orbit measure
vanishes on a dense set if the original measure is positive on nonempty open sets. -/
lemma dense_eq_zero_of_integral_orbitMeasure_eq_zero [IsInvInvariant ν] [HasCutoff ν X]
    [TopologicalSpace X] [BorelSpace X] [μ.IsOpenPosMeasure] {ρ : X → ℝ}
    (hρ_nonneg : 0 ≤ ρ) (hρ_inv : ∀ (a : H) (x : X), ρ (a • x) = ρ x)
    (hρ_int : Integrable ρ (orbitMeasure ν μ)) (h_zero : ∫ x, ρ x ∂orbitMeasure ν μ = 0) :
    Dense {x | ρ x = 0} :=
  dense_of_ae_orbitMeasure (fun a x hx ↦ (hρ_inv a x).trans hx)
    ((integral_eq_zero_iff_of_nonneg hρ_nonneg hρ_int).1 h_zero)

/-- Unfolding for `lintegral`: let `ν` be an s-finite, inversion-invariant measure on `H`, and `μ`
an s-finite, `H`-invariant measure on `X`. Suppose the action has a cutoff, meaning a measurable
weight on `X` whose `ν`-integral over each orbit is one. Then for measurable `f : X → [0, ∞]`,
integrating the orbit integral `x ↦ ∫⁻ h, f (h • x) ∂ν` against `orbitMeasure ν μ` gives
`∫⁻ x, f x ∂μ`. Here `orbitMeasure ν μ` is `μ` weighted by a chosen cutoff, a measure on `X`
standing in for the quotient measure on `H \ X`. -/
@[to_additive lintegral_addOrbitMeasure_lintegral]
lemma lintegral_orbitMeasure_lintegral [IsInvInvariant ν] [c : HasCutoff ν X] {f : X → ENNReal}
    (hf : Measurable f) :
    ∫⁻ x : X, ∫⁻ h : H, f (h • x) ∂ν ∂orbitMeasure ν μ = ∫⁻ x : X, f x ∂μ := by
  rw [← (measurePreserving_orbitMeasure (ν := ν)).lintegral_comp hf]
  exact lintegral_lintegral (by fun_prop)

end New

end QuotientMeasure

/-!
## Existence of cutoffs and unfolding a sum over a discrete subgroup

* `New.hasCutoff_of_proper`: a proper action on a σ-compact Hausdorff space has a cutoff.
* `New.hasCutoff_count`: a discrete subgroup `Γ` acting on `G` by left translation has a cutoff.
-/

section CutoffExistence

open MeasureTheory Measure Set ENNReal

namespace New

variable {I H X G : Type*} [MeasurableSpace I] [MeasurableSpace H] [Countable I] [Group G]
  [MeasurableSingletonClass I] [MeasurableSingletonClass H] [MeasurableSpace X] [TopologicalSpace G]

/-! ### Counting measure and sums of weights -/

/-- The integral of a complex function against the counting measure of a countable set is its sum
(both are zero when the function is not summable). The argument applies to any finite-dimensional
real normed space, where summability implies summability of the norms. -/
lemma integral_count_eq_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : I → E) : ∫ x : I, f x ∂count = ∑' x : I, f x := by
  simpa [count] using integral_sum_dirac (f := f) (c := 1) (x := id) fun _ ↦ ENNReal.one_ne_top

/-- If nonnegative weights `f x` in `[0, ∞]` sum to one, the sum of their multiples of a complex
number `z` is `z`. -/
lemma tsum_toReal_smul_of_tsum_eq_one {I : Type*} {f : I → ℝ≥0∞} (h : ∑' x : I, f x = 1) (z : ℂ) :
    ∑' x : I, (f x).toReal • z = z := by
  -- Each `f x` is finite, so `toReal` and the cast to `ℂ` commute with the sum.
  have h_fin (x : I) : f x ≠ ∞ := ne_top_of_tsum_ne_top (by simp [h]) x
  have h_real : ∑' x : I, (f x).toReal = 1 := by
    rw [← tsum_toReal_eq h_fin, h, toReal_one]
  simp [tsum_mul_right, ← Complex.ofReal_tsum, h_real]

/-! ### Existence of cutoffs -/

section
variable [AddGroup H] [AddAction H X] [MeasurableAdd H] [MeasurableVAdd₂ H X]
  {ν : Measure H} [SFinite (α := H) ν] [IsAddRightInvariant ν]

/-- A proper additive action admits an orbit cutoff. Apply the multiplicative theorem to
the same action through the type synonym `Multiplicative H`. -/
instance hasAddCutoff_of_proper [TopologicalSpace H] [TopologicalSpace X] [SigmaCompactSpace X]
    [T2Space X] [OpensMeasurableSpace X] [ProperVAdd H X] [IsFiniteMeasureOnCompacts ν]
    [NeZero ν] : HasAddCutoff ν X := by
  let μ : Measure (Multiplicative H) := ν
  have : MeasurableMul (Multiplicative H) :=
    ⟨measurable_const_add (M := H), measurable_add_const (M := H)⟩
  have : MeasurableSMul₂ (Multiplicative H) X := ⟨‹MeasurableVAdd₂ H X›.measurable_vadd⟩
  have : ProperSMul (Multiplicative H) X := ⟨‹ProperVAdd H X›.isProperMap_vadd_pair⟩
  have : μ.IsMulRightInvariant := ⟨‹ν.IsAddRightInvariant›.map_add_right_eq_self⟩
  have : SFinite μ := ‹SFinite ν›
  have : IsFiniteMeasureOnCompacts μ := ‹IsFiniteMeasureOnCompacts ν›
  have : NeZero μ := ‹NeZero ν›
  obtain ⟨β, hβ⟩ := (hasOrbitCutoff_of_properSMul (ν := μ) (X := X)).exists_isOrbitCutoff
  exact ⟨β, hβ.measurable, hβ.lintegral_smul⟩
end

variable (Γ N : Subgroup G) [DiscreteTopology Γ] [Group H] [MulAction H X] [MeasurableMul H]
  [MeasurableSMul₂ H X]
  {ν : Measure H} [SFinite (α := H) ν] [IsMulRightInvariant ν] [TopologicalSpace H]

/-- A proper action of `H` on a σ-compact Hausdorff space `X` has a cutoff (a measurable weight with
integral one over each orbit) for every nonzero s-finite right-invariant measure `ν` on `H` that is
finite on compact sets. Tau Ceti constructs the weight using the first set in a compact exhaustion
whose orbit preimage has positive measure.

The proof follows [Kallenberg, *Invariant measures and disintegrations with applications to Palm
and related kernels* (§2, Lemma 2.1 and its proof, pp. 287-288)][kallenberg2007]. -/
@[to_additive existing hasAddCutoff_of_proper]
instance hasCutoff_of_proper [TopologicalSpace X] [SigmaCompactSpace X] [T2Space X]
    [OpensMeasurableSpace X] [ProperSMul H X] [IsFiniteMeasureOnCompacts ν] [NeZero ν] :
    HasCutoff ν X := by
  obtain ⟨β, hβ⟩ := (hasOrbitCutoff_of_properSMul (ν := ν) (X := X)).exists_isOrbitCutoff
  exact ⟨β, hβ.measurable, hβ.lintegral_smul⟩

/-! ### Cosets of a subgroup and subgroups of discrete subgroups -/

/-- For a subgroup `N` of `G`, the bijection `(G ⧸ N) × N ≃ G` sending `(q, u)` to `u * r⁻¹`,
where `r = q.out` is the chosen representative of the left coset `q`. The elements `r⁻¹`
represent the right cosets of `N`. -/
noncomputable abbrev cosetProdEquiv : (G ⧸ N) × N ≃ G where
  toFun := fun (q, u) ↦ u * q.out⁻¹
  invFun γ :=
    -- with `q` the coset of `γ⁻¹`, the element `γ * q.out` lies in `N`
    (↑γ⁻¹, ⟨γ⁻¹⁻¹ * (↑γ⁻¹ : G ⧸ N).out, QuotientGroup.eq.1 (↑γ⁻¹ : G ⧸ N).out_eq.symm⟩)
  left_inv x := by aesop
  right_inv x := by aesop

instance : DiscreteTopology ↥(Γ ⊓ N) :=
  .of_subset (s := (Γ : Set G)) (inferInstanceAs (DiscreteTopology Γ)) (by simp)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {S X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  [SetLike S X] {N : S} {μ : Measure G} [IsHaarMeasure μ]

@[to_additive]
instance : Countable Γ := countable_of_Lindelof_of_discrete

instance : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _

/-- A closed set `N` in a locally compact space is locally compact, as a subspace. -/
instance locallyCompactSpace_of_isClosed [hN : IsClosed (X := X) N] : LocallyCompactSpace N :=
  hN.locallyCompactSpace
/-! ### Discrete subgroups of a locally compact group -/

/-- A discrete subgroup `Γ` of `G`, with counting measure, acting on `G` by left translation has a
cutoff. -/
@[to_additive addCutoff]
instance hasCutoff_count : HasCutoff (count (α := Γ)) G := inferInstance

/-- For the trivial subgroup of `G` and a left Haar measure `μ`, the quotient measure is `μ`. -/
lemma quotMeasure_bot : Subgroup.quotMeasure ⊥ μ = μ := by
  -- The constant `1` is a cutoff for the trivial group, and the quotient measure does not depend
  -- on the cutoff.
  have h_cut : IsCutoff (count : Measure (⊥ : Subgroup G)) (1 : G → ℝ≥0∞) :=
    ⟨measurable_one, by simp⟩
  have h_map : (Subgroup.quotMeasure ⊥ μ).map id = (μ.withDensity 1).map id :=
    (identDistrib_orbitMeasure h_cut measurable_id (by simp)).map_eq
  simpa using h_map

/-- Unfolding of a sum over a discrete subgroup `Γ` of `G`, for a left Haar measure `μ` and an
integrable `f`: `g ↦ ∑' γ, f (γ * g)` is integrable for the quotient measure on `Γ \ G`, and its
integral is `∫ f dμ`. This is Weil's integration formula for a discrete subgroup. -/
lemma integral_quotMeasure_tsum {f : G → ℂ} (hf : Integrable f μ) :
    Integrable (fun g : G ↦ ∑' γ : Γ, f (γ * g)) (Γ.quotMeasure μ) ∧
      ∫ g : G, ∑' γ : Γ, f (γ * g) ∂Γ.quotMeasure μ = ∫ g : G, f g ∂μ := by
  -- The map `(g, γ) ↦ γ * g` transports the quotient and counting measures to Haar measure.
  exact (measurePreserving_orbitMeasure (ν := (count : Measure Γ))).integral_tsum hf

/-- For a discrete subgroup `Γ` of `G`, a left Haar measure `μ` and an integrable `f`, the sum
`g ↦ ∑' γ, f (γ * g)` is integrable for the quotient measure on `Γ \ G`. -/
lemma integrable_quotMeasure_tsum {f : G → ℂ} (hf : Integrable f μ) :
    Integrable (fun g : G ↦ ∑' γ : Γ, f (γ * g)) (Γ.quotMeasure μ) :=
  (integral_quotMeasure_tsum Γ hf).1

/-- For a discrete subgroup `Γ` of `G`, a left Haar measure `μ` and an integrable `f`, the
integral of `g ↦ ∑' γ, f (γ * g)` over `Γ \ G` is `∫ f dμ`. -/
lemma integral_quotMeasure_tsum_eq {f : G → ℂ} (hf : Integrable f μ) :
    ∫ g : G, ∑' γ : Γ, f (γ * g) ∂Γ.quotMeasure μ = ∫ g : G, f g ∂μ :=
  (integral_quotMeasure_tsum Γ hf).2

end New

end CutoffExistence

open MeasureTheory Measure in
/-- Let `μ` be a left invariant measure on a group `G` and `J` an open subgroup.
The integral of a function on the cosets `y J` is the volume of `J` times its sum over the cosets.
If the sum does not converge, both sides are zero. -/
lemma New.integral_comp_quotientMk {G E : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [TopologicalSpace.SeparableSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (μ : Measure G)
    [μ.IsMulLeftInvariant] {J : Subgroup G} (hJ : IsOpen (J : Set G))
    (f : G ⧸ J → E) : ∫ y : G, f y ∂μ = μ.real J • ∑' q : G ⧸ J, f q := by
  -- The image of `μ` on the countable discrete quotient is `μ J` times the counting measure.
  have : DiscreteTopology (G ⧸ J) := QuotientGroup.discreteTopology hJ
  have : TopologicalSpace.SeparableSpace (G ⧸ J) :=
    (QuotientGroup.isQuotientMap_mk J).separableSpace
  have : Countable (G ⧸ J) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  let : MeasurableSpace (G ⧸ J) := ⊤
  have h_meas : Measurable (QuotientGroup.mk : G → G ⧸ J) := fun s _ ↦
    ((isOpen_discrete s).preimage QuotientGroup.continuous_mk).measurableSet
  have h_map : μ.map QuotientGroup.mk = μ J • (count : Measure (G ⧸ J)) := by
    refine ext_of_singleton fun q ↦ ?_
    obtain ⟨a : G, rfl⟩ := QuotientGroup.mk_surjective q
    have h_coset : QuotientGroup.mk ⁻¹' {(a : G ⧸ J)} = (fun y : G ↦ a⁻¹ * y) ⁻¹' J :=
      Set.ext fun y ↦ by simp [eq_comm (b := (a : G ⧸ J)), QuotientGroup.eq]
    simp [map_apply h_meas (measurableSet_singleton _), h_coset]
  have h_count : ∫ q : G ⧸ J, f q ∂count = ∑' q : G ⧸ J, f q :=
    New.integral_count_eq_tsum f
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [← integral_map h_meas.aemeasurable measurable_from_top.aestronglyMeasurable, h_map,
    integral_smul_measure, h_count, Measure.real]

/-!
## Transport along equivariant measure preserving maps

Integrals over a quotient `H \ X` are integrals against the measure `New.orbitMeasure ν μ`, which is
`μ` weighted by a chosen cutoff. It depends on that choice, so only invariant functions have a well
defined distribution; results are stated with `IdentDistrib`.

* `New.identDistrib_orbitMeasure_comp`: change of variables along an equivariant measure preserving
  map.
-/

section QuotientTransport

open MeasureTheory ProbabilityTheory New

variable {H X H' Y Z : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace H']
  [MeasurableSpace Y] [MeasurableSpace Z] [Group H] [MulAction H X] [MeasurableInv H]
  [MeasurableSMul₂ H X] {ν : Measure H} [SFinite (α := H) ν] [ν.IsInvInvariant]
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ] [HasCutoff ν X]

/-- Change of variables on quotients. Let `σ : H → H'` and `T : X → Y` preserve the measures, with
`T (h • x) = σ h • T x`. For a measurable `H'`-invariant `F` on `Y`, the function `F ∘ T` on `H \ X`
and the function `F` on `H' \ Y` have the same distribution. -/
@[to_additive identDistrib_addOrbitMeasure_comp]
lemma New.identDistrib_orbitMeasure_comp [SMul H' Y] [MeasurableSMul₂ H' Y] {ν' : Measure H'}
    {μ' : Measure Y} [HasCutoff ν' Y] {σ : H → H'} (hσ : MeasurePreserving σ ν ν') {T : X → Y}
    (hT : MeasurePreserving T μ μ') (h_equiv : ∀ (a : H) (x : X), T (a • x) = (σ a : H') • T x)
    {F : Y → Z} (hF_inv : ∀ (a : H') (y : Y), F (a • y) = F y) (hF : Measurable F := by fun_prop) :
    IdentDistrib (fun x : X ↦ F (T x)) F (orbitMeasure ν μ) (orbitMeasure ν' μ') := by
  -- `orbitMeasure ν μ` unfolds to `μ`, and `T` is equivariant, so along `σ` and `T` it unfolds to
  -- `μ'`.
  have h_eq : (fun p : X × H ↦ σ p.2 • T p.1) = T ∘ fun p : X × H ↦ p.2 • p.1 :=
    funext fun p ↦ (h_equiv p.2 p.1).symm
  have h_unfold : MeasurePreserving (fun p : X × H ↦ σ p.2 • T p.1)
      ((orbitMeasure ν μ).prod ν) μ' := by
    rw [h_eq]
    exact hT.comp measurePreserving_orbitMeasure
  exact (identDistrib_orbitMeasure_of_unfold hσ h_unfold hF hT.measurable hF_inv).symm

/-- If `μ` is right invariant on the group `X` and `(h • x) * g = h • (x * g)`, then right
translation by `g` does not change the distribution on `H \ X` of a measurable `H`-invariant
function. -/
lemma New.identDistrib_orbitMeasure_mul_right [Group X] [MeasurableMul₂ X] [IsScalarTower H X X]
    [μ.IsMulRightInvariant] (g : X) {F : X → Z} (hF_inv : ∀ (h : H) (y : X), F (h • y) = (F y : Z))
    (hF : Measurable F := by fun_prop) :
    IdentDistrib (fun x : X ↦ F (x * g)) F (orbitMeasure ν μ) (orbitMeasure ν μ) :=
  identDistrib_orbitMeasure_comp (.id _) (measurePreserving_mul_right μ g)
    (fun h x ↦ smul_mul_assoc h x g) hF_inv hF

/-- A measurable left `Γ`-invariant function has the same distribution under the two measures
on `G` obtained from the library's orbit cutoff and the project's chosen cutoff. -/
lemma New.identDistrib_cutoffMeasure_quotMeasure {G Y : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Y]
    {Γ : Subgroup G} [DiscreteTopology Γ] {μ : Measure G} [SFinite μ]
    [SMulInvariantMeasure Γ G μ] {F : G → Y} (hF : Measurable F) (hF_inv : Γ.FixesLeft F) :
    IdentDistrib F F (Γ.cutoffMeasure μ) (Γ.quotMeasure μ) := by
  have : Countable Γ := countable_of_Lindelof_of_discrete
  exact (isCutoff_chosenCutoff (Measure.count : Measure Γ)).toTauCeti.identDistrib_cutoffMeasure hF
    fun γ g ↦ hF_inv γ γ.property g

end QuotientTransport

/-!
## Unimodularity and finite covolume of cocompact discrete subgroups

* `New.isFiniteMeasure_quotMeasure_of_cocompact`: a cocompact discrete subgroup has finite covolume.
-/

section Unimodular

open MeasureTheory Set Measure NeZero

namespace New

/-- Haar measure on a compact topological group is right invariant. -/
instance {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsHaarMeasure μ] [CompactSpace G] : IsMulRightInvariant μ :=
  isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure μ

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ]
  {Γ : Subgroup G} [DiscreteTopology Γ]

@[to_additive ne_addQuot]
instance : NeZero (Γ.quotMeasure μ) :=
  -- Unfolding carries `Γ.quotMeasure μ ⊗ count` to `μ`, which is not zero.
  ⟨fun h_zero ↦ by
    have h_map : ((Γ.quotMeasure μ).prod count).map (fun p : G × Γ ↦ p.2 • p.1) = μ :=
      measurePreserving_orbitMeasure.map_eq
    simp [h_zero, ne'] at h_map⟩

/-- A group with a lattice is unimodular: if Γ is discrete in the locally compact second
countable Hausdorff group G and Γ\G has finite volume for the left Haar measure μ, then μ is
right invariant. -/
lemma isMulRightInvariant_of_finite_covolume (_h_finite : IsFiniteMeasure (Γ.quotMeasure μ)) :
    IsMulRightInvariant μ := by
  have h_eq : Γ.cutoffMeasure μ univ = Γ.quotMeasure μ univ := by
    simpa using (identDistrib_cutoffMeasure_quotMeasure (Γ := Γ) (μ := μ)
      (measurable_const (a := (1 : ENNReal))) (fun _ _ _ ↦ rfl)).lintegral_eq
  have : IsFiniteMeasure (Γ.cutoffMeasure μ) := ⟨h_eq.trans_lt (measure_lt_top _ _)⟩
  exact Γ.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure

instance [IsMulRightInvariant μ] : IsInvInvariant μ :=
  Measure.isInvInvariant_of_isMulRightInvariant μ

variable (μ)

/-- A cocompact discrete subgroup `Γ` of `G` has finite covolume: if some compact set `C` meets
every orbit `Γ g`, the quotient measure of the left Haar measure `μ` on `Γ \ G` is finite. -/
@[to_additive isFiniteMeasure_addOrbitMeasure]
lemma isFiniteMeasure_quotMeasure_of_cocompact :
    Γ.IsCocompact → IsFiniteMeasure (Γ.quotMeasure μ) := by
  -- Unfolding: the mass of the quotient is at most the integral over it of the number of `γ` with
  -- `γ • x ∈ C` (that number is at least one), and this integral is at most `μ C < ∞`.
  rintro ⟨C, hC, h_meets⟩
  set σ : Measure G := Γ.quotMeasure μ
  let E : Set (G × Γ) := (fun p : G × Γ ↦ p.2 • p.1) ⁻¹' C
  have h_one_le (x : G) : 1 ≤ count (Prod.mk x ⁻¹' E) := by
    obtain ⟨γ, hγ, hγC⟩ := h_meets x
    have h_mem : (⟨γ, hγ⟩ : Γ) ∈ Prod.mk x ⁻¹' E := hγC
    exact (le_tsum _ ⟨⟨γ, hγ⟩, h_mem⟩).trans le_count_apply
  constructor
  calc σ univ = ∫⁻ _, 1 ∂σ := lintegral_one.symm
    _ ≤ ∫⁻ x, count (Prod.mk x ⁻¹' E) ∂σ := lintegral_mono h_one_le
    _ = σ.prod count E := (prod_apply (hC.measurableSet.preimage (by fun_prop))).symm
    -- unfolding: `(x, γ) ↦ γ • x` carries the product measure to `μ`
    _ ≤ μ C := measurePreserving_orbitMeasure.measure_preimage_le C
    _ < ⊤ := hC.measure_lt_top

omit [T2Space G] in
/-- If the left Haar measure `μ` is also right invariant, every s-finite right invariant measure
is `d • μ` for some `d` in `[0, ∞]`. -/
lemma exists_eq_smul_haar [μ.IsMulRightInvariant] {ν : Measure G} [SFinite ν]
    (_hν : ν.IsMulRightInvariant) :
    ∃ d : ENNReal, ν = d • μ :=
  Measure.exists_eq_smul_of_isMulRightInvariant μ

end New

end Unimodular

namespace New

/-!
## The mean of a periodic function over a compact quotient

The mean of a periodic function on a topological abelian group `B` over a compact quotient `B ⧸ B₀`,
for the Haar probability measure. Functions stay on `B`; they are read on the quotient through
chosen representatives `q.out`.

* `New.quotMean_quotMean`: the mean may be computed in two steps, along a continuous homomorphism
  from a product `A × A'` onto `B`.
-/

section PeriodicMean
/- `B₀` and `A₀` are subgroups with compact quotient, `F` is a function on `B` and `φ` is a
homomorphism from `A` to `B`. -/
variable {B A : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  (B₀ : AddSubgroup B) [CompactSpace (B ⧸ B₀)]
  (F : B → ℂ) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  (A₀ : AddSubgroup A) [CompactSpace (A ⧸ A₀)] (φ : A →+ B)

/-- The property that a function F on a topological abelian group B is continuous and satisfies
F(γ+x)=F(x) for all γ in the subgroup B₀ and all x. -/
def IsContPeriodic : Prop := Continuous F ∧ ∀ γ ∈ B₀, ∀ x : B, F (γ + x) = F x

/-- The Borel σ-algebra on the quotient B/B₀ of a topological abelian group B by a subgroup B₀. -/
scoped instance IsDualFamily.quotMeasurableSpace : MeasurableSpace (B ⧸ B₀) := borel _

open IsDualFamily MeasureTheory QuotientAddGroup Function

instance : BorelSpace (B ⧸ B₀) := ⟨rfl⟩

instance : IsProbabilityMeasure (α := B ⧸ B₀) (Measure.addHaarMeasure ⊤) :=
  ⟨Measure.addHaarMeasure_self⟩

/-- The mean of a complex-valued function `F` over the compact quotient `B ⧸ B₀`. It is the integral
of `F q.out` against the Haar probability measure, where `q.out` is a chosen coset
representative. -/
noncomputable def quotMean : ℂ := ∫ q : B ⧸ B₀, F q.out ∂Measure.addHaarMeasure ⊤

/-- A bound for `F` bounds its mean, the measure being a probability measure. -/
lemma norm_quotMean_le {F : B → ℂ} {C : ℝ} (h : ∀ x : B, ‖F x‖ ≤ C) : ‖quotMean B₀ F‖ ≤ C := by
  simpa [quotMean] using norm_integral_le_of_norm_le_const (μ := .addHaarMeasure ⊤)
    (.of_forall fun q : B ⧸ B₀ ↦ h q.out)

variable {B₀ F}

@[simp]
lemma quotMean_const_mul (c : ℂ) (F : B → ℂ) :
    quotMean B₀ (fun x : B ↦ c * F x) = c * quotMean B₀ F :=
  integral_const_mul c _

@[simp]
lemma quotMean_const (c : ℂ) : quotMean B₀ (fun _ : B ↦ c) = c := by simp [quotMean]

variable (h : IsContPeriodic B₀ F)
include h

omit [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)] in
/-- A continuous `B₀`-periodic function takes at the chosen representative of the coset of `x`
the same value as at `x`. -/
lemma IsContPeriodic.apply_out_mk (x : B) :
    F (mk x : B ⧸ B₀).out = F x := by
  obtain ⟨γ, hγ⟩ : ∃ γ : B₀, (mk x : B ⧸ B₀).out = x + γ := mk_out_eq_add B₀ x
  rw [hγ, add_comm, h.2 γ γ.property x]

omit [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)] in
/-- A continuous `B₀`-periodic function, read at coset representatives, is continuous on
`B ⧸ B₀`. -/
lemma IsContPeriodic.continuous_out :
    Continuous fun q : B ⧸ B₀ ↦ F q.out := by
  -- the composite with the projection is `F`
  refine (isQuotientMap_mk B₀).continuous_iff.2 ?_
  simpa [comp_def, h.apply_out_mk] using h.1

/-- A continuous `B₀`-periodic function, read at coset representatives, is integrable on the
compact quotient `B ⧸ B₀`. -/
lemma IsContPeriodic.integrable_out :
    Integrable (fun q : B ⧸ B₀ ↦ F q.out) (Measure.addHaarMeasure ⊤) :=
  h.continuous_out.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- A translate of a continuous `B₀`-periodic function has the same mean over `B ⧸ B₀`. -/
lemma quotMean_translate (a : B) :
    quotMean B₀ (fun x : B ↦ F (x + a)) = quotMean B₀ F := by
  -- Haar measure on the quotient is invariant under translation by the class of `a`
  calc
    _ = ∫ q : B ⧸ B₀, F (q + a).out ∂.addHaarMeasure ⊤ := by simp [quotMean, ← h.apply_out_mk]
    _ = _ := integral_add_right_eq_self (fun q : B ⧸ B₀ ↦ F q.out) ↑a

/-- Let `φ : A × A' → B` be a continuous surjective homomorphism that sends `A₀ × A₁` into `B₀`; all
three quotients are compact and `A` is second countable. For `F` continuous and `B₀`-periodic, the
mean of `F (φ (a, a'))` over `A' ⧸ A₁` and then over `A ⧸ A₀` is the mean of `F` over `B ⧸ B₀`. -/
lemma quotMean_quotMean [SecondCountableTopology A] {A' : Type*}
    [AddCommGroup A'] [TopologicalSpace A'] [IsTopologicalAddGroup A'] (A₁ : AddSubgroup A')
    [CompactSpace (A' ⧸ A₁)] (φ : A × A' →+ B) (hφ : Continuous φ)
    (h₀ : ∀ a ∈ A₀, ∀ b ∈ A₁, φ (a, b) ∈ B₀) (hs : Surjective φ) :
    quotMean A₀ (fun a : A ↦ quotMean A₁ fun b : A' ↦ F (φ (a, b))) = quotMean B₀ F := by
  -- `φ` induces a continuous surjective homomorphism `ψ` of the compact quotients, so `ψ`
  -- preserves the Haar probability measures; then Fubini.
  have h_le : A₀.prod A₁ ≤ B₀.comap φ := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    exact h₀ a ha b hb
  let ψ : (A ⧸ A₀) × (A' ⧸ A₁) →+ B ⧸ B₀ :=
    (map (A₀.prod A₁) B₀ φ h_le).comp (prodAddEquiv A₀ A₁).symm.toAddMonoidHom
  have hψ_mk (x : A × A') : (φ x : B ⧸ B₀) = ψ (x.1, x.2) := rfl
  -- continuity of a map on a quotient is tested after composing with the projection
  have hψ_cont : Continuous ψ :=
    (isOpenQuotientMap_mk.prodMap isOpenQuotientMap_mk).continuous_comp_iff.1
      (continuous_mk.comp hφ)
  have hψ_surj : Surjective ψ := fun q ↦ by
    obtain ⟨x, hx⟩ := (mk_surjective.comp hs) q
    exact ⟨(x.1, x.2), (hψ_mk x).symm.trans hx⟩
  have hψ_preserving : MeasurePreserving ψ
      ((Measure.addHaarMeasure ⊤).prod (.addHaarMeasure ⊤)) (.addHaarMeasure ⊤) :=
    ψ.measurePreserving hψ_cont hψ_surj (by simp)
  -- periodicity lets `F` be read at any representative
  have h_read (p : (A ⧸ A₀) × (A' ⧸ A₁)) : F (φ (p.1.out, p.2.out)) = F (ψ p).out := by
    rw [← h.apply_out_mk, hψ_mk]
    simp
  calc quotMean A₀ (fun a : A ↦ quotMean A₁ fun b : A' ↦ F (φ (a, b)))
      = ∫ p : A ⧸ A₀, ∫ q : A' ⧸ A₁, F (ψ (p, q)).out ∂.addHaarMeasure ⊤ ∂.addHaarMeasure ⊤ := by
        simp only [quotMean, ← h_read]
    _ = quotMean B₀ F := (hψ_preserving.fubini h.integrable_out).2

/-- The mean of a continuous `B₀`-periodic function may be computed after pull-back along a
continuous surjective homomorphism `φ : A → B` that sends `A₀` into `B₀`. -/
lemma quotMean_comp (h₀ : ∀ a ∈ A₀, φ a ∈ B₀) (hs : Surjective φ)
    (hφ : Continuous φ := by
      simp
      fun_prop) :
    quotMean A₀ (fun a : A ↦ F (φ a)) = quotMean B₀ F := by
  -- `quotMean_quotMean` with the trivial group as first factor
  have h_surj : Surjective (φ.comp (AddMonoidHom.snd Unit A)) := hs.comp Prod.snd_surjective
  have h_two : quotMean (⊤ : AddSubgroup Unit) (fun _ : Unit ↦ quotMean A₀ fun a : A ↦ F (φ a)) =
      quotMean B₀ F :=
    quotMean_quotMean (A := Unit) ⊤ h A₀ (φ.comp (AddMonoidHom.snd Unit A)) hφ.snd'
      (fun _ _ ↦ h₀) h_surj
  -- the mean over the trivial quotient is evaluation of the constant
  rwa [quotMean_const] at h_two

end PeriodicMean

/-!
## The periodic mean as an average against the quotient measure

Let `B₀` be a discrete cocompact subgroup of a locally compact abelian group `B` with Haar measure
`μ`. The measure `B₀.quotMeasure μ` on `B`, assumed finite, plays the role of the restriction of
`μ` to a fundamental domain; its mass is the covolume of `B₀`.

* `New.average_quotMeasure_eq_quotMean`: the mean `New.quotMean` of a continuous periodic function
  over `B ⧸ B₀` is its average against `B₀.quotMeasure μ`.
-/

section PeriodicUnfolding

open MeasureTheory Measure QuotientAddGroup IsDualFamily

variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [MeasurableSpace B] [BorelSpace B] [PolishSpace B] [LocallyCompactSpace B] (B₀ : AddSubgroup B)
  (μ : Measure B) [CompactSpace (B ⧸ B₀)] [DiscreteTopology B₀] [μ.IsAddHaarMeasure]
  [IsFiniteMeasure (B₀.quotMeasure μ)]

/-- Here `B₀.quotMeasure μ` is μ weighted by a cutoff for the action of B₀, a measure on B that
computes integrals over B ⧸ B₀. `quotMean B₀ F` is the integral of F over B ⧸ B₀ against the Haar
probability measure. For B₀ discrete and cocompact in B, μ a Haar measure with `B₀.quotMeasure μ`
finite, and F continuous and B₀-periodic, the average of F against `B₀.quotMeasure μ` equals
`quotMean B₀ F`. -/
lemma average_quotMeasure_eq_quotMean {F : B → ℂ} (hF : IsContPeriodic B₀ F) :
    ⨍ x : B, F x ∂B₀.quotMeasure μ = quotMean B₀ F := by
  have h_mk : Measurable (mk : B → B ⧸ B₀) := continuous_mk.measurable
  -- The image `m` of `B₀.quotMeasure μ` in the quotient is translation invariant, because `μ` is:
  -- `identDistrib_addOrbitMeasure_comp` transports the distribution of an invariant function, here
  -- `mk`, along an equivariant measure preserving map, here the translation by `a`.
  set m : Measure (B ⧸ B₀) := (B₀.quotMeasure μ).map mk with hm
  have h_translate (a : B) :
      (B₀.quotMeasure μ).map (fun x : B ↦ (mk (a + x) : B ⧸ B₀)) = m := by
    have h_equiv (γ : B₀) (x : B) : a + (γ +ᵥ x) = γ +ᵥ (a + x) := add_left_comm a (γ : B) x
    exact (identDistrib_addOrbitMeasure_comp (.id (count : Measure B₀))
      (measurePreserving_add_left μ a) h_equiv (by simp) h_mk).map_eq
  have h_inv : m.IsAddLeftInvariant :=
    ⟨forall_mk.2 fun a ↦ (Measure.map_map (measurable_const_add _) h_mk).trans (h_translate a)⟩
  -- So it is the Haar probability measure times the total mass of `B₀.quotMeasure μ`.
  have h_haar : m = (B₀.quotMeasure μ) Set.univ • addHaarMeasure ⊤ := by
    simpa [hm, h_mk, -withDensity_apply] using addHaarMeasure_unique m ⊤
  have h_integral : ∫ x : B, F x ∂B₀.quotMeasure μ =
      (B₀.quotMeasure μ).real Set.univ • quotMean B₀ F :=
    calc ∫ x : B, F x ∂B₀.quotMeasure μ = ∫ x : B, F (mk x : B ⧸ B₀).out ∂B₀.quotMeasure μ := by
          simp only [hF.apply_out_mk]
      _ = ∫ q : B ⧸ B₀, F q.out ∂m := (integral_map h_mk.aemeasurable
          hF.continuous_out.aestronglyMeasurable).symm
      _ = (B₀.quotMeasure μ).real Set.univ • quotMean B₀ F := by
          rw [h_haar, integral_smul_measure, ← real_def, quotMean]
  -- The mass is finite and not zero, and the average divides by it.
  rw [average_eq, h_integral, inv_smul_smul₀ measureReal_univ_ne_zero]

/-- Unfolding: if `F` is integrable on `B` and `G x = ∑_{γ ∈ B₀} F (γ + x)` converges everywhere
and is continuous and `B₀`-periodic, then the mean of `G` over `B ⧸ B₀` is `∫ F dμ` divided by the
covolume of `B₀` (the mass of `B₀.quotMeasure μ`). -/
lemma quotMean_tsum_eq_integral {F G : B → ℂ} (hF : Integrable F μ) (hG : IsContPeriodic B₀ G)
    (h_sum : ∀ x : B, HasSum (fun γ : B₀ ↦ (F (γ +ᵥ x) : ℂ)) (G x)) :
    quotMean B₀ G = ((B₀.quotMeasure μ).real Set.univ)⁻¹ • ∫ x : B, F x ∂μ := by
  -- Average `G` against `B₀.quotMeasure μ` and unfold `∫ F` into the sums over `B₀`.
  have h_unfold : ∫ x : B, G x ∂B₀.quotMeasure μ = ∫ x : B, F x ∂μ := by
    simpa only [fun x ↦ (h_sum x).tsum_eq] using
      ((measurePreserving_addOrbitMeasure (ν := (count : Measure B₀))).integral_tsum hF).2
  rw [← average_quotMeasure_eq_quotMean B₀ μ hG, average_eq, h_unfold]

end PeriodicUnfolding

end New
