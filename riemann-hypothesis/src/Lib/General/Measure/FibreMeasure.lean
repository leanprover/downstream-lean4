module

public import TauCeti.MeasureTheory.Measure.FiberMeasure
public import Lib.Speed

/-!
# Measures below a fibre measure

Let `π : X → B` be a map, `μ` a measure on `X` and `ν` a measure on `B`. For a submersion of
manifolds with smooth positive measures, the fibre measures `dμ / dν` on the fibres of `π` are
determined by two properties: integrating over the fibres and then against `ν` is integrating
against `μ`, and the fibre integrals of a continuous function of compact support are continuous on
`B`. This file does not construct them. Tau Ceti's `IsLeFiberMeasure` is the relation of being at
most the fibre measure over a point, with the usual operations on measures and maps. This file
gives two ways to get it, for a base measure that is positive on open sets and locally finite:

* `New.isLeFiberMeasure_of_coordinates`: a parametrisation `ψ t p` of a part of `X` with
  `π (ψ t p) = t` and a weight `w t p`, both continuous at `t = b` and dominated by `μ`, give such a
  measure.
* `New.isLeFiberMeasure_of_measurePreserving`: the same when a map `φ` carries `ν × ρ` to `μ` and
  `π (φ (t, p)) = t`.

## Relation to the literature

Fibre measures: Weil, Sur la formule de Siegel dans la théorie des groupes classiques, no. 6.
-/

@[expose] public section

namespace New

open MeasureTheory Measure Filter Topology Set ENNReal
open TauCeti (IsLeFiberMeasure)

variable {X B P : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace B]
  [MeasurableSpace B] [MeasurableSpace P] {μ : Measure X} {ν : Measure B} {π : X → B} {b : B}

/-- Let `(t, p) ↦ ψ t p`, for `t` in a neighbourhood `V` of `b`, parametrise a part of `X` so that
`π (ψ t p) = t` for almost every `p` with `w t p ≠ 0` and `μ` is at least `w t p dν(t) dρ(p)` there.
If `ψ` and `w` are continuous in `t` at `b` for almost every `p`, then the image of `w b p dρ(p)`
under `ψ b` is at most the fibre measure `dμ / dν` of `π` over `b`, in the sense of
`IsLeFiberMeasure`: a bound `C ν(S)` on the integrals over small `π ⁻¹' S` of a lower semicontinuous
`K ≥ 0` bounds its integral for this image by `C`. -/
theorem isLeFiberMeasure_of_coordinates [OpensMeasurableSpace X] [OpensMeasurableSpace B]
    [FirstCountableTopology B] [ν.IsOpenPosMeasure] [IsLocallyFiniteMeasure ν] {ρ : Measure P}
    {ψ : B → P → X} {w : B → P → ℝ≥0∞} {V : Set B} (hπ : Measurable π)
    (hψ : Measurable ψ.uncurry) (hw : Measurable w.uncurry) (hV : V ∈ 𝓝 b)
    (h_fibre : ∀ t ∈ V, ∀ᵐ p : P ∂ρ, w t p ≠ 0 → π (ψ t p) = t)
    (h_cont : ∀ᵐ p : P ∂ρ, ContinuousAt (ψ · p) b ∧ ContinuousAt (w · p) b)
    (h_le : ∀ K : X → ℝ≥0∞, Measurable K →
      ∫⁻ t : B in V, ∫⁻ p : P, w t p * K (ψ t p) ∂ρ ∂ν ≤ ∫⁻ x : X, K x ∂μ) :
    IsLeFiberMeasure μ ν π b ((ρ.withDensity (w b)).map (ψ b)) :=
  hπ.isLeFiberMeasure_of_coordinates (ν.finiteAt_nhds b) (fun _ ↦ hψ.of_uncurry_left)
    (fun _ ↦ hw.of_uncurry_left) hV h_fibre
    (h_cont.mono fun _ ⟨hψ_c, hw_c⟩ ↦ ⟨hψ_c, hw_c.lowerSemicontinuousAt⟩) h_le

/-- If `μ` is the image of `ν × ρ` under a map `φ`, continuous in the first variable at `b`, with
`π (φ (t, p)) = t`, then the image of `ρ` under `φ (b, ·)` is at most the fibre measure
`dμ / dν` of `π` over `b`, in the sense of `IsLeFiberMeasure`: a bound `C ν(S)` on the
integrals over small `π ⁻¹' S` of a lower semicontinuous `K ≥ 0` bounds its integral for this image
by `C`. -/
theorem isLeFiberMeasure_of_measurePreserving [OpensMeasurableSpace X] [OpensMeasurableSpace B]
    [FirstCountableTopology B] [ν.IsOpenPosMeasure] [IsLocallyFiniteMeasure ν] {ρ : Measure P}
    [SFinite ρ] {φ : B × P → X} (hφ : MeasurePreserving φ (ν.prod ρ) μ) (hπ : Measurable π)
    (h_fibre : ∀ (t : B) (p : P), π (φ (t, p)) = t)
    (h_cont : ∀ p : P, ContinuousAt (fun t : B ↦ φ (t, p)) b) :
    IsLeFiberMeasure μ ν π b (ρ.map fun p : P ↦ φ (b, p)) :=
  hφ.isLeFiberMeasure hπ (ν.finiteAt_nhds b) (fun t ↦ .of_forall (h_fibre t)) (.of_forall h_cont)

end New
