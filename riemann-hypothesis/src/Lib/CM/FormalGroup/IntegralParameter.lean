module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.PiTensorProduct
public import TauCeti.RingTheory.PowerSeries.CongruencePart
import TauCeti.RingTheory.PowerSeries.Cubic.Basic
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.LubinTateEquation.Basic
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
public import Lib.General.Algebra.IntegralPowerSeries
public import Lib.CM.Sigma.Basic
import Lib.CM.Integrality.TorsionValues

/-!
# Integral series rings 𝔬[[T]], congruence parts of power series, a functional equation

Let `𝔬` (`New.valRingCp p`) be the valuation ring of `ℂ_[p]`, and let `𝔬[[X]]` be the range of the
inclusion `New.seriesToCp` into `ℂ_[p]⟦X⟧`. For a series `T = X + ⋯`, the file studies the ring
`𝔬[[T]]` of integral series in `T`. For the coordinate `y` of a CM curve, it shows that `𝔬[[y]]`
contains `x` and is stable under `d/dz`. It then treats the part of a series in the degrees of one
class mod `m`, and the integrality of the solutions of a functional equation `Y(π z) = π G(Y)`.

## Main definitions and results

* `New.IsSeriesGenerator A T`: the series `T = X + ⋯` generates `A`, that is, `A = 𝔬[[T]]`. Such a
  ring is closed under integral scalars. It is closed under `f ↦ f(a X)` when it contains `T(a X)`.
  Its elements whose constant term has norm `1` are invertible. Any series `f = X + ⋯` in `A`
  generates it too (`New.IsSeriesGenerator.of_mem`).
* `New.CMLattice.integralSeriesRing C`: the ring `𝔬[[y]]`. Here `y` (`New.CMLattice.translatedY`)
  and `x` (`New.CMLattice.translatedX`) are the coordinates of the CM curve `y² + a₁ x y = x³ + x`.
  `New.taylorVia ιₚ f` is the Taylor series of `f` at `0` with the p-adic place `ιₚ : ℂ →+* ℂ_[p]`
  applied to the coefficients.
* `New.CMLattice.taylorVia_translatedX_mem_integralSeriesRing`,
  `New.CMLattice.derivative_mem_integralSeriesRing`: `𝔬[[y]]` contains `x` and is stable under
  `d/dz`.
* `PowerSeries.congruencePart_eq_sum` expresses the part in degrees `≡ r` mod `m` as a mean over
  the `m`-th roots of unity for `m ≠ 0`. By `PowerSeries.congruencePart_subst`, taking this part
  commutes with substituting a series `T` with `T(0) = 0` supported in degrees `≡ 1` mod `m`.
* `New.exists_seriesToCp_eq_of_rescale_eq`: for `0 < |π| < 1`, `q > 1` and `E` integral of order at
  least two, a solution `Y = z + ⋯` of `Y(π z) / π = Y - Y ^ q + π E(Y)` is integral, by induction
  on the degree (`New.mem_range_seriesToCp_of_rescale_eq_X_sub_X_pow`), and `Y - Y ^ q ≡ z` modulo
  `π` (`New.C_dvd_sub_pow_sub_X_of_rescale_eq`).
* `New.dvd_coeff_sub_of_C_dvd_sub_pow_sub_X`: let `π` divide `p` and `q > 1` a power
  of `p`. If `Y(0) = 0` and `Y - Y ^ q ≡ z` modulo `π`, then `Y ≡ ∑ z ^ q ^ j` modulo `π`.

Notions from other files:
* `New.CMLattice d`: a lattice `Λ` stable under the integers of `ℚ(√-d)`, with a point `t` of order
  two modulo `Λ` such that `ω t`, `ω̄ t ∉ Λ` for `ω = (1 + √-d) / 2`, scaled so that `℘''(t) = 2`,
  and a square root `a₁` of `12 ℘(t)`.
* `New.PrimeSevenModEight d`: the number `d` is a prime congruent to `7` modulo `8`.

## Relation to the literature

Known result: elementary facts on power series; the induction is that of the functional equation of
a Lubin–Tate group. Source: Lubin–Tate, Formal complex multiplication in local fields.

The statements on the CM curve use only that `a₁` is integral; `x ∈ 𝔬[[y]]` is Hensel's lemma for
the cubic.
-/

@[expose] public section

/-! ## Rings of integral series in a generating parameter -/

section IntegralParameter

open PowerSeries WithPiTopology

attribute [local simp] PowerSeries.constantCoeff_subst_of_constantCoeff_zero'

namespace New

variable {p : ℕ} [Fact p.Prime]

/-- The embedding `seriesToCp` coincides with `PowerSeries.map` along the inclusion. -/
lemma seriesToCp_eq_map (g : (valRingCp p)⟦X⟧) :
    seriesToCp g = PowerSeries.map (valRingCp p).subtype g := rfl

/-- The `n`-th power series coefficient commutes with the embedding `seriesToCp`. -/
lemma coeff_seriesToCp (n : ℕ) (g : (valRingCp p)⟦X⟧) :
    coeff n (seriesToCp g) = (coeff n g : valRingCp p) := rfl

/-- The constant coefficient of `seriesToCp g` is the coercion of `constantCoeff g`. -/
lemma constantCoeff_seriesToCp (g : (valRingCp p)⟦X⟧) :
    constantCoeff (seriesToCp g) = (constantCoeff g : valRingCp p) := rfl

/-- The derivative of `seriesToCp g` is `seriesToCp` of the derivative of `g`. -/
lemma derivative_seriesToCp (g : (valRingCp p)⟦X⟧) :
    d⁄dX (seriesToCp g) = seriesToCp (d⁄dX g) :=
  PowerSeries.derivative_map g (valRingCp p).subtype

/-- The series `T = X + ⋯` generates the subring `A` of `ℂ_[p]⟦X⟧`: `A = 𝔬[[T]]` consists exactly
of the `g(T)` with `g` a series over the valuation ring `𝔬` of `ℂ_[p]`. -/
structure IsSeriesGenerator (A : Subring ℂ_[p]⟦X⟧) (T : ℂ_[p]⟦X⟧) : Prop where
  /-- The constant term of `T` is `0`. -/
  constantCoeff_eq_zero : constantCoeff T = 0
  /-- The linear coefficient of `T` is `1`. -/
  coeff_one : coeff 1 T = 1
  /-- The elements of `A` are the series `g(T)` with `g` integral. -/
  mem_iff (f : ℂ_[p]⟦X⟧) : f ∈ A ↔ ∃ g : (valRingCp p)⟦X⟧, f = subst T (seriesToCp g)

/-- For integral series `F`, `G` and a series `T` with `F(0) = T(0) = 0`, the composite `G ∘ F`
formed over `𝔬` satisfies `(G ∘ F)(T) = G(F(T))`. -/
lemma subst_seriesToCp_subst {T : ℂ_[p]⟦X⟧} (hT₀ : constantCoeff T = 0) {F : (valRingCp p)⟦X⟧}
    (hF₀ : constantCoeff F = 0) (G : (valRingCp p)⟦X⟧) :
    subst T (seriesToCp (subst F G)) = subst (subst T (seriesToCp F)) (seriesToCp G) := by
  rw [map_subst (.of_constantCoeff_zero' hF₀), ← seriesToCp_eq_map, subst_comp_subst_apply
    (.of_constantCoeff_zero' (by simp [constantCoeff_seriesToCp, hF₀]))
    (.of_constantCoeff_zero' hT₀)]

/-- If `T` may be substituted into series, the substitution `f ↦ f(T)` is continuous for the
topology of coefficientwise convergence. -/
@[fun_prop]
lemma continuous_subst {T : ℂ_[p]⟦X⟧} (hT : HasSubst T) :
    Continuous (subst T : ℂ_[p]⟦X⟧ → ℂ_[p]⟦X⟧) :=
  continuous_id.powerSeries_subst continuous_const fun _ ↦ isNilpotent_iff_eq_zero.mp hT

namespace IsSeriesGenerator

variable {B : Subring ℂ_[p]⟦X⟧} {T : ℂ_[p]⟦X⟧}

/-! ### Properties of `𝔬[[T]]` -/

/-- The ambient change of parameter attached to a generator `T = X + ⋯`. -/
private noncomputable def coordinate (hB : IsSeriesGenerator B T) :
    TauCeti.FormalCoordinate ℂ_[p] :=
  ⟨T, hB.constantCoeff_eq_zero, by simp [hB.coeff_one]⟩

/-- Let `B = 𝔬[[T]]`, with `𝔬` the valuation ring of `ℂ_[p]`. The generator `T` has a
compositional inverse `Z`, and `f ∈ B` exactly when `f(Z)` has integral coefficients. -/
lemma exists_subst_inverse (hB : IsSeriesGenerator B T) :
    ∃ Z : ℂ_[p]⟦X⟧,
      constantCoeff Z = 0 ∧
      subst Z T = X ∧
      subst T Z = X ∧
      ∀ {f : ℂ_[p]⟦X⟧}, f ∈ B ↔ subst Z f ∈ seriesToCp.range := by
  -- `Z` is the compositional inverse of `T`, so `f = g(T)` if and only if `f(Z) = g`.
  let φ := hB.coordinate
  let Z : ℂ_[p]⟦X⟧ := φ⁻¹.toPowerSeries
  have hZT : subst Z T = X := φ.toPowerSeries_mul_inv
  have hTZ : subst T Z = X := φ.toPowerSeries_inv_mul
  refine ⟨Z, φ⁻¹.constantCoeff_toPowerSeries, hZT, hTZ, fun {f} ↦ ?_⟩
  refine (hB.mem_iff f).trans (exists_congr fun g ↦ ?_)
  simpa [Z, φ, coordinate] using
    eq_comm.trans (φ.substAlgEquiv.eq_symm_apply (x := f) (y := seriesToCp g)).symm

/-- If `T` generates `B` in the sense of `IsSeriesGenerator`, then `T` lies in `B`. -/
lemma generator_mem (hB : IsSeriesGenerator B T) : T ∈ B := by
  exact (hB.mem_iff T).2
    ⟨X, by simp [seriesToCp_eq_map, subst_X (.of_constantCoeff_zero' hB.constantCoeff_eq_zero)]⟩

/-- Let `B = 𝔬[[T]]` be the ring of series in `T` over the valuation ring `𝔬` of `ℂ_[p]`. If
`c` has norm at most one and `f ∈ B`, then `c • f ∈ B`. -/
lemma smul_mem (hB : IsSeriesGenerator B T) {c : ℂ_[p]} {f : ℂ_[p]⟦X⟧} (hc : ‖c‖ ≤ 1)
    (hf : f ∈ B) : c • f ∈ B := by
  -- After substituting the inverse `Z` of `T`, membership is a norm bound on each coefficient.
  obtain ⟨Z, hZ₀, -, -, h_mem⟩ := hB.exists_subst_inverse
  rw [h_mem, mem_range_seriesToCp] at hf ⊢
  intro n
  rw [subst_smul (.of_constantCoeff_zero' hZ₀), coeff_smul, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hf n)


/-- If `T` generates `B` in the sense of `IsSeriesGenerator`, then the linear coefficient of every
`f ∈ B` has norm at most one. -/
lemma norm_coeff_one_le_one (hB : IsSeriesGenerator B T) {f : ℂ_[p]⟦X⟧} (hf : f ∈ B) :
    ‖f.coeff 1‖ ≤ 1 := by
  -- The linear coefficient of `f = g(T)` is that of the integral series `g`, as `T = X + ⋯`.
  obtain ⟨g, rfl⟩ := (hB.mem_iff f).1 hf
  simpa [coeff_one_subst hB.constantCoeff_eq_zero, hB.coeff_one] using
    mem_range_seriesToCp.1 ⟨g, rfl⟩ 1


/-- Let `B = 𝔬[[T]]` be the ring of series in `T` over the valuation ring `𝔬` of `ℂ_[p]`. Any
`f = X + ⋯` in `B` generates the same ring: `𝔬[[f]] = B`. -/
lemma of_mem (hB : IsSeriesGenerator B T) {f : ℂ_[p]⟦X⟧} (hf : f ∈ B) (hf₀ : f.constantCoeff = 0)
    (hf₁ : f.coeff 1 = 1) : IsSeriesGenerator B f := by
  -- Write `f = F(T)` with `F` integral. As `T = X + ⋯`, also `F = X + ⋯`, so `F` has a
  -- compositional inverse over `𝔬` and substituting `F` is onto: every `G(T)` is some `G'(f)`.
  have hT₀ : constantCoeff T = 0 := hB.constantCoeff_eq_zero
  obtain ⟨F, rfl⟩ := (hB.mem_iff f).1 hf
  have hF₀ : constantCoeff F = 0 := by simpa [hT₀, constantCoeff_seriesToCp] using hf₀
  have hF₁ : coeff 1 F = 1 := by
    simpa [coeff_one_subst hT₀, hB.coeff_one, coeff_seriesToCp] using hf₁
  let φ : TauCeti.FormalCoordinate (valRingCp p) := ⟨F, hF₀, by simp [hF₁]⟩
  have h_surj : (subst F : (valRingCp p)⟦X⟧ → (valRingCp p)⟦X⟧).Surjective := by
    simpa [Function.Surjective, φ] using φ.substAlgEquiv.surjective
  refine ⟨hf₀, hf₁, fun _ ↦ ?_⟩
  rw [hB.mem_iff, h_surj.exists]
  simp only [subst_seriesToCp_subst hT₀ hF₀]

/-- An element of `B = 𝔬[[T]]`, the ring of series in `T` over the valuation ring `𝔬` of `ℂ_[p]`,
whose constant term has norm `1` is invertible in `B`. -/
lemma exists_mul_eq_one (hB : IsSeriesGenerator B T) {f : ℂ_[p]⟦X⟧} (hf : f ∈ B)
    (h_norm : ‖f.constantCoeff‖ = 1) : ∃ v ∈ B, f * v = 1 := by
  -- Write `f = g(T)`; the constant term of `g` is a unit of the valuation ring, so `g` is a unit.
  have hT₀ : constantCoeff T = 0 := hB.constantCoeff_eq_zero
  obtain ⟨g, rfl⟩ := (hB.mem_iff f).1 hf
  have hg₀ : IsUnit (constantCoeff g) := by simpa [hT₀, constantCoeff_seriesToCp] using h_norm
  obtain ⟨v, hv : g * v = 1⟩ := (isUnit_iff_constantCoeff.2 hg₀).exists_right_inv
  refine ⟨subst T (seriesToCp v), (hB.mem_iff _).2 ⟨v, rfl⟩, ?_⟩
  simp [← coe_substAlgHom (.of_constantCoeff_zero' hT₀), ← map_mul, hv]

/-- Let `B = 𝒪[[T]]` (`IsSeriesGenerator B T`: `T = X + ⋯` and `B` is the ring of all integral
series in `T`), let `f` be a series with integral coefficients (an element of the range of
`seriesToCp`) and `h ∈ B` without constant term. Then `f(h) ∈ B`. -/
lemma subst_mem (hB : IsSeriesGenerator B T)
    {f h : ℂ_[p]⟦X⟧} (hf : f ∈ seriesToCp.range) (hh : h ∈ B) (hh_zero : constantCoeff h = 0) :
    f.subst h ∈ B := by
  obtain ⟨G, rfl⟩ : ∃ G : (valRingCp p)⟦X⟧, seriesToCp G = f := hf
  obtain ⟨F, rfl⟩ := (hB.mem_iff h).1 hh
  have hF : constantCoeff F = 0 := by
    simpa [constantCoeff_subst_of_constantCoeff_zero' hB.constantCoeff_eq_zero,
      constantCoeff_seriesToCp] using hh_zero
  exact (hB.mem_iff _).2 ⟨G.subst F, (subst_seriesToCp_subst hB.constantCoeff_eq_zero hF G).symm⟩

/-- Let `B = 𝔬[[T]]` be the ring of series in `T` over the valuation ring `𝔬` of `ℂ_[p]`. If
`T(a X)` lies in `B`, then `B` is stable under `f ↦ f(a X)`. -/
lemma rescale_mem (hB : IsSeriesGenerator B T) {a : ℂ_[p]} {f : ℂ_[p]⟦X⟧} (hT : rescale a T ∈ B)
    (hf : f ∈ B) : rescale a f ∈ B := by
  -- Write `f = g(T)` with `g` integral, then substitute `T(a X)` into `g`.
  obtain ⟨g, rfl⟩ := (hB.mem_iff f).1 hf
  rw [rescale_subst hB.constantCoeff_eq_zero]
  exact hB.subst_mem ⟨g, rfl⟩ hT (by simp [hB.constantCoeff_eq_zero])

end IsSeriesGenerator

namespace CMLattice

variable {d : ℕ} (C : CMLattice d) [PadicPlace p]

/-! ### The ring `𝔬[[y]]` of a CM curve -/

/-- The subring `𝔬[[y]]` of `ℂ_[p]⟦X⟧` of integral power series in the Taylor series of the
coordinate `y = C.translatedY`, with the `p`-adic place `ιₚ` applied to its coefficients. -/
noncomputable def integralSeriesRing : Subring ℂ_[p]⟦X⟧ :=
  ((substAlgHom (a := taylorVia ιₚ C.translatedY)
    (.of_constantCoeff_zero' (by simp))).toRingHom.comp (seriesToCp (p := p))).range

/-- The elements of `𝔬[[y]]` are the series `g(y)` with `g` integral. -/
lemma mem_integralSeriesRing {f : ℂ_[p]⟦X⟧} : f ∈ C.integralSeriesRing ↔
    ∃ g : (valRingCp p)⟦X⟧, f = subst (taylorVia ιₚ C.translatedY) (seriesToCp g) := by
  simp [integralSeriesRing, eq_comm, coe_substAlgHom]

/-- The Taylor series of `y = C.translatedY` in `ℂ_[p]⟦X⟧` begins with `X` and generates
`𝔬[[y]]`. -/
lemma isSeriesGenerator_translatedY :
    IsSeriesGenerator C.integralSeriesRing (taylorVia ιₚ C.translatedY) where
  constantCoeff_eq_zero := by simp
  coeff_one := by simp
  mem_iff _ := C.mem_integralSeriesRing

variable [PrimeSevenModEight d]

/-- For a `CMLattice` `C`, consisting of a lattice `Λ`, a point `t` of order two modulo `Λ` and `a₁`
with `a₁² = 12 ℘(t)`, let `x(z) = ℘(z + t) − ℘(t)` be `C.translatedX` and `y = C.translatedY` the
companion coordinate, with Taylor series `y = X + ⋯` and `y' = 1 + 3 x² - a₁ y`, so that `(x, y)`
lies on the CM curve `y² + a₁ x y = x³ + x`. Then the Taylor series of `x` at `z = 0`, with the
`p`-adic place `ιₚ` applied to its coefficients, lies in `C.integralSeriesRing`. That is, it is a
power series in the likewise expanded `y` with coefficients in the ring of integers `𝔬` of
`ℂ_[p]`. -/
lemma taylorVia_translatedX_mem_integralSeriesRing :
    taylorVia ιₚ C.translatedX ∈ C.integralSeriesRing := by
  let a₁ : valRingCp p := ⟨ιₚ C.a₁, C.norm_a₁_le_one⟩
  obtain ⟨g, _, _, hg⟩ := (valRingCp p).subtype.exists_map_subst_eq_of_cubic_series a₁
    (x := taylorVia ιₚ C.translatedX) (y := taylorVia ιₚ C.translatedY)
    (by simp [translatedX]) (by simp) (C.taylorVia_curve_eq ιₚ)
  exact C.mem_integralSeriesRing.2 ⟨g, hg.symm⟩

/-- For a `CMLattice` `C` (a lattice `Λ` with a point `t` of order two modulo `Λ`), let
`y = C.translatedY` be the `y`-coordinate of the CM curve `y² + a₁ x y = x³ + x`, where
`x(z) = ℘(z + t) − ℘(t)`. Expand `y` at `z = 0` and apply the `p`-adic place `ιₚ` to its
coefficients to get a series in `ℂ_[p]⟦X⟧`. The ring `C.integralSeriesRing` is the ring `𝔬[[y]]` of
power series in this `y` with coefficients in the ring of integers `𝔬` of `ℂ_[p]`. This ring is
stable under the derivative `d/dz`. -/
lemma derivative_mem_integralSeriesRing {f : ℂ_[p]⟦X⟧} (hf : f ∈ C.integralSeriesRing) :
    d⁄dX f ∈ C.integralSeriesRing := by
  obtain ⟨g, rfl⟩ := C.mem_integralSeriesRing.1 hf
  have hy := C.isSeriesGenerator_translatedY (p := p)
  -- Chain rule: `(g ∘ y)' = (g' ∘ y) y'` with `g'` integral and `y' = 1 + 3 x² - a₁ y`.
  rw [derivative_subst (.of_constantCoeff_zero' hy.constantCoeff_eq_zero), derivative_seriesToCp,
    derivative_taylorVia_translatedY, ← smul_eq_C_mul]
  refine mul_mem (C.mem_integralSeriesRing.2 ⟨d⁄dX g, rfl⟩) (sub_mem ?_ ?_)
  · exact add_mem (one_mem _)
      (mul_mem (ofNat_mem _ 3) (pow_mem C.taylorVia_translatedX_mem_integralSeriesRing 2))
  · exact hy.smul_mem C.norm_a₁_le_one hy.generator_mem

end CMLattice

end New

end IntegralParameter

/-! ## Congruence parts and integral solutions of a functional equation -/

section SeriesParts

open PowerSeries Finset

namespace New

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {f T : ℂ_[p]⟦X⟧}

/-- The embedding `seriesToCp` of series over the valuation ring of `ℂ_[p]` into `ℂ_[p]⟦X⟧` is
injective. -/
lemma seriesToCp_injective : Function.Injective (seriesToCp : (valRingCp p)⟦X⟧ → ℂ_[p]⟦X⟧) :=
  PowerSeries.map_injective (valRingCp p).subtype Subtype.coe_injective

/-- If `T` generates `B`, that is `B = 𝔬[[T]]` with `T = X + ⋯`, then `f ↦ f(T)` is injective. -/
lemma IsSeriesGenerator.subst_injective {T : ℂ_[p]⟦X⟧} {B : Subring ℂ_[p]⟦X⟧}
    (hT : IsSeriesGenerator B T) : (subst T : ℂ_[p]⟦X⟧ → ℂ_[p]⟦X⟧).Injective := by
  simpa [Function.Injective, IsSeriesGenerator.coordinate] using
    hT.coordinate.substAlgEquiv.injective

variable (p) in
/-- The ring of the power series whose coefficients in degrees below `n` are integral. -/
def integralBelow (n : ℕ) : Subring ℂ_[p]⟦X⟧ where
  carrier := {f : ℂ_[p]⟦X⟧ | ∀ k < n, coeff k f ∈ valRingCp p}
  zero_mem' k _ := by simp
  one_mem' k _ := by simp [coeff_one, apply_ite (· ∈ valRingCp p)]
  add_mem' hf hg k hk := by simpa using add_mem (hf k hk) (hg k hk)
  neg_mem' hf k hk := by simpa using hf k hk
  mul_mem' hf hg k hk := by
    rw [coeff_mul]
    refine sum_mem fun ⟨i, j⟩ hij ↦ ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    exact mul_mem (hf i (by omega)) (hg j (by omega))

/-- A series lies in `integralBelow p n` if and only if its coefficients in degrees below `n` have
norm at most one. -/
lemma mem_integralBelow : f ∈ integralBelow p n ↔ ∀ k < n, ‖coeff k f‖ ≤ 1 := Iff.rfl

/-- For `T : ℂ_[p]⟦X⟧` and `n : ℕ`: if `T(0) = 0`, the coefficients of `T` in degrees below `n` have
norm at most one and `g` is a series over the valuation ring of `ℂ_[p]`, then the coefficients of
`g(T)` in degrees below `n` have norm at most one. -/
lemma subst_seriesToCp_mem_integralBelow (hT₀ : constantCoeff T = 0) (hT : T ∈ integralBelow p n)
    (g : (valRingCp p)⟦X⟧) : subst T (seriesToCp g) ∈ integralBelow p n := by
  intro k hk
  rw [coeff_subst' (.of_constantCoeff_zero' hT₀)]
  exact finsum_induction (· ∈ valRingCp p) (zero_mem _) (fun _ _ ↦ add_mem)
    fun i ↦ mul_mem (SetLike.coe_mem (coeff i g)) (pow_mem hT i k hk)

/-- Let `0 < |π| < 1` and let `G = z + ⋯` be a series over the valuation ring of `ℂ_[p]`, which
`seriesToCp` maps to `ℂ_[p]⟦X⟧`. A series `Y = z + ⋯` with `Y(π z) = π G(Y)` has coefficients in
the valuation ring, that is, lies in the range of `seriesToCp`. -/
lemma mem_range_seriesToCp_of_rescale_eq {π : ℂ_[p]} (hπ₀ : π ≠ 0) (hπ : ‖π‖ < 1) {Y : ℂ_[p]⟦X⟧}
    (hY₀ : constantCoeff Y = 0) (hY₁ : coeff 1 Y = 1) {G : (valRingCp p)⟦X⟧} (hG : X ^ 2 ∣ G - X)
    (h_rescale : rescale π Y = π • subst Y (seriesToCp G)) : Y ∈ seriesToCp.range := by
  have hG₁ : coeff 1 G = 1 := by simpa [sub_eq_zero] using X_pow_dvd_iff.1 hG 1 (by omega)
  have hπ_max : (⟨π, hπ.le⟩ : valRingCp p) ∈ IsLocalRing.maximalIdeal (valRingCp p) := by
    simp [IsLocalRing.mem_maximalIdeal, isUnit_integer_iff_norm_eq_one, hπ.ne]
  have h_subst : subst Y (seriesToCp G) = G.subst Y := by
    ext n; simp [coeff_subst' (.of_constantCoeff_zero' hY₀), Algebra.smul_def, coeff_seriesToCp]
  refine mem_range_seriesToCp.2 fun n ↦ ?_
  obtain ⟨c, hc⟩ := coeff_mem_range_of_rescale_eq_smul_subst hπ_max (IsRegular.of_ne_zero hπ₀).left
    hG₁ hY₀ ⟨1, by simp [hY₁]⟩ (h_subst ▸ h_rescale) n
  exact hc ▸ c.prop

/-- The integral remainder series `E` in `g(ϖ z) = ϖ π (z - z ^ (1 + m) + π E)`, whose
coefficient in degree `n > 1 + m` is `coeff n g * (-b₁⁻¹) ^ ((n - 1) / m) * π ^ ((n - 1) / m - 2)`
and `0` in degrees `≤ 1 + m`. -/
private noncomputable def rescaleRemainder (m : ℕ) (π : valRingCp p) (b₁ : (valRingCp p)ˣ)
    (g : (valRingCp p)⟦X⟧) : (valRingCp p)⟦X⟧ :=
  mk fun n : ℕ ↦ if 1 + m < n then
    coeff n g * (-b₁⁻¹) ^ ((n - 1) / m) * π ^ ((n - 1) / m - 2) else 0

/-- Degree-by-degree coefficient identity matching `rescale ϖ (seriesToCp g)` with
`(ϖ * π) • seriesToCp (X - X ^ (1 + m) + C π * rescaleRemainder m π b₁ g)`. -/
private lemma coeff_rescale_eq_rescaleRemainder {m : ℕ} (hm : m ≠ 0) {π : valRingCp p}
    (hπ₀ : π ≠ 0) {g : (valRingCp p)⟦X⟧}
    (h_degree : ∀ n : ℕ, coeff n g ≠ 0 → ∃ i : ℕ, n = 1 + i * m)
    (hg₁ : coeff 1 g = π) {b₁ : (valRingCp p)ˣ} (hb₁ : coeff (1 + m) g = b₁) {ϖ : ℂ_[p]}
    (hϖ : ϖ ^ m = (π * -b₁⁻¹ : valRingCp p)) (n : ℕ) :
    ϖ ^ n * coeff n g = ϖ * π * ((if n = 1 then 1 else 0) -
      (if n = 1 + m then 1 else 0) +
        (π * coeff n (rescaleRemainder m π b₁ g) : valRingCp p)) := by
  rw [rescaleRemainder, coeff_mk]
  by_cases hn : coeff n g = 0
  · have hn₁ : n ≠ 1 := fun h ↦ hπ₀ (by rw [← hg₁, ← h, hn])
    have hn₂ : n ≠ 1 + m := fun h ↦ b₁.ne_zero (by rw [← hb₁, ← h, hn])
    simp [hn, hn₁, hn₂]
  obtain ⟨i, rfl⟩ := h_degree n hn
  rw [pow_add, pow_mul', hϖ, Nat.add_sub_cancel_left, Nat.mul_div_cancel i hm.bot_lt]
  rcases i with _ | _ | i
  · -- Degree one.
    simp [hg₁, hm]
  · -- Degree `1 + m`.
    have h_inv : ((b₁⁻¹ : (valRingCp p)ˣ) : ℂ_[p]) * b₁ = 1 := mod_cast b₁.inv_mul
    simp [hb₁, hm, mul_assoc, h_inv]
  · -- Degree `1 + (i + 2) m`, the only degrees in which `E` can be nonzero.
    have h_lt : 1 + m < 1 + (i + 1 + 1) * m := by nlinarith [hm.bot_lt]
    simp [h_lt, hm]
    ring

/-- Let `m ≠ 0` and let `π ≠ 0` lie in the valuation ring `𝔬` of `ℂ_[p]`. Let
`g = π z + b₁ z ^ (1 + m) + ∑_{i ≥ 2} bᵢ z ^ (1 + i m)` have coefficients in `𝔬`, with `b₁` a unit,
and let `ϖ ^ m = -π / b₁`. Then `g(ϖ z) = ϖ π (z - z ^ (1 + m) + π E)` for an integral series `E`
of order at least two. -/
lemma exists_rescale_eq_smul_X_sub_X_pow {m : ℕ} (hm : m ≠ 0) {π : valRingCp p} (hπ₀ : π ≠ 0)
    {g : (valRingCp p)⟦X⟧} (h_degree : ∀ n : ℕ, coeff n g ≠ 0 → ∃ i : ℕ, n = 1 + i * m)
    (hg₁ : coeff 1 g = π) {b₁ : (valRingCp p)ˣ} (hb₁ : coeff (1 + m) g = b₁) {ϖ : ℂ_[p]}
    (hϖ : ϖ ^ m = (π * -b₁⁻¹ : valRingCp p)) :
    ∃ E : (valRingCp p)⟦X⟧,
      X ^ 2 ∣ E ∧
      rescale ϖ (seriesToCp g) = (ϖ * π) • seriesToCp (X - X ^ (1 + m) + C π * E) := by
  refine ⟨rescaleRemainder m π b₁ g,
    X_pow_dvd_iff.2 fun n hn ↦ by rw [rescaleRemainder, coeff_mk, ite_eq_right (by omega)],
    ext fun n ↦ ?_⟩
  simp only [coeff_rescale, coeff_smul, coeff_seriesToCp, map_add, map_sub, coeff_X, coeff_X_pow,
    coeff_C_mul, smul_eq_mul]
  simpa [apply_ite (Subtype.val : valRingCp p → ℂ_[p])] using
    coeff_rescale_eq_rescaleRemainder hm hπ₀ h_degree hg₁ hb₁ hϖ n

/-- Let `π ≠ 0` be an element of a domain. If `S = z + ⋯` and
`S(π z) = π (S - S ^ q + π E(S))`, then `S - S ^ q ≡ z` modulo `π`. -/
lemma C_dvd_sub_pow_sub_X_of_rescale_eq {R : Type*} [CommRing R] [IsDomain R] {π : R}
    (hπ₀ : π ≠ 0) {q : ℕ} {E S : R⟦X⟧} (hS₀ : constantCoeff S = 0) (hS₁ : coeff 1 S = 1)
    (h_rescale : rescale π S = π • subst S (X - X ^ q + C π * E)) : C π ∣ S - S ^ q - X :=
  C_dvd_sub_pow_sub_X_of_rescale_eq_smul_subst (IsRegular.of_ne_zero hπ₀).left
    ⟨E, by ring⟩ hS₀ hS₁ h_rescale

section RescaleSubPow

variable {π : valRingCp p} (hπ₀ : π ≠ 0) (hπ : ‖(π : ℂ_[p])‖ < 1) {q : ℕ} (hq : 1 < q)
  {E : (valRingCp p)⟦X⟧} (hE : X ^ 2 ∣ E) {Y : ℂ_[p]⟦X⟧} (hY₀ : constantCoeff Y = 0)
  (hY₁ : coeff 1 Y = 1)
  (h_rescale : rescale (π : ℂ_[p]) Y = (π : ℂ_[p]) • subst Y (seriesToCp (X - X ^ q + C π * E)))
include hπ₀ hπ hq hE hY₀ hY₁ h_rescale

/-- Let `0 < |π| < 1`, `q > 1` and let `E` be integral of order at least two. A series `Y = z + ⋯`
with `Y(π z) / π = Y - Y ^ q + π E(Y)` is integral. -/
lemma mem_range_seriesToCp_of_rescale_eq_X_sub_X_pow : Y ∈ seriesToCp.range := by
  have h_order : X ^ 2 ∣ X - X ^ q + C π * E - X := by
    rw [show X - X ^ q + C π * E - X = C π * E - X ^ q by ring]
    exact (hE.mul_left _).sub (pow_dvd_pow X hq)
  exact mem_range_seriesToCp_of_rescale_eq (mod_cast hπ₀) hπ hY₀ hY₁ h_order h_rescale

/-- Let `0 < |π| < 1`, `q > 1` and let `E` be integral of order at least two. A series `Y = z + ⋯`
with `Y(π z) / π = Y - Y ^ q + π E(Y)` comes from an integral series `S`, and `S - S ^ q ≡ z`
modulo `π`. -/
lemma exists_seriesToCp_eq_of_rescale_eq :
    ∃ S : (valRingCp p)⟦X⟧, seriesToCp S = Y ∧ C π ∣ S - S ^ q - X := by
  obtain ⟨S, rfl⟩ : Y ∈ seriesToCp.range :=
    mem_range_seriesToCp_of_rescale_eq_X_sub_X_pow hπ₀ hπ hq hE hY₀ hY₁ h_rescale
  have hS₀ : constantCoeff S = 0 := by simpa [constantCoeff_seriesToCp] using hY₀
  have hS₁ : coeff 1 S = 1 := by simpa [coeff_seriesToCp] using hY₁
  -- The functional equation descends to `𝔬[[X]]`.
  have h_int : rescale π S = π • subst S (X - X ^ q + C π * E) := seriesToCp_injective <| by
    rwa [seriesToCp_smul, map_subst (.of_constantCoeff_zero' hS₀), seriesToCp_eq_map, ← rescale_map]
  exact ⟨S, rfl, C_dvd_sub_pow_sub_X_of_rescale_eq hπ₀ hS₀ hS₁ h_int⟩

end RescaleSubPow

open scoped Classical in
/-- If `π` divides `p`, `q = p ^ e` with `e ≠ 0`, `S(0) = 0` and
`S - S ^ q ≡ z` modulo `π`, then `S ≡ ∑ z ^ q ^ j` modulo `π`. -/
lemma dvd_coeff_sub_of_C_dvd_sub_pow_sub_X {R : Type*} [CommRing R] {π : R}
    (hπp : π ∣ p) {S : R⟦X⟧} {e : ℕ} (he : e ≠ 0) (hS₀ : constantCoeff S = 0)
    (hS : C π ∣ S - S ^ p ^ e - X) (n : ℕ) :
    π ∣ coeff n S - if ∃ j : ℕ, n = (p ^ e) ^ j then 1 else 0 := by
  obtain ⟨q, hq⟩ := C_dvd_sub_sumXPowPow_of_C_dvd_sub_pow_sub_X hπp he hS₀ hS
  exact ⟨coeff n q, by simpa [coeff_sumXPowPow, eq_comm] using congrArg (coeff n) hq⟩

end New

end SeriesParts
