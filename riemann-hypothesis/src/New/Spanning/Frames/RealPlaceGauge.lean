module

import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Group.Convolution.Inv
public import New.Spanning.Frames.Correlations
public import Lib.DiscreteSeries.Bruhat.ComplexPlace
public import Lib.DiscreteSeries.Haar.GramFibre
import Lib.DiscreteSeries.Bessel.FrameFibre
import Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import Lib.DiscreteSeries.Bruhat.FloorFibre
public import Lib.DiscreteSeries.Haar.TotalMass -- shake: keep (needed public by an exposed definition)
public import Lib.General.Analysis.GaussianIntegral -- shake: keep (needed public by an exposed definition)

/-!
# Floor measures at the complex place: Haar measure and place datum

The group `New.Shape.G₁` is the unitary group of the complex form with basis `e_a`, `x_i` (`i : κ`),
`z`, `e*_a`. Here the `e_a, e*_a` are `ϱ` hyperbolic pairs, the `x_i` are orthonormal and
`h(z, z) = -1`. The filling argument at a place needs a place datum (`New.Floors.PlaceData`) and a
gauge (`New.Floors.Gauge`). A place datum consists of measures on the floors of a tower of
subgroups, a set of close pairs of vectors and a box; a gauge consists of sizes in which volumes are
bounded by powers of one constant. The place `ℂ` lies over a real place of the totally real field,
and the docstrings call it a real place.

The gauge construction (`New.Floors.RealPlaceSizes.gauge`), the Euclidean/induced lengths and depth
(`New.Floors.lengthAt`, `New.Floors.inducedLength`, `New.Floors.realDepth`), and the stable-product
and depth formulas (`New.Floors.RealPlaceSizes.stableProducts_eq`,
`New.Floors.RealPlaceSizes.depth_eq`) live in `New.Spanning.Frames.RealPlaceDepth`.

## Main definitions and results

* `New.Floors.ascConv_heisenbergMeasure_eq_besselHaar`: the convolution of the measures
  `New.Floors.Place.heisenbergMeasure` on the Heisenberg groups of the floors is
  `New.Shape.besselHaar`, Lebesgue measure in the free entries of the unipotent group
  `New.Shape.Form.besselU`. Both are invariant, and the Gaussian `New.Floors.dualColumnGaussian`
  fixes the constant.
* `New.Floors.RealPlaceSizes.complexData`: the place datum at `ℂ`.
* `New.Floors.RealPlaceSizes.haarRatio`,
  `New.Floors.RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul`: the product measure
  `New.Floors.PlaceData.groupMeasure` over all floors is a finite positive multiple of the Haar
  measure, and the multiple is bounded by a ratio of volumes `New.volU` of compact unitary groups.
  The bound (`New.Floors.RealPlaceSizes.inv_groupMeasure_le`) compares two descriptions of the fibre
  measure of the Gram map on tuples `(y_0, y*_0, …, y_(ϱ-1), y*_(ϱ-1), y_ϱ)`: by Haar measure, and
  by choosing the vectors in turn.

Notions from other files:
* `New.Floors.complexPlace`: The place `ℂ`: `τ = 1/2`, `δ = i/2`, `ν` the image of Lebesgue measure
  under `r ↦ r i`, modulus `‖x‖ ^ 2`, character `x ↦ exp (x - x̄)` and constant
  `kernelBound = π ^ 2`.
* `New.Floors.cellChart`: The chart of floor `l`: if `l = ϱ` and `c ≠ 0`, the boost with parameter
  `c / min 1 ‖c‖`; otherwise the Weyl element `floorWeyl l c`, which is `1` if `l ≥ ϱ` or `c = 0`.
* `New.Floors.cellLaw`: for floor l, the image of the measure with density `cellDensity 𝔰 l` on ℂ
  under `c ↦ (cellChart 𝔰 l c)⁻¹`; the chart is a Weyl element below the top floor ϱ.
* `New.Floors.PlaceData.floorMeasure`: the measure θ_l of floor l of place data; `groupMeasure` is
  𝖬 = (η_{ϱ+1} ∗ θ_{ϱ+1}) ∗ ⋯ ∗ (η₀ ∗ θ₀), with η_l = `Place.heisenbergMeasure l`.
* `New.LeGramFiber J E m`: the law of `g E` under `m` is at most the fibre measure of the Gram map
  on the tuples with the Gram matrix of `E`.

## Relation to the literature

See `Lib.DiscreteSeries.Bruhat.ComplexPlace` for sources.
-/

@[expose] public section

noncomputable section

/-!
## Convolution of the measures of the Heisenberg groups

The pair of index `a` has floor `a`, `z` has floor `ϱ` and the `x_i` have floor `ϱ + 1`
(`New.Floors.FloorGroups.floorOf`).
-/

namespace New.Floors

open Matrix MeasureTheory Measure RealPlace Fintype Real FloorGroups Finset

variable {𝔰 : Shape}

/-- The Gaussian exp(−π Σ_{b<l}(Σ_i |g_{i,e*_b}|² + (Im g_{e_b,e*_b})²)) on G₁, the inner sum over
the indices i of floor greater than b. -/
noncomputable abbrev dualColumnGaussian (l : ℕ) (g : 𝔰.G₁) : ENNReal :=
  ‖rexp (-π * ∑ b : Fin 𝔰.ϱ with b.val < l,
        let w : 𝔰.BesselIndex → ℂ := g.val.val *ᵥ Pi.single (eStar b) 1
        ∑ i : 𝔰.BesselIndex with b < floorOf i, ‖w i‖ ^ 2 + (w (Sum.inl b)).im ^ 2)‖ₑ

/-- A Heisenberg element of floor `a` fixes the basis vectors `e*_b` with `b < a`. -/
lemma heisenbergElem_mulVec_single_eStar_of_lt {a b : Fin 𝔰.ϱ} (hb : b < a)
    (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) (β : skewAdjoint ℂ) :
    ((TraceOne.heisenbergElem a (v, β) : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
        Pi.single (eStar b) 1 =
      Pi.single (eStar b) 1 := by
  rw [heisenbergElem_mulVec]
  simp [inclMatrix_val_mulVec, hb.ne', hb.not_gt]

/-- Let `ν` lie in the unitriangular group `unipotentBelow a` of the floors below `a`, and let `n`
be the Heisenberg element of floor `a` with vector `v` and skew parameter `β`. The Gaussian
`dualColumnGaussian` in the free entries of the columns `e*_b`, `b ≤ a`, of `ν n` is
`exp (-π (|v|² + (Im β)²))` times the Gaussian in those of the columns `e*_b`, `b < a`, of `ν`. -/
lemma dualColumnGaussian_succ_mul_heisenbergElem {a : Fin 𝔰.ϱ} {ν : 𝔰.G₁}
    (hν : ν ∈ unipotentBelow a)
    (v : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) (β : skewAdjoint ℂ) :
    dualColumnGaussian (a + 1) (ν * TraceOne.heisenbergElem a (v, β)) =
      ‖rexp (-π * (∑ i : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}, ‖v i‖ ^ 2 +
        (β : ℂ).im ^ 2))‖ₑ * dualColumnGaussian a ν := by
  -- The element `n` puts `v` and `Im β` into the free entries of column `e*_a` and fixes the
  -- earlier vectors `e*_b`; the element `ν` keeps the free entries of column `e*_a`.
  let col : 𝔰.BesselIndex → ℂ :=
    ((TraceOne.heisenbergElem a (v, β) : 𝔰.G₁) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) *ᵥ
      Pi.single (eStar a) 1
  have col_free (i : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}) : col i = v i := by
    have h_ne (j : 𝔰.BesselIndex) (hj : floorOf j = a) : i.val ≠ j :=
      fun h ↦ by simpa [h, hj] using i.property
    simp only [col, heisenbergElem_mulVec_single_eStar]
    simp [inclMatrix_val_mulVec, i.property, h_ne (.inl a) rfl, h_ne (eStar a) rfl]
  have col_im : (col (.inl a)).im = (β : ℂ).im := by
    have form_real (w : 𝔰.BesselIndex → ℂ) : (star w ⬝ᵥ 𝔰.J₁ *ᵥ w).im = 0 :=
      Complex.conj_eq_iff_im.1
        (IsHermitian.star_dotProduct_mulVec_comm (A := 𝔰.J₁) IsHermitianUnit.conjTranspose_eq w w)
    simp only [col, heisenbergElem_mulVec_single_eStar]
    simp [inclMatrix_val_mulVec, -mulVec_mulVec, form_real]
  have col_zero (b : Fin 𝔰.ϱ) (hb : b.val < a) : col (eStar b) = 0 := by
    simp only [col, heisenbergElem_mulVec_single_eStar]
    simp [inclMatrix_val_mulVec, Fin.ne_of_lt hb, Fin.not_lt.2 hb.le]
  have col_kept (i : 𝔰.BesselIndex) (hi : a ≤ floorOf i) : (ν *ᵥ col) i = col i :=
    unipotentBelow_mulVec_apply hν col_zero i (.inl hi)
  have h_erase : ({b : Fin 𝔰.ϱ | b.val < a + 1} : Finset (Fin 𝔰.ϱ)).erase a =
      ({b : Fin 𝔰.ϱ | b.val < a} : Finset (Fin 𝔰.ϱ)) := by grind
  push_cast [dualColumnGaussian, ← mulVec_mulVec]
  -- Split off the term of column `e*_a` and compare the summands.
  rw [← add_sum_erase (a := a) _ _ (by simp), h_erase, mul_add, exp_add, eNorm_mul,
    ← sum_subtype_eq_sum_filter, subtype_univ]
  congr 4
  · congr 1
    · exact sum_congr rfl fun i _ ↦ by rw [col_kept i i.property.le, col_free]
    · rw [col_kept (.inl a) le_rfl, col_im]
  · exact sum_congr rfl fun b hb ↦ by
      rw [heisenbergElem_mulVec_single_eStar_of_lt (by simpa using hb)]

/-- At the place `ℂ` the measure `heisenbergMeasure a` on the Heisenberg group of floor `a < ϱ` is
the image of Lebesgue measure in `(v, r)` under the map to the Heisenberg element with vector `v`
and skew parameter `r i`. -/
lemma lintegral_heisenbergMeasure_complex (a : Fin 𝔰.ϱ) {f : 𝔰.G₁ → ENNReal} (hf : Measurable f) :
    ∫⁻ g : 𝔰.G₁, f g ∂complexPlace.heisenbergMeasure a =
      ∫⁻ x : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) × ℝ,
        f (TraceOne.heisenbergElem a (x.1, ⟨x.2 * .I, by simp [skewAdjoint.mem_iff]⟩)) := by
  let skew (r : ℝ) : skewAdjoint ℂ := ⟨r * .I, by simp [skewAdjoint.mem_iff]⟩
  have h_skew : MeasurePreserving skew volume complexPlace.skewMeasure := ⟨by fun_prop, rfl⟩
  rw [Place.heisenbergMeasure, dite_eq_left a.is_lt, lintegral_map hf (by fun_prop)]
  exact (((MeasurePreserving.id volume).prod h_skew).lintegral_comp (by fun_prop)).symm

/-- Let `l ≤ ϱ`. The Gaussian `dualColumnGaussian l` has integral `1` against the convolution
`η_0 ∗ ⋯ ∗ η_(l-1)` of the measures `heisenbergMeasure` of the floors below `l`. -/
lemma lintegral_dualColumnGaussian_ascConv {l : ℕ} (hl : l ≤ 𝔰.ϱ) :
    ∫⁻ ν : 𝔰.G₁, dualColumnGaussian l ν ∂ascConv complexPlace.heisenbergMeasure l = 1 := by
  -- Induction on `l`: the Gaussian factors into a standard Gaussian on the Heisenberg group of the
  -- last floor and the Gaussian of the lower floors.
  induction l with
  | zero => simp [ascConv, dualColumnGaussian]
  | succ a ih =>
    lift a to Fin 𝔰.ϱ using hl
    let η : Measure 𝔰.G₁ := ascConv complexPlace.heisenbergMeasure a
    let n (x : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) × ℝ) : 𝔰.G₁ :=
      TraceOne.heisenbergElem a (x.1, ⟨x.2 * .I, by simp [skewAdjoint.mem_iff]⟩)
    let gauss (x : ({i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → ℂ) × ℝ) : ENNReal :=
      ‖rexp (-π * (∑ i : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i}, ‖x.1 i‖ ^ 2 + x.2 ^ 2))‖ₑ
    calc
      ∫⁻ ν, dualColumnGaussian (a + 1) ν ∂η ∗ₘ complexPlace.heisenbergMeasure a
        = ∫⁻ x, ∫⁻ ν, dualColumnGaussian (a + 1) (ν * n x) ∂η := by
        rw [lintegral_mconv_symm (by fun_prop), lintegral_heisenbergMeasure_complex a (by fun_prop)]
      _ = ∫⁻ x, ∫⁻ ν, gauss x * dualColumnGaussian a ν ∂η := by
        refine lintegral_congr fun x ↦
          lintegral_congr_of_ae_imp ae_ascConv_mem_unipotentBelow fun ν hν ↦ ?_
        rw [dualColumnGaussian_succ_mul_heisenbergElem hν]
        simp [gauss]
      _ = (∫⁻ x, gauss x) * ∫⁻ ν, dualColumnGaussian a ν ∂η :=
        lintegral_lintegral_mul (by fun_prop) (by fun_prop)
      _ = 1 := by rw [lintegral_gaussian_eq_one, ih a.is_lt.le, one_mul]

open scoped Classical in
/-- For `y` in G₁, the Gaussian `dualColumnGaussian ϱ` at `y⁻¹` is the standard Gaussian in the
entries of `y` in the rows `e_a`: the complex entries at the positions `IsFreeEntry` (column `e_b`
or `e*_b` with `b > a`, or a middle column) and the imaginary parts of the entries at
`(e_a, e*_a)`. -/
lemma dualColumnGaussian_inv (y : 𝔰.G₁) :
    dualColumnGaussian 𝔰.ϱ y⁻¹ =
      ‖rexp (-π *
        (∑ p : Fin 𝔰.ϱ × 𝔰.BesselIndex with IsFreeEntry p,
            ‖(y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (Sum.inl p.1) p.2‖ ^ 2 +
          ∑ a : Fin 𝔰.ϱ,
            ((y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) (Sum.inl a) (eStar a)).im ^ 2))‖ₑ := by
  -- Since `y⁻¹ = J y* J`, column `e*_a` of `y⁻¹` is row `e_a` of `y` up to conjugation, signs and
  -- the exchange of `e_b` with `e*_b`.
  rw [dualColumnGaussian, U.coe_inv IsHermitianInvolution.mul_self]
  congr 3
  simp [sum_filter, sum_prod_type, splitGram, middleGram, Matrix.mul_apply, Matrix.one_apply,
    sum_add_distrib]
  ring

/-- The function `y ↦ dualColumnGaussian ϱ y⁻¹` has integral `1` against the Haar measure
`besselHaar` of the unipotent group 𝖴 = `besselU`. -/
lemma lintegral_dualColumnGaussian_inv_besselHaar :
    ∫⁻ y : (𝔰.middleGram (1 : ℂ)).besselU,
      dualColumnGaussian 𝔰.ϱ (y : 𝔰.G₁)⁻¹ ∂𝔰.besselHaar = 1 := by
  classical
  -- The free entries carry `besselHaar` to Lebesgue measure.
  let gauss (x : (Subtype (IsFreeEntry (𝔰 := 𝔰)) → ℂ) × (Fin 𝔰.ϱ → ℝ)) : ENNReal :=
    ‖rexp (-π * (∑ p, ‖x.1 p‖ ^ 2 + ∑ a, x.2 a ^ 2))‖ₑ
  calc
    ∫⁻ y : (𝔰.middleGram (1 : ℂ)).besselU,
        dualColumnGaussian 𝔰.ϱ (y : 𝔰.G₁)⁻¹ ∂𝔰.besselHaar
      = ∫⁻ y, gauss (freeEntries IsFreeEntry (y : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ))
          ∂𝔰.besselHaar := by
      refine lintegral_congr fun y ↦ ?_
      rw [dualColumnGaussian_inv, ← sum_subtype_eq_sum_filter, subtype_univ]
      simp [gauss]
    _ = ∫⁻ x, gauss x := measurePreserving_freeEntries_besselHaar.lintegral_comp (by fun_prop)
    _ = 1 := lintegral_gaussian_eq_one

/-- The Haar measure `New.Shape.besselHaar` of the unipotent group 𝖴 = `besselU`, carried to G₁ by
the inclusion, is the convolution η₀ ∗ ⋯ ∗ η_{ϱ−1} of the measures
`New.Floors.Place.heisenbergMeasure` on the Heisenberg groups of the floors. -/
lemma ascConv_heisenbergMeasure_eq_besselHaar :
    ascConv complexPlace.heisenbergMeasure 𝔰.ϱ = 𝔰.besselHaar.map .val := by
  -- Both measures are invariant under translation by `𝖴` and give a Gaussian the integral `1`.
  refine ext_of_lintegral _ fun f _ ↦ ?_
  set η : Measure 𝔰.G₁ := ascConv complexPlace.heisenbergMeasure 𝔰.ϱ
  have h_gauss_η : ∫⁻ x : 𝔰.G₁, dualColumnGaussian 𝔰.ϱ x ∂η = 1 :=
    lintegral_dualColumnGaussian_ascConv le_rfl
  have h_gauss_haar : ∫⁻ y : (𝔰.middleGram 1).besselU,
    dualColumnGaussian 𝔰.ϱ y⁻¹.val ∂𝔰.besselHaar = 1 :=
    lintegral_dualColumnGaussian_inv_besselHaar
  have h_inv (y : (𝔰.middleGram 1).besselU) : η ∗ₘ dirac y.val = η ∧ dirac y.val ∗ₘ η = η :=
    ascConv_heisenbergMeasure_invariant ((unipotentBelow_eq_besselU le_rfl).ge y.property)
  have h_right (y : (𝔰.middleGram (1 : ℂ)).besselU) :
      ∫⁻ x : 𝔰.G₁, f (x * y) ∂η = ∫⁻ x : 𝔰.G₁, f x ∂η := by
    simp (disch := fun_prop) only [← lintegral_mconv_dirac, h_inv]
  have h_left (y : (𝔰.middleGram (1 : ℂ)).besselU) :
      ∫⁻ x : 𝔰.G₁, dualColumnGaussian 𝔰.ϱ (y⁻¹.val * x) ∂η = 1 := by
    simp (disch := fun_prop) only [← lintegral_dirac_mconv, h_inv, h_gauss_η]
  calc
    ∫⁻ x, f x ∂η = ∫⁻ y, ∫⁻ x, dualColumnGaussian 𝔰.ϱ y⁻¹.val * f (x * y) ∂η ∂𝔰.besselHaar := by
      simp (disch := fun_prop) only [lintegral_const_mul, h_right, lintegral_mul_const,
        h_gauss_haar, one_mul]
    _ = ∫⁻ x, ∫⁻ y, dualColumnGaussian 𝔰.ϱ y⁻¹.val * f (x * y) ∂𝔰.besselHaar ∂η :=
      lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ x, ∫⁻ y, dualColumnGaussian 𝔰.ϱ (y⁻¹.val * x) * f y ∂𝔰.besselHaar ∂η := by
      -- almost every `x` lies in `𝖴`; substitute `x * y` for `y`
      refine lintegral_congr_of_ae_imp ae_ascConv_mem_unipotentBelow fun x hx ↦ ?_
      simpa using lintegral_mul_left_eq_self (μ := 𝔰.besselHaar)
        (fun y ↦ dualColumnGaussian 𝔰.ϱ (y⁻¹.val * x) * f y) ⟨x, unipotentBelow_le_besselU hx⟩
    _ = ∫⁻ y, ∫⁻ x, dualColumnGaussian 𝔰.ϱ (y⁻¹.val * x) * f y ∂η ∂𝔰.besselHaar :=
      lintegral_lintegral_swap (by fun_prop)
    _ = ∫⁻ x, f x ∂𝔰.besselHaar.map Subtype.val := by
      simp (disch := fun_prop) only [lintegral_mul_const, h_left, one_mul, lintegral_map]

end New.Floors

/-!
## The place datum and the gauge at the complex place

`∗ₘ` is convolution of measures. In comments 𝖴 is the unipotent group `New.Shape.Form.besselU` and H
the image of `U(κ)` in `G₁`.
-/

section RealPlaceGauge

namespace New.Floors

open MeasureTheory Measure Matrix Real Metric Fintype ENNReal RealPlace Sum Norms.L2Operator
  FloorGroups WithLp

variable (𝔰 : Shape) (ρ : ℝ)

/-- The numerical hypotheses at a real place on the shape `𝔰`, a box radius `ρ`, an exponent `s` and
a base `b`. Here ϱ is the number of hyperbolic planes, n = ϱ + 1, k = |κ| is the rank of the
positive summand X₀ and r the rank of the whole space: ρ = b^(6n+2) ≥ 8r with b ≥ 2,
k = s + 3n + 6 ≥ n⁷, s > 10⁹n³ and ϱ ≥ 10⁸. -/
structure RealPlaceSizes (s : ℕ) (b : ℝ) where
  /-- The box radius is ρ = b^(6n+2). -/
  rho_eq : ρ = b ^ (6 * 𝔰.n + 2)
  /-- The box radius ρ is at least eight times the rank r. -/
  eight_mul_r_le_rho : 8 * 𝔰.r ≤ ρ
  /-- The rank of X₀ is s + 3n + 6. -/
  k_eq : 𝔰.k = s + 3 * 𝔰.n + 6
  /-- The exponent s exceeds 10⁹ n³. -/
  mul_cube_lt_s : 10 ^ 9 * 𝔰.n ^ 3 < s
  /-- The rank of X₀ is at least n⁷. -/
  pow_seven_le_k : 𝔰.n ^ 7 ≤ 𝔰.k
  /-- The number ϱ is at least 10⁸. -/
  ten_pow_le_varrho : 10 ^ 8 ≤ 𝔰.ϱ
  /-- The base b is at least 2. -/
  two_le_b : 2 ≤ b

variable {𝔰 : Shape} {ρ : ℝ} {s : ℕ} {b : ℝ} {L : ℝ} (hF : RealPlaceSizes 𝔰 ρ s b)

/-- If the squared Euclidean lengths of two vectors add up to less than `1`, all their entries have
modulus at most `1`. -/
lemma norm_apply_le_one_of_sq_add_sq_lt_one {ι : Type} [Fintype ι] {u v : ι → ℂ}
    (h : ‖toLp 2 u‖ ^ 2 + ‖toLp 2 v‖ ^ 2 < 1) (i : ι) : ‖u i‖ ≤ 1 ∧ ‖v i‖ ≤ 1 := by
  have hu : ‖toLp 2 u‖ ≤ 1 := by nlinarith [sq_nonneg ‖toLp 2 v‖]
  have hv : ‖toLp 2 v‖ ≤ 1 := by nlinarith [sq_nonneg ‖toLp 2 u‖]
  exact ⟨(PiLp.norm_apply_le (toLp 2 u) i).trans hu, (PiLp.norm_apply_le (toLp 2 v) i).trans hv⟩

/-- The Haar measure of the compact group `U(κ)`, carried into `𝔰.G₁` by `embedH`, is invariant
under right translation by the image of an element `u` of `U(κ)`. -/
lemma map_embedH_mconv_dirac (u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
    volume.map (embedH (𝔰 := 𝔰)) ∗ₘ dirac (embedH u) = volume.map embedH := by
  -- `embedH` abbreviates the homomorphism `toBesselH 𝔰 1`.
  change volume.map (toBesselH 𝔰 1) ∗ₘ dirac (toBesselH 𝔰 1 u) = volume.map (toBesselH 𝔰 1)
  rw [← map_dirac, ← map_mconv_monoidHom (toBesselH 𝔰 1) (by fun_prop), mconv_dirac,
    map_mul_right_eq_self]

/-- The place datum at `ℂ`: the unit `levelUnit = 1`, the close pairs `(ω₁, ω₂)` with
`|ω₁|² + |ω₂|² < 1` for the Euclidean length, the box `‖x‖ ≤ ρ` in operator norm, all positions
allowed, `measureH` the Haar measure of the compact group `U(κ)` carried into `𝔰.G₁`, and
`topFloorMeasure` the law `cellLaw ϱ` of floor `ϱ` convolved with `measureH`. -/
@[simps toHyperbolicBasis topFloorMeasure measureH levelUnit closePairs boxSet positions]
def RealPlaceSizes.complexData : PlaceData {i // i ≠ 𝔰.k₀} (𝔰.middleGram (1 : ℂ)) 0 where
  toHyperbolicBasis := complexBasis 𝔰
  topFloorMeasure := cellLaw 𝔰.ϱ ∗ₘ volume.map embedH
  measureH := volume.map embedH
  levelUnit := 1
  closePairs := {u : (𝔰.BesselIndex → ℂ) × (𝔰.BesselIndex → ℂ) |
    ‖toLp 2 u.1‖ ^ 2 + ‖toLp 2 u.2‖ ^ 2 < 1}
  boxSet := {x : (𝔰.middleGram (1 : ℂ)).G | ‖x.val.val‖ ≤ ρ}
  positions := Set.univ
  topFloorMeasure_mem_and_map_eq := by
    refine ⟨ae_mem_mconv ?_ ?_ measurableSet_floorGroup,
      map_orbitPoint_cellLaw_top (by simp [hF.k_eq])⟩
    · exact (ae_map_iff (by fun_prop) measurableSet_floorGroup).2
        (.of_forall fun _ ↦ inv_mem cellChart_mem_floorGroup)
    · exact (ae_map_iff (by fun_prop) measurableSet_floorGroup).2 (.of_forall embedH_mem_floorGroup)
  measureH_mem_and_invariant_and_le_one := by
    refine ⟨(ae_map_iff (by fun_prop) measurableSet_floorGroup).2 (.of_forall toBesselH_mem),
      fun s hs ↦ ?_, fun _ ↦ prob_le_one⟩
    obtain ⟨u, rfl⟩ : ∃ u : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), s = toBesselH 𝔰 1 u :=
      exists_eq_toBesselH hs isUnit_one
    exact map_embedH_mconv_dirac u
  star_levelUnit := by simp
  isOpen_closePairs_and_zero_mem_and_isCompact_closure := by
    refine ⟨isOpen_lt (by fun_prop) continuous_const, by simp,
      ((isBounded_closedBall (x := 0) (r := 1)).subset fun u hu ↦ ?_).isCompact_closure⟩
    simpa [Prod.norm_def, pi_norm_le_iff_of_nonneg, forall_and] using
      norm_apply_le_one_of_sq_add_sq_lt_one hu
  isCompact_boxSet_and_measurableSet_positions := ⟨isCompact_U_norm_le ρ, MeasurableSet.univ⟩

/-- A chosen constant c in [0, ∞] with 𝖬 = c · dy, where 𝖬 is the product `groupMeasure` of the
measures of all floors of the place datum at ℂ and dy is the Haar measure `volume` on G₁. -/
def RealPlaceSizes.haarRatio : ℝ≥0∞ :=
  (exists_eq_smul_haar volume hF.complexData.isMulRightInvariant_groupMeasure).choose

/-- Assume the numerical hypotheses `hF` on the ranks and the box radius, and let
`θ_l = floorMeasure l` be the measure of floor `l` of the place datum `complexData` at `ℂ`. Let `E`
be the tuple of the basis vectors of the floors below `l`, and `E'` the same tuple with the frame
vector `besselFrame l` of floor `l` added; `q` is its set of indices. If the image of `m` under
`g ↦ g E` is at most the fibre measure of the Gram map over the Gram matrix of `E` (`LeGramFiber`),
then the same holds for `E'` and the image of the product of `m` and `θ_l / 2` under
`(g, σ) ↦ g σ⁻¹ E'`. -/
lemma RealPlaceSizes.leGramFiber_mconv_floorMeasure (l : Fin 𝔰.n)
    {m : Measure 𝔰.G₁} [SFinite m] {q : 𝔰.BesselIndex → Prop} [DecidablePred q]
    (hq : ∀ i : 𝔰.BesselIndex, q i ↔ floorOf i < l ∨ i = 𝔰.besselFrame l)
    (hm : LeGramFiber 𝔰.J₁
      (inclMatrix ℂ (Subtype.val : {i : 𝔰.BesselIndex // floorOf i < l} → 𝔰.BesselIndex)) m) :
    LeGramFiber 𝔰.J₁ (inclMatrix ℂ (Subtype.val : Subtype q → 𝔰.BesselIndex))
      (m ∗ₘ ((2⁻¹ : ℝ≥0∞) • (hF.complexData.floorMeasure l).inv)) := by
  have h_law : (hF.complexData.floorMeasure l).inv.map
      (fun g : 𝔰.G₁ ↦ g *ᵥ Pi.single (𝔰.besselFrame l) (1 : ℂ)) =
        (complexBasis 𝔰).floorQuadricMeasure l := by
    rw [Measure.inv, Measure.map_map (by fun_prop) measurable_inv]
    exact (hF.complexData.measurePreserving_orbitPoint l).map_eq
  have h_mem : ∀ᵐ g : 𝔰.G₁ ∂(hF.complexData.floorMeasure l).inv, g ∈ floorGroup l :=
    (ae_map_iff measurable_inv.aemeasurable measurableSet_floorGroup).2
      (hF.complexData.ae_floorMeasure_mem.mono fun _ ↦ inv_mem)
  refine hm.insert (by simp [floorOf_besselFrame]) hq ?_ (ae_smul_measure h_mem _)
  simp (disch := fun_prop) only [Measure.map_smul, h_law]
  exact leFiberMeasure_frameVector l

/-- An element `g` of the Heisenberg group `floorUnipotent a` of floor `a` fixes `e_a` and the basis
vectors of lower floors: in these columns `k` it agrees with the identity matrix. -/
lemma apply_of_mem_floorUnipotent {a : Fin 𝔰.ϱ} {g : 𝔰.G₁} (hg : g ∈ floorUnipotent a)
    (i k : 𝔰.BesselIndex) (hk : floorOf k < a ∨ k = .inl a) :
    g.val.val i k = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) i k := by
  obtain ⟨h_floor, h_unip⟩ : g ∈ floorGroup a ∧ g ∈ unipotentBelow (a + 1) := hg
  obtain hk | rfl := hk
  · exact mem_floorGroup.1 h_floor i k hk
  by_cases hi : floorOf i < a
  · exact apply_eq_one_apply_of_mem_floorGroup h_floor i _ (.inl ⟨hi, hi.trans a.is_lt⟩)
  · -- `g` is unitriangular for `BesselIndex.level`, and `i` has level at least that of `e_a`.
    have h_level : BesselIndex.level (.inl a : 𝔰.BesselIndex) = a := rfl
    have h_le : BesselIndex.level (.inl a : 𝔰.BesselIndex) ≤ BesselIndex.level i := by
      grind [floorOf_level_cases i]
    have h_mem : g ∈ partialUnitriangularGroup (a + 1) :=
      unipotentBelow_le_partialUnitriangularGroup h_unip
    exact mem_partialUnitriangularGroup.1 h_mem i _ h_le (by simp [h_level])

/-- Assume the numerical hypotheses `hF` on the ranks and the box radius, and let `l ≤ ϱ`. For the
place datum `complexData` at `ℂ`, the measure `partialGroupMeasure 0 l` is the product
`(η_(l-1) ∗ θ_(l-1)) ∗ ⋯ ∗ (η_0 ∗ θ_0)`, where `η_a` is the measure of the Heisenberg group of floor
`a` and `θ_a` the measure of floor `a`. Its image under `g ↦ g⁻¹ (e_0, e*_0, …, e_(l-1), e*_(l-1))`,
divided by `2 ^ (2 l)`, is at most the fibre measure of the Gram map on the tuples with the Gram
matrix of the first `l` hyperbolic pairs. -/
lemma RealPlaceSizes.leGramFiber_partialGroupMeasure {l : ℕ}
    (hl : l ≤ 𝔰.ϱ) :
    LeGramFiber 𝔰.J₁
      (inclMatrix ℂ (Subtype.val : {i : 𝔰.BesselIndex // floorOf i < l} → 𝔰.BesselIndex))
      ((2⁻¹ : ℝ≥0∞) ^ (2 * l) • (hF.complexData.partialGroupMeasure 0 l).inv) := by
  -- Choose the vectors of the tuple in turn.
  induction l with
  | zero =>
    have : IsEmpty {i : 𝔰.BesselIndex // floorOf i < 0} := ⟨fun i ↦ Nat.not_lt_zero _ i.property⟩
    simpa [descConv, Measure.inv] using leGramFiber_dirac _
  | succ a ih =>
    lift a to Fin 𝔰.ϱ using hl
    have h_split : (2⁻¹ : ℝ≥0∞) ^ (2 * (a.val + 1)) •
      (hF.complexData.partialGroupMeasure 0 (a + 1)).inv =
        (((2⁻¹ : ℝ≥0∞) ^ (2 * a.val) • (hF.complexData.partialGroupMeasure 0 a).inv) ∗ₘ
          ((2⁻¹ : ℝ≥0∞) • (hF.complexData.floorMeasure a).inv)) ∗ₘ
            ((2⁻¹ : ℝ≥0∞) • complexPlace.heisenbergMeasure a) := by
      simp only [descConv_succ, Measure.inv_mconv, Measure.inv_eq_self, mconv_smul_left,
        mconv_smul_right, smul_smul, mconv_assoc]
      ring_nf
    have h_index (i : 𝔰.BesselIndex) :
        floorOf i < a + 1 ↔ (floorOf i < a ∨ i = .inl a) ∨ i = eStar a := by
      obtain i | (i | i) | i := i <;> simp <;> lia
    -- Add the frame vector `e_a`, then the dual vector `e*_a`.
    have h_frame : LeGramFiber 𝔰.J₁
        (inclMatrix ℂ
          (Subtype.val : {i : 𝔰.BesselIndex // floorOf i < a ∨ i = .inl a} → 𝔰.BesselIndex))
        (((2⁻¹ : ℝ≥0∞) ^ (2 * a.val) • (hF.complexData.partialGroupMeasure 0 a).inv) ∗ₘ
          ((2⁻¹ : ℝ≥0∞) • (hF.complexData.floorMeasure a).inv)) :=
      hF.leGramFiber_mconv_floorMeasure a.castSucc (by simp) (ih a.isLt.le)
    rw [h_split]
    refine h_frame.insert (j := eStar a) (by simp) h_index ?_ ?_
    · have h_zero : (𝔰.J₁ (eStar a) (eStar a)).re = 0 := by simp
      simp (disch := fun_prop) only [Measure.map_smul, h_zero]
      exact leFiberMeasure_dualVector a
    · exact ae_smul_measure (ae_mem_floorUnipotent.mono fun _ ↦ apply_of_mem_floorUnipotent) _

/-- Assume the numerical hypotheses `hF` on the ranks and the box radius. Let `groupMeasure` be the
product of the Heisenberg and floor measures of all floors of the place datum `complexData` at `ℂ`.
Its image under inversion is at most `volU r / volU k` times the Haar measure `volume` of `G₁`. -/
lemma RealPlaceSizes.inv_groupMeasure_le :
    hF.complexData.groupMeasure.inv ≤ ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) • volume := by
  -- Add `z` to the hyperbolic pairs. The complement `X₀` of this tuple is definite, and the
  -- measure of floor `ϱ + 1` is the Haar measure of `U(X₀)`.
  have h_disjoint (i : {i : 𝔰.BesselIndex // floorOf i < 𝔰.n}) (j : 𝔰.κ) :
      i.val ≠ 𝔰.indexX₀ j := fun h ↦ by simpa [h] using i.property
  have h_bij : Function.Bijective (Sum.elim Subtype.val 𝔰.indexX₀ :
      {i : 𝔰.BesselIndex // floorOf i < 𝔰.n} ⊕ 𝔰.κ → 𝔰.BesselIndex) :=
    ⟨Subtype.val_injective.sumElim (fun _ _ h ↦ by simpa using h) h_disjoint,
      by rintro (i | (i | i) | i) <;> simp⟩
  let e : {i : 𝔰.BesselIndex // floorOf i < 𝔰.n} ⊕ 𝔰.κ ≃ 𝔰.BesselIndex := .ofBijective _ h_bij
  have h_index (i : 𝔰.BesselIndex) :
      floorOf i < 𝔰.n ↔ floorOf i < 𝔰.top ∨ i = 𝔰.besselFrame 𝔰.top := by
    obtain i | (i | i) | i := i <;> simp
  let m : Measure 𝔰.G₁ := ((2⁻¹ : ℝ≥0∞) ^ (2 * 𝔰.ϱ) •
    (hF.complexData.partialGroupMeasure 0 𝔰.ϱ).inv) ∗ₘ
    ((2⁻¹ : ℝ≥0∞) • (hF.complexData.floorMeasure 𝔰.ϱ).inv)
  have h_tuple : LeGramFiber 𝔰.J₁ (inclMatrix ℂ (e ∘ inl)) m :=
    hF.leGramFiber_mconv_floorMeasure 𝔰.top h_index (hF.leGramFiber_partialGroupMeasure le_rfl)
  calc hF.complexData.groupMeasure.inv
      = (hF.complexData.partialGroupMeasure 0 𝔰.ϱ).inv ∗ₘ (hF.complexData.floorMeasure 𝔰.ϱ).inv ∗ₘ
          volume.map embedH := by simp [descConv_succ, Measure.inv_mconv, mconv_assoc]
    _ = (2 : ℝ≥0∞) ^ (2 * 𝔰.ϱ + 1) • (m ∗ₘ volume.map embedH) := by
        simp only [m, mconv_smul_left, mconv_smul_right, smul_smul, mconv_assoc, ← pow_succ',
          ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top, one_pow, one_smul]
    _ ≤ (2 : ℝ≥0∞) ^ (2 * 𝔰.ϱ + 1) •
          ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k / 2 ^ (2 * 𝔰.ϱ + 1)) • volume := by
        gcongr
        exact h_tuple.mconv_embedH_le e fun _ ↦ rfl
    _ = ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) • volume := by
        rw [smul_smul, ← ofReal_ofNat, ← ofReal_pow zero_le_two, ← ofReal_mul (by positivity),
          mul_div_cancel₀ _ (by positivity)]

/-- The convolution `groupMeasure` of the Heisenberg and floor measures of all floors of the place
datum at `ℂ` is `haarRatio` times the Haar measure of `G₁`. -/
lemma RealPlaceSizes.groupMeasure_eq_haarRatio_smul :
    hF.complexData.groupMeasure = hF.haarRatio • volume :=
  (exists_eq_smul_haar volume hF.complexData.isMulRightInvariant_groupMeasure).choose_spec

/-- Assume the numerical hypotheses `hF`. The constant `haarRatio`, the ratio of the measure
`groupMeasure` of the place datum at ℂ to the Haar measure of `G₁`, is at most `volU r / volU k`, a
ratio of volumes of unitary groups. -/
lemma RealPlaceSizes.haarRatio_le :
    hF.haarRatio ≤ ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) := by
  -- Haar measure is invariant under inversion. Evaluate the resulting inequality
  -- on a compact set with nonempty interior.
  have h_inv : hF.complexData.groupMeasure.inv = hF.haarRatio • volume := by
    simp [hF.groupMeasure_eq_haarRatio_smul, Measure.inv, Measure.map_smul,
      measurable_inv.aemeasurable]
  have h_smul_le : hF.haarRatio • (volume : Measure 𝔰.G₁) ≤
      ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) • volume := h_inv.symm.trans_le hF.inv_groupMeasure_le
  let K : TopologicalSpace.PositiveCompacts 𝔰.G₁ := Classical.arbitrary _
  exact (ENNReal.mul_le_mul_iff_left
    (measure_pos_of_nonempty_interior volume K.interior_nonempty).ne'
    K.isCompact.measure_lt_top.ne).1 (h_smul_le K)

open PlaceData Shape in
/-- A measurable function invariant on the left under `besselU` has the same distribution
under `quotientMeasureFrom 0`, the convolution of the floor measures of `complexData` at `ℂ`,
as under `besselQuotMeasure` scaled by `haarRatio`. The measure `besselQuotMeasure` integrates
over the quotient 𝖴 \ G₁. -/
lemma RealPlaceSizes.identDistrib_quotientMeasureFrom_haarRatio_smul
    {A : Type*} [MeasurableSpace A] {f : 𝔰.G₁ → A} (hf : Measurable f)
    (h_inv : besselU.FixesLeft f) :
    ProbabilityTheory.IdentDistrib f f (hF.complexData.quotientMeasureFrom 0)
      (hF.haarRatio • besselQuotMeasure) := by
  -- `groupMeasure` is `du ∗ θ`, with `θ` the convolution of the measures of the floors. So
  -- `(g, u) ↦ u g` carries `θ × du` to `haarRatio` times Haar measure, and `θ` represents the
  -- quotient of that measure by 𝖴.
  set θ : Measure 𝔰.G₁ := hF.complexData.quotientMeasureFrom 0 with hθ
  have h_conv : 𝔰.besselHaar.map .val ∗ₘ θ = hF.haarRatio • volume := by
    simpa [hθ, partialGroupMeasure_zero_eq, ascConv, ascConv_heisenbergMeasure_eq_besselHaar] using
      hF.groupMeasure_eq_haarRatio_smul
  have h_incl : MeasurePreserving (fun p : 𝔰.G₁ × besselU ↦ ((p.2 : 𝔰.G₁), p.1))
      (θ.prod 𝔰.besselHaar) ((𝔰.besselHaar.map .val).prod θ) := by
    have h_val : MeasurePreserving Subtype.val 𝔰.besselHaar (𝔰.besselHaar.map .val) :=
      measurable_subtypeVal.measurePreserving _
    exact (h_val.prod (.id θ)).comp measurePreserving_swap
  have h_mul : MeasurePreserving (fun p : 𝔰.G₁ × 𝔰.G₁ ↦ p.1 * p.2)
      ((𝔰.besselHaar.map .val).prod θ) (hF.haarRatio • volume) := ⟨measurable_mul, h_conv⟩
  have h_unfold : MeasurePreserving (fun p : 𝔰.G₁ × besselU ↦ p.2 • p.1) (θ.prod 𝔰.besselHaar)
      (hF.haarRatio • volume) := h_mul.comp h_incl
  have h_law : ProbabilityTheory.IdentDistrib f f
      (orbitMeasure 𝔰.besselHaar (hF.haarRatio • volume)) θ :=
    identDistrib_orbitMeasure_of_unfold (.id _) h_unfold hf measurable_id fun u ↦ h_inv u u.property
  simpa only [orbitMeasure, withDensity_smul_measure] using h_law.symm

open PlaceData Shape in
/-- Assume the numerical hypotheses `hF` on the ranks and the box radius. The measure `groupMeasure`
of the place datum `complexData` at `ℂ` is a number `haarRatio`, neither `0` nor `∞`, times the Haar
measure `volume` of `G₁`. For measurable `f` invariant on the left under 𝖴, the integral of `f`
against `quotientMeasureFrom 0 = θ_(ϱ+1) ∗ ⋯ ∗ θ_0`, the product of the measures of the floors, is
`haarRatio` times its integral against `besselQuotMeasure`, the Haar measure weighted by a cutoff
for 𝖴. Moreover `haarRatio` is at most `volU r / volU k`, a ratio of volumes of unitary groups. -/
lemma RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul :
    (hF.haarRatio ≠ 0 ∧ hF.haarRatio ≠ ∞) ∧
    hF.complexData.groupMeasure = hF.haarRatio • volume ∧
    (∀ f : 𝔰.G₁ → ℝ≥0∞, Measurable f → besselU.FixesLeft f →
      ∫⁻ g : (𝔰.middleGram (1 : ℂ)).G, f g ∂hF.complexData.quotientMeasureFrom 0 =
        hF.haarRatio * ∫⁻ g : 𝔰.G₁, f g ∂besselQuotMeasure) ∧
    ENNReal.ofReal (volU 𝔰.k / volU 𝔰.r) * hF.haarRatio ≤ 1 := by
  have h_smul : hF.complexData.groupMeasure = hF.haarRatio • volume :=
    hF.groupMeasure_eq_haarRatio_smul
  have h_ne_zero : hF.haarRatio ≠ 0 := fun h_zero ↦ by
    simp [h_zero, partialGroupMeasure_ne_zero] at h_smul
  refine ⟨⟨h_ne_zero, (hF.haarRatio_le.trans_lt ofReal_lt_top).ne⟩, h_smul,
    fun f hf h_inv ↦ by
      simpa only [lintegral_smul_measure, smul_eq_mul] using
        (hF.identDistrib_quotientMeasureFrom_haarRatio_smul hf h_inv).lintegral_eq, ?_⟩
  have hk : 0 < volU 𝔰.k := volU_pos 𝔰.k
  have hr : 0 < volU 𝔰.r := volU_pos 𝔰.r
  calc ENNReal.ofReal (volU 𝔰.k / volU 𝔰.r) * hF.haarRatio
      ≤ ENNReal.ofReal (volU 𝔰.k / volU 𝔰.r) * ENNReal.ofReal (volU 𝔰.r / volU 𝔰.k) := by
        grw [hF.haarRatio_le]
    _ = 1 := by
        rw [← ofReal_mul (div_pos hk hr).le, div_mul_div_cancel₀ hr.ne', div_self hk.ne',
          ofReal_one]

/-- The measure `groupMeasure` of the place datum at `ℂ` is a Haar measure on `G₁`. -/
instance : hF.complexData.groupMeasure.IsHaarMeasure := by
  simp [hF.haarRatio_ne_zero_and_groupMeasure_eq_smul, IsHaarMeasure.smul]

attribute [local simp ←] ofReal_pow ofReal_mul ofReal_coe_nnreal dotProduct_mulVec
attribute [local simp] inclMatrix star_mulVec Size.vecsOfSize MeasureTheory.volume_pi_closedBall
  pi_norm_le_iff_of_nonneg

open Fock Set ComplexOrder ProbabilityTheory Complex EuclideanSpace Size

/-- If the rank of `C` plus `d` is at most the number of columns of `C`, then some `d` columns of a
unitary matrix `Q` lie in the kernel of `C`. -/
lemma exists_unitary_mul_submatrix_eq_zero {m ι : Type} [Fintype m] [Fintype ι] [DecidableEq ι]
    (C : Matrix m ι ℂ) {d : ℕ} (hd : C.rank + d ≤ card ι) :
    ∃ (Q : unitaryGroup ι ℂ) (D : Finset ι),
      D.card = d ∧ C * Q.val.submatrix id ((↑) : D → ι) = 0 := by
  -- Take eigenvectors of `Cᴴ * C` with eigenvalue `0`.
  have H : (Cᴴ * C).IsHermitian := C.isHermitian_conjTranspose_mul_self
  have h_rank : C.rank = card {i : ι // H.eigenvalues i ≠ 0} := by
    rw [← H.rank_eq_card_non_zero_eigs, rank_conjTranspose_mul_self]
  obtain ⟨D, hD, D_card⟩ : ∃ D ⊆ ({i | H.eigenvalues i = 0} : Finset ι), D.card = d :=
    Finset.exists_subset_card_eq (by grind [card_subtype_compl, card_subtype])
  refine ⟨H.eigenvectorUnitary, D, D_card, ?_⟩
  rw [← conjTranspose_mul_self_mul_eq_zero]
  ext a i
  have h_eig : H.eigenvalues i = 0 := by simpa using hD i.property
  have h_ker : (Cᴴ * C) *ᵥ ⇑(H.eigenvectorBasis i) = 0 := by
    rw [H.mulVec_eigenvectorBasis, h_eig, zero_smul]
  exact congrFun h_ker a

section UnitaryAction

variable {ι : Type} [Fintype ι] [DecidableEq ι] (Q : unitaryGroup ι ℂ)

/-- Let `Q` be a unitary matrix and `D` a nonempty set of indices. Send `u` to the squared length of
the coordinates in `D` of `Qᴴ u` and to the other coordinates. This carries Lebesgue measure to the
product of Lebesgue measure and the measure on `r > 0` with density
`sphereDensity #D r / 2 = π ^ #D r ^ (#D - 1) / (#D - 1)!`. -/
lemma measurePreserving_normSq_prod_compl (D : Finset ι) [Nonempty D] :
    MeasurePreserving
      (fun u : ι → ℂ ↦ (‖star (fun i : D ↦ (Q.valᴴ *ᵥ u) i) ⬝ᵥ fun i : D ↦ (Q.valᴴ *ᵥ u) i‖,
        fun i : {i : ι // i ∉ D} ↦ (Q.valᴴ *ᵥ u) i))
      volume
      (((volume.restrict (Ioi 0)).withDensity fun r : ℝ ↦
        ENNReal.ofReal (sphereDensity (card D) r / 2)).prod volume) := by
  have h_unitary : MeasurePreserving (fun u : ι → ℂ ↦ Q.valᴴ *ᵥ u) volume volume :=
    complexPlace.measurePreserving_mulVec Q.valᴴ (Unitary.star_mul_self_of_mem
      (det_of_mem_unitary (star Q).property))
  have h_split : MeasurePreserving
      (fun w : ι → ℂ ↦ (fun i : D ↦ w i, fun i : {i : ι // i ∉ D} ↦ w i)) volume volume := by
    have h_pi := volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℂ) (· ∈ D)
    rwa [Subsingleton.elim (Subtype.fintype (· ∈ D)) inferInstance] at h_pi
  exact ((measurePreserving_normSq_sphereDensity.prod (.id _)).comp h_split).comp h_unitary

/-- If the entries of `u` have modulus at most `R` and `Q` is unitary, then the entries of `Qᴴ u`
have modulus at most `card ι * R`. -/
lemma norm_unitary_conjTranspose_mulVec_le {R : ℝ} {u : ι → ℂ} (hu : ∀ i : ι, ‖u i‖ ≤ R) (i : ι) :
    ‖(Q.valᴴ *ᵥ u) i‖ ≤ card ι * R := by
  calc ‖(Q.valᴴ *ᵥ u) i‖ ≤ ∑ k : ι, ‖star (Q.val k i) * u k‖ := norm_sum_le _ _
    _ ≤ ∑ _k : ι, 1 * R := by
        gcongr with k
        grw [norm_mul, norm_star, entry_norm_bound_of_unitary Q.property, hu k]
    _ = card ι * R := by simp

end UnitaryAction

end New.Floors

end RealPlaceGauge

end
