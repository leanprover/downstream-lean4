module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import TauCeti.MeasureTheory.Integral.PosSemidef
import TauCeti.Topology.Algebra.Group.LocallyConstant.InvariantExtension
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import New.Spanning.Frames.BesselVector

/-!
# Scaled orbital integrals of the finite Bessel vector on the floor group

A finite set of finite places is read as one ring (`IntegralPlace`); the docstrings call it a finite
place. This file defines the scaled orbital integrals `PlaceData.scaledOrbitalIntegral`. These are
normalized orbital integrals of the finite Bessel vector at the elements `w_p l⁻¹` with head `p` and
link `l⁻¹`. It also defines the integrand `PlaceData.unfoldedPairing` of their pairing. At a large
lattice datum it shows three things. The scaled orbital integrals are locally constant in the head
and on the floor group G^(ϱ). They vanish off a compact set. Their pairings are integrable over
`besselH`. It also writes the form `F.floorForm 𝔰.ϱ`, with a weight on the last diagonal entry of
`T.frameGram`, as an integral of these pairings. General lemmas give compactly supported step
extensions of locally constant functions and the nonnegativity of sums of integrals against a
matrix.

## Main definitions and results

* `New.Floors.IntegralPlace.IsLargeLatticeData.exists_isCompact_scaledOrbitalIntegral_support`: Let
  `F` be a large lattice datum. The scaled orbital integral `scaledOrbitalIntegral Z p l`, a density
  times `∫ W y ⊗ (W (l w_p⁻¹ y))^*` over the unitary group, with `W` the finite Bessel vector of `Z`
  and `w_p` the Weyl element of the head `p`, vanishes for the `l` in the floor group G^(ϱ) outside
  some compact set.
* `New.Floors.IntegralPlace.IsLargeLatticeData.inner_scaledOrbitalIntegral`: At a large lattice
  datum `F` and for `l` in the floor group G^(ϱ), the pairing of the scaled orbital integrals with
  heads `p`, `q` at `l` is the density `F.headDensity 𝔰.ϱ p q` of the two heads times the integral
  of the integrand `unfoldedPairing Z p q l` over two copies of the group.

Notions from other files:
* `T.floorGroup l`, written G^(l), fixes the basis vectors of the floors below `l` in the unitary
  group `T.G`; `besselH` is `T.floorGroup 𝔰.n` with `𝔰.n = 𝔰.ϱ + 1`, which also fixes the last frame
  vector `z`, in position `𝔰.top`; `orbitPoint 𝔰.top l` is `l⁻¹ z`.
* Place data `F` gives measures on these groups (`F.measureH` on `besselH`) and a congruence
  subgroup `F.congruenceSubgroup`; `P.IsLargeLatticeData F` says that it is large lattice data at a
  finite place `P`.
* `Z` is a group between `F.congruenceSubgroup` and the integral unitary group, and `Z.besselVector`
  is the vector of the finite Bessel functions of the cosets of `F.congruenceSubgroup` in `Z`.
* `weylElem 𝔰.ϱ p` is the Weyl element of a sequence `p` of units. An element `w_p l⁻¹` with `l` in
  the floor group has head `p` and link `l⁻¹`. The sequence is a head for a gauge `Γ` (a family of
  compact bounds on entries) if its inverse partial products are bounded by the gauge.
-/

@[expose] public section

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure Set ENNReal SemilocalField FloorGroups InnerProductSpace
  ComplexOrder Function PlaceData Filter Finset

lemma sum_sum_mul_integral {𝕜 X j : Type*} [RCLike 𝕜] [MeasurableSpace X] [Fintype j]
    {μ : Measure X} (R : Matrix j j 𝕜) {f : j → j → X → 𝕜} (hf : ∀ a b : j, Integrable (f a b) μ) :
    ∑ a : j, ∑ b : j, R a b * ∫ x : X, f a b x ∂μ =
      ∫ x : X, ∑ a : j, ∑ b : j, R a b * f a b x ∂μ := by
  simp (disch := fun_prop) only [← integral_const_mul, ← integral_finsetSum]

section MatrixIntegralNonneg

variable {X j : Type} [MeasurableSpace X] [Fintype j] {μ : Measure X} {R : Matrix j j ℂ}
  {f : j → j → X → ℂ} (hf : ∀ a b : j, Integrable (f a b) μ)
  (h_nonneg : ∀ x : X, 0 ≤ ∑ a : j, ∑ b : j, R a b * f a b x)
include hf h_nonneg

/-- Let `R` be a complex matrix and `f a b` integrable functions. If `∑ a b, R a b * f a b x` is a
nonnegative real for every `x`, then `∑ a b, R a b * ∫ f a b` is a nonnegative real. -/
lemma sum_sum_mul_integral_nonneg :
    0 ≤ ∑ a : j, ∑ b : j, R a b * ∫ x : X, f a b x ∂μ :=
  TauCeti.sum_sum_mul_integral_nonneg R hf (.of_forall h_nonneg)

/-- Let `R` be a complex matrix and `f a b` integrable functions. If `∑ a b, R a b * f a b x` is a
nonnegative real for every `x`, then the lower Lebesgue integral of these values is the real part
of `∑ a b, R a b * ∫ f a b`. -/
lemma lintegral_ofReal_re_sum_sum_mul :
    ∫⁻ x : X, ENNReal.ofReal (∑ a : j, ∑ b : j, R a b * f a b x).re ∂μ =
      ENNReal.ofReal (∑ a : j, ∑ b : j, R a b * ∫ x : X, f a b x ∂μ).re := by
  have h_int : Integrable (fun x : X ↦ ∑ a : j, ∑ b : j, R a b * f a b x) μ := by fun_prop
  have h_re : (∑ a : j, ∑ b : j, R a b * ∫ x : X, f a b x ∂μ).re =
      ∫ x : X, (∑ a : j, ∑ b : j, R a b * f a b x).re ∂μ := by
    rw [sum_sum_mul_integral R hf]
    exact (integral_re h_int).symm
  have h_re_nonneg (x : X) : 0 ≤ (∑ a : j, ∑ b : j, R a b * f a b x).re :=
    (Complex.nonneg_iff.1 (h_nonneg x)).1
  rw [h_re]
  exact (ofReal_integral_eq_lintegral_ofReal h_int.re (.of_forall h_re_nonneg)).symm

end MatrixIntegralNonneg

/-- Let `φ` be a function on vectors over a finite place `A`, supported in `C ∩ Q` with `C` compact,
locally constant along `Q` at the points of `C`, and invariant on its support under a group `H` of
matrices in `GL n R`, where `R = P.integers` is the ring of integers. Then `φ` agrees on `Q` with a
compactly supported function `Φ` that is invariant under small translations and under `H`. -/
theorem exists_step_function_extension {A n : Type} {α : Type*} [Zero α] [SemilocalField A]
    [StarRing A] [P : IntegralPlace A] [Fintype n] [DecidableEq n] {G : Subgroup (GL n A)}
    {H : Subgroup G} (hH : H ≤ (intGL n P.integers).subgroupOf G) {Q C : Set (n → A)}
    (hC : IsCompact C) {φ : (n → A) → α} (h_supp : ∀ x : n → A, φ x ≠ 0 → x ∈ C ∩ Q)
    (h_inv : ∀ k ∈ H, ∀ x : n → A, φ x ≠ 0 → φ ((k : GL n A).val *ᵥ x) = φ x)
    (h_loc : ∀ e ∈ C, ∀ᶠ x : n → A in nhds e, x ∈ Q → φ x = φ e) :
    ∃ Φ : (n → A) → α,
      HasCompactSupport Φ ∧
      (∀ᶠ v : n → A in nhds 0, ∀ x : n → A, Φ (x + v) = Φ x) ∧
      (∀ k ∈ H, ∀ x : n → A, Φ ((k : GL n A).val *ᵥ x) = Φ x) ∧
      ∀ x ∈ Q, Φ x = φ x := by
  obtain ⟨Φ, hΦc, hΦt, hΦH, hΦQ⟩ := TauCeti.exists_hasCompactSupport_mulVec_eq_eqOn
    isOpen_O isCompact_O isTopologicallyNilpotent_ϖ (H := H.map G.subtype)
    (by rintro _ ⟨k, hk, rfl⟩; exact (mem_intGL.1 (hH hk)).1) hC h_supp h_loc
    (by rintro _ ⟨k, hk, rfl⟩; exact h_inv k hk)
  exact ⟨Φ, hΦc, hΦt, fun k hk x ↦ hΦH k ⟨k, hk, rfl⟩ x, hΦQ⟩

/-- The coordinate `(i, j)` of the orbital integral tensor `∫ W y ⊗ (W (γ⁻¹ * y))^* ∂μ`. -/
lemma besselOrbitalIntegral_apply {G I : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (W : G → EuclideanSpace ℂ I) (γ : G) (i j : I) :
    besselOrbitalIntegral μ W γ (i, j) = ∫ y : G, W y i * starRingEnd ℂ (W (γ⁻¹ * y) j) ∂μ :=
  rfl

/-- The orbital integral tensor `∫ W y ⊗ (W (γ⁻¹ * y))^* ∂μ` depends only on the values
`W (γ⁻¹ * y)` at the points `y` with `W y ≠ 0`. -/
lemma besselOrbitalIntegral_congr {G I : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    {W : G → EuclideanSpace ℂ I} {γ γ' : G}
    (h_eq : ∀ y : G, W y ≠ 0 → W (γ⁻¹ * y) = W (γ'⁻¹ * y)) :
    besselOrbitalIntegral μ W γ = besselOrbitalIntegral μ W γ' := by
  ext ⟨i, j⟩
  rw [besselOrbitalIntegral_apply, besselOrbitalIntegral_apply]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  by_cases hy : W y = 0
  · simp [hy]
  · simp only [h_eq y hy]

/-- If the orbital integral tensor `∫ W y ⊗ (W (γ⁻¹ * y))^* ∂μ` is not zero, then `W y` and
`W (γ⁻¹ * y)` are both nonzero for some `y`. -/
lemma exists_ne_zero_of_besselOrbitalIntegral_ne_zero {G I : Type*} [Group G] [MeasurableSpace G]
    {μ : Measure G} {W : G → EuclideanSpace ℂ I} {γ : G} (h_ne : besselOrbitalIntegral μ W γ ≠ 0) :
    ∃ y : G, W y ≠ 0 ∧ W (γ⁻¹ * y) ≠ 0 := by
  by_contra! h_zero
  refine h_ne (PiLp.ext fun (i, j) ↦ ?_)
  rw [besselOrbitalIntegral_apply]
  refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
  by_cases hy : W y = 0
  · simp [hy]
  · simp [h_zero y hy]

/-- Two units of a finite place whose quotient is a unit of the ring of integers `O` (also written
`P.integers`) have the same modulus. -/
lemma IntegralPlace.modulus_eq_of_inv_mul_mem_units {A : Type} [SemilocalField A] [StarRing A]
    [P : IntegralPlace A] {a b : Aˣ} (hab : a⁻¹ * b ∈ (O : Subring A).units) :
    P.modulus b = P.modulus a := by
  obtain ⟨h_int, h_inv_int⟩ := (Submonoid.mem_units_iff _ _).1 hab
  have h_one : P.modulus (a⁻¹ * b : Aˣ) = 1 :=
    (modulus_le_one _ h_int).antisymm <| ENNReal.inv_le_one.1 <|
      (P.modulus_inv (a⁻¹ * b)).symm.trans_le (modulus_le_one _ h_inv_int)
  rw [← mul_one (P.modulus a), ← h_one, ← map_mul, ← Units.val_mul, mul_inv_cancel_left]

section Correlation


variable {A ι : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A] {m : ℕ} {T : 𝔰.Form A}
  [P : IntegralPlace A] [IsHermitianUnit T.splitGram] [Fintype ι] [DecidableEq ι]
  {F : PlaceData ι T (m + 1)} (Z : F.IntermediateGroup) (p q : ℕ → Aˣ)

/-- The normalized orbital integral at the element `w_p l⁻¹` with head `p` and link `l⁻¹`, where
`w_p` is the Weyl element `weylElem 𝔰.ϱ p`: the density `F.headDensity 𝔰.ϱ p 1` times the
correlations of the finite Bessel vector of `Z` with its translate by `w_p l⁻¹`, indexed by pairs of
cosets. Functions of the link are written below as functions of its inverse `l`. -/
def PlaceData.scaledOrbitalIntegral (l : T.G) : EuclideanSpace ℂ (Z.Cosets × Z.Cosets) :=
  (F.headDensity 𝔰.ϱ p 1).toReal •
    besselOrbitalIntegral F.groupMeasure Z.besselVector (weylElem 𝔰.ϱ p * l⁻¹)

/-- The coordinate of the finite Bessel vector of `Z` at a coset `c` of `F.congruenceSubgroup` in
`Z`, in terms of the chosen representative `c.out`. -/
lemma PlaceData.besselVector_apply (x : T.G) (c : Z.Cosets) :
    Z.besselVector x c = P.extendedBesselChar F.levelUnit (x * (c.out : T.G)⁻¹) :=
  rfl

/-- Let `F` be a place datum of the form `T`, whose Gram matrix `T.splitGram` is hermitian and
invertible, and let `Z` be a group between `F.congruenceSubgroup` and the integral unitary group.
The finite Bessel vector of `Z`, whose coordinates are right translates of the Bessel function
`P.extendedBesselChar F.levelUnit`, is left invariant under the elements of `F.congruenceSubgroup`
in `besselH`, the fixer of the hyperbolic pairs and the last frame vector. -/
lemma PlaceData.besselVector_mul_left {k : T.G} (hk : k ∈ besselH ⊓ F.congruenceSubgroup)
    (x : T.G) :
    Z.besselVector (k * x) = Z.besselVector x := by
  ext c
  -- `k` lies in the coset `1 * F.congruenceSubgroup`, and the character of `1` is trivial.
  rw [besselVector_apply, besselVector_apply, mul_assoc,
    P.extendedBesselChar_besselS_mul (mem_partialUnitriangularGroup_of_mem_floorGroup hk.1)
      (one_mem besselU) (by simpa using hk.2)]
  simp [simpleRootSum_eq_zero_of_mem_besselH (one_mem T.besselH)]

/-- The finite Bessel vector of `Z`, whose coordinates are translates of the Bessel function
`P.extendedBesselChar F.levelUnit`, is right invariant under the congruence group
`F.congruenceSubgroup`, which `Z` normalises. -/
lemma PlaceData.besselVector_mul_right (x : T.G) {k : T.G} (hk : k ∈ F.congruenceSubgroup) :
    Z.besselVector (x * k) = Z.besselVector x := by
  ext c
  apply IntegralPlace.extendedBesselChar_eq_of_inv_mul_mem
  simpa [mul_assoc] using (Z.le_normalizer_congruenceSubgroup c.out.property k).1 hk

/-- The finite Bessel vector of `Z` is a continuous function on the unitary group `T.G`. -/
@[fun_prop] lemma PlaceData.continuous_besselVector : Continuous Z.besselVector := by
  fun_prop [IntermediateGroup.besselVector]

/-- The integrand of the pairing of the scaled orbital integrals with heads `p`, `q` at the inverse
link `l`, on two copies of the group: with `W` the finite Bessel vector of `Z`, its value at
`(y₁, y₂)` is `⟪W y₁, W y₂⟫ * ⟪W ((w_q l⁻¹)⁻¹ y₂), W ((w_p l⁻¹)⁻¹ y₁)⟫`. -/
def PlaceData.unfoldedPairing (l : T.G) (y : T.G × T.G) : ℂ :=
  ⟪Z.besselVector y.1, Z.besselVector y.2⟫_ℂ *
    ⟪Z.besselVector ((weylElem 𝔰.ϱ q * l⁻¹)⁻¹ * y.2),
      Z.besselVector ((weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y.1)⟫_ℂ

/-- The integrand `unfoldedPairing Z p q l y` is continuous in the inverse link `l` and the pair
`y` of group variables together. -/
@[fun_prop] lemma PlaceData.continuous_unfoldedPairing :
    Continuous fun z : T.G × T.G × T.G ↦ unfoldedPairing Z p q z.1 z.2 := by
  fun_prop [unfoldedPairing]

omit [IntegralPlace A] [IsHermitianUnit T.splitGram] in
/-- Factors in `besselH`, the fixer of the hyperbolic pairs and the last frame vector, do not change
the last diagonal entry of `T.frameGram x`, the matrix of products of the frame with its image under
`x`: for `g`, `k` in `besselH` the entries at `g x k` and at `x` agree. -/
lemma frameGram_top_eq_of_mem_besselH {g k : T.G} (hg : g ∈ T.besselH) (hk : k ∈ T.besselH)
    (x : T.G) :
    T.frameGram (g * x * k : T.G) 𝔰.top 𝔰.top = T.frameGram x 𝔰.top 𝔰.top := by
  have h_le : T.besselH ≤ T.partialUnitriangularGroup (𝔰.top + 1) ⊓ T.floorGroup 𝔰.top :=
    partialUnitriangularGroup_inf_floorGroup_last.ge
  rw [(frameGram_diag_mul (h_le hk) _).2, (frameGram_diag_mul (h_le hg) x).1]

/-- For `s` in the floor group `T.floorGroup 𝔰.ϱ`, which commutes with the Weyl element
`weylElem 𝔰.ϱ r` (written `w_r`), one has `(w_r * (a * s⁻¹)⁻¹)⁻¹ * (s * x) = a * w_r⁻¹ * x` for all
`a`, `x`. -/
lemma inv_weylElem_mul_inv_mul {A : Type} {𝔰 : Shape} [SemilocalField A] [StarRing A]
    {T : 𝔰.Form A} {s : T.G} (hs : s ∈ T.floorGroup 𝔰.ϱ) (a x : T.G)
    (r : ℕ → Aˣ) :
    (weylElem 𝔰.ϱ r * (a * s⁻¹)⁻¹)⁻¹ * (s * x) = a * (weylElem 𝔰.ϱ r)⁻¹ * x :=
  calc (weylElem 𝔰.ϱ r * (a * s⁻¹)⁻¹)⁻¹ * (s * x)
    _ = a * s⁻¹ * ((weylElem 𝔰.ϱ r)⁻¹ * (s * x)) := by group
    _ = a * s⁻¹ * (s * ((weylElem 𝔰.ϱ r)⁻¹ * x)) := by rw [(weylElem_mul_left_comm hs).2]
    _ = a * (weylElem 𝔰.ϱ r)⁻¹ * x := by group

namespace IntegralPlace.IsLargeLatticeData

variable [h : P.IsLargeLatticeData F]

include h in
/-- At a large lattice datum `F`, some `Γ : Gauge F` (a scale: a notion of size with a loss
Λ = `Γ.loss`) makes every sequence of units `r` near `p`, and every one near `q`, a head of length
`𝔰.ϱ` (`Γ.IsHead 𝔰.ϱ r`). This means that the inverses of the products `r 0 * ⋯ * r (l-1)`,
`l ≤ 𝔰.ϱ`, have size 1. -/
lemma exists_gauge_isHead :
    ∃ Γ : Gauge F,
      (∀ᶠ r : ℕ → Aˣ in nhds p, Γ.IsHead 𝔰.ϱ r) ∧
      ∀ᶠ r : ℕ → Aˣ in nhds q, Γ.IsHead 𝔰.ϱ r := by
  -- Take the gauge of scale `star α * α` for a unit `α` close to `0`: as `O` is open, this scale
  -- absorbs the finitely many inverse products, locally uniformly in the head.
  let Bounded (a : A) (r : ℕ → Aˣ) : Prop :=
    ∀ i ≤ 𝔰.ϱ, (star a * a) ^ 1 * (∏ l ∈ range i, r l)⁻¹.val ∈ O
  have near (r₀ : ℕ → Aˣ) : ∀ᶠ a : A in nhds 0, ∀ᶠ r : ℕ → Aˣ in nhds r₀, Bounded a r :=
    Eventually.curry_nhds (p := fun z : A × (ℕ → Aˣ) ↦ Bounded z.1 z.2) <|
      (finite_le_nat 𝔰.ϱ).eventually_all.2 fun i _ ↦
        ContinuousAt.eventually_mem (by fun_prop) (isOpen_O.mem_nhds (by simp))
  -- Units are dense, since almost every element is a unit.
  obtain ⟨_, ⟨α, rfl⟩, hp, hq⟩ :=
    (dense_of_ae P.ae_isUnit).inter_nhds_nonempty ((near p).and (near q))
  exact ⟨gauge (star α * α) (by simpa using hp.self_of_nhds 0 (Nat.zero_le _))
    (by simp [mul_comm]), hp, hq⟩

/-- If `F` is a large lattice datum of the form `T` of shape `𝔰` over a finite place `A`, `Z` is a
group between `F.congruenceSubgroup` and the integral unitary group, and `p` is a sequence of units
in `A`, then for `z = (r, s)` near `(p, 1)` with `s` in the floor group `T.floorGroup 𝔰.ϱ`, the
orbital integral `besselOrbitalIntegral F.groupMeasure Z.besselVector (weylElem 𝔰.ϱ r * (l * s)⁻¹)`
equals `besselOrbitalIntegral F.groupMeasure Z.besselVector (weylElem 𝔰.ϱ p * l⁻¹)` for all `l` in
`T.floorGroup 𝔰.ϱ` at once. -/
private lemma eventually_besselOrbitalIntegral_mul_eq_self :
    ∀ᶠ z : (ℕ → Aˣ) × T.G in nhds (p, 1), z.2 ∈ T.floorGroup 𝔰.ϱ →
      ∀ l ∈ T.floorGroup 𝔰.ϱ,
        besselOrbitalIntegral F.groupMeasure Z.besselVector (weylElem 𝔰.ϱ z.1 * (l * z.2)⁻¹) =
          besselOrbitalIntegral F.groupMeasure Z.besselVector (weylElem 𝔰.ϱ p * l⁻¹) := by
  -- For heads of a gauge, the integrand of `besselOrbitalIntegral` vanishes off the compact set
  -- `Γ.orbitalSupport` (`Gauge.hasMatrixSize_of_ne_zero`). For `z` near `(p, 1)` the argument
  -- changes, for all `y` in `Γ.orbitalSupport`, by a right translation from `F.congruenceSubgroup`.
  obtain ⟨Γ, head_p, -⟩ := h.exists_gauge_isHead p p
  have cong_open : IsOpen (F.congruenceSubgroup : Set T.G) := unitaryLevel_open_compact.1
  have near_cong : ∀ᶠ z : (ℕ → Aˣ) × T.G in nhds (p, 1), ∀ y ∈ Γ.orbitalSupport,
      y⁻¹ * weylElem 𝔰.ϱ p * z.2 * (weylElem 𝔰.ϱ z.1)⁻¹ * y ∈ F.congruenceSubgroup :=
    Γ.isCompact_orbitalSupport.eventually_forall_of_forall_eventually fun y _ ↦
      -- At `(p, 1)` the product is `1`, which lies in the open group `F.congruenceSubgroup`.
      (cong_open.preimage (by fun_prop)).mem_nhds (by simp)
  filter_upwards [near_cong, continuousAt_fst head_p] with ⟨r, s⟩ h_cong head_r hs l hl
  have W_eq (y : T.G) (hy : Z.besselVector y ≠ 0) :
      Z.besselVector ((weylElem 𝔰.ϱ r * (l * s)⁻¹)⁻¹ * y) =
        Z.besselVector ((weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y) := by
    by_contra h_ne
    -- One of the two values is nonzero; with `Z.besselVector y ≠ 0` this puts `y` in
    -- `Γ.orbitalSupport`.
    have hC : y ∈ Γ.orbitalSupport := by
      obtain h_r | h_p := Ne.ne_or_ne 0 h_ne
      · exact Γ.hasMatrixSize_of_ne_zero (isCut_besselVector Z) head_r (inv_mem (mul_mem hl hs)) hy
          h_r
      · exact Γ.hasMatrixSize_of_ne_zero (isCut_besselVector Z) head_p.self_of_nhds (inv_mem hl) hy
          h_p
    have h_arg : (weylElem 𝔰.ϱ r * (l * s)⁻¹)⁻¹ * y =
        (weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y *
          (y⁻¹ * weylElem 𝔰.ϱ p * s * (weylElem 𝔰.ϱ r)⁻¹ * y) := by
      group
    exact h_ne (by rw [h_arg, besselVector_mul_right Z _ (h_cong y hC)])
  exact besselOrbitalIntegral_congr F.groupMeasure W_eq

/-- Let `F` be a large lattice datum. The scaled orbital integral `scaledOrbitalIntegral Z p l` is a
density depending on `p` times `∫ W y ⊗ (W (l w_p⁻¹ y))^*` over the unitary group, with `W` the
finite Bessel vector of `Z` and `w_p` the Weyl element of the head `p`. For `z = (r, s)` near
`(p, 1)` with `s` in the floor group G^(ϱ), it does not change when `p` is replaced by `r` and `l`
by `l * s`, for all `l` in G^(ϱ) at once. -/
lemma eventually_scaledOrbitalIntegral_mul_eq_self :
    ∀ᶠ z : (ℕ → Aˣ) × T.G in nhds (p, 1), z.2 ∈ T.floorGroup 𝔰.ϱ →
      ∀ l ∈ T.floorGroup 𝔰.ϱ, scaledOrbitalIntegral Z z.1 (l * z.2) = scaledOrbitalIntegral Z p
        l := by
  -- Near `p`, the head density is locally constant, while
  -- `eventually_besselOrbitalIntegral_mul_eq_self` handles the orbital integral factor.
  have near_unit : ∀ᶠ r : ℕ → Aˣ in nhds p, ∀ j ∈ range 𝔰.ϱ, (p j)⁻¹ * r j ∈ O.units := by
    refine (range 𝔰.ϱ).eventually_all.2 fun j _ ↦ ?_
    have h_cont : Continuous fun r : ℕ → Aˣ ↦ (p j)⁻¹ * r j := by fun_prop
    exact h_cont.continuousAt.eventually_mem ((O.isOpen_units isOpen_O).mem_nhds (by simp))
  filter_upwards [eventually_besselOrbitalIntegral_mul_eq_self Z p, continuousAt_fst near_unit]
    with ⟨r, s⟩ h_orb h_unit hs l hl
  have modulus_eq (j : ℕ) (hj : j ∈ range 𝔰.ϱ) : P.modulus (r j) = P.modulus (p j) :=
    modulus_eq_of_inv_mul_mem_units (h_unit j hj)
  have density_eq : F.headDensity 𝔰.ϱ r 1 = F.headDensity 𝔰.ϱ p 1 := by
    unfold headDensity
    exact prod_congr rfl fun j hj ↦ by simp [modulus_eq j hj]
  rw [scaledOrbitalIntegral, scaledOrbitalIntegral, density_eq, h_orb hs l hl]

/-- Let `F` be a large lattice datum. The scaled orbital integral `scaledOrbitalIntegral Z p l`
vanishes for `l` in the floor group `T.floorGroup 𝔰.ϱ` outside some compact set. -/
lemma exists_isCompact_scaledOrbitalIntegral_support :
    ∃ C : Set T.G, IsCompact C ∧ ∀ l ∈ T.floorGroup 𝔰.ϱ,
      scaledOrbitalIntegral Z p l ≠ 0 → l ∈ C := by
  -- If the integral at `l` is not zero, some `y` and `y' = l w⁻¹ y` lie in the compact set
  -- `Γ.orbitalSupport`, where `w` is the Weyl element of `p`, and `l = y' y⁻¹ w`.
  obtain ⟨Γ, hp⟩ : ∃ Γ : Gauge F, Γ.IsHead 𝔰.ϱ p :=
    (h.exists_gauge_isHead p p).imp fun Γ ⟨h_near, _⟩ ↦ h_near.self_of_nhds
  have h_cut : F.IsCut Z.besselVector := isCut_besselVector Z
  refine ⟨(fun (y, y') ↦ y' * y⁻¹ * weylElem 𝔰.ϱ p) '' Γ.orbitalSupport ×ˢ Γ.orbitalSupport,
    (Γ.isCompact_orbitalSupport.prod Γ.isCompact_orbitalSupport).image (by fun_prop),
    fun l hl h_ne ↦ ?_⟩
  obtain ⟨y, hy, hy'⟩ :=
    exists_ne_zero_of_besselOrbitalIntegral_ne_zero (right_ne_zero_of_smul h_ne)
  have y_mem : y ∈ Γ.orbitalSupport := Γ.hasMatrixSize_of_ne_zero h_cut hp (inv_mem hl) hy hy'
  set y' : T.G := (weylElem 𝔰.ϱ p * l⁻¹)⁻¹ * y
  -- The two points change roles for the head `star p` and the link `l`.
  have h_back : (weylElem 𝔰.ϱ (star p) * l)⁻¹ * y' = y := by
    simp [y', mul_assoc, (weylElem_mul_left_comm hl).1]
  have y'_mem : y' ∈ Γ.orbitalSupport :=
    Γ.hasMatrixSize_of_ne_zero h_cut hp.star_head hl hy' (by rwa [h_back])
  exact ⟨(y, y'), ⟨y_mem, y'_mem⟩, by simp [y']⟩

/-- At a large lattice datum `F` and for `l` in the floor group G^(ϱ), the pairing of the scaled
orbital integrals with heads `p`, `q` at `l` is the density `F.headDensity 𝔰.ϱ p q` of the two heads
times the integral of the integrand `unfoldedPairing Z p q l` over two copies of the group. -/
lemma inner_scaledOrbitalIntegral {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    ⟪scaledOrbitalIntegral Z p l, scaledOrbitalIntegral Z q l⟫_ℂ = (F.headDensity 𝔰.ϱ p q).toReal *
      ∫ y : T.G × T.G, unfoldedPairing Z p q l y ∂F.groupMeasure.prod F.groupMeasure := by
  obtain ⟨Γ, hp, hq⟩ := h.exists_gauge_isHead p q
  have h_density : ((F.headDensity 𝔰.ϱ p q).toReal : ℂ) =
      (F.headDensity 𝔰.ϱ p 1).toReal * (F.headDensity 𝔰.ϱ q 1).toReal := by
    simp [headDensity, mul_rpow_of_nonneg, mul_pow, prod_mul_distrib]
  have h_inner : ⟪besselOrbitalIntegral F.groupMeasure Z.besselVector (weylElem 𝔰.ϱ p * l⁻¹),
      besselOrbitalIntegral F.groupMeasure Z.besselVector (weylElem 𝔰.ϱ q * l⁻¹)⟫_ℂ =
        ∫ y : T.G × T.G, unfoldedPairing Z p q l y ∂F.groupMeasure.prod F.groupMeasure := by
    simpa only [unfoldedPairing, inner_conj_symm] using
      Γ.inner_besselOrbitalIntegral (μ := F.groupMeasure) (isCut_besselVector Z)
        (continuous_besselVector Z) hp.self_of_nhds hq.self_of_nhds (inv_mem hl)
  rw [scaledOrbitalIntegral, scaledOrbitalIntegral, inner_smul_left_eq_smul,
    inner_smul_right_eq_smul, h_inner, h_density]
  simp [mul_assoc]

variable {p q} in
/-- Let `p` and `q` be heads for a gauge `Γ` of a large lattice datum, and let `l` lie in the floor
group G^(ϱ). If the integrand `unfoldedPairing Z p q l` of the pairing of the scaled orbital
integrals is nonzero at `(y₁, y₂)`, then the entries of `y₁` and `y₂` have size `60 * 𝔰.n ^ 2` for
`Γ`. -/
lemma hasMatrixSize_of_unfoldedPairing_ne_zero {Γ : Gauge F} (hp : Γ.IsHead 𝔰.ϱ p)
    (hq : Γ.IsHead 𝔰.ϱ q) {l y₁ y₂ : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ)
    (h_ne : unfoldedPairing Z p q l (y₁, y₂) ≠ 0) :
    y₁ ∈ Γ.orbitalSupport ∧ y₂ ∈ Γ.orbitalSupport := by
  -- Both inner products in the integrand are nonzero, hence so are all four vectors.
  have h_cut : F.IsCut Z.besselVector := isCut_besselVector Z
  refine ⟨Γ.hasMatrixSize_of_ne_zero h_cut hp (inv_mem hl) ?_ ?_,
    Γ.hasMatrixSize_of_ne_zero h_cut hq (inv_mem hl) ?_ ?_⟩ <;> refine fun h_zero ↦ h_ne ?_ <;>
    simp only [unfoldedPairing, h_zero, inner_zero_left, inner_zero_right, zero_mul, mul_zero]

/-- At a large lattice datum `F` there is a finite constant `C` such that the integral over `k` of
the norm of the integrand `unfoldedPairing Z p q (k * l) (y₁, y₂)` is at most `C` times the norm of
`⟪W y₁, W y₂⟫`, with `W` the finite Bessel vector of `Z`. Here `k` is integrated against
`F.quotientMeasureFrom i`, the convolution of the measures of the floors from `i` on. -/
lemma exists_lintegral_enorm_unfoldedPairing_le (i : ℕ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ l y₁ y₂ : T.G,
      ∫⁻ k : T.G, ‖unfoldedPairing Z p q (k * l) (y₁, y₂)‖ₑ ∂F.quotientMeasureFrom i ≤
        ‖⟪Z.besselVector y₁, Z.besselVector y₂⟫_ℂ‖ₑ * C := by
  obtain ⟨Γ, -⟩ := h.exists_gauge_isHead p q
  let W : T.G → EuclideanSpace ℂ Z.Cosets := Z.besselVector
  -- The integrals `∫ ‖⟪W (k * a), W (k * b)⟫_ℂ‖` over these floors are at most `C < ∞`.
  obtain ⟨C, hC, h_bd⟩ :=
    (Γ.isPairingKernel_frameCorrelation_one (isCut_besselVector Z) 0).exists_lintegral_le i
  refine ⟨C, hC, fun l y₁ y₂ ↦ ?_⟩
  let a : T.G := l * ((weylElem 𝔰.ϱ q)⁻¹ * y₂)
  let b : T.G := l * ((weylElem 𝔰.ϱ p)⁻¹ * y₁)
  have h_pair : ∫⁻ k, ‖⟪W (k * a), W (k * b)⟫_ℂ‖ₑ ∂F.quotientMeasureFrom i ≤ C := by
    simpa [W, frameCorrelation] using h_bd a b
  calc ∫⁻ k, ‖unfoldedPairing Z p q (k * l) (y₁, y₂)‖ₑ ∂F.quotientMeasureFrom i
    _ = ‖⟪W y₁, W y₂⟫_ℂ‖ₑ * ∫⁻ k, ‖⟪W (k * a), W (k * b)⟫_ℂ‖ₑ ∂F.quotientMeasureFrom i := by
      simp [W, a, b, unfoldedPairing, mul_assoc, lintegral_const_mul']
    _ ≤ ‖⟪W y₁, W y₂⟫_ℂ‖ₑ * C := by gcongr

/-- Let `F` be a large lattice datum, `i ≥ 𝔰.ϱ`, and `l` in the floor group `T.floorGroup 𝔰.ϱ`. The
integrand `unfoldedPairing Z p q (k * l) (y₁, y₂)` of the pairing of the scaled orbital integrals at
`k * l` is integrable in `(k, y₁, y₂)`. Here `k` is integrated against `F.quotientMeasureFrom i`,
the convolution of the measures of the floors from `i` on. -/
lemma integrable_unfoldedPairing {i : ℕ} (hi : 𝔰.ϱ ≤ i) {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    Integrable (fun z : T.G × T.G × T.G ↦ unfoldedPairing Z p q (z.1 * l) z.2)
      ((F.quotientMeasureFrom i).prod (F.groupMeasure.prod F.groupMeasure)) := by
  -- The integral of the norm over `k` is bounded by a continuous function of the two group
  -- variables, and it vanishes off a compact set.
  obtain ⟨Γ, hp, hq⟩ := h.exists_gauge_isHead p q
  let Φ (k : T.G) (y : T.G × T.G) : ℂ := unfoldedPairing Z p q (k * l) y
  let B (y : T.G × T.G) : ℂ := ⟪Z.besselVector y.1, Z.besselVector y.2⟫_ℂ
  have hΦ : Measurable (uncurry Φ) := Continuous.measurable (by fun_prop)
  have hB : Continuous B := by fun_prop
  let M₂ : Measure (T.G × T.G) := F.groupMeasure.prod F.groupMeasure
  obtain ⟨C, hC, h_le⟩ : ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ y : T.G × T.G, ∫⁻ k, ‖Φ k y‖ₑ ∂F.quotientMeasureFrom i ≤ ‖B y‖ₑ * C :=
    (exists_lintegral_enorm_unfoldedPairing_le Z p q i).imp
      fun C ⟨hC, h_bd⟩ ↦ ⟨hC, fun (y₁, y₂) ↦ h_bd l y₁ y₂⟩
  have h_supp : support (fun y : T.G × T.G ↦ ∫⁻ k, ‖Φ k y‖ₑ ∂F.quotientMeasureFrom i) ⊆
      Γ.orbitalSupport ×ˢ Γ.orbitalSupport := by
    rintro ⟨y₁, y₂⟩ hy
    obtain ⟨k, hk, h_ne⟩ : ∃ k ∈ T.floorGroup i, ‖Φ k (y₁, y₂)‖ₑ ≠ 0 :=
      exists_ne_zero_of_ae (ae_descConv_mem ae_floorMeasure_mem) hy
    exact hasMatrixSize_of_unfoldedPairing_ne_zero Z hp.self_of_nhds hq.self_of_nhds
      (mul_mem (floorGroup_anti hi hk) hl) (eNorm_ne_zero.1 h_ne)
  have hB_int : IntegrableOn B (Γ.orbitalSupport ×ˢ Γ.orbitalSupport) M₂ :=
    hB.continuousOn.integrableOn_compact
      (Γ.isCompact_orbitalSupport.prod Γ.isCompact_orbitalSupport)
  refine ⟨hΦ.aestronglyMeasurable, ?_⟩
  calc ∫⁻ z, ‖uncurry Φ z‖ₑ ∂(F.quotientMeasureFrom i).prod M₂
    _ = ∫⁻ y, ∫⁻ k, ‖Φ k y‖ₑ ∂F.quotientMeasureFrom i ∂M₂ :=
      lintegral_prod_symm _ hΦ.eNorm.aemeasurable
    _ = ∫⁻ y in Γ.orbitalSupport ×ˢ Γ.orbitalSupport,
          ∫⁻ k, ‖Φ k y‖ₑ ∂F.quotientMeasureFrom i ∂M₂ :=
      (setLIntegral_eq_of_support_subset h_supp).symm
    _ ≤ ∫⁻ y in Γ.orbitalSupport ×ˢ Γ.orbitalSupport, ‖B y‖ₑ * C ∂M₂ := lintegral_mono h_le
    _ = (∫⁻ y in Γ.orbitalSupport ×ˢ Γ.orbitalSupport, ‖B y‖ₑ ∂M₂) * C :=
      lintegral_mul_const' C _ hC.ne
    _ < ∞ := ENNReal.mul_lt_top hB_int.hasFiniteIntegral hC

/-- If `F` is a large lattice datum and `l` lies in `T.floorGroup 𝔰.ϱ`, the group fixing every basis
vector of floor below `𝔰.ϱ`, then the inner product of `scaledOrbitalIntegral Z p (k * l)` and
`scaledOrbitalIntegral Z q (k * l)` is integrable in `k` for `F.measureH`. -/
lemma integrable_inner_scaledOrbitalIntegral {l : T.G} (hl : l ∈ T.floorGroup 𝔰.ϱ) :
    Integrable (fun k : T.G ↦ ⟪scaledOrbitalIntegral Z p (k * l),
      scaledOrbitalIntegral Z q (k * l)⟫_ℂ) F.measureH := by
  have h_mem : ∀ᵐ k : T.G ∂F.measureH, k ∈ besselH := F.ae_measureH_mem_besselH
  have h_top : F.quotientMeasureFrom 𝔰.ϱ.succ = F.measureH := by simp [descConv]
  have h_int : Integrable (fun k : T.G ↦ ∫ y : T.G × T.G, unfoldedPairing Z p q (k * l) y
      ∂F.groupMeasure.prod F.groupMeasure) F.measureH := by
    rw [← h_top]
    exact (integrable_unfoldedPairing Z p q 𝔰.ϱ.le_succ hl).integral_prod_left
  refine (h_int.const_mul (F.headDensity 𝔰.ϱ p q).toReal).congr ?_
  filter_upwards [h_mem] with k hk
  exact (inner_scaledOrbitalIntegral Z p q (mul_mem (floorGroup_anti 𝔰.ϱ.le_succ hk) hl)).symm

omit h in
/-- For `a` and `s` in the floor group `T.floorGroup 𝔰.ϱ`, the integrand `unfoldedPairing Z p q` at
the inverse link `a * s⁻¹` and the pair `(s * y, s * y * x)` is ⟪W (s y), W (s y x)⟫ times ⟪W (r (a
w_p⁻¹ y) x), W (a w_p⁻¹ y)⟫. Here `W = Z.besselVector`, `w_p = weylElem 𝔰.ϱ p` and
`r = weylRatio 𝔰.ϱ p q = w_q⁻¹ w_p`. -/
lemma _root_.New.Floors.PlaceData.unfoldedPairing_mul_inv {a s : T.G} (ha : a ∈ T.floorGroup 𝔰.ϱ)
    (hs : s ∈ T.floorGroup 𝔰.ϱ) (x y : T.G) :
    unfoldedPairing Z p q (a * s⁻¹) (s * y, s * y * x) =
      ⟪Z.besselVector (s * y), Z.besselVector (s * y * x)⟫_ℂ *
        ⟪Z.besselVector (weylRatio 𝔰.ϱ p q * (a * (weylElem 𝔰.ϱ p)⁻¹ * y) * x),
          Z.besselVector (a * (weylElem 𝔰.ϱ p)⁻¹ * y)⟫_ℂ := by
  -- The Weyl elements commute with the floor group.
  have h_ratio : weylRatio 𝔰.ϱ p q * (a * (weylElem 𝔰.ϱ p)⁻¹ * y) * x =
      a * (weylElem 𝔰.ϱ q)⁻¹ * (y * x) := by
    rw [weylRatio, mul_assoc a, mul_assoc _ (weylElem 𝔰.ϱ p), (weylElem_mul_left_comm ha).1,
      (weylElem_mul_left_comm ha).2]
    group
  simp only [unfoldedPairing, mul_assoc s y x, inv_weylElem_mul_inv_mul hs, h_ratio]

/-- The top-floor substitution `(((k, τ), (g, σ)), (x, y)) ↦ (k τ (g σ)⁻¹, g σ y, g σ y x)`. -/
private abbrev unfoldedPairingSubstMap :
    ((T.G × T.G) × (T.G × T.G)) × (T.G × T.G) → T.G × T.G × T.G :=
  fun (((k, τ), (g, σ)), (x, y)) ↦ (k * τ * (g * σ)⁻¹, g * σ * y, g * σ * y * x)

/-- The source measure `(F.measureH × F.floorMeasure 𝔰.ϱ)² × (F.groupMeasure ×
F.partialGroupMeasure 0 𝔰.ϱ)` for `unfoldedPairingSubstMap`. -/
private abbrev unfoldedPairingSrcMeasure :
    Measure (((T.G × T.G) × (T.G × T.G)) × (T.G × T.G)) :=
  let ηθ : Measure (T.G × T.G) := F.measureH.prod (F.floorMeasure 𝔰.ϱ)
  (ηθ.prod ηθ).prod (F.groupMeasure.prod (F.partialGroupMeasure 0 𝔰.ϱ))

/-- The target measure `F.partialGroupMeasure 𝔰.ϱ 2 × F.groupMeasure²` for
`unfoldedPairingSubstMap`. -/
private abbrev unfoldedPairingDstMeasure : Measure (T.G × T.G × T.G) :=
  (F.partialGroupMeasure 𝔰.ϱ 2).prod (F.groupMeasure.prod F.groupMeasure)

/-- The top-floor integrand before the unfolded pairing substitution. -/
private abbrev topFloorIntegrand (φ : T.G → ℂ) : ((T.G × T.G) × (T.G × T.G)) × (T.G × T.G) → ℂ :=
  fun (((k, τ), (g, σ)), (x, y)) ↦
    let W := Z.besselVector
    let z : T.G := k * τ * (weylElem 𝔰.ϱ p)⁻¹ * y
    φ (σ * τ⁻¹) * ⟪W (g * σ * y), W (g * σ * y * x)⟫_ℂ * ⟪W (weylRatio 𝔰.ϱ p q * z * x), W z⟫_ℂ

/-- The substitution `unfoldedPairingSubstMap` is measure-preserving from
`unfoldedPairingSrcMeasure` to `unfoldedPairingDstMeasure`. -/
private lemma measurePreserving_unfoldedPairing_map :
    MeasurePreserving (unfoldedPairingSubstMap (T := T))
      (unfoldedPairingSrcMeasure (F := F)) (unfoldedPairingDstMeasure (F := F)) := by
  let μ_top : Measure T.G := F.partialGroupMeasure 𝔰.ϱ 2
  let ηθ : Measure (T.G × T.G) := F.measureH.prod (F.floorMeasure 𝔰.ϱ)
  let M₂ : Measure (T.G × T.G) := F.groupMeasure.prod F.groupMeasure
  let ν : Measure (T.G × T.G) := F.groupMeasure.prod (F.partialGroupMeasure 0 𝔰.ϱ)
  -- Build the map by composing `partialGroupMeasure_top`, the skew translation, and `descConv_add`.
  have h_mul : MeasurePreserving (fun u : T.G × T.G ↦ u.1 * u.2) ηθ μ_top :=
    ⟨measurable_mul, partialGroupMeasure_top.symm⟩
  have h_skew : MeasurePreserving (fun u : T.G × T.G ↦ (u.1 * u.2⁻¹, u.2))
      (μ_top.prod μ_top) (μ_top.prod μ_top) :=
    measurePreserving_swap.comp (((MeasurePreserving.id μ_top).skew_product
      (g := fun s a : T.G ↦ a * s⁻¹) (by fun_prop)
      (ae_partialGroupMeasure_mem.mono fun s hs ↦ by
        rw [← mconv_dirac, partialGroupMeasure_mconv_dirac rfl (inv_mem hs)])).comp
      measurePreserving_swap)
  have hM : μ_top ∗ₘ F.partialGroupMeasure 0 𝔰.ϱ = F.groupMeasure := by
    simpa [μ_top, groupMeasure, partialGroupMeasure] using (descConv_add 𝔰.ϱ 2 0).symm
  have h_base : MeasurePreserving
      (fun u : T.G × T.G × T.G ↦ (u.1 * u.2.2, u.1 * u.2.2 * u.2.1)) (μ_top.prod ν) M₂ :=
    ((measurePreserving_prod_mul_swap F.groupMeasure F.groupMeasure).comp
      ((MeasurePreserving.id F.groupMeasure).prod ⟨measurable_mul, hM⟩)).comp
      ((measurePreserving_prodAssoc F.groupMeasure μ_top _).comp
        ((measurePreserving_swap.prod (MeasurePreserving.id _)).comp
          (measurePreserving_prodAssoc μ_top F.groupMeasure _).symm))
  exact ((MeasurePreserving.id μ_top).prod h_base).comp
    ((measurePreserving_prodAssoc μ_top μ_top ν).comp
      ((h_skew.comp (h_mul.prod h_mul)).prod (MeasurePreserving.id ν)))

/-- The substitution `unfoldedPairingSubstMap` is measure-preserving from
`unfoldedPairingSrcMeasure` to `unfoldedPairingDstMeasure`, and carries
`Φ (l, y) = φ l⁻¹ * unfoldedPairing Z p q l y` a.e. to the integrand `Ψ` of `F.floorForm 𝔰.ϱ`
whenever `φ` is left and right invariant under `T.besselH`. -/
private lemma measurePreserving_unfoldedPairing_subst {φ : T.G → ℂ}
    (hφ_inv : ∀ g ∈ T.besselH, ∀ k ∈ T.besselH, ∀ x : T.G, φ (g * x * k) = φ x) :
    let Φ : T.G × T.G × T.G → ℂ := fun z ↦ φ z.1⁻¹ * unfoldedPairing Z p q z.1 z.2
    let Ψ := topFloorIntegrand Z p q φ
    MeasurePreserving (unfoldedPairingSubstMap (T := T))
        (unfoldedPairingSrcMeasure (F := F)) (unfoldedPairingDstMeasure (F := F)) ∧
      (fun w ↦ Φ (unfoldedPairingSubstMap (T := T) w)) =ᵐ[unfoldedPairingSrcMeasure (F := F)]
        Ψ := by
  intro Φ Ψ
  refine ⟨measurePreserving_unfoldedPairing_map (F := F), ?_⟩
  · -- On the support of `unfoldedPairingSrcMeasure`, the composition `Φ ∘ π` agrees with `Ψ`.
    let ηθ : Measure (T.G × T.G) := F.measureH.prod (F.floorMeasure 𝔰.ϱ)
    have h_ηθ : ∀ᵐ u : T.G × T.G ∂ηθ, u.1 ∈ T.besselH ∧ u.2 ∈ floorGroup 𝔰.ϱ :=
      (quasiMeasurePreserving_fst.ae F.ae_measureH_mem_besselH).and
        (quasiMeasurePreserving_snd.ae F.ae_floorMeasure_mem)
    filter_upwards [quasiMeasurePreserving_fst.ae (quasiMeasurePreserving_fst.ae h_ηθ),
      quasiMeasurePreserving_fst.ae (quasiMeasurePreserving_snd.ae h_ηθ)]
      with ⟨⟨⟨k, τ⟩, ⟨g, σ⟩⟩, ⟨x, y⟩⟩ ⟨hk, hτ⟩ ⟨hg, hσ⟩
    have hkτ : k * τ ∈ floorGroup 𝔰.ϱ := mul_mem (floorGroup_anti 𝔰.ϱ.le_succ hk) hτ
    have hgσ : g * σ ∈ floorGroup 𝔰.ϱ := mul_mem (floorGroup_anti 𝔰.ϱ.le_succ hg) hσ
    have h_weight : φ (k * τ * (g * σ)⁻¹)⁻¹ = φ (σ * τ⁻¹) := by
      have h_arg : (k * τ * (g * σ)⁻¹)⁻¹ = g * (σ * τ⁻¹) * k⁻¹ := by group
      rw [h_arg, hφ_inv g hg k⁻¹ (inv_mem hk)]
    simp only [unfoldedPairingSubstMap, Φ, Ψ, topFloorIntegrand]
    rw [h_weight, unfoldedPairing_mul_inv Z p q hkτ hgσ, mul_assoc (φ _)]

/-- If `φ : T.G → ℂ` is measurable and bounded in norm by `1`, then
`z ↦ φ z.1⁻¹ * unfoldedPairing Z p q z.1 z.2` is integrable for
`F.partialGroupMeasure 𝔰.ϱ 2 × F.groupMeasure × F.groupMeasure`. -/
private lemma integrable_mul_unfoldedPairing {φ : T.G → ℂ} (hφ : Measurable φ)
    (hφ_norm : ∀ x : T.G, ‖φ x‖ ≤ 1) :
    Integrable (fun z : T.G × T.G × T.G ↦ φ z.1⁻¹ * unfoldedPairing Z p q z.1 z.2)
      ((F.partialGroupMeasure 𝔰.ϱ 2).prod (F.groupMeasure.prod F.groupMeasure)) := by
  have h_top : F.quotientMeasureFrom 𝔰.ϱ = F.partialGroupMeasure 𝔰.ϱ 2 := by simp [descConv]
  have h_pairing : Integrable (fun z : T.G × T.G × T.G ↦ unfoldedPairing Z p q z.1 z.2)
      ((F.partialGroupMeasure 𝔰.ϱ 2).prod (F.groupMeasure.prod F.groupMeasure)) := by
    simpa only [h_top, mul_one] using integrable_unfoldedPairing Z p q le_rfl (one_mem _)
  exact h_pairing.bdd_mul (c := 1) (Measurable.aestronglyMeasurable (by fun_prop))
    (.of_forall fun x ↦ hφ_norm x.1⁻¹)

/-- Let `F` be a large lattice datum of the form `T` of shape `𝔰` over a finite place `A`, `Z` a
group between `F.congruenceSubgroup` and the integral unitary group, `p` and `q` sequences of units,
and `φ : T.G → ℂ` a weight that is left and right invariant under `T.besselH`. If
`z ↦ φ z.1⁻¹ * unfoldedPairing Z p q z.1 z.2` is integrable for
`F.partialGroupMeasure 𝔰.ϱ 2 × F.groupMeasure × F.groupMeasure`, then
`F.floorForm 𝔰.ϱ p q Z.besselVector φ` equals `(F.headDensity 𝔰.ϱ p q).toReal` times the iterated
integral of `φ l⁻¹ * unfoldedPairing Z p q l y` in `y` against `F.groupMeasure × F.groupMeasure`
and in `l` against `F.partialGroupMeasure 𝔰.ϱ 2`. -/
private lemma floorForm_top_eq_integral_unfoldedPairing {φ : T.G → ℂ}
    (hφ_inv : ∀ g ∈ T.besselH, ∀ k ∈ T.besselH, ∀ x : T.G, φ (g * x * k) = φ x)
    (h_int : Integrable (fun z : T.G × T.G × T.G ↦ φ z.1⁻¹ * unfoldedPairing Z p q z.1 z.2)
      ((F.partialGroupMeasure 𝔰.ϱ 2).prod (F.groupMeasure.prod F.groupMeasure))) :
    F.floorForm 𝔰.ϱ p q Z.besselVector φ =
      (F.headDensity 𝔰.ϱ p q).toReal *
        ∫ l : T.G, ∫ y : T.G × T.G, φ l⁻¹ * unfoldedPairing Z p q l y
          ∂F.groupMeasure.prod F.groupMeasure ∂F.partialGroupMeasure 𝔰.ϱ 2 := by
  -- The measure-preserving substitution `l = k τ (g σ)⁻¹`, `y₁ = g σ y`, `y₂ = y₁ x` carries `Φ`
  -- a.e. to the integrand `Ψ` of `F.floorForm 𝔰.ϱ`, and Fubini concludes.
  set W : T.G → EuclideanSpace ℂ Z.Cosets := Z.besselVector
  let μ_top : Measure T.G := F.partialGroupMeasure 𝔰.ϱ 2
  let ηθ : Measure (T.G × T.G) := F.measureH.prod (F.floorMeasure 𝔰.ϱ)
  let M₂ : Measure (T.G × T.G) := F.groupMeasure.prod F.groupMeasure
  let ν : Measure (T.G × T.G) := F.groupMeasure.prod (F.partialGroupMeasure 0 𝔰.ϱ)
  let Φ : T.G × T.G × T.G → ℂ := fun z ↦ φ z.1⁻¹ * unfoldedPairing Z p q z.1 z.2
  let Ψ := topFloorIntegrand Z p q φ
  obtain ⟨h_mp, h_ae⟩ :
      MeasurePreserving unfoldedPairingSubstMap ((ηθ.prod ηθ).prod ν) (μ_top.prod M₂) ∧
      (fun w ↦ Φ (unfoldedPairingSubstMap w)) =ᵐ[(ηθ.prod ηθ).prod ν] Ψ :=
    measurePreserving_unfoldedPairing_subst Z p q hφ_inv
  have hΨ_int : Integrable Ψ ((ηθ.prod ηθ).prod ν) :=
    (h_mp.integrable_comp_of_integrable h_int).congr h_ae
  -- The inner integral over `(k, τ)` and `(g, σ)` gives `F.formIntegrand`.
  have h_inner (z : T.G × T.G) (hz : Integrable (fun w ↦ Ψ (w, z)) (ηθ.prod ηθ)) :
      ∫ w, Ψ (w, z) ∂ηθ.prod ηθ = F.formIntegrand 𝔰.ϱ p q W z.1 φ z.2 := by
    have h_swap : (fun w₂ : T.G × T.G ↦ ∫ w₁ : T.G × T.G, Ψ ((w₁, w₂), z) ∂ηθ) =ᵐ[ηθ]
        fun w₂ : T.G × T.G ↦ ∫ τ : T.G, ∫ k : T.G, Ψ (((k, τ), w₂), z)
          ∂F.measureH ∂F.floorMeasure 𝔰.ϱ :=
      hz.prod_left_ae.mono fun w₂ hw₂ ↦ integral_prod_symm _ hw₂
    rw [integral_prod_symm _ hz, integral_congr_ae h_swap,
      integral_prod_symm _ (hz.integral_prod_right.congr h_swap)]
    simp [Ψ, W, ← integral_conj, formIntegrand, partialCorrelationProduct, partialCorrelation,
      descConv, mul_assoc, mul_left_comm (φ _), integral_const_mul, integral_mul_const]
  calc F.floorForm 𝔰.ϱ p q W φ
    _ = (F.headDensity 𝔰.ϱ p q).toReal * ∫ w, Ψ w ∂(ηθ.prod ηθ).prod ν := by
      rw [floorForm, integral_prod_symm _ hΨ_int,
        integral_congr_ae (hΨ_int.prod_left_ae.mono h_inner)]
    _ = (F.headDensity 𝔰.ϱ p q).toReal * ∫ l, ∫ y, Φ (l, y) ∂M₂ ∂μ_top := by
      rw [← integral_congr_ae h_ae, ← integral_prod _ h_int, ← h_mp.map_eq,
        integral_map h_mp.measurable.aemeasurable (h_mp.map_eq.symm ▸ h_int.aestronglyMeasurable)]

/-- Let `F` be a large lattice datum, and let the weight `φ x` be `P.ψ (ξ * θ)`, with `P.ψ` the
additive character of the place and `θ = ⟨z, x z⟩` the last diagonal entry of `T.frameGram x`, `z`
being the last frame vector. Let `f l` be `φ l⁻¹` times the pairing of the scaled orbital integrals
with heads `p`, `q` at the inverse link `l`. Then `f` is integrable for the measure
`F.partialGroupMeasure 𝔰.ϱ 2` of the top floors, and its integral is the form `F.floorForm 𝔰.ϱ`: the
density of the heads times an integral, weighted by `φ`, of a product of two correlations of the
finite Bessel vector of `Z`. -/
lemma floorForm_top_eq_integral (ξ : A) :
    let φ (x : T.G) : ℂ := P.ψ (ξ * T.frameGram x.val 𝔰.top 𝔰.top)
    let f (l : T.G) : ℂ := φ l⁻¹ * ⟪scaledOrbitalIntegral Z p l, scaledOrbitalIntegral Z q l⟫_ℂ
    Integrable f (F.partialGroupMeasure 𝔰.ϱ 2) ∧
      F.floorForm 𝔰.ϱ p q Z.besselVector φ = ∫ l : T.G, f l ∂F.partialGroupMeasure 𝔰.ϱ 2 := by
  -- By `inner_scaledOrbitalIntegral`, `f l` is a constant times the integral of `Φ (l, ·)` over two
  -- copies of the group, and `floorForm_top_eq_integral_unfoldedPairing` identifies
  -- `F.floorForm 𝔰.ϱ` with the resulting iterated integral.
  intro φ f
  let μ_top : Measure T.G := F.partialGroupMeasure 𝔰.ϱ 2
  let M₂ : Measure (T.G × T.G) := F.groupMeasure.prod F.groupMeasure
  let Φ : T.G × T.G × T.G → ℂ := fun z ↦ φ z.1⁻¹ * unfoldedPairing Z p q z.1 z.2
  have hφ : Measurable φ := by fun_prop [frameGram]
  have h_inv (g : T.G) (hg : g ∈ T.besselH) (k : T.G) (hk : k ∈ T.besselH) (x : T.G) :
      φ (g * x * k) = φ x :=
    congrArg (fun θ : A ↦ P.ψ (ξ * θ)) (frameGram_top_eq_of_mem_besselH hg hk x)
  have h_int : Integrable Φ (μ_top.prod M₂) :=
    integrable_mul_unfoldedPairing Z p q hφ fun x ↦ by simp [φ]
  have hf : (fun l : T.G ↦ (F.headDensity 𝔰.ϱ p q).toReal * ∫ y, Φ (l, y) ∂M₂) =ᵐ[μ_top] f := by
    filter_upwards [ae_partialGroupMeasure_mem] with l hl
    simp only [f, Φ, inner_scaledOrbitalIntegral Z p q hl, integral_const_mul]
    ring
  refine ⟨(h_int.integral_prod_left.const_mul _).congr hf, ?_⟩
  calc F.floorForm 𝔰.ϱ p q Z.besselVector φ
    _ = (F.headDensity 𝔰.ϱ p q).toReal * ∫ l, ∫ y, Φ (l, y) ∂M₂ ∂μ_top :=
      floorForm_top_eq_integral_unfoldedPairing Z p q h_inv h_int
    _ = ∫ l, f l ∂μ_top := by rw [← integral_const_mul, integral_congr_ae hf]

end IntegralPlace.IsLargeLatticeData

end Correlation

end New.Floors

end
