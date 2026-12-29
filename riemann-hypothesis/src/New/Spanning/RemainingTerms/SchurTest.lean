module

import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import New.Spanning.RemainingTerms.OneRealPlace
import New.Spanning.Unfolding.AmplitudeSums
public import New.Spanning.Unfolding.CutoffIntegral
import New.Spanning.Unfolding.Packing

/-!
# Schur's test: Cauchy–Schwarz and integration in stages

The amplitude majorant of a term is bounded by Cauchy–Schwarz with a weight that is inverted when
the two frames are exchanged. The resulting integrals are bounded by a mean over the unipotent
elements that fix the frame. The frame is the list of basis vectors e₁, …, e_ϱ, z of the hermitian
space: one isotropic vector from each hyperbolic plane and the vector z of negative norm.

## Main definitions and results

* `New.Filling.boxCutoff`: the cutoff restricted to the set `New.Filling.boxedPoints`.
* `New.Filling.besselCutNormSq`: the squared norm of the cut Bessel function.
* `New.Filling.amplitudeMajorant_sq_le`: Cauchy–Schwarz with the weight `New.Filling.schurWeight`, a
  boxed cutoff times powers of `New.volumeRatio`, bounds the square of
  `New.Filling.amplitudeMajorant` by a product of two integrals `New.Filling.schurIntegral`.
* `New.Filling.lintegral_boxCutoff_le_of_average`: integration in stages.

Notions from other files:
* `New.Filling.classCutoff`: the cutoff of a class at the infinite places.
* `besselU0`: the unipotent elements that fix the frame; `classUnipotent₀ c` is the group of
  rational such elements in the class `c`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Fintype Subgroup

namespace New.Filling

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape}

/-- The cutoff of the class `c` at the infinite places, restricted to the boxed points: the reduced
points with every component in the cut. -/
def boxCutoff (S : Filling E 𝔰) (c : S.Classes) :
    (NumberField.InfinitePlace E → 𝔰.G₁) → ENNReal :=
  S.boxedPoints.indicator (S.classCutoff c)

/-- The squared norm of the cut Bessel function at a point `y` at the infinite places: the product
over the places `v` of the squared norms of the local cut Bessel functions at `y v`. -/
def besselCutNormSq (S : Filling E 𝔰) (y : NumberField.InfinitePlace E → 𝔰.G₁) : ENNReal :=
  ∏ v : NumberField.InfinitePlace E, ‖(S.besselSystem v).besselFn .cut (y v)‖ₑ ^ 2

/-- The weight of Schur's test for the class `c` and the rational element `γ`: the product over the
places `v` of `ν_v ^ (-(k + i))`, where `ν_v` is the ratio of the volumes of the projections of
the frame of `γ` and of the standard frame to the negative space of `y v`, times the boxed cutoff of
`c` at `γ⁻¹ y`. The natural number `i`, the shift, only changes this exponent. -/
def schurWeight (S : Filling E 𝔰) (c : S.Classes) (γ : S.G E) (i : ℕ)
    (y : NumberField.InfinitePlace E → 𝔰.G₁) : ENNReal :=
  S.boxCutoff c ((S.ratToInf γ)⁻¹ * y) *
    ∏ v : NumberField.InfinitePlace E,
      ENNReal.ofReal ((volumeRatio (S.ratToInf γ v) (y v))⁻¹ ^ (𝔰.k + i))

/-- One of the two factors that the Cauchy–Schwarz inequality gives in Schur's test: the integral
of the boxed cutoff of `c`, the squared norm of the cut Bessel function and the weight for `c'`
and `γ` with shift `i`. -/
def schurIntegral (S : Filling E 𝔰) (c c' : S.Classes) (γ : S.G E) (i : ℕ) : ENNReal :=
  ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁,
    S.boxCutoff c y * S.besselCutNormSq y * S.schurWeight c' γ i y

variable {S : Filling E 𝔰}

@[fun_prop]
lemma measurable_boxCutoff [HasEnoughRootsOfUnity E 5040] {c : S.Classes} [S.IsAdmissible] :
    Measurable (S.boxCutoff c) :=
  (measurable_classCutoff c).indicator measurableSet_boxedPoints

@[fun_prop]
lemma measurable_besselCutNormSq : Measurable S.besselCutNormSq := by
  fun_prop [besselCutNormSq]

/-- The weight of Schur's test is measurable. -/
@[fun_prop]
lemma measurable_schurWeight [HasEnoughRootsOfUnity E 5040] {c : S.Classes} {γ : S.G E}
    [S.IsAdmissible] (shift : ℕ) : Measurable (S.schurWeight c γ shift) := by
  fun_prop [schurWeight]

/-- **Cauchy–Schwarz.** Let `S` be data of the filling theorem over the CM field `E`, which contains
a primitive root of unity of order `5040`, and let `S` be admissible: its level is the preimage of
the principal congruence subgroup, reduction is onto, and the size inequalities hold. Let `c`, `c'`
be classes and `γ` a rational element of the unitary group. The square of the amplitude majorant
(the integral of the cutoffs of `c` at `y` and of `c'` at `γ⁻¹ y` against the norm of the cut Bessel
kernel) is at most the product of the Schur integrals for `(c, c', γ)` and `(c', c, γ⁻¹)`. -/
lemma amplitudeMajorant_sq_le [HasEnoughRootsOfUnity E 5040] {c c' : S.Classes} {γ : S.G E}
    [S.IsAdmissible] (shift : ℕ) :
    S.amplitudeMajorant .cut c c' γ ^ 2 ≤
      S.schurIntegral c c' γ shift * S.schurIntegral c' c γ⁻¹ shift := by
  -- Cauchy–Schwarz, after the substitution `y ↦ γ⁻¹y` in `S.schurIntegral c' c γ⁻¹`.
  rw [mul_comm, schurIntegral, ← lintegral_mul_left_eq_self _ (S.ratToInf γ⁻¹)]
  -- It is enough to bound the square of the integrand at each `y`.
  refine sq_lintegral_le (by fun_prop) (by fun_prop) fun y ↦ ?_
  by_cases h_zero :
      S.classCutoff c y * S.classCutoff c' ((S.ratToInf γ)⁻¹ * y) * ‖S.besselKernel .cut γ y‖ₑ = 0
  · simp [h_zero]
  obtain ⟨hy, hγy⟩ := mem_boxedPoints_of_cut_integrand_ne_zero h_zero
  -- On the support of the integrand, the boxed cutoff equals the class cutoff.
  have h_box_y : S.boxCutoff c y = S.classCutoff c y := Set.indicator_of_mem hy _
  have h_box_γy :
      S.boxCutoff c' ((S.ratToInf γ)⁻¹ * y) = S.classCutoff c' ((S.ratToInf γ)⁻¹ * y) :=
    Set.indicator_of_mem hγy _
  -- The volume ratios in the two weights `schurWeight` are inverse to each other, so the product of
  -- the two integrands is exactly the square of the integrand of `amplitudeMajorant`.
  have h_cancel :
      (∏ v : NumberField.InfinitePlace E,
          ENNReal.ofReal ((volumeRatio (S.ratToInf γ v) (y v))⁻¹ ^ (𝔰.k + shift))) *
        ∏ v : NumberField.InfinitePlace E, ENNReal.ofReal ((volumeRatio (S.ratToInf γ v)⁻¹
          ((S.ratToInf γ v)⁻¹ * y v))⁻¹ ^ (𝔰.k + shift)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun v _ ↦ ?_
    have h_pos : 0 < volumeRatio (S.ratToInf γ v) (y v) := volumeRatio_pos _ _
    rw [volumeRatio_inv, inv_inv, ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
      inv_mul_cancel₀ h_pos.ne', one_pow, ENNReal.ofReal_one]
  refine le_of_eq ?_
  -- Insert the product `h_cancel`, equal to one, on the left; both sides then have equal factors.
  rw [← mul_one (_ ^ 2), ← h_cancel]
  simp only [enorm_besselKernel, schurWeight, besselCutNormSq, map_inv, inv_inv,
    mul_inv_cancel_left, Finset.prod_pow, Pi.mul_apply, Pi.inv_apply, h_box_y, h_box_γy]
  ring

/-- On a unimodular group `G`, let `p` be a cutoff for a countable group `Γ` acting on the left
through an injective homomorphism `i`, and let `F` be invariant under `Γ`. If the mean of
`F (u * t x)` over `x ∈ B` is at most `C` for all `u`, then the integral of `F` against `p` is
at most `C` times that of `p`. -/
lemma lintegral_cutoff_mul_le_of_average {G Γ Y : Type*} [Group G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [MeasurableMul₂ G] [Group Γ] [Countable Γ]
    [MeasurableSpace Y] (ν : Measure G) [SFinite ν]
    [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (i : Γ →* G) {p F : G → ENNReal}
    (hi : Function.Injective i) (p_meas : Measurable p) (F_meas : Measurable F)
    (p_sum : ∀ u : G, ∑' k : Γ, p (i k * u) = 1)
    (F_inv : ∀ (k : Γ) (u : G), F (i k * u) = F u) (m : Measure Y)
    {t : Y → G} (t_meas : Measurable t) {B : Set Y} (h_pos : m B ≠ 0) (h_finite : m B ≠ ⊤)
    {C : ENNReal} (h_bound : ∀ u : G, ∫⁻ x in B, F (u * t x) ∂m ≤ m B * C) :
    ∫⁻ u, p u * F u ∂ν ≤ ∫⁻ u, C * p u ∂ν := by
  let Λ := i.range
  let e : Γ ≃* Λ := MonoidHom.ofInjective hi
  let : Countable Λ := e.surjective.countable
  -- Transfer the cutoff and invariance to the image subgroup.
  have hp : IsOrbitCutoff (Measure.count : Measure Λ) p := by
    refine isOrbitCutoff_count_iff.2 ⟨p_meas, fun u ↦ ?_⟩
    rw [← e.toEquiv.tsum_eq]
    exact p_sum u
  have hF (l : Λ) (u : G) : F (l • u) = F u := by
    obtain ⟨k, rfl⟩ := e.surjective l
    exact F_inv k u
  let : HasOrbitCutoff (Measure.count : Measure Λ) G := hp.hasOrbitCutoff
  let : IsFiniteMeasure (m.restrict B) := isFiniteMeasure_restrict.mpr h_finite
  have hm : m.restrict B ≠ 0 := mt Measure.restrict_eq_zero.mp h_pos
  have hmean (u : G) : (∫⁻ x, F (u * t x) ∂m.restrict B) ≤ C * m.restrict B Set.univ := by
    rw [Measure.restrict_apply_univ, mul_comm C]
    exact h_bound u
  have h_average := Λ.lintegral_cutoffMeasure_le_of_mul_right_average hm
    (ν := ν) t_meas (.of_forall fun x ↦ measurePreserving_mul_right ν (t x))
    F_meas hF (.of_forall hmean)
  have h_mass : Λ.cutoffMeasure ν Set.univ = ∫⁻ u, p u ∂ν := by
    simpa using hp.lintegral_cutoffMeasure (μ := ν) (F := fun _ ↦ 1)
      measurable_const (fun _ _ ↦ rfl)
  rw [hp.lintegral_cutoffMeasure F_meas hF, h_mass, ← lintegral_const_mul C p_meas] at h_average
  exact h_average

/-- The norm of the cut Bessel function is left invariant under the unipotent group `besselU`,
which acts on the function by a unitary character. -/
lemma enorm_besselSystem_cut_mul (v : NumberField.InfinitePlace E) {u : 𝔰.G₁} (hu : u ∈ besselU)
    (y : 𝔰.G₁) :
    ‖(S.besselSystem v).besselFn .cut (u * y)‖ₑ = ‖(S.besselSystem v).besselFn .cut y‖ₑ := by
  obtain ⟨_, h_equivariant⟩ := (S.besselSystem v).isCutPair.isBesselFunction .cut
  simp [← ofReal_norm, norm_smul, h_equivariant, hu]

/-- Let `S` be data of the filling theorem over the CM field `E`, which contains a primitive root of
unity of order `5040`, and let `S` be admissible. For every class `c`, the integral over the
archimedean points `y` of `S.classCutoff c y` times `S.besselCutNormSq y` is at most
`S.unipotentCovolume`, the common covolume of the unipotent groups of the classes, times the number
`card S.BesselCoord` of Bessel coordinates. -/
lemma lintegral_classCutoff_mul_sq_le [HasEnoughRootsOfUnity E 5040] [S.IsAdmissible]
    (c : S.Classes) :
    ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁, S.classCutoff c y * S.besselCutNormSq y ≤
      ENNReal.ofReal S.unipotentCovolume * card S.BesselCoord := by
  have h_invariant (v : NumberField.InfinitePlace E) (u : 𝔰.G₁) (hu : u ∈ besselU) (y : 𝔰.G₁) :
      ‖(S.besselSystem v).besselFn .cut (u * y)‖ₑ ^ 2 =
        ‖(S.besselSystem v).besselFn .cut y‖ₑ ^ 2 := by
    rw [enorm_besselSystem_cut_mul v hu]
  calc
    _ = ENNReal.ofReal S.unipotentCovolume * ∏ v : NumberField.InfinitePlace E,
          ∫⁻ y, ‖(S.besselSystem v).besselFn .cut y‖ₑ ^ 2 ∂besselQuotMeasure :=
      lintegral_classCutoff_mul_prod (fun v ↦ by fun_prop) h_invariant c
    _ ≤ ENNReal.ofReal S.unipotentCovolume *
          ∏ v : NumberField.InfinitePlace E, (card (S.besselSystem v).Index : ENNReal) := by
      gcongr with v
      exact (S.besselSystem v).isCutPair.lintegral_sq_cut_le
    _ = _ := by rw [card_pi, Nat.cast_prod]

/-- Let `𝔰.G₁` be the complex unitary group of the shape `𝔰`. Let `f` be measurable on the product
of its copies indexed by a finite type of places `ι`. The integral of `f` is an iterated
integral. The inner one runs over the orbit of `a` under `besselU0`, the unipotent elements that fix
the frame vectors e₁, …, e_ϱ, z, with the measure `𝔰.besselHaar₀` at each place. The outer one runs
over `a`, with `orbitMeasure 𝔰.besselHaar₀ volume` at each place: `volume` weighted by a cutoff, a
function with integral one over each orbit. -/
lemma lintegral_eq_lintegral_orbit
    {ι : Type} [Fintype ι] {𝔰 : Shape} {f : (ι → 𝔰.G₁) → ENNReal} (hf : Measurable f) :
    ∫⁻ y : ι → 𝔰.G₁, f y =
      ∫⁻ a : ι → 𝔰.G₁,
          ∫⁻ u : ι → (𝔰.middleGram (1 : ℂ)).besselU0,
            f ((fun v : ι ↦ (u v : 𝔰.G₁)) * a) ∂Measure.pi
              fun _ ↦ 𝔰.besselHaar₀
        ∂Measure.pi fun _ ↦ orbitMeasure 𝔰.besselHaar₀ volume := by
  rw [← (measurePreserving_pi_orbitMeasure 𝔰.besselHaar₀).lintegral_comp hf,
    lintegral_prod _ (by fun_prop)]

/-- Inclusion of a tuple of elements of `besselU0` at the infinite places into
`NumberField.InfinitePlace E → 𝔰.G₁`. -/
private abbrev besselU0Incl (u : NumberField.InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU0) :
    NumberField.InfinitePlace E → 𝔰.G₁ :=
  fun v ↦ u v

/-- Orbit-wise averaging bound for `lintegral_boxCutoff_le_of_average`: on a single `besselU0`-orbit
through `a`, a measurable `S.classUnipotent₀ c`-invariant function `F` whose average over `x ∈ B`
under translations `u * s x * a` is at most `m B * C` has `p`-weighted orbit integral at most `C`
times the orbit integral of `p`, for any measurable orbit cutoff `p` for `S.classUnipotent₀ c`. -/
private lemma lintegral_orbit_cutoff_mul_le_of_average {X : Type*} [MeasurableSpace X]
    (c : S.Classes) (m : Measure X)
    {s : X → NumberField.InfinitePlace E → 𝔰.G₁} (s_meas : Measurable s)
    (hs : ∀ (x : X) (v : NumberField.InfinitePlace E), s x v ∈ besselU0)
    {p F : (NumberField.InfinitePlace E → 𝔰.G₁) → ENNReal} (p_meas : Measurable p)
    (p_sum : ∀ y : NumberField.InfinitePlace E → 𝔰.G₁,
      ∑' k : (S.classUnipotent₀ c).subgroupOf (S.classUnipotent c), p (S.ratToInf k * y) = 1)
    (F_meas : Measurable F)
    (hF : ∀ u ∈ S.classUnipotent₀ c, ∀ y : NumberField.InfinitePlace E → 𝔰.G₁,
      F (S.ratToInf u * y) = F y)
    {B : Set X} (h_pos : m B ≠ 0) (h_finite : m B ≠ ⊤) {C : ENNReal}
    (a : NumberField.InfinitePlace E → 𝔰.G₁)
    (h_bound : ∀ u : NumberField.InfinitePlace E → 𝔰.G₁,
      (∀ v : NumberField.InfinitePlace E, u v ∈ besselU0) →
      ∫⁻ x in B, F (u * s x * a) ∂m ≤ m B * C) :
    ∫⁻ u : NumberField.InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU0,
        p (besselU0Incl u * a) * F (besselU0Incl u * a) ∂Measure.pi (fun _ ↦ 𝔰.besselHaar₀) ≤
      ∫⁻ u : NumberField.InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU0,
        C * p (besselU0Incl u * a) ∂Measure.pi (fun _ ↦ 𝔰.besselHaar₀) := by
  let Γ : Subgroup (S.classUnipotent c) := (S.classUnipotent₀ c).subgroupOf (S.classUnipotent c)
  let G : Type := NumberField.InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU0
  let i : Γ →* G :=
    MonoidHom.mk' (fun k v ↦ ⟨S.ratToInf ((k : S.classUnipotent c) : S.G E) v,
        ratToInf_mem_besselU0 (Subgroup.mem_inf.1 (mem_subgroupOf.1 k.property)).2 v⟩)
      fun k k' ↦ funext fun v ↦ Subtype.ext <| congrFun (S.ratToInf.map_mul _ _) v
  have ι_mul (k : Γ) (u : G) : besselU0Incl (i k * u) = S.ratToInf k * besselU0Incl u := rfl
  -- The inclusion into the full group recovers the rational image at infinity.
  have i_injective : Function.Injective i := fun k l h ↦
    Subtype.ext <| Subtype.ext <| S.ratToInf_injective (congrArg besselU0Incl h)
  refine lintegral_cutoff_mul_le_of_average (.pi fun _ ↦ 𝔰.besselHaar₀) i i_injective
    (t := fun x v ↦ ⟨s x v, hs x v⟩)
    (by fun_prop) (by fun_prop) ?_ ?_ m (by fun_prop) h_pos h_finite ?_
  · intro u
    simpa only [ι_mul, mul_assoc] using p_sum (besselU0Incl u * a)
  · intro k u
    rw [ι_mul, mul_assoc, hF _ (mem_subgroupOf.1 k.property)]
  · exact fun u ↦ h_bound (besselU0Incl u) (fun v ↦ (u v).property)

/-- **Integration in stages.** Let `S` be data of the filling theorem over the CM field `E`, which
contains a primitive root of unity of order `5040`, and let `S` be admissible. Let `F` be measurable
and left invariant under `S.classUnipotent₀ c`, the rational unipotent elements of the class `c`
that fix the frame vectors e₁, …, e_ϱ, z. Let `s` be measurable with components in `besselU0`, the
unipotent elements that fix these vectors, and let `B` have finite positive measure. If for all `u`
with components in `besselU0` and all boxed points `y` the integral of `F (u * s x * y)` over
`x ∈ B` is at most `m B * C`, then the integral of `F` against the boxed cutoff and
`S.besselCutNormSq`, the product of the squared norms of the local cut Bessel functions, is at most
`C` times `S.unipotentCovolume` times the cardinality of `S.BesselCoord`. -/
lemma lintegral_boxCutoff_le_of_average [HasEnoughRootsOfUnity E 5040] {X : Type*}
    [MeasurableSpace X] [S.IsAdmissible] (c : S.Classes) (m : Measure X)
    {s : X → NumberField.InfinitePlace E → 𝔰.G₁} (s_meas : Measurable s)
    (hs : ∀ (x : X) (v : NumberField.InfinitePlace E), s x v ∈ besselU0)
    {F : (NumberField.InfinitePlace E → 𝔰.G₁) → ENNReal} (F_meas : Measurable F)
    (hF : ∀ u ∈ S.classUnipotent₀ c, ∀ y : NumberField.InfinitePlace E → 𝔰.G₁,
      F (S.ratToInf u * y) = F y)
    (B : Set X) (h_pos : m B ≠ 0) (h_finite : m B ≠ ⊤) {C : ENNReal}
    (h_bound : ∀ u : NumberField.InfinitePlace E → 𝔰.G₁,
      (∀ v : NumberField.InfinitePlace E, u v ∈ besselU0) →
      ∀ y ∈ S.boxedPoints, ∫⁻ x in B, F (u * s x * y) ∂m ≤ m B * C) :
    ∫⁻ y : NumberField.InfinitePlace E → 𝔰.G₁, S.boxCutoff c y * S.besselCutNormSq y * F y ≤
      C * (ENNReal.ofReal S.unipotentCovolume * card S.BesselCoord) := by
  -- Unfold both sides along `G`, the group `besselU0` at the infinite places. On an orbit in
  -- `S.boxedPoints` the Bessel norms and all factors of the boxed cutoff are constant, except the
  -- cutoff `p` for `S.classUnipotent₀ c`. The `p`-weighted integral of `F` does not change when
  -- `u ∈ G` is replaced by `u * s x` in `F`: average over `x ∈ B`.
  set ω : (NumberField.InfinitePlace E → 𝔰.G₁) → ENNReal := S.reducedIndicator
  obtain ⟨p, h_cutoff, p_meas, p_sum⟩ : ∃ p : (NumberField.InfinitePlace E → 𝔰.G₁) → ENNReal,
      S.classCutoff c = p * ω ∧ Measurable p ∧
        ∀ y : NumberField.InfinitePlace E → 𝔰.G₁,
          ∑' k : (S.classUnipotent₀ c).subgroupOf (S.classUnipotent c),
            p (S.ratToInf k * y) = 1 :=
    S.exists_classCutoff_eq_mul c
  let G : Type := NumberField.InfinitePlace E → (𝔰.middleGram (1 : ℂ)).besselU0
  let ν : Measure G := .pi fun _ ↦ 𝔰.besselHaar₀
  -- Write both integrals as integrals of orbit integrals and compare orbit by orbit.
  grw [← lintegral_classCutoff_mul_sq_le c]
  rw [← lintegral_const_mul C (by fun_prop), lintegral_eq_lintegral_orbit (by fun_prop),
    lintegral_eq_lintegral_orbit (by fun_prop)]
  gcongr 1 with a
  change ∫⁻ u, S.boxCutoff c (besselU0Incl u * a) * S.besselCutNormSq (besselU0Incl u * a) *
      F (besselU0Incl u * a) ∂ν ≤
    ∫⁻ u, C * (S.classCutoff c (besselU0Incl u * a) * S.besselCutNormSq (besselU0Incl u * a)) ∂ν
  -- On the orbit of `a` only the factor `p` of `S.classCutoff c` varies, and `S.boxedPoints` is
  -- `G`-stable.
  have hω : S.IsBoxPartitionOfUnity c ω := isBoxPartitionOfUnity_reducedIndicator c
  have cutoff_orbit (u : G) :
      S.classCutoff c (besselU0Incl u * a) = p (besselU0Incl u * a) * ω a := by
    rw [h_cutoff, Pi.mul_apply,
      hω.besselFixer_invariant (besselU0Incl u) a
        fun v ↦ mem_besselFixer_of_mem_besselU0 (u v).property]
  have norm_orbit (u : G) : S.besselCutNormSq (besselU0Incl u * a) = S.besselCutNormSq a := by
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [Pi.mul_apply, enorm_besselSystem_cut_mul v (Subgroup.mem_inf.1 (u v).property).1]
  have box_orbit (u : G) : besselU0Incl u * a ∈ S.boxedPoints ↔ a ∈ S.boxedPoints :=
    mul_mem_boxedPoints_iff fun v ↦ (u v).property
  by_cases ha : a ∈ S.boxedPoints
  · -- Pull the constant `K` out of both orbit integrals; the `p`-weighted orbit integral of `F`
    -- is bounded by averaging over the translations `s x`.
    let K : ENNReal := ω a * S.besselCutNormSq a
    calc
      _ = (∫⁻ u, p (besselU0Incl u * a) * F (besselU0Incl u * a) ∂ν) * K := by
        rw [← lintegral_mul_const K (by fun_prop)]
        simp only [boxCutoff, Set.indicator_of_mem ((box_orbit _).2 ha), cutoff_orbit, norm_orbit,
          K]
        exact lintegral_congr fun u ↦ by ring
      _ ≤ (∫⁻ u, C * p (besselU0Incl u * a) ∂ν) * K := by
        grw [lintegral_orbit_cutoff_mul_le_of_average c m s_meas hs p_meas p_sum F_meas hF
          h_pos h_finite a fun u hu ↦ h_bound u hu a ha]
      _ = _ := by
        rw [← lintegral_mul_const K (by fun_prop)]
        simp only [cutoff_orbit, norm_orbit, mul_assoc, K]
  · simp [boxCutoff, box_orbit, ha]

end New.Filling

end
