module

import Mathlib.Algebra.Order.Star.Real
import TauCeti.NumberTheory.NumberField.Countable
public import Lib.Shimura.ThetaModuli.FamilyFromPoints
public import Lib.Shimura.IntegralModel.UniversalFamily
import Lib.General.Geometry.SerreTheorem
import Lib.General.Geometry.SmoothnessCriterion
import Lib.Shimura.Deformation.TangentBound
import Lib.Shimura.GoodReduction.MultiplicativeNorm
import Lib.Shimura.IntegralModel.BallImmersion

/-!
# Existence of the universal theta family over a smooth projective base

`New.Variety.ThetaNull.nonempty_universalFamily` shows, when `R` is a localization of `𝓞 E` at a
submonoid of non-zero-divisors and every maximal ideal of `R` lies over a good prime for `D`
(`IsGoodOver D R`), that the type `New.Variety.UniversalFamily D R` of universal objects is
nonempty. A universal object is a family of theta-embedded abelian schemes for the PEL data `D`
(`New.ThetaFamily`) over a projective `R`-scheme that is smooth of relative dimension
`card D.Index - 1`. Its fibres at a dense set of complex points are the theta tori
(`New.ThetaTori.ThetaTorus`) of all analytic families (`New.Variety.AnalyticFamily`). Its
uniformisations are holomorphic in the parameter and in the fibre.

The base is the reduced closure of the theta coordinates of the level points in a product of
projective spaces. `New.Variety.exists_thetaFamily_of_points` puts a family on it, using good
reduction at the level points. Smoothness comes from the immersion of the balls and the tangent
bound.

Notions from other files:
* `New.ThetaObject.TorusModel`: a model of a fibre of the family on the complex torus of a polarised
  period map, with its uniformisation and its theta functions `θ`.
* `LineBundle.IsHomogeneousCoords L t v`: `v` are homogeneous coordinates of the point `t` for `L`:
  `t` lies in the chart `j` of `L` exactly when `v j` is a unit, and there the transition function
  to the chart `k` is `v k / v j`. For a linear system (`IsLinearSystem`), the transition functions
  are regular on the charts and give homogeneous coordinates.
* `ReducedClosure`: the reduced Zariski closure `W` of a family of tuples of complex points in a
  product of schemes, with its complex points `point a`, which are dense.
* `PEL.IsGoodAt D w`: the prime `w` of `𝓞 E` is good for the data `D`: it contains neither
  `D.paddedNorm` nor the order of `D.dualTorsion`, and it contains a prime number `p` and `D.β - b`
  for an integer `b` with `D.β - b` coprime to `star D.β - b`, and two further conditions hold
  (see its definition).

## Relation to the literature

Known result: Moduli of abelian varieties by theta values via theta-null embedding and universal
family. Here the base is the closure of the theta values at the level points of PEL tori, not a
locus cut out by quartic relations; the family on it comes from
`New.Variety.exists_thetaFamily_of_points`. Source: D. Mumford, On the equations defining abelian
varieties II, Invent. Math. 3 (1967) 75-135; theta groups in part I, Invent. Math. 1 (1966) 287-354.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing RingHom New ThetaObject Obj
  LineBundle ThetaTori Over ProjSpace FaithfulSMul Ideal IsPrime PeriodMap And

noncomputable section

namespace New.Variety.ThetaNull

variable {E : Type} [Field E] [CMBase E] {D : PEL E} {R : Subalgebra (𝓞 E) E}

variable (D R) in
/-- The datum `D` is good at every closed point of `Spec R`: for each maximal ideal `m` of the
`𝓞 E`-subalgebra `R` of `E`, the datum `D` is good at the contraction of `m` to `𝓞 E`. -/
def IsGoodOver : Prop :=
  ∀ m : Ideal R, m.IsMaximal → D.IsGoodAt (m.comap (algebraMap (𝓞 E) R))

/-- If the maximal ideals of the `𝓞 E`-subalgebra `R` of `E` lie over good primes, then `β̄ - β`
and the order of `D.dualTorsion` are units of `R`. -/
lemma isUnit_star_sub_and_card_of_isGoodOver (hR_good : IsGoodOver D R) :
    IsUnit (algebraMap (𝓞 E) R (star D.β - D.β)) ∧ IsUnit (Nat.card D.dualTorsion : R) := by
  -- Otherwise the product lies in a maximal ideal `m`, whose contraction `w` to `𝓞 E` is good.
  refine IsUnit.mul_iff.mp (by_contra fun h_nonunit ↦ ?_)
  obtain ⟨m, hm, h_mem⟩ := exists_max_ideal_of_mem_nonunits h_nonunit
  obtain ⟨⟨-, hT⟩, p, b, -, -, hβ, h_coprime, -⟩ := hR_good m hm
  -- As `#T ∉ w`, the factor `β̄ - β` is in `m`; adding `β - b` puts `β̄ - b` in `w`, against
  -- coprimality.
  have h_diff : algebraMap (𝓞 E) R (star D.β - D.β) ∈ m :=
    (hm.isPrime.mem_or_mem h_mem).resolve_right (hT)
  have h_conj : star D.β - b ∈ m.comap (algebraMap (𝓞 E) R) := by
    simpa using add_mem h_diff hβ
  exact notMem_of_isCoprime_of_mem h_coprime hβ h_conj

/-- The charts of the bundles `c l`, for `l` in `D.dualTorsion` seen inside the larger
`D.levelTorsion` that indexes the level points, cover the point `t` in the pattern of the largest
theta constants: for each `s` there is `o` such that `t` lands in the chart `k` of `c l` whenever
`l + k` is `o`, `-o` or `s - o`. -/
def HasPeakCharts {S : Scheme} {A : CommRingCat}
    (c : D.levelTorsion → LineBundle S D.dualTorsion) (t : Spec A ⟶ S) : Prop :=
  ∀ s : D.dualTorsion, ∃ o : D.dualTorsion, ∀ l k : D.dualTorsion,
    l + k ∈ [o, -o, s - o] → LandsIn t ((c ⟨l, D.dualTorsion_le_levelTorsion l.property⟩).opens k)

/-- Along an arc `α` from the spectrum of a valuation ring of `ℂ` into `S`, if a linear system `L`
has homogeneous coordinates `f : ι → ℂ` at the generic point of `α`, then choosing a chart `i`
containing `α` yields integral coordinates `p : ι → v.valuationSubring` with `f i ≠ 0`,
`(p j : ℂ) = f j / f i`, `IsIntegralCoords f p`, and residues giving homogeneous coordinates of the
closed point of `α`. -/
private lemma exists_integral_coords_at_closedPoint {ι : Type} {v : Valuation ℂ NNReal}
    {S : Scheme} {α : Spec (.of v.valuationSubring) ⟶ S} {L : LineBundle S ι}
    (hL : L.IsLinearSystem) {f : ι → ℂ}
    (hf : L.IsHomogeneousCoords (specMap v.valuationSubring.subtype ≫ α) f) :
    ∃ (i : ι) (p : ι → v.valuationSubring), f i ≠ 0 ∧ (∀ j, (p j : ℂ) = f j / f i) ∧
      IsIntegralCoords f p ∧
      L.IsHomogeneousCoords (specMap (residue v.valuationSubring) ≫ α)
        fun j ↦ residue v.valuationSubring (p j) := by
  obtain ⟨i, hi⟩ := L.exists_landsIn α
  let p (j : ι) : v.valuationSubring := L.transition i j (.of _) α
  have hp_one : p i = 1 := L.transition_self _ _ _ hi
  -- the complex point of the arc lands in the chart `i`, so its coordinate `i` is a unit
  have h_ne : f i ≠ 0 := ((hf i).left.mp (hi.comp _)).ne_zero
  have hp (j : ι) : (p j : ℂ) = f j / f i := by
    -- `p j`, seen in `ℂ`, is the transition function at the complex point of the arc
    have h_value :
        L.transition i j (.of ℂ) (specMap v.valuationSubring.subtype ≫ α) = (p j : ℂ) :=
      hL.isRegularOn_transition i j (CommRingCat.ofHom v.valuationSubring.subtype) α hi
    simp [← h_value, (hf i).right j h_ne.isUnit, div_eq_mul_inv]
  have h_red :
      L.IsHomogeneousCoords (specMap (residue v.valuationSubring) ≫ α)
        fun j ↦ residue v.valuationSubring (p j) :=
    -- at the closed point the transition functions are the residues of `p`
    (hL.isHomogeneousCoords_transition hi).map hL
      (show IsUnit (p i) by simp [hp_one]) (CommRingCat.ofHom (residue v.valuationSubring))
  have hp_integral : IsIntegralCoords f p := ⟨f i, hp, i, by simp [hp_one]⟩
  exact ⟨i, p, h_ne, hp, hp_integral, h_red⟩

section GoodReductionArc

variable {V : Type} [FinComplexSpace V] {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ}
  (x : ThetaTorus D g ℓ V) {v : Valuation ℂ NNReal}

/-- At a torsion point `ω = l` in `D.dualTorsion`, an inequality between the valuations of the
theta constants at `l + i` and `l + k` transfers to the valuations of the `i`-th and `k`-th theta
coordinates of `x.torsionLift ω`. -/
private lemma valuation_thetaCoord_torsionLift_le (l i k : D.dualTorsion)
    (h_const : v (x.thetaCoord (l + i) 0) ≤ v (x.thetaCoord (l + k) 0)) :
    let ω : D.levelTorsion := ⟨l, D.dualTorsion_le_levelTorsion l.property⟩
    v (x.thetaCoord i (x.torsionLift ω)) ≤ v (x.thetaCoord k (x.torsionLift ω)) := by
  intro ω
  -- At zero the translation law scales both theta constants by the same valuation.
  have h_shift (j : D.dualTorsion) : v (x.thetaCoord j (x.torsionLift ω)) =
      v (Complex.exp (x.automorphyForm (x.torsionLift ω) 0 +
        x.automorphyForm (x.torsionLift ω) (x.torsionLift ω) / 2)) *
        v (x.thetaCoord (l + j) 0) := by
    simpa only [zero_add, map_mul, x.valuation_multiplier_mul_bicharacter_eq_one, one_mul] using
      congrArg v (x.thetaCoord_add_torsionLift l j 0)
  rw [h_shift i, h_shift k]
  exact mul_le_mul_of_nonneg_left h_const zero_le

/-- The peak pattern at the closed point of an arc. Let `x` have good reduction for `v`, with
`v (#T) = 1`. Let `p ω` be the theta coordinates of the level point `ω` of `x`, taken at its lift
`x.torsionLift ω` to `V`, divided by the nonzero coordinate `i ω`, and let their residues be
homogeneous coordinates, for `c ω`, of the closed point of `α`. Then the charts of the `c ω` cover
that point in the pattern of the largest theta constants (`New.Variety.ThetaNull.HasPeakCharts`). -/
private lemma hasPeakCharts_of_hasGoodReduction
    (h_good : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
    (hvT : v (Nat.card D.dualTorsion) = 1) {S : Scheme}
    {α : Spec (.of v.valuationSubring) ⟶ S} {c : D.levelTorsion → LineBundle S D.dualTorsion}
    (i : D.levelTorsion → D.dualTorsion) (p : D.levelTorsion → D.dualTorsion → v.valuationSubring)
    (h_ne : ∀ ω : D.levelTorsion, x.thetaCoord (i ω) (x.torsionLift ω) ≠ 0)
    (hp : ∀ (ω : D.levelTorsion) (j : D.dualTorsion),
      (p ω j : ℂ) = x.thetaCoord j (x.torsionLift ω) / x.thetaCoord (i ω) (x.torsionLift ω))
    (h_red : ∀ ω : D.levelTorsion,
      (c ω).IsHomogeneousCoords (specMap (residue v.valuationSubring) ≫ α)
        fun j : D.dualTorsion ↦ residue v.valuationSubring (p ω j)) :
    HasPeakCharts c (specMap (residue v.valuationSubring) ≫ α) := by
  intro s
  -- The theta constants at `o`, `-o` and `s - o` have the largest valuation.
  obtain ⟨o, ho⟩ := x.exists_forall_valuation_thetaCoord_zero_le h_good hvT s
  refine ⟨o, fun l k hk ↦ ?_⟩
  set ω : D.levelTorsion := ⟨l, D.dualTorsion_le_levelTorsion l.property⟩
  -- Hence the coordinate `k` is at least as large as the coordinate `i ω`, so that their quotient
  -- `p ω k` is a unit of the valuation ring.
  have h_le :
      v (x.thetaCoord (i ω) (x.torsionLift ω)) ≤ v (x.thetaCoord k (x.torsionLift ω)) :=
    valuation_thetaCoord_torsionLift_le x l (i ω) k (ho (l + k) hk (l + i ω))
  refine (h_red ω k).left.mpr ?_
  simpa [v.mem_maximalIdeal_iff, hp, one_le_div₀, h_ne, pos_iff_ne_zero] using h_le

/-- Good reduction along an arc. Let `α` be a map to `S` from the spectrum of the valuation ring of
`v`, where `ρ : 𝓞 E → v.valuationSubring` agrees with the complex embedding `Φ v₀` of `E` and the
prime of `𝓞 E` below the maximal ideal is good for `D`. Let each bundle `c ω` be a linear system,
and let the theta coordinates of the level point `ω` of `x` be homogeneous coordinates of the
generic point of `α` for `c ω`. Then at the closed point of `α` the bundles `c` cut out some set `Z`
(`New.Variety.ThetaNull.IsCutOutAt`): in each chart, the ideal of `Z` is cut out by the affine
coordinates there, with ranks `thetaRanks`. Also, their charts cover that point in the pattern of
the largest theta constants (`New.Variety.ThetaNull.HasPeakCharts`): for each `s` some `o` puts it
in chart `k` of `c l` whenever `l + k` is `o`, `-o` or `s - o`. -/
lemma exists_isCutOutAt_and_hasPeakCharts {ρ : 𝓞 E →+* v.valuationSubring}
    (hρ : ∀ c : 𝓞 E, ρ c = Φ v₀ c.val)
    (h_goodAt : D.IsGoodAt (comap ρ (maximalIdeal v.valuationSubring))) {S : Scheme}
    {α : Spec (.of v.valuationSubring) ⟶ S} {c : D.levelTorsion → LineBundle S D.dualTorsion}
    (hc : ∀ ω : D.levelTorsion, (c ω).IsLinearSystem)
    (hx : ∀ ω : D.levelTorsion, (c ω).IsHomogeneousCoords (specMap v.valuationSubring.subtype ≫ α)
      fun j : D.dualTorsion ↦ x.thetaCoord j (x.torsionLift ω)) :
    (∃ Z : Set (D.dualTorsion → ResidueField v.valuationSubring),
      IsCutOutAt D.paddedNorm D.exponentBound (thetaRanks D.dualTorsion D.paddedNorm) c
        (specMap (residue v.valuationSubring) ≫ α) Z) ∧
    HasPeakCharts c (specMap (residue v.valuationSubring) ≫ α) := by
  -- Over the local ring each level point lies in one chart `i ω`. Its transition functions `p ω`
  -- are integral coordinates of the theta vector and reduce to coordinates of the closed point.
  obtain ⟨h_good, hvT⟩ := x.hasGoodReduction_and_val_card_eq_one hρ h_goodAt
  choose i p h_ne hp hp_integral h_red using
    fun ω : D.levelTorsion ↦ exists_integral_coords_at_closedPoint (hc ω) (hx ω)
  -- Any theta vector is made integral by dividing by a coordinate `m z` of largest valuation.
  have h_max (z : V) : ∃ m : D.dualTorsion, ∀ t : D.dualTorsion,
    v (x.thetaCoord t z) ≤ v (x.thetaCoord m z) :=
    Finite.exists_max _
  choose m hm using h_max
  -- otherwise every coordinate has valuation at most `v 0 = 0`, so the theta vector is zero
  have hm_ne (z : V) : x.thetaCoord (m z) z ≠ 0 := fun h_zero ↦
    x.thetaCoord_vector_ne_zero z (by simpa [h_zero, funext_iff] using hm z)
  let q (z : V) (j : D.dualTorsion) : v.valuationSubring :=
    ⟨x.thetaCoord j z / x.thetaCoord (m z) z, by simp [div_le_one_of_le₀, hm]⟩
  have hq (z : V) : IsIntegralCoords (fun t : D.dualTorsion ↦ x.thetaCoord t z) (q z) :=
    ⟨x.thetaCoord (m z) z, fun j ↦ rfl, m z, by simp [q, hm_ne]⟩
  exact ⟨⟨_, x.isCutOutAt_reduction residue_surjective h_good hq hp_integral h_red⟩,
    hasPeakCharts_of_hasGoodReduction x h_good hvT i p h_ne hp h_red⟩

end GoodReductionArc

variable (D) in
/-- A parameter is an analytic family together with a point of the space containing its domain. -/
abbrev FamilyParameter : Type := AnalyticFamily D × BallBase D.Index

/-- The theta torus of the family `a.1` at the point `a.2`. -/
abbrev FamilyParameter.torus (a : FamilyParameter D) :
    ThetaTorus D a.1.frame (a.1.reflection a.2) (BallFibre E D.Index) :=
  a.1.torus a.2

/-- The theta coordinates of the level point `ω` of the theta torus at the parameter `a`. -/
abbrev FamilyParameter.levelCoords (a : FamilyParameter D) (ω : D.levelTorsion)
    (j : D.dualTorsion) : ℂ :=
  a.torus.thetaCoord j (a.torus.torsionLift ω)

variable (R) in
/-- For a parameter `a` and a level point `ω`, some complex point `t` of projective space over `R`
lies over the complex point `specOver R ℂ` of `Spec R` and has the theta coordinates of `ω` at `a`
as homogeneous coordinates for the hyperplane bundle. -/
lemma exists_isHomogeneousCoords_levelCoords (ω : D.levelTorsion) (a : FamilyParameter D) :
    ∃ t : Spec (.of ℂ) ⟶ ProjSpace D.dualTorsion ⨯ Spec (.of R), t ≫ prod.snd = (specOver R ℂ).hom ∧
      ((hyperplaneBundle D.dualTorsion).pull prod.fst).IsHomogeneousCoords t (a.levelCoords ω) := by
  obtain ⟨j, hj⟩ : ∃ j : D.dualTorsion, a.levelCoords ω j ≠ 0 :=
    Function.ne_iff.mp (a.torus.thetaCoord_vector_ne_zero _)
  exact exists_isHomogeneousCoords (specOver R ℂ).hom hj.isUnit

variable (R) in
/-- The complex point of projective space over `R` whose homogeneous coordinates are the theta
coordinates of the level point `ω` at the parameter `a`. -/
def levelPoint (ω : D.levelTorsion) (a : FamilyParameter D) :
    specOver R ℂ ⟶ Over.mk (prod.snd : ProjSpace D.dualTorsion ⨯ Spec (.of R) ⟶ Spec (.of R)) :=
  homMk (exists_isHomogeneousCoords_levelCoords R ω a).choose
    (exists_isHomogeneousCoords_levelCoords R ω a).choose_spec.1

/-- The theta coordinates of the level point `ω` at `a` are homogeneous coordinates of
`levelPoint R ω a`. -/
lemma isHomogeneousCoords_levelPoint (ω : D.levelTorsion) (a : FamilyParameter D) :
    ((hyperplaneBundle D.dualTorsion).pull prod.fst).IsHomogeneousCoords (levelPoint R ω a).left
      (a.levelCoords ω) :=
  (exists_isHomogeneousCoords_levelCoords R ω a).choose_spec.2

variable (R) in
/-- The reduced closure, in a product of projective spaces over `R` indexed by the level torsion,
of the theta coordinates of the level points at the parameters `y b`. -/
abbrev ThetaClosure [Fintype D.levelTorsion] {B : Type} (y : B → FamilyParameter D) : Type 1 :=
  ReducedClosure fun (ω : D.levelTorsion) (b : B) ↦ levelPoint R ω (y b)

namespace ThetaClosure

section AnyParameters

variable [Fintype D.levelTorsion] {B : Type} {y : B → FamilyParameter D} (C : ThetaClosure R y)

/-- The hyperplane bundle of the factor `ω`, pulled back to the closure. -/
abbrev coordBundle (ω : D.levelTorsion) : LineBundle C.scheme.left D.dualTorsion :=
  ((hyperplaneBundle D.dualTorsion).pull prod.fst).pull (C.proj ω).left

/-- The complex point of the closure at the parameter `y b`. -/
abbrev complexPoint (b : B) : Spec (.of ℂ) ⟶ C.scheme.left := (C.point b).left

/-- The structure map of the closure to `Spec (𝓞 E)`. -/
abbrev toIntegers : C.scheme.left ⟶ Spec (.of (𝓞 E)) := C.scheme.hom ≫ specMap (algebraMap (𝓞 E) R)

lemma isLinearSystem_coordBundle (ω : D.levelTorsion) : (C.coordBundle ω).IsLinearSystem :=
  (isLinearSystem_hyperplaneBundle.pull _).pull _

/-- The theta coordinates of the level point `ω` at the parameter `y b` are homogeneous
coordinates of the complex point at `b` for the bundle of the factor `ω`. -/
lemma isHomogeneousCoords_complexPoint (b : B) (ω : D.levelTorsion) :
    (C.coordBundle ω).IsHomogeneousCoords (C.complexPoint b) ((y b).levelCoords ω) := by
  -- The bundle is pulled back along the projection to the factor `ω`, which sends the point at `b`
  -- to `levelPoint R ω (y b)`.
  rw [IsHomogeneousCoords.pull_iff, ← comp_left, C.point_comp_proj]
  exact isHomogeneousCoords_levelPoint ω (y b)

/-- The morphism `C.scheme.hom` has a projective embedding, obtained via `C.incl` into a product of
projective spaces. -/
instance hasProjEmbedding : HasProjEmbedding C.scheme.hom :=
  HasProjEmbedding.of_isClosedImmersion_pi C.incl (h := fun _ ↦ ⟨isProjEmbedding_projSpace⟩)

/-- The product of the bundles `C.coordBundle ω` over all `ω` embeds the closure in projective
space over `R`. -/
lemma isProjEmbedding_pi_coordBundle : (pi C.coordBundle).IsProjEmbedding C.scheme.hom :=
  isProjEmbedding_pi C.proj (fun _ ↦ isProjEmbedding_projSpace) C.hom_ext

variable [IsNoetherianRing R] {κ : Type} [Finite κ] {j : κ → B}

/-- Let `R` be a noetherian `𝓞 E`-subalgebra of the CM field `E`, with the PEL data `D` good at its
maximal ideals. If finitely many points `j i` are dense in the closure `C`, then every point `z`
specialises to the centre of an arc through one of them, and the arc lies over a good prime. -/
lemma exists_arc_isGoodAt (hR_good : IsGoodOver D R)
    (h_dense : IsDenseFamily fun i : κ ↦ C.complexPoint (j i)) (z : C.scheme.left) :
    ∃ (i : κ) (v : Valuation ℂ NNReal) (α : Spec (.of v.valuationSubring) ⟶ C.scheme.left),
      specMap v.valuationSubring.subtype ≫ α = C.complexPoint (j i) ∧
      z ⤳ α (closedPoint v.valuationSubring) ∧
      D.IsGoodAt
        ((maximalIdeal v.valuationSubring).comap (Spec.preimage (α ≫ C.toIntegers)).hom) := by
  -- By properness `z` specialises to a point `w` over a maximal ideal `m` of `R`.
  have h_noeth : IsLocallyNoetherian C.scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian C.scheme.hom
  obtain ⟨m, hm, hzm⟩ := (C.scheme.hom z).asIdeal.exists_le_maximal (C.scheme.hom z).isPrime.ne_top
  obtain ⟨w, hzw, hw⟩ : ∃ w : C.scheme.left, z ⤳ w ∧ C.scheme.hom w = ⟨m, hm.isPrime⟩ :=
    C.scheme.hom.isClosedMap.specializingMap
      ((PrimeSpectrum.le_iff_specializes _ ⟨m, hm.isPrime⟩).mp hzm)
  -- An arc from one of the dense complex points `j i` has `w` as its closed point.
  obtain ⟨i, v, α, hα, rfl⟩ := exists_valuative_arc_of_isDenseFamily _ h_dense w
  refine ⟨i, v, α, hα, hzw, ?_⟩
  -- The ideal in question is the prime of `𝓞 E` below `m`.
  have h_ideal :
      (maximalIdeal v.valuationSubring).comap (Spec.preimage (α ≫ C.toIntegers)).hom =
        (C.scheme.hom (α (closedPoint v.valuationSubring))).asIdeal.comap (algebraMap (𝓞 E) R) :=
    congrArg (fun f ↦ (f (closedPoint _)).asIdeal) (Spec.map_preimage (α ≫ C.toIntegers))
  rw [h_ideal, hw]
  exact hR_good m hm

/-- The family `X` over the closure has the theta tori as fibres: at each point `b` there is a model
of the fibre on the torus at `y b` whose theta coordinates are those of the torus. -/
def HasThetaFibres (X : ThetaFamily D C.scheme.left C.toIntegers) : Prop :=
  ∀ b : B, X.IsModelledOn (C.complexPoint b) (y b).torus

omit [Fintype D.levelTorsion] in
/-- If a point `z` of a scheme `S` specialises to the image of a field-valued point `t` where the
bundles `c` have peak charts (`HasPeakCharts`), then for every `s : D.dualTorsion` there is
`o : D.dualTorsion` such that `o`, `-o`, and `s - o` are nonvanishing indices for `c` at `z`. -/
private lemma exists_isNonvanishingIndex_of_hasPeakCharts {S : Scheme}
    {c : D.levelTorsion → LineBundle S D.dualTorsion} {K : Type} [Field K]
    {t : Spec (.of K) ⟶ S} {z : S} (h_spec : z ⤳ t (closedPoint K))
    (h_peak : HasPeakCharts c t) (s : D.dualTorsion) :
    ∃ o : D.dualTorsion, IsNonvanishingIndex c z o ∧ IsNonvanishingIndex c z (-o) ∧
      IsNonvanishingIndex c z (s - o) := by
  -- A chart is open, so it holds `z` once it holds the closed point of the arc.
  obtain ⟨o, ho⟩ := h_peak s
  have h_index (a : D.dualTorsion) (ha : a ∈ [o, -o, s - o]) : IsNonvanishingIndex c z a :=
    fun l k hk ↦ h_spec.mem_open (LineBundle.opens ..).isOpen
      (landsIn_iff_mem.mp (ho l k (hk.symm ▸ ha)))
  exact ⟨o, h_index o (.head _), h_index (-o) (.tail _ (.head _)),
    h_index (s - o) (.tail _ (.tail _ (.head _)))⟩

/-- For each point `z` of the reduced closure `C`, good reduction along an arc from a dense complex
point produces a point `t : Spec (.of K) ⟶ C.scheme.left` over an algebraically closed field `K` to
which `z` specialises, such that `C.coordBundle` cuts out a closed subset with ranks `thetaRanks`
and has peak charts at `t`. -/
private lemma exists_residuePoint_isCutOutAt_and_hasPeakCharts
    (hR_good : IsGoodOver D R) (h_dense : IsDenseFamily fun i : κ ↦ C.complexPoint (j i))
    (h_base : ∀ (b : B) (c : 𝓞 E),
      (Spec.preimage (C.complexPoint b ≫ C.toIntegers)).hom c = Φ v₀ c.val)
    (z : C.scheme.left) :
    ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K) (t : Spec (.of K) ⟶ C.scheme.left),
      z ⤳ t (closedPoint K) ∧
      (∃ Z, IsCutOutAt D.paddedNorm D.exponentBound (thetaRanks D.dualTorsion D.paddedNorm)
        C.coordBundle t Z) ∧
      HasPeakCharts C.coordBundle t := by
  obtain ⟨i, v, α, hα, h_spec, h_good⟩ := C.exists_arc_isGoodAt hR_good h_dense z
  let t : Spec (.of (ResidueField v.valuationSubring)) ⟶ C.scheme.left :=
    specMap (residue v.valuationSubring) ≫ α
  have h_red :
      (∃ Z, IsCutOutAt D.paddedNorm D.exponentBound (thetaRanks D.dualTorsion D.paddedNorm)
        C.coordBundle t Z) ∧
        HasPeakCharts C.coordBundle t := by
    refine exists_isCutOutAt_and_hasPeakCharts (y (j i)).torus ?_ h_good
      C.isLinearSystem_coordBundle ?_
    · simpa [← hα] using h_base (j i)
    · simpa only [hα] using C.isHomogeneousCoords_complexPoint (j i)
  have h_closed : z ⤳ t (closedPoint (ResidueField v.valuationSubring)) := by
    rwa [← comap_closedPoint (residue _)] at h_spec
  exact ⟨ResidueField v.valuationSubring, inferInstance, inferInstance, t, h_closed, h_red.left,
    h_red.right⟩

/-- Let `R` be a noetherian `𝓞 E`-subalgebra of the CM field `E`, the localisation of `𝓞 E` at `M`,
with the PEL data `D` good at its maximal ideals. Let `C` be the reduced closure, in a product over
the level torsion of projective spaces over `R`, of the theta coordinates of the level points at the
parameters `y b`. If the complex points of `C` at finitely many parameters `y (j i)` are dense, then
there is a theta family `X` over `C` (via its structure map to `Spec 𝓞 E`) such that for every `b`
the fibre at the complex point `b` has a model on the theta torus at `y b` with the same theta
coordinates. -/
lemma exists_hasThetaFibres (M : Submonoid (𝓞 E)) [IsLocalization M R] (hR_good : IsGoodOver D R)
    (h_dense : IsDenseFamily fun i : κ ↦ C.complexPoint (j i)) :
    ∃ X : ThetaFamily D C.scheme.left C.toIntegers, C.HasThetaFibres X := by
  -- Apply `exists_thetaFamily_of_points`, using good reduction along an arc to a residue point
  -- `t z` for each `z`.
  have h_noeth : IsLocallyNoetherian C.scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian C.scheme.hom
  have h_base (b : B) (c : 𝓞 E) :
      (Spec.preimage (C.complexPoint b ≫ C.toIntegers)).hom c = Φ v₀ c.val := by
    -- after unfolding, both sides are the embedding of `𝓞 E` in `ℂ` through `R`
    change _ = algebraMap R ℂ (algebraMap (𝓞 E) R c)
    simp [complexPoint, toIntegers]
  have h_res := C.exists_residuePoint_isCutOutAt_and_hasPeakCharts hR_good h_dense h_base
  obtain ⟨hβ_unit, hT_unit⟩ := isUnit_star_sub_and_card_of_isGoodOver hR_good
  refine exists_thetaFamily_of_points j h_dense
    (IsPreimmersion.of_isLocalization M).instMonoScheme h_base
    C.isLinearSystem_coordBundle C.isProjEmbedding_pi_coordBundle
    C.isHomogeneousCoords_complexPoint hβ_unit hT_unit (fun z ↦ ?_) fun z s ↦ ?_
  · obtain ⟨K, _, _, t, h_closed, h_cut, -⟩ := h_res z
    exact ⟨K, inferInstance, inferInstance, t, h_closed, h_cut⟩
  · obtain ⟨_, _, _, _, h_closed, -, h_peak⟩ := h_res z
    exact exists_isNonvanishingIndex_of_hasPeakCharts h_closed h_peak s

end AnyParameters

variable [Fintype D.levelTorsion] (C : ThetaClosure R (id : FamilyParameter D → FamilyParameter D))

/-- In an analytic family `F` the point of the closure depends holomorphically on the parameter. -/
lemma holomorphicAt_complexPoint {F : AnalyticFamily D} ⦃b : BallBase D.Index⦄ (hb : b ∈ F.domain) :
    HolomorphicAt (fun b' : BallBase D.Index ↦ C.complexPoint (F, b')) b := by
  -- After scaling by `u b' ≠ 0` the theta coordinates are analytic in `b'`.
  obtain ⟨u, hu, hu_ne⟩ := F.exists_analytic_thetaCoord hb
  -- The coordinates of the point at `b'` in the product of the bundles are the products over `ω`
  -- of the scaled theta coordinates of the level points `ω`.
  let coords (b' : BallBase D.Index) (k : D.levelTorsion → D.dualTorsion) : ℂ :=
    ∏ ω : D.levelTorsion, (u b' • FamilyParameter.levelCoords (F, b') ω) (k ω)
  have h_analytic (k : D.levelTorsion → D.dualTorsion) : AnalyticAt ℂ (fun b' ↦ coords b' k) b :=
    Finset.analyticAt_fun_prod _ fun ω _ ↦
      (hu ..).comp₂ analyticAt_id (F.analyticAt _ hb (toRealVectors (ratLift F.frame ω.val)))
  refine .of_isHomogeneousCoords C.isProjEmbedding_pi_coordBundle h_analytic
    (hu_ne.mono fun b' h_unit ↦ ?_) fun _ ↦ Over.w _
  exact .pi fun ω ↦ (C.isHomogeneousCoords_complexPoint (F, b') ω).smul h_unit

/-- Let `m a` be a model of the fibre of `X` at the parameter `a` on the theta torus at `a`, whose
theta functions `(m a).θ` are those of the torus (`hθ`). Then for a point `b` of the domain of an
analytic family `F`, the uniformisations `(m (F, b')).uniformisation` of the fibres, followed by the
maps to the total space, are holomorphic in the parameter `b'` and the fibre variable together. -/
lemma holomorphicAt_uniformisation {X : ThetaFamily D C.scheme.left C.toIntegers}
    (m : ∀ a : FamilyParameter D, TorusModel (X := X) (C.complexPoint a) a.torus.toPeriodMap)
    (hθ : ∀ a : FamilyParameter D,
      (m a).θ = fun (z : BallFibre E D.Index) (μ : D.dualTorsion) ↦ a.torus.thetaCoord μ z)
    (F : AnalyticFamily D) (b : BallBase D.Index) (hb : b ∈ F.domain) (z : BallFibre E D.Index) :
    HolomorphicAt (fun q : BallBase D.Index × BallFibre E D.Index ↦
      atGeneric (m (F, q.1)).uniformisation.expMap q.2 ≫
        (ThetaObject.toFamily (X := X) (C.complexPoint (F, q.1))).left) (b, z) := by
  -- Both the theta coordinates on the fibre and the coordinates of the base point are holomorphic.
  obtain ⟨u, hu, hu_ne⟩ := F.exists_analytic_thetaCoord hb
  obtain ⟨q, hq, hq_lifts⟩ := (C.holomorphicAt_complexPoint hb).exists_isHomogeneousCoords
    C.isProjEmbedding_pi_coordBundle.isLinearSystem
  refine .of_isHomogeneousCoords (b := (specOver R ℂ).hom)
    (X.embeds.mul C.isProjEmbedding_pi_coordBundle)
    (fun _ ↦ (hu ..).mul ((hq _).comp analyticAt_fst))
    (((hq_lifts.and hu_ne).prod_inl_nhds _).mono fun w ⟨h_base, h_unit⟩ ↦ .mul ?_ ?_)
    fun _ ↦ by simp [complexPoint]
  · -- the bundle of a fibre is `X.lineBundle` pulled back along the map of the fibre to the total
    -- space
    simpa [hθ, lineBundle, IsHomogeneousCoords.pull_iff] using
      ((m _).hasThetaCoords.hasFieldCoords _).smul h_unit
  · simpa [IsHomogeneousCoords.pull_iff] using h_base

variable [IsDedekindDomain R] (M : Submonoid (𝓞 E)) [IsLocalization M R]

include M in
/-- Let `R` be a Dedekind domain, the localisation of `𝓞 E` at `M`, with `D` good at its maximal
ideals. Parameters `x = (F, b)` and `x'` whose moduli points `F.ballPoint 0 (b, 0)` are isomorphic
at level `D.level` (by `z`, which lies in the level group `levelGU D.Index D.level` and matches
their reflections) have the same point in the closure. -/
lemma point_eq_of_isLevelIso (hR_good : IsGoodOver D R) {x x' : FamilyParameter D}
    {z : GL D.Index E}
    (h_iso : (x.fst.ballPoint 0 (x.snd, 0) : ModuliPoint E D.Index 0).IsLevelIso
      (levelGU D.Index D.level) z (x'.fst.ballPoint 0 (x'.snd, 0))) :
    C.point x = C.point x' := by
  -- Compare the models of the two fibres in the family over the closure of these two parameters.
  obtain ⟨C'⟩ : Nonempty (ThetaClosure R ![x, x']) := inferInstance
  obtain ⟨X, hX⟩ := C'.exists_hasThetaFibres (j := id) M hR_good C'.isSeparatingFamily.right
  choose m _ using hX
  -- The level isomorphism identifies the base points of the two torus models.
  have h_eq : C'.point 0 = C'.point 1 := OverMorphism.ext <|
    ((m 0).eq_and_comp_toFamily_eq_of_mem_levelGU (m 1)
      (a := x.fst.ballPoint 0 (x.snd, 0)) (b := x'.fst.ballPoint 0 (x'.snd, 0))
      (𝔪 := ⟨D.level, mem_nonZeroDivisors_iff_ne_zero.mpr D.level_ne_zero⟩) (z := z)
      h_iso.mem_level h_iso.mem_level h_iso.reflection_eq nofun).1
  -- `C` and `C'` have the same factors, and the points of `C` are determined by their projections
  have h_proj (ω : D.levelTorsion) : C.point x ≫ C.proj ω = C.point x' ≫ C.proj ω := by
    simpa using h_eq =≫ C'.proj ω
  exact C.hom_ext h_proj

/-- The point `b` of the domain of `F` is generic: the point of the closure at `b` specialises to
the points at all parameters in the domain of `F`. -/
def IsGenericParameter (F : AnalyticFamily D) (b : BallBase D.Index) : Prop :=
  b ∈ F.domain ∧
    ∀ b' ∈ F.domain, C.complexPoint (F, b) (closedPoint ℂ) ⤳ C.complexPoint (F, b') (closedPoint ℂ)

include M in
/-- The generic points of finitely many analytic families are dense in the closure. -/
lemma exists_finite_isDenseFamily (hR_good : IsGoodOver D R) :
    ∃ (ι : Type) (_ : Finite ι) (a : ι → FamilyParameter D),
      (∀ i : ι, C.IsGenericParameter (a i).fst (a i).snd) ∧
      IsDenseFamily fun i : ι ↦ C.complexPoint (a i) := by
  -- Every moduli point is isomorphic at level `D.level` to a point of one of finitely many
  -- families.
  obtain ⟨ι, f, hι, h_rep⟩ := ModuliPoint.exists_finite_analyticFamily_isLevelIso D 0
    D.level_ne_zero
  choose b hb h_generic using fun i : ι ↦ exists_generic_member C.scheme.hom (f i).domain.isOpen
    (f i).isConnected C.holomorphicAt_complexPoint
  refine ⟨ι, hι, fun i ↦ (f i, b i), fun i ↦ ⟨hb i, h_generic i⟩,
    C.isSeparatingFamily.right.of_specializes fun x ↦ ?_⟩
  obtain ⟨i, a, ha, z, h_iso⟩ := h_rep (x.fst.ballPoint 0 (x.snd, 0))
  have h_pt : C.point x = C.point (f i, a.1) :=
    C.point_eq_of_isLevelIso M hR_good (z := z) ⟨h_iso.mem_level, h_iso.reflection_eq, nofun⟩
  exact ⟨i, h_pt.symm ▸ h_generic i _ ha.1⟩

/-- Let `X` have the theta tori as fibres and `a` be a generic parameter. Let `α` be an arc whose
generic point is the complex point at `a` and whose closed point lies over a prime good for `D`.
Then some open `U` through which `α` factors is smooth of relative dimension `card D.Index - 1`
over `Spec R`. -/
lemma exists_smooth_near_arc {X : ThetaFamily D C.scheme.left C.toIntegers}
    (hX : C.HasThetaFibres X)
    {a : FamilyParameter D} (ha : C.IsGenericParameter a.fst a.snd) {v : Valuation ℂ NNReal}
    {α : Spec (.of v.valuationSubring) ⟶ C.scheme.left}
    (hα : specMap v.valuationSubring.subtype ≫ α = C.complexPoint a)
    (h_good : D.IsGoodAt
      ((maximalIdeal v.valuationSubring).comap (Spec.preimage (α ≫ C.toIntegers)).hom)) :
    ∃ U : C.scheme.left.Opens, LandsIn α U ∧
      SmoothOfRelativeDimension (Fintype.card D.Index - 1) (U.ι ≫ C.scheme.hom) := by
  -- The family is an immersion at the generic point, and `card D.Index - 1` bounds the dimension
  -- of the tangent space at the closed point.
  obtain ⟨F, b⟩ := a
  obtain ⟨hb, h_generic⟩ := ha
  choose m hθ using hX
  have h_imm : IsHolomorphicImmersionAt (fun b' : BallBase D.Index ↦ C.complexPoint (F, b')) b :=
    F.isHolomorphicImmersionAt_of_holomorphicAt (fun b' ↦ m (F, b')) hb
      (C.holomorphicAt_uniformisation m hθ F b hb)
  -- near `b`, the points along `F` are specialisations of the point at `b` (`h_generic`)
  refine exists_landsIn_smoothOfRelativeDimension (ϑ := residue _) C.scheme.hom h_imm hα
    (fun _ ↦ Over.w _)
    (algebraMap_injective ..) ((F.domain.isOpen.eventually_mem hb).mono h_generic)
    fun _ τ h_reduction h_over ↦ ?_
  -- The model of the generic fibre extends along the arc, so
  -- `finrank_tangent_le_card_index_sub_one` applies.
  obtain ⟨m', -⟩ := (m (F, b)).exists_torusModel_of_isPullbackAlong hα
  refine finrank_tangent_le_card_index_sub_one h_reduction ?_ m'.fullStructure
    (m'.hasSpanningCoords_of_specMap_comp_eq (residue _) rfl) rfl ?_
  · simpa [← comap_ker, ker_residue, ThetaObject.baseHom] using h_good
  · simp [ThetaObject.baseHom, toIntegers, reassoc_of% h_over, comp_assoc]

end ThetaClosure

/-- Existence of the universal family. Let `R` be the localisation of `𝓞 E` at a submonoid of
non-zero-divisors, and let `D` be good (`New.PEL.IsGoodAt`) at the contraction to `𝓞 E` of every
maximal ideal of `R`. Then there is a theta family (an abelian scheme with `𝓞 E`-action, a line
bundle with point-separating coordinates and level points) over an `R`-scheme `S`, projective and
smooth of relative dimension `card D.Index - 1`. It comes with a dense set of complex points indexed
by pairs of an analytic family of tori `f` and a parameter `b`, at which the fibres are uniformised
by the tori, holomorphically in `b` on the domain of `f`. -/
theorem nonempty_universalFamily {M : Submonoid (𝓞 E)} [IsLocalization M R]
    (hM_le : M ≤ nonZeroDivisors (𝓞 E)) (hR_good : IsGoodOver D R) :
    Nonempty (UniversalFamily D R) := by
  -- The base is the closure `C` of the theta coordinates of the level points at all parameters.
  -- Finitely many generic points are dense in it, so it carries a family `X`. It is smooth near
  -- each of the arcs `α z`, and these neighbourhoods cover it.
  have : Finite D.levelTorsion := finite_torsionBy ⟨_, by simp [D.level_ne_zero]⟩
  let := Fintype.ofFinite D.levelTorsion
  have := IsLocalization.isDedekindDomain (𝓞 E) hM_le R
  obtain ⟨C⟩ : Nonempty (ThetaClosure (D := D) R id) := inferInstance
  obtain ⟨ι, hι, a, h_generic, h_dense⟩ := C.exists_finite_isDenseFamily M hR_good
  obtain ⟨X, hX⟩ := C.exists_hasThetaFibres M hR_good h_dense
  choose i v α hα h_spec h_good using C.exists_arc_isGoodAt hR_good h_dense
  choose U hU hU_smooth using fun z ↦
    C.exists_smooth_near_arc hX (h_generic (i z)) (hα z) (h_good z)
  choose m hθ using hX
  exact ⟨{
    isDedekindDomain := inferInstance, base := C.scheme, family := X
    hasProjEmbedding := C.hasProjEmbedding, obj := C.point, model := m
    holomorphic := C.holomorphicAt_uniformisation m hθ, dense := C.isSeparatingFamily.right
    smooth := HasRingHomProperty.instIsZariskiLocalAtSource.of_iSup_eq_top U
      (top_unique fun z _ ↦ le_iSup U z ((h_spec z).mem_open (U z).isOpen (hU z ⟨⟩)))
      hU_smooth }⟩

end New.Variety.ThetaNull

end
