module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Lib.GaloisRep.Main.LocalConditions
public import Lib.Cohomology.Etale.EllAdicCohomology
public import Lib.PadicComparison.HodgeTate.Map
public import Lib.PadicComparison.Primitive.PeriodCoefficients
import Lib.General.Geometry.PointsOfProperSchemes
import Lib.PadicComparison.Descent.TestCovers
import Lib.PadicComparison.HodgeTate.GaloisWeight
import Lib.PadicComparison.Primitive.ComparisonTheorem
import Lib.PadicComparison.Primitive.Periods

/-!
# The period map for ℓ-adic cohomology on p-adic tests, and Hodge–Tate weights

This file compares the geometric cohomology `New.Variety.ellAdicCohom R Ω n` of an `R`-scheme `Y`
(`Ω` an `R`-algebra on which a group `Γ` acts by ring maps fixing the image of `R`), written
`V^n(Y)`, with the cohomology of the points of `Y` in `p`-adic tests. A vector has weight `h`
(`New.HasHodgeTateWeight`) if Galois acts on it by the `(-h)`-th power of the cyclotomic character.

## Main definitions and results

* `New.Variety.toTwistAlg`: the identity of a `p`-adic test as an `R`-algebra map to its Galois
  twist.
* `New.Variety.exists_period_map`: the period map is natural, Galois equivariant, and bijective for
  proper charted `Y`. It is the pull-back along the comparison of
  `New.Variety.exists_primitive_period_comparison`.
* `New.Variety.exists_hasHodgeTateWeight`: the value of the Hodge–Tate map on a Hodge class comes
  from a vector of weight `h`, naturally in maps to `Y`.

Notions from other files:
* `New.Variety.PadicTest`: A p-adic test c: a non-empty family of cells, whose product is the ring
  `c.ProdRing`, with a ring map from O_C, the integers of ℂ_p, to that product.
* `New.Variety.PadicTest.twist`: For g in G_p, the endofunctor of p-adic tests that keeps the ring
  and precomposes its structure map O_C → c.ProdRing with the action of g.

## Relation to the literature

Known result: The primitive comparison theorem and the period isomorphism. Here coefficients are
constant, schemes are proper and charted (`New.Variety.IsCharted`), cohomology is taken on test
rings, and the maximal ideal is put into the coefficients. The result is deduced from the duality
comparison on products of projective lines, without almost finiteness. Source: P. Scholze, p-adic
Hodge theory for rigid-analytic varieties, Forum Math. Pi 1 (2013), Thm 1.3 and 5.1; for the method,
B. Zavyalov, Poincaré duality in abstract 6-functor formalisms, arXiv 2301.03821, Thm 3.3.3 and
Appl. 1.3.4; Li–Reinecke–Zavyalov, arXiv 2410.08200, §6.4.

Known result: The Hodge–Tate map from Hodge cohomology to p-adic étale cohomology. The target here
is cohomology on test rings, which is not identified with étale cohomology. Only the natural
multiplicative map into the part of weight h is built, from the torsor of lifts modulo the square of
the kernel of Fontaine's map, and bijectivity is not proved. Source: Scholze, p-adic Hodge theory
for rigid-analytic varieties, Forum Math. Pi 1 (2013), Cor. 1.8; the construction follows Bhatt, The
Hodge–Tate decomposition via perfectoid spaces, Arizona Winter School 2017, §3.4.

## References

* [Zavyalov, *Poincaré duality in abstract 6-functor formalisms* (Theorem 3.3.3)][zavyalov2023]
* [Zavyalov, *Poincaré duality in abstract 6-functor formalisms*
  (Application 1.3.4 (4))][zavyalov2023]
* [Bhatt, *The Hodge-Tate decomposition via perfectoid spaces* (§3.4)][bhatt2017]
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry ModuleCat.Algebra New.Period New.Variety.PadicTest

/-!
## The period map on p-adic tests

The period map compares the geometric `p`-adic cohomology `New.Variety.ellAdicCohom R Ω n` of an
`R`-scheme `Y`, extended to a period ring `K`, with the cohomology of the points of `Y` in `p`-adic
tests (`New.Variety.PadicTest`, `New.Variety.testPoints`) with coefficients `Ψ`. Here `θ` identifies
`Ψ c` with `K ⊗_S (S ⊗_{A_inf} W(c^♭))^`, the hat denoting `p`-adic completion, for an
`A_inf`-algebra `S`.
-/

namespace New.Variety

open TensorProduct Function Functor AlgebraTensorModule Comparison Module

variable {p : ℕ} [ThePrime p] {R : CommRingCat} [Algebra R OC] [Algebra R Ω]
  {e : Ω →+* PadicAlgCl p} (he : ∀ r : R, e (algebraMap R Ω r) = (algebraMap R OC r : ℂ_[p]))
  {S : Type} [CommRing S] [Algebra Ainf S]
  (K : Type) [CommRing K] [Algebra S K] [Algebra ℚ_[p] K] [Algebra ℤ_[p] K]
  [IsScalarTower ℤ_[p] ℚ_[p] K] {Ψ : PadicTest ⥤ ModuleCat K}
  (θ : asModules (tilt ⋙ periodAlg S) ⋙ tensorWith K K ≅ Ψ) (n : ℕ)
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
  {j : Γ → Gp p} (hj : ∀ (g : Γ) (x : Ω), j g (e x) = e (g • x))

/-- The identity of a test is a map of `R`-algebras to its twist by `j g`. Here
`algFunctor ⋙ restrictAlg R OC` sends a test `c` to the ring `c.ProdRing`, made an `R`-algebra
through `R → O_C`. -/
noncomputable def toTwistAlg (g : Γ) :
    algFunctor ⋙ restrictAlg R OC ⟶ PadicTest.twist (j g) ⋙ algFunctor ⋙ restrictAlg R OC where
  -- `g` fixes the image of `R` in `Ω`, so `j g` fixes its image in `OC`.
  app c := CommAlg.homOfRingHom (RingHom.id ((algFunctor ⋙ restrictAlg R OC).obj c)) fun z ↦
    congrArg c.structureMap (Subtype.ext (by simp [← he, hj]))

/-- A point of `Y` in a test is a point of `Y` in the twist of the test by `j g`. -/
noncomputable def toTwistPoints (g : Γ) (Y : Over (Spec R)) :
    testPoints.obj Y ⟶ PadicTest.twist (j g) ⋙ testPoints.obj Y :=
  whiskerRight (toTwistAlg he hj g) (algPointsOf R R Y)

/-- `ℚ_p` is a localization of `ℤ_p`, so the two scalar actions on `K ⊗ M` agree. -/
instance (M : ModuleCat ℚ_[p]) : CompatibleSMul ℤ_[p] ℚ_[p] K M :=
  IsLocalization.tensorProduct_compatibleSMul (nonZeroDivisors _) ..

section

variable {K n}

/-- The element `θ (a ⊗ 1 ⊗ w)` of `Ψ c`, for `a` in `K` and a Witt vector `w` over the tilt of
the test `c`. -/
noncomputable abbrev periodTmul (c : PadicTest) (a : K) (w : WittVector p c.TiltRing) : Ψ.obj c :=
  θ.hom.app c (a ⊗ₜ AdicCompletion.of _ _ (1 ⊗ₜ w))

/-- The map of coefficients `β`, from the twist of `Ψ` by `g` to `Ψ`, acts as `σ` on the elements
`θ (a ⊗ 1 ⊗ w)`, where `w` is a Witt vector whose coordinates are fixed by Frobenius.
`moduleCoeff Ψ` is `Ψ` with values lifted by `ULift`, and `⟨_⟩` wraps an element of `Ψ c`. -/
def ActsAsOnFrobeniusFixed (g : Gp p) (β : PadicTest.twist g ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ)
    (σ : K → K) : Prop :=
  ∀ (c : PadicTest) (a : K) (w : WittVector p c.TiltRing), (∀ i : ℕ, w.coeff i ^ p = w.coeff i) →
    β.app c ⟨periodTmul θ ((PadicTest.twist g).obj c) a w⟩ = ⟨periodTmul θ c (σ a) w⟩

/-- A `p`-adic period map: `K`-linear maps `J Y` from `K ⊗ V^n(Y)` to `H^n` of the points of `Y`
in tests, with coefficients `Ψ`, that are natural, Galois equivariant and bijective on proper
charted `Y`. Here `V^n(Y)` is the geometric `p`-adic cohomology `ellAdicCohom R Ω n` of `Y`. -/
structure IsPadicPeriodMap
    (J : ∀ Y : Over (Spec R), K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ →ₗ[K]
      H (freeAb.obj (testPoints.obj Y)) (moduleCoeff Ψ) n) : Prop where
  /-- `J` commutes with the pull-back along `f : W ⟶ Y`. -/
  natural (W Y : Over (Spec R)) (f : W ⟶ Y) (x : K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩) :
    J W ((((ellAdicCohom R Ω n).map f.op).hom.restrictScalars ℤ_[p]).baseChange K x) =
      H.map (moduleCoeff Ψ) (freeAb.map (testPoints.map f)) n (J Y x)
  /-- `J` carries `σ ⊗ g` to the pull-back along `β` and the twist by `j g`, if `β` acts as `σ`. -/
  equivariant (Y : Over (Spec R)) (g : Γ) (σ : K →ₗ[ℤ_[p]] K)
    (β : PadicTest.twist (j g) ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ)
    (hβ : ActsAsOnFrobeniusFixed θ (j g) β σ) (x : K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩) :
    J Y (TensorProduct.map σ
        ((ellAdicCohom.galoisAction R Ω Γ Y n g).restrictScalars ℤ_[p]) x) =
      (Comparison.of (PadicTest.twist (j g)) β).pull (freeAbMap (toTwistPoints he hj g Y)) n
        (J Y x)
  /-- `J Y` is bijective if `Y` is proper and charted over `Ω`. -/
  bijective (Y : Over (Spec R)) [IsCharted Y Ω] [IsProper Y.hom] : Bijective (J Y)

end

omit [Algebra ℚ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K] in
/-- Let `γ` send `a ⊗ x` to `θ (a ⊗ 1 ⊗ w)`, where `w` is the Witt vector over the tilt obtained
from `x`, and let `β` act as `σ` on the elements `θ (a ⊗ 1 ⊗ w)` with `w` fixed by Frobenius
(`ActsAsOnFrobeniusFixed`). Then the comparison `x ↦ γ (σ a ⊗ x)` is the comparison
`x ↦ γ (a ⊗ x)` followed by `β`, since Witt vectors of locally constant `𝔽_p`-valued functions are
fixed by Frobenius. -/
private lemma coeffHom_eq_coeffHom_trans_of_actsAsOnFrobeniusFixed
    (γ : genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ)
    (hγ : ∀ (c : PadicTest) (a : K) (x : (wittLocConst p).obj (genericTest.obj c)),
      γ.app c (a ⊗ₜ x) =
        θ.hom.app c (a ⊗ₜ wittToPeriodAlg S (tilt.obj c)
          (WittVector.map (locConstToTilt.app c).hom.toRingHom x)))
    {g : Gp p} {σ : K →ₗ[ℤ_[p]] K} {β : PadicTest.twist g ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ}
    (hβ : ActsAsOnFrobeniusFixed θ g β σ) (a : K) :
    -- `cmp b` is the comparison `x ↦ γ (b ⊗ x)`
    let cmp (b : K) : Comparison ellAdicCoeff (moduleCoeff Ψ) :=
      ⟨genericTest, whiskerLeft genericTest (tensorWith.mk K b _) ≫ coeffMap γ⟩
    (cmp (σ a)).coeffHom = ((cmp a).trans (Comparison.of (PadicTest.twist g) β)).coeffHom := by
  intro cmp
  ext c ⟨w⟩
  let w' : WittVector p c.TiltRing := WittVector.map (locConstToTilt.app c).hom.toRingHom w
  have h_frob (i : ℕ) : w'.coeff i ^ p = w'.coeff i :=
    (map_pow ..).symm.trans (congrArg _ (LocallyConstant.ext fun _ ↦ ZMod.pow_card _))
  have h_acts : β.app c ⟨periodTmul θ ((PadicTest.twist g).obj c) a w'⟩ =
      ⟨periodTmul θ c (σ a) w'⟩ := hβ c a w' h_frob
  -- both sides are `θ (σ a ⊗ 1 ⊗ w')`: the left one by `hγ`, the right one by `hγ` and `hβ`
  have h_lhs : (cmp (σ a)).coeffHom.app c ⟨w⟩ = ⟨periodTmul θ c (σ a) w'⟩ :=
    congrArg ULift.up (hγ c (σ a) w)
  have h_rhs : ((cmp a).trans (Comparison.of (PadicTest.twist g) β)).coeffHom.app c ⟨w⟩ =
      β.app c ⟨periodTmul θ ((PadicTest.twist g).obj c) a w'⟩ :=
    congrArg (β.app c) (congrArg ULift.up (hγ (PadicTest.twist g c) a w))
  exact h_lhs.trans (h_rhs.trans h_acts).symm

/-- The identification `K ⊗[ℤ_[p]] V^n(Y) ≃ₗ[K] K ⊗[ℤ_[p]] H^n(Y_Ω, ℤ_p)` used to define the
period map. -/
private noncomputable def periodMapEquiv (Y : Over (Spec R)) :
    K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ ≃ₗ[K]
      K ⊗[ℤ_[p]] H (freeAb.obj (testIncl ⋙ (geomPoints R Ω).obj Y)) ellAdicCoeff n :=
  equivOfCompatibleSMul ℚ_[p] ℤ_[p] K K (ellAdicCohom R Ω n ⟨Y⟩) ≪≫ₗ cancelBaseChange ..

/-- The map from `ℤ[Y(B)]` to the geometric points of `Y` over `Ω` induced by `e : Ω →+* ℚ̄_p`. -/
private noncomputable def testToGeomPoints (Y : Over (Spec R)) :
    freeAb.obj (testPoints.obj Y) ⟶
      genericTest ⋙ freeAb.obj (testIncl ⋙ (geomPoints R Ω).obj Y) :=
  letI : Algebra Ω ℂ_[p] := RingHom.toAlgebra ((algebraMap _ ℂ_[p]).comp e)
  freeAbMap (toGenericPoints Ω he Y ≫ whiskerLeft _ (whiskerLeft _ (algToBaseChange Ω Y)))

/-- The `p`-adic period map built from a primitive comparison `γ`: it identifies `K ⊗ V^n(Y)` with
`K ⊗ H^n(Y_Ω, ℤ_p)`, moves `K` into the coefficients via `baseChangeMap`, and pulls back along `γ`
and `testToGeomPoints`. -/
private noncomputable def periodMapOf
    (γ : genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ) (Y : Over (Spec R)) :
    K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ →ₗ[K]
      H (freeAb.obj (testPoints.obj Y)) (moduleCoeff Ψ) n :=
  pullₗ γ (testToGeomPoints he Y) n ∘ₗ
    baseChangeMap K K (freeAb.obj (testIncl ⋙ (geomPoints R Ω).obj Y))
      (asModules (wittLocConst p)) n ∘ₗ (periodMapEquiv K n Y).toLinearMap

/-- On a transported pure tensor `a ⊗ x`, `periodMapOf` is the pull-back of `x` along the
comparison `w ↦ γ (a ⊗ w)`. -/
private lemma periodMapOf_tmul
    (γ : genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ) (Y : Over (Spec R))
    (a : K) (x : H (freeAb (testIncl ⋙ geomPoints R Ω Y)) ellAdicCoeff n) :
    periodMapOf he K n γ Y ((periodMapEquiv K n Y).symm (a ⊗ₜ x)) =
      (⟨genericTest, whiskerLeft _ (tensorWith.mk K a _) ≫ coeffMap γ⟩ :
        Comparison ellAdicCoeff (moduleCoeff Ψ)).pull (testToGeomPoints he Y) n x := by
  -- `baseChangeMap` sends `a ⊗ x` to the push-forward of `x` along `w ↦ a ⊗ w`; pulling back
  -- along `γ` after that push-forward is pulling back along the composite comparison.
  simp only [periodMapOf, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply]
  exact (pull_push ⟨_, _⟩ (h := rfl) ..).trans (Abelian.Ext.comp_mk₀_id _)

omit [Algebra R OC] in
/-- Additive maps out of `K ⊗[ℤ_[p]] V^n(Y)` agree if they agree on transported pure tensors. -/
private lemma ext_periodMapEquiv (Y : Over (Spec R)) {M : Type _} [AddCommMonoid M]
    (f g : K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ →+ M)
    (h : ∀ a x, f ((periodMapEquiv K n Y).symm (a ⊗ₜ x)) =
      g ((periodMapEquiv K n Y).symm (a ⊗ₜ x))) (z) : f z = g z := by
  obtain ⟨z, rfl⟩ := (periodMapEquiv K n Y).symm.surjective z
  induction z with
  | tmul a x => exact h a x
  | add x y hx hy => rw [LinearEquiv.map_add, f.map_add, g.map_add, hx, hy]

/-- Naturality of `periodMapOf` in `Y`: it commutes with pull-back along `f : W ⟶ Y`. -/
private lemma periodMapOf_natural
    (γ : genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ)
    (W Y : Over (Spec R)) (f : W ⟶ Y) (x : K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩) :
    periodMapOf he K n γ W
        ((((ellAdicCohom R Ω n).map f.op).hom.restrictScalars ℤ_[p]).baseChange K x) =
      H.map (moduleCoeff Ψ) (freeAb.map (testPoints.map f)) n (periodMapOf he K n γ Y x) := by
  -- Naturality in `Y`, checked on pure tensors.
  refine ext_periodMapEquiv K n Y ((periodMapOf he K n γ W).toAddMonoidHom.comp
    ((((ellAdicCohom R Ω n).map f.op).hom.restrictScalars ℤ_[p]).baseChange K).toAddMonoidHom)
    ((H.map _ _ n).comp (periodMapOf he K n γ Y).toAddMonoidHom) (fun a x ↦ ?_) x
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, periodMapOf_tmul]
  refine (periodMapOf_tmul he K n γ W a (x.map _ _ n)).trans (map_pull_eq_pull_map ?_ n x).symm
  exact freeAb.hom_ext fun _ _ ↦ by rfl

/-- Galois equivariance of `periodMapOf`: if `γ` sends `a ⊗ x` to `θ (a ⊗ 1 ⊗ w)` and `β` acts as
`σ` on Frobenius-fixed elements, then `periodMapOf` intertwines `σ ⊗ g` with pull-back along `β`
and the twist by `j g`. -/
private lemma periodMapOf_equivariant
    (γ : genericTest ⋙ asModules (wittLocConst p) ⋙ tensorWith K K ⟶ Ψ)
    (hγ : ∀ (c : PadicTest) (a : K) (x : (wittLocConst p).obj (genericTest.obj c)),
      γ.app c (a ⊗ₜ x) =
        θ.hom.app c (a ⊗ₜ wittToPeriodAlg S (tilt.obj c)
          (WittVector.map (locConstToTilt.app c).hom.toRingHom x)))
    (Y : Over (Spec R)) (g : Γ) (σ : K →ₗ[ℤ_[p]] K)
    (β : PadicTest.twist (j g) ⋙ moduleCoeff Ψ ⟶ moduleCoeff Ψ)
    (hβ : ActsAsOnFrobeniusFixed θ (j g) β σ) (x : K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩) :
    periodMapOf he K n γ Y (TensorProduct.map σ
        ((ellAdicCohom.galoisAction R Ω Γ Y n g).restrictScalars ℤ_[p]) x) =
      (Comparison.of (PadicTest.twist (j g)) β).pull (freeAbMap (toTwistPoints he hj g Y)) n
        (periodMapOf he K n γ Y x) := by
  -- Equivariance, checked on pure tensors.
  refine ext_periodMapEquiv K n Y ((periodMapOf he K n γ Y).toAddMonoidHom.comp (TensorProduct.map σ
    ((ellAdicCohom.galoisAction R Ω Γ Y n g).restrictScalars ℤ_[p])).toAddMonoidHom)
    (((Comparison.of (PadicTest.twist (j g)) β).pull _ n).comp
      (periodMapOf he K n γ Y).toAddMonoidHom)
    (fun a x ↦ ?_) x
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe]
  refine (periodMapOf_tmul he K n γ Y (σ a) (x.map _ _ n)).trans ?_
  rw [periodMapOf_tmul, pull_trans]
  -- Two steps. The two pull-backs are along the same comparison by `hβ`: Witt vectors of
  -- locally constant `𝔽_p`-valued functions are fixed by Frobenius.
  refine (congrArg (fun φ ↦ Comparison.pull ⟨_, φ⟩ _ n _)
    (coeffHom_eq_coeffHom_trans_of_actsAsOnFrobeniusFixed K θ γ hγ hβ a)).trans ?_
  -- And they are along the same map of points, as `e` is equivariant.
  refine (map_pull_eq_pull_map (a' := 𝟙 _) ((Category.id_comp _).trans (.symm ?_)) n
    x).symm.trans (H.map_id ..)
  refine freeAb.hom_ext fun c y ↦
    congrArg FreeAddCommGroup.of (baseChangeOf.ext (congrArg ULift.up ?_) fun z ↦ ?_)
  · apply Spec.map_comp_assoc (𝟙 _) (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing))
  · -- `genericStructureMap_twist` matches the structure map of the twisted test only up to
    -- instances
    exact .symm ((c.genericStructureMap_twist (j g) _).trans (congrArg c.genericStructureMap
      ((UniformSpace.Completion.algEquiv_smul_coe ..).trans (congrArg _ (hj ..)))))

/-- Let `(S, K)` be a period ring pair (`New.Variety.IsPeriodRingPair`: `S` is a `p`-torsion-free,
`p`-adically complete `A_inf`-algebra in which `p` divides `ξ`, and `τ` is a unit in `K`), with `K`
flat over `S`. Let `Ψ` be a functor from `p`-adic tests `B` to `K`-modules, identified by `θ` with
`K ⊗_S (p-adic completion of S ⊗_{A_inf} W(B^♭))`. Let `e : Ω →+* ℚ̄_p` agree with `R → O_C` on `R`,
and let `j : Γ → G_p` satisfy `j g (e x) = e (g • x)`. Then there are `K`-linear maps `J Y` from
`K ⊗ V^n(Y)` to `H^n` of `ℤ[Y(B)]` (the `R`-points of `Y` in tests), with coefficients `Ψ`, that
form a `p`-adic period map (`IsPadicPeriodMap`): natural in `Y`, Galois equivariant, and bijective
for proper charted `Y`. -/
lemma exists_period_map [Algebra ℤ_[p] S] [IsScalarTower ℤ_[p] Ainf S] [IsScalarTower ℤ_[p] S K]
    [Flat S K] (hS : IsPeriodRingPair p S K) :
    ∃ J : ∀ Y : Over (Spec R), K ⊗[ℤ_[p]] (ellAdicCohom R Ω n).obj ⟨Y⟩ →ₗ[K]
      H (freeAb.obj (testPoints.obj Y)) (moduleCoeff Ψ) n, IsPadicPeriodMap he θ hj J := by
  -- `γ : K ⊗ W(LC(Spec c[1/p], 𝔽_p)) → Ψ c` sends `a ⊗ w` to `θ (a ⊗ 1 ⊗ w)` (`hγ`); it is
  -- bijective on cohomology as soon as `primitiveMap` is modulo `p`, given flat base change
  -- and finiteness (`hγ_bij`).
  obtain ⟨γ, hγ, hγ_bij⟩ := exists_primitive_period_comparison K θ hS
  algebraize [(algebraMap _ ℂ_[p]).comp e]
  refine ⟨periodMapOf he K n γ, periodMapOf_natural he K n γ,
    fun Y g σ β hβ x ↦ periodMapOf_equivariant he K θ n hj γ hγ Y g σ β hβ x, fun Y _ _ ↦ ?_⟩
  -- For `Y` proper and charted each of the three factors is bijective: `periodMapEquiv Y` as a
  -- linear equivalence, `baseChangeMap` by flat base change, the pull-back by
  -- `finite_and_primitive_comparison`. The acyclicity hypothesis of the latter is almost descent,
  -- which applies since `p ∣ ξ` in `S`.
  obtain ⟨h_geo, -, h_prim⟩ :=
    finite_and_primitive_comparison Ω (isAcyclicOnPerfect_almostCoeff hS.pFlat_smul_eq_zero) Y
  have h_pts : HasFlatBaseChange (freeAb (testPoints Y)) := by
    apply (isAffinelyCovered_algPointsOf (ι := algFunctor) (fun c ↦ c.isTest.isComparableRing)
      Y).hasFlatBaseChange
  exact (hγ_bij h_geo h_pts finite_padic_cohomology (h_prim he) n).comp
    ((h_geo ..).comp (periodMapEquiv K n Y).bijective)

end New.Variety

/-! ## Hodge–Tate weights of values of the Hodge–Tate map -/

section HodgeTateVectors

open New IsScalarTower Variety freeAb H PairRestrictBijective
open scoped TensorProduct

/-- By the valuative criterion, passing from points over `c[1/p]` to points over `c` induces a
`k`-linear equivalence on degree-`n` cohomology for every proper `R`-scheme `Z'`. -/
private noncomputable def toGenericPointsEquiv {p n : ℕ} {R : CommRingCat} {E k : Type}
    [Field k] [Field E] [EmbeddedInQpBar p k] [Algebra R E] [Algebra E k] [Algebra R OC]
    (h_compat : ∀ r : R,
      algebraMap k ℂ_[p] (algebraMap E k (algebraMap R E r)) = algebraMap R OC r)
    (Z' : Over (Spec R)) [IsProper Z'.hom] :
    H (genericOver ⋙ restrictAlg E k ⋙ freeAb (algPointsOf E R Z')) genericCoeff n ≃ₗ[k]
      H (freeAb.obj (testPoints.obj Z')) genericCoeff n :=
  letI : Algebra R k := ((algebraMap E k).comp (algebraMap R E)).toAlgebra
  .ofBijective (mapₗ ..)
    (IsCohomEquiv.of_bijective (p := toGenericPoints k h_compat Z')
      (fun c ↦ c.bijective_generic_points) n)

/-- The valuative equivalence `toGenericPointsEquiv` is natural with respect to morphisms
`u : W ⟶ Y` of proper `R`-schemes. -/
private lemma toGenericPointsEquiv_natural {p n : ℕ} {R : CommRingCat} {E k : Type}
    [Field k] [Field E] [EmbeddedInQpBar p k] [Algebra R E] [Algebra E k] [Algebra R OC]
    (h_compat : ∀ r : R,
      algebraMap k ℂ_[p] (algebraMap E k (algebraMap R E r)) = algebraMap R OC r)
    {W Y : Over (Spec R)} [IsProper W.hom] [IsProper Y.hom] (u : W ⟶ Y)
    (ξ : H (genericOver ⋙ restrictAlg E k ⋙ freeAb (algPointsOf E R Y)) genericCoeff n) :
    H.map genericCoeff (freeAb.map (testPoints.map u)) n (toGenericPointsEquiv h_compat Y ξ) =
      toGenericPointsEquiv h_compat W
        (H.map genericCoeff
          (Functor.whiskerLeft genericOver
            (Functor.whiskerLeft (restrictAlg E k) (freeAb.map ((algPoints E R).map u)))) n ξ) := by
  let _ : Algebra R k := ((algebraMap E k).comp (algebraMap R E)).toAlgebra
  -- `τ Z'` is that map, typed with the source of `toGenericPointsEquiv`, so unification does not
  -- unfold the equivalence.
  let τ (Z' : Over (Spec R)) : freeAb.obj (testPoints.obj Z') ⟶
      genericOver ⋙ restrictAlg E k ⋙ freeAb (algPointsOf E R Z') := by
    apply freeAb.map (toGenericPoints k h_compat Z')
  refine (map_comp _ (τ Y) ξ).symm.trans (.trans ?_ (map_comp (τ W) _ ξ))
  -- the two composite maps of points agree
  exact congrArg (H.map genericCoeff · n ξ) hom_ext

/-- A `ℂ_[p]`-linear map into `H^n(testPoints Z', genericCoeff)` is semilinear along any section
`ε : PadicAlgCl p →+* k` of `algebraMap k (PadicAlgCl p)`. -/
private lemma map_smul_eq_section_smul {p n : ℕ} {R : CommRingCat} {k : Type} [Field k]
    [EmbeddedInQpBar p k] [Algebra R OC] {Z' : Over (Spec R)} {M : Type*} [AddCommGroup M]
    [Module ℂ_[p] M] [Module (PadicAlgCl p) M] [IsScalarTower (PadicAlgCl p) ℂ_[p] M]
    {ε : PadicAlgCl p →+* k}
    (hε_section : ∀ z : PadicAlgCl p, algebraMap k (PadicAlgCl p) (ε z) = z)
    (f : M →ₗ[ℂ_[p]] H (freeAb.obj (testPoints.obj Z')) genericCoeff n)
    (z : PadicAlgCl p) (y : M) : f (z • y) = ε z • f y := by
  -- `ε z` acts on the target through its image in `ℂ_[p]`, which is the image of `z`
  have h_scalar : algebraMap k ℂ_[p] (ε z) = algebraMap (PadicAlgCl p) ℂ_[p] z :=
    congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) (hε_section z)
  change f (z • y) = algebraMap k ℂ_[p] (ε z) • f y
  rw [h_scalar, ← f.map_smul, _root_.algebraMap_smul]

/-- For a period-ring isomorphism `θ` with `θ (a ⊗ 1 ⊗ w) = c.genericStructureMap a * ψ c w` where
`ψ` is invariant under test twists, `twistGenericCoeff g` acts as `g` on Frobenius-fixed elements
(`ActsAsOnFrobeniusFixed`). -/
private lemma actsAsOnFrobeniusFixed_twistGenericCoeff {p : ℕ} [ThePrime p]
    {θ : asModules (tilt ⋙ periodAlg OC) ⋙ tensorWith ℂ_[p] ℂ_[p] ≅ asModules genericAlg}
    {ψ : ∀ c : PadicTest, (wittFunctor (WittVector p OFlat)).obj (tilt.obj c) → c.GenericRing}
    (hθ : ∀ (c : PadicTest) (a : ℂ_[p]) (w : (wittFunctor (WittVector p OFlat)).obj (tilt.obj c)),
      θ.hom c (a ⊗ₜ AdicCompletion.of _ _ (1 ⊗ₜ w)) = c.genericStructureMap a * ψ c w)
    (hψ : ∀ (g : Gp p) (c : PadicTest) (w : (wittFunctor (WittVector p OFlat)).obj (tilt.obj c)),
      ψ ((PadicTest.twist g).obj c) w = ψ c w)
    (g : Gp p) :
    ActsAsOnFrobeniusFixed θ g (twistGenericCoeff g) (g • ·) := by
  intro c a w _
  -- `hθ` and `genericStructureMap_twist` match the twisted test only up to instances
  exact (congrArg (fun t ↦ (twistGenericCoeff g).app c ⟨t⟩)
    ((hθ ((PadicTest.twist g).obj c) a w).trans
      (by rw [c.genericStructureMap_twist, hψ g c w]; rfl))).trans
        (congrArg ULift.up (hθ c _ w).symm)

/-- Let `Y`, `W` be proper over `R`, with `Y` smooth of relative dimension `d` and charted over `Ω`.
Let `E` be a field between `R` and `Ω` that is mapped to `k ⊆ ℚ̄_p`, and `A` a subring of `Ω`
containing the image of `R`. Let `e : Ω → ℚ̄_p` be a `p`-adic place embedding for `A` over `E`
(`New.GaloisRep.PadicPlaceEmbedding`) agreeing with `E → k → ℚ̄_p` on `E`, and `ε` a section of
`k → ℚ̄_p`. Take any `h` and a Hodge class `x` of degree `q` of `Y` over `E` (in Ext^q from
`(S, M) ↦ ℤ[Y(S ⊕ M)]` to `(S, M) ↦ ⋀_S M`). Then there are a vector `v` of `ℂ_p ⊗ V^(q+h)(Y)` and
an `ε`-semilinear map `Θ` from `ℂ_p ⊗ V^(q+h)(W)` to cohomology on pairs with coefficients `S[1/p]`
(`PairH`) such that: (a) `v` has Hodge–Tate weight `h` for the decomposition group of `A` in
`Gal(Ω/E)`; (b) `hodgeTateMap h (u^* x) = Θ (u^* v)` for all `u : W ⟶ Y`, where `hodgeTateMap h`
pulls back along `B_{S,M} → T ⊕ M` and applies the `h`-th power of the contraction class. -/
lemma New.Variety.exists_hasHodgeTateWeight {p h : ℕ} {R : CommRingCat} {E k : Type} [Field k]
    [Field E] [EmbeddedInQpBar p k] [Algebra R Ω] [Algebra R E] [Algebra E k] [Algebra E Ω]
    [IsScalarTower R E Ω] {Y : Over (Spec R)} [IsCharted Y Ω] [IsProper Y.hom] {A : ClosurePlace}
    [I : GaloisRep.PadicPlaceEmbedding E A p] (hR : ∀ r : R, algebraMap R Ω r ∈ A)
    (he_compat : ∀ x : E, algebraMap k (PadicAlgCl p) (algebraMap E k x) = I.e (algebraMap E Ω x))
    (d : ℕ) [SmoothOfRelativeDimension d Y.hom] (ε : PadicAlgCl p →+* k)
    (hε_section : ∀ z : PadicAlgCl p, algebraMap k (PadicAlgCl p) (ε z) = z)
    {W : Over (Spec R)} [IsProper W.hom] {q : ℕ}
    (x : HodgeH (freeAb.obj ((algPoints E R).obj Y)) q) :
    ∃ v : ℂ_[p] ⊗[ℤ_[p]] (ellAdicCohom R Ω (q + h)).obj ⟨Y⟩,
      ∃ Θ : ℂ_[p] ⊗[ℤ_[p]] (ellAdicCohom R Ω (q + h)).obj ⟨W⟩ →ₛₗ[ε]
        PairH (restrictAlg E k ⋙ freeAb.obj (algPointsOf E R W)),
      -- (a) `v` has Hodge–Tate weight `h` under the decomposition group of `A`
      HasHodgeTateWeight (ellAdicCohom.galoisAction R Ω (decompGroup Gal(Ω/E) A) Y (q + h)) h v ∧
      -- (b) `Θ` sends the pull-back of `v` along any `u` to `hodgeTateMap h` of the pull-back of
      -- `x`
      ∀ u : W ⟶ Y, hodgeTateMap h (x.map (freeAb.map ((algPoints E R).map u))).baseChange =
        Θ ((((ellAdicCohom R Ω (q + h)).map u.op).hom.restrictScalars ℤ_[p]).baseChange ℂ_[p]
          v) := by
  -- `hodgeTateMap h x` comes from a class `ξ` on `p`-adic tests. The period map `J` and the passage
  -- `B` to integral points have the same target, and `J Y` is bijective; `v` is defined by
  -- `J Y v = B Y ξ`.
  obtain ⟨e, ⟨rfl, hj⟩, _⟩ := I
  -- `θ` identifies the period algebra of a test `c` with `c[1/p]`, through Fontaine's map.
  obtain ⟨θ, hθ⟩ := exists_periodAlg_iso_genericAlg
  -- As `R` maps into the place `A`, the embedding `e` carries it into `OC`.
  algebraize [theta.comp (algebraMap ℤ_[p] _), (algebraMap E k).comp (algebraMap R E),
    (.codRestrict (.comp (algebraMap ..) (e.comp _)) _ (by simpa) : R →+* OC)]
  have := IsScalarTower.of_algebraMap_eq (R := ℤ_[p]) (S := OC) (A := ℂ_[p]) fun z ↦
    ((OC.toPadicIntAlgHom _).commutes z).symm
  -- `J Z'` maps `ℂ_p ⊗ V^(q+h)(Z')` to `H^(q+h)` of the points of `Z'` in tests `c`, with
  -- coefficients `c[1/p]`; it is natural in `Z'`, Galois equivariant, and bijective for `Z'`
  -- proper and charted.
  obtain ⟨J, hJ⟩ :=
    exists_period_map (R := R) (fun _ ↦ rfl) _ θ (q + h) hj isPeriodRingPair_OC
  have h_compat (r : R) : algebraMap k ℂ_[p] (algebraMap R k r) = algebraMap R OC r := by
    have h_e : algebraMap k (PadicAlgCl p) (algebraMap E k (algebraMap R E r)) =
        e (algebraMap R Ω r) := by
      rw [he_compat, ← algebraMap_apply R E Ω r]
      -- `I.e` is `e`: the instance `I` was taken apart above
      rfl
    exact congrArg (algebraMap (PadicAlgCl p) ℂ_[p]) h_e
  -- By the valuative criterion, points over `c[1/p]` of a proper scheme extend uniquely to `c`.
  let B {n : ℕ} (Z' : Over (Spec R)) [IsProper Z'.hom] :=
    toGenericPointsEquiv (E := E) (n := n) h_compat Z'
  -- `Y` is smooth, so covered by étale charts.
  have h_den : PairRestrictBijective (restrictAlg E k ⋙ freeAb (algPointsOf E R Y)) := by
    apply (hasAtlas_algPointsOf d).isChartCovered.pairRestrictBijective
  obtain ⟨ξ, hξ⟩ : ∃ ξ : H (genericOver ⋙ restrictAlg E k ⋙ freeAb (algPointsOf E R Y))
      genericCoeff (q + h), hodgeTateMap h x.baseChange = restrictToPairs (n := q + h) ξ :=
    h_den.exists_hodgeTateMap_eq h _
  obtain ⟨v, hv⟩ := (hJ.bijective Y).surjective (B Y ξ)
  -- `Θ` is `J W` followed by the inverse of `B W` and by `restrictToPairs`.
  refine ⟨v, restrictToPairs ∘ₛₗ (B W).symm.comp ⟨_, map_smul_eq_section_smul hε_section (J W)⟩,
    fun g ↦ (hJ.bijective Y).injective ?_, fun u ↦ ?_⟩
  · -- `J` turns the action of `g` into the pull-back along the twist of tests by `toGp g`. That
    -- pull-back commutes with `B` and multiplies `ξ` by the `h`-th power of the cyclotomic
    -- character of `(toGp g)⁻¹` (`hodgeTateMap_galois_twist`, `restrictToPairs` being injective).
    have h_fix (z : E) : toGp g (algebraMap k _ (algebraMap E k z)) =
        algebraMap k _ (algebraMap E k z) := by simp [he_compat, hj]
    calc
      _ = (Comparison.of _ (twistGenericCoeff (toGp g))).pull
          (freeAbMap (toTwistPoints (fun _ ↦ rfl) hj g Y)) (q + h) (J Y v) :=
        hJ.equivariant Y g _ (twistGenericCoeff _)
          (actsAsOnFrobeniusFixed_twistGenericCoeff hθ (fun _ _ _ ↦ rfl) (toGp g)) v
      _ = B Y (ε (algebraMap _ _ (cyclotomicGp (toGp g)⁻¹).val) ^ h • ξ) := by
        -- `g` multiplies `ξ` by this scalar
        have h_weight := h_den.injective_restrictToPairs
          (hodgeTateMap_galois_twist h_fix hξ (hε_section _))
        rw [hv]
        refine (Comparison.map_pull_eq_pull_map (hom_ext fun c _ ↦ ?_) ..).symm.trans
          (congrArg (B Y) h_weight)
        -- The twist of points is compatible with passing to `c[1/p]`: functoriality of `Spec`.
        refine congrArg FreeAddCommGroup.of (congrArg ULift.up (Over.OverMorphism.ext ?_))
        exact
          (Spec.map_comp_assoc (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)) (𝟙 _)
            _).symm.trans
          (Spec.map_comp_assoc (𝟙 _) (CommRingCat.ofHom (algebraMap c.ProdRing c.GenericRing)) _)
      _ = J Y ((cyclotomicGp (toGp g) ^ (-h : ℤ)).val • v) := by
        simp [algebra_compatible_smul (PadicAlgCl p), map_smul_eq_section_smul hε_section, hv]
  · -- Naturality of `hodgeTateMap`, `restrictToPairs`, `J` and `B` in `u`.
    simp only [HodgeH.baseChange_map, hodgeTateMap_map, hξ, ← restrictToPairs_map, hJ.natural, hv,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, LinearMap.coe_toAddHom]
    -- It remains that `B` commutes with the pull-back along `u`.
    exact congrArg restrictToPairs ((B W).symm_apply_eq.mpr
      (toGenericPointsEquiv_natural h_compat u ξ)).symm

end HodgeTateVectors
