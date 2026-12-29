module

public import Aesop.BuiltinRules
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Lib.Cohomology.Etale.EllAdicCohomology
public import Lib.General.Geometry.EtaleCharts
import Lib.Cohomology.SmoothBaseChange
import Lib.General.Geometry.PointsOfProperSchemes

/-!
# The congruence relation and the trivial action of inertia on ℓ-adic cohomology

The Eichler–Shimura argument: a relation between Frobenius twists of points in characteristic p
gives a relation between pull-backs and Galois action on ℓ-adic cohomology.

* `New.Variety.ellAdicCohom.ellAdicPull_frobEnd`: the absolute Frobenius acts trivially on
  cohomology.
* `New.Variety.ellAdicCohom.congruence_relation`: the congruence relation
  `New.Variety.CongruenceRelation` on points gives ∑ mᵢ uᵢ^* g^(−eᵢ) = 0 on Vⁿ(Y), for a Frobenius
  element g.
* `New.Variety.ellAdicCohom.galoisAction_eq_one_of_inertia`: inertia acts trivially (the case q = 1
  of the relation).

The idea: extend classes from Ω to the valuation ring A, then restrict to the special fibre.
`New.Variety.ellAdicCohom` is X ↦ Vⁿ(X) = ℚ_ℓ ⊗ Hⁿ(X_Ω, ℤ_ℓ), with the action
`New.Variety.ellAdicCohom.galoisAction` of Γ; `New.Variety.ellAdicPull` is the pull-back along a map
of free abelian functors (`freeAb` sends a functor to its pointwise free abelian group);
`New.Variety.IsCharted` is the hypothesis on Y that stands in for smoothness: it gives smooth base
change, so that pull-back from A to Ω is bijective on the cohomology of Y.

Notions from other files:
* `New.IsFrob`: σ stabilises the valuation subring A and σx ≡ x^q modulo the maximal ideal for all x
  in A; for q = 1 this is membership in the inertia group.
* `New.Variety.mapOnTests`: For a map u: X → Y of set-valued functors on rings, its restriction to a
  map of functors on test rings.
* `New.Variety.ellAdicCoeff`: The coefficient `ℤ_ℓ`: a test ring `A` goes to the Witt vectors of the
  ring of locally constant functions `Spec A → 𝔽_ℓ`.

## Relation to the literature

Known result: Smooth proper reduction gives unramified ℓ-adic cohomology, and Frobenius relations
pass to it. Here the base is the valuation ring of a place. Source: Stacks project, Tags 0GKD (SGA4
XVI 2.2) and 03SN (SGA5 XV); Deligne, Formes modulaires et représentations ℓ-adiques, Sém. Bourbaki
355 (1969).
-/

@[expose] public section

namespace New.Variety.ellAdicCohom

open CategoryTheory AlgebraicGeometry CommRingCat ellAdicPull Comparison

variable {ℓ : ℕ} [ThePrime ℓ]
  {R : CommRingCat} [Algebra R Ω]
  {Γ : Type*} [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
  {A : ClosurePlace} (hR : ∀ r : R, algebraMap R Ω r ∈ A) (hℓ : IsUnit (ℓ : A))
  {W Y : Over (Spec R)} [IsCharted Y R] [IsProper Y.hom]
  {n p f : ℕ} [Fact p.Prime] (hp : A.valuation p < 1)
  {U : PointFunctor} (hU_char : ∀ B : CommRingCat, U B → (p : B) = 0) (j : ℕ)

/-- For a functor U on rings with points only in rings where p = 0, the endomorphism sending x
in U(B) to its image under b ↦ b^(p^j). -/
def frobEnd : U ⟶ U where
  app B := ↾fun x ↦ U.map (ofHom (frobPow (hU_char B x) j)) x
  naturality X Y f := by
    ext x
    change U.map (ofHom (frobPow (hU_char Y (U.map f x)) j)) (U.map f x) =
      U.map f (U.map (ofHom (frobPow (hU_char X x) j)) x)
    rw [← U.map_comp_apply, ← U.map_comp_apply]
    have h_hom : f ≫ ofHom (frobPow (hU_char Y (U.map f x)) j) =
        ofHom (frobPow (hU_char X x) j) ≫ f :=
      CommRingCat.hom_ext <| RingHom.ext fun b ↦ (map_pow f.hom b (p ^ j)).symm
    rw [h_hom]

/-- The absolute Frobenius acts trivially on ℓ-adic cohomology. Let p = 0 in every ring B in which
U has a point (`hU_char`). Then the endomorphism `New.Variety.ellAdicCohom.frobEnd` of U, which
moves a point x ∈ U(B) along the ring map b ↦ b^(p^j) of B, pulls back to the identity of
ℚ_ℓ ⊗ Hⁿ(U, ℤ_ℓ). -/
@[stacks 03SN "a special case"]
lemma ellAdicPull_frobEnd (hU_char : ∀ B : CommRingCat, U B → (p : B) = 0) (j : ℕ) :
    ellAdicPull n (freeAb.map (mapOnTests (frobEnd hU_char j))) = 1 := by
  ext x
  refine congrArg (1 ⊗ₜ ·) ?_
  -- Frobenius as an endomorphism `η` of the functor `(A, x) ↦ A` on the category of points of `U`
  let η : elementsProj (testIncl ⋙ U) ⟶ elementsProj (testIncl ⋙ U) :=
    { app A := ⟨ofHom (frobPow (hU_char _ A.val) j)⟩
      naturality _ _ _ := by
        ext
        exact (map_pow ..).symm }
  -- it acts trivially on the coefficients, since it fixes every prime ideal
  have h_coef : Functor.whiskerRight η (ellAdicCoeff (ℓ := ℓ)) ≫ 𝟙 _ = 𝟙 _ := by
    ext A ⟨⟨y⟩⟩
    -- the coefficients at `A` are functions on `Spec A`, moved along `comap` of `η`
    congrm ⟨WittVector.mk _ fun i ↦ ⟨_ ∘ ?_, _⟩⟩
    change PrimeSpectrum.comap (Hom.hom (testIncl.map (η.app A))) = fun q ↦ q
    ext q
    simp [η, q.isPrime.pow_mem_iff_mem, NeZero.pos]
  -- pulling back to the category of points along the tautological point is injective
  refine (hasUniversalPoints_elements.isBijective n).injective ?_
  -- `frobEnd` moves the tautological point as `η` does
  have h_square : 𝟙 (freeAb.obj (onePointFunctor (testIncl ⋙ U).Elements)) ≫
      freeAbMap tautologicalSection ≫ Functor.whiskerRight η (freeAb.obj (testIncl ⋙ U)) =
        freeAbMap tautologicalSection ≫ (restrict (elementsProj (testIncl ⋙ U))
          ellAdicCoeff).functor.whiskerLeft (freeAb.map (mapOnTests (frobEnd hU_char j))) :=
    rfl
  calc
    _ = (Comparison.restrict (elementsProj _) ellAdicCoeff).pull
      (freeAbMap tautologicalSection ≫ Functor.whiskerRight η _) n x :=
      (map_pull_eq_pull_map h_square n x).symm.trans (H.map_id _)
    -- `η` can be moved from the point to the coefficients, where it is trivial
    _ = pull ⟨_, Functor.whiskerRight η ellAdicCoeff ≫ 𝟙 _⟩ (freeAbMap tautologicalSection) n x :=
      (DFunLike.congr_fun (pull_whiskerRight η ..) x).symm
    _ = _ := congrArg (fun c ↦ pull ⟨_, c⟩ (freeAbMap tautologicalSection) n x) h_coef

/-- The `R`-algebra structure on `A` induced by `hR : ∀ r, algebraMap R Ω r ∈ A`. -/
private noncomputable abbrev valRingAlgebra (hR : ∀ r : R, algebraMap R Ω r ∈ A) : Algebra R A :=
  (RingHom.codRestrict _ A hR).toAlgebra

/-- The restriction of `g⁻¹ ^ k` to `A`, for a Frobenius `g` at `A`. -/
private noncomputable abbrev frobInvPow {g : Γ} (hg : IsFrob A (p ^ f) g) (k : ℕ) : A →+* A :=
  (MulSemiringAction.toRingHom ..).restrict A A fun a ↦
    (mem_decompGroup_iff.mp (pow_mem (inv_mem hg.left) k) a).mpr

/-- The special fibre of `W` over `A`: points of `W_A` whose base ring map kills the maximal ideal
`{a : A | A.valuation a < 1}` of `A`. -/
private noncomputable abbrev specialFibre [Algebra R A] (W : Over (Spec R)) :
    Subfunctor (geomPoints R A W) :=
  zeroPoints (fiberProd.snd (pointsToBase W.hom) (reprMap (ofHom (algebraMap R A))))
    {a : A | A.valuation a < 1}

/-- The restriction to test rings of the base-change map from `Ω`-points to `A`-points of `X`,
given an `R`-algebra structure on `A` compatible with `A.subtype : A →+* Ω`. -/
private noncomputable abbrev baseChangeFromValRing (A : ClosurePlace) [Algebra R A]
    (h_sub : ofHom (algebraMap R A) ≫ ofHom A.subtype = ofHom (algebraMap R Ω))
    (X : Over (Spec R)) :
    testIncl ⋙ geomPoints R Ω X ⟶ testIncl ⋙ geomPoints R A X :=
  mapOnTests (X := geomPoints R Ω X) (Y := geomPoints R A X)
    (baseChangeTransition (pointsToBase X.hom) (ofHom A.subtype) h_sub)

omit [IsCharted Y R] [IsProper Y.hom] [Fact p.Prime] in
/-- For a morphism `u : W ⟶ Y`, a Frobenius `g` for `p ^ f` at `A`, and `k : ℕ`, pulling back from
`Y_A` to `Y_Ω`, acting by `g⁻¹ ^ k`, and pulling back along `u` equals pulling back along the
Frobenius-twisted map `μ = (geomPoints R A).map u ≫ baseChangeTransition _ (ofHom (frobInvPow hg
k)) h_σ_alg` over `A` and then passing from `A` to `Ω`. -/
private lemma ellAdicCohom_map_galoisAction_ellAdicPull [Algebra R A]
    (h_sub : ofHom (algebraMap R A) ≫ ofHom A.subtype = ofHom (algebraMap R Ω))
    {g : Γ} (hg : IsFrob A (p ^ f) g) (u : W ⟶ Y) (k : ℕ)
    (h_σ_alg : ofHom (algebraMap R A) ≫ ofHom (frobInvPow hg k) = ofHom (algebraMap R A))
    {μ : geomPoints R A W ⟶ geomPoints R A Y}
    (hμ : μ = (geomPoints R A).map u ≫ baseChangeTransition _ (ofHom (frobInvPow hg k)) h_σ_alg) :
    ((ellAdicCohom R Ω n).map u.op).hom.comp
        ((galoisAction R Ω Γ Y n (g⁻¹ ^ k)).comp
          (ellAdicPull n (freeAb.map (baseChangeFromValRing A h_sub Y)))) =
      (ellAdicPull n (freeAb.map (baseChangeFromValRing A h_sub W))).comp
        (ellAdicPull n (freeAb.map (mapOnTests μ))) := by
  let g_aut := MulSemiringAction.toAlgAut Γ R Ω (g⁻¹ ^ k)
  let fm := mapOnTests ((geomPoints R Ω).map u)
  let tr := mapOnTests (X := geomPoints R Ω Y) (Y := geomPoints R Ω Y)
    (baseChangeTransition (pointsToBase Y.hom) (ofHom g_aut) (by ext r; exact g_aut.commutes r))
  have h_eq : (fm ≫ tr) ≫ baseChangeFromValRing A h_sub Y =
      baseChangeFromValRing A h_sub W ≫ mapOnTests μ := by
    subst hμ
    ext B p
    exact baseChangeOf.ext rfl fun _ ↦ rfl
  refine LinearMap.ext fun y ↦ ?_
  change ellAdicPull n (freeAb.map fm) (ellAdicPull n (freeAb.map tr)
      (ellAdicPull n (freeAb.map (baseChangeFromValRing A h_sub Y)) y)) =
    ellAdicPull n (freeAb.map (baseChangeFromValRing A h_sub W))
      (ellAdicPull n (freeAb.map (mapOnTests μ)) y)
  have h_free :
      (freeAb.map fm ≫ freeAb.map tr) ≫ freeAb.map (baseChangeFromValRing A h_sub Y) =
        freeAb.map (baseChangeFromValRing A h_sub W) ≫ freeAb.map (mapOnTests μ) := by
    rw [← freeAb.map_comp, ← freeAb.map_comp, h_eq, freeAb.map_comp]
  rw [comp, comp, h_free, ← comp]

omit [Algebra R Ω] [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω] in
/-- By proper base change, for `W` proper over `Spec R` and `ℓ` a unit in `A`, restriction of
`ℤ/ℓ`-cohomology from `W_A` to its special fibre `specialFibre W` is a cohomological
equivalence. -/
private lemma isCohomEquiv_specialFibre [Algebra R A] [IsProper W.hom] (hℓ : IsUnit (ℓ : A)) :
    IsCohomEquiv (locConstCoeff ⟨ZMod ℓ⟩)
      (freeAb.map (mapOnTests (specialFibre (A := A) W).ι)) := by
  have h_max : (IsLocalRing.maximalIdeal A : Set A) = {a : A | A.valuation a < 1} :=
    Set.ext A.valuation_lt_one_iff
  unfold specialFibre
  rw [← h_max]
  exact ((isProperOver_pointsToBase _).baseChange _).proper_base_change hℓ

omit [Algebra R Ω] [Group Γ] [MulSemiringAction Γ Ω] [SMulCommClass Γ R Ω]
  [IsCharted Y R] [IsProper Y.hom] in
/-- Pulling back a `ℤ`-linear combination of pull-backs along `μ i : W_A ⟶ Y_A` to the special
fibre `specialFibre W` agrees with pulling back along the `ℤ`-linear combination of the
Frobenius-twisted maps `F i = frobEnd h_char (d i) ≫ (specialFibre W).ι ≫ μ i`, since absolute
Frobenius acts trivially on `ℓ`-adic cohomology (`ellAdicPull_frobEnd`). -/
private lemma ellAdicPull_specialFibre_sum_eq [Algebra R A] {I : Type} [Fintype I]
    (m : I → ℤ) (d : I → ℕ)
    (h_char : ∀ B : CommRingCat, (specialFibre (A := A) W).toFunctor.obj B → (p : B) = 0)
    (μ : I → (geomPoints R A W ⟶ geomPoints R A Y))
    {F : I → ((specialFibre (A := A) W).toFunctor ⟶ geomPoints R A Y)}
    (hF : ∀ i, F i = frobEnd h_char (d i) ≫ (specialFibre (A := A) W).ι ≫ μ i) :
    (ellAdicPull (ℓ := ℓ) n (freeAb.map (mapOnTests (specialFibre (A := A) W).ι))).comp
        (∑ i : I, m i • ellAdicPull n (freeAb.map (mapOnTests (μ i)))) =
      ellAdicPull n (∑ i : I, m i • freeAb.map (mapOnTests (F i))) := by
  let U₀ : Subfunctor (geomPoints R A W) := specialFibre (A := A) W
  refine LinearMap.ext fun y ↦ ?_
  let pullU := ellAdicPull (ℓ := ℓ) n (freeAb.map (mapOnTests U₀.ι))
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [map_sum pullU, map_sum (ellAdicPull n), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul pullU, map_zsmul (ellAdicPull n), LinearMap.smul_apply]
  refine congrArg (m i • ·) ?_
  have hFi : freeAb.map (mapOnTests (F i)) =
      freeAb.map (mapOnTests (frobEnd h_char (d i))) ≫
        freeAb.map (mapOnTests U₀.ι) ≫ freeAb.map (mapOnTests (μ i)) := by
    rw [hF i]
    dsimp only [mapOnTests]
    rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp, freeAb.map_comp, freeAb.map_comp]
  rw [hFi, ← comp, ← comp, ellAdicPull_frobEnd, one_apply_eq_self]

omit [Fact p.Prime] in
/-- If `g` is a Frobenius for `p ^ f` at the valuation ring `A`, and `ω : A →+* k` kills the
maximal ideal of `A`, then `ω a = ω (frobInvPow hg m a) ^ p ^ (m * f)` for all `a : A`. -/
private lemma map_frobInvPow_pow {k : Type*} [CommRing k] {g : Γ} (hg : IsFrob A (p ^ f) g)
    (ω : A →+* k) (hω : ∀ x : A, A.valuation (x : Ω) < 1 → ω x = 0) (m : ℕ) (a : A) :
    ω a = ω (frobInvPow hg m a) ^ p ^ (m * f) := by
  have h_act : g ^ m • (frobInvPow hg m a : Ω) = (a : Ω) := by
    change g ^ m • (g⁻¹ ^ m • (a : Ω)) = (a : Ω)
    rw [← mul_smul, inv_pow, mul_inv_cancel, one_smul]
  have h_val : A.valuation ((a : Ω) - (frobInvPow hg m a : Ω) ^ (p ^ f) ^ m) < 1 := by
    have h' := (hg.pow m).right (frobInvPow hg m a) (A.valuation_le_one (frobInvPow hg m a))
    rwa [h_act] at h'
  have h_zero : ω (a - frobInvPow hg m a ^ (p ^ f) ^ m) = 0 := hω _ <| by
    change A.valuation ((a : Ω) - ((frobInvPow hg m a ^ (p ^ f) ^ m : A) : Ω)) < 1
    rw [Subring.coe_pow]
    exact h_val
  rw [map_sub, map_pow, sub_eq_zero, ← pow_mul'] at h_zero
  exact h_zero

omit [SMulCommClass Γ R Ω] [IsCharted Y R] in
/-- On the special fibre `U₀ = specialFibre W` over `A` (with the `R`-algebra structure
`valRingAlgebra hR`), suppose `g ∈ Γ` is a Frobenius for `p ^ f` at `A`, and the morphisms
`u i : W → Y`, exponents `e i`, and weights `m i` satisfy `CongruenceRelation` modulo the preimage
in `R` of `A.nonunits`. Writing `μ i` for `(geomPoints R A).map (u i)` followed by base change
along `frobInvPow hg (e i)` (sending `(x, ω)` to `(u i x, ω ∘ frobInvPow hg (e i))`), and given
`h_char` showing points of `U₀` have characteristic `p`, the locus where the Frobenius-twisted maps
`frobEnd h_char (e i * f) ≫ U₀.ι ≫ μ i` cancel with weights `m` is cohomologically dense for
`ℤ/ℓ`-coefficients. -/
private lemma isCohomDense_relationLocus {g : Γ}
    (hg : IsFrob A (p ^ f) g) {I : Type} [Fintype I] (u : I → (W ⟶ Y)) (e : I → ℕ) (m : I → ℤ)
    (h_cong : CongruenceRelation m (algebraMap R Ω ⁻¹' A.nonunits) p (fun i : I ↦ e i * f) u) :
    letI := valRingAlgebra hR
    ∀ (h_σ_alg : ∀ i : I,
        ofHom (algebraMap R A) ≫ ofHom (frobInvPow hg (e i)) = ofHom (algebraMap R A))
      (h_char : ∀ (B : CommRingCat), (specialFibre (A := A) W).toFunctor.obj B → (p : B) = 0),
    IsCohomDense (locConstCoeff ⟨ZMod ℓ⟩)
      (relationLocus m fun i ↦ mapOnTests
        (frobEnd h_char (e i * f) ≫ (specialFibre (A := A) W).ι ≫
          (geomPoints R A).map (u i) ≫
            baseChangeTransition _ (ofHom (frobInvPow hg (e i))) (h_σ_alg i))) := by
  let := valRingAlgebra hR
  intro h_σ_alg h_char
  let σ (i : I) : A →+* A := frobInvPow hg (e i)
  let s₀ : geomPoints R A W ⟶ reprBy (of A) :=
    fiberProd.snd (pointsToBase W.hom) (reprMap (ofHom (algebraMap R A)))
  let U₀ : Subfunctor (geomPoints R A W) := specialFibre (A := A) W
  let μ (i : I) : geomPoints R A W ⟶ geomPoints R A Y :=
    (geomPoints R A).map (u i) ≫ baseChangeTransition _ (ofHom (σ i)) (h_σ_alg i)
  let F (i : I) : U₀.toFunctor ⟶ geomPoints R A Y := frobEnd h_char (e i * f) ≫ U₀.ι ≫ μ i
  -- By properness of `Y`, it is enough to treat points `x` at which the `F i` coincide
  -- whenever they do at some geometric point `z` (`h_coinc`)
  refine ((isProperOver_pointsToBase _).baseChange _).isCohomDense_of_coincidences F
    fun {k} hk_field hk_closed z B x h_coinc ↦ ?_
  -- at `z = (w, ω)`, with `w` the `W`-component `z.val.val.fst`:
  -- `ω a = ω (σ i a) ^ p ^ (e i * f)`, as `g` is a Frobenius
  let ω : of A ⟶ of k := baseRingMap s₀ z.val
  have h_frob (i : I) (a : A) : ω a = ω (σ i a) ^ p ^ (e i * f) :=
    map_frobInvPow_pow hg ω.hom (fun x hx ↦ z.property x hx) (e i) a
  -- so `F i z = (Frob (u i w), ω)`, and these points cancel by the congruence relation
  have hk_char : CharP k p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (h_char _ z)
  have h_fst (i : I) : ((F i).app (of k) z).val.fst =
      ULift.up (Spec.map (ofHom (iterateFrobenius k p (e i * f))) ≫
        z.val.val.fst.down ≫ (u i).left) :=
    congrArg ULift.up (Category.assoc _ _ _)
  have h_cancel : Cancels m fun i ↦
      Spec.map (ofHom (iterateFrobenius k p (e i * f))) ≫ z.val.val.fst.down ≫ (u i).left :=
    h_cong k _ fun r hr ↦
      (congrArg (fun t ↦ t.down.hom r) z.val.property).trans (z.property _ hr)
  refine h_cancel.mono fun i i' hij ↦
    h_coinc i i' (baseChangeOf.ext ((h_fst i).trans ((congrArg ULift.up hij).trans (h_fst i').symm))
      fun a ↦ ?_)
  -- the ring map of `F i z` is `ω ∘ σ i` followed by the Frobenius of exponent `p ^ (e i * f)`
  change ω (σ i a) ^ p ^ (e i * f) = ω (σ i' a) ^ p ^ (e i' * f)
  rw [← h_frob i, ← h_frob i']

include hR hℓ hp

/-- The Eichler–Shimura relation. Let A ⊂ Ω (an algebraic closure of ℚ) be a valuation ring
containing the image of R (`hR`), with p in its maximal ideal (`hp`) and ℓ a unit (`hℓ`); let Γ act
on Ω by R-algebra automorphisms, and let g ∈ Γ be a Frobenius for p^f at A, i.e. g stabilises A and
acts as x ↦ x^(p^f) modulo its maximal ideal. Let W, Y be proper over R with Y charted over R
(`New.Variety.IsCharted`); if uᵢ : W → Y satisfy ∑ mᵢ [Frob_(p^(f eᵢ)) uᵢ(w)] = 0 (in the sense of
`Cancels`; Frob_q composes a k-point with Spec of the map x ↦ x^q of k) at the field points w of W
of characteristic p killing the preimage in R of A's maximal ideal
(`New.Variety.CongruenceRelation`), then ∑ mᵢ uᵢ^*(g^(−eᵢ) x) = 0 for every x in Vⁿ(Y) = ℚ_ℓ ⊗ Hⁿ(Y
×_R Ω, ℤ_ℓ), with Γ acting through Ω. -/
lemma congruence_relation [IsProper W.hom] {g : Γ} (hg : IsFrob A (p ^ f) g) {I : Type} [Fintype I]
    (u : I → (W ⟶ Y)) (e : I → ℕ) (m : I → ℤ)
    (h_cong : CongruenceRelation m (algebraMap R Ω ⁻¹' A.nonunits) p (fun i : I ↦ e i * f) u)
    (x : (ellAdicCohom R Ω n).obj (Opposite.op Y)) :
    ∑ i : I,
      m i • (ellAdicCohom R Ω n).map (u i).op (galoisAction R Ω Γ Y n (g⁻¹ ^ e i) x) = 0 := by
  -- Lift `x` to a class `y` over the valuation ring `A`, restrict to the special fibre `U₀`, where
  -- `g⁻¹ ^ e i` is undone by Frobenius, and use the relation at geometric points of `U₀`.
  let := valRingAlgebra hR
  -- smooth base change: pull-back from `A` to `Ω` is bijective on the cohomology of `Y`
  obtain ⟨y, rfl⟩ := (isTestCohomEquiv_baseChangeTransition hp hℓ
    Y).bijective_ellAdicPull.surjective x
  -- `σ i` is `g⁻¹ ^ e i` on `A`, and `μ i` sends `(x, ω)` to `(u i x, ω ∘ σ i)`
  let σ (i : I) : A →+* A := frobInvPow hg (e i)
  -- `σ i` fixes the image of `R`
  have h_σ_alg (i : I) : ofHom (algebraMap R A) ≫ ofHom (σ i) = ofHom (algebraMap R A) :=
    CommRingCat.hom_ext <| RingHom.ext fun r ↦ Subtype.ext <| smul_algebraMap _ r
  let μ (i : I) : geomPoints R A W ⟶ geomPoints R A Y :=
    (geomPoints R A).map (u i) ≫ baseChangeTransition _ (ofHom (σ i)) (h_σ_alg i)
  -- it suffices that the sum vanishes over `A`, before passing to `Ω`
  suffices h_sum : ∑ i, m i • ellAdicPull n (freeAb.map (mapOnTests (μ i))) y = 0 by
    let pullToA : _ →ₗ[ℚ_[ℓ]] ((ellAdicCohom R Ω n).obj (Opposite.op W)) :=
      ellAdicPull (ℓ := ℓ) n (freeAb.map (baseChangeFromValRing A rfl W))
    -- each term is the pull-back along `pullToA` of the matching term over `A`
    have h_term (i : I) :
        (ellAdicCohom R Ω n).map (u i).op (galoisAction R Ω Γ Y n (g⁻¹ ^ e i)
            (ellAdicPull n (freeAb.map (baseChangeFromValRing A rfl Y)) y)) =
          pullToA (ellAdicPull n (freeAb.map (mapOnTests (μ i))) y) :=
      DFunLike.congr_fun
        (ellAdicCohom_map_galoisAction_ellAdicPull rfl hg (u i) (e i) (h_σ_alg i) (μ := μ i) rfl)
        y
    exact (Finset.sum_congr rfl fun i _ ↦
      (congrArg (m i • ·) (h_term i)).trans (map_zsmul pullToA ..).symm).trans <|
      (map_sum pullToA ..).symm.trans <| (congrArg pullToA h_sum).trans (map_zero pullToA)
  -- the special fibre: the points that kill the maximal ideal of `A`; they have characteristic `p`
  let U₀ : Subfunctor (geomPoints R A W) := specialFibre (A := A) W
  have h_char (B : CommRingCat) (x : U₀.toFunctor.obj B) : (p : B) = 0 := by
    simpa using x.property p hp
  -- restriction to `U₀` is injective by proper base change
  refine (isCohomEquiv_specialFibre hℓ).bijective_ellAdicPull.injective ?_
  -- `F i` is `μ i` after the Frobenius of exponent `p ^ (e i * f)` on `U₀`, which acts trivially
  let F (i : I) : U₀.toFunctor ⟶ geomPoints R A Y := frobEnd h_char (e i * f) ≫ U₀.ι ≫ μ i
  trans ellAdicPull n (∑ i, m i • freeAb.map (mapOnTests (F i))) y
  · simpa only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply] using
      DFunLike.congr_fun
        (ellAdicPull_specialFibre_sum_eq m (fun i ↦ e i * f) h_char μ (F := F) (fun _ ↦ rfl)) y
  · -- the sum vanishes on the locus where the points `F i x` cancel; it is enough that this locus
    -- is dense
    have h_dense : IsCohomDense (locConstCoeff ⟨ZMod ℓ⟩)
        (relationLocus m fun i ↦ mapOnTests (F i)) :=
      isCohomDense_relationLocus hR hg u e m h_cong h_σ_alg h_char
    refine h_dense.isCohomEquiv.bijective_ellAdicPull.injective ((comp ..).trans ?_)
    simp [relationLocus_sum_eq_zero]

/-- Inertia acts trivially. Let Ω be an algebraic closure of ℚ and an R-algebra, A ⊂ Ω a valuation
ring that contains the image of R (`hR`), with a prime p in its maximal ideal (`hp`) and ℓ a unit
(`hℓ`). For Y proper over R and as in `New.Variety.IsCharted`, the inertia group of A acts
trivially on Vⁿ(Y). -/
lemma galoisAction_eq_one_of_inertia {g : Γ} (hg : g ∈ inertiaGroup Γ A) :
    galoisAction R Ω Γ Y n g = 1 := by
  ext x
  -- apply `congruence_relation` to `g⁻¹`, a Frobenius for `p ^ 0`: the relation on points reads
  -- `-[y] + [y] = 0`
  have h_cong : CongruenceRelation ![-1, 1] (algebraMap R Ω ⁻¹' A.nonunits) p
      (fun i : Fin 2 ↦ i * 0) ![𝟙 Y, 𝟙 Y] := by simp [CongruenceRelation, Cancels]
  have h := congruence_relation hR hℓ hp (f := 0) (inv_mem hg) ![𝟙 Y, 𝟙 Y] Fin.val ![-1, 1] h_cong x
  rw [Fin.sum_univ_two] at h
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, inv_inv, op_id, map_one, one_apply_eq_self, neg_smul, one_smul] at h
  rw [(ellAdicCohom R Ω n).map_id, ModuleCat.id_apply, ModuleCat.id_apply, neg_add_eq_zero] at h
  rw [one_apply_eq_self]
  exact h.symm

end New.Variety.ellAdicCohom
