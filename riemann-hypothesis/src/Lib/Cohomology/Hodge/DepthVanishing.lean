module

import TauCeti.RingTheory.Depth.Vanishing
import TauCeti.RingTheory.Localization.TensorBaseChange
import TauCeti.RingTheory.MvPolynomial.RegularSequence
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.TotallySplit
public import Lib.Cohomology.Hodge.Site
import Lib.Cohomology.Etale.DenseSubfunctors
import Lib.Cohomology.Etale.RelativeChains
import Lib.PadicComparison.Descent.AlmostDescent
import Lib.PadicComparison.Descent.TestCovers

/-!
# Vanishing of Hodge cohomology with supports below the depth, and Zariski descent

* `New.Variety.depth_vanishing`: the abstract induction on a regular sequence.
* `New.Variety.DepthVanishing.subsingleton_of_isWeaklyRegular`: for a pair `c = (A, M)`, the
  cohomology of `h_c` relative to the locus `New.Variety.someUnitLocus f` where some `f i` is a unit
  vanishes below the depth of the ideal `(f)`.
* `New.Variety.hodge_vanishing_along_diagonal`: on a chart with étale coordinates `x_1, …, x_{2d}`
  and the ideal of the `x_i - x_{d+i}` (the diagonal), it vanishes in degrees below `d`.
* `New.Variety.isCohomEquiv_someUnitLocus_of_span_eq_top`,
  `New.Variety.hasZariskiDescent_hodgeCoeff`: for the unit ideal it vanishes in all degrees, which
  gives Zariski descent for Hodge cohomology.

`New.Variety.H N F n` is `Ext^n(N, F)` in functors to abelian groups, `New.Variety.relFreeAb U` is
`ℤ[V] / ℤ[U]` for `U ⊆ V`, and `New.Variety.hodgeCoeff` is the coefficient functor `(A, M) ↦ ⋀_A M`.

Notions from other files:
* `New.Variety.HodgeTest`: a test for Hodge cohomology over k, namely a commutative k-algebra A and
  a finite index set ι, standing for the pair (A, M) with M = A^ι.
* `New.Variety.reprBy`: the functor h_A = Hom(A,−) represented by the object A.

## Relation to the literature

Known; see `Lib.Cohomology.Hodge.FixedPointFormula` for sources.
-/

@[expose] public section

open CategoryTheory Function TensorProduct Ideal RingTheory.Sequence MvPolynomial Functor RingHom
  IsLocalization.Away ConcreteCategory TrivSqZeroExt IsLocalizedModule LinearMap Localization Fin

namespace New.Variety

variable {A k ι : Type} [CommRing A] [CommRing k] {c : HodgeTest k} {n d : ℕ} [Fintype ι]

/-- For a pair `c = (A, M)` and a family `(f_i)` in `A`, the subfunctor of h_c of the morphisms
`y : c ⟶ X` whose ring map `A → X.baseAlg` sends some `f_i` to a unit. -/
def someUnitLocus (f : ι → c.baseAlg) : Subfunctor (reprBy c) where
  obj _ := {y | ∃ i : ι, IsUnit (y.down.1 (f i))}
  map a _ := Exists.imp fun _ ↦ IsUnit.map a.1.hom'

/-- Depth vanishing. Let `H n` assign to each `A`-module an `A`-module such that every element of
every `H n M` is killed by a power of each element of `I`, and such that an `M`-regular `r` is
regular on `H n M` once `H m (M / r M)` vanishes for all `m < n`. If `I` contains a weakly
`M`-regular sequence `l` longer than `n`, then `H n M = 0`. -/
lemma depth_vanishing (H : ℕ → ModuleCat A → ModuleCat A) {I : Ideal A} {l : List A}
    (h_torsion : ∀ (n : ℕ) (M : ModuleCat A) (x : H n M), I ≤ (torsionOf A (H n M) x).radical)
    (h_regular : ∀ (n : ℕ) (M : ModuleCat A) (r : A), IsSMulRegular M r →
      (∀ m < n, Subsingleton (H m (ModuleCat.of A (QuotSMulTop r M)))) → IsSMulRegular (H n M) r)
    (h_le : ofList l ≤ I) (hn : n < l.length) (M : ModuleCat A) (h_weak : IsWeaklyRegular M l) :
    Subsingleton (H n M) :=
  I.subsingleton_of_isWeaklyRegular H (fun _ hr n M x ↦ h_torsion n M x hr)
    (fun r _ n M ↦ h_regular n M r) (fun _ hr ↦ h_le (Ideal.subset_span hr)) h_weak hn

/-- The flat algebras over a commutative ring `R`, as a property of commutative `R`-algebras. -/
private abbrev flatAlgebras (R : Type) [CommRing R] : ObjectProperty (CommAlg R) :=
  fun B ↦ Module.Flat R B

/-- For a flat `R`-algebra `B` and `b ∈ B`, the maps from `B` to flat `R`-algebras that send `b`
to a unit. -/
private def flatUnitLocus {R : Type} [CommRing R] (B : (flatAlgebras R).FullSubcategory)
    (b : B.obj) : Subfunctor (reprBy B) where
  obj _ := {x | IsUnit (x.down.hom b)}
  map a _ := .map a.hom.hom

/-- The localization `B[1/b]` of a flat `R`-algebra `B`, again a flat `R`-algebra. -/
private abbrev flatAway {R : Type} [CommRing R] (B : (flatAlgebras R).FullSubcategory) (b : B.obj) :
    (flatAlgebras R).FullSubcategory :=
  ⟨.of _ (Away b), B.property.trans ..⟩

/-- The localization map `B → B[1/b]`, as a member of `flatUnitLocus B b`. -/
private abbrev flatToAway {R : Type} [CommRing R] (B : (flatAlgebras R).FullSubcategory) (b : B.1) :
    (flatUnitLocus B b).toFunctor.obj (flatAway B b) :=
  ⟨⟨⟨B.obj.toAway b⟩⟩, algebraMap_isUnit b⟩

/-- `B[1/b]` represents the maps from a flat `R`-algebra `B` that send `b` to a unit: for every
flat `D`, composing with `B → B[1/b]` maps `Hom(B[1/b], D)` bijectively onto them. -/
private lemma bijective_pointMap_flatToAway {R : Type} [CommRing R]
    (B : (flatAlgebras R).FullSubcategory) (b : B.obj) (D : (flatAlgebras R).FullSubcategory) :
    Bijective ((pointMap (flatToAway B b)).app D) := by
  refine pointMap_bijective_of_existsUnique _ _ (fun D' y hy ↦ ?_) D
  -- the lift of `y` to `B[1/b]`, unique by the universal property of the localization
  refine ⟨⟨ofHom (liftAlgHom _ hy)⟩, by ext; exact lift_eq b hy _, ?_⟩
  rintro χ rfl
  ext
  simp [Algebra.algHom]

/-- For a pair `c`, consider the comma category of pairs `(S, s)` of a type `S` and a map
`s : S → (c ⟶ d)` to the points of h_c at some `d`. This is the subfunctor of `(S, s) ↦ S` of the
`t ∈ S` whose ring map `s t` sends `g` to a unit. -/
private def commaUnitLocus (g : c.baseAlg) :
    Subfunctor (Comma.fst (𝟭 Type) (coyoneda.obj ⟨c⟩) ⋙ uliftFunctor) where
  obj X := {t | IsUnit ((X.hom t.down).1 g)}
  map a _ h := congr(IsUnit (($a.w _).1 g)).mpr (h.map a.right.1.hom')

/-- Let `Q` be a closed class (it holds for zero functors and has two-out-of-three along short
exact sequences whose first term lies in `Q`) of functors on the comma category of pairs `(S, s)`,
and let `Q` contain `ℤ[commaUnitLocus g]` for every `g`. Then `Q` contains `relFreeAb` of the
union of the loci `commaUnitLocus (f i)`. -/
private lemma IsClosedClass.relFreeAb_iSup_commaUnitLocus {f : ι → c.baseAlg}
    (Q : (Comma (𝟭 Type) (coyoneda.obj ⟨c⟩) ⥤ Ab.{1}) → Prop) (hQ : IsClosedClass Q)
    (h_freeAb : ∀ g : c.baseAlg, Q (freeAb.obj (commaUnitLocus g).toFunctor)) :
    Q (relFreeAb (iSup (commaUnitLocus ∘ f))) := by
  have h_union : Q (freeAb.obj (iSup (commaUnitLocus ∘ f)).toFunctor) :=
    hQ.freeAb_iSup (.range commaUnitLocus) (Set.forall_mem_range.2 h_freeAb)
      (by
        rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩
        exact ⟨g * g', by aesop (add simp commaUnitLocus)⟩)
      (by simp)
  have h_ambient : Q (freeAb.obj (Comma.fst (𝟭 Type) (coyoneda.obj ⟨c⟩) ⋙ uliftFunctor)) :=
    hQ.freeAb_of_bijective (commaUnitLocus 1).ι
      (fun _ ↦ (Equiv.subtypeUnivEquiv (by simp [commaUnitLocus])).bijective) (h_freeAb 1)
  exact (hQ.2 _ (relFreeAb.shortExact _).2 h_union).mp h_ambient

/-- Given a functor `φ : C ⥤ HodgeTest k`, an object `x : C`, and a morphism `s : c ⟶ φ.obj x`,
the functor into the comma category sending `B` to the family `(x ⟶ B) → (c ⟶ φ B)` induced by
`s`. -/
private abbrev commaFrom {C : Type 1} [Category.{0} C] (φ : C ⥤ HodgeTest k) (x : C)
    (s : c ⟶ φ.obj x) : C ⥤ Comma (𝟭 Type) (coyoneda.obj ⟨c⟩) where
  obj B := ⟨x ⟶ B, φ.obj B, ↾fun t ↦ s ≫ φ.map t⟩
  map a := .mk (↾fun t ↦ t ≫ a) (φ.map a)

/-- The comparison along `B ↦ (B, B ^ c.Index)` from flat `c.baseAlg`-algebras to `HodgeTest k`,
reading `⋀ (B ^ c.Index)` in its standard basis as a product of copies of `c.baseAlg ⊗ B`. -/
private noncomputable abbrev exteriorComparison :
    Comparison (hodgeCoeff (k := k))
      (piAbFunctor fun _ : Finset c.Index ↦
        moduleCoeff (asModules (flatAlgebras c.baseAlg).ι ⋙
          tensorWith c.baseAlg (ModuleCat.of c.baseAlg c.baseAlg))) :=
  ⟨(flatAlgebras c.baseAlg).ι ⋙ restrictAlg k _ ⋙ HodgeTest.withIndex c.Index,
    fun B ↦ (AddEquiv.ulift.trans
      ((Pi.basisFun B.obj c.Index).ExteriorAlgebra.equivFun.toAddEquiv.trans
        (.piCongrRight fun _ ↦ (TensorProduct.lid c.baseAlg _).symm.toAddEquiv.trans
          (.symm .ulift)))).toAddCommGrpIso.hom,
    fun _ _ a ↦ by
      ext
      congrm (⟨1 ⊗ₜ $(HodgeTest.repr_withIndex_map a.hom _ ·)⟩)⟩

/-- The comma-category lift on flat `c.baseAlg`-algebras induced by the comparison functor of
`exteriorComparison` and the canonical pair `(c.baseAlg, c.baseAlg ^ c.Index)`. -/
private noncomputable abbrev flatCommaLift :
    (flatAlgebras c.baseAlg).FullSubcategory ⥤ Comma (𝟭 Type) (coyoneda.obj ⟨c⟩) :=
  commaFrom (exteriorComparison (c := c)).functor
    ⟨.of _ c.baseAlg, .self⟩ ⟨ofHom { toRingHom := .id _, commutes' := by tauto }, .id⟩

/-- The natural transformation comparing `flatCommaLift` with the tautological comma lift on
`HodgeTest k` along `exteriorComparison`. -/
private noncomputable abbrev flatCommaComparisonMap :
    flatCommaLift (c := c) ⟶
      (exteriorComparison (c := c)).functor ⋙ commaFrom (𝟭 (HodgeTest k)) c (𝟙 c) :=
  .mk fun B ↦ .mk ((flatCommaLift (c := c)).obj B).hom (𝟙 _)

/-- On flat `A`-algebras (`A = c.baseAlg`), for the coefficients `B ↦ A[1/a] ⊗ N ⊗ B`, the locus
where `a` is a unit is cohomologically dense: the coefficients do not change from `B` to `B[1/a]`,
which represents the locus over `B`. -/
private lemma isCohomDense_commaUnitLocus_flatCommaLift (N : ModuleCat c.baseAlg) (a : c.baseAlg) :
    IsCohomDense
      (moduleCoeff ((asModules (flatAlgebras c.baseAlg).ι ⋙ tensorWith c.baseAlg N) ⋙
        tensorWith c.baseAlg (Away a)))
      ((commaUnitLocus a).whisker (flatCommaLift (c := c))) := by
  rintro B ⟨⟨y⟩⟩
  -- the only point of `h_A` at `B` is the structure map `A → B`
  obtain rfl : y = structureMap := by ext
  exact (Comparison.isBijective_of_repr _ (bijective_pointMap_flatToAway B _)
    (ULift.map_bijective.2
      (TauCeti.IsLocalization.Away.bijective_lTensor_lTensor_toAlgHom (B := B.obj) N a))).eqv

/-- Depth vanishing on the site of flat `A`-algebras (`A = c.baseAlg`). If `f` is a finite family in
`A` and `l` is a weakly `A`-regular sequence in the ideal generated by the `f i`, then the relative
cohomology of `flatCommaLift` along the union of the loci `commaUnitLocus (f i)`, with
coefficients `B ↦ A ⊗ B`, vanishes in every degree `n < l.length`. -/
private lemma subsingleton_flatRelCohom_of_isWeaklyRegular {f : ι → c.baseAlg}
    (l : List c.baseAlg) (hl_le : ofList l ≤ span (Set.range f)) (hn : n < l.length)
    (h_reg : IsWeaklyRegular c.baseAlg l) :
    Subsingleton (H (flatCommaLift (c := c) ⋙ relFreeAb (iSup (commaUnitLocus ∘ f)))
      (moduleCoeff (asModules (flatAlgebras c.baseAlg).ι ⋙
        tensorWith c.baseAlg (ModuleCat.of c.baseAlg c.baseAlg))) n) := by
  let P : ObjectProperty (CommAlg c.baseAlg) := flatAlgebras c.baseAlg
  let V : Subfunctor (Comma.fst (𝟭 Type) (coyoneda.obj ⟨c⟩) ⋙ uliftFunctor) :=
    iSup (commaUnitLocus ∘ f)
  -- `HN n N`: cohomology of `(h_A, V)` on flat algebras with coefficients `B ↦ N ⊗ B`.
  let HN (n : ℕ) (N : ModuleCat c.baseAlg) : ModuleCat c.baseAlg := ModuleCat.of c.baseAlg
    (H (flatCommaLift (c := c) ⋙ relFreeAb V)
      (moduleCoeff (asModules P.ι ⋙ tensorWith c.baseAlg N)) n)
  have hasFlatBaseChange_V : HasFlatBaseChange (flatCommaLift (c := c) ⋙ relFreeAb V) :=
    -- it holds on each `ℤ[commaUnitLocus g]`, which is representable, and passes to `relFreeAb V`
    -- (`(… :)`: the term is elaborated from its arguments, then compared with the predicate)
    IsClosedClass.relFreeAb_iSup_commaUnitLocus (f := f) _
      (HasFlatBaseChange.isClosedClass.comap (restrictAlong (flatCommaLift (c := c)))) fun g ↦
      (HasFlatBaseChange.isClosedClass.freeAb_of_bijective _
        (bijective_pointMap_flatToAway ⟨.of .., .self⟩ g) (hasFlatBaseChange_freeAb_reprBy _) :)
  -- `HN n N` localized at `f i` is zero, by flat base change: a power of `f i` kills each class.
  have le_radical_torsionOf (n : ℕ) (N : ModuleCat c.baseAlg) (x : HN n N) :
      span (.range f) ≤ (torsionOf c.baseAlg (HN n N) x).radical := by
    refine span_le.2 (Set.range_subset_iff.2 fun i ↦ ?_)
    -- a power of `f i` kills `x` once `1 ⊗ x` vanishes in `A[1/f i] ⊗ HN n N`
    have h_ker : x ∈ ker (TensorProduct.mk c.baseAlg (Away (f i)) (HN n N) 1) := by
      have V_dense : IsCohomDense _ (V.whisker (flatCommaLift (c := c))) :=
        (isCohomDense_commaUnitLocus_flatCommaLift N (f i)).mono
          fun _ ↦ le_iSup (commaUnitLocus ∘ f) i _
      -- the flat base change map out of `A[1/f i] ⊗ HN n N` is injective, and its target group
      -- vanishes
      exact (hasFlatBaseChange_V _ c.baseAlg ..).injective
        (((relFreeAb.isCohomEquiv_iff_subsingleton_rel _).1 V_dense.isCohomEquiv n).elim ..)
    exact exists_exists_eq_and.1 ((mem_ker_iff (.powers (f i))).1 h_ker)
  -- The long exact sequence of `0 → N → N → N / r → 0`, which stays exact over flat `B`.
  have isSMulRegular_HN (n : ℕ) (N : ModuleCat c.baseAlg) (r : c.baseAlg) (hr : IsSMulRegular N r)
      (ih : ∀ m < n, Subsingleton (HN m (.of _ (QuotSMulTop r N)))) : IsSMulRegular (HN n N) r :=
    -- `(… :)`: the term is elaborated from its arguments, then compared with `r • ·`
    fun y z ↦ (eq_of_tensorPush_eq (exact_lsmul_mkQ_smul_top N r) Quot.exists_rep
      (fun B ↦ B.property.rTensor_preserves_injective_linearMap _ hr) ih :)
  exact depth_vanishing HN le_radical_torsionOf isSMulRegular_HN hl_le hn _ h_reg

/-- For a finite family `f` in `c.baseAlg`, the comparison `exteriorComparison` along
`B ↦ (B, B ^ c.Index)` induces a bijection on the relative cohomology along the union of the loci
`commaUnitLocus (f i)`. -/
private lemma isBijective_exteriorComparison_relFreeAb {f : ι → c.baseAlg} :
    (exteriorComparison (c := c)).IsBijective
      (N := commaFrom (𝟭 (HodgeTest k)) c (𝟙 c) ⋙ relFreeAb (iSup (commaUnitLocus ∘ f)))
      (N' := flatCommaLift (c := c) ⋙ relFreeAb (iSup (commaUnitLocus ∘ f)))
      (whiskerRight (flatCommaComparisonMap (c := c)) _) :=
  -- The comparison is bijective on each `commaUnitLocus g`: both sites represent it by inverting
  -- `g`, and there the coefficient map of `exteriorComparison` is an isomorphism.
  IsClosedClass.relFreeAb_iSup_commaUnitLocus (f := f) _
    ((exteriorComparison (c := c)).isClosedClass (flatCommaComparisonMap (c := c))) fun g ↦
    -- replace the locus of `g` by the object that represents it, on pairs and on flat algebras
    (((exteriorComparison (c := c)).isBijective_congr
        (pointMap_comp _
          (whiskerRight (flatCommaComparisonMap (c := c)) (commaUnitLocus g).toFunctor))
        (.of_bijective
          (pointMap_bijective_of_existsUnique
            ((commaUnitLocus g).whisker (commaFrom (𝟭 (HodgeTest k)) c (𝟙 c))) _
            (HodgeTest.existsUnique_lift_away _ g isLocalization.toIsLocalizationMap)))
        (.of_bijective (bijective_pointMap_flatToAway ⟨.of .., .self⟩ g))).2
      -- for representable functors only the coefficients at the representing objects count
      ((exteriorComparison (c := c)).isBijective_of_repr (u := pointMap ⟨𝟙 _⟩) ⟨𝟙 _⟩
        (pointMap_id_bijective_of_fullyFaithful (𝟭 _) _)
        (.comp (AddEquiv.bijective _) (bijective_of_isIso (hodgeCoeff.map (_ ≫ _))))) :)

/-- Depth vanishing for Hodge coefficients. Let `c = (A, M)` be a pair, `f` a finite family in `A`
and `l` a weakly `A`-regular sequence in the ideal generated by the `f i`. Then the cohomology of
h_c with coefficients `⋀ M`, relative to the locus where some `f i` is a unit, vanishes in every
degree `n` less than the length of `l`. -/
lemma DepthVanishing.subsingleton_of_isWeaklyRegular {f : ι → c.baseAlg} (l : List c.baseAlg)
    (hl_le : ofList l ≤ span (Set.range f)) (hn : n < l.length)
    (h_reg : IsWeaklyRegular c.baseAlg l) :
    Subsingleton (H (relFreeAb (someUnitLocus f)) hodgeCoeff n) := by
  -- Compare with the flat `A`-algebras `B`, `A = c.baseAlg`, along `B ↦ (B, B ^ c.Index)`: the
  -- group is a product of copies of local cohomology of `A` along `(f)`, which vanishes below the
  -- depth.
  have HN_subsingleton := subsingleton_flatRelCohom_of_isWeaklyRegular (f := f) l hl_le hn h_reg
  have V_eq : (iSup (commaUnitLocus ∘ f)).whisker (commaFrom (𝟭 (HodgeTest k)) c (𝟙 c)) =
      someUnitLocus f := by
    ext
    simp [Subfunctor.whisker]
    rfl
  rw [← V_eq]
  -- the group embeds into a product of copies of the flat-algebra cohomology group, which vanishes
  refine ⟨fun x y ↦ ?_⟩
  apply (H.pi_bijective ..).injective.comp
    (isBijective_exteriorComparison_relFreeAb (f := f) n).injective
  exact funext fun i ↦ HN_subsingleton.elim ..

/-- Let `c = (A, M)` be a pair and `f` a finite family that generates the unit ideal of `A`. Then
the inclusion into h_c of the locus where some `f i` is a unit induces bijections on the
cohomology with coefficients `⋀ M`, in every degree. -/
lemma isCohomEquiv_someUnitLocus_of_span_eq_top {f : ι → c.baseAlg}
    (h_span : span (Set.range f) = ⊤) :
    IsCohomEquiv hodgeCoeff (freeAb.map (someUnitLocus f).ι) := by
  -- The unit ideal holds the weakly regular sequence `1, …, 1` of any length.
  refine (relFreeAb.isCohomEquiv_iff_subsingleton_rel _).2 fun n ↦ ?_
  exact DepthVanishing.subsingleton_of_isWeaklyRegular (List.replicate (n + 1) 1) (by aesop)
    (by simp) ⟨by simp⟩

/-- The first `d` variables of a polynomial ring in `d + e` variables form a weakly regular
sequence. -/
lemma isWeaklyRegular_X_castAdd (e : ℕ) :
    IsWeaklyRegular (MvPolynomial (Fin (d + e)) k)
      (List.ofFn (X (R := k) ∘ castAdd (n := d) e)) := by
  rw [← List.map_ofFn]
  exact isWeaklyRegular_map_X _ (List.nodup_ofFn.2 (castAdd_injective d e))

/-- Let `c = (A, M)` be a pair over `k` and `x_1, …, x_{2d}` étale coordinates on `A`, that is,
the `k`-algebra map `polyEval x : k[X_1, …, X_{2d}] → A` sending `X_i` to `x_i` is étale. Then
the cohomology of h_c with coefficients `⋀ M` and supports in the common zeros of the
`x_i − x_{d+i}` vanishes in degrees below `d`. -/
lemma hodge_vanishing_along_diagonal {x : Fin (d + d) → c.baseAlg} (hx_etale : (polyEval x).Etale)
    (hn : n < d) :
    Subsingleton (H (relFreeAb (someUnitLocus (x ∘ castAdd d - x ∘ natAdd d))) hodgeCoeff n) := by
  -- By `DepthVanishing.subsingleton_of_isWeaklyRegular` it suffices that the `x i - x (d + i)` form
  -- a weakly regular sequence in `c.baseAlg`.
  -- It is the image of the first `d` variables under a flat map: a linear change of variables
  -- `σ` followed by the étale map `polyEval x`.
  let σ : MvPolynomial (Fin (d + d)) k →ₐ[k] MvPolynomial (Fin (d + d)) k :=
    aeval (append (X ∘ castAdd d - X ∘ natAdd d) (-X ∘ natAdd d))
  -- on the variables `σ` is the involution `(u, v) ↦ (u - v, -v)` of the two halves
  have hσ_X (i : Fin (d + d)) : σ (σ (X i)) = X i := by
    -- without `-natAdd_eq_addNat` the lemma `append_right` would not apply
    induction i using Fin.addCases <;> simp [σ, -natAdd_eq_addNat]
  have hσ : Involutive σ := AlgHom.congr_fun (algHom_ext hσ_X : σ.comp σ = AlgHom.id k _)
  let algebra_σ : Algebra (MvPolynomial (Fin (d + d)) k) c.baseAlg :=
    ((polyEval x).comp σ.toRingHom).toAlgebra
  have h_flat : Module.Flat (MvPolynomial (Fin (d + d)) k) c.baseAlg :=
    Flat.comp (.of_bijective hσ.bijective) (Etale.iff_flat_and_formallyUnramified.1 hx_etale).1
  refine DepthVanishing.subsingleton_of_isWeaklyRegular _ ?_ (by simpa)
    (isWeaklyRegular_X_castAdd (k := k) d).of_flat
  simp [ofList, Set.range, algebraMap_toAlgebra, σ]

/-- Zariski descent for Hodge cohomology (`New.Variety.HasZariskiDescent`), with the pair `(A, M)`
seen through its square-zero extension `A ⊕ M`: a subfunctor that is locally everything for these
rings is dense for the coefficients `(A, M) ↦ ⋀_A M`. -/
lemma hasZariskiDescent_hodgeCoeff :
    HasZariskiDescent (HodgeTest.sqZeroExt (k := k) ⋙ forget₂ (CommAlg k) CommRingCat)
      hodgeCoeff := by
  intro Y U hU X y
  -- No maximal ideal holds all the elements whose inversion puts `y` into `U`, so finitely many
  -- of them generate the unit ideal of the square-zero extension.
  let G : Set (HodgeTest.sqZeroExt.obj X) :=
    {f | ∀ X' (g : X ⟶ X'), IsUnit (HodgeTest.sqZeroExt.map g f) → Y.map g y ∈ U.obj X'}
  have h_span : span G = ⊤ := by
    by_contra h_ne
    obtain ⟨m, hm, h_le⟩ := ne_top_iff_exists_maximal.1 h_ne
    obtain ⟨f, hf_notMem, hf_mem⟩ := hU X y m hm
    exact hf_notMem (h_le (subset_span hf_mem))
  obtain ⟨s, hs_sub, hs_span⟩ := (span_eq_top_iff_finite _).1 h_span
  -- Their first components `X.baseProj i` define a dense subfunctor `someUnitLocus` inside the
  -- preimage of `U`.
  have h_dense : IsCohomDense hodgeCoeff (someUnitLocus fun i : s ↦ X.baseProj i) := by
    refine fun _ g ↦ isCohomEquiv_someUnitLocus_of_span_eq_top ?_
    rw [← map_top (X.baseProj ≫ g.down.1).hom'.toRingHom, ← hs_span, Ideal.map_span,
      Set.image_eq_range]
    rfl
  exact (h_dense.mono fun X' g ⟨i, h_unit⟩ ↦
    hs_sub i.prop _ _ (isUnit_iff_isUnit_fst.2 h_unit)).isCohomEquiv

end New.Variety
