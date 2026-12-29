module

public import Aesop.BuiltinRules
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.Algebra.Category.Ring.PlaceSpace
import TauCeti.Algebra.Category.Ring.PlaceSpace.LocalPoint
import TauCeti.RingTheory.Valuation.Composite.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
public import Lib.Cohomology.Etale.FilteredLimits

/-!
# The space of places of residue fields and its properness over the base

Spaces are functors from rings to sets (`New.Variety.PointFunctor`). For `s : Z ⟶ reprBy D` and a
point `x ∈ Z(C)`, the ring map under `x` is `baseRingMap s x : D ⟶ C`. The space of places is a form
of the Riemann–Zariski space. It is used to cover a proper functor `Z` over `D`.

A place of a `D`-algebra `P` is a prime `q` of `P` together with a valuation ring of `κ(q)` over
`D` (`TauCeti.ResiduePlace`). For `α : D ⟶ P`, the ring `T = prodValuationRing α` is the product of
these valuation rings. Each `t ∈ P` is a ratio `a t / b t` in it, with `a = numerator` and
`b = denominator`. The space of places `W` of a valuative lift `z`, with `z.point ∈ Z(T)`, is built
from Tau Ceti's `TauCeti.ResiduePlace.placeSpace`, `TauCeti.ValuationSubring.fractionGraph`, and
`TauCeti.ResiduePlace.exists_isLocalHom_eq_projHom_comp`.

* `New.Variety.IsProperOver`: properness, as a closed diagonal and a valuative criterion.
* `New.Variety.ResiduePlace.placeSpace`: the space of places `W`.
* `New.Variety.ResiduePlace.exists_isLocalHom_eq_projHom_comp`: a point of `W` in a local ring comes
  from one place.
* `New.Variety.ResiduePlace.isProperOver_placeSpace`: the space of places is proper over `D`.

Notions from other files:
* `New.Variety.reprBy D`: the functor `Hom(D, −)` represented by `D`.

## Relation to the literature

Known; see `Lib.Cohomology.ProperBaseChange.Theorem` for sources.
-/

@[expose] public section

noncomputable section

open Pi CategoryTheory CommRingCat IsLocalRing RingHom Ideal ResidueField Set algebraMap

namespace New.Variety

variable {Z : CommRingCat ⥤ Type 1} {D P C C' : CommRingCat} (α : D ⟶ P) {s : Z ⟶ reprBy D}
  {F : Type} [Field.{0} F]

/-! ### Proper functors -/

/-- The functor `Z` on rings, with structure map `s : Z ⟶ reprBy D`, is proper over `D`: its
diagonal is closed, and it satisfies a valuative criterion with one ring `T` and one point
`a ∈ Z(T)` serving all valuation rings of algebraically closed fields (which includes
quasi-compactness). -/
structure IsProperOver (s : Z ⟶ reprBy D) where
  /-- The diagonal is closed: for points `x`, `y` over `C`, some ideal `I` of `C` is killed exactly
  by the maps `C ⟶ C'` that make `x` and `y` equal. -/
  diagonal_closed (C : CommRingCat) (x y : Z.obj C) :
    ∃ I : Ideal C, ∀ (C' : CommRingCat) (f : C ⟶ C'),
    Z.map f x = Z.map f y ↔ I ≤ ker f.hom
  /-- For one ring `T` and one point `a` over it, each point in an algebraically closed field `K`
  that maps `D` into a valuation ring `O` of `K` is the image of `a` under some `T → O ⊆ K`. -/
  valuative_cover : ∃ (T : CommRingCat) (a : Z.obj T),
    ∀ {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K) (z : Z.obj (of K)),
    (∀ d : D, baseRingMap (B := of K) s z d ∈ O) →
      ∃ u : T ⟶ of O, Z.map (u ≫ ofHom O.subtype) a = z

namespace IsProperOver

variable (hs : IsProperOver s)
include hs

/-- Two points of a proper functor over `C` are equal if they become equal along a jointly
injective family of ring maps `C ⟶ K j`. -/
lemma ext_of_jointly_injective {J : Sort*} {K : J → CommRingCat}
    (π : ∀ j : J, C ⟶ K j) (hπ : ∀ c : C, (∀ j : J, π j c = 0) → c = 0) {x y : Z.obj C}
    (h_eq : ∀ j : J, Z.map (π j) x = Z.map (π j) y) :
    x = y := by
  -- The ideal where `x = y` dies under every `π j`, so it is zero; now use the identity map.
  obtain ⟨I, hI⟩ : ∃ I : Ideal C, ∀ (C' : CommRingCat) (f : C ⟶ C'),
      Z.map f x = Z.map f y ↔ I ≤ ker f.hom := hs.diagonal_closed C x y
  have h_le : I ≤ ker (𝟙 C : C ⟶ C).hom := fun c hc ↦
    hπ c fun j ↦ (hI (K j) (π j)).mp (h_eq j) hc
  simpa using (hI C (𝟙 C)).mpr h_le

/-- For `Z` proper over `D` and a valuation subring `U` of a field `F`, the map `Z(U) → Z(F)` is
injective. -/
lemma injective_map_valuationSubring (U : ValuationSubring F) :
    (Z.map (ofHom U.subtype) ·).Injective := fun _ _ hxy ↦
  hs.ext_of_jointly_injective (fun _ : Unit ↦ ofHom U.subtype) (by simp) fun _ ↦ hxy

end IsProperOver

/-- For `α : D → P`, a place is a prime `q` of `P` together with a valuation ring `O` of the residue
field `κ(q)` that contains the image of `D`. -/
abbrev ResiduePlace (α : D ⟶ P) : Type := TauCeti.ResiduePlace α.hom

namespace ResiduePlace

/-- For α: D → P, the product of the valuation rings O over all places (q, O) of
`New.Variety.ResiduePlace`. -/
abbrev prodValuationRing (α : D ⟶ P) : CommRingCat := TauCeti.ResiduePlace.prodValuationRing α.hom

variable {α} (s) (f : prodValuationRing α ⟶ C) (t : P) (j : ResiduePlace α)

/-- For a place j, the projection ring homomorphism from the product of all the valuation rings
to the valuation ring of j. -/
abbrev projHom : prodValuationRing α ⟶ of j.valuationSubring :=
  TauCeti.ResiduePlace.projHom j

/-- For a place j=(q,O), the residue field κ(q) of the prime q of P. -/
abbrev PlaceField : Type := j.prime.asIdeal.ResidueField

/-- The componentwise inclusion ∏ O → ∏ κ(q), both products over all places (q, O). -/
abbrev toFieldProd : prodValuationRing α ⟶ ⟨∀ j : ResiduePlace α, j.PlaceField⟩ :=
  ofHom (algebraMap ..)

/-- For t∈P and a place (q,O), the element of O equal to 1 if the image of t in κ(q) lies in O,
and its inverse otherwise. -/
abbrev denominator : j.valuationSubring :=
  j.valuationSubring.denominator (algebraMap P j.PlaceField t)

/-- For t∈P and a place (q,O), the element of O given by the image of t in κ(q) times the
denominator. -/
abbrev numerator : j.valuationSubring :=
  j.valuationSubring.numerator (algebraMap P j.PlaceField t)

/-- For `f : ∏ O → C`, the subring of pairs `(t, c)` in `P × C` with the following property: there
are `r`, `r'` in the product of the valuation rings such that `f r` is a unit, `r · t = r'` in
`∏ κ(q)`, and `f r · c = f r'`. -/
def fractionGraph : Subring (P × C) :=
  (TauCeti.ValuationSubring.fractionGraph
    (fun j : ResiduePlace α ↦ j.valuationSubring) f.hom).comap
    ((RingHom.pi fun j : ResiduePlace α ↦ algebraMap P j.PlaceField).prodMap (RingHom.id C))

/-- For `ξ ∈ Z(P)`: a point of `Z` over the product of the valuation rings of all places that agrees
with `ξ` over the product of the residue fields. It comes with three facts: `Z` is proper over `D`,
`P` is absolutely flat, and all residue fields of `P` are algebraically closed. -/
structure ValuativeLift (ξ : Z P) where
  /-- A point of `Z` over the product of the valuation rings of all places. -/
  point : Z (prodValuationRing (baseRingMap s ξ))
  /-- Over the product `∏ⱼ κ(j.prime)` of residue fields, indexed by the places `j`, the point
  agrees with `ξ`; the map on the right is the algebra map `P → ∏ⱼ κ(j.prime)`,
  `t ↦ (t mod j.prime)_j`. -/
  map_point_eq : Z.map toFieldProd point = Z.map (ofHom (algebraMap ..)) ξ
  /-- `Z` is proper over `D`. -/
  isProperOver : IsProperOver s
  /-- Each `a ∈ P` satisfies `y * a * a = a` for some `y ∈ P`. -/
  absolutely_flat (a : P) : ∃ y : P, y * a * a = a
  /-- Every residue field of `P` is algebraically closed. -/
  isAlgClosed_residueField (q : Ideal P) [q.IsPrime] : IsAlgClosed q.ResidueField

variable {f t s} {ξ : Z P} (z : ValuativeLift s ξ)

/-- A pair `(t, c)` lies in the graph of `f` iff `f (numerator t) = f (denominator t) * c`. -/
lemma mem_fractionGraph {c : C} :
    (t, c) ∈ fractionGraph f ↔ f (numerator t) = f (denominator t) * c :=
  TauCeti.ValuationSubring.mem_fractionGraph_iff
    (fun j : ResiduePlace α ↦ j.valuationSubring) f.hom

/-! ### The space of places and its loci -/

/-- The space of places of a valuative lift `z` of `ξ ∈ Z(P)`. With `T` the product
`prodValuationRing (baseRingMap s ξ)` of the valuation rings of all places, its points over `C` are
classes of maps `f : T ⟶ C`. Two maps are identified when they send the point of `z` to the same
point of `Z(C)` and give the same ratios `f (numerator t) : f (denominator t)` for all `t ∈ P`. -/
def placeSpace : PointFunctor :=
  TauCeti.ResiduePlace.placeSpace Z (baseRingMap s ξ).hom z.point ⋙ uliftFunctor.{1, 0}

/-- The map from the space of places of `z` to `Z` that sends the class of `f` to `f z ∈ Z(C)`. -/
def placeSpaceMap : placeSpace z ⟶ Z where
  app _ := ↾fun x ↦ x.down.lift (fun f ↦ Z.map f z.point) fun f g h ↦
    ((TauCeti.ResiduePlace.placeSpaceSetoid_r ..).1 h).1
  naturality _ _ _ := by
    ext ⟨x⟩
    induction x using Quotient.inductionOn with
    | h f => apply Z.map_comp_apply

variable {z} {R : Type} [CommRing R] [IsLocalRing R] {q : Ideal P} [M : q.IsMaximal]
  (x : placeSpace z C)

/-- A ring map `g : P ⟶ F` to a field factors through the residue field of some prime `q` of
`P`. -/
lemma exists_algebraMap_residueField_comp_eq (g : P ⟶ of F) :
    ∃ q : PrimeSpectrum P, ∃ l : of q.asIdeal.ResidueField ⟶ of F,
      ofHom (algebraMap P q.asIdeal.ResidueField) ≫ l = g := by
  -- Take `q = ker g`: elements outside it go to units of the field `F`.
  have := ker_isPrime g.hom
  have h_unit : (ker g.hom).primeCompl ≤ (IsUnit.submonoid F).comap g.hom := fun p hp ↦ .mk0 _ hp
  exact ⟨⟨ker g.hom, inferInstance⟩, ofHom (lift _ g.hom le_rfl h_unit),
    hom_ext (RingHom.ext (lift_algebraMap _ g.hom le_rfl h_unit))⟩

/-- For a point `x` of the space of places over `C`, the subring of `P × C` of pairs `(t, c)` such
that `x` gives `t` the finite value `c`. For any representative `f` of `x`, these are the pairs of
`New.Variety.ResiduePlace.fractionGraph f`, that is, `f (numerator t) = f (denominator t) * c`. This
does not depend on the choice of `f`. -/
def placeGraph : Subring (P × C) :=
  x.down.lift fractionGraph fun _ _ h ↦ by
    ext ⟨t, c⟩
    exact TauCeti.ValuationSubring.mem_fractionGraph_iff_of_mul_eq
      (fun j : ResiduePlace (baseRingMap s ξ) ↦ j.valuationSubring)
      (((TauCeti.ResiduePlace.placeSpaceSetoid_r ..).1 h).2 t)

/-- If `x` gives `t` the value `c`, then the image of `x` under `k : C ⟶ C'` gives `t` the value
`k c`. -/
lemma placeGraph_map {k : C ⟶ C'} {c : C} :
    ∀ {x : (placeSpace z).obj C}, (t, c) ∈ placeGraph x →
      (t, k c) ∈ placeGraph ((placeSpace z).map k x) := by
  rintro ⟨⟨f⟩⟩ h_mem
  exact TauCeti.ValuationSubring.mem_fractionGraph_comp
    (fun j : ResiduePlace (baseRingMap s ξ) ↦ j.valuationSubring) k.hom h_mem

variable (z) (J : Ideal D) (B : Subring q.ResidueField)

/-- For an ideal I of P, the subfunctor of the space of places W of points that give every t ∈ I
the value 0. -/
def killingPlaces (I : Ideal P) : Subfunctor (placeSpace z) where
  obj _ := {x | ∀ t ∈ I, (t, 0) ∈ placeGraph x}
  map k x hx t ht := by simpa using placeGraph_map (k := k) (hx t ht)

/-- For a maximal ideal q of P and a place y killing q, the subring of κ(q) = P/q formed by the
images of the t ∈ P finite at y, that is, of those `t` with a value at `y`: some
`(t, c) ∈ placeGraph y`. -/
def finiteValueSubring (y : killingPlaces z q C) : Subring q.ResidueField :=
  (((algebraMap P q.ResidueField).comp (fst P C)).domRestrict (placeGraph y.val)).range

/-- For an ideal J of D and a subring B of κ(q), the subfunctor of places vanishing on q that
are finite on B and whose structure map from D kills J. -/
def placesFiniteOn : Subfunctor (killingPlaces z q).toFunctor :=
  zeroPoints ((killingPlaces z q).ι ≫ placeSpaceMap z ≫ s) J ⊓
    { obj _ := {y | B ≤ finiteValueSubring z y}
      map k y hy u hb := by
        -- if `u` is the residue of `t` and `t` has the value `c`, then it now has the value `k c`
        obtain ⟨⟨⟨t, c⟩, htc⟩, ht⟩ := hy hb
        exact ⟨⟨(t, k c), placeGraph_map htc⟩, ht⟩ }

variable {z J B x}

/-- A point `x` of the space of places gives an element `t ∈ P` at most one finite value: if
`(t, c)` and `(t, d)` both lie in `New.Variety.ResiduePlace.placeGraph x`, then `c = d`. -/
lemma placeGraph_unique {c d : C} (hc : (t, c) ∈ placeGraph x) (hd : (t, d) ∈ placeGraph x) :
    c = d := by
  obtain ⟨⟨f⟩⟩ := x
  exact TauCeti.ValuationSubring.eq_of_mem_fractionGraph
    (fun j : ResiduePlace (baseRingMap s ξ) ↦ j.valuationSubring) hc hd

/-- For an ideal `I` of `P`, the inclusion of the places that give every `t ∈ I` the value `0`
(`New.Variety.ResiduePlace.killingPlaces z I`) into the space of places is relatively affine. -/
lemma isRelAffine_killingPlaces (I : Ideal P) : IsRelAffine (killingPlaces z I).ι := by
  refine isRelAffine_ι_of_forall_map_mem_iff ?_
  rintro C ⟨⟨f⟩⟩
  -- by `mem_fractionGraph`, the place kills `t` iff `numerator t` is sent to `0`
  exact ⟨f '' (numerator '' I), ∅, fun C' k ↦
    (forall₂_congr fun t _ ↦ mem_fractionGraph).trans (by simp)⟩

/-- Let `q` be a maximal ideal of `P` and let the class of `f : prodValuationRing → C` be a place
that kills `q`. Then the place is finite at the residue of `t ∈ P` in `κ(q)` iff `f (denominator t)`
is a unit. -/
lemma mem_finiteValueSubring_iff {f : prodValuationRing (baseRingMap s ξ) ⟶ C}
    (h_kill : { down := ⟦f⟧ } ∈ (killingPlaces z q).obj C) :
    ↑t ∈ finiteValueSubring z (⟨⟨⟦f⟧⟩, h_kill⟩ : killingPlaces z q C) ↔
      IsUnit (f (denominator t)) := by
  have h_unit_iff := TauCeti.ValuationSubring.isUnit_map_denominator_iff_dvd_numerator
    (fun j : ResiduePlace (baseRingMap s ξ) ↦ j.valuationSubring) f.hom
    (fun j ↦ algebraMap P j.PlaceField t)
  refine ⟨?_, fun h_unit ↦ ?_⟩
  · -- some `u ≡ t` mod `q` has a value `c`; as the place kills `t - u`, `t` has the value `c` too
    rintro ⟨⟨⟨u, c⟩, huc⟩, _⟩
    have h_diff : t - u ∈ q := by simp_all [← algebraMap_residueField_eq_zero]
    have h_mem : (t, c) ∈ placeGraph (⟨⟦f⟧⟩ : placeSpace z C) := by
      simpa using add_mem huc (h_kill _ h_diff)
    exact h_unit_iff.2 ⟨c, mem_fractionGraph.mp h_mem⟩
  · obtain ⟨c, hc⟩ := h_unit_iff.1 h_unit
    exact ⟨⟨(t, c), mem_fractionGraph.mpr hc⟩, rfl⟩

/-- Through the place `j`, an element `t` with residue in the valuation ring of `j` has as value the
image of that residue. -/
lemma mem_fractionGraph_projHom {φ : of j.valuationSubring ⟶ C} (t : P)
    (h_mem : ↑t ∈ j.valuationSubring) :
    (t, φ ⟨t, h_mem⟩) ∈ fractionGraph (j.projHom ≫ φ) :=
  TauCeti.ValuationSubring.mem_fractionGraph_comp_evalRingHom
    (fun i : ResiduePlace α ↦ i.valuationSubring) j φ.hom h_mem

/-- A point that factors through the place `j` kills the prime of `j`. -/
lemma projHom_mem_killingPlaces {Z : CommRingCat ⥤ Type 1} {D P C : CommRingCat}
    {s : Z ⟶ reprBy D} {ξ : Z P} {z : ValuativeLift s ξ} (j : ResiduePlace (baseRingMap s ξ))
    (φ : of j.valuationSubring ⟶ C) :
    ⟨⟦projHom j ≫ φ⟧⟩ ∈ killingPlaces z j.prime.asIdeal C := by
  intro t ht
  have h_num : j.numerator t = 0 :=
    Subtype.ext (by simp [numerator, algebraMap_residueField_eq_zero.mpr ht])
  exact mem_fractionGraph.mpr (by simp [h_num])

/-- For an ideal `J` of `D` and a subring `B` of `κ(q)`, the inclusion of the places that kill the
maximal ideal `q` of `P`, are finite on `B` and whose structure map kills `J`
(`New.Variety.ResiduePlace.placesFiniteOn z J B`) into the places that kill `q` is relatively
affine. -/
lemma isRelAffine_placesFiniteOn : IsRelAffine (placesFiniteOn z J B).ι := by
  refine isRelAffine_ι_of_forall_map_mem_iff ?_
  rintro C ⟨⟨⟨f⟩⟩, _⟩
  -- the image of `J` must vanish, and `denominator t` must become a unit for each `t` over `B`
  -- (`mem_finiteValueSubring_iff`)
  refine ⟨baseRingMap s (Z.map f z.point) '' J,
    (fun t ↦ f (denominator t)) '' {t | algebraMap P q.ResidueField t ∈ B},
    fun C' k ↦ .trans (.and ?_ ?_) (forall_mem_image.and forall_mem_image).symm⟩
  · -- the structure map of the image under `k` is that of `Z.map f z.point` followed by `k`
    refine forall₂_congr fun d _ ↦ ?_
    change baseRingMap s (Z.map (f ≫ k) z.point) d = 0 ↔ k (baseRingMap s (Z.map f z.point) d) = 0
    simp
  · exact q.algebraMap_residueField_surjective.forall.trans
      (forall₂_congr fun _ _ ↦ mem_finiteValueSubring_iff _)

/-- For `d ∈ D`, the point `x` of the space of places gives the image `baseRingMap s ξ d` of `d` in
`P` the value `baseRingMap (placeSpaceMap z ≫ s) x d`, the image of `d` under the structure map
of `x`. -/
lemma baseRingMap_mem_placeGraph {Z : CommRingCat ⥤ Type 1} {D P C : CommRingCat}
    {s : Z ⟶ reprBy D} {ξ : Z P} {z : ValuativeLift s ξ} {x : placeSpace z C} (d : D) :
    (baseRingMap s ξ d, baseRingMap (placeSpaceMap z ≫ s) x d) ∈ placeGraph x := by
  obtain ⟨⟨f⟩⟩ := x
  -- `baseRingMap s z.point d` lifts both components: the first by `z.map_point_eq`, the second by
  -- `baseRingMap_map`.
  refine (TauCeti.ValuationSubring.mem_fractionGraph_iff_exists
    (fun j : ResiduePlace (baseRingMap s ξ) ↦ j.valuationSubring) f.hom).2
    ⟨1, baseRingMap s z.point d, by simp, fun j ↦ ?_, ?_⟩
  · have h_eq := congrFun (congrArg
      (fun u ↦ (baseRingMap s u d : ∀ i : ResiduePlace (baseRingMap s ξ), i.PlaceField))
      z.map_point_eq) j
    simp only [baseRingMap_map, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      ← TauCeti.ResiduePlace.hom_toFieldProd] at h_eq
    rw [TauCeti.ResiduePlace.toFieldProd_apply] at h_eq
    simpa [one_mul] using h_eq
  · change f (baseRingMap s z.point d) = f 1 * baseRingMap s (Z.map f z.point) d
    simp

/-! ### Points in local rings, and properness -/

/-- Let `z` be a valuative lift of `ξ ∈ Z(P)`. This is a point of `Z` over `prodValuationRing`, the
product of the valuation rings of all places `(q, O)`, and it agrees with `ξ` over the product of
the residue fields. Here a place is a prime `q` of `P` together with a valuation ring `O` of `κ(q)`
containing the image of `D` under `baseRingMap s ξ`. Let `R` be a local ring and `x` a point over
`R` of the space of places of `z`, that is, a class of maps `prodValuationRing → R`; then there is a
place `(q, O')` with two properties. (a) There is a local map `φ : O' → R`. (b) For every valuation
ring `O ⊆ O'` of `κ(q)` containing the image of `D`, `x` is the class of the composite
`prodValuationRing → O ⊆ O' → R` of the projection, the inclusion and `φ`. -/
lemma exists_isLocalHom_eq_projHom_comp {Z : CommRingCat ⥤ Type 1} {D P : CommRingCat}
    {s : Z ⟶ reprBy D} {ξ : Z P} {z : ValuativeLift s ξ} {R : Type} [CommRing R] [IsLocalRing R]
    (x : (placeSpace z).obj (of R)) :
    ∃ (j : ResiduePlace (baseRingMap s ξ)) (φ : j.valuationSubring →+* R),
      IsLocalHom φ ∧
      -- `x` comes from `φ` on every smaller valuation ring `O` over `D`
      ∀ (O : ValuationSubring j.prime.asIdeal.ResidueField)
        (hO : ∀ d : D, ↑(baseRingMap s ξ d) ∈ O) (h_le : O ≤ j.valuationSubring),
        x = ⟨⟦projHom ⟨j.prime, O, hO⟩ ≫ ofHom
          (φ.comp (O.inclusion j.valuationSubring h_le))⟧⟩ := by
  have (q : PrimeSpectrum P) : IsAlgClosed q.asIdeal.ResidueField :=
    z.isAlgClosed_residueField q.asIdeal
  have hmap : Z.map (TauCeti.ResiduePlace.toFieldProd (baseRingMap s ξ).hom) z.point =
      Z.map (ofHom (RingHom.pi fun j : ResiduePlace (baseRingMap s ξ) ↦
        algebraMap P j.prime.asIdeal.ResidueField)) ξ := by
    have h1 : TauCeti.ResiduePlace.toFieldProd (baseRingMap s ξ).hom = toFieldProd :=
      hom_ext (TauCeti.ResiduePlace.hom_toFieldProd _)
    rw [h1, z.map_point_eq]
  obtain ⟨j, φ, hφ, hx⟩ := TauCeti.ResiduePlace.exists_isLocalHom_eq_projHom_comp
    (fun U ↦ z.isProperOver.injective_map_valuationSubring U) hmap x.down
  exact ⟨j, φ, hφ, fun O hO h_le ↦ ULift.ext (hx O hO h_le)⟩

/-- Let `z` be a valuative lift of `ξ ∈ Z(P)`: `Z` is proper over `D`, `P` is absolutely flat, the
residue fields of `P` are algebraically closed, and the point of `z` agrees with `ξ` over the
product of the residue fields. Then the space of places of `z` is proper over `D`. -/
lemma isProperOver_placeSpace {Z : CommRingCat ⥤ Type 1} {D P : CommRingCat} {s : Z ⟶ reprBy D}
    {ξ : Z P} {z : ValuativeLift s ξ} : IsProperOver (placeSpaceMap z ≫ s) := by
  refine ⟨?_, prodValuationRing (baseRingMap s ξ), ⟨⟦𝟙 _⟧⟩, fun {K} _ _ O x hx ↦ ?_⟩
  · -- Separatedness: add the equations for equal values to the ideal that `z.isProperOver` gives.
    rintro C ⟨⟨f⟩⟩ ⟨⟨g⟩⟩
    obtain ⟨I, hI⟩ := z.isProperOver.diagonal_closed C (Z.map f z.point) (Z.map g z.point)
    refine ⟨I ⊔ ⨆ t : P,
      span {f (numerator t) * g (denominator t) - g (numerator t) * f (denominator t)},
      fun C' k ↦ ?_⟩
    -- two classes are equal iff the points and all the ratios agree
    refine ULift.up_inj.trans (Quotient.eq.trans ?_)
    simp [← hI, sub_eq_zero]
  -- Valuative criterion: `x` comes from a local map `φ : j.valuationSubring → K`, and the preimage
  -- `O'` of `O` is a valuation ring inside `j.valuationSubring` that gives the lift.
  obtain ⟨j, φ, hφ : IsLocalHom φ, hx_eq⟩ := exists_isLocalHom_eq_projHom_comp x
  -- Pull the target valuation back along `φ`, then compose it with the valuation of `j`.
  let O' := j.valuationSubring.comapResidue (O.comap (ResidueField.lift φ))
  -- `O'` lies over `D`: the value of `x` at `baseRingMap s ξ d` is both its image under `φ`
  -- (`mem_fractionGraph_projHom`) and the image of `d` under the structure map of `x`
  -- (`baseRingMap_mem_placeGraph`), which lies in `O`.
  have h_finite (d : D) : algebraMap P _ (baseRingMap s ξ d) ∈ O' := by
    have h_graph : (baseRingMap s ξ d, φ ⟨_, j.base_mem d⟩) ∈ placeGraph x := by
      rw [hx_eq _ _ le_rfl]
      exact j.mem_fractionGraph_projHom (baseRingMap s ξ d) (j.base_mem d)
    have h_value : baseRingMap (placeSpaceMap z ≫ s) x d = φ ⟨_, j.base_mem d⟩ :=
      placeGraph_unique (baseRingMap_mem_placeGraph d) h_graph
    exact ValuationSubring.mem_comapResidue_iff.mpr
      ⟨j.base_mem d, by simpa [ValuationSubring.mem_comap, ← h_value] using hx d⟩
  refine ⟨projHom ⟨_, O', h_finite⟩ ≫ ofHom ((φ.comp _).codRestrict O ?_),
    (hx_eq _ _ ValuationSubring.comapResidue_le).symm⟩
  -- an element of `O'` comes from an element of `j.valuationSubring` that `φ` sends into `O`
  intro a
  exact (ValuationSubring.mem_comapResidue_iff.mp a.property).2

omit [M : q.IsMaximal] in
/-- If a point `x` of `placeSpace z` in a local ring `R` kills both an ideal `q` and a prime ideal
`q'` of the absolutely flat ring `P`, then `q ≤ q'`. -/
private lemma le_of_mem_killingPlaces {q' : Ideal P} (hq' : q'.IsPrime) {x : placeSpace z ⟨R⟩}
    (hq : x ∈ (killingPlaces z q).obj ⟨R⟩) (h_kill : x ∈ (killingPlaces z q').obj ⟨R⟩) :
    q ≤ q' := by
  -- For `t ∈ q` with `y * t * t = t`, either `t ∈ q'` or `1 - y * t ∈ q'`. In the second case `x`
  -- kills `y * t` and `1 - y * t`, so `1` would have the value `0`.
  intro t ht
  obtain ⟨y, hy : y * t * t = t⟩ := z.absolutely_flat t
  have h_prod : (1 - y * t) * t ∈ q' := by simp [sub_mul, hy]
  refine (hq'.mem_or_mem h_prod).resolve_left fun hmem ↦ ?_
  have h_one : ((1 : P), (0 : R)) ∈ placeGraph x := by
    simpa using add_mem (hq _ (q.mul_mem_left y ht)) (h_kill _ hmem)
  exact one_ne_zero (placeGraph_unique (one_mem _) h_one)

/-- Let `q` be a maximal ideal of `P` and `x` a point of the space of places in a local ring `R`
that kills `q`. There are a valuation ring `V` of `κ(q)` over `D` and a map `φ : V → R` such that
`V` is the subring of `κ(q)` on which `x` is finite, and `x` is the class of
`prodValuationRing → O ⊆ V → R` for every valuation ring `O ⊆ V` over `D`. -/
private lemma exists_valuationSubring_eq_finiteValueSubring {x : placeSpace z ⟨R⟩}
    (hq : x ∈ (killingPlaces z q).obj ⟨R⟩) :
    ∃ (V : ValuationSubring q.ResidueField) (_ : ∀ d : D, ↑(baseRingMap s ξ d) ∈ V) (φ : V →+* R),
      finiteValueSubring z ⟨x, hq⟩ = V.toSubring ∧
      ∀ (O : ValuationSubring q.ResidueField) (hO : ∀ d : D, ↑(baseRingMap s ξ d) ∈ O)
        (h_le : O ≤ V),
        x = ⟨⟦projHom ⟨⟨q, M.isPrime⟩, O, hO⟩ ≫ ofHom (φ.comp (O.inclusion V h_le))⟧⟩ := by
  obtain ⟨⟨⟨q', hq'⟩, V, hV⟩, φ, φ_local : IsLocalHom φ, hx⟩ := exists_isLocalHom_eq_projHom_comp x
  have h_kill : x ∈ (killingPlaces z q').obj (of R) := by
    simpa [hx V hV le_rfl] using projHom_mem_killingPlaces ⟨⟨q', hq'⟩, V, hV⟩ _
  -- `q'` is `q`, as `q` is maximal.
  obtain rfl : q = q' := M.eq_of_le hq'.ne_top (le_of_mem_killingPlaces hq' hq h_kill)
  -- `x` is the class of `projHom ≫ φ`.
  obtain rfl := hx V hV le_rfl
  -- the ring where the place is finite is the valuation ring `V`
  refine ⟨V, hV, φ, Subring.ext (q.algebraMap_residueField_surjective.forall.mpr fun t ↦ ?_), hx⟩
  rw [mem_finiteValueSubring_iff]
  by_cases ht : algebraMap P _ t ∈ V
  · simp [denominator, ht]
  · -- `φ` is local, and `t⁻¹` is not a unit of `V` when `t ∉ V`
    have h_nonunit : ¬IsUnit (V.denominator (algebraMap P _ t)) := by
      rw [Submonoid.isUnit_iff_and]
      rintro ⟨_, h_inv⟩
      rw [ValuationSubring.coe_denominator_of_notMem V ht, inv_inv] at h_inv
      exact ht h_inv
    have h_inc : V.inclusion V le_rfl = RingHom.id V := RingHom.ext fun _ ↦ rfl
    simpa only [ofHom_comp, CommRingCat.hom_comp, ConcreteCategory.hom_ofHom, coe_comp,
      Function.comp_apply, evalRingHom_apply, denominator, isUnit_map_iff, h_inc,
      RingHom.id_apply, ValuationSubring.mem_toSubring, ht, iff_false] using h_nonunit

/-- Let `x` be a point of the space of places in a local ring that kills the maximal ideal `q`. The
subring of `κ(q)` on which `x` is finite is a valuation ring. -/
lemma finiteValueSubring_mem_or_inv_mem {x : placeSpace z ⟨R⟩}
    (hq : x ∈ (killingPlaces z q).obj ⟨R⟩) (t : q.ResidueField) :
    t ∈ finiteValueSubring z ⟨x, hq⟩ ∨ t⁻¹ ∈ finiteValueSubring z ⟨x, hq⟩ := by
  obtain ⟨V, -, -, h_eq, -⟩ := exists_valuationSubring_eq_finiteValueSubring hq
  simpa [h_eq] using V.mem_or_inv_mem t

/-- Let `x` be a point of the space of places in a local ring `R` that kills the maximal ideal `q`,
and `O` a valuation ring of `κ(q)` over `D` inside the subring on which `x` is finite. Then `x` is
the class of `prodValuationRing → O → R` for some map `O → R`. -/
lemma exists_eq_projHom_comp_of_le_finiteValueSubring {x : placeSpace z ⟨R⟩}
    (hq : x ∈ (killingPlaces z q).obj ⟨R⟩) (O : ValuationSubring q.ResidueField)
    (hO : ∀ d : D, ↑(baseRingMap s ξ d) ∈ O) (h_le : O.toSubring ≤ finiteValueSubring z ⟨x, hq⟩) :
    ∃ φ : of O ⟶ ⟨R⟩, x = ⟨⟦projHom ⟨⟨q, M.isPrime⟩, O, hO⟩ ≫ φ⟧⟩ := by
  obtain ⟨V, -, φ, h_eq, hx⟩ := exists_valuationSubring_eq_finiteValueSubring hq
  exact ⟨_, hx O hO (h_le.trans_eq h_eq)⟩

end ResiduePlace

end New.Variety

end
