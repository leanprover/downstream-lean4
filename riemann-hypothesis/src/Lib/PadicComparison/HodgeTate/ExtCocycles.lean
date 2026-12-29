module

public import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.PiTensorProduct
public import TauCeti.Algebra.Homology.Ext.FunctorCocycle
import TauCeti.Algebra.Homology.Ext.SignComm
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Contraction
public import Lib.Cohomology.Hodge.Site

/-!
# Ext¹ classes of cocycles of functors, and contraction on exterior algebras

For functors `N`, `F` from `C` to abelian groups (`New.Variety.AbFunctor C`),
`New.Variety.TotalH N F = ⨁ₙ Extⁿ(N, F)` is the total Ext group. Its Yoneda product is
`New.Variety.TotalH.comp x y`, with `x` first. A morphism `f` gives the class
`New.Variety.TotalH.homClass f` of degree 0, and `New.Variety.TotalH.map Φ` applies an exact functor
`Φ` degree by degree. The file proves a sign rule for connecting classes and attaches to a 1-cocycle
a class in `Ext¹`. For a semilinear map `φ = (φ₀, φ₁) : M → T' × M'`, it also defines
`New.Variety.contraction φ : ⋀ M → ⋀ M'`, which contracts with `φ₀` and applies `φ₁` to the
remaining factors, and proves a product rule for it.

## Main definitions and results

* `New.Variety.TotalH.extClass_sign_comm`: the connecting classes of a short exact sequence of
  functors `Ψ → Ξ → Φ` commute with a class of degree `a` up to the sign `(-1) ^ a`.
* `New.Variety.Cocycle`, `New.Variety.Cocycle.cohomClass`: a 1-cocycle from `F` to `G` twists
  `G × F` into an extension of `F` by `G`, hence a class in `Ext¹(F, G)`.
* `New.Variety.contraction_mul`: `New.Variety.contraction φ` is a graded derivation along
  `New.Variety.exteriorMapSnd φ`, the ring map of `φ₁`.

Notions from other files:
* `New.Variety.abTensor`: The pointwise tensor product over ℤ of two such functors, as a bifunctor.
* `New.Variety.restrictAlong`: For φ: C' → C, the functor N ↦ N∘φ from functors on C to functors on
  C', with values in D.

## Relation to the literature

Known; see `Lib.PadicComparison.HodgeTate.PeriodMap` for sources.
-/

@[expose] public section

/-!
## Ext¹ classes of 1-cocycles and signs of connecting classes

* `New.Variety.abTensor_shortExact`: tensoring with a short exact sequence of functors whose
  quotient is flat gives a short exact sequence.
* `New.Variety.Gm`: the unit group of a commutative ring, as a functor to abelian groups.
-/

namespace New.Variety

open CategoryTheory Limits Abelian.Ext AddCommGrpCat ShortComplex LinearMap TotalH pushout

variable {C : Type 1} [Category C] {F G F' G' : AbFunctor C}


/-! ### The sign rule for connecting classes -/

/-- Let `Φ`, `Ψ` be exact functors and `Ξ` a functor to `AbFunctor C`, with natural maps
`i : Ψ ⟶ Ξ` and `p : Ξ ⟶ Φ` such that `0 → ΨK → ΞK → ΦK → 0` is short exact for every `K`. For `x`
in `Ext^a(F,G)`, `Φ(x)` followed by the extension class at `G` equals `(−1)^a` times the extension
class at `F` followed by `Ψ(x)`, in total Ext. -/
lemma TotalH.extClass_sign_comm {Ψ Ξ Φ : (C ⥤ Ab) ⥤ AbFunctor C} [IsExactFunctor Φ]
    [IsExactFunctor Ψ] {i : Ψ ⟶ Ξ} {p : Ξ ⟶ Φ}
    {hw_zero : ∀ K : C ⥤ Ab, i.app K ≫ p.app K = 0}
    (h_row : ∀ K : C ⥤ Ab, ShortExact ⟨i.app K, p.app K, hw_zero K⟩) {a : ℕ} (x : H F G a) :
    comp (map Φ (DirectSum.of (H F G) a x)) (h_row G).extClass.toTotalH =
      (-1) ^ a • comp (h_row F).extClass.toTotalH (map Ψ x.toTotalH) := by
  let S : ShortComplex ((C ⥤ Ab) ⥤ AbFunctor C) := ⟨i, p, NatTrans.ext (funext hw_zero)⟩
  dsimp only [toTotalH]
  rw [map_of, map_of, comp_of _ _ rfl, comp_of _ _ (add_comm 1 a), ← map_zsmul]
  exact congrArg (DirectSum.of _ _) (Abelian.Ext.extClass_sign_comm_of_enoughInjectives S h_row x)

section AbTensorExact

variable {E : AbFunctor C} {f : G' ⟶ E} {g : E ⟶ G}

/-- If `f ≫ g = 0`, the maps `f` and `g` tensored pointwise with `K` also compose to zero. -/
lemma abTensor_flip_map_app_comp_eq_zero (hfg : f ≫ g = 0) (K : AbFunctor C) :
    (abTensor.flip.map f).app K ≫ (abTensor.flip.map g).app K = 0 :=
  -- `(abTensor.flip.map f).app K` is `(abTensor.obj K).map f` by definition.
  (ShortComplex.map ⟨f, g, hfg⟩ (abTensor.obj K)).zero

/-- A short exact sequence 0 → G' → E → G → 0 of functors to abelian groups, G with flat values,
stays short exact after pointwise tensor product with any K. -/
lemma abTensor_shortExact [HasFlatValues G] {hfg : f ≫ g = 0}
    (hS : ShortExact (ShortComplex.mk f g hfg)) (K : AbFunctor C) :
    ShortExact (ShortComplex.mk ((abTensor.flip.map f).app K) ((abTensor.flip.map g).app K)
      (abTensor_flip_map_app_comp_eq_zero hfg K)) := by
  -- At each object `c` the sequence is a short exact sequence of abelian groups. Tensoring is right
  -- exact, and it keeps the first map injective because the quotient `G.obj c` is flat.
  have h_at (c : C) :
      ((ShortComplex.mk f g hfg).map ((evaluation C AddCommGrpCat).obj c)).ShortExact :=
    hS.map_of_exact _
  have h_surj (c : C) : Function.Surjective (g.app c).hom.toIntLinearMap :=
    (h_at c).ab_surjective_g
  have h_exact (c : C) :
      Function.Exact (f.app c).hom.toIntLinearMap (g.app c).hom.toIntLinearMap :=
    LongExactSeq.exact_of_shortComplex_exact (h_at c).exact
  refine (shortExact_of_app (fun c ↦ ?_) (fun c ↦ ?_) fun c ↦ ?_).2
  · have hG_flat : Module.Flat ℤ (G.obj c) := HasFlatValues.flat c
    exact lTensor_injective_of_exact_of_flat _ (h_surj c) _ (h_at c).ab_injective_f (h_exact c) _
  · exact lTensor_exact (K.obj c) (h_exact c) (h_surj c)
  · exact lTensor_surjective (K.obj c) (h_surj c)

end AbTensorExact

/-- The multiplicative group: the functor sending a commutative ring R to its unit group R^×,
written additively. `liftCoeff` wraps each value in `ULift`, so for `u : Gm A` the underlying unit
is `u.down`. -/
def Gm : AbFunctor CommRingCat :=
  liftCoeff (forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units ⋙ CommGrpCat.toAddCommGrp)

lemma Gm.ext {A : CommRingCat} {u v : Gm A} : u = v ↔ u.down.val = v.down.val :=
  ULift.ext_iff.trans Units.ext_iff

/-! ### Cocycles and their extension classes -/

/-- A cocycle between functors to abelian groups. -/
abbrev Cocycle (F G : AbFunctor C) := TauCeti.FunctorCocycle F G

namespace Cocycle

variable (D : Cocycle F G)

/-- For a cocycle D, the sequence G → E → F with E(c) = G(c) × F(c), where f acts by (y,x) ↦
(G(f)y + D(f)x, F(f)x). -/
@[local simp]
def extension : ShortComplex (AbFunctor C) where
  X₁ := G
  X₂ :=
    { obj c := AddCommGrpCat.of (G.obj c × F.obj c)
      map f :=
        ofHom (((G.map f).hom.coprod (D.component f).hom).prod
          ((F.map f).hom.comp (AddMonoidHom.snd ..)))
      map_id c := by
        ext ⟨y, x⟩
        · change G.map (𝟙 c) y + D.component (𝟙 c) x = y
          rw [G.map_id, TauCeti.FunctorCocycle.component_id D]
          exact add_zero y
        · change F.map (𝟙 c) x = x
          rw [F.map_id]
          rfl
      map_comp f g := by
        ext ⟨y, x⟩
        · change G.map (f ≫ g) y + D.component (f ≫ g) x =
            G.map g (G.map f y + D.component f x) + D.component g (F.map f x)
          rw [G.map_comp, D.cocycle_comp, (G.map g).hom.map_add]
          exact (add_assoc _ _ _).symm
        · change F.map (f ≫ g) x = F.map g (F.map f x)
          rw [F.map_comp]
          rfl }
  X₃ := F
  f :=
    { app _ := ofHom (AddMonoidHom.inl ..)
      naturality _ _ f := by
        ext y
        · change G.map f y = G.map f y + D.component f 0
          rw [(D.component f).hom.map_zero, add_zero]
        · change 0 = F.map f 0
          exact (F.map f).hom.map_zero.symm }
  g :=
    { app _ := ofHom (AddMonoidHom.snd ..)
      naturality _ _ _ := by
        ext ⟨_, _⟩
        rfl }
  zero := NatTrans.ext (funext fun _ ↦ AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ ↦ rfl))

/-- At each test object `c`, `D.extension` is the sequence `G c → G c × F c → F c`,
where the maps of the middle term are twisted by the cocycle `D`. -/
lemma shortExact_extension : D.extension.ShortExact := by
  -- at each object `c` the sequence is `G c → G c × F c → F c`, by `inl` and `snd`
  exact (shortExact_of_app (fun _ _ _ h ↦ congrArg Prod.fst h)
    (fun _ ↦ Function.Exact.inl_snd (R := ℤ)) (fun _ x ↦ ⟨(0, x), rfl⟩)).2

/-- The extension class computed with Tau Ceti's biproduct agrees with the class
computed with the objectwise product of abelian groups. -/
private lemma extClass_toFunctorCocycle :
    TauCeti.FunctorCocycle.extClass D = D.shortExact_extension.extClass := by
  let σ (c : C) : F.obj c ⟶ D.extension.X₂.obj c := ofHom (AddMonoidHom.inr ..)
  have h := TauCeti.FunctorCocycle.extClass_comp_mk₀ D D.shortExact_extension (𝟙 F) (𝟙 G) σ
    (fun _ ↦ by ext x; rfl) fun {c d} f ↦ by
      ext x
      change (G.map f 0 + D.component f x, F.map f x) = (D.component f x + 0, 0 + F.map f x)
      simp
  exact (comp_mk₀_id (TauCeti.FunctorCocycle.extClass D)).symm.trans
    (h.trans (mk₀_id_comp D.shortExact_extension.extClass))

/-- For a cocycle D from F to G, the class in Ext^1(F,G) of its extension G → E → F, viewed in
the total Ext group. -/
noncomputable abbrev cohomClass : TotalH F G := toTotalH D.shortExact_extension.extClass

/-- The class of a cocycle `D` compared with that of a short exact sequence `S`. Let
`α : F ⟶ S.X₃` and `β : G ⟶ S.X₁`, and let `σ c : F(c) → S.X₂(c)` lift `α` at each object `c`.
If the failure of `σ` to be natural along `f : c ⟶ d` is `D(f)` carried into `S.X₂(d)` by `β`
and `S.f`, then the class of `D` followed by `β` is `α` followed by the class of `S`. -/
lemma cohomClass_comp_eq_extClass {S : ShortComplex (AbFunctor C)} (hS : ShortExact S)
    (α : F ⟶ S.X₃) (β : G ⟶ S.X₁) (σ : ∀ c : C, F.obj c ⟶ S.X₂.obj c)
    (h_lift : ∀ c : C, σ c ≫ S.g c = α c)
    (h_cocycle : ∀ (c d : C) (f : c ⟶ d),
      σ c ≫ S.X₂.map f = D.component f ≫ β d ≫ S.f d + F.map f ≫ σ d) :
    D.cohomClass.comp (TotalH.homClass β) = pullbackAlong α hS.extClass.toTotalH := by
  have h_nat := TauCeti.FunctorCocycle.extClass_comp_mk₀ D hS α β σ h_lift
    (fun {c d} f ↦ h_cocycle c d f)
  rw [D.extClass_toFunctorCocycle] at h_nat
  exact toTotalH_comp_homClass_eq h_nat

/-- If `α : F ⟶ F'` and `β : G ⟶ G'` intertwine the cocycles `D` and `D'`, the class of `D`
followed by `β` is `α` followed by the class of `D'`. -/
lemma cohomClass_naturality (D' : Cocycle F' G') (α : F ⟶ F') (β : G ⟶ G')
    (h_comm : ∀ (c d : C) (f : c ⟶ d), α.app c ≫ D'.component f = D.component f ≫ β.app d) :
    D.cohomClass.comp (TotalH.homClass β) = pullbackAlong α D'.cohomClass := by
  have h_nat := TauCeti.FunctorCocycle.extClass_naturality D D' α β
    (fun {c d} f ↦ h_comm c d f)
  rw [D.extClass_toFunctorCocycle, D'.extClass_toFunctorCocycle] at h_nat
  exact toTotalH_comp_homClass_eq h_nat

/-- Restricting the class of `D` along a functor `φ : C ⥤ C` gives the class of the cocycle
`f ↦ D(φ f)`. -/
lemma map_cohomClass_restrict {φ : C ⥤ C} :
    D.cohomClass.map (restrictAlong φ) =
      cohomClass ⟨fun f ↦ by exact D.component (φ.map f),
        by simp [TauCeti.FunctorCocycle.cocycle_comp]⟩ :=
  map_extClass D.shortExact_extension

end Cocycle

end New.Variety

/-!
## Contraction of exterior algebras along a semilinear map

* `New.Variety.contraction_one`, `New.Variety.contraction_ι_mul`: the recursion that determines
  `New.Variety.contraction φ`.
-/

section Contraction

open ExteriorAlgebra CliffordAlgebra

namespace New.Variety

variable {T T' M M' : Type} [CommRing T] [CommRing T'] [AddCommGroup M] [AddCommGroup M']
  [Module T M] [Module T' M'] {a : T →+* T'} (φ : M →ₛₗ[a] T' × M')

/-- The map `exteriorMap m` acts on the scalar (degree zero) part through the ring map `a`. -/
lemma algebraMapInv_exteriorMap (m : M →ₛₗ[a] M') (x : ExteriorAlgebra T M) :
    algebraMapInv (exteriorMap m x) = a (algebraMapInv x) := by
  simpa only [exteriorMap] using ExteriorAlgebra.algebraMapInv_semilinearMap m x

/-- Contraction with `φ₀` for a semilinear map `φ = (φ₀, φ₁) : M → T' × M'`. It is the map
`⋀ M → ⋀ (T' × M')` induced by `φ`, followed by contraction with the first projection and then the
map to `⋀ M'`. -/
noncomputable def contraction : ExteriorAlgebra T M →ₛₗ[a] ExteriorAlgebra T' M' :=
  ExteriorAlgebra.semilinearContraction φ

/-- Contracting `1` gives `0`. -/
@[simp]
lemma contraction_one : contraction φ 1 = 0 :=
  ExteriorAlgebra.semilinearContraction_one φ

/-- For semilinear φ: M→T'×M', the map of exterior algebras ΛM→ΛM' induced by the second
component M→M' of φ. -/
noncomputable abbrev exteriorMapSnd : ExteriorAlgebra T M →+* ExteriorAlgebra T' M' :=
  exteriorMap (LinearMap.snd T' T' M' ∘ₛₗ φ)

/-- The recursion: contracting `m ∧ x` gives `φ₀ m` times the image of `x`, minus `φ₁ m ∧` the
contraction of `x`. -/
@[simp]
lemma contraction_ι_mul (m : M) (x : ExteriorAlgebra T M) :
    contraction φ (ExteriorAlgebra.ι T m * x) =
      (φ m).1 • exteriorMapSnd φ x - ExteriorAlgebra.ι T' (φ m).2 * contraction φ x :=
  ExteriorAlgebra.semilinearContraction_ι_mul φ m x

/-- The graded Leibniz rule for `contraction φ` along the ring map `exteriorMapSnd φ`. The sign
when the contraction passes `x` comes from the grade involution `exteriorMap s`, induced by the
map `s = -1` on `M'`. -/
lemma contraction_mul {s : M' →ₗ[T'] M'} (hs : ∀ m : M', s m = -m) (x y : ExteriorAlgebra T M) :
    contraction φ (x * y) =
      exteriorMap s (exteriorMapSnd φ x) * contraction φ y +
        contraction φ x * exteriorMapSnd φ y := by
  -- The grade involution on `⋀ M'` is the exterior map induced by negation `s`.
  have h_sign : (involute : ExteriorAlgebra T' M' →ₐ[T'] ExteriorAlgebra T' M').toRingHom =
      exteriorMap s :=
    ExteriorAlgebra.ringHom_ext (fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one])
      (fun _ ↦ by simp [hs, ExteriorAlgebra.ι])
  have h_eq : involute (exteriorMapSnd φ x) = exteriorMap s (exteriorMapSnd φ x) :=
    DFunLike.congr_fun h_sign (exteriorMapSnd φ x)
  rw [← h_eq]
  exact ExteriorAlgebra.semilinearContraction_mul φ x y

end New.Variety

end Contraction
