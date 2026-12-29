module

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Lib.Cohomology.TorsionTheories
public import Lib.PadicComparison.Descent.AlmostDescent
public import Lib.PadicComparison.HodgeTate.GenericFibre
import Lib.Cohomology.LerayHirsch
import Lib.PadicComparison.Primitive.PeriodCoefficients

/-!
# The perfect projective line glued from two perfect discs has the cohomology of a point

The perfect projective line on p-adic tests S is a model on which classes on ℙ¹ are computed. Its
two discs are represented in the tilt S^♭ by O^♭[ℚ≥0], and its torus by O^♭[ℚ].

* `New.Variety.PerfectLine.gluing`: the gluing map ℤ[torus ⊔ point] → ℤ[two discs]; it is injective
  (a monomorphism). Its cokernel plays the role of the perfect line with the point ∞ killed.
* `New.Variety.PerfectLine.oneSub_comp_gluing`: the operators 1 − (T^s ↦ χ(s) T^s) commute with the
  gluing map.
* `New.Variety.PerfectLine.isCohomEquiv_tensorCoeff_gluing`,
  `New.Variety.PerfectLine.isCohomEquiv_gluing_generic`: over each test c the gluing map induces
  bijections on cohomology. This holds for coefficients G(S^♭), where G is built from an O^♭-module
  N and is assumed acyclic on perfect rings. It also holds for S[1/p].
* `New.Variety.PerfectLine.subsingleton_H_cokernel_gluing`: then M ⊗ cokernel has no cohomology, for
  every M with flat values.

Idea: all cohomology is in degree 0, where the map is the splitting of a Laurent polynomial into two
parts according to the sign of the exponent. `New.Period.OFlat` is O^♭, the tilt of the ring of
integers O_C of ℂ_p.

Notions from other files:
* `New.Variety.PadicTest`: A p-adic test: a non-empty family of cells (`New.Variety.IsCell`) with a
  ring map from O_C to their product.
* `New.Variety.freeAb`: The functor sending a set-valued functor Y to Z[Y], whose value at A is the
  free abelian group on Y(A). ℤ[Y] has flat base change (`HasFlatBaseChange`) when tensoring by a
  flat module M commutes with its cohomology with module coefficients.

## Relation to the literature

Known; see `Lib.Cohomology.ProjectiveLine.ConstantLineFormula` for sources.
-/

@[expose] public section

noncomputable section

namespace New.Variety

open CategoryTheory Function AddMonoidAlgebra Period MonoidalCategory PadicTest NNRat
open CommAlgCat hiding of

/-- The objectwise tensor product of two functors with flat values has flat values. -/
instance {C : Type 1} [Category C] {F A : AbFunctor C} [HasFlatValues F] [HasFlatValues A] :
    HasFlatValues (abTensor F A) := by
  refine ⟨fun c ↦ ?_⟩
  -- The field `HasFlatValues.flat` is not an instance, so the two facts are stated here.
  have h_flat_F : Module.Flat ℤ (F.obj c) := HasFlatValues.flat c
  have h_flat_A : Module.Flat ℤ (A.obj c) := HasFlatValues.flat c
  exact .instTensorProduct

namespace PerfectLine

variable {p : ℕ} [ThePrime p]
  (χ : Multiplicative ℚ →* OFlat) {S : Type} [AddCommMonoid S]
  (f : S →+ ℚ) (g : ℚ≥0 →+ ℚ) {b b' : CommAlg OFlat} (a : ULift.{1} Bool)
  (X : PadicTest ⥤ Type 1 := onePointFunctor PadicTest)

/-! ### The discs, the torus and the gluing map -/

/-- For an additive commutative monoid S, the monoid algebra O^♭[S], as a commutative
O^♭-algebra. -/
abbrev monoidAlg (S : Type) [AddCommMonoid S] : CommAlgCat OFlat := CommAlgCat.of OFlat OFlat[S]

/-- For a character χ of ℚ with values in O^♭ and an additive map f: S → ℚ, the O^♭-algebra
endomorphism T^s ↦ χ(f(s)) T^s of O^♭[S]. -/
def charTwist : monoidAlg S ⟶ monoidAlg S :=
  ofHom (lift OFlat OFlat[S] S
    ((algebraMap OFlat OFlat[S]).toMonoidHom.comp (χ.comp f.toMultiplicative) * of OFlat S))

/-- For an additive map g: ℚ≥0 → ℚ, the map of monoid algebras O^♭[ℚ≥0] → O^♭[ℚ] over O^♭
sending T^a to T^{g(a)}. -/
abbrev discToTorus : monoidAlg ℚ≥0 ⟶ monoidAlg ℚ := ofHom (mapDomainAlgHom OFlat OFlat g)

/-- Evaluation at T = 0: the O^♭-algebra map from O^♭[ℚ_{≥0}] to b sending T^0 to 1 and T^a to 0
for a > 0. -/
abbrev evalZero (b : CommAlgCat OFlat) : monoidAlg ℚ≥0 ⟶ b :=
  ofHom (lift OFlat b ℚ≥0 ⟨⟨fun s ↦ if s = 1 then 1 else 0, ite_eq_left rfl⟩, by aesop⟩)

variable (B : ULift.{1} Bool → CommAlg OFlat)
  (ψ : CommAlg OFlat ⥤ CommAlg OFlat := 𝟭 (CommAlg OFlat))

/-- The family of two `O^♭`-algebras: the ring `O^♭[ℚ]` of the perfect torus at the index `true`,
and the ring `O^♭` of a point at the index `false`. -/
def pointOrTorus : ULift.{1} Bool → CommAlg OFlat
  | ⟨true⟩ => monoidAlg ℚ
  | ⟨false⟩ => CommAlgCat.of OFlat OFlat



/-- For O^♭-algebras B_i indexed by Bool and an endofunctor ψ of O^♭-algebras (default the
identity), the functor S ↦ ⊔_i Hom(ψ(B_i), S^♭) on p-adic tests. -/
abbrev tiltPointsSum : PadicTest ⥤ Type 1 := sigma fun a ↦ tilt ⋙ reprBy (ψ (B a))

/-- Two affine lines with all roots of the coordinate: for an endofunctor ψ of O^♭-algebras (default
the identity), the disjoint union of two copies of the functor of points of ψ(O^♭[ℚ_{≥0}]) in the
tilts of p-adic tests. -/
abbrev twoDiscs : PadicTest ⥤ Type 1 := tiltPointsSum (fun _ ↦ monoidAlg ℚ≥0) ψ

/-- The map ℤ[torus ⊔ point] → ℤ[two discs] sending a point t of the torus to t⁻¹ in the disc
`false` minus t in the disc `true`, and the point to the origin of the disc `false`. -/
abbrev gluing : freeAb (tiltPointsSum pointOrTorus ψ) ⟶ freeAb (twoDiscs ψ) :=
  freeAb.desc
    (fun
      | _, ⟨⟨true⟩, t⟩ =>
        .of ⟨⟨false⟩, ⟨ψ.map (discToTorus (-coeHom)) ≫ t.down⟩⟩ -
          .of ⟨⟨true⟩, ⟨ψ.map (discToTorus coeHom) ≫ t.down⟩⟩
      | _, ⟨⟨false⟩, t⟩ =>
        FreeAddCommGroup.of ⟨⟨false⟩, ⟨ψ.map (evalZero (pointOrTorus { down := false })) ≫ t.down⟩⟩)
    (by bound)

/-- The generator of `ℤ[torus ⊔ point]` at `A` given by a point `t` of the torus. -/
private def ofTorus {ψ : CommAlg OFlat ⥤ CommAlg OFlat} {A : PadicTest}
    (t : ψ (monoidAlg ℚ) ⟶ tilt A) : (freeAb (tiltPointsSum pointOrTorus ψ)).obj A :=
  FreeAddCommGroup.of ⟨⟨true⟩, ⟨t⟩⟩

/-- The generator of `ℤ[torus ⊔ point]` at `A` given by a point `t` of the point summand. -/
private def ofPoint {ψ : CommAlg OFlat ⥤ CommAlg OFlat} {A : PadicTest}
    (t : ψ (CommAlgCat.of OFlat OFlat) ⟶ tilt A) :
    (freeAb (tiltPointsSum pointOrTorus ψ)).obj A :=
  FreeAddCommGroup.of ⟨⟨false⟩, ⟨t⟩⟩

/-- The generator of `ℤ[two discs]` at `A` given by a point `t` of the disc with index `b`. -/
private def ofDisc {ψ : CommAlg OFlat ⥤ CommAlg OFlat} {A : PadicTest}
    (b : ULift.{1} Bool) (t : ψ (monoidAlg ℚ≥0) ⟶ tilt A) : (freeAb (twoDiscs ψ)).obj A :=
  FreeAddCommGroup.of ⟨b, ⟨t⟩⟩

/-- The gluing map sends the generator of a point `t` of the torus to the generator of `t⁻¹` in the
disc `false` minus the generator of `t` in the disc `true`. -/
private lemma gluing_ofTorus (ψ : CommAlg OFlat ⥤ CommAlg OFlat) (A : PadicTest)
    (t : ψ (monoidAlg ℚ) ⟶ tilt A) :
    (gluing ψ).app A (ofTorus t) =
      ofDisc ⟨false⟩ (ψ.map (discToTorus (-coeHom)) ≫ t) -
        ofDisc ⟨true⟩ (ψ.map (discToTorus coeHom) ≫ t) :=
  freeAb.desc_of (Y := tiltPointsSum pointOrTorus ψ) _ _ A ⟨⟨true⟩, ⟨t⟩⟩

/-- The gluing map sends the generator of a point `t` of the point summand to the generator of the
point `ψ.map (evalZero _) ≫ t` of the disc `false`. -/
private lemma gluing_ofPoint (ψ : CommAlg OFlat ⥤ CommAlg OFlat) (A : PadicTest)
    (t : ψ (CommAlgCat.of OFlat OFlat) ⟶ tilt A) :
    (gluing ψ).app A (ofPoint t) =
      ofDisc ⟨false⟩ (ψ.map (evalZero (CommAlgCat.of OFlat OFlat)) ≫ t) :=
  freeAb.desc_of (Y := tiltPointsSum pointOrTorus ψ) _ _ A ⟨⟨false⟩, ⟨t⟩⟩

/-- Evaluation at `T = 0` into `b`, followed by an `O^♭`-algebra map `g : b → b'`, is evaluation at
`T = 0` into `b'`. -/
@[simp]
lemma evalZero_comp (g : b ⟶ b') : evalZero b ≫ g = evalZero b' := by aesop

variable {B : ULift.{1} Bool → CommAlg OFlat} (Δ : ∀ b : ULift.{1, 0} Bool, B b ⟶ B b)
  {N : ModuleCat OFlat}

/-! ### Origins, the operator 1 − Δ, and injectivity of the gluing map -/

/-- For a set-valued functor X on p-adic tests (by default the point), the morphism
ℤ[X] → ℤ[two discs] sending every point to the origin T = 0 of the disc with index a. -/
abbrev origin : freeAb X ⟶ freeAb twoDiscs :=
  freeAb.desc (fun _ _ ↦ FreeAddCommGroup.of ⟨a, ⟨evalZero _⟩⟩) fun _ _ _ _ ↦ by
    congr
    simp

/-- The map ℤ[Hom(B_true, S^♭) ⊔ Hom(B_false, S^♭)] → ℤ[Hom(B_true, S^♭)] that keeps the points
of the first part and sends those of the second to 0. -/
abbrev projFirst : freeAb (tiltPointsSum B) ⟶ freeAb (tilt ⋙ reprBy (B ⟨true⟩)) :=
  freeAb.desc (fun | _, ⟨⟨true⟩, t⟩ => FreeAddCommGroup.of t | _, ⟨⟨false⟩, _⟩ => 0) (by bound)

/-- The projection kills a generator of the false summand. -/
lemma projFirst_false (c : PadicTest)
    (t : (tilt ⋙ reprBy (B ⟨false⟩)).obj c) :
    ((projFirst (B := B)).app c).hom (.of (⟨⟨false⟩, t⟩ : (tiltPointsSum B).obj c)) = 0 :=
  freeAb.desc_of ..

/-- The projection preserves a generator of the true summand. -/
lemma projFirst_true (c : PadicTest)
    (t : (tilt ⋙ reprBy (B ⟨true⟩)).obj c) :
    ((projFirst (B := B)).app c).hom (.of (⟨⟨true⟩, t⟩ : (tiltPointsSum B).obj c)) = .of t :=
  freeAb.desc_of ..

section ProjFirstComp

variable {F : AbFunctor PadicTest} (φ : freeAb (tilt ⋙ reprBy (B ⟨true⟩)) ⟶ F) (c : PadicTest)

/-- Precomposing a morphism `φ` with `projFirst` kills a generator of the false summand. -/
lemma projFirst_comp_false (t : (tilt ⋙ reprBy (B ⟨false⟩)).obj c) :
    ((projFirst (B := B) ≫ φ).app c).hom (.of (⟨⟨false⟩, t⟩ : (tiltPointsSum B).obj c)) = 0 :=
  (congrArg (φ.app c).hom (projFirst_false c t)).trans (map_zero _)

/-- Precomposing a morphism `φ` with `projFirst` evaluates on a generator of the true summand by
applying `φ`. -/
lemma projFirst_comp_true (t : (tilt ⋙ reprBy (B ⟨true⟩)).obj c) :
    ((projFirst (B := B) ≫ φ).app c).hom (.of (⟨⟨true⟩, t⟩ : (tiltPointsSum B).obj c)) =
      (φ.app c).hom (.of t) :=
  congrArg (φ.app c).hom (projFirst_true c t)

end ProjFirstComp

/-- For endomorphisms Δ_b of the O^♭-algebras B_b, the endomorphism 1 − Δ of the functor S ↦
ℤ[⊔_b Hom(B_b, S^♭)], sending [x] to [x] − [x∘Δ_b]. -/
abbrev oneSub : freeAb (tiltPointsSum B) ⟶ freeAb (tiltPointsSum B) :=
  freeAb.desc (fun _ x ↦ .of x - .of ⟨x.1, ⟨Δ x.1 ≫ x.2.down⟩⟩) (by bound)

/-- Twisting `O^♭[ℚ≥0]` by `charTwist χ g` and then evaluating at `T = 0` is the evaluation at
`T = 0`. -/
@[simp]
lemma charTwist_comp_evalZero : charTwist χ g ≫ evalZero b = evalZero b := by
  ext
  simp_all [charTwist]

/-- For an additive map `g : ℚ≥0 → ℚ`, twisting `O^♭[ℚ≥0]` by `χ ∘ g` and then sending `T^a` to
`T^{g(a)}` is the same as first sending `T^a` to `T^{g(a)}` and then twisting `O^♭[ℚ]` by `χ`. -/
@[reassoc]
lemma charTwist_comp_discToTorus :
    charTwist χ g ≫ discToTorus g = discToTorus g ≫ charTwist χ (AddMonoidHom.id ℚ) := by
  ext
  simp [charTwist]

/-- The endomorphism `T^s ↦ χ(s) T^s` of the ring of the torus, and the identity of the ring of
the point. -/
def pointOrTorusTwist : ∀ i : ULift.{1} Bool, pointOrTorus i ⟶ pointOrTorus i
  | ⟨true⟩ => charTwist χ (AddMonoidHom.id ℚ)
  | ⟨false⟩ => 𝟙 (pointOrTorus ⟨false⟩)

/-- The endomorphism `T^s ↦ χ(s) T^s` of the ring of the disc `true`, and `T^s ↦ χ(-s) T^s` of
the ring of the disc `false`. -/
def discTwist : ULift.{1} Bool → (monoidAlg ℚ≥0 ⟶ monoidAlg ℚ≥0)
  | ⟨true⟩ => charTwist χ coeHom
  | ⟨false⟩ => charTwist χ (-coeHom)

/-- The twist of either disc fixes the evaluation at `T = 0`. -/
lemma discTwist_comp_evalZero : discTwist χ a ≫ evalZero b = evalZero b := by
  rcases a with ⟨_ | _⟩ <;> simp only [discTwist, charTwist_comp_evalZero]

/-- The operator `1 - Δ` for the twist `pointOrTorusTwist χ` sends the generator of a point `t`
of the point summand to `ofPoint t - ofPoint t`, that is, to `0`, since that twist is the identity
there. -/
private lemma oneSub_ofPoint (A : PadicTest) (t : CommAlgCat.of OFlat OFlat ⟶ tilt A) :
    (oneSub (pointOrTorusTwist χ)).app A (ofPoint (ψ := 𝟭 _) t) =
      ofPoint (ψ := 𝟭 _) t - ofPoint (ψ := 𝟭 _) t :=
  (freeAb.desc_of (Y := tiltPointsSum pointOrTorus) _ _ A ⟨⟨false⟩, ⟨t⟩⟩).trans (by
    change ofPoint (ψ := 𝟭 _) t - ofPoint (ψ := 𝟭 _) (𝟙 _ ≫ t) = _
    rw [Category.id_comp])

/-- The operator `1 - Δ` for the twist `discTwist χ` sends the generator of a point `t` of the disc
`b` to the generator of `t` minus that of `discTwist χ b ≫ t`. -/
private lemma oneSub_ofDisc (A : PadicTest) (b : ULift.{1} Bool) (t : monoidAlg ℚ≥0 ⟶ tilt A) :
    (oneSub (discTwist χ)).app A (ofDisc (ψ := 𝟭 _) b t) =
      ofDisc (ψ := 𝟭 _) b t - ofDisc (ψ := 𝟭 _) b (discTwist χ b ≫ t) :=
  freeAb.desc_of (Y := twoDiscs) _ _ A ⟨b, ⟨t⟩⟩

/-- The twist fixes the origin of either disc, so the operator one minus the twist kills it. -/
lemma origin_comp_oneSub_discTwist_eq_zero :
    origin a ≫ oneSub (discTwist χ) = 0 := by
  refine freeAb.hom_ext fun c x ↦ ?_
  have ho : (origin a).app c (.of x) = ofDisc (ψ := 𝟭 _) a (evalZero (tilt.obj c)) :=
    freeAb.desc_of ..
  change (oneSub (discTwist χ)).app c ((origin a).app c (.of x)) = 0
  rw [ho, oneSub_ofDisc, discTwist_comp_evalZero, sub_self]

/-- The gluing map commutes with the operators `1 - Δ`, where `Δ` is the twist by `χ` on the
torus and on the two discs, and the identity on the point. -/
lemma oneSub_comp_gluing :
    oneSub (pointOrTorusTwist χ) ≫ gluing = gluing ≫ oneSub (discTwist χ) := by
  -- Check on generators: `charTwist` fixes evaluation at `0` (the point) and is compatible with the
  -- inclusions of the rings of the two discs in the ring of the torus.
  apply freeAb.hom_ext
  rintro A ⟨⟨_ | _⟩, ⟨t⟩⟩
  · let t' : CommAlgCat.of OFlat OFlat ⟶ tilt A := t
    change gluing.app A ((oneSub (pointOrTorusTwist χ)).app A (ofPoint (ψ := 𝟭 _) t')) =
      (oneSub (discTwist χ)).app A (gluing.app A (ofPoint (ψ := 𝟭 _) t'))
    simp [gluing_ofPoint, oneSub_ofPoint, oneSub_ofDisc, discTwist_comp_evalZero]
  · -- On a point of the torus both sides are the same four terms, grouped in two ways.
    let t' : monoidAlg ℚ ⟶ tilt A := t
    change gluing.app A ((oneSub (pointOrTorusTwist χ)).app A (ofTorus (ψ := 𝟭 _) t')) =
      (oneSub (discTwist χ)).app A (gluing.app A (ofTorus (ψ := 𝟭 _) t'))
    have h_torus : (oneSub (pointOrTorusTwist χ)).app A (ofTorus (ψ := 𝟭 _) t') =
        ofTorus (ψ := 𝟭 _) t' - ofTorus (ψ := 𝟭 _) (charTwist χ (AddMonoidHom.id ℚ) ≫ t') :=
      freeAb.desc_of (Y := tiltPointsSum pointOrTorus) _ _ A ⟨⟨true⟩, ⟨t'⟩⟩
    simp [gluing_ofTorus, h_torus, oneSub_ofDisc, discTwist,
      charTwist_comp_discToTorus_assoc]
    exact sub_sub_sub_comm ..

/-- The gluing map is a monomorphism: on each test it has a retraction. -/
instance : Mono gluing := by
  -- Two maps out of the ring of the torus that agree on `T ^ |s|` agree on `T ^ s`: the exponents
  -- where they agree form a subgroup.
  have h_epi : Epi (discToTorus coeHom) := by
    refine ⟨fun x y h_comp ↦ hom_ext (algHom_ext' (MonoidHom.ext fun s ↦ ?_) (by ext))⟩
    refine mabs_mem_iff (H := MonoidHom.eqLocus ..).mp ?_
    change x (single s.nnabs (1 : OFlat)) = y (single s.nnabs (1 : OFlat))
    simpa using congrArg (fun φ ↦ φ (single s.nnabs (1 : OFlat))) h_comp
  -- On each test `gluing` has a retraction: a point of the disc `false` goes to the point `∗`; a
  -- point of the disc `true` goes to `∗ - t` if it comes from a point `t` of the torus (unique by
  -- `h_epi`), and to `∗` otherwise.
  refine (NatTrans.mono_iff_mono_app _).mpr fun c ↦ ?_
  let r : (freeAb twoDiscs).obj c ⟶ (freeAb (tiltPointsSum pointOrTorus)).obj c :=
    AddCommGrpCat.ofHom (FreeAddCommGroup.lift fun x ↦
      ofPoint (ψ := 𝟭 _) structureMap -
        cond x.1.down (extend (fun s : monoidAlg ℚ ⟶ tilt c ↦ discToTorus coeHom ≫ s)
          (fun s ↦ ofTorus (ψ := 𝟭 _) s) 0 x.2.down) 0)
  have hr (b : ULift.{1} Bool) (t : monoidAlg ℚ≥0 ⟶ tilt c) :
      r (ofDisc (ψ := 𝟭 _) b t) = ofPoint (ψ := 𝟭 _) structureMap -
        cond b.down (extend (fun s : monoidAlg ℚ ⟶ tilt c ↦ discToTorus coeHom ≫ s)
          (fun s ↦ ofTorus (ψ := 𝟭 _) s) 0 t) 0 :=
    FreeAddCommGroup.lift_apply_of _ _
  refine SplitMono.mono ⟨r, AddCommGrpCat.hom_ext (FreeAddCommGroup.lift_ext _ _ fun x ↦ ?_)⟩
  rcases x with ⟨⟨_ | _⟩, ⟨t⟩⟩
  · -- Over the point, a point is an algebra map out of `O^♭`, so it is the structure map.
    let t' : CommAlgCat.of OFlat OFlat ⟶ tilt c := t
    have ht : t' = structureMap := by ext
    change r (gluing.app c (ofPoint (ψ := 𝟭 _) t')) = ofPoint (ψ := 𝟭 _) t'
    simp [gluing_ofPoint, hr, ht]
  · let t' : monoidAlg ℚ ⟶ tilt c := t
    change r (gluing.app c (ofTorus (ψ := 𝟭 _) t')) = ofTorus (ψ := 𝟭 _) t'
    simp [gluing_ofTorus, hr, Injective.extend_apply h_epi.left_cancellation]

open Abelian.Ext TensorProduct LinearEquiv H Comparison

/-- For a test `c` and a perfect `O^♭`-algebra `b`, the algebra `c^♭ ⊗ b` is a perfect ring. -/
lemma perfectRing_tensorLeft_tilt (c : PadicTest) (b : CommAlg OFlat) (hb : PerfectRing b p) :
    PerfectRing ((tensorLeft (tilt c)) b) p :=
  perfectRing_tensor natCast_eq_zero_of_algebra_oFlat ⟨tilt c, c.isPerfectTorsionFree_tilt.1⟩
    ⟨b, hb⟩

/-- If the coefficient functor `G = – ⊗ N` is acyclic on perfect `O^♭`-algebras (for b perfect,
Hom(b, –^♭) has cohomology G(b) in degree 0 and none above), then `ℤ[⊔_b Hom(ψ(B_b), –^♭)]` has no
cohomology in positive degree with coefficients in `S ↦ G(S^♭)`, for `O^♭`-algebras `B_b` indexed by
`Bool` and an endofunctor `ψ` with the `ψ(B_b)` perfect. -/
lemma subsingleton_H_freeAb_tiltPointsSum
    (h_acyclic : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff N)))
    (B : ULift.{1} Bool → CommAlg OFlat) (ψ : CommAlg OFlat ⥤ CommAlg OFlat)
    (h_perf : ∀ b : ULift.{1} Bool, PerfectRing (ψ (B b)) p) (n : ℕ) :
    Subsingleton (H (freeAb (tiltPointsSum B ψ)) (tilt ⋙ moduleCoeff (tensorCoeff N)) (n + 1)) := by
  -- Each part has no cohomology in positive degree, and cohomology turns the disjoint union into a
  -- product.
  have h_part (b : ULift.{1} Bool) (m : ℕ) :
      Subsingleton (H (freeAb (tilt ⋙ reprBy (ψ (B b))))
        (tilt ⋙ moduleCoeff (tensorCoeff N)) (m + 1)) :=
    (isBijective_reprBy_iff.1 (h_acyclic (ψ (B b)))).2 m
  exact (sigma_bijective ..).injective.subsingleton

/-- For `O^♭`-algebras `B_b` indexed by `Bool` and an endofunctor `ψ` of `O^♭`-algebras such that
the `ψ(B_b)` are perfect rings, the functor `ℤ[⊔_b Hom(ψ(B_b), –^♭)]` has flat base change. -/
lemma hasFlatBaseChange_freeAb_tiltPointsSum (B : ULift.{1} Bool → CommAlg OFlat)
    (ψ : CommAlg OFlat ⥤ CommAlg OFlat) (h_perf : ∀ b : ULift.{1} Bool, PerfectRing (ψ (B b)) p) :
    HasFlatBaseChange (freeAb (tiltPointsSum B ψ)) := by
  -- `M ⊗ –` commutes with the finite product, and each part is representable by a perfect
  -- algebra, so it has flat base change.
  intro S T M instS instT instAlg instM instSM instTM instTower instFlat Φ n
  let e : M ⊗[S] H (freeAb (tiltPointsSum B ψ)) (moduleCoeff Φ) n ≃ₗ[S]
      ∀ b : ULift.{1} Bool, M ⊗[S] H (freeAb (tilt ⋙ reprBy (ψ (B b)))) (moduleCoeff Φ) n :=
    (ofBijective (.pi fun _ ↦ mapₗ ..) (sigma_bijective ..)).lTensor M ≪≫ₗ piRight ..
  refine (bijective_iff_of_comm_sq (fun x ↦ ?_) e.bijective (sigma_bijective ..)).2
    (.piMap fun _ ↦ hasFlatBaseChange_of_iso_reprBy homTiltIso.symm ..)
  induction x with
  | tmul m y => simp [e, mapₗ, map_push, funext_iff]
  | add x y _ _ => simp_all [funext_iff]

/-- The projection of a pair `(y₀, y₁)` of elements of `O^♭[ℚ≥0]` to `y₀` (for `false`) or to
`y₁` (for `true`). -/
private def pairProj (b : Bool) :
    ModuleCat.of OFlat (monoidAlg ℚ≥0 × monoidAlg ℚ≥0) ⟶ ModuleCat.of OFlat (monoidAlg ℚ≥0) :=
  ModuleCat.ofHom (cond b (.snd ..) (.fst ..))

/-- The `O^♭`-linear maps that describe the gluing map in degree `0`. A pair `(y₀, y₁)` of
elements of `O^♭[ℚ≥0]` goes to the value `y₀(0)` in the ring `O^♭` of the point, and to
`y₀(T⁻¹) - y₁(T)` in the ring `O^♭[ℚ]` of the torus. -/
private def glueLinear : ∀ b : ULift.{1} Bool,
    ModuleCat.of OFlat (monoidAlg ℚ≥0 × monoidAlg ℚ≥0) ⟶
      (asModules (𝟭 (CommAlg OFlat))) (pointOrTorus b)
  | ⟨false⟩ => pairProj false ≫ (asModules (𝟭 (CommAlg OFlat))).map (evalZero _)
  | ⟨true⟩ =>
    pairProj false ≫ (asModules (𝟭 (CommAlg OFlat))).map (discToTorus (-coeHom)) -
      pairProj true ≫ (asModules (𝟭 (CommAlg OFlat))).map (discToTorus coeHom)

/-- The map `(y₀, y₁) ↦ (y₀(0), y₀(T⁻¹) - y₁(T))` from pairs of elements of `O^♭[ℚ≥0]` to pairs
in `O^♭ × O^♭[ℚ]` is bijective. -/
private lemma bijective_glueLinear :
    Bijective fun x : monoidAlg ℚ≥0 × monoidAlg ℚ≥0 ↦
      (glueLinear ⟨false⟩ x, glueLinear ⟨true⟩ x) := by
  -- The inverse sends `(a, w)` to `(a + w₋, a - w₊)`, where `w₊` and `w₋(T⁻¹)` are the parts of
  -- `w` of exponent `≥ 0` and `< 0`.
  have {B : Type} [CommRing B] [Algebra OFlat B] :
      ZeroHomClass (OFlat[ℚ≥0] →ₐ[OFlat] B) OFlat[ℚ≥0] B :=
    RingHomClass.toAddMonoidHomClass.toZeroHomClass
  let split : (ℚ →₀ OFlat) →ₗ[OFlat] OFlat[ℚ≥0] × OFlat[ℚ≥0] :=
    Finsupp.linearCombination OFlat fun t : ℚ ↦
      if 0 ≤ t then (0, -single t.toNNRat 1) else (single (-t).toNNRat 1, 0)
  let glueInv : OFlat × OFlat[ℚ] →ₗ[OFlat] OFlat[ℚ≥0] × OFlat[ℚ≥0] :=
    .coprod (Algebra.linearMap OFlat _) (split ∘ₗ (coeffLinearEquiv OFlat).toLinearMap)
  refine (ofLinearMap (.prod (glueLinear ⟨false⟩).hom (glueLinear ⟨true⟩).hom) glueInv
    ?glue_comp_inv ?inv_comp_glue : (OFlat[ℚ≥0] × OFlat[ℚ≥0]) ≃ₗ[OFlat] OFlat × OFlat[ℚ]).bijective
  · -- The gluing maps after the inverse are the identity of `O^♭ × O^♭[ℚ]`: check it on `1` and on
    -- the monomials `T^t`, whose image under the inverse depends on the sign of `t`.
    dsimp +zetaDelta [glueLinear, pairProj, pointOrTorus, Bool.cond_false]
    ext : 3
    · simp
    · simp
    · simp
      split_ifs
      · simp_all [Rat.coe_toNNRat, ← single_neg]
      · simp_all [le_of_lt, Rat.coe_toNNRat]
  · -- The inverse after the gluing maps is the identity of `O^♭[ℚ≥0] × O^♭[ℚ≥0]`: check it on the
    -- monomials of each factor; for `T^a` in the first factor the case `a = 0` is done separately.
    dsimp +zetaDelta [glueLinear, pairProj, pointOrTorus, Bool.cond_true]
    ext : 3
    · simp
      split_ifs
      · simp_all [← one_def, Prod.ext_iff]
      · simp_all
    · simp

/-- The ring `O^♭[ℚ≥0]` is perfect of characteristic `p`. -/
lemma perfectRing_monoidAlg_nnrat : PerfectRing (monoidAlg ℚ≥0) p := by
  simp [perfectRing_monoidAlgebra]

/-- Each ring of the family `pointOrTorus` is perfect of characteristic `p`. -/
lemma perfectRing_pointOrTorus (b : ULift.{1} Bool) : PerfectRing (pointOrTorus b) p := by
  rcases b with ⟨_ | _⟩
  · exact instPerfectRingOFlat
  · exact perfectRing_monoidAlgebra ℚ

/-- For a test `c`, the target `ℤ[two discs]` of the gluing map formed with the algebras `c^♭ ⊗ B`
has flat base change. -/
lemma hasFlatBaseChange_freeAb_twoDiscs (c : PadicTest) :
    HasFlatBaseChange (freeAb (twoDiscs (tensorLeft (tilt c)))) :=
  hasFlatBaseChange_freeAb_tiltPointsSum _ _ fun _ ↦
    perfectRing_tensorLeft_tilt c _ perfectRing_monoidAlg_nnrat

/-- For a test `c`, the source `ℤ[torus ⊔ point]` of the gluing map formed with the algebras
`c^♭ ⊗ B` has flat base change. -/
lemma hasFlatBaseChange_freeAb_tiltPointsSum_pointOrTorus (c : PadicTest) :
    HasFlatBaseChange (freeAb (tiltPointsSum pointOrTorus (tensorLeft (tilt c)))) :=
  hasFlatBaseChange_freeAb_tiltPointsSum _ _ fun b ↦
    perfectRing_tensorLeft_tilt c _ (perfectRing_pointOrTorus b)

/-- The coefficient functor `Y ↦ (c^♭ ⊗ Y) ⊗ N` on `O^♭`-modules. -/
private abbrev tensorCoeffOnMod (c : PadicTest) (N : ModuleCat OFlat) :
    AbFunctor (ModuleCat OFlat) :=
  tensorWith (S := OFlat) OFlat (tilt c) ⋙ moduleCoeff (tensorRight N)

/-- The section of `moduleCoeff (tensorCoeff N)` attached to `x : tensorCoeffOnMod c N Y` by
linear maps `f b` from `Y` to the rings `A b`. -/
private def sectionOfMaps (c : PadicTest) {Y : ModuleCat OFlat}
    (A : ULift.{1} Bool → CommAlg OFlat)
    (f : ∀ b, Y ⟶ asModules (𝟭 (CommAlg OFlat)) (A b)) (x : tensorCoeffOnMod c N Y) :
    freeAb (tiltPointsSum A (tensorLeft (tilt c))) ⟶ tilt ⋙ moduleCoeff (tensorCoeff N) :=
  freeAb.desc (fun _ t ↦
      (moduleCoeff (tensorCoeff N)).map t.snd.down ((tensorCoeffOnMod c N).map (f t.fst) x))
    (by solve_by_elim [(moduleCoeff (tensorCoeff N)).map_comp_apply])

/-- Pulling `sectionOfMaps c _ (fun b ↦ pairProj b.down) x` back along `gluing` gives
`sectionOfMaps c pointOrTorus glueLinear x`. -/
private lemma gluing_comp_sectionOfMaps (c : PadicTest)
    (x : tensorCoeffOnMod c N (ModuleCat.of OFlat (monoidAlg ℚ≥0 × monoidAlg ℚ≥0))) :
    gluing (tensorLeft (tilt c)) ≫
        sectionOfMaps c (fun _ ↦ monoidAlg ℚ≥0) (fun b ↦ pairProj b.down) x =
      sectionOfMaps c pointOrTorus glueLinear x := by
  let G : AbFunctor (CommAlg OFlat) := moduleCoeff (tensorCoeff N)
  let ψc : CommAlg OFlat ⥤ CommAlg OFlat := tensorLeft (tilt c)
  let L : CommAlg OFlat ⥤ ModuleCat OFlat := asModules (𝟭 (CommAlg OFlat))
  let U : AbFunctor (ModuleCat OFlat) := tensorCoeffOnMod c N
  -- `G (ψc b)` and `U (L b)` are the same module `(c^♭ ⊗ b) ⊗ N`, with the same maps.
  have h_GU {b b' : CommAlg OFlat} (g : b ⟶ b') : G.map (ψc.map g) = U.map (L.map g) := rfl
  apply freeAb.hom_ext
  rintro A ⟨b, ⟨t⟩⟩
  have h_section {B : ULift.{1} Bool → CommAlg OFlat}
      (f : ∀ b, ModuleCat.of OFlat (monoidAlg ℚ≥0 × monoidAlg ℚ≥0) ⟶ L (B b))
      (b : ULift.{1} Bool) (s : ψc (B b) ⟶ tilt A) :
      (sectionOfMaps c B f x).app A (FreeAddCommGroup.of ⟨b, ⟨s⟩⟩) = G.map s (U.map (f b) x) :=
    freeAb.desc_of (Y := tiltPointsSum B ψc) _ _ A ⟨b, ⟨s⟩⟩
  rcases b with ⟨_ | _⟩
  · let t' : ψc (CommAlgCat.of OFlat OFlat) ⟶ tilt A := t
    change (sectionOfMaps c _ (fun b ↦ pairProj b.down) x).app A
        ((gluing ψc).app A (ofPoint t')) =
      (sectionOfMaps c pointOrTorus glueLinear x).app A (ofPoint t')
    rw [gluing_ofPoint, ofDisc, h_section, ofPoint, h_section, G.map_comp, h_GU]
    change G.map t' (U.map (L.map (evalZero (CommAlgCat.of OFlat OFlat)))
        (U.map (pairProj false) x)) =
      G.map t' (U.map (pairProj false ≫ L.map (evalZero (CommAlgCat.of OFlat OFlat))) x)
    rw [U.map_comp]
    rfl
  · let t' : ψc (monoidAlg ℚ) ⟶ tilt A := t
    change (sectionOfMaps c _ (fun b ↦ pairProj b.down) x).app A
        ((gluing ψc).app A (ofTorus t')) =
      (sectionOfMaps c pointOrTorus glueLinear x).app A (ofTorus t')
    rw [gluing_ofTorus, map_sub, ofDisc, ofDisc, h_section, h_section, ofTorus, h_section,
      G.map_comp, G.map_comp, h_GU, h_GU]
    change G.map t' (U.map (L.map (discToTorus (-coeHom))) (U.map (pairProj false) x)) -
        G.map t' (U.map (L.map (discToTorus coeHom)) (U.map (pairProj true) x)) =
      G.map t' (U.map (pairProj false ≫ L.map (discToTorus (-coeHom)) -
        pairProj true ≫ L.map (discToTorus coeHom)) x)
    rw [U.map_sub, U.map_comp, U.map_comp]
    exact (map_sub (G.map t').hom _ _).symm

/-- For a pair of perfect algebras the degree-zero sections are the product of the sections of
the two represented functors. If the maps from `Y` identify it with the product of the underlying
modules, then tensoring preserves that identification and `sectionOfMaps` gives all the
degree-zero classes. -/
private lemma bijective_mk₀_sectionOfMaps (c : PadicTest)
    (h_acyclic : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff N)))
    {Y : ModuleCat OFlat} (A : ULift.{1} Bool → CommAlg OFlat)
    (hA : ∀ b, PerfectRing (A b) p)
    (f : ∀ b, Y ⟶ asModules (𝟭 (CommAlg OFlat)) (A b))
    (hf : Bijective fun x ↦ (f ⟨false⟩ x, f ⟨true⟩ x)) :
    Bijective (mk₀ ∘ sectionOfMaps (N := N) c A f) := by
  let G : AbFunctor (CommAlg OFlat) := moduleCoeff (tensorCoeff N)
  let ψc : CommAlg OFlat ⥤ CommAlg OFlat := tensorLeft (tilt c)
  let U : AbFunctor (ModuleCat OFlat) := tensorCoeffOnMod c N
  have h_perf (b : ULift.{1} Bool) : PerfectRing (ψc (A b)) p :=
    perfectRing_tensorLeft_tilt c (A b) (hA b)
  have h_zero (b : ULift.{1} Bool) :
      Bijective ((Comparison.restrict tilt G).homOfValue (𝟙 (tilt ⋙ reprBy (ψc (A b))))) :=
    (isBijective_reprBy_iff.1 (h_acyclic (ψc (A b)))).1
  have h_prod : Bijective fun (x : U Y) b ↦ U.map (f b) x := by
    have h_pair : Bijective fun x : U Y ↦ (U.map (f ⟨false⟩) x, U.map (f ⟨true⟩) x) :=
      hf.map_prod (U ⋙ forget _)
    refine (bijective_iff_existsUnique _).2 fun y ↦ ?_
    simpa [funext_iff] using h_pair.existsUnique (y ⟨false⟩, y ⟨true⟩)
  refine (bijective_iff_of_comm_sq (fun _ ↦ ?_) (.comp (.piMap h_zero) h_prod)
    (sigma_bijective ..)).2 (.piMap fun _ ↦ mk₀_bijective ..)
  ext
  simpa [H.map] using congrArg _ freeAb.hom_ext

/-- Let `G` be the coefficient functor `b ↦ b ⊗ N` on `O^♭`-algebras, and assume it is acyclic on
perfect algebras: for every perfect `O^♭`-algebra b, the functor S ↦ Hom(b, S^♭) on p-adic tests has
cohomology `G(b)` in degree 0 with coefficients S ↦ G(S^♭). Then for every p-adic test `c`, the
gluing map ℤ[torus ⊔ point] → ℤ[two discs] is an equivalence for the coefficients S ↦ G(S^♭), that
is, it induces bijections on all Extⁿ. Here the discs are the points of c^♭ ⊗ O^♭[ℚ≥0] in tilts, and
the map sends t to t⁻¹ in disc `false` minus t in disc `true`, and the point to the origin of disc
`false`. -/
lemma isCohomEquiv_tensorCoeff_gluing (c : PadicTest)
    (h_acyclic : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff N))) :
    IsCohomEquiv (tilt ⋙ moduleCoeff (tensorCoeff N)) (gluing (tensorLeft (tilt c))) := by
  -- Source and target are sums of two functors `Hom(ψc (A b), –^♭)` with `ψc (A b)` perfect, so
  -- their cohomology is `∏ b, G (ψc (A b))`, in degree `0`. Both products are identified with
  -- `U Y = (c^♭ ⊗ Y) ⊗ N` for `Y` the module of pairs of elements of `monoidAlg ℚ≥0`, compatibly
  -- with `gluing`.
  let G : AbFunctor (CommAlg OFlat) := moduleCoeff (tensorCoeff N)
  let ψc : CommAlg OFlat ⥤ CommAlg OFlat := tensorLeft (tilt c)
  have h_perf_discs (_ : ULift.{1} Bool) : PerfectRing (monoidAlg ℚ≥0) p :=
    perfectRing_monoidAlg_nnrat
  rintro (_ | n)
  · -- In degree `0`, pulling the section `sectionOfMaps c _ (fun b ↦ pairProj b.down) x` back
    -- along `gluing` gives `sectionOfMaps c pointOrTorus glueLinear x`.
    have h_pullback :
        ⇑(H.map (tilt ⋙ G) (gluing ψc) 0) ∘ mk₀ ∘
            sectionOfMaps c (fun _ ↦ monoidAlg ℚ≥0) (fun b ↦ pairProj b.down) =
          mk₀ ∘ sectionOfMaps c pointOrTorus glueLinear := by
      ext x
      simpa [H.map] using congrArg mk₀ (gluing_comp_sectionOfMaps c x)
    have h_sections_discs :=
      bijective_mk₀_sectionOfMaps c h_acyclic _ h_perf_discs (fun b ↦ pairProj b.down) bijective_id
    refine (h_sections_discs.of_comp_iff _).1 ?_
    rw [h_pullback]
    exact bijective_mk₀_sectionOfMaps c h_acyclic pointOrTorus perfectRing_pointOrTorus
      glueLinear bijective_glueLinear
  · -- In positive degree both groups vanish.
    have h_vanish (A : ULift.{1} Bool → CommAlg OFlat) (hA : ∀ b, PerfectRing (A b) p) :
        Subsingleton (H (freeAb (tiltPointsSum A ψc)) (tilt ⋙ G) (n + 1)) :=
      subsingleton_H_freeAb_tiltPointsSum h_acyclic A ψc
        (fun b ↦ perfectRing_tensorLeft_tilt c (A b) (hA b)) n
    exact ⟨fun x y _ ↦ (h_vanish _ h_perf_discs).elim x y,
      fun y ↦ ⟨0, (h_vanish _ perfectRing_pointOrTorus).elim _ y⟩⟩

/-- For every test `c`, the gluing map formed with the algebras `c^♭ ⊗ B` induces bijections on
cohomology with coefficients in `genericCoeff`, the coefficients S ↦ S[1/p]. -/
lemma isCohomEquiv_gluing_generic (c : PadicTest) :
    IsCohomEquiv genericCoeff (gluing (tensorLeft (tilt c))) := by
  -- `isCohomEquiv_tensorCoeff_gluing` gives the claim for the coefficients `S ↦ S^♭ ⊗ N ⊗ 𝔪`, where
  -- `N = O^♭ ⊗_{A_inf} O_C` is killed by `p^♭` and `𝔪` is the maximal ideal of `O^♭`.
  -- `CoeffCompBijective.periodAlg_of_almostCoeff` lifts it to `ℂ_p ⊗ (O_C ⊗ W(S^♭))^`, which is
  -- `genericCoeff` by `exists_periodAlg_iso_genericAlg`.
  let α : freeAb (tiltPointsSum pointOrTorus (tensorLeft (tilt c))) ⟶
      𝟭 PadicTest ⋙ freeAb (twoDiscs (tensorLeft (tilt c))) :=
    gluing (tensorLeft (tilt c))
  have h_tilt : CoeffCompBijective (𝟙 (𝟭 _ ⋙ tilt)) α (almostCoeff (OFlat ⊗[Ainf] OC)) :=
    (coeffCompBijective_id_iff_restrict (.refl _)).2 (isCohomEquiv_tensorCoeff_gluing c
      (isAcyclicOnPerfect_almostCoeff isPeriodRingPair_OC.pFlat_smul_eq_zero)).bij
  have h_lift :
      CoeffCompBijective (𝟙 (𝟭 _ ⋙ tilt)) α (asModules (periodAlg OC) ⋙ tensorWith ℂ_[p] ℂ_[p]) :=
    .periodAlg_of_almostCoeff (hasFlatBaseChange_freeAb_twoDiscs c) isPeriodRingPair_OC
      (fun _ ↦ by apply hasFlatBaseChange_freeAb_tiltPointsSum_pointOrTorus c)
      isPerfectTorsionFree_tilt isPerfectTorsionFree_tilt h_tilt
  obtain ⟨θ, -⟩ := exists_periodAlg_iso_genericAlg (p := p)
  -- `by exact` delays elaborating `θ` until the expected type is known.
  exact ((coeffCompBijective_id_iff_restrict (by exact θ)).1 h_lift).eqv

/-- Base change of `O^♭`-algebras along the tilt of a `p`-adic test `c`. -/
private abbrev tiltTensorLeft (c : PadicTest) : CommAlg OFlat ⥤ CommAlg OFlat :=
  tensorLeft (tilt c)

/-- The natural map splitting a map out of `(c j)^♭ ⊗ B b` into its two restrictions to `(c j)^♭`
(via the full faithfulness of `tilt`) and to `B b`. -/
private noncomputable def sigmaTiltPointsHom {ι : Type 1} (c : ι → PadicTest)
    (B : ULift.{1} Bool → CommAlg OFlat) :
    (sigma fun j ↦ tiltPointsSum B (tiltTensorLeft (c j))) ⟶
      (sigma fun j ↦ reprBy (c j)) ⊗ tiltPointsSum B where
  app _ := ↾fun ⟨j, b, t⟩ ↦
    (⟨j, ⟨tilt.preimage (tensorInl ≫ t.down)⟩⟩, ⟨b, ⟨tensorInr ≫ t.down⟩⟩)
  naturality _ _ f := by
    ext ⟨j, b, t⟩
    have h_restrict : tilt.preimage ((tensorInl ≫ t.down) ≫ tilt.map f) =
        tilt.preimage (tensorInl ≫ t.down) ≫ f := by
      rw [Functor.preimage_comp, Functor.preimage_map]
    exact Prod.ext (Sigma.ext rfl (heq_of_eq (congrArg ULift.up h_restrict))) rfl

open Algebra.TensorProduct Functor in
/-- `sigmaTiltPointsHom c B` is componentwise bijective: a map out of `(c j)^♭ ⊗ B b` corresponds
uniquely to a pair of maps from `c j` and `B b`. -/
private lemma bijective_sigmaTiltPointsHom {ι : Type 1} (c : ι → PadicTest)
    (B : ULift.{1} Bool → CommAlg OFlat) (d : PadicTest) :
    Bijective ((sigmaTiltPointsHom c B).app d) := by
  -- The inverse sends a pair of maps to the induced map on the tensor product.
  let uInv : ((sigma fun j ↦ reprBy (c j)) ⊗ tiltPointsSum B).obj d →
      (sigma fun j ↦ tiltPointsSum B (tiltTensorLeft (c j))).obj d :=
    fun (⟨j, ⟨f⟩⟩, ⟨b, ⟨t⟩⟩) ↦ ⟨j, b, ⟨ofHom (productMap (tilt.map f).hom t.hom)⟩⟩
  refine bijective_iff_has_inverse.mpr ⟨uInv, fun ⟨j, b, ⟨t⟩⟩ ↦ ?_, fun ⟨⟨j, ⟨f⟩⟩, b, ⟨t⟩⟩ ↦ ?_⟩
  · -- An algebra map out of `(c j)^♭ ⊗ B b` is determined by its two restrictions.
    have h_product :
        productMap (t.hom.comp includeLeft) (t.hom.comp includeRight) = t.hom :=
      Algebra.TensorProduct.ext (productMap_left ..) (productMap_right ..)
    exact Sigma.ext rfl <| heq_of_eq <| Sigma.ext rfl <| heq_of_eq <| congrArg ULift.up <| by
      change ofHom (productMap (tilt.map (tilt.preimage (tensorInl ≫ t))).hom
        (tensorInr ≫ t).hom) = t
      rw [Functor.map_preimage]
      exact CommAlgCat.hom_ext h_product
  · refine Prod.ext (Sigma.ext rfl <| heq_of_eq <| congrArg ULift.up ?_)
        (Sigma.ext rfl <| heq_of_eq <| congrArg ULift.up ?_)
    · change tilt.preimage (tensorInl ≫ ofHom (productMap (tilt.map f).hom t.hom)) = f
      exact (congrArg tilt.preimage (CommAlgCat.hom_ext (productMap_left ..))).trans
        (Functor.preimage_map f)
    · change tensorInr ≫ ofHom (productMap (tilt.map f).hom t.hom) = t
      exact CommAlgCat.hom_ext (productMap_right ..)

/-- The free-abelian morphism induced by `sigmaTiltPointsHom c B` into the tensor product
`ℤ[⊔ h_{c j}] ⊗ ℤ[⊔ Hom(B b, –^♭)]`. -/
private noncomputable abbrev sigmaTiltPointsAbHom {ι : Type 1} (c : ι → PadicTest)
    (B : ULift.{1} Bool → CommAlg OFlat) :
    freeAb (sigma fun j ↦ tiltPointsSum B (tiltTensorLeft (c j))) ⟶
      abTensor (freeAb (sigma fun j ↦ reprBy (c j))) (freeAb (tiltPointsSum B)) :=
  freeAb.map (sigmaTiltPointsHom c B) ≫ freeAb.prod _ _

/-- On each summand `j`, `sigmaTiltPointsAbHom c` intertwines `gluing (tiltTensorLeft (c j))`
with `ℤ[⊔ h_{c k}] ⊗ gluing`, since `discToTorus` and `evalZero` leave the restriction to `(c j)^♭`
unchanged. -/
private lemma gluing_comp_sigmaTiltPointsAbHom {ι : Type 1} (c : ι → PadicTest) (j : ι) :
    gluing (tiltTensorLeft (c j)) ≫
        freeAb.map (sigma.ι (fun k ↦ twoDiscs (tiltTensorLeft (c k))) j) ≫
        sigmaTiltPointsAbHom c (fun _ ↦ monoidAlg ℚ≥0) =
      freeAb.map (sigma.ι (fun k ↦ tiltPointsSum pointOrTorus (tiltTensorLeft (c k))) j) ≫
        sigmaTiltPointsAbHom c pointOrTorus ≫
        (abTensor (freeAb (sigma fun k ↦ reprBy (c k)))).map gluing := by
  let ψ (k : ι) : CommAlg OFlat ⥤ CommAlg OFlat := tiltTensorLeft (c k)
  let summandMap (B : ULift.{1} Bool → CommAlg OFlat) :=
    freeAb.map (sigma.ι (fun k ↦ tiltPointsSum B (ψ k)) j) ≫ sigmaTiltPointsAbHom c B
  -- On any generator, restrict the algebra map to the two tensor factors.
  have on_generator (B : ULift.{1} Bool → CommAlg OFlat) (A : PadicTest) (b : ULift.{1} Bool)
      (t : ψ j (B b) ⟶ tilt A) :
      (summandMap B).app A (FreeAddCommGroup.of ⟨b, ⟨t⟩⟩) =
        (FreeAddCommGroup.of ⟨j, ⟨tilt.preimage (tensorInl ≫ t)⟩⟩ :
          (freeAb (sigma fun k ↦ reprBy (c k))).obj A) ⊗ₜ[ℤ]
          (FreeAddCommGroup.of ⟨b, ⟨tensorInr ≫ t⟩⟩ : (freeAb (tiltPointsSum B)).obj A) := by
    change (freeAb.prod _ _).app A (FreeAddCommGroup.of
      ((sigmaTiltPointsHom c B).app A
        ((sigma.ι (fun k ↦ tiltPointsSum B (ψ k)) j).app A ⟨b, ⟨t⟩⟩))) = _
    exact freeAb.desc_of ..
  have h_inl {X Y : CommAlg OFlat} (f : X ⟶ Y) :
      tensorInl ≫ (ψ j).map f = tensorInl :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp_includeLeft (AlgHom.id _ _) f.hom)
  have h_inr {X Y : CommAlg OFlat} (f : X ⟶ Y) :
      tensorInr ≫ (ψ j).map f = f ≫ tensorInr :=
    CommAlgCat.hom_ext (Algebra.TensorProduct.map_comp_includeRight (AlgHom.id _ _) f.hom)
  apply freeAb.hom_ext
  rintro A ⟨⟨_ | _⟩, ⟨t⟩⟩
  · let t' : ψ j (CommAlgCat.of OFlat OFlat) ⟶ tilt A := t
    change (summandMap (fun _ ↦ monoidAlg ℚ≥0)).app A ((gluing (ψ j)).app A (ofPoint t')) =
      ((abTensor (freeAb (sigma fun k ↦ reprBy (c k)))).map gluing).app A
        ((summandMap pointOrTorus).app A (ofPoint t'))
    rw [gluing_ofPoint]
    simp only [ofDisc, ofPoint, on_generator]
    change _ = _ ⊗ₜ[ℤ] gluing.app A (ofPoint (ψ := 𝟭 _) (tensorInr ≫ t'))
    rw [gluing_ofPoint]
    rw [← Category.assoc, h_inl, ← Category.assoc, h_inr, Category.assoc]
    rfl
  · let t' : ψ j (monoidAlg ℚ) ⟶ tilt A := t
    change (summandMap (fun _ ↦ monoidAlg ℚ≥0)).app A ((gluing (ψ j)).app A (ofTorus t')) =
      ((abTensor (freeAb (sigma fun k ↦ reprBy (c k)))).map gluing).app A
        ((summandMap pointOrTorus).app A (ofTorus t'))
    rw [gluing_ofTorus, _root_.map_sub]
    simp only [ofDisc, ofTorus, on_generator]
    change _ = _ ⊗ₜ[ℤ] gluing.app A (ofTorus (ψ := 𝟭 _) (tensorInr ≫ t'))
    rw [gluing_ofTorus, tmul_sub]
    simp only [← Category.assoc, h_inl, h_inr, Functor.id_map]
    rfl

/-- The perfect projective line has the cohomology of a point. For an endofunctor ψ of
`O^♭`-algebras, `gluing ψ` is the map ℤ[torus ⊔ point] → ℤ[two discs] of functors on p-adic tests,
where the discs are the points of ψ(O^♭[ℚ≥0]) in tilts; it sends t in the torus to t⁻¹ in the disc
`false` minus t in the disc `true`, and the point to the origin of the disc `false`, so its cokernel
for ψ = id is the perfect line with a point collapsed. Suppose that for every p-adic test `c` the
gluing with ψ = c^♭ ⊗ − induces bijections Extⁿ(ℤ[two discs], F) → Extⁿ(ℤ[torus ⊔ point], F) for all
n; then for every `S` whose values are flat ℤ-modules, every Extⁿ(S ⊗ coker gluing, F) is zero. -/
lemma subsingleton_H_cokernel_gluing {F : AbFunctor PadicTest}
    (h_rep : ∀ c : PadicTest, IsCohomEquiv F (gluing (tensorLeft (tilt c))))
    (S : AbFunctor PadicTest) [HasFlatValues S] :
    ∀ n : ℕ, Subsingleton (H (abTensor S (Limits.cokernel (gluing (𝟭 (CommAlg OFlat))))) F n) := by
  -- It suffices that `S ⊗ gluing` be an equivalence, and by dévissage `S` may be taken to be
  -- `ℤ[⊔ h_{c j}]`, with `h_c = reprBy c` the functor represented by `c`. Then
  -- `h_{c j} × Hom(B, –^♭) = Hom((c j)^♭ ⊗ B, –^♭)` turns `S ⊗ gluing` into the sum of the maps in
  -- the hypothesis.
  suffices h_eqv : IsCohomEquiv F ((abTensor S).map gluing) from
    (isCohomEquiv_iff_subsingleton (.map ⟨ShortComplex.exact_cokernel gluing⟩ (abTensor S))).1 h_eqv
  -- Dévissage of the comparison along `– ⊗ gluing`.
  have h_devissage := (Comparison.id F).devissage (abTensor.flip _) (abTensor.flip.map gluing)
  refine Comparison.IsBijective.eqv (h_devissage.allBijective_of_allBijective_sigma_reprBy
    (fun ι c n ↦ ?_) S)
  let ψ (j : ι) : CommAlg OFlat ⥤ CommAlg OFlat := tiltTensorLeft (c j)
  -- So the cohomology of `ℤ[⊔ h_{c j}] ⊗ ℤ[⊔ Hom(B b, –^♭)]` is the product over `j` of that of
  -- the `ℤ[⊔ Hom((c j)^♭ ⊗ B b, –^♭)]`.
  let v (B : ULift.{1} Bool → CommAlg OFlat) :
      freeAb (sigma fun j ↦ tiltPointsSum B (ψ j)) ⟶
        abTensor (freeAb (sigma fun j ↦ reprBy (c j))) (freeAb (tiltPointsSum B)) :=
    sigmaTiltPointsAbHom c B
  have hv_bijective (B : ULift.{1} Bool → CommAlg OFlat) : Bijective fun x j ↦
      map F (freeAb.map (sigma.ι (fun j ↦ tiltPointsSum B (ψ j)) j)) n (map F (v B) n x) :=
    have hv_eqv : IsCohomEquiv F (v B) :=
      (IsCohomEquiv.of_bijective (bijective_sigmaTiltPointsHom c B)).comp_iff.2 (.of_isIso _)
    (sigma_bijective ..).comp (hv_eqv n)
  -- The square commutes already on generators of the sources, since the maps `discToTorus` and
  -- `evalZero` do not change the restriction to `(c j)^♭`.
  have h_square (j : ι) :
      gluing (ψ j) ≫ freeAb.map (sigma.ι (fun k ↦ twoDiscs (ψ k)) j) ≫ v (fun _ ↦ monoidAlg ℚ≥0) =
        freeAb.map (sigma.ι (fun k ↦ tiltPointsSum pointOrTorus (ψ k)) j) ≫ v pointOrTorus ≫
          (abTensor (freeAb (sigma fun k ↦ reprBy (c k)))).map gluing :=
    gluing_comp_sigmaTiltPointsAbHom c j
  refine (bijective_iff_of_comm_sq (fun x ↦ ?_) (hv_bijective _) (hv_bijective _)).2
    (.piMap fun j ↦ h_rep (c j) n)
  ext j
  simpa [← H.map_comp] using congrArg (fun φ ↦ map F φ n x) (h_square j)

end PerfectLine

end New.Variety

end
