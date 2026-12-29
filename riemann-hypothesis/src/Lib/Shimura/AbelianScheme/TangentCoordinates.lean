module

import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.LinearAlgebra.Matrix.SignatureCondition
public import Aesop.BuiltinRules
public import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.RingTheory.PiTensorProduct
public import Lib.Shimura.AbelianScheme.Basic
import Lib.General.Geometry.PointsOfProperSchemes
import TauCeti.RingTheory.Etale.Lifting

/-!
# Étale coordinates at zero, infinitesimal points and unramified torsion

Let A be a commutative group scheme over S with an action of a ring O. The file studies the tangent
space of A at 0 through coordinate functions evaluated at points that vanish modulo a square-zero
ideal.

## Main definitions and results

* `New.IsSqZeroExt`, `New.IsInfinitesimal`, `New.tangentCoords`: square-zero extensions ψ, points
  that vanish modulo ker ψ, and their coordinates z(y) − z(0).
* `New.IsEtaleChart`, `New.exists_isEtaleChart`: étale coordinates; they exist on a smooth scheme.
* `New.IsLieChart`, `New.exists_isLieChart`: coordinates at 0 that are additive on infinitesimal
  points and in which O acts by matrices.
* `New.HasSignature`, `New.HasSignature.of_points`: the rank-one signature condition for ρ, b, b' on
  these matrices passes from a jointly injective family of ring maps to every map φ into a local
  ring for which φ(ρ b − ρ b') is a unit.
* `New.Variety.eq_zero_of_nsmul_eq_zero_of_comp_eq_zero`: torsion of invertible order in an abelian
  scheme over a local ring is unramified. The ideal I cutting out the locus where the section
  vanishes satisfies I ≤ I² by
  `New.IsInfinitesimal.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero`, so I = 0 by Nakayama's
  lemma.

Notions from other files:
* `New.IsAbelianScheme`: a commutative group scheme A over S is abelian if it is smooth and proper
  over S and multiplication by every m ≠ 0 is surjective.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness` and `Lib.Shimura.ThetaModuli.UniversalFamily`
for sources.
-/

@[expose] public section

noncomputable section

/-!
## Étale coordinates at 0, the Lie action and infinitesimal points

The tangent space at 0 of a commutative group scheme A over S, through coordinates. The coordinate
functions are sections over an open V. They are evaluated at ring-valued points through
`New.PointFn.ofSection`. `New.LandsIn t V` says that the point t lands in the open V, `AddObj A`
makes A a commutative group scheme over S (group structures on all Hom(T, A), functorial in T), and
`New.ModuleObj O A` is an action of the ring O on A (O-module structures on all groups Hom(T, A),
functorial in T).
-/

section TangentCoords

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat Spec Over Matrix IsLocalRing

namespace New

section Definitions

variable {S X : Scheme} {A : Over S} {ι O R M : Type} {B C C' D : CommRingCat} {V : A.left.Opens}
  (f : X ⟶ S) [AddObj A] {t : Spec C ⟶ S} {s : Spec B ⟶ S} (ψ : C ⟶ C') (z : ι → Γ(A.1, V))
  (y : Over.mk t ⟶ A) [CommRing O] [ModuleObj O A] [Fintype ι] [DecidableEq ι] [CommRing R]
  [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]

/-! ### Square-zero extensions, charts and the conditions on the Lie action -/

/-- A point of X with values in a local ring B lands in some affine open of X. -/
lemma exists_isAffineOpen_landsIn [IsLocalRing B] (t : Spec B ⟶ X) :
    ∃ V : X.Opens, IsAffineOpen V ∧ LandsIn t V := by
  simpa [landsIn_iff_mem] using
    exists_isAffineOpen_mem_and_subset (x := t (closedPoint B)) (U := ⊤) trivial

/-- The ring homomorphism ψ is surjective and its kernel has square zero. -/
class IsSqZeroExt (ψ : C ⟶ C') where
  /-- ψ is surjective. -/
  coe_surjective : Function.Surjective ψ
  /-- The product of two elements of ker ψ is zero. -/
  mul_eq_zero : ∀ {a b : C}, ψ a = 0 → ψ b = 0 → a * b = 0

/-- For ψ : C → C', the C-point y of the group scheme A becomes 0 in A(C'). -/
def IsInfinitesimal : Prop := (homMk (Spec.map ψ) : mk (Spec.map ψ ≫ t) ⟶ mk t) ≫ y = 0

/-- For a C-point y of A over t : Spec C → S and functions z_i on the open V, the entry
z_i(y) − z_i(0) in C; a function takes the value 0 at a point that does not land in V. -/
def tangentCoords (i : ι) : C :=
  PointFn.ofSection (z i) C y.1 - PointFn.ofSection (z i) C (0 : mk t ⟶ A).1

/-- The z_i are regular on V and étale coordinates for f: along square-zero extensions C → C',
points in V lift uniquely over S with any prescribed lifts of the values z_i. -/
def IsEtaleChart (V : X.Opens) (z : ι → Γ(X, V)) : Prop :=
  ∀ ⦃C D : CommRingCat⦄ ⦃ψ : C ⟶ D⦄ [IsSqZeroExt ψ] ⦃t : Spec C ⟶ S⦄ (x : Spec D ⟶ X) (l : ι → C),
    LandsIn x V → x ≫ f = Spec.map ψ ≫ t →
    ψ ∘ l = (fun s ↦ PointFn.ofSection s D x) ∘ z →
    ∃! y : mk t ⟶ mk f, Spec.map ψ ≫ y.1 = x ∧ (fun s ↦ PointFn.ofSection s C y.1) ∘ z = l

variable (R M) in
/-- The morphism Spec R → Spec(R ⊕ M) induced by the projection of the trivial square-zero
extension R ⊕ M onto R. -/
abbrev Variety.sqZeroReduction :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (TrivSqZeroExt R M)) :=
  specMap (fstHom R R M).toRingHom

/-- The projection R ⊕ M → R of the trivial square-zero extension is a square-zero extension. -/
instance isSqZeroExt_fstHom : IsSqZeroExt (ofHom (fstHom R R M).toRingHom) where
  coe_surjective := fst_surjective
  mul_eq_zero := by aesop

variable (A) in
/-- The functions z are coordinates at 0 over s : Spec B → S in which O acts by the matrices m:
(a) the z_i are étale coordinates on V; for every ring map φ : B → C, with t : Spec C → S the
induced point, (b) the zero C-point of A lies in V, and, for C-points y, x that vanish modulo a
square-zero ideal and dz = `New.tangentCoords z`, (c) dz(ay) = φ(m(a)) dz(y) for a in O and
(d) dz(y + x) = dz(y) + dz(x). -/
def IsLieChart (s : Spec B ⟶ S) (V : A.left.Opens) (z : ι → Γ(A.left, V)) (m : O → Matrix ι ι B) :
    Prop :=
  IsEtaleChart A.hom V z ∧
  ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
    LandsIn (0 : mk t ⟶ A).left V ∧
    ∀ ⦃D : CommRingCat⦄ ⦃ψ : C ⟶ D⦄ [IsSqZeroExt ψ] ⦃y : mk t ⟶ A⦄, IsInfinitesimal ψ y →
      (∀ a : O, tangentCoords z (a • y) = (m a).map φ *ᵥ tangentCoords z y) ∧
      ∀ x : mk t ⟶ A, IsInfinitesimal ψ x →
        tangentCoords z (y + x) = tangentCoords z y + tangentCoords z x

/-- The signature condition for a ring map ρ : O → R, elements b, b' of O and square matrices m(a)
over R: some vector X with a unit coordinate has m(a)X = ρ(a)X for all a in O, and
m(b) − ρ(b')·1 = Xξᵀ for some vector ξ. -/
def HasSignature (ρ : O →+* R) (b b' : O) (m : O → Matrix ι ι R) : Prop :=
  ∃ (X ξ : ι → R) (k : ι),
    IsUnit (X k) ∧ (∀ a : O, m a *ᵥ X = ρ a • X) ∧ m b - ρ b' • 1 = vecMulVec X ξ

end Definitions

variable {S X : Scheme} {A : Over S} {ι O : Type} {B C C' D : CommRingCat} {V : A.left.Opens}
  {f : X ⟶ S} [AddObj A] {t : Spec C ⟶ S} {s : Spec B ⟶ S} {ψ : C ⟶ C'} {z : ι → Γ(A.1, V)}
  {y : Over.mk t ⟶ A} [CommRing O] [ModuleObj O A]

/-! ### Existence of charts; the signature condition -/

/-- The kernel of a square-zero extension ψ is a nilpotent ideal: its square is zero. -/
lemma IsSqZeroExt.isNilpotent_ker (hψ : IsSqZeroExt ψ) : IsNilpotent (RingHom.ker ψ.hom) := by
  refine ⟨2, ?_⟩
  simp_all [hψ.mul_eq_zero, ← le_bot_iff, Ideal.mul_le, sq]

/-- For a square-zero extension ψ : C → C', the map Spec C' → Spec C is surjective. -/
lemma IsSqZeroExt.surjective_specMap (hψ : IsSqZeroExt ψ) : Surjective (Spec.map ψ) := by
  -- A square-zero extension makes `Spec.map ψ` a first-order thickening, which is surjective.
  have h_thick : TauCeti.AlgebraicGeometry.IsFirstOrderThickening (Spec.map ψ) :=
    (TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_iff ψ hψ.coe_surjective).2
      (le_bot_iff.mp (Ideal.mul_le.2 fun _ ha _ hb ↦ hψ.mul_eq_zero ha hb))
  infer_instance

/-- For a square-zero extension ψ : C → C', a point y : Spec C → X lands in the open V if its
restriction along Spec C' → Spec C does. -/
lemma IsSqZeroExt.landsIn_of_comp (hψ : IsSqZeroExt ψ) {y : Spec C ⟶ X} {V : X.Opens}
    (h_in : LandsIn (Spec.map ψ ≫ y) V) : LandsIn y V :=
  -- Every point of Spec C is the image of a point of Spec C', where the composite lands in V.
  hψ.surjective_specMap.surj.forall.mpr h_in

open Algebra RingHom in
/-- If `ψ : C ⟶ C'` is a square-zero extension, `g : R →+* D` is an étale ring homomorphism
from a commutative ring `R` into a commutative ring `D`, and `α : R →+* C` is a ring
homomorphism, then every morphism `ξ : D ⟶ C'` with `ξ.hom.comp g = ψ.hom.comp α` lifts
uniquely along `ψ` to a morphism `ρ : D ⟶ C` satisfying `ρ.hom.comp g = α`. -/
private lemma IsSqZeroExt.existsUnique_lift_of_etale (hψ : IsSqZeroExt ψ) {R : Type} [CommRing R]
    {g : R →+* D} (h_etale : g.Etale) (α : R →+* C) (ξ : D ⟶ C')
    (hξ : ξ.hom.comp g = ψ.hom.comp α) :
    ∃! ρ : D ⟶ C, ρ ≫ ψ = ξ ∧ ρ.hom.comp g = α := by
  algebraize [g, α, ψ.hom.comp α]
  have h_nil : IsNilpotent (ker ψ.hom) := hψ.isNilpotent_ker
  let ξ_alg : D →ₐ[R] C' := { toRingHom := ξ.hom, commutes' := RingHom.congr_fun hξ }
  let ψ_alg : C →ₐ[R] C' := { toRingHom := ψ.hom, commutes' := fun _ ↦ rfl }
  have : FormallyEtale R D := h_etale.formallyEtale
  obtain ⟨ρ, hρ, h_unique⟩ :=
    FormallyEtale.existsUnique_lift_of_surjective ψ_alg hψ.coe_surjective h_nil ξ_alg
  have h_lift : ofHom ρ.toRingHom ≫ ψ = ξ := by
    ext a
    exact AlgHom.congr_fun hρ a
  refine ⟨ofHom ρ.toRingHom, ⟨h_lift, RingHom.ext ρ.commutes⟩, fun ρ' ⟨h_red, h_alg⟩ ↦ ?_⟩
  have h_eq : ({ toRingHom := ρ'.hom, commutes' := RingHom.congr_fun h_alg } : D →ₐ[R] C) = ρ :=
    h_unique _ (AlgHom.ext fun a ↦ ConcreteCategory.congr_hom h_red a)
  exact hom_ext (RingHom.ext fun a ↦ AlgHom.congr_fun h_eq a)

open MvPolynomial RingHom in
/-- Let `V` be an affine open of `X` over an affine open `U` of `S` with a ring map
`g : MvPolynomial (Fin d) Γ(S, U) →+* Γ(X, V)` extending `f.appLE U V hVU` (`hg`). A point
`ρ : Γ(X, V) ⟶ C` of `V` lies over `σ : Γ(S, U) ⟶ C` and has coordinates `l` under `g ∘ .X` if and
only if `ρ.hom.comp g = eval₂Hom σ.hom l`. -/
private lemma comp_eq_eval₂Hom_iff {d : ℕ} {U : S.Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    {g : MvPolynomial (Fin d) Γ(S, U) →+* Γ(X, V)}
    (hg : g.comp MvPolynomial.C = (f.appLE U V hVU).hom) {C : CommRingCat} (ρ : Γ(X, V) ⟶ C)
    (σ : Γ(S, U) ⟶ C) (l : Fin d → C) :
    (map ρ ≫ hV.fromSpec) ≫ f = map σ ≫ hU.fromSpec ∧
        (PointFn.ofSection · C (map ρ ≫ hV.fromSpec)) ∘ g ∘ .X = l ↔
      ρ.hom.comp g = eval₂Hom σ.hom l := by
  -- `map_comp` is left out: it would undo the folding of `Spec.map` by `← map_comp_assoc`.
  simp [-map_comp, map_inj, hg, ← hU.SpecMap_appLE_fromSpec _ hV hVU, ← map_comp_assoc,
    cancel_mono, CommRingCat.hom_ext_iff, comp_assoc, MvPolynomial.ringHom_ext'_iff,
    _root_.funext_iff]

open MvPolynomial RingHom in
/-- If an affine open `V` of `X` over an affine open `U` of `S` has its ring map factored through
an étale homomorphism `g` from the polynomial ring in `d` variables over `Γ(S, U)`, then the images
`g (.X i)` of the variables form an étale chart for `f` on `V`. -/
private lemma isEtaleChart_of_etale_mvPolynomial {d : ℕ} {U : S.Opens} (hU : IsAffineOpen U)
    {V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)
    {g : MvPolynomial (Fin d) Γ(S, U) →+* Γ(X, V)}
    (hg : g.comp MvPolynomial.C = (f.appLE U V hVU).hom) (h_etale : g.Etale) :
    IsEtaleChart f V (g ∘ .X) := by
  intro C C' ψ hψ t y l hy hyt hl
  -- Write `t` and `y` as ring maps `σ : Γ(S, U) ⟶ C` and `ξ : Γ(X, V) ⟶ C'`.
  obtain ⟨σ, rfl⟩ : ∃ σ : Γ(S, U) ⟶ C, map σ ≫ hU.fromSpec = t := by
    rw [← landsIn_opensRange, hU.opensRange_fromSpec]
    exact hψ.landsIn_of_comp (by simpa [← hyt] using landsIn_preimage.mp (hy.mono hVU))
  obtain ⟨ξ, rfl⟩ := landsIn_opensRange.mp (by rwa [hV.opensRange_fromSpec])
  have hξ : ξ.hom.comp g = eval₂Hom (σ ≫ ψ).hom (ψ ∘ l) :=
    (comp_eq_eval₂Hom_iff hU hV hVU hg ξ (σ ≫ ψ) (ψ ∘ l)).1 ⟨by simp [hyt], hl.symm⟩
  have hξ_comp : ξ.hom.comp g = ψ.hom.comp (eval₂Hom σ.hom l) :=
    hξ.trans (comp_eval₂Hom σ.hom l ψ.hom).symm
  obtain ⟨ρ, ⟨h_lift, hρ_alg⟩, h_unique⟩ :=
    hψ.existsUnique_lift_of_etale h_etale (eval₂Hom σ.hom l) ξ hξ_comp
  obtain rfl := h_lift.symm
  obtain ⟨hρ_over, hρ_coord⟩ := (comp_eq_eval₂Hom_iff hU hV hVU hg ρ σ l).2 hρ_alg
  refine ⟨homMk _ hρ_over, ⟨by simp, hρ_coord⟩,
    fun ⟨y', _, hy'_over⟩ ⟨hy'_red, hy'_coord⟩ ↦ ?_⟩
  -- Any scheme-theoretic lift on the chart gives an algebraic lift through `ψ`.
  obtain ⟨ρ', rfl⟩ := landsIn_opensRange.mp
    (hψ.landsIn_of_comp (landsIn_opensRange.mpr ⟨ρ ≫ ψ, hy'_red.symm⟩) :
      LandsIn y' hV.fromSpec.opensRange)
  have h_alg : ρ'.hom.comp g = eval₂Hom σ.hom l :=
    (comp_eq_eval₂Hom_iff hU hV hVU hg ρ' σ l).1 ⟨hy'_over, hy'_coord⟩
  have h_red : ρ' ≫ ψ = ρ ≫ ψ := by
    simpa [-map_comp, ← map_comp_assoc, cancel_mono, map_inj] using hy'_red
  obtain rfl : ρ' = ρ := h_unique ρ' ⟨h_red, h_alg⟩
  rfl

/-- If f : X → S is smooth of relative dimension d, every point x of X has an open neighbourhood
V on which some d functions are étale coordinates for f. -/
lemma exists_isEtaleChart (x : X) {d : ℕ} (hf : SmoothOfRelativeDimension d f) :
    ∃ V : X.Opens, ∃ z : Fin d → Γ(X, V), x ∈ V ∧ IsEtaleChart f V z := by
  -- On affine opens `V` over `U` the map is étale over a polynomial ring; the images of the
  -- variables are the coordinates, and étale means unique lifting along `ψ`.
  obtain ⟨U, hU, V, hV, hx, hVU, h_smooth⟩ := hf.exists_isStandardSmoothOfRelativeDimension x
  obtain ⟨g, hg, h_etale⟩ := h_smooth.exists_etale_mvPolynomial
  exact ⟨V, g ∘ .X, hx, isEtaleChart_of_etale_mvPolynomial hU hV hVU hg h_etale⟩

/-- The tangent coordinates `tangentCoords z` of the zero `C`-point of `A` are all zero. -/
@[simp]
lemma tangentCoords_zero : tangentCoords z (0 : mk t ⟶ A) = 0 := sub_self _

/-- The two signature conditions differ only in the placement of the unit-coordinate witness. -/
private lemma hasSignature_iff_tauCeti [Fintype ι] [DecidableEq ι]
    {ρ : O →+* B} {b b' : O} {m : O → Matrix ι ι B} :
    HasSignature ρ b b' m ↔ TauCeti.HasSignature ρ m b b' := by
  simp only [HasSignature, TauCeti.hasSignature_iff, exists_and_right]

/-- Let `ρ : O → B` be a ring map, `b, b'` elements of `O`, and `m(a)` square matrices over `B`
indexed by `ι`. `New.HasSignature` means that some vector `X` with a unit coordinate has
`m(a)X = ρ(a)X` for all `a`, and `m(b) − ρ(b')·1 = Xξᵀ` for some vector `ξ`. If ring maps
`σ n : B → D` with jointly trivial kernel are such that this holds after applying each `σ n`, then
it holds after applying every `φ : B → C` with `C` local and `φ(ρ(b) − ρ(b'))` a unit. -/
lemma HasSignature.of_points [Fintype ι] [DecidableEq ι]
    {ρ : O →+* B} {b b' : O} {N : Sort*} {m : O → Matrix ι ι B}
    {σ : N → (B ⟶ D)} (h_inj : ∀ r : B, (∀ n : N, σ n r = 0) → r = 0)
    (h_points : ∀ n : N, HasSignature ((σ n).hom.comp ρ) b b' fun a : O ↦ (m a).map (σ n))
    (φ : B ⟶ C) [IsLocalRing C] (h_unit : IsUnit (φ (ρ b - ρ b'))) :
    HasSignature (φ.hom.comp ρ) b b' fun a : O ↦ (m a).map φ := by
  -- Lift the indexing sort to a type for the family of ring homomorphisms.
  apply hasSignature_iff_tauCeti.mpr
  exact TauCeti.HasSignature.of_forall_map (D := fun _ : PLift N ↦ D) (ρ := ρ)
    (fun n ↦ (σ n.down).hom) (fun r hr ↦ h_inj r fun n ↦ hr ⟨n⟩)
    (fun n ↦ (hasSignature_iff_tauCeti (ρ := (σ n.down).hom.comp ρ)).mp (h_points n.down))
    φ.hom h_unit

/-- If a `C`-point `y` of `A` is infinitesimal for `ψ`, then so is `c • y` for every `c : O`. -/
lemma IsInfinitesimal.smul (hy : IsInfinitesimal ψ y) (c : O) : IsInfinitesimal ψ (c • y) := by
  simp_all [IsInfinitesimal]

/-- A C-point y of A over t : Spec C → S that is infinitesimal for ψ : C → C' restricts to the zero
point along Spec C' → Spec C. -/
lemma IsInfinitesimal.map_comp_left (hy : IsInfinitesimal ψ y) :
    Spec.map ψ ≫ y.left = (0 : mk (Spec.map ψ ≫ t) ⟶ A).left :=
  congrArg (fun b : mk (Spec.map ψ ≫ t) ⟶ A ↦ b.left) hy

/-- Let y be a C-point of A over t : Spec C → S that is infinitesimal for ψ : C → C', and let a be
the morphism over S induced by a ring map χ : C → D. If φ : D → B and κ : C' → B satisfy
χ ≫ φ = ψ ≫ κ, the pull-back a ≫ y is infinitesimal for φ. -/
lemma IsInfinitesimal.precomp (hy : IsInfinitesimal ψ y) {χ : C ⟶ D} {t' : Spec D ⟶ S}
    (a : mk t' ⟶ mk t) (ha_left : a.left = Spec.map χ) {φ : D ⟶ B} (κ : C' ⟶ B)
    (h_comm : χ ≫ φ = ψ ≫ κ) : IsInfinitesimal φ (a ≫ y) := by
  -- Compose `hy` with `map κ`; by `h_comm` and `ha_left`, `map κ ≫ map ψ = map φ ≫ a.left`.
  have h_red : map κ ≫ map ψ ≫ y.left = map κ ≫ (0 : mk (map ψ ≫ t) ⟶ A).left :=
    congrArg (map κ ≫ ·) hy.map_comp_left
  ext
  simpa [ha_left, h_comm, Hom.zero_def, ← show a.left ≫ t = t' from a.w, ← map_comp_assoc,
    -map_comp] using h_red

/-- Under a group base change `h : IsGroupBaseChange b p`, a `C`-point `u` of `B` is infinitesimal
for `ψ : C ⟶ C'` if and only if its image `h.pointEquiv u` in `A` is infinitesimal for `ψ`, since
`h.pointEquiv` is a linear equivalence compatible with precomposition. -/
lemma IsGroupBaseChange.isInfinitesimal_pointEquiv_iff {S' : Scheme} {b : S' ⟶ S} {B : Over S'}
    [AddObj B] [ModuleObj O B] {p : (Over.map b).obj B ⟶ A} (h : IsGroupBaseChange b p)
    {t : Spec C ⟶ S'} {u : Over.mk t ⟶ B} :
    IsInfinitesimal ψ (h.pointEquiv u) ↔ IsInfinitesimal ψ u := by
  change (Over.map b).map (homMk (Spec.map ψ) : Over.mk (Spec.map ψ ≫ t) ⟶ Over.mk t) ≫
      h.pointEquiv u = 0 ↔ _
  rw [← h.pointEquiv_precomp]
  exact h.pointEquiv.map_eq_zero_iff

namespace IsEtaleChart

/-! ### Points that vanish modulo a square-zero ideal -/

/-- Let z be étale coordinates on an open V of A containing the zero C-point (over
t : Spec C → S), and ψ a square-zero extension out of C. For every vector l with entries in ker ψ
there is exactly one C-point y that vanishes modulo ker ψ and has z(y) − z(0) = l. -/
lemma existsUnique_tangentCoords_eq (hz : IsEtaleChart A.hom V z)
    (h_zero_in : LandsIn (0 : mk t ⟶ A).left V) (hψ : IsSqZeroExt ψ) (l : ι → C)
    (hl : ∀ k : ι, ψ (l k) = 0) :
    ∃! y : mk t ⟶ A, IsInfinitesimal ψ y ∧ tangentCoords z y = l := by
  -- Lift the zero point along `ψ` with prescribed coordinates `l + z(0)`.
  have h_coords : ψ ∘ (l + fun k ↦ PointFn.ofSection (z k) C (0 : mk t ⟶ A).left) =
      (fun s ↦ PointFn.ofSection s C' (map ψ ≫ (0 : mk t ⟶ A).left)) ∘ z := by
    simp [PointFn.isRegularOn_ofSection _ ψ, h_zero_in, hl, funext_iff]
  have h_lift :
      ∃! y : mk t ⟶ mk A.hom,
        map ψ ≫ y.left = map ψ ≫ (0 : mk t ⟶ A).left ∧
        (PointFn.ofSection · C y.left) ∘ z =
          l + fun k ↦ PointFn.ofSection (z k) C (0 : mk t ⟶ A).left :=
    hz _ _ (h_zero_in.comp _) (by simp) h_coords
  refine (existsUnique_congr fun _ ↦ ?_).2 h_lift
  exact OverMorphism.ext_iff.and sub_eq_iff_eq_add

/-- Let the open V contain the zero C-point, and let y be a C-point that is infinitesimal for a
square-zero extension ψ. For the morphism a over S induced by a ring map χ : C → D, the
coordinates z(a ≫ y) − z(0) are those of y mapped by χ. -/
lemma tangentCoords_comp (h_zero_in : LandsIn (0 : mk t ⟶ A).left V) (hy : IsInfinitesimal ψ y)
    {χ : C ⟶ D} {t' : Spec D ⟶ S} (a : mk t' ⟶ mk t)
    (ha_left : a.left = Spec.map χ) [hψ : IsSqZeroExt ψ] :
    tangentCoords z (a ≫ y) = χ ∘ tangentCoords z y := by
  -- `y` lies in `V` because its reduction `0` does; on `V` the `z k` commute with `χ`.
  have hy_in : LandsIn y.left V :=
    hψ.landsIn_of_comp (by rw [hy.map_comp_left]; exact h_zero_in.comp _)
  simp [← comp_zero a, -comp_zero, tangentCoords, PointFn.isRegularOn_ofSection _ χ, hy_in, ha_left,
    h_zero_in, funext_iff]

/-- The coordinates z(y) − z(0) of a C-point y that is infinitesimal for the square-zero extension
ψ lie in ker ψ; here z are coordinates on V, which contains the zero C-point. -/
lemma map_tangentCoords_eq_zero (h_zero_in : LandsIn (0 : mk t ⟶ A).left V)
    (hy : IsInfinitesimal ψ y) [hψ : IsSqZeroExt ψ] (k : ι) :
    ψ (tangentCoords z y k) = 0 := by
  -- `ψ ∘ tangentCoords z y` is `tangentCoords z` of the reduction of `y`, which is `0`.
  have hy_zero : (homMk (map ψ) : mk (map ψ ≫ t) ⟶ mk t) ≫ y = 0 := hy
  have h_nat :=
    tangentCoords_comp (z := z) h_zero_in hy (homMk (map ψ) : mk (map ψ ≫ t) ⟶ mk t) rfl
  rw [hy_zero, tangentCoords_zero] at h_nat
  exact (congrFun h_nat k).symm

/-- A C-point y that is infinitesimal for the square-zero extension ψ and has coordinates
z(y) − z(0) = 0 is zero; here z are coordinates on V, which contains the zero C-point. -/
lemma eq_zero_of_tangentCoords_eq_zero (hz : IsEtaleChart A.hom V z)
    (h_zero_in : LandsIn (0 : mk t ⟶ A).left V) (hy : IsInfinitesimal ψ y) [hψ : IsSqZeroExt ψ]
    (h_dv : tangentCoords z y = 0) : y = 0 :=
  (hz.existsUnique_tangentCoords_eq h_zero_in hψ 0 (by simp)).unique ⟨hy, h_dv⟩
    ⟨rfl, tangentCoords_zero⟩

end IsEtaleChart

/-! ### Coordinates at 0 -/

variable [Fintype ι]

/-- The functions z of a chart at 0 (`New.IsLieChart`) are étale coordinates on V. -/
lemma IsLieChart.isEtaleChart {m : O → Matrix ι ι B} (h_lie : IsLieChart A s V z m) :
    IsEtaleChart A.hom V z := h_lie.1

/-- For a chart at 0 over s : Spec B → S and the point t = Spec φ ≫ s of a ring map φ : B → C,
the zero C-point of A lies in V. -/
lemma IsLieChart.zero_landsIn {m : O → Matrix ι ι B} (h_lie : IsLieChart A s V z m) {φ : B ⟶ C}
    (ht : Spec.map φ ≫ s = t) :
    LandsIn (0 : mk t ⟶ A).left V := (h_lie.2 ht).1

/-- For a chart at 0 over s, the point t = Spec φ ≫ s, and C-points y, x that are infinitesimal
for a square-zero extension ψ: dz(y + x) = dz(y) + dz(x), where dz = `New.tangentCoords z`. -/
lemma IsLieChart.tangentCoords_add {m : O → Matrix ι ι B} (h_lie : IsLieChart A s V z m)
    {φ : B ⟶ C} (ht : Spec.map φ ≫ s = t) [IsSqZeroExt ψ] {y x : mk t ⟶ A}
    (hy : IsInfinitesimal ψ y) (hx : IsInfinitesimal ψ x) :
    tangentCoords z (y + x) = tangentCoords z y + tangentCoords z x := ((h_lie.2 ht).2 hy).2 x hx

/-- The four conditions of a chart at 0, each with its own quantifiers, give `New.IsLieChart`. -/
lemma IsLieChart.of_isEtaleChart {m : O → Matrix ι ι B} (h_chart : IsEtaleChart A.hom V z)
    (h_zero : ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
      LandsIn (0 : mk t ⟶ A).left V)
    (h_smul : ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
      ∀ ⦃D : CommRingCat⦄ ⦃ψ : C ⟶ D⦄ [IsSqZeroExt ψ] ⦃y : mk t ⟶ A⦄, IsInfinitesimal ψ y →
      ∀ a : O, tangentCoords z (a • y) = (m a).map φ *ᵥ tangentCoords z y)
    (h_add : ∀ ⦃C : CommRingCat⦄ ⦃φ : B ⟶ C⦄ ⦃t : Spec C ⟶ S⦄, Spec.map φ ≫ s = t →
      ∀ ⦃D : CommRingCat⦄ ⦃ψ : C ⟶ D⦄ [IsSqZeroExt ψ] ⦃y x : mk t ⟶ A⦄, IsInfinitesimal ψ y →
      IsInfinitesimal ψ x → tangentCoords z (y + x) = tangentCoords z y + tangentCoords z x) :
    IsLieChart A s V z m :=
  ⟨h_chart, fun _ _ _ ht ↦ ⟨h_zero ht, fun _ _ _ _ hy ↦
    ⟨h_smul ht hy, fun _ hx ↦ h_add ht hy hx⟩⟩⟩

/-- Given a `B`-algebra `C` and a vector `L : Fin g ⊕ Fin g → C` in the square-zero kernel of
`ψ : C ⟶ C'`, the `B`-algebra map `B ⊕ B^{2g} → C` sending the basis vectors to `L`. -/
private def sqZeroPairAlgHom {g : ℕ} [Algebra B C] [hψ : IsSqZeroExt ψ]
    (L : Fin g ⊕ Fin g → C) (hL : ∀ i, ψ (L i) = 0) :
    TrivSqZeroExt B (Fin g ⊕ Fin g → B) →ₐ[B] C :=
  liftEquivOfComm ⟨Fintype.linearCombination B L, fun v v' ↦
    hψ.mul_eq_zero (by simp [Fintype.linearCombination_apply, Algebra.smul_def, hL])
      (by simp [Fintype.linearCombination_apply, Algebra.smul_def, hL])⟩

section TangentAction

variable {g : ℕ} {zg : Fin g → Γ(A.left, V)} (hz : IsEtaleChart A.hom V zg)
  (h_in : ∀ {C : CommRingCat} {φ : B ⟶ C}, LandsIn (0 : mk (map φ ≫ s) ⟶ A).left V)
include hz h_in

omit [ModuleObj O A] in
/-- Pulling a universal infinitesimal point over `B ⊕ B^{2g}` with basis coordinates `c` back along
`sqZeroPairAlgHom L hL` recovers the unique `ψ`-infinitesimal point over `Spec C` with coordinates
`L ∘ c`. -/
private lemma IsEtaleChart.sqZeroPair_pullback_eq [Algebra B C] [hψ : IsSqZeroExt ψ]
    {L : Fin g ⊕ Fin g → C}
    (hL : ∀ i, ψ (L i) = 0) {c : Fin g → Fin g ⊕ Fin g}
    {Y : mk (map (ofHom (inlHom B (Fin g ⊕ Fin g → B))) ≫ s) ⟶ A}
    (hY : IsInfinitesimal (ofHom (fstHom B B (Fin g ⊕ Fin g → B)).toRingHom) Y)
    (hY_coords : tangentCoords zg Y = inr ∘ (Pi.single · 1) ∘ c)
    {x : mk (map (ofHom (algebraMap B C)) ≫ s) ⟶ A} (hx : IsInfinitesimal ψ x)
    (hx_coords : tangentCoords zg x = L ∘ c) :
    (Over.map s).map (specOver.map (sqZeroPairAlgHom (B := B) L hL)) ≫ Y = x := by
  let q : mk (map (ofHom (algebraMap B C)) ≫ s) ⟶
      mk (map (ofHom (inlHom B (Fin g ⊕ Fin g → B))) ≫ s) :=
    (Over.map s).map (specOver.map (sqZeroPairAlgHom (B := B) L hL))
  refine (hz.existsUnique_tangentCoords_eq h_in hψ (tangentCoords zg x)
      (IsEtaleChart.map_tangentCoords_eq_zero h_in hx)).unique
    ⟨hY.precomp q rfl (ofHom (algebraMap B C) ≫ ψ) ?_, ?_⟩ ⟨hx, rfl⟩
  · refine hom_ext (RingHom.ext fun _ ↦ ?_)
    simp [sqZeroPairAlgHom, lift, Fintype.linearCombination_apply, Algebra.smul_def, hL]
  · rw [IsEtaleChart.tangentCoords_comp (z := zg) h_in hY q rfl]
    simp [hY_coords, hx_coords, sqZeroPairAlgHom, funext_iff]

/-- Over an étale chart `(V, zg)` containing all zero sections, pulling back the universal pair
`Y .inl`, `Y .inr` over `B ⊕ B^{2g}` expresses `tangentCoords zg (c • (y + y'))` as a `B`-linear
form in `tangentCoords zg y` and `tangentCoords zg y'`. -/
private lemma IsEtaleChart.tangentCoords_smul_add_eq_dotProduct
    {Y : (Fin g → Fin g ⊕ Fin g) → (mk (map (ofHom (inlHom B (Fin g ⊕ Fin g → B))) ≫ s) ⟶ A)}
    (hY : ∀ c, IsInfinitesimal (ofHom (fstHom B B (Fin g ⊕ Fin g → B)).toRingHom) (Y c))
    (hY_coords : ∀ c, tangentCoords zg (Y c) = inr ∘ (Pi.single · 1) ∘ c)
    (c : O) {φ : B ⟶ C} [hψ : IsSqZeroExt ψ] {y y' : mk (map φ ≫ s) ⟶ A}
    (hy : IsInfinitesimal ψ y) (hy' : IsInfinitesimal ψ y') :
    tangentCoords zg (c • (y + y')) = fun k ↦
      φ ∘ (snd ∘ tangentCoords zg (c • (Y .inl + Y .inr))) k ⬝ᵥ
        (tangentCoords zg y ⊕ᵥ tangentCoords zg y') := by
  let L : Fin g ⊕ Fin g → C := tangentCoords zg y ⊕ᵥ tangentCoords zg y'
  have hL (i : Fin g ⊕ Fin g) : ψ (L i) = 0 := by
    cases i <;> simp [L, IsEtaleChart.map_tangentCoords_eq_zero h_in hy,
      IsEtaleChart.map_tangentCoords_eq_zero h_in hy']
  have h_univ : IsInfinitesimal (ofHom (fstHom B B _).toRingHom) (c • (Y .inl + Y .inr)) :=
    IsInfinitesimal.smul (by rw [IsInfinitesimal, comp_add, hY, hY, add_zero]) c
  algebraize [φ.hom]
  let q : mk (map φ ≫ s) ⟶ mk (map (ofHom (inlHom B (Fin g ⊕ Fin g → B))) ≫ s) :=
    (Over.map s).map (specOver.map (sqZeroPairAlgHom (B := B) L hL))
  have h_inl : q ≫ Y .inl = y :=
    hz.sqZeroPair_pullback_eq (fun {_ _} ↦ h_in) hL (hY .inl) (hY_coords .inl) hy rfl
  have h_inr : q ≫ Y .inr = y' :=
    hz.sqZeroPair_pullback_eq (fun {_ _} ↦ h_in) hL (hY .inr) (hY_coords .inr) hy' rfl
  have h_fst : ∀ k : Fin g, (tangentCoords zg (c • Y .inl + c • Y .inr) k).fst = 0 := by
    simpa using IsEtaleChart.map_tangentCoords_eq_zero h_in h_univ
  -- `using!`: the two sides agree only after unfolding `Fintype.linearCombination`.
  simpa [sqZeroPairAlgHom, h_inl, h_inr, lift, h_fst, funext_iff, comp_add] using!
    IsEtaleChart.tangentCoords_comp (z := zg) h_in h_univ q rfl

/-- An étale chart `(V, zg)` over `s : Spec B ⟶ S` containing all zero sections in which
`tangentCoords zg (c • (y + y'))` is given by `B`-linear forms `b c` is a Lie chart with action
matrices `toCols₁ ∘ b`. -/
private lemma IsLieChart.of_tangentCoords_smul_add {b : O → Fin g → Fin g ⊕ Fin g → B}
    (h_coords_smul_add : ∀ (c : O) {C C' : CommRingCat} {φ : B ⟶ C} {ψ : C ⟶ C'}
      [IsSqZeroExt ψ] {y y' : mk (map φ ≫ s) ⟶ A}, IsInfinitesimal ψ y → IsInfinitesimal ψ y' →
        tangentCoords zg (c • (y + y')) =
          fun k ↦ φ ∘ b c k ⬝ᵥ (tangentCoords zg y ⊕ᵥ tangentCoords zg y'))
    {φ : B ⟶ C} (ht : Spec.map φ ≫ s = t) :
    IsLieChart A t V zg fun a : O ↦ (toCols₁ (b a)).map φ := by
  refine IsLieChart.of_isEtaleChart hz ?_ ?_ ?_ <;> intro C₁ φ₁ t₁ ht₁
  all_goals obtain rfl : map (φ ≫ φ₁) ≫ s = t₁ := by rw [map_comp_assoc, ht, ht₁]
  · exact h_in
  · intro D ψ _ y hy a
    -- Take `y' = 0`: only the first `g` columns of `b a` remain.
    -- `using!`: the sum matches `mulVec` of the first `g` columns only up to unfolding.
    simpa [dotProduct] using! h_coords_smul_add a hy (comp_zero _)
  · intro D ψ _ y x hy hx
    -- The linear form for `c = 1` at `(y, x)` is the sum of those at `(y, 0)`, `(0, x)`.
    have h_split : tangentCoords zg ((1 : O) • (y + x)) =
        tangentCoords zg ((1 : O) • (y + 0)) + tangentCoords zg ((1 : O) • (0 + x)) := by
      simp only [h_coords_smul_add 1 hy hx, h_coords_smul_add 1 hy (comp_zero _),
        h_coords_smul_add 1 (comp_zero _) hx]
      simp [funext_iff, dotProduct]
    simpa using h_split

end TangentAction

/-- Coordinates at 0 exist. Let `A` be a commutative group scheme over `S` with an action of `O`,
smooth of relative dimension `g`, and let `s : Spec B → S` with `B` local. Then there are an open
`V` of `A`, functions `z : Fin g → Γ(A, V)` and `g × g` matrices `m(a)` over `B` (for `a` in `O`)
such that, for every ring map `φ : B → C` with induced point `t = Spec φ ≫ s`, `New.IsLieChart`
holds with the matrices `φ(m(a))`: the `z_i` are étale coordinates on `V`, the zero `C`-point lies
in `V`, and on `C`-points vanishing modulo a square-zero ideal the differentials `dz` are additive
and `a` acts on them by `φ(m(a))`. -/
lemma exists_isLieChart {g : ℕ} (hd : SmoothOfRelativeDimension g A.hom) [IsLocalRing B]
    (s : Spec B ⟶ S) :
    ∃ (V : A.left.Opens) (z : Fin g → Γ(A.left, V)), ∃ m : O → Matrix (Fin g) (Fin g) B,
      ∀ {C : CommRingCat} {t : Spec C ⟶ S} {φ : B ⟶ C}, Spec.map φ ≫ s = t →
      IsLieChart A t V z fun a : O ↦ (m a).map φ := by
  -- Work with the universal pair of infinitesimal points `Y .inl`, `Y .inr` over the square-zero
  -- extension `B ⊕ B^{2g}`, whose coordinates are the `2g` basis vectors. Every pair of such points
  -- is a pull-back of it, so the coordinates of `c • (y + y')` are linear forms over `B` in those
  -- of `y` and `y'`.
  obtain ⟨V, z, h_mem, hz⟩ := exists_isEtaleChart ((0 : mk s ⟶ A).left (closedPoint B)) hd
  have h_in {C : CommRingCat} {φ : B ⟶ C} : LandsIn (0 : mk (map φ ≫ s) ⟶ A).left V :=
    (landsIn_iff_mem.mpr h_mem).comp _
  -- `Y c` is the infinitesimal point whose `k`-th coordinate is the basis vector number `c k`.
  have h_univ_point (c : Fin g → Fin g ⊕ Fin g) :
      ∃ Y : mk (map (ofHom (inlHom B (Fin g ⊕ Fin g → B))) ≫ s) ⟶ A,
        IsInfinitesimal (ofHom (fstHom B B (Fin g ⊕ Fin g → B)).toRingHom) Y ∧
          tangentCoords z Y = inr ∘ (Pi.single · 1) ∘ c :=
    (hz.existsUnique_tangentCoords_eq h_in isSqZeroExt_fstHom _ (by simp)).exists
  choose Y hY hY_coords using h_univ_point
  let b (c : O) : Fin g → Fin g ⊕ Fin g → B := snd ∘ tangentCoords z (c • (Y .inl + Y .inr))
  exact ⟨V, z, toCols₁ ∘ b, fun ht ↦
    IsLieChart.of_tangentCoords_smul_add hz (fun {_ _} ↦ h_in)
      (fun c ↦ hz.tangentCoords_smul_add_eq_dotProduct (fun {_ _} ↦ h_in) hY hY_coords c) ht⟩

/-- Let A → S be smooth of constant relative dimension, let t : Spec C → S factor through
s : Spec B → S with B local, let the C-point y of A vanish modulo the square-zero ideal ker ψ,
and let m ∈ ℕ. If m is invertible in C, my = 0 forces y = 0; if m = 0 in C, my = 0. -/
lemma IsInfinitesimal.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero (hy : IsInfinitesimal ψ y)
    [h : IsSqZeroExt ψ]
    {g : ℕ} (hd : SmoothOfRelativeDimension g A.hom) [IsLocalRing B] (a : mk t ⟶ mk s) (m : ℕ) :
    (IsUnit (m : C) → m • y = 0 → y = 0) ∧ ((m : C) = 0 → m • y = 0) := by
  obtain ⟨V, z, mat, h_jac⟩ := exists_isLieChart (O := ℤ) hd s
  have h_lie := h_jac ((map_preimage _ =≫ s).trans a.w)
  have h_base : Spec.map (𝟙 C) ≫ t = t := by simp
  have h_in := h_lie.zero_landsIn h_base
  -- The coordinates are additive on infinitesimal points, so those of `m • y` are `m` times
  -- those of `y`.
  have h_nsmul (k : ℕ) : IsInfinitesimal ψ (k • y) := by simpa using hy.smul (k : ℤ)
  have h_add (k : ℕ) :
      tangentCoords z (k • y + y) = tangentCoords z (k • y) + tangentCoords z y :=
    h_lie.tangentCoords_add h_base (h_nsmul k) hy
  have h_dv : tangentCoords z (m • y) = (m : C) • tangentCoords z y := by
    induction m with
    | zero => simp
    | succ k ih => rw [succ_nsmul, h_add k, ih, Nat.cast_succ, add_smul, one_smul]
  -- An infinitesimal point with vanishing coordinates is zero.
  refine ⟨fun hm hmy ↦ ?_, fun hm ↦ ?_⟩
  · have h_smul_zero : (m : C) • tangentCoords z y = 0 := by
      rw [← h_dv, hmy, tangentCoords_zero]
    exact h_lie.isEtaleChart.eq_zero_of_tangentCoords_eq_zero h_in hy
      (hm.smul_eq_zero.1 h_smul_zero)
  · have h_coords_zero : tangentCoords z (m • y) = 0 := by rw [h_dv, hm, zero_smul]
    exact h_lie.isEtaleChart.eq_zero_of_tangentCoords_eq_zero h_in (h_nsmul m) h_coords_zero

/-- Let A → S be smooth of constant relative dimension, let t : Spec C → S factor through
s : Spec B → S with B local, and let the C-point y of A vanish modulo the square-zero ideal ker ψ.
If m = 0 in C, then my = 0. -/
lemma IsInfinitesimal.nsmul_eq_zero (hy : IsInfinitesimal ψ y) [IsSqZeroExt ψ] {g : ℕ}
    (hd : SmoothOfRelativeDimension g A.hom) [IsLocalRing B] (a : mk t ⟶ mk s) {m : ℕ}
    (hm : (m : C) = 0) : m • y = 0 :=
  (hy.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero hd a m).right hm

end New

end TangentCoords

/-! ## Unramified torsion sections -/

section TorsionUnramified

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory IsLocalRing Ideal Ideal.Quotient
  Spec AddMonObj

/-- For any ideal `I` of a commutative ring `R`, the canonical quotient map `R ⧸ I² → R ⧸ I` is
a square-zero extension: it is surjective and its kernel `I / I²` has square zero. -/
private lemma New.Variety.isSqZeroExt_factor_mul_self {R : Type} [CommRing R] (I : Ideal R) :
    IsSqZeroExt (CommRingCat.ofHom (factor (mul_le_right : I * I ≤ I))) := by
  refine ⟨factor_surjective mul_le_right, fun {a b} ↦ ?_⟩
  obtain ⟨a, rfl⟩ := mk_surjective a
  obtain ⟨b, rfl⟩ := mk_surjective b
  simpa [eq_zero_iff_mem, ← map_mul] using mul_mem_mul

/-- Let B be an abelian scheme of relative dimension g over a local ring R and m a natural number
invertible in R. A section x with mx = 0 that vanishes at some point of Spec R with values in a
nonzero ring K is zero. -/
lemma New.Variety.eq_zero_of_nsmul_eq_zero_of_comp_eq_zero {R K : Type} {g : ℕ} [CommRing R]
    [IsLocalRing R]
    {B : Over (Spec ⟨R⟩)} [IsAbelianScheme B] (hd : SmoothOfRelativeDimension g B.hom) {m : ℕ}
    (h_unit : IsUnit (m : R)) {x : MonoidalCategoryStruct.tensorUnit (Over (Spec ⟨R⟩)) ⟶ B}
    (h_torsion : m • x = 0) [CommRing K] [Nontrivial K] {s : Spec ⟨K⟩ ⟶ Spec ⟨R⟩}
    (h_vanish : toUnit (Over.mk s) ≫ x = 0) : x = 0 := by
  -- Let `I` be the ideal of `R` that cuts out the locus `x = 0`. Over `R / I²` the section
  -- vanishes modulo the square-zero ideal `I / I²` and is killed by the unit `m`, hence is zero. So
  -- `I ≤ I²`, and `I = 0` by Nakayama's lemma.
  -- `hI`: a ring map `γ` kills `I` exactly when `x` pulled back along `γ` factors through the
  -- zero section `ζ[B]`; `I` is finitely generated since `ζ[B]` is of finite presentation.
  obtain ⟨I, hI_fg, hI⟩ := exists_ideal_le_ker_iff_factors ζ[B].left x.left
  have : LocallyOfFinitePresentation (ζ[B].left ≫ B.hom) := by
    rw [Over.w ζ[B]]
    exact inferInstanceAs (LocallyOfFinitePresentation (𝟙 (Spec ⟨R⟩)))
  have h_fg : I.FG := hI_fg (locallyOfFinitePresentation_of_comp ζ[B].left B.hom)
  -- `R ⧸ I² → R ⧸ I` is onto, and its kernel `I / I²` has square zero.
  have h_sq : IsSqZeroExt (CommRingCat.ofHom (factor (mul_le_right : I * I ≤ I))) :=
    isSqZeroExt_factor_mul_self I
  have h_inf : IsInfinitesimal (CommRingCat.ofHom (factor (mul_le_right : I * I ≤ I)))
      (toUnit (specOver R (R ⧸ I * I)) ≫ x) := by
    -- `using!`: the composite of the two quotient maps is `mk I` only up to unfolding.
    simpa [IsInfinitesimal, eq_zero_iff_factors_zero_section, -map_comp, ← map_comp_assoc] using!
      hI (mk I)
  have h_zero : toUnit (specOver R (R ⧸ I * I)) ≫ x = 0 :=
    (h_inf.eq_zero_of_isUnit_and_nsmul_eq_zero_of_cast_eq_zero (h := h_sq) hd (toUnit _) m).1
      (h_unit.map (algebraMap R (R ⧸ I * I))) (by rw [← comp_nsmul, h_torsion, comp_zero])
  have h_le_sq : I ≤ I • I :=
    ((hI (mk (I * I))).2 (eq_zero_iff_factors_zero_section.1 h_zero)).trans_eq mk_ker
  -- `I` is proper, because `x` vanishes on the spectrum of the nonzero ring `K`.
  have h_le_ker : I ≤ RingHom.ker (preimage s).hom := by
    simpa [hI, eq_zero_iff_factors_zero_section] using h_vanish
  -- Nakayama's lemma: a finitely generated ideal inside the Jacobson radical with `I ≤ I • I`.
  have h_bot : I = ⊥ := I.eq_bot_of_le_smul_of_le_jacobson I h_fg h_le_sq
    (h_le_ker.trans ((le_maximalIdeal (RingHom.ker_ne_top _)).trans
      (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge))
  simpa [eq_zero_iff_factors_zero_section, h_bot] using hI (.id R)

end TorsionUnramified

end
