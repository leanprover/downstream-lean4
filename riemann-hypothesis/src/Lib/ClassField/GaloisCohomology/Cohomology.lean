module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyIso
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LinearComparison
public import Lib.ClassField.GaloisCohomology.ClassCounts

/-!
# The cohomology of a discrete module

The cohomology `Hⁿ(Γ, A)` of a discrete module `A : New.DiscreteModule R Γ` is Mathlib's continuous
cohomology `continuousCohomology n` of the underlying discrete abelian group with its `Γ`-action, so
the object does not depend on `R`. The `R`-module structure comes from functoriality: `r` acts by
the map induced by `m ↦ r • m`. The explicit formulae in low degrees are API, through Tau Ceti's
comparisons of explicit cocycles with Mathlib's continuous cohomology.

* `New.DiscreteModule.H`: the cohomology `Hⁿ(Γ, A)`, with its `R`-module structure.
* `New.DiscreteModule.π₁`, `New.DiscreteModule.ker_π₁`: the `R`-linear map from the continuous
  1-cocycles onto `H¹(Γ, A)`, with kernel the coboundaries.
* `New.DiscreteModule.π₂`, `New.DiscreteModule.H2EquivH`: the `R`-linear map from the continuous
  2-cocycles onto `H²(Γ, A)`, for a locally compact `Γ`, and the identification of the explicit
  `New.DiscreteModule.H2` with `H²(Γ, A)`.
* `New.DiscreteModule.card_eq_card_map_π₁_mul_card_inf_B1`,
  `New.DiscreteModule.length_eq_length_map_π₁_add_length_inf_B1`: the counts of
  `Lib.ClassField.GaloisCohomology.ClassCounts` for the classes in `H¹(Γ, A)`.

The scalar action on cohomology and the linearity of the comparisons in degrees one and two come
from Tau Ceti.

## Relation to the literature

Known; see J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, Ch. I, §2.
-/

@[expose] public section

noncomputable section

namespace New.DiscreteModule

open CategoryTheory TauCeti.ContCohomology Module

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] (A : DiscreteModule R Γ)

attribute [local instance] distribMulAction

local instance : SMulCommClass Γ R A where
  smul_comm g r m := (A.ρ g).map_smul r m

/-! ### The object and its `R`-module structure -/

section

variable [IsTopologicalGroup Γ]

/-- The continuous cohomology `Hⁿ(Γ, A)` of a discrete module `A`: Mathlib's
`continuousCohomology n` of `A` as a topological representation over `ℤ`.

Reference: [Neukirch, Schmidt and Wingberg, *Cohomology of Number Fields*
(Chapter I, §2, Definition (1.2.2))][neukirch-schmidt-wingberg2008]. -/
def H (n : ℕ) : Type := continuousCohomology n A.toTopRep

instance (n : ℕ) : AddCommGroup (A.H n) :=
  inferInstanceAs (AddCommGroup (continuousCohomology n A.toTopRep))

/-- The action of `R` on `Hⁿ(Γ, A)`: `r` acts by the map induced by `m ↦ r • m`. -/
def smulRingHom (n : ℕ) : R →+* AddMonoid.End (A.H n) :=
  TauCeti.ContinuousCohomology.smulRingHom R Γ A n

instance (n : ℕ) : Module R (A.H n) := Module.compHom (A.H n) (A.smulRingHom n)

/-! ### Degree one -/

/-- The `R`-linear map sending a continuous 1-cocycle of `A` to its class in `H¹(Γ, A)`. -/
def π₁ : Z1 A.ρ →ₗ[R] A.H 1 where
  toFun := A.classMap
  map_add' := map_add A.classMap
  map_smul' r z := by
    let c : TauCeti.ContCohomology.Z1 Γ A := ⟨z, A.Z1_toAddSubgroup ▸ z.property⟩
    change _ = r • explicitH1AddEquivContinuousCohomology Γ A (c : TauCeti.ContCohomology.H1 Γ A)
    rw [← explicitH1AddEquivContinuousCohomology_smul, TauCeti.ContCohomology.H1.smul_mk]
    rfl

lemma π₁_surjective : Function.Surjective A.π₁ := A.classMap_surjective

/-- A continuous 1-cocycle has class `0` in `H¹(Γ, A)` exactly when it is a coboundary. -/
lemma ker_π₁ : LinearMap.ker A.π₁ = B1 A.ρ :=
  Submodule.toAddSubgroup_injective A.ker_classMap

/-- A group `W` of continuous 1-cocycles has as many elements as its classes in `H¹(Γ, A)` times
its intersection with the coboundaries. -/
theorem card_eq_card_map_π₁_mul_card_inf_B1 (W : Submodule R (Z1 A.ρ)) :
    Nat.card W = Nat.card (W.map A.π₁) * Nat.card ↥(W ⊓ B1 A.ρ) :=
  card_eq_card_map_mul_card_inf_B1 A.classMap A.ker_classMap W.toAddSubgroup

/-- A module `W` of continuous 1-cocycles has the length of its classes in `H¹(Γ, A)` plus that of
its intersection with the coboundaries. -/
theorem length_eq_length_map_π₁_add_length_inf_B1 (W : Submodule R (Z1 A.ρ)) :
    length R W = length R (W.map A.π₁) + length R ↥(W ⊓ B1 A.ρ) :=
  length_eq_length_map_add_length_inf_B1 A.π₁ A.ker_π₁ W

/-- The explicit `H¹`, continuous 1-cocycles modulo coboundaries, is `H¹(Γ, A)`, `R`-linearly.

Reference: [Neukirch, Schmidt and Wingberg, *Cohomology of Number Fields*
(Chapter I, §2, the group H^1(G, A), p. 15)][neukirch-schmidt-wingberg2008]. -/
def quotEquivH1 : (Z1 A.ρ ⧸ B1 A.ρ) ≃ₗ[R] A.H 1 :=
  (Submodule.quotEquivOfEq _ _ A.ker_π₁.symm).trans (A.π₁.quotKerEquivOfSurjective A.π₁_surjective)

end

/-! ### Restriction in degree one -/

section Restriction

variable {G : Type} [Group G] [TopologicalSpace G] (φ : G →ₜ* Γ)

/-- Restriction of continuous 1-cocycles along a continuous homomorphism `φ : G → Γ`:
`z ↦ z ∘ φ`. -/
def resZ1 : Z1 A.ρ →ₗ[R] Z1 (A.restrictAlong φ).ρ where
  toFun z := ⟨fun g ↦ (z : Γ → A) (φ g), z.property.1.comp φ.continuous, fun g h ↦
    (congrArg (z : Γ → A) (map_mul φ g h)).trans (z.property.2 (φ g) (φ h))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coe_resZ1_apply (z : Z1 A.ρ) (g : G) : (A.resZ1 φ z : G → A) g = (z : Γ → A) (φ g) := rfl

lemma resZ1_mem_B1 {z : Z1 A.ρ} (hz : z ∈ B1 A.ρ) : A.resZ1 φ z ∈ B1 (A.restrictAlong φ).ρ := by
  obtain ⟨m, hm⟩ := mem_B1_iff.1 hz
  exact mem_B1_iff.2 ⟨m, fun g ↦ hm (φ g)⟩

variable [IsTopologicalGroup Γ] [IsTopologicalGroup G]

-- This belongs in Tau Ceti: restriction on `H¹` with its value on classes of cocycles.
/-- Restriction `H¹(Γ, A) → H¹(G, A)` along a continuous homomorphism `φ : G → Γ`, on classes of
cocycles `z ↦ z ∘ φ`. -/
def resH1 : A.H 1 →ₗ[R] (A.restrictAlong φ).H 1 :=
  (A.restrictAlong φ).quotEquivH1.toLinearMap ∘ₗ
    (B1 A.ρ).mapQ (B1 (A.restrictAlong φ).ρ) (A.resZ1 φ) (fun _ hz ↦ A.resZ1_mem_B1 φ hz) ∘ₗ
      A.quotEquivH1.symm.toLinearMap

@[simp]
lemma resH1_π₁ (z : Z1 A.ρ) : A.resH1 φ (A.π₁ z) = (A.restrictAlong φ).π₁ (A.resZ1 φ z) := by
  have h : A.quotEquivH1.symm (A.π₁ z) = Submodule.Quotient.mk z :=
    (LinearEquiv.symm_apply_eq _).2 rfl
  simp only [resH1, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, h,
    Submodule.mapQ_apply]
  rfl

end Restriction

/-! ### Degree two -/

/-- The continuous 2-cocycles of `A` are Tau Ceti's continuous 2-cocycles of the action. -/
theorem Z2_toAddSubgroup : (Z2 A.ρ).toAddSubgroup = TauCeti.ContCohomology.Z2 Γ A := by
  ext f
  simp only [Submodule.mem_toAddSubgroup, TauCeti.ContCohomology.mem_Z2_iff,
    groupCohomology.IsCocycle₂]
  refine and_congr Iff.rfl (forall₃_congr fun g h k ↦ ?_)
  change f (g * h, k) = f (g, h * k) - f (g, h) + A.ρ g (f (h, k)) ↔
    f (g * h, k) + f (g, h) = A.ρ g (f (h, k)) + f (g, h * k)
  constructor <;> intro h_eq
  · rw [h_eq]; abel
  · rw [eq_sub_of_add_eq h_eq]; abel

/-- The 2-coboundaries of `A` are Tau Ceti's 2-coboundaries. -/
theorem B2_toAddSubgroup : (B2 A.ρ).toAddSubgroup = TauCeti.ContCohomology.B2 Γ A := by
  ext f
  simp only [Submodule.mem_toAddSubgroup, TauCeti.ContCohomology.mem_B2_iff]
  refine exists_congr fun c ↦ and_congr Iff.rfl ⟨fun h ↦ funext fun ⟨g, g'⟩ ↦ ?_, ?_⟩
  · rw [d1_apply, h g g']
    rfl
  · rintro rfl g g'
    rw [d1_apply]
    rfl

variable [IsTopologicalGroup Γ] [LocallyCompactSpace Γ]

/-- The map sending a continuous 2-cocycle of `A` to its class in `H²(Γ, A)`, through Tau Ceti's
explicit `H²`. -/
def classMap₂ : Z2 A.ρ →+ continuousCohomology 2 A.toTopRep :=
  (explicitH2AddEquivContinuousCohomology Γ A).toAddMonoidHom.comp <|
    (QuotientAddGroup.mk' _).comp (AddSubgroup.inclusion A.Z2_toAddSubgroup.le)

/-- The `R`-linear map sending a continuous 2-cocycle of `A` to its class in `H²(Γ, A)`. -/
def π₂ : Z2 A.ρ →ₗ[R] A.H 2 where
  toFun := A.classMap₂
  map_add' := map_add A.classMap₂
  map_smul' r z := by
    let c : TauCeti.ContCohomology.Z2 Γ A := ⟨z, A.Z2_toAddSubgroup ▸ z.property⟩
    change _ = r • explicitH2AddEquivContinuousCohomology Γ A (c : TauCeti.ContCohomology.H2 Γ A)
    rw [← explicitH2AddEquivContinuousCohomology_smul, TauCeti.ContCohomology.H2.smul_mk]
    rfl

lemma π₂_surjective : Function.Surjective A.π₂ := by
  refine (explicitH2AddEquivContinuousCohomology Γ A).surjective.comp <|
    (QuotientAddGroup.mk'_surjective _).comp fun z ↦ ⟨⟨z, ?_⟩, rfl⟩
  rw [← Submodule.mem_toAddSubgroup, A.Z2_toAddSubgroup]
  exact z.property

/-- A continuous 2-cocycle has class `0` in `H²(Γ, A)` exactly when it is the coboundary of a
continuous 1-cochain. -/
lemma ker_π₂ : LinearMap.ker A.π₂ = (B2 A.ρ).comap (Z2 A.ρ).subtype := by
  ext z
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype,
    ← Submodule.mem_toAddSubgroup, A.B2_toAddSubgroup]
  change @Eq (continuousCohomology 2 A.toTopRep : Type) (A.classMap₂ z) 0 ↔ _
  simp only [classMap₂, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom,
    EmbeddingLike.map_eq_zero_iff, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf]
  rfl

/-- The explicit `H²(Γ, A)`, continuous 2-cocycles modulo coboundaries, is the cohomology
`H²(Γ, A)`.

Reference: [Neukirch, Schmidt and Wingberg, *Cohomology of Number Fields*
(Chapter I, §2, inhomogeneous cochains, p. 14)][neukirch-schmidt-wingberg2008]. -/
def H2EquivH : A.H2 ≃ₗ[R] A.H 2 :=
  (Submodule.quotEquivOfEq _ _ A.ker_π₂.symm).trans
    (A.π₂.quotKerEquivOfSurjective A.π₂_surjective)


end New.DiscreteModule
