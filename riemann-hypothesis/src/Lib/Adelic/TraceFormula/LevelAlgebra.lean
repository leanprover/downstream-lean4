module

public import TauCeti.LinearAlgebra.End.Restrict
public import Lib.Adelic.Hecke.Basic

/-!
# The elements of a group algebra that keep a level

For a representation `ρ` of a group `G` over a commutative ring `R` and a subgroup `K`, the elements
of the group algebra `R[G]` that map `K`-fixed vectors to `K`-fixed vectors form an algebra, and it
acts on the `K`-fixed vectors.

Notions from other files:

* `levelSpace ρ K`: the subspace of the vectors that `ρ k` fixes for every `k ∈ K`.

## Relation to the literature

Known result: the elements of a group algebra that keep the vectors fixed by a subgroup, and their
action on these vectors. The related class sums are in `Lib.Adelic.Hecke.ClassSums`.
-/

@[expose] public section

noncomputable section

namespace New

open MonoidAlgebra

variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
  (ρ : Representation R G M) (K : Subgroup G)

/-- The elements of the group algebra that map `K`-fixed vectors of `ρ` to `K`-fixed vectors. -/
def levelAlgebra : Subalgebra R R[G] where
  carrier := {a : R[G] | ∀ y ∈ levelSpace ρ K, ρ.asAlgebraHom a y ∈ levelSpace ρ K}
  mul_mem' {a b} ha hb y hy := by
    simpa using ha _ (hb y hy)
  add_mem' {a b} ha hb y hy := by
    simpa using add_mem (ha y hy) (hb y hy)
  algebraMap_mem' c y hy := by
    simpa using Submodule.smul_mem (levelSpace ρ K) c hy

variable {ρ K} in
/-- An element `a` of `R[G]` lies in `levelAlgebra ρ K` if and only if
`ρ.asAlgebraHom a` sends every `K`-invariant vector in `M` into
`levelSpace ρ K`. -/
lemma mem_levelAlgebra {a : R[G]} :
    a ∈ levelAlgebra ρ K ↔ ∀ y ∈ levelSpace ρ K, ρ.asAlgebraHom a y ∈ levelSpace ρ K :=
  Iff.rfl

/-- The action of `levelAlgebra ρ K` on the `K`-fixed vectors. -/
def levelAction : levelAlgebra ρ K →ₐ[R] Module.End R (levelSpace ρ K) :=
  (ρ.asAlgebraHom.comp (levelAlgebra ρ K).val).restrictEnd (levelSpace ρ K)
    fun a ↦ a.property

/-- On a fixed vector, the level action agrees with the ambient group algebra action. -/
lemma coe_levelAction_apply (a : levelAlgebra ρ K) (y : levelSpace ρ K) :
    (levelAction ρ K a y : M) = ρ.asAlgebraHom a y :=
  AlgHom.coe_restrictEnd_apply _ _ _ a y

variable (R) in
/-- The elements of the group algebra that keep the `K`-fixed vectors in every representation of
`G` on an `R`-module in `Type`. -/
def universalLevelAlgebra : Subalgebra R R[G] :=
  ⨅ (M : Type) (_ : AddCommGroup M) (_ : Module R M) (ρ : Representation R G M), levelAlgebra ρ K

variable {K} in
/-- An element of `R[G]` lies in `universalLevelAlgebra R K` iff, for every representation `ρ` of
`G` on an `R`-module in `Type`, it lies in `levelAlgebra ρ K`, i.e. keeps the `K`-fixed vectors. -/
lemma mem_universalLevelAlgebra {a : R[G]} :
    a ∈ universalLevelAlgebra R K ↔ ∀ (M : Type) [AddCommGroup M] [Module R M]
      (ρ : Representation R G M), a ∈ levelAlgebra ρ K := by
  simp only [universalLevelAlgebra, Algebra.mem_iInf]

/-- For every representation `ρ` of `G` on an `R`-module in `Type`, the algebra
`universalLevelAlgebra R K` is contained in `levelAlgebra ρ K`. -/
lemma universalLevelAlgebra_le {M : Type} [AddCommGroup M] [Module R M] (ρ : Representation R G M) :
    universalLevelAlgebra R K ≤ levelAlgebra ρ K :=
  fun _ ha ↦ mem_universalLevelAlgebra.mp ha M ρ

end New

end
