module

public import Lib.Adelic.Adeles.Basic
import Lib.Adelic.Adeles.AdditiveCharacter
import TauCeti.MeasureTheory.Measure.Haar.LogNorm

/-!
# Principal ideles and a majorant on the complex torus

* `New.principalAdeleUnits`: the principal ideles, a discrete subgroup of the units of the adele
  ring.
* `New.integrable_prod_inv_one_add_log_sq`: `∏ x, (1 + (log |a x|) ^ 2)⁻¹` is integrable for Haar
  measure on `(ι → ℂ)ˣ`; it serves as a majorant at the infinite places.

Notions from other files:

* `New.CMType E`: E is a CM number field with, for each infinite place, a chosen complex embedding
  inducing it.
* `New.toAdele`: the diagonal embedding of E in its adeles, given at the infinite places by the
  chosen embeddings.
* `New.ratAdeles E`: the image of E under `New.toAdele`, a lattice in the adeles.
-/

@[expose] public section

namespace New

open MeasureTheory Measure

variable (E : Type*) {ι : Type*} [Field E] [CMType E]

/-- The principal ideles: the image of E^× in the unit group of the adeles. -/
noncomputable def principalAdeleUnits : Subgroup (𝔸 E)ˣ :=
  (Units.map (toAdele (E := E)).toMonoidHom).range

/-- For a CM field E, the principal ideles, that is the image of E^× in the units of the adele ring,
form a discrete subgroup: they map into the discrete set `New.ratAdeles E`, the image of E in the
adeles. -/
instance : DiscreteTopology (principalAdeleUnits E) := by
  -- The principal ideles lie in the preimage of the discrete set of rational adeles.
  have h_rat : IsDiscrete (ratAdeles E : Set (𝔸 E)) :=
    ⟨isCovolOneLattice_ratAdeles.toDiscreteTopology⟩
  have h_subset :
      (principalAdeleUnits E : Set (𝔸 E)ˣ) ⊆ Units.val ⁻¹' (ratAdeles E : Set (𝔸 E)) := by
    simp [principalAdeleUnits, ratAdeles, Set.range_subset_iff]
  have h_discrete : IsDiscrete (Units.val ⁻¹' (ratAdeles E : Set (𝔸 E))) :=
    h_rat.preimage (by fun_prop) Units.val_injective
  exact (h_discrete.mono h_subset).to_subtype

/-- Every coordinate of a unit in `ι → R` is nonzero when `R` is nontrivial. -/
@[simp]
lemma piUnits_val_apply_ne_zero {R : Type*} [MonoidWithZero R] [Nontrivial R] (a : (ι → R)ˣ)
    (x : ι) : a.val x ≠ 0 := (a.isUnit.apply x).ne_zero

variable [Fintype ι]

/-- For a finite index type `ι`, the function `a ↦ ∏ x, (1 + (log |a x|) ^ 2)⁻¹` on the group
`(ι → ℂ)ˣ` is integrable for any Haar measure `μ`. -/
lemma integrable_prod_inv_one_add_log_sq {μ : Measure (ι → ℂ)ˣ} [IsHaarMeasure μ] :
    Integrable (fun a : (ι → ℂ)ˣ ↦ ∏ x : ι, (1 + Real.log ‖a.val x‖ ^ 2)⁻¹) μ :=
  μ.integrable_prod_inv_one_add_log_norm_sq

end New
