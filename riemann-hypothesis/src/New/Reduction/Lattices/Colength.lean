module

public import TauCeti.Algebra.Module.Submodule.ColengthDvd
public import Aesop.BuiltinRules
public import TauCeti.RingTheory.Valuation.ColengthDvd
public import Lib.Speed

/-!
# Colength of modules, and endomorphisms surjective up to a bounded colength

A substitute for the colength of one module in another, and the bookkeeping of such colengths under
images, preimages, sums of submodules and products of endomorphisms.

* `New.IsOntoUpToColength`, `New.IsOntoUpToColength.prod`: endomorphisms that keep `M` and are onto
  modulo `p ^ n` up to a colength dividing `p ^ l` with `l ≤ c`; the bounds `c` add under products.
-/

@[expose] public section

namespace New

open Submodule Finset Pointwise Module

variable {O V ι : Type*} [CommRing O] [AddCommGroup V] [Module O V]
  {M : Submodule O V} {z : O}

/-! ### Endomorphisms that are onto up to a bounded colength -/

/-- The endomorphism `y` of `V` keeps `M` and is onto on `M` modulo `p ^ n` up to a colength
dividing `p ^ l`, for some natural number `l ≤ c`: every finite family in `M` is carried into
`y (M) + p ^ n • M` by a square matrix whose determinant divides `p ^ l`
(see `Submodule.ColengthDvd`). -/
def IsOntoUpToColength (p : O) (M : Submodule O V) (n : ℕ) (y : End O V) (c : ℝ) : Prop :=
  M.map y ≤ M ∧ ∃ l : ℕ, l ≤ c ∧ Submodule.ColengthDvd M (M.map y ⊔ p ^ n • M) (p ^ l)

private lemma isOntoUpToColength_iff_end {s : ℕ} {y : End O V} {c : ℝ} :
    IsOntoUpToColength z M s y c ↔ y.IsOntoUpToColength M z s c := by
  simp only [IsOntoUpToColength, Module.End.isOntoUpToColength_iff]

/-- The bounds on exponents add under products. Here `IsOntoUpToColength z M s y c` says that the
endomorphism `y` keeps the submodule `M` and that, for some natural number `j ≤ c`, every finite
family in `M` is carried into `y (M) + z ^ s • M` by a square matrix whose determinant divides
`z ^ j`. If each `T l`, `l` in the list `L`, satisfies this with bound `t l`, then the product of
the `T l` satisfies it with bound the sum of the `t l`. -/
lemma IsOntoUpToColength.prod {s : ℕ} {T : ι → End O V} {t : ι → ℝ} (L : List ι)
    (hT : ∀ l ∈ L, IsOntoUpToColength z M s (T l) (t l)) :
    IsOntoUpToColength z M s (L.map T).prod (L.map t).sum :=
  isOntoUpToColength_iff_end.mpr <| Module.End.isOntoUpToColength_list_prod L
    fun l hl ↦ isOntoUpToColength_iff_end.mp (hT l hl)

/-! ### The image of a square matrix over a ring with total divisibility -/

/-- The simultaneous divisibility conditions `d j ∣ f j x` on finitely many linear forms
have colength dividing the product of the moduli. -/
lemma colengthDvd_iInf_comap_span [PreValuationRing O] (f : ι → V →ₗ[O] O) (d : ι → O)
    (s : Finset ι) : Submodule.ColengthDvd ⊤ (⨅ j ∈ s, Submodule.comap (f j) (Ideal.span {d j}))
      (∏ j ∈ s, d j) :=
  s.colengthDvd_biInf fun j _ ↦
    (Submodule.colengthDvd_inf_comap_span ⊤ (f j) (d j)).mono le_rfl inf_le_right

end New
