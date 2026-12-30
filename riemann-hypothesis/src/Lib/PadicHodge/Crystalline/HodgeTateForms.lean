module

import Mathlib.CategoryTheory.Sites.ConcreteSheafification -- shake: keep (found by bisection: without it a `DiscreteTopology (Gp _)` search below times out)
public import Aesop.BuiltinRules
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Separation.CompletelyRegular
public import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Jump
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Finite
public import Lib.PadicHodge.Crystalline.Basic
import Lib.General.NumberTheory.CoefficientRings
import Lib.PadicHodge.TateSen

/-!
# Semilinear forms of given weight: independence, finiteness, and jumps read off a basis

`New.Period.hodgeTateMaps ρ γ u` is the `PadicAlgCl p`-space of `γ`-semilinear maps `f : T → ℂ_[p]`
with `f (ρ g x) = χ(g) ^ (-u) • toGp g • f x` for `g` near `1`. Here `toGp` is the map to `Gp p`
given by the instance `[OverGp Γ p]`, and the instance `[ThePrime p]` fixes `p` as a prime. For
`toGp` of open image:
* `New.Period.hodgeTateMaps.mem_span_same_weight`: a map of weight `u` in the `ℂ_[p]`-span of maps
  `f i` of weights `k i` lies in the `PadicAlgCl p`-span of those with `k i = u`;
* `New.Period.finite_hodgeTateMaps`: if `T` is finite over `R`, each space has finite dimension;
* `New.Period.hasJumps_of_basis`: the weights of a finite `ℂ_[p]`-basis of such maps are the jumps
  (`New.Period.HasJumps`).

The same-weight span formula is Tau Ceti's `PadicComplex.mem_span_image_of_mem_hodgeTateMaps`.
In a linearly independent expansion of a weight-`u` form, comparing the Galois actions gives
`χ(g) ^ (k i - u) • g • c i = c i` near `1` for each coefficient `c i`. By Ax–Sen–Tate the
coefficient is algebraic when `k i = u`, and by Tate's vanishing theorem it is zero otherwise.

Notions from other files:
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along `toGp : Γ → G_p` of the filter
  of neighbourhoods of the identity.
* `New.cyclotomicGp`: The p-adic cyclotomic character χ of G_p = Gal(Q̄_p over Q_p) (`New.Gp`); for
  `g : Γ`, `χ g` means χ applied to `toGp g`.
* `New.Period.jump`, `New.Period.HasJumps`: the multiplicity of the jump u is the dimension over
  `PadicAlgCl p` of `hodgeTateMaps ρ γ u`; a multiset J of integers gives the jumps if each u occurs
  in J with that multiplicity.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity` for sources.
-/

@[expose] public section

namespace New.Period

open Filter Module Submodule LinearMap Fintype Finset Set RingHomClass FaithfulSMul

variable {p : ℕ} [ThePrime p] {Γ R T : Type*}
  {ι : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R] [OverGp Γ p]
  {ρ : Representation R Γ T} {γ : R →ₐ[ℤ_[p]] ℂ_[p]}

/-- The algebraic closure `PadicAlgCl p` of `ℚ_p` is algebraic over `ℤ_[p]`. -/
instance : Algebra.IsAlgebraic ℤ_[p] (PadicAlgCl p) :=
  IsFractionRing.comap_isAlgebraic_iff.mpr (PadicAlgCl.isAlgebraic _)

variable (γ) in
/-- If R is algebraic over Z_p, every Z_p-algebra homomorphism γ: R → C_p factors through a
Z_p-algebra homomorphism δ: R → Q̄_p. -/
lemma exists_algHom_lift [Algebra.IsAlgebraic ℤ_[p] R] :
    ∃ δ : R →ₐ[ℤ_[p]] PadicAlgCl p, ∀ r : R, γ r = δ r := by
  -- The values of `γ` are algebraic over `ℤ_[p]`, so they lie in the algebraically closed subfield
  -- `PadicAlgCl p` of `ℂ_[p]`; restrict the codomain of `γ` to it.
  let incl : PadicAlgCl p →ₐ[ℤ_[p]] ℂ_[p] := IsScalarTower.toAlgHom ℤ_[p] (PadicAlgCl p) ℂ_[p]
  have h_range (r : R) : γ r ∈ incl.range := by
    have h_alg : IsAlgebraic (PadicAlgCl p) (γ r) := ((Algebra.IsAlgebraic.isAlgebraic r).algHom
      γ).extendScalars (algebraMap_injective ℤ_[p] (PadicAlgCl p))
    exact Variety.IsAbsIntegrallyClosed.mem_range_of_isIntegralElem h_alg.isIntegral
  let e : PadicAlgCl p ≃ₐ[ℤ_[p]] incl.range := AlgEquiv.ofInjectiveField incl
  exact ⟨e.symm.toAlgHom.comp (γ.codRestrict _ h_range),
    fun r ↦ (congrArg Subtype.val (e.apply_symm_apply ⟨γ r, h_range r⟩)).symm⟩

/-- Tau Ceti’s twist is the `k`-th power of the cyclotomic character in `ℂ_[p]`. -/
lemma twist_eq_algebraMap_chi (k : ℤ) (g : Gp p) :
    PadicComplex.twist k g.toRingEquiv = algebraMap ℤ_[p] ℂ_[p] (cyclotomicGp g ^ k).val := by
  rw [PadicComplex.twist_def]
  rfl

/-- The local weight space uses the same cyclotomic twist as Tau Ceti, written as scalar
multiplication over `ℤ_[p]`. -/
lemma hodgeTateMaps_eq_tauceti (u : ℤ) :
    hodgeTateMaps ρ γ u = PadicComplex.hodgeTateMaps (toGp : Γ →* Gp p) ρ (RingHom.ofClass γ) u := by
  ext f
  rw [PadicComplex.mem_hodgeTateMaps]
  change (∀ x, ∀ᶠ g : Γ in nearOne Γ, f (ρ g x) = (χ g ^ (-u)).val • toGp g • f x) ↔ _
  simp only [twist_eq_algebraMap_chi, ← Algebra.smul_def]
  rfl

/-- Let R be algebraic over Z_p and let the s_i, for i in an index type ι, span T over R. If a
γ-semilinear f: T → C_p satisfies f(g s_i) = χ(g)^(−u)·g f(s_i) for g near 1, for each i, then f
lies in `New.Period.hodgeTateMaps` for u. -/
lemma mem_hodgeTateMaps_of_span [Algebra.IsAlgebraic ℤ_[p] R] {ι : Sort*} {s : ι → T}
    (hs : span R (Set.range s) = ⊤) {f : T →ₛₗ[RingHom.ofClass γ] ℂ_[p]} {u : ℤ}
    (h_gen : ∀ i : ι,
      ∀ᶠ g : Γ in nearOne Γ, f (ρ g (s i)) = (χ g ^ (-u)).val • toGp g • f (s i)) :
    f ∈ hodgeTateMaps ρ γ u := by
  rw [hodgeTateMaps_eq_tauceti]
  obtain ⟨δ, hδ⟩ := exists_algHom_lift γ
  refine PadicComplex.mem_hodgeTateMaps_of_span hs (fun r ↦ ?_) ?_
  · filter_upwards [eventually_nearOne_apply_eq Γ (δ r)] with g hg
    simp [hδ, hg]
  · rintro _ ⟨i, rfl⟩
    simpa only [nearOne, twist_eq_algebraMap_chi, Algebra.smul_def] using! h_gen i

/-- Let `toGp` have open image (as the instance `OverGp Γ p` gives). Here
`hodgeTateMaps ρ γ k` is the Q̄_p-space of γ-semilinear maps f : T → ℂ_p with f(ρ g x) = χ(g)^(−k) •
toGp(g) • f(x) for g near 1, where χ is the cyclotomic character. If f_i lies in
`New.Period.hodgeTateMaps` for k_i, and φ in `New.Period.hodgeTateMaps` for u lies in the ℂ_p-span
of the f_i, then φ lies in the ℚ̄_p-span of the f_i with k_i = u. -/
lemma hodgeTateMaps.mem_span_same_weight {k : ι → ℤ} {f : ι → T →ₛₗ[RingHom.ofClass γ] ℂ_[p]}
    (hf : ∀ i : ι, f i ∈ hodgeTateMaps ρ γ (k i)) {u : ℤ} {φ : T →ₛₗ[RingHom.ofClass γ] ℂ_[p]}
    (hφ : φ ∈ hodgeTateMaps ρ γ u) (hφ_span : φ ∈ span ℂ_[p] (Set.range f)) :
    φ ∈ span (PadicAlgCl p) (f '' {i : ι | k i = u}) := by
  have h_range : Set.range (toGp : Γ →* Gp p) ∈ nhds (1 : Gp p) :=
    (OverGp.isOpen_range (Γ := Γ) (p := p)).out.mem_nhds (one_mem (MonoidHom.range toGp))
  simp only [hodgeTateMaps_eq_tauceti] at hf hφ
  exact PadicComplex.mem_span_image_of_mem_hodgeTateMaps h_range hf hφ hφ_span

variable [F : Module.Finite R T]

/-- If `T` is finite over `R`, the `γ`-semilinear maps `T → ℂ_[p]` form a finite-dimensional
`ℂ_[p]`-space. -/
instance : Module.Finite ℂ_[p] (T →ₛₗ[RingHom.ofClass γ] ℂ_[p]) := by
  -- a semilinear map is determined by its values on finitely many generators of `T`
  obtain ⟨n, x, hx⟩ := F.exists_fin
  exact .of_injective (pi fun i ↦ id.flip (x i)) fun f g hfg ↦ ext_on_range hx (congrFun hfg)

/-- If `toGp` has open image (as the instance `OverGp Γ p` gives) and T is finite over R, the
ℚ̄_p-space `New.Period.hodgeTateMaps` for γ and u is finite-dimensional, for every integer u. -/
instance finite_hodgeTateMaps (u : ℤ) : Module.Finite (PadicAlgCl p) (hodgeTateMaps ρ γ u) := by
  rw [hodgeTateMaps_eq_tauceti]
  exact PadicComplex.finite_hodgeTateMaps
    ((OverGp.isOpen_range (Γ := Γ) (p := p)).out.mem_nhds (one_mem (MonoidHom.range toGp))) u

omit F in
/-- Let `toGp` have open image (as the instance `OverGp Γ p` gives). If a finite ℂ_p-basis b of
the γ-semilinear maps has each `b i` in `New.Period.hodgeTateMaps` for `u i`, then the `u i` are
the jumps (`New.Period.HasJumps`). -/
lemma hasJumps_of_basis [Fintype ι] {u : ι → ℤ} {b : Basis ι ℂ_[p] (T →ₛₗ[RingHom.ofClass γ] ℂ_[p])}
    (hb_mem : ∀ i : ι, b i ∈ hodgeTateMaps ρ γ (u i)) :
    HasJumps ρ γ (univ.val.map u) := fun v ↦ by
  simp only [hodgeTateMaps_eq_tauceti] at hb_mem
  rw [jump, hodgeTateMaps_eq_tauceti, ← PadicComplex.hodgeTateJump_def]
  exact (PadicComplex.hasHodgeTateJumps_iff _ _ _ _).1 (PadicComplex.hasHodgeTateJumps_of_basis
    ((OverGp.isOpen_range (Γ := Γ) (p := p)).out.mem_nhds (one_mem (MonoidHom.range toGp)))
    b hb_mem) v

end New.Period
