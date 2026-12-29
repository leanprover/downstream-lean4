module

import Mathlib.Algebra.Divisibility.Prod
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
public import TauCeti.RingTheory.Hilbert90.TameLevel
import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import Lib.GaloisRep.BaseChange.Defs
import Lib.Adelic.Adeles.AdditiveCharacter
import TauCeti.RingTheory.Hilbert90.Profinite

/-!
# Hilbert 90 for GL_n and units under tame actions on Artinian, finite or profinite rings

This file gives versions of Hilbert's theorem 90, with congruence conditions, for a ring
endomorphism `σ` of finite order of a finite, Artinian or profinite ring. It proves Hilbert 90 for
`GL n` and for units at level `m`, and the surjectivity of the norm onto fixed units `≡ 1 mod m`.
`TauCeti.TameHilbert90.IsTameAtLevel σ p m` means: `σ ^ p = 1` with `0 < p`, `σ m = m`, some
element has trace `1` modulo `m`, and no `σ ^ i` with `0 < i < p` is trivial modulo a prime not
containing `m`.
`New.IsProfiniteRing R` means: every sequence `x` has a unique `L` with `x N ≡ L` modulo each
natural number `M ≠ 0`, for `N` in a set of the hyperfilter.
`New.twistedNorm τ p δ` is the twisted norm `δ · τ δ ⋯ τ^(p-1) δ` of `δ` in a monoid.

## Main definitions and results

* `TauCeti.TameHilbert90.IsTameAtLevel.hilbert90_gl`,
  `TauCeti.TameHilbert90.IsTameAtLevel.hilbert90_unit`: a cocycle `≡ 1 mod m` is a coboundary of an
  element `≡ 1 mod m`, for `GL n` and for units.
* `TauCeti.TameHilbert90.IsTameAtLevel.exists_prod_range_pow_apply_eq`: a fixed unit `≡ 1 mod m` is
  the norm of a unit `≡ 1 mod m`.

Tau Ceti proves these over Artinian and finite rings, and over profinite rings by passing to the
limit over the finite quotients; this file states them with `New.twistedNorm` and
`New.IsProfiniteRing`.

## Relation to the literature

Known result: Hilbert 90 for GL_n and norm surjectivity on units, cyclic action, congruence level.
This is done over Artinian, finite or profinite rings, where the action need only be free away from
an invariant element m and have an element of trace one modulo m. Cocycles, coboundaries and units
are congruent to 1 modulo m. Source: A. Speiser 1919;
J.-P. Serre, Corps locaux, 1962, Ch. X §1 Prop. 3 and Ch. V §2; S. Chase, D. Harrison, A. Rosenberg,
Galois theory and Galois cohomology of commutative rings, Mem. AMS 52, 1965; for the norm on O[γ],
P. Scholze, The Langlands-Kottwitz approach for some simple Shimura varieties, 2013, Lemma 2.2.
-/

@[expose] public section

section TameDescent

open Matrix Finset Filter Subgroup Nat Function Ideal Quotient MulEquiv Algebra
open TauCeti.TameHilbert90

namespace New

variable {R n B : Type*} [CommRing R] [CommRing B] [Fintype n] {σ : R →+* R} {p : ℕ} {m x : R}

/-! ### Norms -/

/-- For a ring endomorphism `σ` of `R`, an element `m` and `p : ℕ`, the `p`-th iterate of
`y ↦ m * σ y` sends `x` to the norm `∏ i < p, (σ ^ i) m` times `(σ ^ p) x`. -/
lemma iterate_mul_apply :
    ∀ x : R, (fun y : R ↦ m * σ y)^[p] x = (∏ i ∈ range p, (σ ^ i) m) * (σ ^ p) x := by
  intro x
  simpa only [MonoidHom.twistedNorm_ringHom_eq_prod_pow, RingHom.coe_pow] using!
    MonoidHom.iterate_mul_map_eq_twistedNorm_mul (σ : R →* R) m p x

/-! ### Profinite rings -/

/-- The ring of integral finite adeles of a number field E satisfies the profiniteness condition
`New.IsProfiniteRing`. -/
lemma isProfiniteRing_intAdeles {E : Type*} [Field E] [NumberField E] : IsProfiniteRing (Ô E) := by
  -- `Ô E` is compact Hausdorff, so `x` has a unique limit along `hyperfilter ℕ`; the sets
  -- `M • Ô E`, `M ≠ 0`, are a basis of neighbourhoods of `0`, so this is the limit in
  -- `IsProfiniteRing`.
  intro x
  have h_basis :
      (nhds (0 : 𝔸f E)).HasBasis (fun M : ℕ ↦ M ≠ 0) fun M : ℕ ↦ (fun y : 𝔸f E ↦ M • y) '' Ô E :=
    ⟨fun U ↦ by aesop (add simp mem_nhds_zero_finAdele_iff)⟩
  have key (L : Ô E) :
      (∀ M : ℕ, M ≠ 0 → ∀ᶠ N : ℕ in hyperfilter ℕ, (M : Ô E) ∣ x N - L) ↔
        ((hyperfilter ℕ).map x).lim = L := by
    -- the limit along the ultrafilter is a limit in the sense of `Tendsto` in `𝔸f E`
    rw [Ultrafilter.lim_eq_iff_le_nhds, Ultrafilter.coe_map]
    change _ ↔ Tendsto x (hyperfilter ℕ) (nhds L)
    rw [tendsto_subtype_rng, ← tendsto_sub_nhds_zero_iff, h_basis.tendsto_right_iff]
    simp [dvd_def, Subtype.ext_iff, eq_comm]
  simpa only [key] using existsUnique_eq'

private theorem isProfiniteRing_iff_tauCeti {S : Type*} [CommRing S] :
    IsProfiniteRing S ↔ TauCeti.IsProfiniteRing S :=
  ⟨fun h ↦ ⟨h⟩, fun h ↦ h.existsUnique_ultralim⟩

/-- If `R` is profinite (`New.IsProfiniteRing`), so is every ring `B` that is isomorphic as an
additive group to `n → R`, through `coords`, for a finite type `n`. -/
lemma IsProfiniteRing.of_addEquiv_pi (hR : IsProfiniteRing R) (coords : B ≃+ (n → R)) :
    IsProfiniteRing B := by
  have : TauCeti.IsProfiniteRing R := isProfiniteRing_iff_tauCeti.mp hR
  exact isProfiniteRing_iff_tauCeti.mpr (TauCeti.IsProfiniteRing.of_addEquiv coords)

/-- If `R` is profinite (`New.IsProfiniteRing`) and `σ` is tame at level `0`, so that `σ ^ p = 1`
and some element of `R` has trace `1`, then the subring `σ.eqLocus 1` of elements fixed by `σ` is
profinite. -/
lemma IsProfiniteRing.eqLocus (hR : IsProfiniteRing R) (h_tame : IsTameAtLevel σ p 0) :
    IsProfiniteRing (σ.eqLocus 1) := by
  let : TauCeti.IsProfiniteRing R := ⟨hR⟩
  obtain ⟨e, he⟩ := h_tame.exists_dvd_sum_range_pow_sub_one
  apply (TauCeti.isProfiniteRing_eqLocus h_tame.pow_eq_one (e := e) ?_).existsUnique_ultralim
  simpa [sub_eq_zero] using he

/-! ### Hilbert 90 and norms at level `m` -/

variable [DecidableEq n]

/-- Hilbert 90 for `GL n` at level `m`. Let `R` be Artinian or profinite, and let `σ` be tame at
level `m`, meaning `σ m = m`, `σ ^ p = 1` with `0 < p`, some `e` has `∑ i < p, (σ ^ i) e ≡ 1 mod m`,
and for `0 < i < p` every prime ideal modulo which `σ ^ i` is the identity contains `m`. If
`c = 1 + m • Y` is invertible with `c · σ c ⋯ σ^(p-1) c = 1` (`σ` applied entrywise), then
`c = k · (σ k)⁻¹`, written `c · σ k = k`, for an invertible `k = 1 + m • W`. Tau Ceti proves this
over Artinian rings (`TauCeti.TameHilbert90.IsTameAtLevel.exists_mul_map_eq_of_twistedNorm_eq_one`)
and over profinite rings (the same name with `_of_isProfiniteRing`). -/
lemma _root_.TauCeti.TameHilbert90.IsTameAtLevel.hilbert90_gl
    (h_tame : IsTameAtLevel σ p m) (hR : IsArtinianRing R ∨ IsProfiniteRing R) (c : GL n R)
    {Y : Matrix n n R} (hY : c.val = 1 + m • Y)
    (hc : twistedNorm (GeneralLinearGroup.map σ) p c = 1) :
    ∃ k : GL n R, ∃ W : Matrix n n R, c * k.val.map σ = k ∧ k.val = 1 + m • W := by
  -- `New.twistedNorm` is Tau Ceti's `MonoidHom.twistedNorm`, written as a product of iterates
  have hc' : MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p c = 1 := by
    rwa [MonoidHom.twistedNorm_eq_list_prod_iterate]
  obtain ⟨k, W, hk, hW⟩ : ∃ k : GL n R, ∃ W : Matrix n n R,
      c * GeneralLinearGroup.map σ k = k ∧ k.val = 1 + m • W := by
    rcases hR with hart | hR
    · exact h_tame.exists_mul_map_eq_of_twistedNorm_eq_one c hY hc'
    · have : TauCeti.IsProfiniteRing R := isProfiniteRing_iff_tauCeti.mp hR
      exact h_tame.exists_mul_map_eq_of_twistedNorm_eq_one_of_isProfiniteRing c hY hc'
  exact ⟨k, W, congrArg Units.val hk, hW⟩

/-- Hilbert 90 for units at level `m`: let the commutative ring `R` be Artinian or profinite
(`IsProfiniteRing`: every sequence has a unique limit along the hyperfilter for the topology of the
ideals `(M)`). Let `σ` be tame at level `m` (`IsTameAtLevel σ p m`: `σ m = m`, `0 < p`, `σ ^ p = 1`,
some `e` has trace `∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime ideal modulo
which `σ ^ i` is the identity contains `m`). Then every unit `x ≡ 1 mod m` of norm
`x · σ x ⋯ σ^(p-1) x = 1` is `g / σ g`, i.e. `x * σ g = g`, for a unit `g ≡ 1 mod m`. -/
lemma _root_.TauCeti.TameHilbert90.IsTameAtLevel.hilbert90_unit
    (h_tame : IsTameAtLevel σ p m) (hR : IsArtinianRing R ∨ IsProfiniteRing R) (hx : IsUnit x)
    (hx_one : m ∣ x - 1) (hx_norm : ∏ i ∈ range p, (σ ^ i) x = 1) :
    ∃ g : Rˣ, m ∣ g - 1 ∧ x * σ g = g := by
  -- apply `hilbert90_gl` to the `1 × 1` matrix `x` and take the determinant of the solution
  obtain ⟨y, hy⟩ : ∃ y : R, x - 1 = m * y := hx_one
  let c : GL Unit R := diagGL fun _ : Unit ↦ hx.unit
  have hc_val : c.val = 1 + m • of fun _ _ ↦ y := by
    ext i j
    simpa [c] using eq_add_of_sub_eq' hy
  have hc_norm : twistedNorm (GeneralLinearGroup.map σ) p c = 1 := by aesop
  obtain ⟨k, W, hk, hW⟩ := h_tame.hilbert90_gl hR c hc_val hc_norm
  -- `k` is a `1 × 1` matrix, so its determinant is its only entry
  refine ⟨k.det, ?_, ?_⟩
  · have h_det : (k.det : R) = 1 + m * W () () := by simp [hW]
    rw [h_det, add_sub_cancel_left]
    exact dvd_mul_right m _
  · have h_entry : (c.val * k.val.map σ) () () = k.val () () := by rw [hk]
    simpa [c] using h_entry

/-- Norms for a tame action at level `m`, meaning that `σ m = m`, `σ ^ p = 1` with `0 < p`, some `e`
has trace `∑ i < p, (σ ^ i) e ≡ 1 mod m`, and for `0 < i < p` every prime modulo which `σ ^ i` is
the identity contains `m`. If the commutative ring `R` is finite or profinite, every `σ`-fixed unit
`x ≡ 1 mod m` is the norm `z · σ z ⋯ σ^(p-1) z` of a unit `z` with `z ≡ 1` and `z⁻¹ ≡ 1 mod m`.

This generalizes [Scholze, *The Langlands-Kottwitz approach for some simple Shimura varieties*
(Lemma 2.2, p. 6 (arXiv v2))][scholze2013]. -/
lemma _root_.TauCeti.TameHilbert90.IsTameAtLevel.exists_prod_range_pow_apply_eq
    (h_tame : IsTameAtLevel σ p m) (hR : Finite R ∨ IsProfiniteRing R) (hx : IsUnit x)
    (hσx : σ x = x) (hx_one : m ∣ x - 1) :
    ∃ z : Rˣ, m ∣ z - 1 ∧ m ∣ z⁻¹ - 1 ∧ ∏ i ∈ range p, (σ ^ i) z = x := by
  obtain ⟨x, rfl⟩ := hx
  rcases hR with hfin | hR
  · exact h_tame.exists_prod_range_pow_eq_of_finite hσx hx_one
  · have : TauCeti.IsProfiniteRing R := isProfiniteRing_iff_tauCeti.mp hR
    exact h_tame.exists_prod_range_pow_eq_of_isProfiniteRing hσx hx_one

end New

end TameDescent
