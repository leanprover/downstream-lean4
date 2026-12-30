module

import Mathlib.RingTheory.PiTensorProduct
import TauCeti.Analysis.InnerProductSpace.Gram.NormDet
import TauCeti.NumberTheory.Height.GramOverPairs
public import TauCeti.NumberTheory.GeometryOfNumbers.Covolume.Basic
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Height.FamilyOverPairs.ProductFormula
public import Lib.General.LinearAlgebra.GramDeterminant
public import New.Reduction.Lattices.Colength
public import New.Reduction.Lattices.Heights
public import Lib.ClassField.Places.ValuationSubrings
import Lib.General.LinearAlgebra.MinorProducts

/-!
# Twisted lattices

A twisted lattice on a complex vector space `V` is a family of linear maps `Θ_ξ` from `V` to inner
product spaces, one for each twist `ξ`, with a module of integral vectors at every `ι ∣ l` in each
of these spaces, and coordinates on the space for the trivial twist in which the inner product
has a rational matrix. A twist is a member of an index type `T`, the trivial twist is `1`, and for
each prime `l` some twists are called allowed at `l` (`IsAllowed`). A vector of `V` is integral at
`ι ∣ l` if its images for all twists allowed at `l` are (`integralVectors`), while the covolume
refers to the trivial twist alone. An inner product on `V` and its finite dimension are assumed only
from the definition of the number `Z(ξ)` on.

* `New.TwistedLattice.IndexLe`, `New.TwistedLattice.CovolumeLe`, `New.TwistedLattice.volume`: index
  and covolume of a family in `V`, and the number `Z(ξ) = det (Θ_ξ* Θ_ξ)`.
* `New.TwistedLattice.CovolumeLe.norm_map_det_gram_le`, `New.TwistedLattice.CovolumeLe.sumElim`,
  `New.TwistedLattice.norm_pow_mul_det_gram_le`: scaled Gram determinants, adjoining
  vectors, and valuations of Gram determinants.
* `New.TwistedLattice.heightLe_volume_div`: height of the forward ratio `Z(ξ_ι) / Z(1)` from the
  covolume of a completed basis and its denominator bounds.
* `New.TwistedLattice.covolume_add_index_nonneg`: given an allowed twist `ξ_ι` for each `ι`, a
  lower bound for the covolume of a family in terms of its index, the height of `Z(1) / Z(ξ_ι)`,
  and the sizes and denominators of vectors that complete the family to a basis.

Notions from other files:
* `TauCeti.PrimePadicIso`: pairs `ι` of a prime `l = ι.prime` and an isomorphism `ι.iso : ℂ ≃ ℚ̄_l`,
  written `ι ∣ l`. A number `x` is integral at `ι` if `‖ι.iso x‖ ≤ 1`.
* `TauCeti.PrimePadicIso.HeightLe y c`: the family `y`, with one complex number for each `ι`, has
  height at most `c`: for some `H ≠ 0`, bounds for all `log |σ H|` and for `log ‖ι (H y_ι)‖` at
  each prime add up to at most `c`.
* `Matrix.CovolumeLE`: Tau Ceti’s covolume bound for a family in rational coordinates.

## Relation to the literature

Size-versus-divisibility bounds for a determinant are known in the literature. Related work: Bost,
Algebraic leaves of algebraic foliations over number fields, Publ. Math. IHÉS 93 (2001) 161–221,
§4.1.4, Proposition 4.5 (p. 199, proof to p. 200); there the Arakelov degree of a hermitian vector
bundle `E` over `Spec 𝒪_K` is bounded by `rk E` times the sum of the maximal slope of `F` and the
height of an injective map `E → F`, one map for all places rather than a twist for each prime;
Laurent, Linear forms in two logarithms and interpolation determinants, Acta Arith. 66 (1994)
181–199, §5, Lemma 5 (p. 189, proof to p. 191); there the bound is for a non-zero minor of an
interpolation matrix, by Liouville's inequality, not for the covolume of a lattice as in
`New.TwistedLattice.covolume_add_index_nonneg`.
-/

@[expose] public section

noncomputable section

open Finset Matrix Module Real Submodule InnerProductSpace ComplexOrder
open New

namespace TauCeti.PrimePadicIso

-- These extensions belong to this project. They use Tau Ceti’s namespace so that
-- `ι.bar`, `ι.place` and `ι.valuationSubring` can use dot notation.
variable (ι : PrimePadicIso)

/-- The isomorphism `ῑ`, with `ῑ z = ι z̄`. -/
abbrev bar : PrimePadicIso := ⟨ι.prime, starRingAut.trans ι.iso⟩

/-- The embedding `ℂ → ℂ_l` given by `ι ∣ l`. -/
abbrev place : PadicPlace ι.prime := ⟨complexToCp ι.iso⟩

/-- The valuation ring `𝒪_ι` of the valuation that `ι` induces on `ℂ`. -/
abbrev valuationSubring : ValuationSubring ℂ :=
  (NormedField.valuation.comap ι.place.ιₚ).valuationSubring

/-- The embedding `ℂ → ℂ_l` given by `ι ∣ l` induces the same absolute value on `ℂ` as `ι`. -/
lemma norm_place (x : ℂ) : ‖ι.place.ιₚ x‖ = ‖ι.iso x‖ := norm_algebraMap' ℂ_[ι.prime] (ι.iso x)

/-- Let `ι` consist of the prime `l = ι.prime` and the isomorphism `ι.iso : ℂ ≃ ℚ̄_l`. If `x`
divides `l ^ j` in the valuation ring `𝒪_ι`, then `‖ι x‖ ≥ l ^ (-j)`. -/
lemma inv_pow_le_norm_of_dvd {x : ι.valuationSubring} {j : ℕ}
    (hx : x ∣ ((ι.prime : ℕ) : ι.valuationSubring) ^ j) :
    (((ι.prime : ℕ) : ℝ) ^ j)⁻¹ ≤ ‖ι.iso (x : ℂ)‖ := by
  rw [← norm_place]
  simpa [norm_p_eq_inv, ← NNReal.coe_le_coe] using
    (Valuation.valuationSubring.isIntegers _).le_of_dvd hx

/-- The square matrix `u` over `𝒪_ι` carries the family `y` into `M` with loss `a`: the combinations
`∑ u_ik y_k` lie in `M`, and the valuation of `det u` at `ι` is at most `a`. -/
structure Carries {S W : Type} [Fintype S] [DecidableEq S] [AddCommGroup W]
    [Module ι.valuationSubring W] (u : Matrix S S ι.valuationSubring) (y : S → W)
    (M : Submodule ι.valuationSubring W) (a : ℝ) : Prop where
  /-- `‖ι (det u)‖ ≥ l ^ (-a)`: the valuation of `det u` at `ι ∣ l` is at most `a`. -/
  le_norm_det : ((ι.prime : ℕ) : ℝ) ^ (-a) ≤ ‖ι.iso (u.det : ℂ)‖
  /-- The combinations `∑ u_ik y_k` lie in `M`. -/
  sum_smul_mem (i : S) : ∑ k : S, u i k • y k ∈ M

/-- Let `ι` consist of a prime `l` and an isomorphism `ℂ ≃ ℚ̄_l`, and let
`𝒪_ι = ι.valuationSubring` be the ring of complex numbers `x` with `‖ι x‖ ≤ 1`. If `u` carries `y`
into `M` with loss `a` and `u'` carries `y'` into `M` with loss `a'`, then the block diagonal matrix
with blocks `u` and `u'` carries the union of the two families into `M` with loss `a + a'`. -/
lemma Carries.fromBlocks {ι : PrimePadicIso} {S S' W : Type} [Fintype S] [Fintype S']
    [DecidableEq S] [DecidableEq S'] [AddCommGroup W] [Module ι.valuationSubring W]
    {M : Submodule ι.valuationSubring W} {u : Matrix S S ι.valuationSubring}
    {u' : Matrix S' S' ι.valuationSubring}
    {y : S → W} {y' : S' → W} {a a' : ℝ}
    (hu : ι.Carries u y M a) (hu' : ι.Carries u' y' M a') :
    ι.Carries (fromBlocks u 0 0 u') (Sum.elim y y') M (a + a') := by
  constructor
  · rw [det_fromBlocks_zero₂₁, neg_add, rpow_add (mod_cast ι.fact_prime.out.pos),
      MulMemClass.coe_mul, map_mul, norm_mul]
    exact mul_le_mul hu.le_norm_det hu'.le_norm_det (by positivity) (norm_nonneg _)
  · rintro (i | i)
    · simpa using hu.sum_smul_mem i
    · simpa using hu'.sum_smul_mem i

end TauCeti.PrimePadicIso

namespace New

/-- A twisted lattice on `V`, with twists `ξ : T` and trivial twist `1`: linear maps `Θ_ξ` to inner
product spaces, in each of them a module of vectors integral at `ι`, such that, if `ξ` is allowed at
the prime of `ι`, products of vectors integral at `ῑ` with vectors integral at `ι` are integral at
`ι`, and coordinates for the trivial twist in which the inner product has a rational matrix. -/
structure TwistedLattice (V T : Type) [AddCommGroup V] [Module ℂ V] [One T] where
  /-- The inner product space for the twist `ξ`. -/
  Space : T → Type
  /-- The norm on the twist space `Space ξ`. -/
  [normedAddCommGroup (ξ : T) : NormedAddCommGroup (Space ξ)]
  /-- The inner product space structure on the twist space. -/
  [innerProductSpace (ξ : T) : InnerProductSpace ℂ (Space ξ)]
  /-- The map `Θ_ξ`. -/
  lift (ξ : T) : V →ₗ[ℂ] Space ξ
  /-- The twist `ξ` is allowed at the prime `l`. -/
  IsAllowed : ℕ → T → Prop
  /-- The vectors for the twist `ξ` that are integral at `ι`. -/
  lattice (ξ : T) (ι : PrimePadicIso) : Submodule ι.valuationSubring (Space ξ)
  /-- For `ξ` allowed at the prime of `ι`, the product of a vector integral at `ῑ` and a vector
  integral at `ι` is integral at `ι`. -/
  norm_inner_le_one {ξ : T} (ι : PrimePadicIso) (hξ : IsAllowed ι.prime ξ) :
    ∀ φ ∈ lattice ξ ι.bar, ∀ φ' ∈ lattice ξ ι, ‖ι.iso ⟪φ, φ'⟫_ℂ‖ ≤ 1
  /-- The set of coordinates on the space for the trivial twist. -/
  Coord : Type
  /-- The coordinate index set is finite. -/
  [fintypeCoord : Fintype Coord]
  /-- The coordinates of a vector. -/
  coord : Space 1 →ₗ[ℂ] Coord → ℂ
  /-- The rational matrix of the inner product in these coordinates. -/
  gramMatrix : Matrix Coord Coord ℚ
  /-- The matrix defines an inner product on all coordinate vectors. -/
  posDef_gramMatrix : (gramMatrix.map (↑) : Matrix Coord Coord ℂ).PosDef
  /-- The inner product is the one induced from coordinate vectors. -/
  inner_eq (φ φ' : Space 1) : ⟪φ, φ'⟫_ℂ = star (coord φ) ⬝ᵥ gramMatrix.map (↑) *ᵥ coord φ'

namespace TwistedLattice

attribute [instance] normedAddCommGroup innerProductSpace fintypeCoord

section Index

variable {V T : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)

/-- The vectors of `V` that are integral at `ι ∣ l`: those `y` for which `Θ_ξ y` is integral at `ι`
for every twist `ξ` allowed at `l`. -/
def integralVectors (ι : PrimePadicIso) : Submodule ι.valuationSubring V :=
  ⨅ (ξ : T) (_ : L.IsAllowed ι.prime ξ),
    (L.lattice ξ ι).comap ((L.lift ξ).restrictScalars ι.valuationSubring)

/-- A vector `y` is integral at `ι` iff `L.lift ξ y ∈ L.lattice ξ ι` for every allowed twist `ξ`.
-/
lemma mem_integralVectors {L : TwistedLattice V T} {ι : PrimePadicIso} {y : V} :
    y ∈ L.integralVectors ι ↔ ∀ ξ : T, L.IsAllowed ι.prime ξ → L.lift ξ y ∈ L.lattice ξ ι := by
  simp [integralVectors]

variable {S S' : Type} [Fintype S] [Fintype S'] [DecidableEq S] [DecidableEq S']

/-- The family `y` has index at most `δ`: there are numbers `δ_l = e l ≥ 0` with `∑ δ_l log l ≤ δ`,
the sum taken over primes, such that for every `ι ∣ l` some matrix over `𝒪_ι` carries the family
into the vectors integral at `ι` with loss `δ_l`. The matrix does not depend on the twist. -/
def IndexLe (y : S → V) (δ : ℝ) : Prop :=
  ∃ e : ℕ → ℝ,
    (∀ l : ℕ, 0 ≤ e l) ∧
    (∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, e l * log l ≤ δ) ∧
    ∀ ι : PrimePadicIso, ∃ u : Matrix S S ι.valuationSubring,
      ι.Carries u y (L.integralVectors ι) (e ι.prime)

variable {L}

lemma IndexLe.mono {y : S → V} {δ δ' : ℝ} (hy : L.IndexLe y δ) (hδ : δ ≤ δ') : L.IndexLe y δ' := by
  obtain ⟨e, he_nonneg, he_sum, hu⟩ := hy
  exact ⟨e, he_nonneg, fun U hU ↦ (he_sum U hU).trans hδ, hu⟩

/-- Let `L` be a twisted lattice on `V`. The index does not depend on the numbering of the family:
if `y ∘ f` has index at most `δ` for a bijection `f`, then so has `y`. -/
lemma IndexLe.of_comp_equiv {y : S → V} {δ : ℝ} (f : S' ≃ S) (hy : L.IndexLe (y ∘ f) δ) :
    L.IndexLe y δ := by
  obtain ⟨e, he_nonneg, he_sum, h_carries⟩ := hy
  refine ⟨e, he_nonneg, he_sum, fun ι ↦ ?_⟩
  obtain ⟨u, hu⟩ := h_carries ι
  refine ⟨u.submatrix f.symm f.symm, by simpa using hu.le_norm_det, fun i ↦ ?_⟩
  simpa [← f.sum_comp] using hu.sum_smul_mem (f.symm i)

/-- Let `L` be a twisted lattice on `V`, and let `e l ≥ 0` with `∑ e l log l ≤ δ` over every finite
set of primes. Suppose that for every prime `l` and every `ι ∣ l` (so `l = ι.prime`) the family `y`
lies in an `𝒪_ι`-module `M` all of whose finite families are taken into the vectors integral at `ι`
by matrices with determinant dividing `l ^ j` (`Submodule.ColengthDvd`), where `j ≤ e l`.
Then `y` has index at most `δ` (`IndexLe`): for some `δ_l ≥ 0` with `∑ δ_l log l ≤ δ` and
each `ι ∣ l`, a matrix `u` over `𝒪_ι` with `‖ι (det u)‖ ≥ l ^ (-δ_l)` takes `y` into the vectors
integral at `ι`. -/
lemma indexLe_of_colengthDvd {n : ℕ} {y : Fin n → V} {δ : ℝ} {e : ℕ → ℝ}
    (he_nonneg : ∀ l : ℕ, 0 ≤ e l)
    (he_sum : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, e l * log l ≤ δ)
    (h_local : ∀ ι : PrimePadicIso, ∃ (j : ℕ) (M : Submodule ι.valuationSubring V),
      j ≤ e ι.prime ∧ (∀ i : Fin n, y i ∈ M) ∧ Submodule.ColengthDvd M (L.integralVectors ι)
        ((ι.prime : ℕ) ^ j)) :
    L.IndexLe y δ := by
  refine ⟨e, he_nonneg, he_sum, fun ι ↦ ?_⟩
  obtain ⟨j, M, hj, hy, h_colength⟩ := h_local ι
  obtain ⟨u, hu_dvd, hu_mem⟩ := h_colength.exists_matrix y hy
  set l : ℕ := (ι.prime : ℕ)
  refine ⟨u, ?_, hu_mem⟩
  calc (l : ℝ) ^ (-e l) ≤ (l : ℝ) ^ (-(j : ℝ)) :=
        rpow_le_rpow_of_exponent_le (mod_cast ι.fact_prime.out.one_le) (neg_le_neg hj)
    _ = ((l : ℝ) ^ j)⁻¹ := by rw [rpow_neg l.cast_nonneg, rpow_natCast]
    _ ≤ ‖ι.iso (u.det : ℂ)‖ := ι.inv_pow_le_norm_of_dvd hu_dvd

/-- Let `L` be a twisted lattice on `V`. If two families have index at most `δ` and `δ'`, then their
union `Sum.elim y y'` has index at most `δ + δ'`. -/
lemma IndexLe.sumElim {y : S → V} {y' : S' → V} {δ δ' : ℝ} (hy : L.IndexLe y δ)
    (hy' : L.IndexLe y' δ') : L.IndexLe (Sum.elim y y') (δ + δ') := by
  -- Add the numbers `δ_l` and put the two matrices in diagonal blocks.
  obtain ⟨e, he_nonneg, he_sum, h_carries⟩ := hy
  obtain ⟨e', he'_nonneg, he'_sum, h_carries'⟩ := hy'
  refine ⟨e + e', fun l ↦ add_nonneg (he_nonneg l) (he'_nonneg l), fun U hU ↦ ?_, fun ι ↦ ?_⟩
  · simpa [add_mul, sum_add_distrib] using add_le_add (he_sum U hU) (he'_sum U hU)
  · obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := h_carries ι, h_carries' ι
    exact ⟨fromBlocks u 0 0 u', hu.fromBlocks hu'⟩

/-- Let `t` be a finite set of indices, and suppose that for each `s ∈ t` every finite family in the
set `A s ⊆ V` has index at most `δ`. Then a finite family `y` with all its members in the union of
these sets has index at most `#t δ`. -/
lemma indexLe_card_mul {y : S → V} {δ : ℝ} {κ : Type} {A : κ → Set V} (t : Finset κ)
    (hA : ∀ s ∈ t, ∀ (n : ℕ) (z : Fin n → V), (∀ i : Fin n, z i ∈ A s) → L.IndexLe z δ)
    (hy : ∀ i : S, ∃ s ∈ t, y i ∈ A s) :
    L.IndexLe y (#t * δ) := by
  induction t using Finset.cons_induction generalizing S with
  | empty =>
    have : IsEmpty S := ⟨fun i ↦ by simpa using hy i⟩
    exact ⟨0, fun _ ↦ le_rfl, by simp, fun ι ↦ ⟨1, by simp, isEmptyElim⟩⟩
  | cons s t hs ih =>
    -- Split the family into the members of `A s` and the rest.
    classical
    let p (i : S) : Prop := y i ∈ A s
    let f : Fin (Fintype.card {i : S // p i}) ≃ {i : S // p i} := (Fintype.equivFin _).symm
    have h_mem : L.IndexLe (fun i : {i : S // p i} ↦ y i) δ :=
      .of_comp_equiv f (hA s (mem_cons_self s t) _ _ fun i ↦ (f i).prop)
    have h_rest : L.IndexLe (fun i : {i : S // ¬p i} ↦ y i) (#t * δ) := by
      refine ih (fun s' hs' ↦ hA s' (mem_cons_of_mem hs')) fun i ↦ ?_
      simpa [i.prop, p] using hy i
    refine .of_comp_equiv (Equiv.sumCompl p) ?_
    rw [card_cons, Nat.cast_succ, add_one_mul, add_comm,
      ← Sum.elim_comp_inl_inr (y ∘ Equiv.sumCompl p)]
    exact h_mem.sumElim h_rest

end Index

section Covolume

variable {V T S : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)
  [Fintype S] [DecidableEq S]

/-- The coordinates of `σ Θ₁ y`: those of `Θ₁ y`, with `σ` applied to each of them. -/
def conjCoord (σ : ℂ ≃+* ℂ) (y : V) : L.Coord → ℂ := σ ∘ L.coord (L.lift 1 y)

/-- The number `‖Θ₁ y‖_σ² = ⟨σ Θ₁ y, σ Θ₁ y⟩`, with the product given by the rational matrix
`L.gramMatrix` on coordinate vectors. -/
def normSqAt (y : V) (σ : ℂ ≃+* ℂ) : ℝ :=
  (star (L.conjCoord σ y) ⬝ᵥ L.gramMatrix.map (↑) *ᵥ L.conjCoord σ y).re

/-- The matrix whose columns are the coordinates of the untwisted lifts of a family. -/
def coordMatrix (y : S → V) : Matrix L.Coord S ℂ :=
  of fun i j ↦ L.coord (L.lift 1 (y j)) i

/-- The family `y` has covolume at most `c`: for every automorphism `σ` of `ℂ` the determinant of
the products `⟨σ Θ₁ y_i, σ Θ₁ y_k⟩`, taken by the rational Gram matrix on the coordinate vectors
`L.conjCoord σ (y i)`, has absolute value at most `exp c`. -/
def CovolumeLe (y : S → V) (c : ℝ) : Prop :=
  Matrix.CovolumeLE (L.coordMatrix y) L.gramMatrix c

variable {L}

/-- **Gram determinants, conjugates.** Let `L` be a twisted lattice on `V`, with map `Θ₁ = L.lift 1`
for the trivial twist. For an automorphism `τ` of `ℂ`, write `τ Θ₁ v` for the coordinate vector of
`Θ₁ v` with `τ` applied to each coordinate (`conjCoord`); such vectors are paired by the rational
matrix `L.gramMatrix` of the inner product. If `y` has covolume at most `c`, that is,
`|det ⟨τ Θ₁ y_i, τ Θ₁ y_k⟩| ≤ exp c` for all `τ`, then `|σ Gram(1)| ≤ exp c` for every automorphism
`σ`, where `Gram(1) = det ⟨Θ₁ y_i, Θ₁ y_k⟩`. -/
lemma CovolumeLe.norm_map_det_gram_le {y : S → V} {c : ℝ} (hy : L.CovolumeLe y c) (σ : ℂ ≃+* ℂ) :
    ‖σ (gram ℂ (L.lift 1 ∘ y)).det‖ ≤ exp c := by
  -- `σ Gram(1)` pairs the exterior products of the two twisted families
  -- at `σ` and at `σ' = conj ∘ σ ∘ conj`.
  have h_gram : gram ℂ (L.lift 1 ∘ y) =
      (L.coordMatrix y)ᴴ * L.gramMatrix.map (↑) * L.coordMatrix y := by
    ext i j
    rw [gram_apply, Function.comp_apply, Function.comp_apply, L.inner_eq, Matrix.mul_mul_apply]
    rfl
  rw [h_gram]
  exact Matrix.CovolumeLE.norm_map_det_conjTranspose_mul_mul_le hy
    L.posDef_gramMatrix.posSemidef σ

/-- Let `L` be a twisted lattice on `V`, with map `Θ₁ = L.lift 1` for the trivial twist. For an
automorphism `σ` of `ℂ`, apply `σ` to the coordinates of `Θ₁ v` and pair the results by the rational
Gram matrix: `L.normSqAt v σ = ‖Θ₁ v‖_σ²` is the product of such a vector with itself, and a family
has covolume at most `c` (`CovolumeLe`) if for every `σ` the determinant of these products of its
members has absolute value at most `exp c`. If `‖Θ₁ z_i‖_σ² ≤ exp h` for all `i` and `σ`, then
`z_1, …, z_n` has covolume at most `n h`. This is Hadamard's inequality. -/
lemma covolumeLe_of_normSqAt_le {n : ℕ} {z : Fin n → V} {h : ℝ}
    (hz : ∀ (i : Fin n) (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp h) :
    L.CovolumeLe z (n * h) := by
  have h_sum : (∑ _i : Fin n, h) = n * h := by simp
  rw [← h_sum]
  apply Matrix.covolumeLE_sum_of_forall_norm_diag_le L.posDef_gramMatrix.posSemidef
  intro σ i
  rw [Matrix.mul_mul_apply]
  change ‖star (L.conjCoord σ (z i)) ⬝ᵥ L.gramMatrix.map (↑) *ᵥ L.conjCoord σ (z i)‖ ≤ exp h
  rw [← Complex.re_eq_norm.mpr (L.posDef_gramMatrix.posSemidef.dotProduct_mulVec_nonneg _)]
  exact hz i σ

/-- **Gram determinants, adjoining vectors.** If two families have covolume at most `c` and
`c'`, their union has covolume at most `c + c'` by Fischer's inequality. -/
lemma CovolumeLe.sumElim {S' : Type} [Fintype S'] [DecidableEq S']
    {y : S → V} {z : S' → V} {c c' : ℝ} (hy : L.CovolumeLe y c) (hz : L.CovolumeLe z c') :
    L.CovolumeLe (Sum.elim y z) (c + c') := by
  -- Apply Fischer's inequality to the Gram matrix of the union at each automorphism.
  have h_cols : L.coordMatrix (Sum.elim y z) =
      Matrix.fromCols (L.coordMatrix y) (L.coordMatrix z) := by
    ext i (j | j) <;> rfl
  unfold CovolumeLe
  rw [h_cols]
  exact Matrix.CovolumeLE.fromCols hy hz L.posDef_gramMatrix.posSemidef

end Covolume

section Twist

variable {V T : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module.Finite ℂ V] [One T]
  (L : TwistedLattice V T)

/-- The number `Z(ξ) = det (Θ_ξ* Θ_ξ)`, the Gram determinant of the images of an orthonormal basis
of `V`. -/
def volume (ξ : T) : ℂ := (L.lift ξ).normDet ^ 2

variable {L}

lemma volume_ne_zero {ξ : T} (h_inj : Function.Injective (L.lift ξ)) : L.volume ξ ≠ 0 := by
  simp [volume, LinearMap.normDet_eq_zero_iff_ker_ne_bot, LinearMap.ker_eq_bot.2 h_inj]

section

omit [Module.Finite ℂ V]

/-- Let `L` be a twisted lattice with maps `Θ_ξ = L.lift ξ`. Let `l = ι.prime`, so that
`‖ι x‖ = ‖ι.iso x‖` is the `l`-adic absolute value of `x` under `ι.iso : ℂ ≃ ℚ̄_l`, and let
`ῑ z = ι z̄`. Let `ξ` be allowed at `l`, let `u` carry `y` into the vectors integral at `ι` and `u'`
carry `y` into those integral at `ῑ`, both with loss `a`, and let the vectors `γ Θ_ξ z_i` be
integral both at `ι` and at `ῑ`. Then `‖ι (|γ| ^ (2 n') Gram(ξ))‖ ≤ l ^ (2 a)`, where `Gram(ξ)` is
the Gram determinant of the images of `y_1, …, y_n, z_1, …, z_n'` under `Θ_ξ`. -/
lemma norm_pow_mul_det_gram_le {n n' : ℕ} {y : Fin n → V}
    {z : Fin n' → V} {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ) {a : ℝ}
    {u : Matrix (Fin n) (Fin n) ι.valuationSubring}
    {u' : Matrix (Fin n) (Fin n) ι.bar.valuationSubring}
    (hu : ι.Carries u y (L.integralVectors ι) a)
    (hu' : ι.bar.Carries u' y (L.integralVectors ι.bar) a) {γ : ℂ}
    (hz : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz' : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι.bar) :
    ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det)‖ ≤
      exp (2 * (a * log ι.prime)) := by
  -- The corrections at the two conjugate places each have determinant loss `a`.
  let U : Matrix (Fin n) (Fin n) ℂ := u'.map (↑)
  let W : Matrix (Fin n) (Fin n) ℂ := u.map (↑)
  have hU : (ι.prime : ℝ) ^ (-a) ≤ ‖ι.iso (star U.det)‖ := by
    have hdet : U.det = (u'.det : ℂ) := (ι.bar.valuationSubring.subtype.map_det u').symm
    simpa [hdet] using hu'.le_norm_det
  have hW : (ι.prime : ℝ) ^ (-a) ≤ ‖ι.iso W.det‖ := by
    have hdet : W.det = (u.det : ℂ) := (ι.valuationSubring.subtype.map_det u).symm
    simpa [hdet] using hu.le_norm_det
  -- A row carrying the family into the integral vectors stays integral under the allowed lift.
  have h_integralRow (κ : PrimePadicIso) (hκ : L.IsAllowed κ.prime ξ)
      {C : Matrix (Fin n) (Fin n) κ.valuationSubring}
      (hC : κ.Carries C y (L.integralVectors κ) a) (i : Fin n) :
      ∑ k, (C i k : ℂ) • L.lift ξ (y k) ∈ L.lattice ξ κ := by
    simpa [← ValuationSubring.algebraMap_apply] using
      mem_integralVectors.1 (hC.sum_smul_mem i) ξ hκ
  have hleft : ∀ i, ∑ k, U i k • L.lift ξ (y k) ∈ L.lattice ξ ι.bar :=
    h_integralRow ι.bar hξ hu'
  have hright : ∀ i, ∑ k, W i k • L.lift ξ (y k) ∈ L.lattice ξ ι :=
    h_integralRow ι hξ hu
  -- Pairings of the corrected vectors and the scaled new vectors are integral in all four cases.
  have h_bound := ι.norm_map_scaled_det_gram_le (L.lift ξ ∘ y) (L.lift ξ ∘ z) γ U W hU hW (by
    rintro (i | i) (j | j)
    exacts [L.norm_inner_le_one ι hξ _ (hleft i) _ (hright j),
      L.norm_inner_le_one ι hξ _ (hleft i) _ (hz j),
      L.norm_inner_le_one ι hξ _ (hz' i) _ (hright j),
      L.norm_inner_le_one ι hξ _ (hz' i) _ (hz j)])
  have hfamily : Sum.elim (L.lift ξ ∘ y) (L.lift ξ ∘ z) = L.lift ξ ∘ Sum.elim y z := by
    funext i
    cases i <;> rfl
  rw [hfamily, Fintype.card_fin, pow_mul, Complex.ofReal_pow, Complex.ofReal_pow] at h_bound
  change _ ≤ (↑(ι.prime : ℕ) : ℝ) ^ (a + a) at h_bound
  rw [Real.rpow_def_of_pos (mod_cast ι.fact_prime.out.pos)] at h_bound
  convert h_bound using 2
  ring

/-- Let `L` be a twisted lattice with maps `Θ_ξ = L.lift ξ`. Let `y` have index at most `δ`, let
`ξ_ι = θ ι` be allowed at the prime of `ι`, and let the vectors `γ_ι Θ_{ξ_ι} z_i` be integral both
at `ι` and at `ῑ`, where `ῑ z = ι z̄`. Let `Gram(ξ)` be the Gram determinant of the images of
`y_1, …, y_n, z_1, …, z_n'` under `Θ_ξ`. Then the family `x_ι = |γ_ι| ^ (2 n') Gram(ξ_ι)` has height
at most `2 δ` (`TauCeti.PrimePadicIso.HeightLe`): for some common `H ≠ 0`, the bounds for
`log |σ H|` over automorphisms `σ` of `ℂ` and for `log ‖ι (H x_ι)‖` at the primes add up to at most
`2 δ`. -/
lemma heightLe_pow_mul_det_gram {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V} {δ : ℝ}
    (hδ : L.IndexLe y δ) {θ : PrimePadicIso → T}
    (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι)) {γ : PrimePadicIso → ℂ}
    (hz : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz' : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.bar) :
    HeightLe (fun ι : PrimePadicIso ↦
      ((‖γ ι‖ : ℂ) ^ 2) ^ n' * (gram ℂ (L.lift (θ ι) ∘ Sum.elim y z)).det) (2 * δ) := by
  obtain ⟨e, -, he_sum, h_carries⟩ := hδ
  refine .of_le (e := fun l ↦ 2 * (e l * log l)) (fun U hU ↦ ?_) fun ι ↦ ?_
  · simpa [← mul_sum] using he_sum U hU
  · -- Take the matrices of the index at `ι` and at `ῑ`. Both serve for the twist `ξ_ι`, as `ι` and
    -- `ῑ` have the same prime and the matrices do not depend on the twist.
    obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := h_carries ι, h_carries ι.bar
    exact norm_pow_mul_det_gram_le (hθ ι) hu hu' (hz ι) (hz' ι)

end

/-- Height of the forward volume ratio for a completed basis. Suppose the completed family
`y, z` has log squared covolume at most `a` at every complex conjugate. An index bound `δ`
for `y` and a common clearing scalar for the `n'` added vectors give the finite-place cost
`2 δ + n' b_denom`. The lift maps may be noninjective. -/
lemma heightLe_volume_div {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {a δ b_denom : ℝ} (ha : L.CovolumeLe (Sum.elim y z) a) (hδ : L.IndexLe y δ)
    {γ : PrimePadicIso → ℂ} (hγ_ne : ∀ ι, γ ι ≠ 0)
    (hz_int : ∀ ι i, γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz_conj : ∀ ι i, γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.bar)
    (hγ : HeightLe (fun ι : PrimePadicIso ↦ ((‖γ ι‖ : ℂ) ^ 2)⁻¹) b_denom) :
    HeightLe (fun ι ↦ L.volume (θ ι) / L.volume 1) (a + (2 * δ + n' * b_denom)) := by
  let G (ξ : T) := (gram ℂ (L.lift ξ ∘ Sum.elim y z)).det
  have h_inv : HeightLe (fun _ ↦ (G 1)⁻¹) a := .inv_const ha.norm_map_det_gram_le
  have h_fin : HeightLe (fun ι ↦ ((‖γ ι‖ : ℂ) ^ 2) ^ n' * G (θ ι)) (2 * δ) :=
    heightLe_pow_mul_det_gram hδ hθ hz_int hz_conj
  -- The common basis determinant and the powers of the clearing scalar cancel in the ratio.
  convert h_inv.mul (h_fin.mul (hγ.pow n')) using 1
  funext ι
  have h_norm : (‖γ ι‖ : ℂ) ≠ 0 := by simpa using hγ_ne ι
  have h_ratio : G (θ ι) / G 1 = L.volume (θ ι) / L.volume 1 := by
    simpa [G, volume, Complex.ofReal_pow] using
      (L.lift (θ ι)).det_gram_comp_div_det_gram_comp (L.lift 1) _ (by simpa using h_card) h_indep
  simpa [field] using h_ratio.symm

/-- **A twist for each prime.** Let `L` be a twisted lattice on `V` with maps `Θ_ξ = L.lift ξ`.
Let `y_1, …, y_n, z_1, …, z_n'` be a basis of `V`, and let `ξ_ι = θ ι` be allowed at the prime of
`ι`. Only the untwisted map must be injective, and only the selected volumes `Z(ξ_ι)` must be
nonzero. Write `ῑ = ι.bar`. Suppose that
* `y` has covolume at most `c` and index at most `δ`;
* `γ_ι ≠ 0`, and `γ_ι Θ_{ξ_ι} z_i` is integral at both `ι` and `ῑ`;
* `⟨σ Θ₁ z_i, σ Θ₁ z_i⟩ ≤ exp b_short` for all automorphisms `σ` of `ℂ`;
* the families `|γ_ι| ^ (-2)` and `Z(1) / Z(ξ_ι)` have height at most `b_denom` and `b_volume`
  respectively.

Then `c + 2 δ + n' (b_short + b_denom) + b_volume ≥ 0`.

The proof uses [Bombieri and Gubler, *Heights in Diophantine Geometry*
(Proposition 1.4.4, p. 10 (normalization in 1.4.3))][bombieri-gubler2006]. -/
theorem covolume_add_index_nonneg {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : Function.Injective (L.lift 1))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    (h_volume_ne : ∀ ι : PrimePadicIso, L.volume (θ ι) ≠ 0)
    {c δ b_volume b_short b_denom : ℝ} (hc : L.CovolumeLe y c) (hδ : L.IndexLe y δ)
    {γ : PrimePadicIso → ℂ} (hγ_ne : ∀ ι, γ ι ≠ 0)
    (hz_int : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz_conj : ∀ (ι : PrimePadicIso) (i : Fin n'),
      γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.bar)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp b_short)
    (hγ : HeightLe (fun ι : PrimePadicIso ↦ ((‖γ ι‖ : ℂ) ^ 2)⁻¹) b_denom)
    (hZ : HeightLe (fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) b_volume) :
    0 ≤ c + 2 * δ + n' * (b_short + b_denom) + b_volume := by
  have h_forward := heightLe_volume_div h_indep h_card hθ
    (hc.sumElim (covolumeLe_of_normSqAt_le hz_short)) hδ hγ_ne hz_int hz_conj hγ
  -- The forward and inverse ratios use the same twist at each place, so their product is one.
  have h_one : HeightLe 1 ((c + n' * b_short) + (2 * δ + n' * b_denom) + b_volume) := by
    convert h_forward.mul hZ using 1
    funext ι
    simp [field, volume_ne_zero h_inj, h_volume_ne ι]
  linarith [h_one.nonneg_of_one]

end Twist

end TwistedLattice

end New

end
