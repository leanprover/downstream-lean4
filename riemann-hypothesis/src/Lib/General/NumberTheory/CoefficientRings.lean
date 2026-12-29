module

public import TauCeti.NumberTheory.Padics.AlgebraicClosure.CoeffRing
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.Length
public import Lib.General.Algebra.AdicCompletion
public import Lib.General.Algebra.FittingIdealsAndLengths

/-!
# Coefficient rings of ℓ-adic lattices, and length versus cardinality of modules

The coefficient rings over which ℓ-adic lattices are taken, and, for modules over a local ring with
finite residue field, a comparison of length with cardinality.

* `New.length_le_of_card_le`, `New.length_le_of_card_dvd`: an inequality of cardinalities (the
  smaller module being finite) or a divisibility of cardinalities gives an inequality of lengths.
* `New.CoeffRing ℓ`: the rings of integers O of finite Galois extensions of ℚ_ℓ inside ℚ̄_ℓ. Each is
  a finite ℤ_ℓ-module, compact, and a discrete valuation ring with divisibility read from the norm
  (`New.CoeffRing.dvd_iff_norm_le`).
* `New.CoeffRing.eventually_mem`: an element of norm at most 1 lies in all sufficiently large
  coefficient rings. Likewise, `New.CoeffRing.eventually_exists_isPrimitiveRoot` supplies a
  primitive root of any nonzero order in all sufficiently large coefficient rings. The rings
  are directed by inclusion.

Two imported notions occur in the statements:

* `New.ThePrime ℓ`: the class saying that ℓ is prime, which fixes the prime ℓ in scope;
* `New.DVR O`: O is an integral domain and a discrete valuation ring.
-/

@[expose] public section

-- These instances on subalgebras get priority 10, so that other instances are tried first.
open Subalgebra in
attribute [instance 10] instSMulSubtypeMem instMulActionSubtypeMem moduleLeft
  instDistribMulActionSubtypeMem instSMulWithZeroSubtypeMem instMulActionWithZeroSubtypeMem

namespace New

open PadicInt IsDiscreteValuationRing NeZero IsLocalRing Module IntermediateField Finite Nat

/-- A natural number prime to `ℓ` is a unit in every `ℤ_[ℓ]`-algebra. -/
lemma isUnit_natCast_of_not_dvd {ℓ n : ℕ} [Fact ℓ.Prime] {O : Type*} [Semiring O]
    [Algebra ℤ_[ℓ] O] (hn : ¬ℓ ∣ n) : IsUnit (n : O) := by
  simpa only [map_natCast] using
    (PadicInt.isUnit_natCast_iff.mpr hn).map (algebraMap ℤ_[ℓ] O)

variable {R X Y : Type*} [CommRing R]

/-- The residue field of a discrete valuation ring with finite quotients is finite, as the quotient
by its nonzero maximal ideal. -/
instance [IsDomain R] [IsDiscreteValuationRing R] [Ring.HasFiniteQuotients R] :
    Finite (ResidueField R) :=
  Ring.HasFiniteQuotients.finiteQuotient (not_a_field R)

section LocalRingLength

variable [IsLocalRing R] [Finite (ResidueField R)] [AddCommGroup Y] [Module R Y]

/-- Over a local ring `R` with finite residue field, an infinite module `Y` has infinite length. -/
lemma length_eq_top_of_infinite [Infinite Y] : length R Y = ⊤ := by
  by_contra h_length
  -- the cardinality of `Y` would be a power of the size of the residue field, hence not `0`
  have h_card : Nat.card Y ≠ 0 := by
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h_length
    rw [TauCeti.natCard_eq_pow_of_length_eq hn.symm]
    exact pow_ne_zero _ Nat.card_pos.ne'
  exact h_card Nat.card_eq_zero_of_infinite

variable [AddCommGroup X] [Module R X]

/-- Let `R` be a local ring with finite residue field, and let `X` and `Y` be `R`-modules. If `X`
is finite and `#X ≤ #Y`, then `length R X ≤ length R Y`. The inequality forces `Y` to be finite
too, since `Nat.card X` is positive and `Nat.card` is `0` for an infinite type. -/
lemma length_le_of_card_le [Finite X] (h_card : Nat.card X ≤ Nat.card Y) :
    length R X ≤ length R Y := by
  have : Finite Y := Nat.finite_of_card_ne_zero (Nat.card_pos.trans_le h_card).ne'
  have : IsArtinian R X := isArtinian_of_finite
  have : IsNoetherian R X := isNoetherian_of_finite R X
  have : IsArtinian R Y := isArtinian_of_finite
  have : IsNoetherian R Y := isNoetherian_of_finite R Y
  -- both cardinalities are powers of the size of the residue field: compare the exponents
  rw [TauCeti.natCard_eq_pow_length_toNat (A := R) (M := X),
    TauCeti.natCard_eq_pow_length_toNat (A := R) (M := Y),
    pow_le_pow_iff_right₀ Finite.one_lt_card] at h_card
  rw [← ENat.natCast_toNat (length_ne_top (R := R) (M := X)),
    ← ENat.natCast_toNat (length_ne_top (R := R) (M := Y))]
  exact_mod_cast h_card

/-- Let `R` be a local ring with finite residue field, and let `X` and `Y` be `R`-modules. If
`Nat.card X` divides `Nat.card Y`, then `length R X ≤ length R Y`. Since `Nat.card` is `0` for an
infinite type, the hypothesis says that either `Y` is infinite, or both modules are finite and
`#X` divides `#Y`. -/
lemma length_le_of_card_dvd (h_card : Nat.card X ∣ Nat.card Y) :
    length R X ≤ length R Y := by
  cases finite_or_infinite Y
  · have : Finite X := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' h_card)
    exact length_le_of_card_le (Nat.le_of_dvd Nat.card_pos h_card)
  · simp [length_eq_top_of_infinite (R := R) (Y := Y)]

end LocalRingLength

variable (ℓ : ℕ) [ThePrime ℓ]

/-- The coefficient rings at ℓ: the ℤ_ℓ-subalgebras of ℚ̄_ℓ that are the ring of integers of some
finite Galois extension K of ℚ_ℓ inside ℚ̄_ℓ, that is, the elements of K of norm at most 1. -/
abbrev CoeffRing : Type :=
  Set.range fun K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) ↦
    ⟨NormedField.valuation.integer.toSubsemiring, fun r : ℤ_[ℓ] ↦
        (norm_algebraMap' (PadicAlgCl ℓ) (r : ℚ_[ℓ])).trans_le r.property⟩ ⊓
      K.toSubalgebra.restrictScalars ℤ_[ℓ]

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}

private def coeffRingOrderIso : CoeffRing ℓ ≃o TauCeti.PadicAlgCl.CoeffRing ℓ :=
  have h : (⟨NormedField.valuation.integer.toSubsemiring, fun r : ℤ_[ℓ] ↦
      (norm_algebraMap' (PadicAlgCl ℓ) (r : ℚ_[ℓ])).trans_le r.property⟩ :
      Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ)) = TauCeti.PadicAlgCl.integerSubalgebra ℓ :=
    Subalgebra.ext fun _ ↦ TauCeti.PadicAlgCl.mem_integerSubalgebra_iff.symm
  ⟨⟨fun O ↦ ⟨O.val, by simpa only [← h] using O.property⟩,
    fun O ↦ ⟨O.val, by simpa only [h] using O.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩

/-- The canonical scalar action of `ℤ_[ℓ]` on `PadicAlgCl ℓ` is faithful. -/
instance : FaithfulSMul ℤ_[ℓ] (PadicAlgCl ℓ) := .trans ℤ_[ℓ] ℚ_[ℓ] (PadicAlgCl ℓ)

/-- A coefficient ring O is cut out by some finite Galois extension K of ℚ_ℓ: its elements are
those of K of norm at most 1. -/
lemma CoeffRing.exists_mem_iff (O : CoeffRing ℓ) :
    ∃ K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ),
      ∀ x : PadicAlgCl ℓ, x ∈ O.val ↔ ‖x‖ ≤ 1 ∧ x ∈ K.toIntermediateField :=
  TauCeti.PadicAlgCl.CoeffRing.exists_mem_iff (coeffRingOrderIso O)

/-- The elements of a coefficient ring have norm at most 1. -/
@[simp]
lemma CoeffRing.norm_le_one (x : ↑O) : ‖x.val‖ ≤ 1 :=
  TauCeti.PadicAlgCl.CoeffRing.norm_le_one (O := coeffRingOrderIso O) x

/-- A coefficient ring O, the ring of integers of a finite Galois extension of ℚ_ℓ inside ℚ̄_ℓ, is
a finite ℤ_ℓ-module. -/
instance : Module.Finite ℤ_[ℓ] O :=
  TauCeti.PadicAlgCl.CoeffRing.instModuleFinite (coeffRingOrderIso O)

/-- In a coefficient ring, x divides y exactly when the norm of y is at most the norm of x. -/
lemma CoeffRing.dvd_iff_norm_le (x y : ↑O) : x ∣ y ↔ ‖y.val‖ ≤ ‖x.val‖ :=
  TauCeti.PadicAlgCl.CoeffRing.dvd_iff_norm_le (O := coeffRingOrderIso O)

/-- In a coefficient ring `O`, an element `x` is a unit if and only if
`‖x.val‖ = 1`. -/
lemma CoeffRing.isUnit_iff_norm_eq_one (x : ↑O) : IsUnit x ↔ ‖x.val‖ = 1 :=
  TauCeti.PadicAlgCl.CoeffRing.isUnit_iff_norm_eq_one (O := coeffRingOrderIso O)

/-- A coefficient ring O is a discrete valuation ring (`New.DVR O`: a domain and a DVR): it is a
Noetherian valuation ring, and it is not a field. -/
instance : DVR O :=
  { TauCeti.PadicAlgCl.CoeffRing.instIsDiscreteValuationRing (coeffRingOrderIso O) with }

/-- If a coefficient ring `O`, the ring of integers of a finite Galois extension of `ℚ_ℓ`, is
contained in a finite extension `K` of `ℚ_ℓ`, then its ramification index, the valuation of `ℓ`
in `O`, is at most the degree of `K`. -/
lemma Selmer.addVal_ell_le_finrank (O : CoeffRing ℓ) (K : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] K] (hK : ∀ x ∈ (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ)), x ∈ K) :
    addVal O (ℓ : ↑O) ≤ finrank ℚ_[ℓ] K :=
  TauCeti.PadicAlgCl.CoeffRing.addVal_p_le_finrank (coeffRingOrderIso O) K hK

/-- For a finite set s in ℚ̄_ℓ, some coefficient ring (the ring of integers of a finite Galois
extension of ℚ_ℓ inside ℚ̄_ℓ) contains all elements of ℚ_ℓ(s) of norm at most 1. -/
lemma CoeffRing.exists_mem_of_mem_adjoin (s : Finset (PadicAlgCl ℓ)) :
    ∃ O : CoeffRing ℓ, ∀ x ∈ adjoin ℚ_[ℓ] s, ‖x‖ ≤ 1 → x ∈ O.val :=
  -- the integers of the Galois closure of `ℚ_[ℓ](s)`, which contains that field
  ⟨⟨_, .adjoin ℚ_[ℓ] s, rfl⟩, fun _ hx h_norm ↦ ⟨h_norm, le_normalClosure _ hx⟩⟩

/-- The action of ℤ_ℓ on ℚ̄_ℓ is continuous, ℤ_ℓ being the unit ball `PadicInt.subring ℓ` of ℚ_ℓ. -/
instance : ContinuousSMul ℤ_[ℓ] (PadicAlgCl ℓ) := (subring ℓ).continuousSMul (PadicAlgCl ℓ)

/-- A coefficient ring O is compact, being finite over the compact ring ℤ_ℓ. -/
instance : CompactSpace O := TauCeti.PadicAlgCl.CoeffRing.instCompactSpace (coeffRingOrderIso O)

/-- The coefficient rings are directed by inclusion. -/
instance : IsDirectedOrder (CoeffRing ℓ) :=
  ⟨fun O₁ O₂ ↦ let ⟨O, h₁, h₂⟩ := directed_of (· ≤ ·) (coeffRingOrderIso O₁) (coeffRingOrderIso O₂)
    ⟨coeffRingOrderIso.symm O, h₁, h₂⟩⟩

/-- Transfer a statement about sufficiently large coefficient rings from Tau Ceti. Both
presentations have the same underlying subalgebras, ordered by inclusion. -/
lemma CoeffRing.eventually_of_tauCeti {P : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ) → Prop}
    (h : ∀ᶠ O : TauCeti.PadicAlgCl.CoeffRing ℓ in Filter.atTop, P O.val) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, P O.val :=
  coeffRingOrderIso.tendsto_atTop.eventually h

/-- An element of ℚ̄_ℓ of norm at most 1 lies in all sufficiently large coefficient rings: the
rings of integers of finite Galois extensions of ℚ_ℓ inside ℚ̄_ℓ, ordered by inclusion. -/
lemma CoeffRing.eventually_mem {x : PadicAlgCl ℓ} (hx : ‖x‖ ≤ 1) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, x ∈ O.val :=
  coeffRingOrderIso.tendsto_atTop.eventually (TauCeti.PadicAlgCl.CoeffRing.eventually_mem hx)

/-- For `k ≠ 0`, all coefficient rings `O` (rings of integers of finite Galois extensions of ℚ_ℓ
inside ℚ̄_ℓ) that are sufficiently large with respect to inclusion contain a primitive `k`-th root
of unity. -/
lemma CoeffRing.eventually_exists_isPrimitiveRoot (k : ℕ) [NeZero k] :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∃ ζ : ↑O, IsPrimitiveRoot ζ k :=
  coeffRingOrderIso.tendsto_atTop.eventually
    (TauCeti.PadicAlgCl.CoeffRing.eventually_exists_isPrimitiveRoot k (NeZero.ne k))

end New
