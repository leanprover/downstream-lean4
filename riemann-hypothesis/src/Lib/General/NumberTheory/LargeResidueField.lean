module

import TauCeti.Analysis.Polynomial.ExpGrowth
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.Unramified.Existence
import TauCeti.RingTheory.RootsOfUnity.LocalRing
public import Lib.General.NumberTheory.CoefficientRings
import Lib.General.NumberTheory.PadicLimitsValuation

/-!
# Coefficient rings with a large residue field

Adjoining the roots of unity of order `ℓ ^ k - 1` to a finite extension of `ℚ_ℓ` multiplies the
degree by at most `k` and gives a residue field with at least `ℓ ^ k - 1` elements. The extension is
unramified, but this is not needed: the ramification index is at most the degree, which grows
linearly in `k`, while `ℓ ^ k` grows faster.

* `New.Selmer.frequently_lt_card_residueField`: beyond every coefficient ring there is one whose
  residue field is large compared with the ramification index.

Notions from other files:
* `New.CoeffRing ℓ`: rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`, ordered
  by inclusion;
* `New.ThePrime ℓ`: the class saying that `ℓ` is prime.
-/

@[expose] public section

namespace New.Selmer

open IsDiscreteValuationRing IsLocalRing IntermediateField Module

variable {ℓ : ℕ} [ThePrime ℓ]

/-- The degree-`k` unramified extension contains every `(ℓ ^ k - 1)`-st root of unity. -/
private lemma mem_unramifiedExtension_of_pow_eq_one {k : ℕ} [NeZero k] {ζ : PadicAlgCl ℓ}
    (hζ : ζ ^ (ℓ ^ k - 1) = 1) : ζ ∈ TauCeti.unramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ) k := by
  rw [TauCeti.unramifiedExtension_eq_adjoin_setOf_pow_eq_one (NeZero.ne k)]
  exact subset_adjoin _ _ (by simpa [Padic.natCard_residueField] using hζ)

/-- If a coefficient ring `O`, the ring of integers of a finite Galois extension of `ℚ_ℓ`, holds a
primitive `m`-th root of unity `ζ` of `ℚ̄_ℓ` and `m` is prime to `ℓ`, then the residue field of
`O` has at least `m` elements. -/
lemma le_card_residueField_of_isPrimitiveRoot {O : CoeffRing ℓ} {m : ℕ} (hm : ¬ℓ ∣ m) {ζ : ↑O}
    (hζ : IsPrimitiveRoot (ζ : PadicAlgCl ℓ) m) : m ≤ Nat.card (ResidueField O) :=
  (IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ).le_natCard_residueField
    (isUnit_natCast_of_not_dvd hm)

/-- Composing a finite Galois extension `K₀` of `ℚ_ℓ` with the degree-`k` unramified extension,
for `k ≠ 0`, gives a coefficient ring containing the integral elements of `K₀`. Its ramification
index is at most `k` times the degree of `K₀`, and the residue field has at least `ℓ ^ k - 1`
elements. -/
private lemma exists_coeffRing_pow_sub_one_le_card_residueField
    (K₀ : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (k : ℕ) [NeZero k] :
    ∃ O : CoeffRing ℓ,
      (∀ x : PadicAlgCl ℓ, ‖x‖ ≤ 1 → x ∈ K₀.toIntermediateField →
        x ∈ (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ))) ∧
      addVal O (ℓ : ↑O) ≤ (finrank ℚ_[ℓ] K₀ * k : ℕ) ∧ ℓ ^ k - 1 ≤ Nat.card (ResidueField O) := by
  have : NeZero (ℓ ^ k - 1) :=
    ⟨Nat.sub_ne_zero_of_lt (one_lt_pow₀ (Fact.out : ℓ.Prime).one_lt (NeZero.ne k))⟩
  obtain ⟨ζ, hζ, h_norm⟩ :=
    exists_isPrimitiveRoot_norm_eq_one (ℓ := ℓ) (ℓ ^ k - 1)
  -- Form the compositum with the degree-`k` unramified extension, which already contains `ζ`.
  let U := TauCeti.unramifiedExtension ℚ_[ℓ] (PadicAlgCl ℓ) k
  let K : FiniteGaloisIntermediateField ℚ_[ℓ] (PadicAlgCl ℓ) := ⟨K₀.toIntermediateField ⊔ U⟩
  let O : CoeffRing ℓ := ⟨_, K, rfl⟩
  have hζ_mem : ζ ∈ (O : Subalgebra ℤ_[ℓ] (PadicAlgCl ℓ)) :=
    ⟨h_norm.le,
      (le_sup_right : U ≤ K.toIntermediateField)
        (mem_unramifiedExtension_of_pow_eq_one hζ.pow_eq_one)⟩
  have h_deg : finrank ℚ_[ℓ] K ≤ finrank ℚ_[ℓ] K₀ * k := by
    simpa only [U, TauCeti.finrank_unramifiedExtension (NeZero.ne k)] using
      (finrank_sup_le K₀.toIntermediateField U)
  have h_not_dvd : ¬ℓ ∣ ℓ ^ k - 1 := fun h ↦
    (Fact.out : ℓ.Prime).not_dvd_one <|
      (Nat.dvd_sub_iff_right (one_le_pow₀ (Fact.out : ℓ.Prime).pos)
        (dvd_pow_self ℓ (NeZero.ne k))).1 h
  refine ⟨O, fun _ hx_norm hx_mem ↦
    ⟨hx_norm, (le_sup_left : K₀.toIntermediateField ≤ K.toIntermediateField) hx_mem⟩, ?_, ?_⟩
  · exact (addVal_ell_le_finrank O K.1 fun _ hx ↦ hx.2).trans (Nat.cast_le.2 h_deg)
  · exact le_card_residueField_of_isPrimitiveRoot h_not_dvd (ζ := ⟨ζ, hζ_mem⟩) hζ

variable (ℓ) in
/-- For every natural number `c` and every coefficient ring, that is, the ring of integers of a
finite Galois extension of `ℚ_ℓ`, there is a coefficient ring containing it whose residue field has
more than `c · e + 1` elements, where `e`, the valuation of `ℓ`, is the ramification index of the
containing ring. -/
lemma frequently_lt_card_residueField (c : ℕ) :
    ∃ᶠ O : CoeffRing ℓ in Filter.atTop,
      c * addVal O (ℓ : ↑O) + 1 < Nat.card (ResidueField O) := by
  -- Adjoin to the field `K₀`, of degree `d`, a primitive root of unity of order `ℓ ^ k - 1`, where
  -- `c d k + 2 < ℓ ^ k`.
  refine Filter.frequently_atTop.2 ?_
  rintro ⟨_, K₀, rfl⟩
  let d : ℕ := finrank ℚ_[ℓ] K₀
  obtain ⟨k, hk_pos, hk⟩ : ∃ k : ℕ, 0 < k ∧ c * (d * k) + 1 < ℓ ^ k - 1 := by
    simpa only [← mul_assoc] using
      Nat.exists_mul_add_lt_pow_sub_one (Fact.out : ℓ.Prime).one_lt (c * d) 1
  have : NeZero k := ⟨hk_pos.ne'⟩
  obtain ⟨O, hO, _, h_card⟩ := exists_coeffRing_pow_sub_one_le_card_residueField K₀ k
  refine ⟨O, ?_, ?_⟩
  · rintro x ⟨hx_norm, hx_mem⟩
    exact hO x hx_norm hx_mem
  calc c * addVal O (ℓ : ↑O) + 1 ≤ c * (d * k : ℕ) + 1 := by gcongr
    _ < (ℓ ^ k - 1 : ℕ) := by exact_mod_cast hk
    _ ≤ Nat.card (ResidueField O) := Nat.cast_le.2 h_card

end New.Selmer
