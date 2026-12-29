module

import Mathlib.Algebra.AffineMonoid.UniqueSums
import TauCeti.FieldTheory.Finite.Minpoly.BaseChange
import TauCeti.FieldTheory.Finite.Minpoly.Orbit
import TauCeti.NumberTheory.NumberField.CMField.ResidueField
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
public import Lib.Adelic.Adeles.Basic

/-!
# Frobenius orbits of roots over finite fields and residue fields at self-conjugate places

This file collects arithmetic lemmas on finite fields and on finite places of a CM field `E`. For
`P` irreducible over a finite field with `q` elements and a root `x` of `P` in an extension `K`, the
roots of `P` in `K` are the Frobenius conjugates `x^(q^i)`, `i < deg P`. For a CM field `E` with a
primitive root of unity of order `5040`, a place fixed by conjugation has a norm that is a square,
so places of prime norm are split. The file also contains a summation lemma.

* `New.FinPlace E`: the finite places `w` of `E`, that is, the nonzero primes of `𝓞 E`; `star w` is
  the complex conjugate of `w`.
* `w.q`: the norm of `w`, that is, the number of elements of its residue field.
* `w.IsSplit`: the statement `star w ≠ w`.

## Main definitions and results

* `New.two_notMem_of_star_eq`: if `E` contains an integer of trace `1` and even norm over its
  maximal real subfield, a place with `star w = w` does not lie above `2`;
  `HasEnoughRootsOfUnity.isSplit_of_two_mem` is the case of the hypothesis
  `HasEnoughRootsOfUnity E 5040`.
* `New.exists_sq_eq_q_of_star_eq`: if `E` contains `√-1`, a place fixed by conjugation and not above
  `2` has norm `w.q = r ^ 2` with `r % 4 = 3`; `HasEnoughRootsOfUnity.exists_sq_eq_q_of_inert`
  applies this to a field satisfying `HasEnoughRootsOfUnity E 5040`.
* `New.finite_prime_q_star_eq`, `New.isSplit_of_q_prime`: all but finitely many places of prime norm
  are moved by the conjugation, and all of them under the hypothesis `HasEnoughRootsOfUnity E 5040`.
* `New.root_pow_card_pow_eq_self_iff`, `New.root_pow_card_pow_eq_iff_modEq`: `x^(q^n) = x` iff
  `deg P ∣ n`, and `x^(q^a) = x^(q^b)` iff `a ≡ b` modulo `deg P`.
* `New.aroots_eq_frobenius_orbit`, `New.aroots_pow_eq_frobenius_orbit`: with multiplicity, the roots
  of `P` in `K` are the `x^(q^i)` for `i < deg P`, and the roots of `P^j` are the `x^(q^i)` for
  `i < deg (P^j)`.

## Relation to the literature

Known: standard facts on finite fields and on residue fields of CM fields.
-/

@[expose] public section

/-!
## Residue fields at self-conjugate places of a CM field

Residue-field cardinalities at the finite places of a CM field `E` fixed by complex conjugation.
If `E` has a primitive root of unity of order `5040`, its integers contain a square root `i` of
`-1` with `star i = -i`, and an `ω` with `ω + star ω = 1` and `ω * star ω` even.
-/

section InertResidue

open Nat NumberField New HasEnoughRootsOfUnity FiniteField Ideal Quotient

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {w : FinPlace E}

/-- Let the CM field `E` contain an integer `β` with `β + β̄ = 1` and `β β̄` even. Then the places
above `2` are split: a finite place `w` fixed by conjugation does not lie above `2`. -/
lemma New.two_notMem_of_star_eq {β : 𝓞 E} (hβ : β + star β = 1) (h_even : 2 ∣ β * star β)
    (hw : star w = w) : 2 ∉ w.asIdeal := by
  -- If `2` lies in `w`, so does `β β̄`, hence both `β` and `β̄`; but their sum is `1`.
  intro h_two
  have h_star (x : 𝓞 E) : star x ∈ w.asIdeal ↔ x ∈ w.asIdeal := by rw [← mem_star_place, hw]
  have h_mem : β ∈ w.asIdeal :=
    (w.isPrime.mem_or_mem (w.asIdeal.mem_of_dvd h_even h_two)).elim id (h_star β).1
  exact w.isPrime.one_notMem (by simpa [hβ] using add_mem h_mem ((h_star β).2 h_mem))

/-- Let the CM field `E` contain an integer `i` with `i² = -1` and `ī = -i`. If the finite
place `w` is fixed by conjugation and does not lie above `2`, its norm `w.q`, the number of
elements of its residue field, is `r²` with `r ≡ 3` modulo `4`. -/
lemma New.exists_sq_eq_q_of_star_eq {i : 𝓞 E} (hi_sq : i * i = -1) (hi_star : star i = -i)
    (h_two : 2 ∉ w.asIdeal) (hw : star w = w) :
    ∃ r : ℕ, r ^ 2 = w.q ∧ r % 4 = 3 := by
  have := w.isMaximal
  have hw_map : w.asIdeal.map (IsCMField.ringOfIntegersComplexConj E) = w.asIdeal :=
    (Ideal.map_comap_of_equiv (I := w.asIdeal) (starRingAut : 𝓞 E ≃+* 𝓞 E)).trans
      (congrArg (fun v : FinPlace E ↦ v.asIdeal) hw)
  have hi2 : i ^ 2 = -1 := by rwa [sq]
  -- Conjugation moves `i` modulo `w`: `conj i - i = -(2 * i)`, where `2 ∉ w` and `i` is a unit.
  have hi_unit : IsUnit i := .of_mul_eq_one (-i) (by simp [hi_sq])
  have hne : ∃ x, IsCMField.ringOfIntegersComplexConj E x - x ∉ w.asIdeal := by
    refine ⟨i, ?_⟩
    change star i - i ∉ w.asIdeal
    rw [hi_star, show -i - i = -(2 * i) by ring, neg_mem_iff]
    exact fun h ↦ (w.isPrime.mem_or_mem h).elim h_two (w.asIdeal.notMem_of_isUnit hi_unit)
  rw [FinPlace.q, absNorm_apply, Submodule.cardQuot_apply]
  exact ⟨_, (IsCMField.natCard_quotient_eq_sq w.asIdeal hw_map hne).symm,
    IsCMField.natCard_quotient_under_mod_four_eq_three w.asIdeal hw_map hi2 h_two⟩

end

/-- In a CM field `E` only finitely many places of prime norm are fixed by complex conjugation. -/
lemma New.finite_prime_q_star_eq (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    {w : FinPlace E | w.q.Prime ∧ star w = w}.Finite := by
  -- Such a place divides `y - ȳ` for every integer `y` of `E`, as `y` is congruent to a rational
  -- integer, and `y - ȳ ≠ 0` for some `y`.
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 E, y - star y ≠ 0 := by
    by_contra! h_fixed
    have h_int (z : 𝓞 E) : IsCMField.complexConj E z = z :=
      congrArg (algebraMap (𝓞 E) E) (sub_eq_zero.1 (h_fixed z)).symm
    have h_conj : starRingEnd E = RingHom.id E :=
      IsFractionRing.ringHom_ext (A := 𝓞 E) h_int
    exact IsCMField.complexConj_ne_one E (AlgEquiv.ext fun x ↦ RingHom.congr_fun h_conj x)
  have h_divisors : {w : FinPlace E | y - star y ∈ w.asIdeal}.Finite := by
    simp [← dvd_span_singleton, finite_factors, hy]
  exact h_divisors.subset fun w ⟨hq, hw⟩ ↦ w.sub_star_mem_of_prime_norm hq hw y

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [HasEnoughRootsOfUnity E 5040]
  {w : FinPlace E}

/-- If the CM field `E` contains a primitive root of unity of order `5040`, a finite place above
`2` is split, that is, moved by complex conjugation. -/
lemma HasEnoughRootsOfUnity.isSplit_of_two_mem (h_two : (2 : 𝓞 E) ∈ w.asIdeal) : w.IsSplit := by
  obtain ⟨ω, h_trace, h_norm⟩ := exists_add_star_eq_one_mul_star_eq_two (E := E)
  exact fun hw : star w = w ↦ two_notMem_of_star_eq h_trace h_norm.symm.dvd hw h_two

/-- If the CM field `E` contains a primitive root of unity of order `5040`, the norm `w.q` of a
finite place `w` fixed by conjugation is `r²` with `r ≡ 3` modulo `4`. -/
lemma HasEnoughRootsOfUnity.exists_sq_eq_q_of_inert (hw : star w = w) :
    ∃ r : ℕ, r ^ 2 = w.q ∧ r % 4 = 3 := by
  obtain ⟨i, hi_sq, hi_star⟩ := exists_mul_self_eq_neg_one (E := E)
  exact exists_sq_eq_q_of_star_eq hi_sq hi_star (fun h_two ↦ isSplit_of_two_mem h_two hw) hw

/-- If the CM field `E` contains a primitive root of unity of order `5040`, a finite place whose
norm `w.q` (the number of elements of its residue field) is prime is split, that is, moved by
complex conjugation. -/
lemma New.isSplit_of_q_prime (hq_prime : w.q.Prime) : w.IsSplit := by
  -- If `w` were its own conjugate, the prime `w.q` would be a square.
  intro (hw : star w = w)
  obtain ⟨r, hr, -⟩ := exists_sq_eq_q_of_inert hw
  exact Nat.Prime.not_prime_pow le_rfl (by rwa [hr])

end InertResidue

/-! ## The Frobenius automorphism of a finite field extension -/

/-- The `n`-th power of Frobenius over a finite field fixes every element exactly when the
extension degree divides `n`. -/
lemma FiniteField.finrank_dvd_iff_forall_pow_card_eq (k L : Type*) [Field k] [Finite k]
    [Field L] [Finite L] [Algebra k L] (n : ℕ) :
    Module.finrank k L ∣ n ↔ ∀ x : L, x ^ Nat.card k ^ n = x := by
  let : Fintype k := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card, ← orderOf_frobeniusAlgHom k L, orderOf_dvd_iff_pow_eq_one]
  simp [AlgHom.ext_iff, AlgHom.coe_pow, coe_frobeniusAlgHom, pow_iterate]

/-! ## Frobenius on the roots of polynomials over a finite field -/

namespace New

open Polynomial FiniteField Nat Multiset

attribute [local instance low] Fintype.ofFinite

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

@[simp]
lemma pow_pred_eq_one_iff {x : K} {Q : ℕ} (hQ : 2 ≤ Q) : x ^ (Q - 1) = 1 ↔ x ≠ 0 ∧ x ^ Q = x := by
  grind [pow_sub₀, zero_pow]

/-- The image in `K` of a unit of a finite field with `q` elements has `(q - 1)`-st power `1`. -/
@[simp]
lemma algebraMap_pow_card_pred_eq_one (a : kˣ) : algebraMap k K a ^ (Nat.card k - 1) = 1 := by
  simp [← map_pow, pow_card_sub_one_eq_one]

section RootPeriod

variable {P : k[X]} (hP : Irreducible P) {x : K} (hx : aeval x P = 0)

include hP hx

/-- Let `P` be irreducible over a finite field with `q` elements and `x` a root of `P` in `K`. Then
`x^(q^n) = x` iff the degree of `P` divides `n`. -/
lemma root_pow_card_pow_eq_self_iff {n : ℕ} : x ^ Nat.card k ^ n = x ↔ P.natDegree ∣ n := by
  simpa only [Nat.card_eq_fintype_card] using TauCeti.FiniteField.pow_card_pow_eq_self_iff hP hx

end RootPeriod

omit [Finite k] in
/-- If `P` over `k` and `Q` over a finite extension `k'` are irreducible with a common root,
the degree of `Q` is the degree of `P` divided by its gcd with `[k' : k]`. -/
lemma natDegree_eq_div_gcd_of_common_root (k' : Type*) [Field k'] [Finite k'] [Algebra k k']
    [Algebra k' K] {P : k[X]} {Q : k'[X]} (hP : Irreducible P) (hQ : Irreducible Q)
    {x : K} (hxP : aeval x P = 0) (hxQ : aeval x Q = 0) :
    Q.natDegree = P.natDegree / Nat.gcd P.natDegree (Module.finrank k k') := by
  let : Finite k := Finite.of_injective _ (algebraMap k k').injective
  exact hP.natDegree_eq_div_gcd_of_aeval_eq_zero hQ hxP hxQ

section IrreducibleRoot

variable {P : k[X]} (hP : Irreducible P) {x : K} (hx : aeval x P = 0)
include hP hx

/-- Let `P` be irreducible over a finite field with `q` elements and `x` a root of `P` in `K`. Then
`x^(q^a) = x^(q^b)` iff `a ≡ b` modulo the degree of `P`. -/
lemma root_pow_card_pow_eq_iff_modEq {a b : ℕ} :
    x ^ Nat.card k ^ a = x ^ Nat.card k ^ b ↔ a ≡ b [MOD P.natDegree] := by
  simpa only [Nat.card_eq_fintype_card] using
    TauCeti.FiniteField.pow_card_pow_eq_pow_card_pow_iff (a := a) (b := b) hP hx

/-- Let `P` be irreducible of degree `d` over a finite field with `q` elements and `x` a root of `P`
in `K`. The roots of `P` in `K`, with multiplicity, are `x, x^q, …, x^(q^(d-1))`. -/
lemma aroots_eq_frobenius_orbit :
    P.aroots K = Multiset.map (fun i : ℕ ↦ x ^ Nat.card k ^ i) (range P.natDegree) := by
  simpa only [Nat.card_eq_fintype_card] using TauCeti.FiniteField.aroots_eq_map_pow_card_pow hP hx

/-- With `q = |k|` and `x` a root in `K` of the irreducible `P`, the roots of `P ^ j` with
multiplicity are the `x ^ q ^ i` for `i < deg (P ^ j)`, and `x ^ q ^ deg (P ^ j) = x`. -/
lemma aroots_pow_eq_frobenius_orbit {j : ℕ} :
    (P ^ j).aroots K = Multiset.map (fun i : ℕ ↦ x ^ Nat.card k ^ i) (range (P ^ j).natDegree) ∧
      x ^ Nat.card k ^ (P ^ j).natDegree = x := by
  constructor
  · simpa only [Nat.card_eq_fintype_card] using
      TauCeti.FiniteField.aroots_pow_eq_map_pow_card_pow hP hx j
  · apply (root_pow_card_pow_eq_self_iff hP hx).2
    simp [natDegree_pow]

/-- Let `P` be irreducible over a finite field with `q` elements and `x` a root of `P` in `K`. Every
root of `P` in `K` is `x^(q^i)` for some `i < deg P`. -/
lemma exists_pow_card_pow_eq_of_root {y : K} (hy : aeval y P = 0) :
    ∃ i < P.natDegree, x ^ Nat.card k ^ i = y := by
  simpa [aroots_eq_frobenius_orbit hP hx] using mem_aroots.2 ⟨hP.ne_zero, hy⟩

end IrreducibleRoot

end New

/-! ## Splitting a sum into zero and units -/

/-- A sum over a finite group with zero separates into its term at `0` and the sum over units. -/
lemma New.sum_eq_add_sum_units {K V : Type*} [GroupWithZero K] [Fintype K] [Fintype Kˣ]
    [AddCommMonoid V] (f : K → V) : ∑ c : K, f c = f 0 + ∑ c : Kˣ, f c.val := by
  classical
  simp [Fintype.sum_eq_add_sum_subtype_ne f 0, ← unitsEquivNeZero.sum_comp]
