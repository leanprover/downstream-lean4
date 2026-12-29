module

import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import Lib.Speed

/-!
# Absolutely integrally closed rings and their stability properties; Frobenius powers

* `New.Variety.frobPow`: the ring endomorphism `x ↦ x ^ p ^ f`, for a prime `p` with `p = 0` in
  the ring.
* `New.Variety.IsAbsIntegrallyClosed`: every monic polynomial of positive degree has a root (the
  ring need not be a domain).
* The property passes to subrings that are integrally closed in the ring
  (`New.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn`), to quotients
  (`New.Variety.IsAbsIntegrallyClosed.of_surjective`) and to localisations
  (`New.Variety.IsAbsIntegrallyClosed.of_isLocalization`). For a field it means algebraically
  closed: algebraically closed fields have it by an instance, and
  `New.Variety.IsAbsIntegrallyClosed.isAlgClosed` gives the converse.
* `New.Variety.IsAbsIntegrallyClosed.exists_root_map_eq`,
  `New.Variety.IsAbsIntegrallyClosed.mem_range_of_isIntegralElem`: for `f : A →+* B` from an
  absolutely integrally closed ring into a domain, roots in `B` of monic polynomials over `A` lift
  to roots in `A`, so integral elements lie in the image.
-/

@[expose] public section

open Polynomial

namespace New.Variety

/-- The ring endomorphism `x ↦ x ^ p ^ f` of a commutative ring `B` in which the prime `p` is
zero. -/
@[simps! -fullyApplied]
def frobPow {p : ℕ} {B : Type*} [Fact (Nat.Prime p)] [CommRing B] (h : (p : B) = 0) (f : ℕ) :
    B →+* B :=
  -- The map is additive because the mixed terms of the binomial expansion are multiples of `p`.
  RingHom.mk' (powMonoidHom (p ^ f)) (by simp [add_pow_prime_pow_eq Fact.out, h])

/-- `A` is absolutely integrally closed: every monic polynomial over `A` of positive degree has a
root in `A`. -/
@[stacks 0DCL "in the equivalent form of 0DCM (2)"]
class IsAbsIntegrallyClosed (A : Type*) [CommRing A] : Prop where
  /-- Every monic polynomial over `A` of positive degree has a root in `A`. -/
  exists_root (P : A[X]) : Monic P → 0 < P.natDegree → ∃ x : A, P.IsRoot x

variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]

/-- Identify `IsAbsIntegrallyClosed A` with `TauCeti.IsAbsolutelyIntegrallyClosed A`
for any commutative ring `A`. -/
private theorem isAbsIntegrallyClosed_iff_tauCeti :
    IsAbsIntegrallyClosed A ↔ TauCeti.IsAbsolutelyIntegrallyClosed A :=
  ⟨fun h ↦ ⟨h.exists_root⟩, fun h ↦ ⟨h.exists_root⟩⟩

/-- An algebraically closed field is absolutely integrally closed. -/
instance [IsAlgClosed K] : IsAbsIntegrallyClosed K :=
  isAbsIntegrallyClosed_iff_tauCeti.mpr inferInstance

namespace IsAbsIntegrallyClosed

/-- A field that is absolutely integrally closed is algebraically closed. -/
lemma isAlgClosed (hK : IsAbsIntegrallyClosed K) : IsAlgClosed K :=
  TauCeti.isAbsolutelyIntegrallyClosed_iff_isAlgClosed.mp (isAbsIntegrallyClosed_iff_tauCeti.mp hK)

/-- If `A` is absolutely integrally closed and `f : B →+* A` is a ring map, then every monic
polynomial over `B` of positive degree has a root in `A` along `f`. -/
lemma exists_eval₂_eq_zero [hA : IsAbsIntegrallyClosed A] (f : B →+* A) {P : B[X]} (hP : Monic P)
    (h_deg : 0 < P.natDegree) : ∃ x : A, P.eval₂ f x = 0 := by
  nontriviality A
  simpa [eval_map] using hA.exists_root (P.map f) (hP.map f) (by rwa [hP.natDegree_map f])

variable (A) in
/-- If `A` is absolutely integrally closed and `B` is integrally closed in the `B`-algebra `A`
(in particular `B → A` is injective), then `B` is absolutely integrally closed. -/
@[stacks 0DCP "for any ring in which `B` is integrally closed, not only a localisation"]
lemma of_isIntegrallyClosedIn [hA : IsAbsIntegrallyClosed A] [Algebra B A]
    [h_closed : IsIntegrallyClosedIn B A] : IsAbsIntegrallyClosed B := by
  refine ⟨fun P hP h_deg ↦ ?_⟩
  obtain ⟨h_inj, h_range⟩ := isIntegrallyClosedIn_iff.1 h_closed
  obtain ⟨x, hx⟩ := hA.exists_eval₂_eq_zero (algebraMap B A) hP h_deg
  -- The root `x` is integral over `B`, so it comes from `B`; and `B → A` is injective.
  obtain ⟨b, rfl⟩ : ∃ b : B, algebraMap B A b = x := h_range ⟨P, hP, hx⟩
  exact ⟨b, h_inj (by simpa using hx)⟩

/-- A nonempty directed union of absolutely integrally closed subrings is absolutely integrally
closed. The coefficients of a monic polynomial all occur in one member of the family. -/
lemma iSup_of_directed {ι : Type*} [Nonempty ι] {S : ι → Subring A}
    (hS : Directed (· ≤ ·) S) (h_closed : ∀ i, IsAbsIntegrallyClosed (S i)) :
    IsAbsIntegrallyClosed (⨆ i, S i : Subring A) := by
  have (i : ι) := isAbsIntegrallyClosed_iff_tauCeti.mp (h_closed i)
  exact isAbsIntegrallyClosed_iff_tauCeti.mpr
    (TauCeti.IsAbsolutelyIntegrallyClosed.iSup_of_directed hS)

/-- In an absolutely integrally closed ring, every element has an `n`-th root for `n ≠ 0`. -/
lemma exists_pow_eq [hA : IsAbsIntegrallyClosed A] (n : ℕ) [hn : NeZero n] (a : A) :
    ∃ x : A, x ^ n = a := by
  let := isAbsIntegrallyClosed_iff_tauCeti.mp hA
  exact TauCeti.IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq a hn.pos

/-- Units in an absolutely integrally closed ring admit roots of every positive order. -/
lemma exists_nsmul_unit [IsAbsIntegrallyClosed A] {n : ℕ} (hn : n ≠ 0) (u : Additive Aˣ) :
    ∃ v : Additive Aˣ, n • v = u := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨v, hv⟩ := exists_pow_eq n (u.toMul : A)
  exact ⟨.ofMul (.ofPow _ v hn hv), Units.ext hv⟩

/-- The additively written units of an absolutely integrally closed ring are divisible. -/
instance [IsAbsIntegrallyClosed A] : IsDivisibleBy (Additive Aˣ) ℕ :=
  ⟨fun u _ hn ↦ exists_nsmul_unit hn u⟩

/-- In a nonzero absolutely integrally closed ring `A`, for `n > 1` and any `c`, `b` in `A`, the
equation `x ^ n - c * x = b` has a solution `x` in `A`. -/
lemma exists_pow_sub_mul_eq [hA : IsAbsIntegrallyClosed A] [Nontrivial A] (n : ℕ)
    [hn : Fact (1 < n)] (c b : A) : ∃ x : A, x ^ n - c * x = b := by
  -- The solutions are the roots of a monic polynomial of degree `n > 1`.
  let P : A[X] := X ^ n - (C c * X + C b)
  have hP : P.IsMonicOfDegree n :=
    (isMonicOfDegree_X_pow A n).sub (natDegree_linear_le.trans_lt hn.out)
  have h_deg : 0 < P.natDegree := (zero_lt_one.trans hn.out).trans_eq hP.natDegree_eq.symm
  simpa [P, ← sub_sub, sub_eq_zero] using hA.exists_root P hP.monic h_deg

/-- If `A` is absolutely integrally closed and `f : A →+* B` is a surjective ring map, then `B` is
absolutely integrally closed. -/
@[stacks 0DCN "first assertion"]
lemma of_surjective [hA : IsAbsIntegrallyClosed A] {f : A →+* B} (hf : Function.Surjective f) :
    IsAbsIntegrallyClosed B := by
  let := isAbsIntegrallyClosed_iff_tauCeti.mp hA
  exact isAbsIntegrallyClosed_iff_tauCeti.mpr
    (TauCeti.IsAbsolutelyIntegrallyClosed.of_surjective f hf)

/-- A localization `B` of an absolutely integrally closed ring `A` at a submonoid is absolutely
integrally closed. -/
@[stacks 0DCN "second assertion"]
lemma of_isLocalization [hA : IsAbsIntegrallyClosed A] (S : Submonoid A) [Algebra A B]
    [IsLocalization S B] : IsAbsIntegrallyClosed B := by
  let := isAbsIntegrallyClosed_iff_tauCeti.mp hA
  exact isAbsIntegrallyClosed_iff_tauCeti.mpr
    (TauCeti.IsAbsolutelyIntegrallyClosed.of_isLocalization S)

/-! ### Maps to a domain -/

/-- Let `A` be absolutely integrally closed, `f : A →+* B` a ring map to a domain, and `P` a monic
polynomial over `A`. Every root `x` in `B` of the image of `P` is `f a` for some root `a` of `P`
in `A`. -/
lemma exists_root_map_eq [hA : IsAbsIntegrallyClosed A] {f : A →+* B} [IsDomain B] {x : B}
    {P : A[X]} (hP : Monic P) (hx : P.eval₂ f x = 0) : ∃ a : A, P.IsRoot a ∧ f a = x := by
  let := isAbsIntegrallyClosed_iff_tauCeti.mp hA
  exact TauCeti.IsAbsolutelyIntegrallyClosed.exists_isRoot_of_eval₂_eq_zero f hP hx

/-- If `A` is absolutely integrally closed and `f : A →+* B` is a ring map to a domain, then every
element of `B` that is integral along `f` lies in the image of `f`. -/
lemma mem_range_of_isIntegralElem [hA : IsAbsIntegrallyClosed A] {f : A →+* B} [IsDomain B] {x : B}
    (hx : f.IsIntegralElem x) : x ∈ f.range := by
  obtain ⟨P, hP, hPx⟩ := hx
  obtain ⟨a, -, rfl⟩ := hA.exists_root_map_eq hP hPx
  exact ⟨a, rfl⟩

end IsAbsIntegrallyClosed

end New.Variety
