module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Lib.General.Algebra.AdicCompletion
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RingTheory.MvPowerSeries.Dvd
import TauCeti.RingTheory.MvPowerSeries.Order
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Power series with prime power exponents, congruences and convergent sums

This file studies power series supported in degrees `p ^ i` and congruences between power
series modulo a constant `π`, with the facts on continuity and convergent sums that are needed to
work with such congruences.

## Main definitions and results

* `New.primePowerSeries`: the coefficient is `1` at degrees `p ^ i` for `i ∈ I` and `0` elsewhere.
* `New.primePowerSeries_even_pow`: in characteristic `p` the `p`-th power of `∑_{i even} z ^ p ^ i`
  is `∑_{i odd} z ^ p ^ i`.
* `New.exists_eq_pow_add_pow_of_coeff_mul_ne_zero`: a product of two such series has terms only in
  degrees `p ^ i + p ^ j`.
* `New.dvd_sum_pow_sub_sum`: for a prime `p` the `p ^ j`-th powers are additive modulo a divisor of
  `p`.
* `New.continuous_subst_of_constantCoeff_eq_zero`: substitution of finitely many series without
  constant term is continuous.
* `New.C_dvd_of_hasSum`: over the valuation ring of `ℂ_[p]` a convergent sum of power series
  divisible by `π` is divisible by `π`.

Power series carry the topology of coefficientwise convergence.

## Relation to the literature

Known result: elementary facts on power series in characteristic `p`.

Known result: elementary facts on formal power series with the topology of coefficientwise
convergence. Source: Bourbaki, Algebra II, Chapter IV.
-/

@[expose] public section

/-! ## Series with prime power exponents -/

section PrimePowerSeries

open PowerSeries Finset

namespace New
variable {R : Type*} [CommRing R] {p : ℕ} {I J : Set ℕ}

variable (R p I) in
open Classical in
/-- The series over `R` with coefficient `1` in each distinct degree `p ^ i` for `i ∈ I` and `0`
elsewhere. For `2 ≤ p` this is `∑_{i ∈ I} z ^ p ^ i`. -/
noncomputable def primePowerSeries : R⟦X⟧ :=
  mk fun n : ℕ ↦ if ∃ i ∈ I, n = p ^ i then 1 else 0

/-- Mapping coefficients along a ring homomorphism `f : R →+* S` sends `primePowerSeries R p I`
to `primePowerSeries S p I`. -/
lemma map_primePowerSeries {S : Type*} [CommRing S] (f : R →+* S) :
    (primePowerSeries R p I).map f = primePowerSeries S p I := by
  ext n
  simp only [primePowerSeries, coeff_map, coeff_mk, apply_ite f, map_one, map_zero]

/-- In characteristic `p` the `p`-th power of `∑_{i even} z ^ p ^ i` is `∑_{i odd} z ^ p ^ i`. Here
`primePowerSeries R p I` is the series `∑_{i ∈ I} z ^ p ^ i`. -/
lemma primePowerSeries_even_pow [Fact p.Prime] [CharP R p] :
    primePowerSeries R p {i : ℕ | Even i} ^ p = primePowerSeries R p {i : ℕ | Odd i} := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h_frob : (expand p hp (primePowerSeries R p {i : ℕ | Even i})).map (frobenius R p) =
      primePowerSeries R p {i : ℕ | Even i} ^ p := MvPowerSeries.map_frobenius_expand p hp
  have h_exp (n : ℕ) :
      (p ∣ n ∧ ∃ i : ℕ, Even i ∧ n / p = p ^ i) ↔ ∃ i : ℕ, Odd i ∧ n = p ^ i := by
    constructor
    · rintro ⟨⟨k, rfl⟩, i, hi, hk⟩
      exact ⟨i + 1, hi.add_one, by rw [pow_succ', ← hk, Nat.mul_div_cancel_left k hp.bot_lt]⟩
    · rintro ⟨i, ⟨k, rfl⟩, rfl⟩
      exact ⟨dvd_pow_self p (by omega), 2 * k, even_two_mul k, by simp [pow_succ, hp]⟩
  ext n
  rw [← h_frob, coeff_map, coeff_expand]
  simp only [primePowerSeries, coeff_mk, Set.mem_ofPred_eq, ← h_exp, ← ite_and,
    apply_ite (frobenius R p), map_one, map_zero]

/-- Every nonzero coefficient of `primePowerSeries R p I * primePowerSeries R p J` has degree
`p ^ i + p ^ j` for some `i ∈ I` and `j ∈ J`. -/
lemma exists_eq_pow_add_pow_of_coeff_mul_ne_zero {n : ℕ}
    (h_coeff : coeff n (primePowerSeries R p I * primePowerSeries R p J) ≠ 0) :
    ∃ i ∈ I, ∃ j ∈ J, n = p ^ i + p ^ j := by
  have h_support {K : Set ℕ} {a : ℕ} (ha : coeff a (primePowerSeries R p K) ≠ 0) :
      ∃ i ∈ K, a = p ^ i := by_contra fun h_not ↦ ha (by simp [primePowerSeries, h_not])
  rw [coeff_mul] at h_coeff
  obtain ⟨⟨a, b⟩, hab, h_ne⟩ := exists_ne_zero_of_sum_ne_zero h_coeff
  obtain ⟨i, hi, rfl⟩ := h_support (left_ne_zero_of_mul h_ne)
  obtain ⟨j, hj, rfl⟩ := h_support (right_ne_zero_of_mul h_ne)
  exact ⟨i, hi, j, hj, (mem_antidiagonal.1 hab).symm⟩

/-- The number `p ^ i + p ^ i'` has the form `(p ^ e + 1) p ^ j` where `e` has the parity of
`i + i'`. -/
lemma exists_pow_add_pow_eq (p i i' : ℕ) :
    ∃ e j : ℕ, (Odd e ↔ Odd (i + i')) ∧ p ^ i + p ^ i' = (p ^ e + 1) * p ^ j := by
  wlog h : i' ≤ i generalizing i i' with h_symm
  · simpa only [add_comm] using h_symm i' i (le_of_not_ge h)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨e, i', by grind, by ring⟩

/-- The degree `(p ^ e + 1) * p ^ j` attached to a pair `(e, j) ∈ S × ℕ`. -/
private abbrev restrictedDeg (p : ℕ) {S : Set ℕ} (x : S × ℕ) : ℕ :=
  (p ^ (x.1 : ℕ) + 1) * p ^ x.2

variable (hp : 2 ≤ p)

include hp

/-- For `2 ≤ p` the numbers `e` and `j` are determined by `(p ^ e + 1) p ^ j`. -/
lemma injective_pow_add_one_mul_pow :
    Function.Injective fun x : ℕ × ℕ ↦ (p ^ x.1 + 1) * p ^ x.2 := by
  -- The sum lies in (p^(e+j), p^(e+j+1)]. Two equal powers of 2 attain the upper endpoint.
  have larger (e j : ℕ) : Nat.clog p (p ^ (e + j) + p ^ j) = e + j + 1 := by
    apply le_antisymm
    · apply Nat.clog_le_of_le_pow
      calc
        p ^ (e + j) + p ^ j ≤ p ^ (e + j) * 2 := by
          rw [Nat.mul_two]
          exact Nat.add_le_add_left (Nat.pow_le_pow_right (by omega) (Nat.le_add_left j e)) _
        _ ≤ p ^ (e + j + 1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hp
    · exact (Nat.lt_clog_iff_pow_lt hp).2 (Nat.lt_add_of_pos_right (pow_pos (by omega) _))
  rintro ⟨e, j⟩ ⟨e', j'⟩ h
  change (p ^ e + 1) * p ^ j = (p ^ e' + 1) * p ^ j' at h
  simp only [add_mul, one_mul, ← pow_add] at h
  have hmax : e + j = e' + j' :=
    Nat.succ.inj (by simpa only [larger] using congrArg (Nat.clog p) h)
  rw [hmax, Nat.add_left_cancel_iff] at h
  have hj : j = j' := Nat.pow_right_injective hp h
  exact Prod.ext (by omega) hj

/-- For `2 ≤ p` and a subset `S ⊆ ℕ`, the restricted degree map `restrictedDeg p` on `S × ℕ` is
injective. -/
private lemma injective_restrictedDeg (S : Set ℕ) :
    Function.Injective (restrictedDeg p (S := S)) :=
  (injective_pow_add_one_mul_pow hp).comp (Subtype.val_injective.prodMap Function.injective_id)

/-- For `2 ≤ p` one has `p ^ i + p ^ i' = (p ^ e + 1) p ^ j` exactly if `j` is the smaller
and `e + j` the larger of the numbers `i` and `i'`. -/
lemma pow_add_pow_eq_iff {i i' e j : ℕ} :
    p ^ i + p ^ i' = (p ^ e + 1) * p ^ j ↔ (i, i') = (e + j, j) ∨ (i, i') = (j, e + j) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> ring⟩
  wlog h_le : i' ≤ i generalizing i i' with h_symm
  · simpa [and_comm, or_comm] using h_symm ((add_comm _ _).trans h) (le_of_not_ge h_le)
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + i' := Nat.exists_eq_add_of_le' h_le
  have h_mul : (p ^ k + 1) * p ^ i' = (p ^ e + 1) * p ^ j := by grind
  obtain ⟨⟩ : (k, i') = (e, j) := injective_pow_add_one_mul_pow hp h_mul
  exact .inl rfl

open scoped Classical in
/-- For `2 ≤ p` the coefficient of degree `(p ^ e + 1) p ^ j` in the product of
`primePowerSeries R p I = ∑_{i ∈ I} z ^ p ^ i` and `primePowerSeries R p J = ∑_{i' ∈ J} z ^ p ^ i'`
counts the pairs `(i, i') ∈ I × J` among `(e + j, j)` and `(j, e + j)`. -/
lemma coeff_primePowerSeries_mul (e j : ℕ) :
    coeff ((p ^ e + 1) * p ^ j) (primePowerSeries R p I * primePowerSeries R p J) =
      ∑ x ∈ ({(e + j, j), (j, e + j)} : Finset (ℕ × ℕ)), if x.1 ∈ I ∧ x.2 ∈ J then 1 else 0 := by
  have h_inj : Function.Injective fun i : ℕ ↦ p ^ i :=
    Nat.pow_right_injective hp
  have h_mem {i i' : ℕ} : (p ^ i, p ^ i') ∈ antidiagonal ((p ^ e + 1) * p ^ j) ↔
      (i, i') ∈ ({(e + j, j), (j, e + j)} : Finset (ℕ × ℕ)) := by
    simp [pow_add_pow_eq_iff hp]
  rw [coeff_mul]
  refine (sum_of_injOn (fun x : ℕ × ℕ ↦ (p ^ x.1, p ^ x.2)) (h_inj.prodMap h_inj).injOn
    (fun x hx ↦ h_mem.2 hx) ?_ fun x _ ↦ ?_).symm
  · rintro ⟨a, b⟩ hab h_not
    simp only [primePowerSeries, coeff_mk, mul_ite, mul_one, mul_zero, ite_eq_right_iff]
    rintro ⟨i', -, rfl⟩ ⟨i, -, rfl⟩
    exact absurd ⟨(i, i'), h_mem.1 hab, rfl⟩ h_not
  · simp only [primePowerSeries, coeff_mk, h_inj.eq_iff, exists_eq_right', ite_zero_mul_ite_zero,
      mul_one]

/-- For `2 ≤ p` and odd `e` the product of `∑_{i odd} z ^ p ^ i` and `∑_{i even} z ^ p ^ i`
has coefficient `1` in degree `(p ^ e + 1) p ^ j`. -/
lemma coeff_primePowerSeries_odd_mul_even {e : ℕ} (he : Odd e) (j : ℕ) :
    coeff ((p ^ e + 1) * p ^ j)
      (primePowerSeries R p {i : ℕ | Odd i} * primePowerSeries R p {i : ℕ | Even i}) = 1 := by
  have h_ne : (e + j, j) ≠ (j, e + j) := by simpa using he.pos.ne'
  rw [coeff_primePowerSeries_mul hp, sum_pair h_ne]
  rcases j.even_or_odd with hj | hj
  · simp [hj, he.add_even hj, Nat.not_odd_iff_even.2 hj]
  · simp [hj, he.add_odd hj, Nat.not_even_iff_odd.2 hj]

/-- For `2 ≤ p` the square of `primePowerSeries R p Set.univ = ∑_i z ^ p ^ i` has in degree
`(p ^ e + 1) p ^ j` the coefficient `1` if `e = 0`, and `2` otherwise. -/
lemma coeff_primePowerSeries_univ_sq (e j : ℕ) :
    coeff ((p ^ e + 1) * p ^ j) (primePowerSeries R p Set.univ ^ 2) = if e = 0 then 1 else 2 := by
  rw [sq, coeff_primePowerSeries_mul hp]
  split_ifs with he <;> simp [he]

section Sums
open WithPiTopology
variable [TopologicalSpace R]

/-- Let `2 ≤ p`. A series `f` that has terms only in the degrees `(p ^ e + 1) p ^ j`
with `e ∈ S`, with coefficients `l e j`, is the sum of the `l e j • (z ^ p ^ e z) ^ p ^ j` in the
topology of coefficientwise convergence. -/
lemma hasSum_smul_X_pow_mul_X_pow {S : Set ℕ} {l : ℕ → ℕ → R} {f : R⟦X⟧}
    (h_coeff : ∀ e ∈ S, ∀ j : ℕ, coeff ((p ^ e + 1) * p ^ j) f = l e j)
    (h_support : ∀ n : ℕ, coeff n f ≠ 0 → ∃ e ∈ S, ∃ j : ℕ, n = (p ^ e + 1) * p ^ j) :
    HasSum (fun x : S × ℕ ↦ l x.1 x.2 • (X ^ p ^ (x.1 : ℕ) * X : R⟦X⟧) ^ p ^ x.2) f := by
  have h_zero (n : ℕ) (hn : n ∉ Set.range (restrictedDeg p (S := S))) :
      monomial n (coeff n f) = 0 := by
    by_contra h_ne
    obtain ⟨e, he, j, rfl⟩ := h_support n fun h ↦ h_ne (by simp [h])
    exact hn ⟨(⟨e, he⟩, j), rfl⟩
  have h_term (x : S × ℕ) : l x.1 x.2 • (X ^ p ^ (x.1 : ℕ) * X : R⟦X⟧) ^ p ^ x.2 =
      monomial (restrictedDeg p x) (coeff (restrictedDeg p x) f) := by
    rw [h_coeff _ x.1.property, ← pow_succ, ← pow_mul, X_pow_eq, ← map_smul, smul_eq_mul, mul_one]
  simpa only [h_term, Function.comp_def] using
    ((injective_restrictedDeg hp S).hasSum_iff h_zero).2 (hasSum_of_monomials_self f)

/-- For `2 ≤ p` and `l ∈ R` the series `l (∑_{i odd} z ^ p ^ i) (∑_{i even} z ^ p ^ i)` is
the sum of the `l (z ^ p ^ e z) ^ p ^ j` over the odd `e` and all `j`. -/
lemma hasSum_primePowerSeries_odd_mul_even (l : R) :
    HasSum (fun x : {e : ℕ | Odd e} × ℕ ↦ l • (X ^ p ^ (x.1 : ℕ) * X : R⟦X⟧) ^ p ^ x.2)
      (l • (primePowerSeries R p {i : ℕ | Odd i} * primePowerSeries R p {i : ℕ | Even i})) := by
  refine hasSum_smul_X_pow_mul_X_pow hp (l := fun _ _ ↦ l) (fun e he j ↦ ?_) fun n hn ↦ ?_
  · simp [coeff_primePowerSeries_odd_mul_even hp he]
  · rw [coeff_smul] at hn
    obtain ⟨i, hi, i', hi', rfl⟩ :=
      exists_eq_pow_add_pow_of_coeff_mul_ne_zero (right_ne_zero_of_smul hn)
    obtain ⟨e, j, he, h_eq⟩ := exists_pow_add_pow_eq p i i'
    exact ⟨e, he.2 (Odd.add_even hi hi'), j, h_eq⟩

/-- Let `2 ≤ p`, let `half` be an inverse of `2` in `R`, let `l ∈ R` and
`P = primePowerSeries R p Set.univ = ∑_i z ^ p ^ i`. Then `l (P ^ 2 - z ^ 2 / 2)` is the sum of the
`l_{e j} (z ^ p ^ e z) ^ p ^ j` over all `e` and `j`, where `l_{0 0} = l / 2`, `l_{0 j} = l` for
`j ≥ 1`, and `l_{e j} = 2 l` for `e ≥ 1`. -/
lemma hasSum_primePowerSeries_univ_sq_sub {half : R} (h_half : 2 * half = 1) (l : R) :
    HasSum (fun x : ↥(Set.univ : Set ℕ) × ℕ ↦
        (if (x.1 : ℕ) = 0 then if x.2 = 0 then l * half else l else 2 * l) •
          (X ^ p ^ (x.1 : ℕ) * X : R⟦X⟧) ^ p ^ x.2)
      (l • (primePowerSeries R p Set.univ ^ 2 - half • X ^ 2)) := by
  have h_two {e j : ℕ} : (p ^ e + 1) * p ^ j = 2 ↔ e = 0 ∧ j = 0 := by
    simpa using (injective_pow_add_one_mul_pow hp).eq_iff (a := (e, j)) (b := (0, 0))
  refine hasSum_smul_X_pow_mul_X_pow hp
    (l := fun e j ↦ if e = 0 then if j = 0 then l * half else l else 2 * l)
    (fun e _ j ↦ ?_) fun n hn ↦ ?_
  · simp only [coeff_smul, map_sub, coeff_primePowerSeries_univ_sq hp, coeff_X_pow, h_two,
      smul_eq_mul, ite_and]
    split_ifs <;> grind
  · obtain rfl | h_ne := eq_or_ne n 2
    · exact ⟨0, Set.mem_univ 0, 0, (h_two.2 ⟨rfl, rfl⟩).symm⟩
    rw [coeff_smul, map_sub, coeff_smul, coeff_X_pow, ite_eq_right h_ne, smul_zero, sub_zero,
      sq] at hn
    obtain ⟨i, -, i', -, rfl⟩ :=
      exists_eq_pow_add_pow_of_coeff_mul_ne_zero (right_ne_zero_of_smul hn)
    obtain ⟨e, j, -, h_eq⟩ := exists_pow_add_pow_eq p i i'
    exact ⟨e, Set.mem_univ e, j, h_eq⟩

end Sums

end New

end PrimePowerSeries

/-! ## Congruences and infinite sums of power series -/

section SeriesCongruences

open MvPowerSeries WithPiTopology

namespace New

variable {R σ τ ι : Type*} [CommRing R]

/-- If `π` divides the prime `p` in `R`, then `p ^ j`-th powers are additive modulo `π`. -/
lemma dvd_sum_pow_sub_sum {p : ℕ} [Fact p.Prime] {π : R} (hπ : π ∣ (p : R)) (t : Finset ι)
    (f : ι → R) (j : ℕ) : π ∣ (∑ i ∈ t, f i) ^ p ^ j - ∑ i ∈ t, f i ^ p ^ j := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  nontriviality R ⧸ Ideal.span {π}
  have h_char : CharP (R ⧸ Ideal.span {π}) p := by
    rwa [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast (Ideal.Quotient.mk _),
      Ideal.Quotient.eq_zero_iff_dvd]
  simp only [map_pow, map_sum, sum_pow_char_pow]

/-- Substitution of series `Z x` without constant term for finitely many variables `x` is continuous
in the topology of coefficientwise convergence. -/
lemma continuous_subst_of_constantCoeff_eq_zero [Finite σ] [TopologicalSpace R]
    [IsTopologicalSemiring R] {Z : σ → MvPowerSeries τ R}
    (hZ : ∀ x : σ, constantCoeff (Z x) = 0) :
    Continuous fun F : MvPowerSeries σ R ↦ F.subst Z := by
  -- Each coefficient of `F.subst Z` is a linear form in finitely many coefficients of `F`.
  have h_fin (n : ℕ) : {d : σ →₀ ℕ | d.degree ≤ n}.Finite := Finsupp.finite_of_degree_le n
  have h_coeff (m : τ →₀ ℕ) (F : MvPowerSeries σ R) : coeff m (F.subst Z) =
      ∑ d ∈ (h_fin m.degree).toFinset, coeff d F * coeff m (d.prod fun x k ↦ Z x ^ k) := by
    rw [coeff_subst (hasSubst_of_constantCoeff_zero hZ)]
    refine finsum_eq_sum_of_support_subset _ fun d hd ↦ ?_
    by_contra h_not_mem
    have h_lt : m.degree < d.degree := by simpa using h_not_mem
    have h_zero : coeff m (d.prod fun x k ↦ Z x ^ k) = 0 :=
      coeff_of_lt_order ((Nat.cast_lt.2 h_lt).trans_le (degree_le_order_prod_pow hZ d))
    exact hd (by simp only [h_zero, smul_zero])
  refine continuous_pi fun m ↦ (continuous_congr (h_coeff m)).2 ?_
  exact continuous_finsetSum _ fun d _ ↦ (continuous_coeff R d).mul continuous_const

/-- A family of power series is summable, in the topology of coefficientwise convergence, if for
each `n` only finitely many of its members have order at most `n`. -/
lemma summable_of_finite_order_le [TopologicalSpace R] {f : ι → MvPowerSeries σ R}
    (hf : ∀ n : ℕ, {i : ι | (f i).order ≤ n}.Finite) : Summable f :=
  summable_iff_summable_coeff.2 fun d ↦
    summable_of_hasFiniteSupport ((hf d.degree).subset fun _ hi ↦ order_le hi)

/-- The family `l e j • G e ^ p ^ j`, indexed by `e ∈ S` and `j ∈ ℕ`, is summable if `1 < p` and
each `G e` has order at least `p ^ e + 1`. -/
lemma summable_smul_pow_pow [TopologicalSpace R] {p : ℕ} (hp : 1 < p) {G : ℕ → MvPowerSeries σ R}
    (hG : ∀ e : ℕ, ((p ^ e + 1 : ℕ) : ℕ∞) ≤ (G e).order) (S : Set ℕ) (l : ℕ → ℕ → R) :
    Summable fun x : S × ℕ ↦ l x.1 x.2 • G x.1 ^ p ^ x.2 := by
  -- The degree bound of each low-order term belongs to the finite interval [0, n].
  refine summable_of_finite_order_le fun n ↦
    ((Set.finite_Iic n).preimage (injective_restrictedDeg hp S).injOn).subset ?_
  rintro ⟨⟨e, _⟩, j⟩ (hx : (l e j • G e ^ p ^ j).order ≤ n)
  have bound : p ^ j • ((p ^ e + 1 : ℕ) : ℕ∞) ≤ n :=
    (nsmul_le_nsmul_right (hG e) _).trans ((le_order_pow _).trans (le_order_smul.trans hx))
  change (p ^ e + 1) * p ^ j ≤ n
  rw [mul_comm]
  exact ENat.natCast_le_natCast.mp (by simpa [mul_add] using bound)

variable {p : ℕ} [Fact p.Prime]

/-- In the valuation ring of `ℂ_[p]` the sum of a convergent family of multiples of `π` is a
multiple of `π`. -/
lemma dvd_of_hasSum {π a : valRingCp p} {f : ι → valRingCp p} (h_sum : HasSum f a)
    (hf : ∀ i : ι, π ∣ f i) : π ∣ a := by
  have h_closed : IsClosed {y : valRingCp p | π ∣ y} := by
    simpa only [valRingCp.dvd_iff_norm_le] using
      isClosed_le continuous_subtypeVal.norm continuous_const
  exact h_closed.mem_of_tendsto h_sum (.of_forall fun t ↦ Finset.dvd_sum fun i _ ↦ hf i)

/-- A convergent sum of power series over the valuation ring `valRingCp p` of `ℂ_[p]`, each
divisible by the constant `π`, is divisible by `π`. -/
lemma C_dvd_of_hasSum {π : valRingCp p} {F : MvPowerSeries σ (valRingCp p)}
    {f : ι → MvPowerSeries σ (valRingCp p)} (h_sum : HasSum f F) (hf : ∀ i : ι, C π ∣ f i) :
    C π ∣ F :=
  (C_dvd_iff_dvd_coeff _ _).2 fun d ↦ dvd_of_hasSum (hasSum_iff_hasSum_coeff.1 h_sum d) fun i ↦
    (C_dvd_iff_dvd_coeff _ _).1 (hf i) d

end New

end SeriesCongruences

/-! ## Congruences in one variable -/

section OneVariable

open PowerSeries

namespace New

/-- If `F ≡ l G` and `G ≡ H` modulo `D` in an `R`-algebra, then `F ≡ l H` modulo `D`. -/
lemma dvd_sub_smul_of_dvd_sub {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {l : R} {D F G H : A} (hF : D ∣ F - l • G) (hG : D ∣ G - H) : D ∣ F - l • H := by
  have h_eq : F - l • H = (F - l • G) + l • (G - H) := by module
  rw [h_eq, Algebra.smul_def l (G - H)]
  exact hF.add (hG.mul_left _)

/-- In `ℂ_[p]` let `‖t‖ ≤ ‖π‖ < 1` and `‖a‖ ≤ 1`. If `(1 - t) x ≡ a` modulo `π`, then `x ≡ a` modulo
`π`, where `y ≡ y'` means `‖y - y'‖ ≤ ‖π‖`. -/
lemma norm_sub_le_of_norm_one_sub_mul_sub_le {p : ℕ} [Fact p.Prime] {π t x a : ℂ_[p]}
    (hπ : ‖π‖ < 1) (ht : ‖t‖ ≤ ‖π‖) (ha : ‖a‖ ≤ 1) (hx : ‖(1 - t) * x - a‖ ≤ ‖π‖) :
    ‖x - a‖ ≤ ‖π‖ := by
  calc ‖x - a‖ = ‖(1 - t) * (x - a)‖ := by simp [ht.trans_lt hπ]
    _ = ‖((1 - t) * x - a) + t * a‖ := by ring_nf
    _ ≤ ‖π‖ := (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hx (by grw [norm_mul, ha, mul_one, ht]))

end New

end OneVariable
