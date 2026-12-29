module

public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.NumberTheory.Multiplicity
import TauCeti.NumberTheory.Bernoulli.Polynomials
public import TauCeti.NumberTheory.DirichletCharacter.GroupDeterminant
import TauCeti.NumberTheory.DirichletCharacter.Voronoi.StickelbergerProperty
public import Lib.Speed

/-!
# A small nonzero integer in all Stickelberger ideals via Voronoi's congruence

The analytic input to the bound for the odd part of Ш: one nonzero integer X of controlled size
that, times c ^ (e + 1) - 1, lies in all the Stickelberger ideals for N and e.

* `New.OddPart.IsStickelbergerBound`: the two properties required of X, as a structure.
* `New.OddPart.exists_isStickelbergerBound`: such an X exists with X ≤ 2 ^ (N + e + 3) ^ 6, for
  e ≥ 1.

The idea: `New.OddPart.exists_isStickelbergerBound` delegates to Tau Ceti's
`TauCeti.exists_hasStickelbergerProperty`, which builds the bounded witness from the Bernoulli
group determinant (`TauCeti.bernoulliGroupDet`) and the twisted Voronoi congruence
(`DirichletCharacter.dvd_mul_sum_primorialBernoulli_sub_floor_sum`). The file also states the
progression power-sum congruence `New.OddPart.sq_dvd_primorial_mul_sum_pow_sub` for Tau Ceti's
primorial-scaled Bernoulli values `TauCeti.primorialBernoulli`.

## Relation to the literature

Known result: Voronoi's congruence for twisted power sums and the trivial zeros of Dirichlet
L-functions. Here the congruence is twisted by a possibly imprimitive character and stated for power
sums. One non-zero integer with an explicit size bound has the following property. For c ≡ 1 mod N,
(c ^ (e + 1) - 1) X is congruent, modulo every m prime to c, to 2 w times the twisted Stickelberger
sum, where w does not depend on m. This holds for every character ψ with ψ(-1) = -(-1) ^ e and
values in a domain of characteristic 0. In addition, for every prime l, some c ≡ 1 mod N prime to l
has (c ^ e - 1) (c ^ (e + 1) - 1) ∣ X. Source: K. Ireland, M. Rosen, A Classical Introduction to
Modern Number Theory, 2nd ed. 1990; for the untwisted statement also M. Eberl, Kummer's congruence,
Archive of Formal Proofs 2024, theory `Voronoi_Congruence`, theorem `voronoi_congruence` (after
H. Cohen, Number Theory II, Prop. 9.5.20). There, for even k ≥ 2, n > 0, a prime to n, and the
Bernoulli number B_k written in lowest terms as N_k / D_k, (a^k − 1) N_k ≡ k a^(k−1) D_k ·
∑_{m=1}^{n−1} m^(k−1) ⌊m a / n⌋ mod n, whereas Tau Ceti's
`DirichletCharacter.dvd_mul_sum_primorialBernoulli_sub_floor_sum` is twisted by a character χ
mod N and uses the primorial-scaled values `TauCeti.primorialBernoulli`.
-/

@[expose] public section

open Finset DirichletCharacter Nat Polynomial NeZero ZMod

/-- If `a ≡ 1 [MOD b]`, then `a` and `b` are coprime. -/
lemma Nat.ModEq.coprime_of_modEq_one {a b : ℕ} (h : a ≡ 1 [MOD b]) : a.Coprime b := by
  simpa using h.gcd_eq

namespace New.OddPart

variable (N e : ℕ) [NeZero N]

/-- For `N ≥ 1` and `e : ℕ`, the scaled Bernoulli polynomial
`primorial (e + 2) * N ^ (e + 2) * (B_{e+2}(X / N) - B_{e+2}(0))` has integer coefficients. -/
private lemma exists_map_eq_primorial_mul_bernoulli_sub_comp :
    ∃ p : ℤ[X], p.map (Int.castRingHom ℚ) =
      C ((primorial (e + 2) : ℚ) * N ^ (e + 2)) *
        (Polynomial.bernoulli (e + 2) - C (_root_.bernoulli (e + 2))).comp (C (N : ℚ)⁻¹ * X) := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne N)
  choose! c hc using fun i (hi : i < e + 2) ↦
    TauCeti.exists_intCast_eq_primorial_mul_bernoulli (k := e + 1) (Nat.lt_succ_iff.1 hi)
  refine ⟨∑ i ∈ range (e + 2),
    C (((e + 2).choose i : ℤ) * c i * (N : ℤ) ^ i) * X ^ (e + 2 - i), Polynomial.funext fun t ↦ ?_⟩
  have h_div := TauCeti.pow_mul_bernoulli_eval_div hN (e + 2) t
  rw [sum_range_succ, choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul,
    mul_one] at h_div
  have h_sub : (primorial (e + 2) : ℚ) * N ^ (e + 2) *
      ((Polynomial.bernoulli (e + 2)).eval (t / N) - _root_.bernoulli (e + 2)) =
      (primorial (e + 2) : ℚ) * ∑ i ∈ range (e + 2),
        ((e + 2).choose i : ℚ) * _root_.bernoulli i * t ^ (e + 2 - i) * N ^ i := by
    linear_combination (primorial (e + 2) : ℚ) * h_div
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X,
    eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_comp, eval_sub,
    div_eq_inv_mul] at h_sub ⊢
  rw [h_sub, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  simp only [map_mul, map_natCast, map_pow, eq_intCast, hc i (mem_range.1 hi)]
  ring

/-- For an integer polynomial `q : ℤ[X]` and an integer `t : ℤ`, casting `q.eval t` to `ℚ` equals
evaluating `q.map (Int.castRingHom ℚ)` at `(t : ℚ)`. -/
private lemma intCast_eval_eq_eval_map (q : ℤ[X]) (t : ℤ) :
    ((q.eval t : ℤ) : ℚ) = (q.map (Int.castRingHom ℚ)).eval (t : ℚ) := by
  simp

/-- For `N ≥ 1`, `e : ℕ`, and `p : ℤ[X]` whose image in `ℚ[X]` is
`primorial (e + 2) * N ^ (e + 2) * (B_{e+2}(X / N) - B_{e+2}(0))`, where `B_{e+2}` is the
`(e + 2)`-th Bernoulli polynomial, evaluating `p` at `x + u * N` for any `x : ℤ` and `u : ℕ`
shifts `p.eval x` by `N * primorial (e + 2) * (e + 2) * ∑ i ∈ range u, (x + i * N) ^ (e + 1)`. -/
private lemma eval_add_mul_eq_add_mul_sum_pow {p : ℤ[X]}
    (hp_map : p.map (Int.castRingHom ℚ) =
      C ((primorial (e + 2) : ℚ) * N ^ (e + 2)) *
        (Polynomial.bernoulli (e + 2) - C (_root_.bernoulli (e + 2))).comp (C (N : ℚ)⁻¹ * X))
    (x : ℤ) (u : ℕ) :
    p.eval (x + u * N) =
      p.eval x +
        N * (primorial (e + 2) * (e + 2) * ∑ i ∈ range u, (x + i * N) ^ (e + 1)) := by
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne N)
  have hp_eval (t : ℤ) : ((p.eval t : ℤ) : ℚ) = primorial (e + 2) * N ^ (e + 2) *
      ((Polynomial.bernoulli (e + 2)).eval ((t : ℚ) / N) - _root_.bernoulli (e + 2)) := by
    simp [intCast_eval_eq_eval_map, hp_map, div_eq_inv_mul]
  -- Apply Faulhaber's formula to the progression of step N.
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_add, hp_eval, hp_eval]
  push_cast
  rw [show ((x : ℚ) + u * N) / N = x / N + u by field_simp]
  have h_sum := TauCeti.factorial_mul_sum_range_add_mul_pow_eq_bernoulli_sub hN (e + 1) u x
  rw [Nat.factorial_succ (e + 1)] at h_sum
  push_cast at h_sum
  simp_rw [mul_comm (N : ℚ) (_ : ℕ)] at h_sum
  apply mul_left_cancel₀ (show ((e + 1).factorial : ℚ) ≠ 0 by positivity)
  linear_combination -(primorial (e + 2) : ℚ) * N * h_sum

/-- Power sums along an arithmetic progression, scaled by `P_{e+2} * (e + 2)`, where
`P_{e+2} = primorial (e + 2)`. For `a : ZMod N`, let
`β = TauCeti.primorialBernoulli N (e + 1) a = P_{e+2} N ^ (e + 1) B_{e+1}(a / N)`. Then for every
`u`, `P_{e+2} (e + 2) ∑_{i<u} (a + i N) ^ (e + 1) ≡ (e + 2) β u` modulo `u²`. -/
theorem sq_dvd_primorial_mul_sum_pow_sub (a : ZMod N) (u : ℕ) :
    (u : ℤ) ^ 2 ∣
      primorial (e + 2) * (e + 2) * ∑ i ∈ range u, ((a.val : ℤ) + i * N) ^ (e + 1) -
        (e + 2) * TauCeti.primorialBernoulli N (e + 1) a * u := by
  -- Let `p = P_{e+2} N ^ (e + 2) (B_{e+2}(X / N) - B_{e+2}(0))`, which has integer coefficients.
  -- Then `p'(a) = (e + 2) β`, and `eval_add_mul_eq_add_mul_sum_pow` expresses `p(a + u N) - p(a)`
  -- as `N P_{e+2} (e + 2)` times the power sum.
  have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne N)
  obtain ⟨p, hp_map⟩ := exists_map_eq_primorial_mul_bernoulli_sub_comp N e
  have h_sum := eval_add_mul_eq_add_mul_sum_pow N e hp_map a.val u
  have hp_deriv : p.derivative.eval (a.val : ℤ) =
      (e + 2) * TauCeti.primorialBernoulli N (e + 1) a := by
    apply Int.cast_injective (α := ℚ)
    rw [intCast_eval_eq_eval_map, ← derivative_map, hp_map, derivative_C_mul]
    push_cast [TauCeti.intCast_primorialBernoulli]
    simp [derivative_comp, derivative_bernoulli_add_one, div_eq_inv_mul]
    field
  obtain ⟨k, hk⟩ := p.exists_mul_sq_add_linear_part_eq_eval_add a.val (u * N)
  rw [hp_deriv] at hk
  refine ⟨k * N, mul_left_cancel₀ (Nat.cast_ne_zero.mpr (ne N) : (N : ℤ) ≠ 0) ?_⟩
  linear_combination -h_sum - hk

/-- The Stickelberger property of `X` for `N` and `e`: a divisibility for each prime, and a
congruence for the Stickelberger sums. -/
structure IsStickelbergerBound (X : ℕ) : Prop where
  /-- For every prime `l`, some `c ≡ 1 mod N` prime to `l` has
  `(c ^ e - 1) (c ^ (e + 1) - 1) ∣ X`. -/
  exists_modEq_one_coprime_dvd {l : ℕ} (hl : l.Prime) :
    ∃ c : ℕ, c ≡ 1 [MOD N] ∧ l.Coprime c ∧ (c ^ e - 1) * (c ^ (e + 1) - 1) ∣ X
  /-- Let `c ≡ 1 mod N`, and let `ψ` be a character mod `N` with values in a domain `O` of
  characteristic `0` and `ψ(-1) = -(-1) ^ e`. Then some `w` in `O`, the same for every `m`, has
  `(c ^ (e + 1) - 1) X ≡ 2 w ∑ ⌊c a / (N m)⌋ a ^ e ψ(a)` modulo `m` for all `m ≥ 1` prime to `c`,
  the sum over `0 ≤ a < N m`. -/
  exists_natCast_dvd_sub_mul_sum {c : ℕ} (hc : c ≡ 1 [MOD N]) (O : Type) [CommRing O] [IsDomain O]
    [CharZero O] (ψ : DirichletCharacter O N) (hψ : ψ (-1) = -(-1) ^ e) :
    ∃ w : O, ∀ (m : ℕ) [NeZero m], m.Coprime c →
      (m : O) ∣
        (c ^ (e + 1) - 1) * X - 2 * w * ∑ a ∈ range (N * m), ↑(c * a / (N * m)) * (a ^ e * ψ a)

/-- For `N, e ≥ 1` there is an integer `1 ≤ X ≤ 2^{(N+e+3)^6}` with the Stickelberger property
`New.OddPart.IsStickelbergerBound N e X`, namely a divisibility condition for each prime together
with a congruence for the Stickelberger sums. It delegates to
`TauCeti.exists_hasStickelbergerProperty`, which builds the witness from the Bernoulli group
determinant and the twisted Voronoi congruence.

This is a finite-level analogue of the interpolation property of Kubota–Leopoldt ℓ-adic L-functions
at negative integers; no ℓ-adic L-function appears, and the interpolation formula itself is not
asserted. -/
lemma exists_isStickelbergerBound (he : e ≠ 0) :
    ∃ X ≠ (0 : ℕ), X ≤ 2 ^ (N + e + 3) ^ 6 ∧ IsStickelbergerBound N e X := by
  obtain ⟨X, hX_pos, hX_le, hX⟩ := TauCeti.exists_hasStickelbergerProperty.{0} N he
  refine ⟨X, hX_pos.ne', hX_le, fun {l} hl ↦ ?_, fun {c} hc O _ _ _ ψ hψ ↦ ?_⟩
  · obtain ⟨c, hcN, hcl, hdvd⟩ := hX.exists_modEq_one_coprime_dvd hl
    exact ⟨c, hcN, hcl.symm, hdvd⟩
  · obtain ⟨w, hw⟩ := hX.exists_dvd_sub_mul_floor_sum hc ψ hψ
    refine ⟨w, fun m _ hm ↦ ?_⟩
    have hsum : ∑ a ∈ range (N * m), ψ a * (a : O) ^ e * (c * a / (N * m) : ℕ) =
        ∑ a ∈ range (N * m), (c * a / (N * m) : ℕ) * ((a : O) ^ e * ψ a) :=
      sum_congr rfl fun a _ ↦ by ring
    rw [← hsum]
    exact hw m hm

end New.OddPart
