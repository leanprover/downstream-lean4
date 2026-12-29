module

import TauCeti.RingTheory.Polynomial.Cyclotomic.Expand

import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Rat.Cast.OfScientific
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.NumberTheory.NumberField.Quadratic.MaximalRealSubfield
public import New.Reduction.Data.AdmissibleData
import Lib.General.NumberTheory.SUnitsAndClassNumber
import New.Reduction.Data.Magnitudes
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Tight frames in `𝔞₀`

A tight frame of length `h` is a finite family of vectors `y` of the lattice `𝔞₀`, counted with
multiplicities, such that `∑ y, (y† z) y = h z` for all `z`: a resolution of `h`.

* `New.Parameters.exists_isTightFrame_coprime`: a tight frame in `𝔞₀` of length `h ≤ (d q₁) ^ 6`
  prime to `q₁`, together with the unit-linear-form property.
* `New.Parameters.exists_isTightFrame_of_coprime`: this frame and the powers of `ζ` give tight
  frames of every length `m ≥ q₁ h + R (q₁ + h)` with multiplicities at least `R`.
* `New.Data.exists_isTightFrame`: a tight frame of length `p₀ p₁ = D.M` with large multiplicities,
  where `p₀` and `p₁` are the two primes `D.levelPrime 0` and `D.levelPrime 1` of the data.

The powers of `ζ` form a tight frame of length `q₁`. To construct a tight frame of coprime length
`h` without using a dual basis, we solve a quadratic congruence `n z² + z + 1 ≡ 0 (mod q₁)` where
`n = (d + 1) / 4 = β (1 - β)`, set `t = (1 - β) + n z`, and for each prime factor `ℓ ∣ q₁` with
`q₁ = ℓ r` and `r = ℓ^a M` (`ℓ ∤ M`), we form the family
`u(ℓ, j, k, i) = ζ^j (0^k a_ℓ^i + (t M / q₁) (a_ℓ^i - a_ℓ^k))` where `a_ℓ = ζ^r`.
Summing over `(ℓ, j, k, i)` gives a tight frame whose length `h` is bounded by `(d q₁) ^ 6` and
coprime to `q₁`.

Notions from other files:
* `P.E s` is the field `E = K(ζ)`, where `K = ℚ(√-d)` and `ζ = P.ζ s` is a primitive root of unity
  of order `q₁ = P.q₁ s = P.q₀ * towerDeg s`. `P.zetaInt s` is `ζ` as an element of `𝓞 E`.
* `P.Φ s` is the set of infinite places of `E`; `Φ τ` is the complex embedding of `E` chosen at `τ`.
* `finiteImage id y ∈ Ô E` says that `y` lies in the lattice `𝔞₀ = E ∩ α Ô`, where `α` is the idele
  of the Weil data and `Ô` is the ring of integral finite adeles.
* `P.periodFactor s` is a complex number; by `norm_iota_periodFactor` its absolute value at an
  embedding `ιₚ : ℂ →+* ℂ_[p]` is given by the idele `α`.
* `β = (1 + √-d) / 2` is `quadGen d` in `ℂ`, `QuadField.betaK d` in `𝓞 K` and `P.betaKInE s` in
  `𝓞 E`.
-/

@[expose] public section

open Polynomial Finset ComplexConjugate NumberField

open TauCeti.OneSidedBound (towerDeg)

namespace New

section Families

variable {E I J : Type} [Field E] [CMType E] [WeilData E] [Fintype I] [Fintype J]

/-- The disjoint union of a tight frame `w` with multiplicities `m` and frame bound `M` and a tight
frame `w'` with multiplicities `m'` and frame bound `M'` is a tight frame with frame bound `M + M'`.
This disjoint union is the family `Sum.elim w w'` with multiplicities `Sum.elim m m'`. -/
lemma IsTightFrame.sumElim {w : I → E} {w' : J → E} {m : I → ℕ} {m' : J → ℕ} {M M' : ℕ}
    (hw : IsTightFrame w m M) (hw' : IsTightFrame w' m' M') :
    IsTightFrame (Sum.elim w w') (Sum.elim m m') (M + M') := by
  refine ⟨Sum.forall.2 ⟨hw.finiteImage_mem, hw'.finiteImage_mem⟩, fun σ τ ↦ ?_⟩
  simp [Fintype.sum_sum_type, hw.sum_mul_conj, hw'.sum_mul_conj, ite_add_ite]

end Families

/-- Let `d` be a prime with `d ≡ 7 mod 8`. If a complex number `z` lies in `quadInt d`, the ring of
integers of `K = ℚ(√-d)` as a subring of `ℂ`, and is real, then `z` is a rational integer. -/
lemma exists_eq_intCast_of_mem_quadInt_of_conj_eq {d : ℕ} [PrimeSevenModEight d] {z : ℂ}
    (hz : z ∈ quadInt d) (h_real : conj z = z) : ∃ n : ℤ, z = n := by
  obtain ⟨a, rfl⟩ : ∃ a : 𝓞 (QuadField d), ((a : QuadField d) : ℂ) = z := RingHom.mem_range.1 hz
  obtain ⟨n, hn⟩ :=
    (RingOfIntegers.mem_range_algebraMap_iff_star_eq_of_isTotallyComplex
      (algebraMap (QuadField d) ℂ) a).2 h_real
  exact ⟨n, by simp [← hn]⟩

namespace Parameters

variable {P : Parameters} {s : ℕ}

open scoped Classical in
/-- An element `y` of `E` lies in the lattice `𝔞₀`, that is `finiteImage id y ∈ Ô E`, if and only if
`relDifferentGen * y` is integral at the finite places dividing `betaKInE = (1 + √-d) / 2` and `y`
is integral at the other finite places. Here `relDifferentGen` generates the different of `E/K`. -/
lemma finiteImage_mem_iff {y : P.E s} :
    finiteImage id y ∈ Ô (P.E s) ↔
      ∀ w : FinPlace (P.E s), w.valuation (P.E s)
        ((if P.betaKInE s ∈ w.asIdeal then (P.relDifferentGen s : P.E s) else 1) * y) ≤ 1 := by
  refine mem_Ô.trans (forall_congr' fun w ↦ ?_)
  by_cases hw : P.betaKInE s ∈ w.asIdeal <;> simp [finiteImage, WeilData.α, α, hw]

/-- `Φ τ (betaKInE s) = quadGen P.d` for every infinite place `τ` of `E`. -/
private lemma phi_betaKInE (τ : P.Φ s) : Φ τ (P.betaKInE s : P.E s) = quadGen P.d := by
  rw [show (P.betaKInE s : P.E s) = algebraMap P.K (P.E s) (QuadField.betaK P.d) from rfl,
    P.phi_algebraMap s τ]
  rfl

/-- Let `N = l * r` and `r = l ^ a * M` with `l` prime not dividing `M`, and let `ζ` be a root of
the cyclotomic polynomial `Φ_N`. Then `N` divides `Φ_N'(ζ) * (ζ ^ r - 1) * M`, by expanding
`Φ_M(X ^ l) = Φ_{M l}(X) * Φ_M(X)` by `l ^ a` and differentiating at `ζ`. -/
private lemma natCast_dvd_eval_derivative_cyclotomic_mul {R : Type*} [CommRing R]
    {N l r a M : ℕ} {ζ : R} (hl_prime : l.Prime) (hl_ndvd_M : ¬ l ∣ M) (hN_eq : N = l * r)
    (hr_eq : r = l ^ a * M) (h_root : (cyclotomic N R).eval ζ = 0) :
    (N : R) ∣ (cyclotomic N R).derivative.eval ζ * (ζ ^ r - 1) * M := by
  have hN_fac : M * l * l ^ a = N := by rw [hN_eq, hr_eq]; ring
  have h_exp_eq : expand R (l ^ a * l) (cyclotomic M R) =
      cyclotomic N R * expand R (l ^ a) (cyclotomic M R) := by
    have h_step :=
      congrArg (expand R (l ^ a)) (cyclotomic_expand_eq_cyclotomic_mul hl_prime hl_ndvd_M R)
    have h_primes : (l ^ a).primeFactors ⊆ (M * l).primeFactors := by
      intro q hq
      have hq_prime := Nat.prime_of_mem_primeFactors hq
      exact hq_prime.mem_primeFactors
        ((hq_prime.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq)).trans (dvd_mul_left l M))
        (mul_ne_zero (fun hM ↦ hl_ndvd_M (hM ▸ dvd_zero l)) hl_prime.ne_zero)
    rw [expand_mul, h_step, map_mul,
      TauCeti.cyclotomic_expand_eq_cyclotomic_of_primeFactors_subset R
        (pow_ne_zero _ hl_prime.ne_zero) h_primes, hN_fac]
  have h_deriv_exp :
      (N : R) * ((cyclotomic M R).derivative.eval (ζ ^ (l ^ a * l)) * ζ ^ (l ^ a * l - 1)) =
        (M : R) * ((cyclotomic N R).derivative.eval ζ *
          (expand R (l ^ a) (cyclotomic M R)).eval ζ) := by
    have h_eq := congrArg (fun f : R[X] ↦ f.derivative.eval ζ) h_exp_eq
    simp only [derivative_expand, derivative_mul, eval_mul, eval_add, eval_natCast, eval_pow,
      eval_X, expand_eval, h_root, zero_mul, add_zero] at h_eq
    have h_mul := congrArg (fun x : R ↦ (M : R) * x) h_eq
    have hN_cast : (M : R) * ((l ^ a * l : ℕ) : R) = (N : R) := by
      rw [← Nat.cast_mul]
      exact congrArg (fun m : ℕ ↦ (m : R)) (by rw [hN_eq, hr_eq]; ring)
    calc (N : R) * ((cyclotomic M R).derivative.eval (ζ ^ (l ^ a * l)) * ζ ^ (l ^ a * l - 1))
        = (M : R) * ((cyclotomic M R).derivative.eval (ζ ^ (l ^ a * l)) *
            (((l ^ a * l : ℕ) : R) * ζ ^ (l ^ a * l - 1))) := by
          rw [← hN_cast]; ring
      _ = (M : R) * ((cyclotomic N R).derivative.eval ζ *
            (expand R (l ^ a) (cyclotomic M R)).eval ζ) := by simpa [expand_eval] using h_mul
  have h_dvd_exp : (expand R (l ^ a) (cyclotomic M R)).eval ζ ∣ ζ ^ r - 1 := by
    simpa [expand_eval, ← pow_mul, ← hr_eq] using
      (Polynomial.eval_dvd (cyclotomic.dvd_X_pow_sub_one M R) (x := ζ ^ l ^ a))
  have h1 : (N : R) ∣ (M : R) * ((cyclotomic N R).derivative.eval ζ *
      (expand R (l ^ a) (cyclotomic M R)).eval ζ) :=
    ⟨_, h_deriv_exp.symm⟩
  have h2 : (N : R) ∣ (M : R) * ((cyclotomic N R).derivative.eval ζ * (ζ ^ r - 1)) :=
    h1.trans (mul_dvd_mul_left (M : R) (mul_dvd_mul_left _ h_dvd_exp))
  simpa [mul_assoc, mul_left_comm, mul_comm] using h2

/-- Let `ζ` be a primitive `N`-th root of unity in a domain `R`, and let `ℓ`
be a prime factor of `N = ℓ * r`. Writing `r = ℓ ^ a * M` with `ℓ ∤ M`, we have `M ≤ N`, the prime
factors of `N` dividing `M` are precisely those different from `ℓ`, and there exists `V ∈ R` with
`V ∣ M` and `Φ_N'(ζ) * (ζ ^ r - 1) * M = N * V`. -/
lemma exists_cyclotomic_different_factor {R : Type*} [CommRing R] [IsDomain R]
    {N : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ N) (ℓ : N.primeFactors) :
    ∃ r M : ℕ, M ≤ N ∧ N = ℓ.val * r ∧ (∀ p ∈ N.primeFactors, p ∣ M ↔ p ≠ ℓ.val) ∧
      ∃ V : R, V ∣ (M : R) ∧
        (cyclotomic N R).derivative.eval ζ * (ζ ^ r - 1) * M = N * V := by
  rcases ℓ with ⟨l, hl⟩
  obtain ⟨hl_prime, ⟨r, hN_eq⟩, hN_ne⟩ := Nat.mem_primeFactors.1 hl
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN_ne
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ hN_ne (by simp [hN_eq, hr0])
  have hr_lt : r < N := by
    rw [hN_eq]
    exact lt_mul_of_one_lt_left hr_pos hl_prime.one_lt
  obtain ⟨q, hq⟩ : (X ^ r - 1) * cyclotomic N R ∣ X ^ N - 1 :=
    X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd R
      (Nat.mem_properDivisors.2 ⟨⟨l, by rw [hN_eq, mul_comm]⟩, hr_lt⟩)
  obtain ⟨a, M, hl_ndvd_M, hr_eq⟩ := r.exists_eq_pow_mul_and_not_dvd hr_pos.ne' l hl_prime.ne_one
  have hM_le : M ≤ N := by
    calc M ≤ l ^ a * M := Nat.le_mul_of_pos_left M (pow_pos hl_prime.pos a)
      _ = r := hr_eq.symm
      _ ≤ N := hr_lt.le
  have hM_primes : ∀ p ∈ N.primeFactors, p ∣ M ↔ p ≠ l := by
    grind [Nat.Prime.dvd_mul, Nat.prime_eq_prime_of_dvd_pow, Nat.prime_dvd_prime_iff_eq]
  -- Differentiate `X ^ N - 1 = (X ^ r - 1) * Φ_N(X) * q(X)` at `ζ` and multiply by `ζ`.
  have h_root : (cyclotomic N R).eval ζ = 0 := hζ.isRoot_cyclotomic hN_pos
  have h_deriv_N :
      (N : R) = (ζ ^ r - 1) * (cyclotomic N R).derivative.eval ζ * (q.eval ζ * ζ) := by
    have hz : ((X ^ r - 1) * cyclotomic N R).eval ζ = 0 := by simp [h_root]
    simpa [derivative_mul, h_root, mul_assoc] using
      natCast_eq_eval_derivative_mul hN_ne hζ.pow_eq_one hz hq
  -- `N` divides `Φ_N'(ζ) * (ζ ^ r - 1) * M`, by expanding `Φ_M` at `ζ ^ l ^ a`.
  obtain ⟨V, hV_eq⟩ :=
    natCast_dvd_eval_derivative_cyclotomic_mul hl_prime hl_ndvd_M hN_eq hr_eq h_root
  -- The characteristic cannot divide the order of a root of unity in a domain.
  have : NeZero N := ⟨hN_ne⟩
  have hN_cast : (N : R) ≠ 0 := hζ.neZero'.out
  have hV_dvd_M : V ∣ (M : R) :=
    ⟨q.eval ζ * ζ, mul_left_cancel₀ hN_cast
      (by linear_combination (q.eval ζ * ζ) * hV_eq + (M : R) * h_deriv_N)⟩
  exact ⟨r, M, hM_le, hN_eq, hM_primes, V, hV_dvd_M, hV_eq⟩

/-- Since `n = (d + 1) / 4` is nilpotent modulo `q₁`, the quadratic polynomial `n y² + y + 1` has
a root `z < q₁` modulo `q₁`. -/
private lemma exists_quad_congr_mod_q₁ :
    ∃ z < P.q₁ s, ∃ e : ℕ, ((P.d + 1) / 4) * z ^ 2 + z + 1 = P.q₁ s * e := by
  set N : ℕ := P.q₁ s
  set n : ℕ := (P.d + 1) / 4
  have hn : IsNilpotent (n : ZMod N) :=
    ⟨N, by rw [← Nat.cast_pow, (ZMod.natCast_eq_zero_iff _ N).2 (P.q₁_dvd_pow_q₁ s)]⟩
  -- The map `y ↦ n * y ^ 2 + y` on `ZMod N` is injective because `1 + n * (a + b)` is a unit.
  have h_inj : Function.Injective fun y : ZMod N ↦ (n : ZMod N) * y ^ 2 + y := by
    intro a b hab
    have h_unit : IsUnit ((n : ZMod N) * (a + b) + 1) :=
      ((Commute.all _ _).isNilpotent_mul_right hn).isUnit_add_one
    have h_fac : ((n : ZMod N) * (a + b) + 1) * (a - b) = 0 := by linear_combination hab
    exact sub_eq_zero.1 (h_unit.mul_left_cancel (by simpa using h_fac))
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective h_inj (-1 : ZMod N)
  have h_dvd : N ∣ n * y.val ^ 2 + y.val + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    linear_combination hy
  obtain ⟨e, he⟩ := h_dvd
  exact ⟨y.val, y.val_lt, e, he⟩

/-- Inner sum identity for the cyclotomic-orbit tight frame: for `α, β', W : ℂ` with
`∑ i : Fin l, α ^ i = 0` and `∑ i : Fin l, β' ^ i = 0` (`0 < l`), summing
`(0 ^ k * α ^ i + W * (α ^ i - α ^ k)) * (0 ^ k * β' ^ i + conj W * (β' ^ i - β' ^ k))`
over `k, i : Fin l` yields `(1 + W + conj W + 2 * l * (W * conj W)) * ∑ i : Fin l, (α * β') ^ i`. -/
private lemma sum_inner_frame {l : ℕ} (hl : 0 < l) {α β' W : ℂ}
    (hα : ∑ i : Fin l, α ^ i.val = 0) (hβ' : ∑ i : Fin l, β' ^ i.val = 0) :
    ∑ k : Fin l, ∑ i : Fin l,
      ((0 : ℂ) ^ k.val * α ^ i.val + W * (α ^ i.val - α ^ k.val)) *
        ((0 : ℂ) ^ k.val * β' ^ i.val + conj W * (β' ^ i.val - β' ^ k.val)) =
      (1 + W + conj W + 2 * (l : ℂ) * (W * conj W)) * ∑ i : Fin l, (α * β') ^ i.val := by
  have h_zeroPow (g : Fin l → ℂ) : ∑ k : Fin l, (0 : ℂ) ^ k.val * g k = g ⟨0, hl⟩ := by
    rw [Finset.sum_eq_single ⟨0, hl⟩]
    · simp
    · intro k _ hk; simp [zero_pow (fun h ↦ hk (Fin.ext h))]
    · simp
  -- Expand each summand into a `0 ^ k` term and a `W * conj W` term.
  have h_expand (k i : Fin l) :
      ((0 : ℂ) ^ k.val * α ^ i.val + W * (α ^ i.val - α ^ k.val)) *
        ((0 : ℂ) ^ k.val * β' ^ i.val + conj W * (β' ^ i.val - β' ^ k.val)) =
      (0 : ℂ) ^ k.val * ((0 : ℂ) ^ k.val * (α * β') ^ i.val +
        conj W * ((α * β') ^ i.val - α ^ i.val * β' ^ k.val) +
        W * ((α * β') ^ i.val - α ^ k.val * β' ^ i.val)) +
      W * conj W * ((α * β') ^ i.1 - α ^ i.1 * β' ^ k.1 - α ^ k.1 * β' ^ i.1 + (α * β') ^ k.1) := by
    rw [mul_pow, mul_pow]; ring
  simp_rw [h_expand, Finset.sum_add_distrib, ← Finset.mul_sum, h_zeroPow]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    pow_zero, one_mul, mul_one, hα, hβ', mul_zero, zero_mul, sub_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  simp_rw [Finset.sum_sub_distrib, hα, hβ', sub_zero]
  ring

/-- `periodFactor * conj (Φ τ y)` has absolute value 1 at the embedding `ιₚ : ℂ →+* ℂ_[p]` (the
instance `PadicPlace p`) for all `τ` in the CM type. These numbers are the coefficients of the
linear form `z ↦ periodFactor * ∑ τ, conj (Φ τ y) * Φ τ z`. -/
def HasUnitLinearForm (P : Parameters) (s p : ℕ) [Fact p.Prime] [PadicPlace p] (y : P.E s) :
    Prop :=
  ∀ τ : InfinitePlace (P.E s), ‖(ιₚ (P.periodFactor s * conj (Φ τ y)) : ℂ_[p])‖ = 1

/-- Combines the norm identity `P.betaKInE s * (1 - P.betaKInE s) = n` (where `n = (P.d + 1) / 4`)
with `n * z ^ 2 + z + 1 = P.q₁ s * e` to show that shifting `P.betaKInE s` by `n * z` produces an
algebraic integer whose norm is divisible by `P.q₁ s`. -/
private lemma shifted_beta_norm {z e : ℕ} (he : (P.d + 1) / 4 * z ^ 2 + z + 1 = P.q₁ s * e) :
    let n : 𝓞 (P.E s) := ↑((P.d + 1) / 4)
    (P.betaKInE s + n * z) * (1 - P.betaKInE s + n * z) = (P.q₁ s : 𝓞 (P.E s)) * (n * e) := by
  set N := P.q₁ s
  set n := (P.d + 1) / 4
  have h : (n : 𝓞 (P.E s)) * z ^ 2 + z + 1 = (N : 𝓞 (P.E s)) * e := by exact_mod_cast he
  dsimp only
  linear_combination P.betaKInE_mul_one_sub s + (n : 𝓞 (P.E s)) * h

/-- Let `n = (d + 1) / 4` and `n z² + z + 1 = q₁ e`, and let `t = 1 - β + n z`, where
`β = betaKInE`. Then `q₁` divides `β ^ q₁ t`: indeed `(β + n z) t = n q₁ e` and `q₁ ∣ n ^ q₁`. -/
private lemma q₁_dvd_betaKInE_pow_mul {z e : ℕ}
    (he_eq : (P.d + 1) / 4 * z ^ 2 + z + 1 = P.q₁ s * e) :
    (P.q₁ s : 𝓞 (P.E s)) ∣ P.betaKInE s ^ P.q₁ s *
      (1 - P.betaKInE s + (((P.d + 1) / 4 : ℕ) : 𝓞 (P.E s)) * (z : 𝓞 (P.E s))) := by
  set N : ℕ := P.q₁ s
  set n : ℕ := (P.d + 1) / 4
  set t : 𝓞 (P.E s) := 1 - P.betaKInE s + (n : 𝓞 (P.E s)) * (z : 𝓞 (P.E s))
  let a : 𝓞 (P.E s) := n * -(z : 𝓞 (P.E s))
  have h_prod : (N : 𝓞 (P.E s)) ∣ (P.betaKInE s - a) * t := by
    exact ⟨n * e, by simpa only [a, mul_neg, sub_neg_eq_add] using shifted_beta_norm he_eq⟩
  have h_pow : (N : 𝓞 (P.E s)) ∣ a ^ N * t := by
    dsimp only [a]
    rw [mul_pow, ← Nat.cast_pow, mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast (P.q₁_dvd_pow_q₁ s)) _
  rw [← dvd_sub_left h_pow, ← sub_mul]
  exact h_prod.trans (mul_dvd_mul_right (sub_dvd_pow_sub_pow (P.betaKInE s) a N) t)

/-- The frame vector coordinate `ζ ^ j * (0 ^ k * a ^ i + (t * M / q₁) * (a ^ i - a ^ k))` in
`P.E s`. -/
private noncomputable abbrev zetaMixElem (a t : 𝓞 (P.E s)) (M j k i : ℕ) : P.E s :=
  (P.zetaInt s : P.E s) ^ j *
    ((0 : P.E s) ^ k * (a : P.E s) ^ i +
      ((t : P.E s) * (M : P.E s) / (P.q₁ s : P.E s)) * ((a : P.E s) ^ i - (a : P.E s) ^ k))

/-- At any finite place `v` of `P.E s`, if `q₁` divides `y * t * (M * (a - 1))` in `𝓞 (P.E s)`,
then `y * zetaMixElem a t M j k i` is integral at `v`. -/
private lemma valuation_mul_zetaMixElem_le_one {a t y : 𝓞 (P.E s)} {M : ℕ}
    (hdvd : (P.q₁ s : 𝓞 (P.E s)) ∣ y * t * (M * (a - 1))) (j k i : ℕ)
    (v : FinPlace (P.E s)) :
    v.valuation (P.E s) ((y : P.E s) * zetaMixElem a t M j k i) ≤ 1 := by
  have h_diff : a - 1 ∣ a ^ i - a ^ k := by
    simpa using dvd_sub (sub_one_dvd_pow_sub_one a i) (sub_one_dvd_pow_sub_one a k)
  obtain ⟨q, hq⟩ := hdvd.trans (mul_dvd_mul_left _ (mul_dvd_mul_left _ h_diff))
  have h_cast : (y : P.E s) * t * (M * ((a : P.E s) ^ i - (a : P.E s) ^ k)) =
      (P.q₁ s : P.E s) * q := by exact_mod_cast hq
  have h_term : (y : P.E s) * (t * (M : P.E s) / P.q₁ s *
      ((a : P.E s) ^ i - (a : P.E s) ^ k)) = q := by
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_eq_iff (Nat.cast_ne_zero.2 (NeZero.ne _))]
    simpa only [mul_assoc, mul_comm (q : P.E s)] using h_cast
  rw [zetaMixElem, mul_left_comm, mul_add, h_term]
  exact v.valuation_le_one (K := P.E s) (P.zetaInt s ^ j * (y * (0 ^ k * a ^ i) + q))

/-- Let `a, t, V ∈ 𝓞 E` and `M ∈ ℕ` satisfy `P'(ζ) (a - 1) M = q₁ V`, where
`P'(ζ) = relDifferentGen`, and let `q₁` divide `β ^ q₁ t`, where `β = betaKInE`. Then the vector
`ζ ^ j (0 ^ k a ^ i + (t M / q₁) (a ^ i - a ^ k))` lies in the lattice `𝔞₀ = E ∩ α Ô`. -/
private lemma finiteImage_zetaInt_pow_mul_mem {a t V : 𝓞 (P.E s)} {M : ℕ}
    (hV : P.relDifferentGen s * (a - 1) * M = P.q₁ s * V)
    (ht : (P.q₁ s : 𝓞 (P.E s)) ∣ P.betaKInE s ^ P.q₁ s * t) (j k i : ℕ) :
    finiteImage id (zetaMixElem a t M j k i) ∈ Ô (P.E s) := by
  refine finiteImage_mem_iff.2 fun v ↦ ?_
  by_cases hv : P.betaKInE s ∈ v.asIdeal
  · rw [ite_eq_left hv]
    refine valuation_mul_zetaMixElem_le_one ⟨t * V, ?_⟩ j k i v
    linear_combination t * hV
  · rw [ite_eq_right hv, one_mul]
    have h_unit : v.valuation (P.E s) (P.betaKInE s : P.E s) = 1 :=
      v.valuation_eq_one_iff_notMem.2 hv
    have h_le := valuation_mul_zetaMixElem_le_one (dvd_mul_of_dvd_left ht (M * (a - 1))) j k i v
    simpa only [map_mul, map_pow, h_unit, one_pow, one_mul] using h_le

/-- Orthogonality of the powers of `ζ`, split along a factorization `q₁ = ℓ r`: for
`γ = Φ σ ζ * conj (Φ τ ζ)`, the product `(∑ j < r, γ ^ j) (∑ i < ℓ, (γ ^ r) ^ i)` is `q₁` if
`σ = τ` and `0` otherwise. -/
private lemma sum_pow_mul_sum_pow_eq_ite {ℓ r : ℕ} (hr : P.q₁ s = ℓ * r) (σ τ : P.Φ s) :
    (∑ j : Fin r, (Φ σ (P.zetaInt s : P.E s) * conj (Φ τ (P.zetaInt s : P.E s))) ^ j.val) *
      (∑ i : Fin ℓ,
        ((Φ σ (P.zetaInt s : P.E s) * conj (Φ τ (P.zetaInt s : P.E s))) ^ r) ^ i.val) =
      if σ = τ then (P.q₁ s : ℂ) else 0 := by
  set N : ℕ := P.q₁ s
  set γ : ℂ := Φ σ (P.zetaInt s : P.E s) * conj (Φ τ (P.zetaInt s : P.E s))
  have h_zeta_frame :
      ∑ m : Fin N, Φ σ ((P.zetaInt s : P.E s) ^ m.val) *
        conj (Φ τ ((P.zetaInt s : P.E s) ^ m.val)) = if σ = τ then (N : ℂ) else 0 := by
    have h1 := (P.isTightFrame_zeta_pow s 1).sum_mul_conj σ τ
    have hN_C : ((P.q₀ : ℂ) * (towerDeg s : ℂ)) = (N : ℂ) := by exact_mod_cast rfl
    simpa [hN_C] using h1
  have hN_comm : N = r * ℓ := hr.trans (mul_comm _ _)
  calc
    _ = ∑ m : Fin N, γ ^ m.val := by
      simp_rw [Fin.sum_univ_eq_sum_range]
      rw [← TauCeti.geom_sum_range_mul, ← hN_comm]
    _ = _ := by simpa [γ, mul_pow, map_pow] using h_zeta_frame

/-- Let `n = (d + 1) / 4` and `n z² + z + 1 = q₁ e`, and let `W = (1 - ω + n z) M / q₁`, where
`ω = quadGen d`. Then
`(1 + W + conj W + 2 ℓ W (conj W)) q₁ = q₁ + M (1 + 2 n (z + ℓ M e))`,
because `1 - ω + n z` has trace `1 + 2 n z` and norm `n q₁ e`. -/
private lemma one_add_add_conj_mul_q₁_eq {z e M ℓ : ℕ}
    (he_eq : (P.d + 1) / 4 * z ^ 2 + z + 1 = P.q₁ s * e) {W : ℂ}
    (hW : W = (1 - quadGen P.d + (((P.d + 1) / 4 : ℕ) : ℂ) * (z : ℂ)) * (M : ℂ) / (P.q₁ s : ℂ)) :
    (1 + W + conj W + 2 * (ℓ : ℂ) * (W * conj W)) * (P.q₁ s : ℂ) =
      ((P.q₁ s + M * (1 + 2 * ((P.d + 1) / 4) * (z + ℓ * (M * e))) : ℕ) : ℂ) := by
  set N : ℕ := P.q₁ s
  set n : ℕ := (P.d + 1) / 4
  have h_t_add : (1 - quadGen P.d + (n : ℂ) * (z : ℂ)) +
      conj (1 - quadGen P.d + (n : ℂ) * (z : ℂ)) = 1 + 2 * (n : ℂ) * (z : ℂ) := by
    simp only [map_add, map_sub, map_one, map_mul, map_natCast, conj_quadGen]
    ring
  have h_t_mul : (1 - quadGen P.d + (n : ℂ) * (z : ℂ)) *
      conj (1 - quadGen P.d + (n : ℂ) * (z : ℂ)) = (n : ℂ) * ((N : ℂ) * (e : ℂ)) := by
    have h := congrArg (fun x : 𝓞 (P.E s) ↦ Φ (1 : P.Φ s) (x : P.E s)) (shifted_beta_norm he_eq)
    rw [mul_left_comm (n : ℂ), mul_comm _ (conj _)]
    simpa only [map_add, map_mul, map_sub, map_one, map_natCast, phi_betaKInE, conj_quadGen,
      sub_sub_cancel] using h
  have hN_C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hW_conj : conj W =
      conj (1 - quadGen P.d + (n : ℂ) * (z : ℂ)) * (M : ℂ) / (N : ℂ) := by simp [hW]
  rw [hW_conj, hW]
  field_simp [hN_C]
  push_cast
  linear_combination (M : ℂ) * (N : ℂ) * h_t_add + 2 * (ℓ : ℂ) * (M : ℂ) ^ 2 * h_t_mul

/-- The contribution of a prime factor `ℓ` of `q₁` to the Gram matrix of the frame. Let `q₁ = ℓ r`
with `ℓ` prime, let `a = ζ ^ r` and `t = 1 - β + n z`, where `n = (d + 1) / 4` and
`n z² + z + 1 = q₁ e`, and let `v (j, k, i) = ζ ^ j (0 ^ k a ^ i + (t M / q₁) (a ^ i - a ^ k))` on
`Fin r × Fin ℓ × Fin ℓ`. Then `∑ x, Φ σ (v x) * conj (Φ τ (v x))` is
`q₁ + M (1 + 2 n (z + ℓ M e))` if `σ = τ` and `0` otherwise. -/
private lemma sum_phi_mul_conj_phi_eq_ite {ℓ r M z e : ℕ} (hℓ : ℓ.Prime) (hr : P.q₁ s = ℓ * r)
    (he_eq : (P.d + 1) / 4 * z ^ 2 + z + 1 = P.q₁ s * e) {a t : 𝓞 (P.E s)}
    (ha : a = P.zetaInt s ^ r)
    (ht : t = 1 - P.betaKInE s + (((P.d + 1) / 4 : ℕ) : 𝓞 (P.E s)) * (z : 𝓞 (P.E s)))
    {v : Fin r × Fin ℓ × Fin ℓ → P.E s}
    (hv : ∀ j k i, v (j, k, i) = (P.zetaInt s : P.E s) ^ j.val *
      ((0 : P.E s) ^ k.val * (a : P.E s) ^ i.val +
        ((t : P.E s) * (M : P.E s) / (P.q₁ s : P.E s)) *
          ((a : P.E s) ^ i.val - (a : P.E s) ^ k.val)))
    (σ τ : P.Φ s) :
    ∑ x, Φ σ (v x) * conj (Φ τ (v x)) =
      if σ = τ then ((P.q₁ s + M * (1 + 2 * ((P.d + 1) / 4) * (z + ℓ * (M * e))) : ℕ) : ℂ)
      else 0 := by
  set N : ℕ := P.q₁ s
  set n : ℕ := (P.d + 1) / 4
  have hN_pos : 0 < N := NeZero.pos N
  have h_phi_t (ρ : P.Φ s) : Φ ρ (t : P.E s) = 1 - quadGen P.d + (n : ℂ) * (z : ℂ) := by
    simp [ht, phi_betaKInE]
  have hN_comm : N = r * ℓ := hr.trans (mul_comm _ _)
  have h_prim_a : IsPrimitiveRoot (a : P.E s) ℓ := by
    rw [ha]
    exact isPrimitiveRoot_zeta.pow hN_pos hN_comm
  have h_sum (f : P.E s →+* ℂ) : ∑ i : Fin ℓ, f a ^ i.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range]
    exact (h_prim_a.map_of_injective f.injective).geom_sum_eq_zero hℓ.one_lt
  let α : ℂ := Φ σ (a : P.E s)
  let β' : ℂ := conj (Φ τ (a : P.E s))
  let γ : ℂ := Φ σ (P.zetaInt s : P.E s) * conj (Φ τ (P.zetaInt s : P.E s))
  have h_prod_sum :
      (∑ j : Fin r, γ ^ j.val) * (∑ i : Fin ℓ, (γ ^ r) ^ i.val) =
        if σ = τ then (N : ℂ) else 0 :=
    sum_pow_mul_sum_pow_eq_ite hr σ τ
  set W : ℂ := (1 - quadGen P.d + (n : ℂ) * (z : ℂ)) * (M : ℂ) / (N : ℂ) with hW
  have h_αβ : α * β' = γ ^ r := by simp [α, β', γ, ha, mul_pow, map_pow]
  have h_inner :
      ∑ k : Fin ℓ, ∑ i : Fin ℓ,
        ((0 : ℂ) ^ k.val * α ^ i.val + W * (α ^ i.val - α ^ k.val)) *
          ((0 : ℂ) ^ k.val * β' ^ i.val + conj W * (β' ^ i.val - β' ^ k.val)) =
        (1 + W + conj W + 2 * (ℓ : ℂ) * (W * conj W)) * ∑ i : Fin ℓ, (γ ^ r) ^ i.val := by
    have h_sum_ασ : ∑ i : Fin ℓ, α ^ i.val = 0 := h_sum (Φ σ)
    have h_sum_ατ : ∑ i : Fin ℓ, β' ^ i.val = 0 := h_sum ((starRingEnd ℂ).comp (Φ τ))
    simpa [h_αβ] using sum_inner_frame hℓ.pos h_sum_ασ h_sum_ατ
  have h_factor_val :
      (1 + W + conj W + 2 * (ℓ : ℂ) * (W * conj W)) * (N : ℂ) =
        ((N + M * (1 + 2 * n * (z + ℓ * (M * e))) : ℕ) : ℂ) :=
    one_add_add_conj_mul_q₁_eq he_eq hW
  have h_u_apply (j : Fin r) (k i : Fin ℓ) :
      Φ σ (v (j, k, i)) * conj (Φ τ (v (j, k, i))) =
        γ ^ j.val *
          (((0 : ℂ) ^ k.val * α ^ i.val + W * (α ^ i.val - α ^ k.val)) *
            ((0 : ℂ) ^ k.val * β' ^ i.val + conj W * (β' ^ i.val - β' ^ k.val))) := by
    simp only [hv, map_mul, map_add, map_sub, map_div₀, map_pow, map_zero, map_natCast,
      h_phi_t, W, α, β', γ, mul_pow]
    ring
  calc ∑ x, Φ σ (v x) * conj (Φ τ (v x))
      = ∑ j : Fin r, ∑ k : Fin ℓ, ∑ i : Fin ℓ,
          Φ σ (v (j, k, i)) * conj (Φ τ (v (j, k, i))) := by
        simp [Fintype.sum_prod_type]
    _ = (∑ j : Fin r, γ ^ j.val) *
          ((1 + W + conj W + 2 * (ℓ : ℂ) * (W * conj W)) * ∑ i : Fin ℓ, (γ ^ r) ^ i.val) := by
        simp_rw [h_u_apply, ← Finset.mul_sum, h_inner, ← Finset.sum_mul]
    _ = (1 + W + conj W + 2 * (ℓ : ℂ) * (W * conj W)) *
          ((∑ j : Fin r, γ ^ j.val) * (∑ i : Fin ℓ, (γ ^ r) ^ i.val)) := by ring
    _ = if σ = τ then ((N + M * (1 + 2 * n * (z + ℓ * (M * e))) : ℕ) : ℂ) else 0 := by
        rw [h_prod_sum]
        split_ifs
        · exact h_factor_val
        · ring

/-- Let `N ≠ 0` be a number whose prime factors all divide `n`, and for each prime factor `ℓ` of `N`
let `M ℓ` be divisible by exactly the prime factors of `N` other than `ℓ`. Then
`∑ ℓ, (N + M ℓ (1 + 2 n (z + ℓ M ℓ e)))` is prime to `N`: modulo a prime factor `p` of `N`, it is
congruent to `M p`. -/
private lemma coprime_sum_add_mul {N n : ℕ} (hN_ne : N ≠ 0)
    (hN_n : ∀ p, p.Prime → p ∣ N → p ∣ n) {M : N.primeFactors → ℕ}
    (hM_primes : ∀ ℓ, ∀ p ∈ N.primeFactors, p ∣ M ℓ ↔ p ≠ ℓ.val) (z e : ℕ) :
    (∑ ℓ : N.primeFactors, (N + M ℓ * (1 + 2 * n * (z + ℓ.val * (M ℓ * e))))).Coprime N := by
  set c : ℕ := ∑ ℓ : N.primeFactors, (N + M ℓ * (1 + 2 * n * (z + ℓ.val * (M ℓ * e))))
  refine Nat.coprime_of_dvd fun p hp hpc hpN ↦ ?_
  have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpN, hN_ne⟩
  have hN0 : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).2 hpN
  have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).2 (hN_n p hp hpN)
  have h_zero : (c : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c p).2 hpc
  have h_eval : (c : ZMod p) = (M ⟨p, hp_mem⟩ : ZMod p) := calc
    _ = ∑ ℓ : N.primeFactors, (M ℓ : ZMod p) := by
      simp [c, Nat.cast_sum, hN0, hn0]
    _ = _ := by
      refine Finset.sum_eq_single_of_mem (⟨p, hp_mem⟩ : N.primeFactors) (Finset.mem_univ _) ?_
      intro ℓ _ hℓ_ne
      exact (ZMod.natCast_eq_zero_iff (M ℓ) p).2
        ((hM_primes ℓ p hp_mem).2 fun h ↦ hℓ_ne (Subtype.ext h.symm))
  have hp_M : p ∣ M ⟨p, hp_mem⟩ := (ZMod.natCast_eq_zero_iff _ p).1 (h_eval.symm.trans h_zero)
  exact (hM_primes ⟨p, hp_mem⟩ p hp_mem).1 hp_M rfl

/-- Let `n = (d + 1) / 4`. If `M ≤ N`, `ℓ ≤ N²`, `z < N` and `N e ≤ n z² + z + 1`, then
`N + M (1 + 2 n (z + ℓ M e)) ≤ d ^ 6 N ^ 5`. -/
private lemma add_mul_le_pow_six_mul_pow_five {N M ℓ z e : ℕ} (hM : M ≤ N)
    (hℓ_le : ℓ ≤ N ^ 2) (hz_lt : z < N) (he_le : N * e ≤ (P.d + 1) / 4 * z ^ 2 + z + 1) :
    N + M * (1 + 2 * ((P.d + 1) / 4) * (z + ℓ * (M * e))) ≤ P.d ^ 6 * N ^ 5 := by
  have hN_pos : 0 < N := (Nat.zero_le z).trans_lt hz_lt
  set n : ℕ := (P.d + 1) / 4
  have hd_ge : 7 ≤ P.d := by
    have hmod : P.d % 8 = 7 := PrimeSevenModEight.mod_eight
    omega
  have hn_le : n ≤ P.d := by omega
  have hz_le : z ≤ N := hz_lt.le
  have h_inner1 : M * e ≤ (P.d + 2) * N ^ 2 := calc
    M * e ≤ N * e := Nat.mul_le_mul_right e hM
    _ ≤ n * z ^ 2 + z + 1 := he_le
    _ ≤ P.d * N ^ 2 + N ^ 2 + N ^ 2 := by
      have h_sq : N ≤ N ^ 2 := Nat.le_self_pow (by decide) N
      gcongr <;> omega
    _ = _ := by ring
  have h_inner2 : z + ℓ * (M * e) ≤ (P.d + 3) * N ^ 4 := by
    calc z + ℓ * (M * e)
        ≤ N + N ^ 2 * ((P.d + 2) * N ^ 2) :=
          Nat.add_le_add hz_le (Nat.mul_le_mul hℓ_le h_inner1)
      _ ≤ N ^ 4 + N ^ 2 * ((P.d + 2) * N ^ 2) :=
          Nat.add_le_add_right (Nat.le_self_pow (by norm_num) N) _
      _ = (P.d + 3) * N ^ 4 := by ring
  have h_inner3 : 1 + 2 * n * (z + ℓ * (M * e)) ≤ (2 * P.d * (P.d + 3) + 1) * N ^ 4 := by
    calc 1 + 2 * n * (z + ℓ * (M * e))
        ≤ N ^ 4 + 2 * P.d * ((P.d + 3) * N ^ 4) :=
          Nat.add_le_add (one_le_pow₀ hN_pos)
            (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn_le) h_inner2)
      _ = (2 * P.d * (P.d + 3) + 1) * N ^ 4 := by ring
  have h_coeff : 1 + (2 * P.d * (P.d + 3) + 1) ≤ P.d ^ 6 := by
    have hd_pos : 0 < P.d := lt_of_lt_of_le (by norm_num) hd_ge
    have h7 : 7 * P.d ≤ P.d * P.d := Nat.mul_le_mul_right _ hd_ge
    have h3 : P.d * P.d * 3 ≤ P.d ^ 6 :=
      calc P.d * P.d * 3 ≤ P.d * P.d * P.d :=
            Nat.mul_le_mul_left _ (le_trans (by norm_num) hd_ge)
        _ = P.d ^ 3 := (pow_three' P.d).symm
        _ ≤ P.d ^ 6 := Nat.pow_le_pow_right hd_pos (by norm_num)
    have h_eq : 1 + (2 * P.d * (P.d + 3) + 1) = 2 * (P.d * P.d) + 6 * P.d + 2 := by ring
    omega
  calc N + M * (1 + 2 * n * (z + ℓ * (M * e)))
      ≤ N ^ 5 + N * ((2 * P.d * (P.d + 3) + 1) * N ^ 4) :=
        Nat.add_le_add (Nat.le_self_pow (by norm_num) N) (Nat.mul_le_mul hM h_inner3)
    _ = (1 + (2 * P.d * (P.d + 3) + 1)) * N ^ 5 := by ring
    _ ≤ P.d ^ 6 * N ^ 5 := Nat.mul_le_mul_right _ h_coeff

/-- Let `n = (d + 1) / 4`. If `M ℓ ≤ N` for every prime factor `ℓ` of `N`, `z < N` and
`N e ≤ n z² + z + 1`, then `∑ ℓ, (N + M ℓ (1 + 2 n (z + ℓ M ℓ e))) ≤ (d N) ^ 6`. -/
private lemma sum_add_mul_le_pow_six {N : ℕ} {M : N.primeFactors → ℕ}
    (hM_le : ∀ ℓ, M ℓ ≤ N) {z e : ℕ} (hz_lt : z < N)
    (he_le : N * e ≤ (P.d + 1) / 4 * z ^ 2 + z + 1) :
    ∑ ℓ : N.primeFactors, (N + M ℓ * (1 + 2 * ((P.d + 1) / 4) * (z + ℓ.val * (M ℓ * e)))) ≤
      (P.d * N) ^ 6 := by
  set n : ℕ := (P.d + 1) / 4
  set c : ℕ := ∑ ℓ : N.primeFactors, (N + M ℓ * (1 + 2 * n * (z + ℓ.val * (M ℓ * e))))
  have h_card : Fintype.card N.primeFactors ≤ N := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_card fun _ hp ↦ Nat.mem_divisors.2 (Nat.mem_primeFactors.1 hp).2).trans
      (Nat.card_divisors_le_self N)
  have hℓ_le (ℓ : N.primeFactors) : ℓ.val ≤ N ^ 2 :=
    (Nat.le_of_mem_primeFactors ℓ.property).trans (Nat.le_self_pow (by decide) N)
  have h_term_le (ℓ : N.primeFactors) :
      N + M ℓ * (1 + 2 * n * (z + ℓ.val * (M ℓ * e))) ≤ P.d ^ 6 * N ^ 5 :=
    add_mul_le_pow_six_mul_pow_five (hM_le ℓ) (hℓ_le ℓ)
      hz_lt he_le
  calc c ≤ ∑ _ℓ : N.primeFactors, P.d ^ 6 * N ^ 5 := Finset.sum_le_sum fun ℓ _ ↦ h_term_le ℓ
    _ = Fintype.card N.primeFactors * (P.d ^ 6 * N ^ 5) := by simp
    _ ≤ N * (P.d ^ 6 * N ^ 5) := Nat.mul_le_mul_right _ h_card
    _ = (P.d * N) ^ 6 := by ring

/-- If `1` does not have `HasUnitLinearForm` at `ιₚ : ℂ →+* ℂ_[p]`, then `β = betaKInE` lies in the
prime of `E` induced by `weightEmbedding ιₚ τ`, for every `τ` in the CM type. -/
lemma betaKInE_mem_of_not_hasUnitLinearForm_one {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (h1 : ¬P.HasUnitLinearForm s p 1) (τ : P.Φ s) :
    P.betaKInE s ∈ (placeOfEmb (weightEmbedding ιₚ τ)).asIdeal := by
  have h_emb (τ : P.Φ s) (y : P.E s) : weightEmbedding ιₚ τ y = ιₚ (conj (Φ τ y)) :=
    congrArg ιₚ (map_star_complex _ y)
  have h_const : ∀ τ₁ τ₂ : P.Φ s,
      P.betaKInE s ∈ (placeOfEmb (weightEmbedding ιₚ τ₁)).asIdeal ↔
        P.betaKInE s ∈ (placeOfEmb (weightEmbedding ιₚ τ₂)).asIdeal := fun τ₁ τ₂ ↦ by
    simp [mem_placeOfEmb, h_emb, phi_betaKInE]
  by_contra h_not
  refine h1 fun τ' ↦ ?_
  have h_not' : P.betaKInE s ∉ (placeOfEmb (weightEmbedding ιₚ τ')).asIdeal :=
    mt (h_const τ' τ).1 h_not
  simp [norm_iota_periodFactor τ', adeleExtension_alpha, h_not']

/-- If `β = betaKInE` lies in a finite place `w` of `E`, then `t = 1 - β + n z` does not, where
`n = (d + 1) / 4 = β (1 - β)`. -/
private lemma one_sub_betaKInE_add_mul_notMem {w : FinPlace (P.E s)}
    (hβ_mem : P.betaKInE s ∈ w.asIdeal) (z : ℕ) :
    1 - P.betaKInE s + (((P.d + 1) / 4 : ℕ) : 𝓞 (P.E s)) * (z : 𝓞 (P.E s)) ∉ w.asIdeal := by
  set n : ℕ := (P.d + 1) / 4
  set t : 𝓞 (P.E s) := 1 - P.betaKInE s + (n : 𝓞 (P.E s)) * (z : 𝓞 (P.E s))
  have hβ_mul : P.betaKInE s * (1 - P.betaKInE s) = (n : 𝓞 (P.E s)) := P.betaKInE_mul_one_sub s
  intro ht_mem
  have h1_mem : (1 : 𝓞 (P.E s)) ∈ w.asIdeal := by
    have h_n_mem : (n : 𝓞 (P.E s)) ∈ w.asIdeal := by
      rw [← hβ_mul]
      exact Ideal.mul_mem_right _ _ hβ_mem
    have h_eq : (1 : 𝓞 (P.E s)) = t + P.betaKInE s - (n : 𝓞 (P.E s)) * (z : 𝓞 (P.E s)) := by
      dsimp only [t]; ring
    rw [h_eq]
    exact sub_mem (add_mem ht_mem hβ_mem) (Ideal.mul_mem_right _ _ h_n_mem)
  exact w.isPrime.one_notMem h1_mem

/-- Let `β = betaKInE` lie in the prime `𝔭_τ` of `E` induced by `weightEmbedding ιₚ τ` for every `τ`
in the CM type, and let `t ∈ 𝓞 E` lie in none of the `𝔭_τ`. Let `a, V ∈ 𝓞 E` and `M ∈ ℕ` satisfy
`P'(ζ) (a - 1) M = q₁ V`, where `P'(ζ) = relDifferentGen`, with `V ∣ M` and `p ∤ M`. Then
`(t M / q₁) (1 - a)` has `HasUnitLinearForm` at `ιₚ`. -/
private lemma hasUnitLinearForm_mul_one_sub {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (hβ_mem : ∀ τ : P.Φ s, P.betaKInE s ∈ (placeOfEmb (weightEmbedding ιₚ τ)).asIdeal)
    {a t V : 𝓞 (P.E s)} {M : ℕ}
    (h_t_notMem : ∀ τ : P.Φ s, t ∉ (placeOfEmb (weightEmbedding ιₚ τ)).asIdeal)
    (hV : P.relDifferentGen s * (a - 1) * M = P.q₁ s * V) (hV_dvd : V ∣ (M : 𝓞 (P.E s)))
    (hp_ndvd : ¬p ∣ M) :
    P.HasUnitLinearForm s p
      ((t : P.E s) * (M : P.E s) / (P.q₁ s : P.E s) * (1 - (a : P.E s))) := by
  set N : ℕ := P.q₁ s
  have hN_ne : N ≠ 0 := NeZero.ne N
  have h_emb (τ : P.Φ s) (y : P.E s) : weightEmbedding ιₚ τ y = ιₚ (conj (Φ τ y)) :=
    congrArg ιₚ (map_star_complex _ y)
  intro τ
  let φ : P.E s →+* ℂ_[p] := weightEmbedding ιₚ τ
  have h_factor : ‖ιₚ (P.periodFactor s)‖ = ‖φ (P.relDifferentGen s)‖ := by
    rw [norm_iota_periodFactor τ, adeleExtension_alpha, ite_eq_left (hβ_mem τ), norm_inv, inv_inv]
  have h_u_eq : (P.relDifferentGen s : P.E s) *
      ((t : P.E s) * (M : P.E s) / (N : P.E s) * (1 - (a : P.E s))) =
      ((-t * V : 𝓞 (P.E s)) : P.E s) := by
    have hN_E : (N : P.E s) ≠ 0 := Nat.cast_ne_zero.2 hN_ne
    have hV_E : (P.relDifferentGen s : P.E s) * ((a : P.E s) - 1) * (M : P.E s) =
        (N : P.E s) * (V : P.E s) := by exact_mod_cast hV
    field_simp [hN_E]
    push_cast
    linear_combination -(t : P.E s) * hV_E
  rw [map_mul, norm_mul, ← h_emb, h_factor, ← norm_mul, ← map_mul, h_u_eq]
  refine (norm_ringOfIntegers_le φ (-t * V)).eq_of_not_lt fun h_lt ↦ ?_
  have h_mem : -t * V ∈ (placeOfEmb φ).asIdeal := (mem_placeOfEmb φ _).2 h_lt
  have hV_mem : V ∈ (placeOfEmb φ).asIdeal := by
    rcases (placeOfEmb φ).isPrime.mem_or_mem h_mem with ht | hV
    · exact absurd (neg_mem_iff.1 ht) (h_t_notMem τ)
    · exact hV
  have hM_mem : (M : 𝓞 (P.E s)) ∈ (placeOfEmb φ).asIdeal := Ideal.mem_of_dvd _ hV_dvd hV_mem
  have hp_M : p ∣ M :=
    (FinPlace.natCast_mem_iff_dvd (placeOfEmb φ) (natCast_mem_placeOfEmb φ)).1 hM_mem
  exact hp_ndvd hp_M

/-- There is a tight frame `v` in `𝔞₀` with multiplicities `1` of length `h ≤ (d q₁) ^ 6` prime to
`q₁`, such that for every prime `p` and embedding `ιₚ : ℂ →+* ℂ_[p]`, either `1` or some member
`v i` has `HasUnitLinearForm`. -/
theorem exists_isTightFrame_coprime (P : Parameters) (s : ℕ) :
    ∃ (h : ℕ) (I : Type) (_ : Fintype I) (v : I → P.E s),
      IsTightFrame v 1 h ∧
      h ≤ (P.d * P.q₁ s) ^ 6 ∧
      h.Coprime (P.q₁ s) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p],
        P.HasUnitLinearForm s p 1 ∨ ∃ i : I, P.HasUnitLinearForm s p (v i) := by
  classical
  set N : ℕ := P.q₁ s
  set n : ℕ := (P.d + 1) / 4
  have hN_ne : N ≠ 0 := NeZero.ne N
  have hζ : IsPrimitiveRoot (P.zetaInt s) N := isPrimitiveRoot_zetaInt
  -- Factor `Φ_N'(ζ)` at each prime `ℓ ∣ N`, and solve `n z² + z + 1 = N e`.
  choose r M hM_le hN_eq hM_primes V hV_dvd hV_eq using
    fun ℓ : N.primeFactors ↦ exists_cyclotomic_different_factor hζ ℓ
  obtain ⟨z, hz_lt, e, he_eq⟩ := exists_quad_congr_mod_q₁ (P := P) (s := s)
  let t : 𝓞 (P.E s) := 1 - P.betaKInE s + (n : 𝓞 (P.E s)) * (z : 𝓞 (P.E s))
  let a (ℓ : N.primeFactors) : 𝓞 (P.E s) := P.zetaInt s ^ r ℓ
  -- The frame vectors indexed by `(ℓ, j, k, i) ∈ Σ ℓ : N.primeFactors, Fin (r ℓ) × Fin ℓ × Fin ℓ`.
  let I : Type := Σ ℓ : N.primeFactors, Fin (r ℓ) × Fin ℓ.val × Fin ℓ.val
  let u : I → P.E s := fun ⟨ℓ, j, k, i⟩ ↦
    (P.zetaInt s : P.E s) ^ j.val *
      ((0 : P.E s) ^ k.val * (a ℓ : P.E s) ^ i.val +
        ((t : P.E s) * (M ℓ : P.E s) / (N : P.E s)) *
          ((a ℓ : P.E s) ^ i.val - (a ℓ : P.E s) ^ k.val))
  let c : ℕ := ∑ ℓ : N.primeFactors, (N + M ℓ * (1 + 2 * n * (z + ℓ.val * (M ℓ * e))))
  -- Step 1: Every `u x` lies in the lattice `𝔞₀ = E ∩ α Ô`.
  have hu_mem (x : I) : finiteImage id (u x) ∈ Ô (P.E s) := by
    rcases x with ⟨ℓ, j, k, i⟩
    exact finiteImage_zetaInt_pow_mul_mem (hV_eq ℓ) (q₁_dvd_betaKInE_pow_mul he_eq) j k i
  -- Step 2: Compute the frame Gram matrix `∑ x, Φ σ (u x) * conj (Φ τ (u x)) = δ(σ, τ) * c`,
  -- adding up the contributions of the prime factors `ℓ ∣ N`.
  have h_frame_sum (σ τ : P.Φ s) :
      ∑ x : I, Φ σ (u x) * conj (Φ τ (u x)) = if σ = τ then (c : ℂ) else 0 := by
    have h_block (ℓ : N.primeFactors) :
        ∑ p : Fin (r ℓ) × Fin ℓ.val × Fin ℓ.val,
          Φ σ (u ⟨ℓ, p⟩) * conj (Φ τ (u ⟨ℓ, p⟩)) =
            if σ = τ then ((N + M ℓ * (1 + 2 * n * (z + ℓ.val * (M ℓ * e))) : ℕ) : ℂ) else 0 :=
      sum_phi_mul_conj_phi_eq_ite (Nat.prime_of_mem_primeFactors ℓ.property) (hN_eq ℓ) he_eq
        rfl rfl (fun _ _ _ ↦ rfl) σ τ
    rw [Fintype.sum_sigma]
    simp_rw [h_block]
    split_ifs <;> simp [c]
  -- Step 3: `c` is coprime to `N`.
  have hc_coprime : c.Coprime N :=
    coprime_sum_add_mul hN_ne (fun _ hp hpN ↦ P.dvd_d_add_one_div_four_of_dvd_q₁ hp hpN)
      hM_primes z e
  -- Step 4: Elementary polynomial bound `c ≤ (d * N) ^ 6`.
  have hc_le : c ≤ (P.d * N) ^ 6 := sum_add_mul_le_pow_six hM_le hz_lt he_eq.ge
  -- Step 5: Unit linear form for every prime `p` and embedding `ιₚ : ℂ →+* ℂ_[p]`.
  have h_unit (p : ℕ) [Fact p.Prime] [PadicPlace p] :
      P.HasUnitLinearForm s p 1 ∨ ∃ x : I, P.HasUnitLinearForm s p (u x) := by
    by_cases h1 : P.HasUnitLinearForm s p 1
    · exact .inl h1
    right
    have hp_dvd : p ∣ N := by
      by_contra hp_ndvd
      exact h1 fun τ ↦ by simp [P.norm_iota_periodFactor_eq_one s hp_ndvd]
    have hp_prime : p.Prime := Fact.out
    let ℓ : N.primeFactors := ⟨p, Nat.mem_primeFactors.2 ⟨hp_prime, hp_dvd, hN_ne⟩⟩
    have hr_pos : 0 < r ℓ := Nat.pos_of_ne_zero fun hr0 ↦ hN_ne (by simp [hN_eq ℓ, hr0])
    have hβ_mem := betaKInE_mem_of_not_hasUnitLinearForm_one h1
    refine ⟨⟨ℓ, ⟨0, hr_pos⟩, ⟨1, hp_prime.one_lt⟩, ⟨0, hp_prime.pos⟩⟩, ?_⟩
    simpa only [u, pow_zero, pow_one, one_mul, zero_mul, zero_add] using
      hasUnitLinearForm_mul_one_sub hβ_mem (fun τ ↦ one_sub_betaKInE_add_mul_notMem (hβ_mem τ) z)
        (hV_eq ℓ) (hV_dvd ℓ) fun hp_M ↦ (hM_primes ℓ p ℓ.property).1 hp_M rfl
  refine ⟨c, I, inferInstance, u, ⟨hu_mem, ?_⟩, hc_le, hc_coprime, h_unit⟩
  simpa using h_frame_sum

/-- Let `v` be a tight frame with multiplicities 1 of a length `h` prime to `q₁`. For every
`m ≥ q₁ h + R (q₁ + h)`, the powers `ζ ^ i`, `i < q₁`, and the members of `v` form a tight frame of
length `m` with suitable multiplicities, all at least `R`. -/
lemma exists_isTightFrame_of_coprime {h : ℕ} {I : Type} [Fintype I] {v : I → P.E s}
    (hv : IsTightFrame v 1 h) (h_coprime : h.Coprime (P.q₁ s)) {m R : ℕ}
    (h_large : P.q₁ s * h + R * (P.q₁ s + h) ≤ m) :
    ∃ c : Fin (P.q₁ s) ⊕ I → ℕ,
      IsTightFrame (Sum.elim (fun i : Fin (P.q₁ s) ↦ P.ζ s ^ i.val) v) c m ∧
      ∀ j : Fin (P.q₁ s) ⊕ I, R ≤ c j := by
  -- Every integer from `q₁ h` on is a sum of multiples of the coprime numbers `q₁` and `h`.
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, a * P.q₁ s + b * h = m - R * (P.q₁ s + h) :=
    Nat.exists_add_mul_eq_of_gcd_dvd_of_mul_pred_le (P.q₁ s) h _
      (by simp [h_coprime.symm.gcd_eq_one])
      ((Nat.mul_le_mul (Nat.pred_le _) (Nat.pred_le _)).trans (Nat.le_sub_of_add_le h_large))
  have h_sum : (a + R) * P.q₁ s + (b + R) * h = m := by lia
  -- Take the powers of `ζ` `a + R` times and the frame `v` `b + R` times.
  have h_pow : IsTightFrame (fun i : Fin (P.q₁ s) ↦ P.ζ s ^ i.val) (fun _ ↦ a + R)
      ((a + R) * P.q₁ s) := by
    simpa using (isTightFrame_pow isPrimitiveRoot_zeta).mul_left (a + R)
  have hv_mul : IsTightFrame v (fun _ ↦ b + R) ((b + R) * h) := by simpa using hv.mul_left (b + R)
  exact ⟨_, by simpa only [h_sum] using h_pow.sumElim hv_mul, by simp⟩

end Parameters

namespace Data

open Real

variable {P : Parameters} (D : Data P)

/-- Let `D` be data for the parameters `P` (a `Data P`), with field `E = D.E = P.E s` for the
exponent `s = D.towerExp`, weight `b = D.b`, and `f = D.f` the number of infinite places of `E`. The
principal level `M = D.M` is the product of the two distinct primes `D.levelPrime 0` and
`D.levelPrime 1` of the data, which lie in `[b ^ 10, b ^ 11]`. There is a tight frame `v` of length
`M` with multiplicities `c i ≥ 6 f b`. Moreover, for every prime `p` and embedding
`ιₚ : ℂ →+* ℂ_[p]`, some `y = v i` makes `periodFactor * conj (τ(y))` a unit at `ιₚ` for all `τ` in
the CM type. -/
theorem exists_isTightFrame :
    ∃ (I : Type) (_ : Fintype I) (v : I → D.E) (c : I → ℕ),
      IsTightFrame v c D.M ∧
      (∀ i : I, 6 * D.f * D.b ≤ c i) ∧
      ∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ∃ i : I, P.HasUnitLinearForm D.towerExp p (v i) := by
  obtain ⟨h, I, _, v, hv, h_le, h_coprime, h_unit⟩ := P.exists_isTightFrame_coprime D.towerExp
  -- Since `h ≤ (d q₁) ^ 6`, the threshold `q₁ h + ⌈6 f b⌉ (q₁ + h)` is at most `D.M`.
  have h_large : D.q₁ * h + ⌈6 * D.f * D.b⌉₊ * (D.q₁ + h) ≤ D.M := by
    have h_bound : (h : ℝ) ≤ D.b := by
      calc (h : ℝ) ≤ ((P.d * D.q₁) ^ 6 : ℕ) := Nat.cast_le.2 h_le
        _ ≤ D.b := D.le_of_hasLogBound
    have h_log : D.HasLogUpper h D.logB := ⟨by rwa [ite_eq_left rfl, Nat.abs_cast]⟩
    exact D.nat_le_of_hasLogBound
  let u : Fin D.q₁ ⊕ I → D.E := Sum.elim (fun i : Fin D.q₁ ↦ P.ζ D.towerExp ^ i.val) v
  obtain ⟨c, hu, hc⟩ : ∃ c : Fin D.q₁ ⊕ I → ℕ,
      IsTightFrame u c D.M ∧ ∀ j : Fin D.q₁ ⊕ I, ⌈6 * D.f * D.b⌉₊ ≤ c j :=
    Parameters.exists_isTightFrame_of_coprime hv h_coprime h_large
  refine ⟨Fin D.q₁ ⊕ I, inferInstance, u, c, hu, fun j ↦ Nat.ceil_le.1 (hc j), fun p _ _ ↦ ?_⟩
  rcases h_unit p with h1 | ⟨i, hi⟩
  · exact ⟨.inl ⟨0, NeZero.pos _⟩, by simpa [u] using h1⟩
  · exact ⟨.inr i, hi⟩

end Data

end New
