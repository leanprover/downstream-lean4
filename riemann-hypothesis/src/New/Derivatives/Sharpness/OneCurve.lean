module

import TauCeti.NumberTheory.Padics.Distribution.Amice.Norm
import TauCeti.RingTheory.MvPowerSeries.MonomialSelection
import TauCeti.RingTheory.PowerSeries.MaxDerivNorm
public import Lib.CM.FormalGroup.FormalParameter
import New.Derivatives.FormalGroup.ThetaProducts

/-!
# Derivatives of integral expansions

* `New.exists_monomial_max_norm_coeff`: among the integral series in the `f i`, times a fixed
  series, a monomial of degree at most `|α|` has the largest coefficient at `α`.
* `New.CMLattice.katz_divisibility_limit`: for every `n` some `g ∈ 𝒪[[y]]` has `v(g⁽ⁿ⁾(0)) ≤ γ_p n`,
  where `γ_p = 1 / (p - 1) - ρ_p`.

The least valuation of `g⁽ⁿ⁾(0)` is superadditive in `n`, by the integrality of the group law, and
the formal parameter bounds it when `n` is a power of `q_p`. We work with absolute values, so that
least valuations become greatest norms and sums become products.

## Notation

* `d` is a prime congruent to `7` mod `8` (`PrimeSevenModEight d`), and a ring homomorphism
  `ιₚ : ℂ →+* ℂ_[p]` is fixed (`PadicPlace p`).
* `C : CMLattice d` is a lattice `Λ` stable under the integers of `ℚ(√-d)`, with a point `t` of
  order two modulo `Λ` and a square root `a₁` of `12 ℘(t)`.
* `y = taylorVia ιₚ C.translatedY` is the Taylor series at `0` of
  `(℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2`, carried to `ℂ_p` by the chosen map `ιₚ : ℂ →+* ℂ_[p]`.
* `C.integralSeriesRing` is `𝒪[[y]]`, the power series in `y` over the valuation ring `𝒪` of `ℂ_p`.
* `primeNorm d p` is `q_p`, the norm of a prime of `ℚ(√-d)` above `p`, and `varpiValuation d p` is
  `ρ_p = 1 / (e (q_p - 1))`, with `e` the ramification index; `gammaPrime d p` is the rate
  `γ_p = 1 / (p - 1) - ρ_p`.

## Relation to the literature

At inert primes the rate `γ_p` is that of N. M. Katz, Divisibilities, congruences, and Cartier
duality, J. Fac. Sci. Univ. Tokyo Sect. IA Math. 28 (1981) 667–678, Main Theorem 3.11 I (p. 672),
applied in §IV (pp. 675–677). There `p` is a prime, `q = p²`, and `f` is a
function on a Lubin–Tate formal group of height two over the integers of a finite extension of ℚ_p,
with `[p](X) = pX + αX^q`, such that the sum of the translates `f(X + λ)` over the `q` roots `λ` of
`[p]` vanishes; then the expansion coefficients `c(n) = Dⁿ f(0)`, `D` the invariant derivation,
satisfy `ord_p c(n) ≥ ⌊n p / (p² - 1)⌋`. In §IV (`p ≥ 5` inert in an imaginary quadratic field) this
is applied to Weierstrass functions of a CM elliptic curve, whose coefficients are given by
Bernoulli–Hurwitz numbers. For an inert prime, `e = 1` and `q_p = p²`, so
`γ_p = 1 / (p - 1) - 1 / (p² - 1) = p / (p² - 1)` is Katz's rate. The bound here goes the other way:
`New.CMLattice.katz_divisibility_limit` gives, for each `n`, an integral series in `y` whose `n`-th
derivative has valuation at most `γ_p n`, so no better rate holds for all of `𝒪[[y]]`; no difference
equation is imposed, `d` is a prime congruent to `7` mod `8`, and `p` need not be inert.
-/

@[expose] public section

section LargestCoefficient

open Finset MvPowerSeries IsUltrametricDist Finsupp

namespace New

variable {p : ℕ} [Fact p.Prime] {I X : Type}

/-- For an integral series `G : MvPowerSeries I (valRingCp p)`, some monomial `∏ i, f i ^ e i`
with `e.degree ≤ α.degree` has at least as large an `α`-th coefficient norm after multiplying by
`s` as `(seriesToCp G).subst f * s`. -/
private lemma exists_monomial_norm_coeff_subst_seriesToCp_mul_le [Fintype I]
    {f : I → MvPowerSeries X ℂ_[p]} (hf : HasSubst f) (G : MvPowerSeries I (valRingCp p))
    (s : MvPowerSeries X ℂ_[p]) (α : X →₀ ℕ) :
    ∃ e : I →₀ ℕ, e.degree ≤ α.degree ∧
      ‖coeff α ((seriesToCp G).subst f * s)‖ ≤ ‖coeff α ((∏ i : I, f i ^ e i) * s)‖ := by
  simpa only [substAlgHom_apply, Finsupp.prod_pow] using
    MvPowerSeries.exists_monomial_norm_coeff_subst_mul_le hf
      (fun i ↦ (hf.const_coeff i).eq_zero) (seriesToCp G) s α fun d _ ↦ by
        rw [seriesToCp, MvPowerSeries.coeff_map]
        exact mem_valRingCp.1 (coeff d G).property

/-- Let the `f i` be finitely many series over `ℂ_p` without constant term (`HasSubst f`), and let
`s` be a series. There is a monomial `∏ f i ^ m i` with `|m| ≤ |α|` such that the coefficient at `α`
of `(∏ f i ^ m i) * s` is at least as large in norm as that of `G(f) * s`, for every series `G` over
the valuation ring of `ℂ_p`; `seriesToCp G` is `G` read over `ℂ_p`. -/
lemma exists_monomial_max_norm_coeff [Fintype I] {f : I → MvPowerSeries X ℂ_[p]}
    (hf : HasSubst f) (s : MvPowerSeries X ℂ_[p]) (α : X →₀ ℕ) :
    ∃ m : I →₀ ℕ, m.degree ≤ α.degree ∧ ∀ G : MvPowerSeries I (valRingCp p),
      ‖coeff α ((seriesToCp G).subst f * s)‖ ≤ ‖coeff α ((∏ i : I, f i ^ m i) * s)‖ := by
  -- Only the monomials of degree at most `|α|` contribute to the coefficient at `α`. Take the one
  -- with the largest contribution; integral combinations are no larger (ultrametric inequality).
  obtain ⟨m, hm_deg, hm_max⟩ := Set.exists_max_image {d : I →₀ ℕ | d.degree ≤ α.degree}
    (fun d ↦ ‖coeff α ((∏ i, f i ^ d i) * s)‖) (finite_of_degree_le _) ⟨0, by simp⟩
  refine ⟨m, hm_deg, fun G ↦ ?_⟩
  obtain ⟨e, he, h_bound⟩ := exists_monomial_norm_coeff_subst_seriesToCp_mul_le hf G s α
  exact h_bound.trans (hm_max e he)

end New

end LargestCoefficient

open Nat PowerSeries

namespace New

/-- If a nonnegative submultiplicative sequence dominates `b ^ q` for arbitrarily large `q`,
where `0 < b`, then it dominates `b ^ n` for every `n` (Fekete's lemma). -/
lemma pow_le_of_submultiplicative {c : ℕ → ℝ} {b : ℝ} (hb : 0 < b) (hc : ∀ n, 0 ≤ c n)
    (hsub : Submultiplicative c) (h_large : ∀ M : ℕ, ∃ q ≥ M, b ^ q ≤ c q)
    (n : ℕ) : b ^ n ≤ c n := by
  obtain rfl | hn := n.eq_zero_or_pos
  · obtain ⟨q, -, hq⟩ := h_large 0
    simpa using one_le_of_le_mul_left₀ ((pow_pos hb q).trans_le hq) (hsub q 0)
  have hroot {k : ℕ} (hk : 0 < k) : c k ^ (k : ℝ)⁻¹ < b ↔ c k < b ^ k := by
    simpa only [Real.rpow_natCast] using
      Real.rpow_inv_lt_iff_of_pos (hc k) hb.le (Nat.cast_pos.mpr hk : (0 : ℝ) < k)
  by_contra! h
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    (hsub.eventually_rpow_lt_of_rpow_lt hc hn.ne' ((hroot hn).2 h))
  obtain ⟨q, hq, h_large_q⟩ := h_large (max M 1)
  exact h_large_q.not_gt ((hroot (by omega : 0 < q)).1 (hM q (by omega)))

variable {p : ℕ} [Fact p.Prime]

namespace CMLattice
variable {d : ℕ} (C : CMLattice d) [PadicPlace p]

/-- The greatest norm of `g⁽ⁿ⁾(0) = n! · coeff n g` for `g` in `𝒪[[y]] = C.integralSeriesRing`; it
is `p ^ (-v)` for the least valuation `v` of these derivatives. -/
noncomputable def maxDerivNorm (n : ℕ) : ℝ :=
  sSup ((fun g : ℂ_[p]⟦X⟧ ↦ ‖n ! * coeff n g‖) '' C.integralSeriesRing)

/-- Tau Ceti's finite maximum over powers of `y` is the greatest derivative norm among all
integral series in `y`. -/
private lemma isGreatest_maxDerivNorm (n : ℕ) : IsGreatest
    ((fun g : ℂ_[p]⟦X⟧ ↦ ‖n ! * coeff n g‖) '' C.integralSeriesRing)
    (PowerSeries.maxDerivNorm (taylorVia ιₚ C.translatedY) n) := by
  let y : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedY
  obtain ⟨i, -, hi⟩ := y.exists_maxDerivNorm_eq n
  refine ⟨?_, Set.forall_mem_image.2 fun g hg ↦ ?_⟩
  · rw [hi]
    exact Set.mem_image_of_mem _ (pow_mem C.isSeriesGenerator_translatedY.generator_mem i)
  · obtain ⟨G, rfl⟩ := C.mem_integralSeriesRing.1 hg
    exact y.norm_factorial_mul_coeff_subst_le_maxDerivNorm (by simp [y]) _ n
      (fun j _ ↦ mem_range_seriesToCp.1 ⟨G, rfl⟩ j)

/-- The supremum over integral series equals Tau Ceti's finite maximum over powers of `y`. -/
private lemma maxDerivNorm_eq_finiteMax (n : ℕ) :
    C.maxDerivNorm (p := p) n = PowerSeries.maxDerivNorm (taylorVia ιₚ C.translatedY) n :=
  (C.isGreatest_maxDerivNorm n).csSup_eq

/-- The greatest norm `C.maxDerivNorm n` of `g⁽ⁿ⁾(0) = n! · coeff n g` is attained by some `g` in
`𝒪[[y]] = C.integralSeriesRing`. -/
lemma exists_norm_deriv_eq_maxDerivNorm (n : ℕ) :
    ∃ g ∈ C.integralSeriesRing, ‖n ! * coeff n g‖ = C.maxDerivNorm (p := p) n := by
  rw [C.maxDerivNorm_eq_finiteMax]
  exact (C.isGreatest_maxDerivNorm n).1

variable {C} in
/-- For `g` in `𝒪[[y]] = C.integralSeriesRing`, the norm of `g⁽ⁿ⁾(0) = n! · coeff n g` is at most
`C.maxDerivNorm n`. -/
lemma norm_deriv_le_maxDerivNorm {g : ℂ_[p]⟦X⟧} (hg : g ∈ C.integralSeriesRing) (n : ℕ) :
    ‖n ! * coeff n g‖ ≤ C.maxDerivNorm n := by
  rw [C.maxDerivNorm_eq_finiteMax]
  exact (C.isGreatest_maxDerivNorm n).2 (Set.mem_image_of_mem _ hg)

/-- The greatest norm `C.maxDerivNorm n` of the `n`-th derivatives at `0` is nonnegative. -/
lemma maxDerivNorm_nonneg (n : ℕ) : 0 ≤ C.maxDerivNorm (p := p) n :=
  (norm_nonneg _).trans (norm_deriv_le_maxDerivNorm (zero_mem C.integralSeriesRing) n)

variable [PrimeSevenModEight d]

/-- The greatest norm `C.maxDerivNorm n` of `g⁽ⁿ⁾(0)`, for `g` a power series in `y` over the
valuation ring of `ℂ_p`, is submultiplicative in `n`: the least valuation is superadditive. -/
lemma maxDerivNorm_add_le (m n : ℕ) :
    C.maxDerivNorm (p := p) (m + n) ≤ C.maxDerivNorm (p := p) m * C.maxDerivNorm (p := p) n := by
  let y : ℂ_[p]⟦X⟧ := taylorVia ιₚ C.translatedY
  -- The addition law in the coordinate `y` has integral coefficients.
  obtain ⟨G, hadd⟩ := C.exists_translatedY_add (p := p)
  rw [C.maxDerivNorm_eq_finiteMax, C.maxDerivNorm_eq_finiteMax,
    C.maxDerivNorm_eq_finiteMax]
  exact y.maxDerivNorm_add_le (by simp [y]) _ (fun e ↦ (G.coeff e).property) hadd m n

/-- Let `π_p` be `√-d` if `p = d` and `p` otherwise, and let `piPrimeInt d` be its image under the
map `ιₚ : ℂ →+* ℂ_[p]` of `PadicPlace p`, an integer of norm less than `1`. An integer of `ℂ_p`
that is `1` modulo `piPrimeInt d` has norm `1`. -/
lemma norm_eq_one_of_piPrimeInt_dvd_sub_one {x : valRingCp p} (hx : piPrimeInt d ∣ x - 1) :
    ‖(x : ℂ_[p])‖ = 1 :=
  TauCeti.norm_eq_one_of_norm_one_sub_lt_one <| by
    simpa [norm_sub_rev] using (valRingCp.dvd_iff_norm_le.1 hx).trans_lt (norm_piPrime_lt_one d)

section PrimeNormPow

variable {n j : ℕ} (hn : n + 1 = primeNorm d p ^ j)
include hn

/-- Let `q = primeNorm d p` be the norm of a prime of `ℚ(√-d)` above `p`. If `n + 1` is a power of
`q`, then the coefficient of `z ^ (n + 1)` in `C.formalParam`, the part of `y` in degrees `≡ 1` mod
`q - 1`, has valuation `-n ρ_p`. -/
lemma norm_coeff_formalParam_of_eq_primeNorm_pow :
    ‖coeff (n + 1) C.formalParam‖ = ((p : ℝ) ^ varpiValuation d p) ^ n := by
  -- Take `ϖ` of valuation `ρ_p`. The series `Y(z) = C.formalParam(ϖ z) / ϖ` is integral, and its
  -- coefficient of `z ^ (n + 1)` is `1` modulo `piPrimeInt d`, which has norm less than `1`.
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  obtain ⟨ϖ, Y, hϖ, h_scale, -, h_coeff⟩ := C.exists_scaled_formalParam
  have h_dvd : piPrimeInt d ∣ coeff (n + 1) Y - 1 := by
    simpa only [ite_eq_left (⟨j, hn⟩ : ∃ i : ℕ, n + 1 = primeNorm d p ^ i)] using h_coeff (n + 1)
  have h_eq : ϖ ^ (n + 1) * coeff (n + 1) C.formalParam = ϖ * (coeff (n + 1) Y : valRingCp p) := by
    rw [← coeff_rescale, h_scale, coeff_smul, coeff_seriesToCp, smul_eq_mul]
  have h_norm : ‖ϖ‖ * (‖ϖ‖ ^ n * ‖coeff (n + 1) C.formalParam‖) = ‖ϖ‖ * 1 := by
    rw [← norm_eq_one_of_piPrimeInt_dvd_sub_one h_dvd, ← norm_mul ϖ, ← h_eq, norm_mul, norm_pow]
    ring
  calc ‖coeff (n + 1) C.formalParam‖ = (‖ϖ‖ ^ n)⁻¹ := eq_inv_of_mul_eq_one_right
        (mul_left_cancel₀ (hϖ.trans_ne (Real.rpow_pos_of_pos hp _).ne') h_norm)
    _ = ((p : ℝ) ^ varpiValuation d p) ^ n := by rw [hϖ, Real.rpow_neg hp.le, inv_pow, inv_inv]

/-- Let `q = primeNorm d p` be the norm of a prime of `ℚ(√-d)` above `p`. If `n + 1` is a power of
`q`, then the greatest norm `C.maxDerivNorm (n + 1)` of `g⁽ⁿ⁺¹⁾(0)`, for `g` a power series in `y`
over the valuation ring of `ℂ_p`, is at least `p ^ (-n γ_p)`. -/
lemma pow_le_maxDerivNorm_of_eq_primeNorm_pow :
    ((p : ℝ) ^ (-gammaPrime d p)) ^ n ≤ C.maxDerivNorm (p := p) (n + 1) := by
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  calc ((p : ℝ) ^ (-gammaPrime d p)) ^ n
      = TauCeti.amiceRadius p 0 ^ n * ((p : ℝ) ^ varpiValuation d p) ^ n := by
        rw [TauCeti.amiceRadius_def, pow_zero, mul_one, ← mul_pow, ← Real.rpow_add hp,
          neg_add_eq_sub, gammaPrime, neg_sub]
    _ ≤ ‖(n + 1)! * coeff (n + 1) C.formalParam‖ := by
        rw [norm_mul, C.norm_coeff_formalParam_of_eq_primeNorm_pow hn]
        exact mul_le_mul_of_nonneg_right (by simpa using
          TauCeti.amiceRadius_zero_pow_sub_one_le_norm_factorial (L := ℂ_[p]) n.succ_ne_zero)
          (by positivity)
    _ ≤ C.maxDerivNorm (n + 1) :=
        norm_deriv_le_maxDerivNorm C.isSeriesGenerator_formalParam.generator_mem _

end PrimeNormPow

/-- The supremum `C.maxDerivNorm n` of `‖n! · coeff n f‖` over `C.integralSeriesRing` is at least
`(p ^ (-γ_p)) ^ n`, obtained by propagating the bound from powers of `primeNorm d p` via
submultiplicativity. -/
private lemma pow_le_maxDerivNorm (n : ℕ) :
    ((p : ℝ) ^ (-gammaPrime d p)) ^ n ≤ C.maxDerivNorm n := by
  have hp : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  set b : ℝ := p ^ (-gammaPrime d p)
  have hb_pos : 0 < b := by positivity
  have hb_le : b ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hp.le (neg_nonpos.2 (gammaPrime_nonneg d p))
  have h_large (M : ℕ) : ∃ q ≥ M, b ^ q ≤ C.maxDerivNorm q := by
    have hM : M < primeNorm d p ^ M := Nat.lt_pow_self (one_lt_primeNorm d p)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m + 1 = primeNorm d p ^ M := Nat.exists_add_one_eq.2 hM.pos
    refine ⟨m + 1, hM.le.trans hm.ge, ?_⟩
    calc b ^ (m + 1) ≤ b ^ m := pow_le_pow_of_le_one hb_pos.le hb_le m.le_succ
      _ ≤ C.maxDerivNorm (m + 1) := C.pow_le_maxDerivNorm_of_eq_primeNorm_pow hm
  exact pow_le_of_submultiplicative hb_pos C.maxDerivNorm_nonneg C.maxDerivNorm_add_le h_large n

/-- The limit on Katz's divisibility of derivatives: no divisibility better than the rate `γ_p`
holds for all series.

For every `n` there is `f` in `C.integralSeriesRing`, the power series in `y` over the valuation
ring of `ℂ_p`, whose derivative `f⁽ⁿ⁾(0) = n! · coeff n f` has norm at least `p ^ (-n γ_p)`. -/
lemma katz_divisibility_limit (n : ℕ) : ∃ f ∈ C.integralSeriesRing (p := p),
    ((p : ℝ) ^ (-gammaPrime d p)) ^ n ≤ ‖n ! * coeff n f‖ := by
  obtain ⟨f, hf, h_eq⟩ : ∃ f ∈ C.integralSeriesRing (p := p),
      ‖n ! * coeff n f‖ = C.maxDerivNorm n := C.exists_norm_deriv_eq_maxDerivNorm n
  exact ⟨f, hf, (C.pow_le_maxDerivNorm n).trans h_eq.ge⟩

end CMLattice

end New
