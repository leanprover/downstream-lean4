module

import Mathlib.MeasureTheory.Integral.Pi
public import Lib.DiscreteSeries.Holomorphic.PeaksAwayFromCusp
public import New.OneLift.ComparisonOperator.ExchangeData
public import Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Lib.DiscreteSeries.Holomorphic.ModelFunction

/-!
# Integrals of holomorphic discrete series coefficients and isolation

Archimedean estimates on `New.GInf E s`, the product of the groups `U(diag s)` over the `f`
infinite places. `New.holMinorsPi s k` is the basic function `Min^hol` of weight `k`, a product of
quotients of principal minors, written `m_k`. For dominant `k` (`New.IsKDominant`) with a large gap
between the two sign blocks (`New.HasHolGap`) it is a matrix coefficient of a holomorphic discrete
series. Below, `u`, `u'` are two families of such weights with gap `300 n_*`
(`New.Data.IsDominantWithGap`), the entries of `u` at most `5 b` in modulus, and `b = D.b`,
`n_* = New.Data.nStar D` for admissible data `D`.

These bounds for integrals of matrix coefficients of holomorphic discrete series then give the
isolation estimate `New.Data.norm_apply_one_le_of_forall_isPeak`, the last step of the proof that
products span: the mean over a circle of peaks.

## Main definitions and results

* `New.Data.holMinorsNormSq`: the squared `L²` norm `∫ |m_u|²` of `m_u` on `GInf D.E s`.
* `New.Data.integral_norm_holMinorsPi_mul_pow_le`: `∫ |m_u|²` is positive, and
  `∫ |m_u'(h)| |h| ^ (6 n_*) dh ≤ b ^ n_* ∫ |m_u|²`.
* `New.Data.integrable_mul_holMinorsPi`: a continuous function of growth at most
  `C |h| ^ (6 n_*)` is integrable against `m_u'`, with integral at most `C b ^ n_* ∫ |m_u|²`.
* `New.Data.integrable_holMinorsPi`: `m_u` is integrable; the bound on its entries is not needed.
* `New.Data.norm_apply_one_le_of_forall_isPeak`: let a bounded function `K₀` be close, for every
  peak of a holomorphic `F`, to a holomorphic `K` whose weighted integral against the translate of
  `F` vanishes. Then `K₀ 1` is small.

Notions from other files:
* `New.GInf`: the archimedean unitary group G_∞ for signs s: one copy of the complex unitary group
  U(diag s) for each infinite place of E.
* `New.IsPosFirstOrder`: the order o has distinct values and puts every index of sign +1 before
  every index of sign −1.

## Relation to the literature

See `New.OneLift.ComparisonOperator.ProductsSpan` and
`New.OneLift.ComparisonOperator.ThetaKernelEstimates` for related work.
-/

@[expose] public section

section Isolation

open MeasureTheory Matrix Norms.L2Operator Finset Fintype AddCircle NumberField

namespace New.Rows

/-- A point of the archimedean unitary group has operator norm at least `1` at every place, so the
largest of these norms is at least `1`. -/
@[bound] theorem one_le_maxOpNorm {E n : Type} [Field E] [NumberField E] [Fintype n]
    [DecidableEq n] [Nonempty n] {s : n → ℤˣ} (h : GInf E s) : 1 ≤ maxOpNorm h := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  exact (U.one_le_norm (h w)).trans (norm_le_pi_norm (fun w ↦ (h w : Matrix n n ℂ)) w)

end New.Rows

namespace New.Data

open Rows DiscreteSeries

/-- Let `D` be admissible data, with weight `b = D.b` and rank step `t = D.t`; in such data `b` is
very large against `t`. For natural numbers `n ≤ t` and `L ≤ 10 b + t`, the constant
`8 (2000 (n + L + 1)⁶) ^ (2 n²) 2 ^ (10 n³)` of `New.integral_tail_le` is at most
`2 ^ (13 t³) b ^ (14 t²)`. -/
lemma eight_mul_pow_mul_two_pow_le {P : Parameters} (D : Data P) {n L : ℕ} (hn : n ≤ D.t)
    (hL : (L : ℝ) ≤ 2 * (5 * D.b) + D.t) :
    (8 * (2000 * (n + L + 1) ^ 6) ^ (2 * n ^ 2) * 2 ^ (10 * n ^ 3) : ℝ) ≤
      2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2) := by
  -- `le_of_hasLogBound` compares the logarithms of both sides: `b` is huge against `t`.
  have hbase : (2000 * (n + L + 1) ^ 6 : ℝ) ≤ D.b ^ 7 := by
    grw [hL, hn]
    exact D.le_of_hasLogBound
  have hb : 1 ≤ D.b ^ 7 := D.le_of_hasLogBound
  calc _ ≤ 2 ^ (3 * 1) * (D.b ^ 7) ^ (2 * n ^ 2) * 2 ^ (10 * n ^ 3) := by grw [hbase]; norm_num
    _ ≤ 2 ^ (3 * D.t ^ 3) * (D.b ^ 7) ^ (2 * D.t ^ 2) * 2 ^ (10 * D.t ^ 3) := by
        gcongr
        exacts [one_le_two, Nat.one_le_pow _ _ D.t_odd.pos, one_le_two]
    _ = _ := by ring

/-- Let `D` be admissible data, with weight `b = D.b`, rank step `t = D.t`, number `f = D.f` of
infinite places and `n_* = nStar D = 2 f t³`. Then the tail bound `B = 2 ^ (13 t³) b ^ (14 t²)` of
`integrable_tail_and_integral_le` satisfies `2 ^ (6 n_*) B ^ f ≤ b ^ n_*`. -/
lemma two_pow_mul_pow_f_le_b_pow_nStar {P : Parameters} (D : Data P) :
    2 ^ (6 * nStar D) * (2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2)) ^ D.f ≤ D.b ^ nStar D := by
  have hb : 1 ≤ D.b := D.le_of_hasLogBound
  have hb_large : 2 ^ 25 ≤ D.b := D.le_of_hasLogBound
  have ht : 14 ≤ D.t := D.nat_le_of_hasLogBound
  calc _ = (2 ^ 25) ^ (D.f * D.t ^ 3) * D.b ^ (D.f * (14 * D.t ^ 2)) := by
        rw [← pow_mul]
        ring
    _ ≤ D.b ^ (D.f * D.t ^ 3) * D.b ^ (D.f * (D.t * D.t ^ 2)) := by gcongr
    _ = _ := by ring

/-- The squared `L²` norm of the archimedean matrix coefficient `holMinorsPi s u` over the
archimedean unitary group `GInf D.E s` (for weights `u` with large gap, this equals the inverse
product of the formal degrees of the placewise holomorphic discrete series). -/
noncomputable abbrev holMinorsNormSq {P : Parameters} (D : Data P) {n : Type} [Fintype n]
    [DecidableEq n] (s : n → ℤˣ) (u : D.Φ → n → ℤ) : ℝ :=
  ∫ h : GInf D.E s, ‖holMinorsPi s u h‖ ^ 2

variable {P : Parameters} {D : Data P} {n : Type} [Fintype n]
  {s : n → ℤˣ} {o : n → ℤ} {u u' : D.Φ → n → ℤ}

attribute [fun_prop] IsHolOfWeight IsHolOfWeight.continuous

/-- For admissible data `D` and rank `n ≤ t = D.t` we have `2 n³ ≤ n_*`,
where `n_* = nStar D = 2 f t³`, since there are `f ≥ 1` infinite places. -/
lemma two_mul_card_pow_three_le_nStar (h_rank : card n ≤ D.t) : 2 * card n ^ 3 ≤ nStar D :=
  (by gcongr : 2 * card n ^ 3 ≤ 2 * D.t ^ 3).trans (Nat.le_mul_of_pos_left _ card_pos)

variable [Nonempty n]

/-- In rank `n ≥ 1` the order of decay `10 n³` exceeds `8 n²`, the threshold for integrability on
`U(diag s)`. -/
lemma eight_mul_card_sq_lt : 8 * card n ^ 2 < 10 * card n ^ 3 := by
  linarith [Nat.pow_le_pow_right (card_pos (α := n)) (Nat.le_succ 2),
    Nat.pow_pos (n := 2) (card_pos (α := n))]

variable [DecidableEq n]

omit [Nonempty n] in
/-- For rank `n ≤ t = D.t` let the order `o` put the signs `+1` first, and let the weight `v` be
dominant within each sign block, with gap `300 n_*` between the blocks, `n_* = nStar D`. Let
`2 ρ = twoRho (-o) ⊤`, with entries `#{j | o i < o j} - #{j | o j < o i}`. Then
`l = 2 v + 2 ρ = HCParam.ofHolWeight s o v` is a doubled Harish-Chandra parameter of gap
`500 n³ + 8 n_*`, and its discrete series coefficient `dsCoeff` is `holMinors s v`: the quotient
`m_{v+c} / m_c` of products of principal minors, where `c i = 2 ∑ |v j|` at a sign `+1` and
`c i = 0` otherwise. -/
lemma hasLargeGap_and_dsCoeff_eq_holMinors (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    {v : n → ℤ} (hv_dom : IsKDominant s o v) (hv_gap : HasHolGap s v (300 * nStar D)) :
    let l := HCParam.ofHolWeight s o v
    l.HasLargeGap (8 * nStar D) ∧ ∀ g : USign s, l.dsCoeff g = holMinors s v g := by
  have hgap : 500 * card n ^ 3 + 8 * nStar D + card n + 1 < 300 * nStar D := by
    linarith [two_mul_card_pow_three_le_nStar h_rank, Nat.le_self_pow three_ne_zero (card n),
      D.nStar_pos]
  exact dsCoeff_eq_holMinors ho (8 * nStar D) (300 * nStar D) v hv_dom hv_gap hgap

/-- Let `D` be admissible data, `b = D.b`, `t = D.t`, and let the rank satisfy `1 ≤ n ≤ t`. For an
integer function `o` on the indices let `2 ρ = twoRho (-o) ⊤`, with entries
`#{j | o i < o j} - #{j | o j < o i}`. Let `l = 2 v + 2 ρ = HCParam.ofHolWeight s o v` be a doubled
Harish-Chandra parameter of gap `500 n³ + gap`, with `|v i| ≤ 5 b` for all `i`. Then the tail
`deg(l) (2 / ‖g‖) ^ (10 n³)`, with `deg` the formal degree, is integrable on `U(diag s)`, with
integral at most `2 ^ (13 t³) b ^ (14 t²)`. -/
lemma integrable_tail_and_integral_le (h_rank : card n ≤ D.t) {v : n → ℤ} {l : HCParam s}
    {gap : ℕ} (hl : l = HCParam.ofHolWeight s o v) (hl_gap : l.HasLargeGap gap)
    (hv_le : ∀ i : n, |(v i : ℝ)| ≤ 5 * D.b) :
    let tail (g : USign s) : ℝ := l.formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ (10 * card n ^ 3)
    Integrable tail ∧ ∫ g : USign s, tail g ≤ 2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2) := by
  intro tail
  let L : ℕ := 2 * ⌊5 * D.b⌋₊ + card n
  have hl_le (i : n) : |l i| ≤ L := by
    have hv_floor : (v i).natAbs ≤ ⌊5 * D.b⌋₊ := Nat.le_floor (by simpa using hv_le i)
    have hρ : |twoRho (-o) ⊤ i| ≤ card n := abs_twoRho_le ⊤ i (-o)
    calc |l i| = |2 * v i + twoRho (-o) ⊤ i| := by simp [hl]
      _ ≤ 2 * (v i).natAbs + |twoRho (-o) ⊤ i| := (abs_add_le _ _).trans_eq (by simp)
      _ ≤ L := by lia
  have hL : (L : ℝ) ≤ 2 * (5 * D.b) + D.t := by
    push_cast [L]
    grw [Nat.floor_le (by positivity), h_rank]
  obtain ⟨hint, hle⟩ : Integrable tail ∧ ∫ g : USign s, tail g ≤
      8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ (10 * card n ^ 3) :=
    integral_tail_le (hg := hl_gap) hl_le (10 * card n ^ 3) eight_mul_card_sq_lt
  exact ⟨hint, hle.trans (D.eight_mul_pow_mul_two_pow_le h_rank hL)⟩

omit [Nonempty n] in
/-- Placewise Harish-Chandra parameters `HCParam.ofHolWeight s o (u τ)` have large gap
`8 * nStar D` and their discrete series coefficients agree with `holMinors s (u τ)`. -/
private lemma hasLargeGap_and_dsCoeff_eq_holMinors_pi (h_rank : card n ≤ D.t)
    (ho : IsPosFirstOrder s o) (hu : D.IsDominantWithGap s o u) :
    (∀ τ : D.Φ, (HCParam.ofHolWeight s o (u τ)).HasLargeGap (8 * nStar D)) ∧
    ∀ (τ : D.Φ) (g : USign s), (HCParam.ofHolWeight s o (u τ)).dsCoeff g = holMinors s (u τ) g :=
  forall_and.1 fun τ ↦ hasLargeGap_and_dsCoeff_eq_holMinors h_rank ho (hu.dominant τ) (hu.gap τ)

/-- In rank `1 ≤ n ≤ t = D.t` let the order `o` put the signs `+1` first, and let the weights `u' τ`
be dominant within each sign block, with gap `300 n_*` between the blocks (`IsDominantWithGap`),
`n_* = nStar D`. Then `|m_u'(h)| |h| ^ (6 n_*) ≤ 2 ^ (6 n_*) ∏_τ (2 / ‖h τ‖) ^ (10 n³)` for `h` in
the archimedean group `GInf D.E s`. Here `τ` runs over the infinite places,
`m_u' = holMinorsPi s u'` is the product over `τ` of the quotients of minors `holMinors s (u' τ)`,
and `|h| = maxOpNorm h` is the largest of the operator norms `‖h τ‖`. -/
lemma norm_holMinorsPi_mul_pow_le (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu' : D.IsDominantWithGap s o u') (h : GInf D.E s) :
    ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D) ≤
      2 ^ (6 * nStar D) * ∏ τ : D.Φ, (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3) := by
  -- Use `6 n_*` more powers of decay at a place `a` of largest norm.
  obtain ⟨a, ha⟩ : ∃ a : D.Φ, ‖(h a : Matrix n n ℂ)‖ = maxOpNorm h := (IsGreatest.pi_norm _).1
  have ha_ne : ‖(h a : Matrix n n ℂ)‖ ≠ 0 := (one_pos.trans_le (U.one_le_norm (h a))).ne'
  have hparam := hasLargeGap_and_dsCoeff_eq_holMinors_pi h_rank ho hu'
  have hdecay (τ : D.Φ) : ‖holMinors s (u' τ) (h τ)‖ ≤
      (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3 + if τ = a then 6 * nStar D else 0) := by
    rw [← hparam.2 τ]
    exact norm_dsCoeff_le_pow (hparam.1 τ) (by lia) (h τ)
  calc ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D)
      ≤ (∏ τ, (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3 + if τ = a then 6 * nStar D else 0)) *
          ‖(h a : Matrix n n ℂ)‖ ^ (6 * nStar D) := by
        grw [holMinorsPi, norm_prod, hdecay, ha]
    _ = (∏ τ, (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3)) *
          (2 / ‖(h a : Matrix n n ℂ)‖ * ‖(h a : Matrix n n ℂ)‖) ^ (6 * nStar D) := by
        simp only [pow_add, prod_mul_distrib, pow_ite, pow_zero, Fintype.prod_ite_eq', mul_pow,
          mul_assoc]
    _ = _ := by rw [div_mul_cancel₀ _ ha_ne, mul_comm]

/-- In rank `1 ≤ n ≤ t = D.t` let the order `o` put the signs `+1` first, and let the weights `u τ`
be dominant within each sign block, with gap `300 n_*` between the blocks (`IsDominantWithGap`),
`n_* = nStar D`. Then `|m_u(h)| |h| ^ (6 n_*)` is integrable on `GInf D.E s`, the product of the
groups `U(diag s)` over the infinite places `τ` of `D.E`. Here `m_u = holMinorsPi s u` is the
product over `τ` of the quotients of minors `holMinors s (u τ)` of weight `u τ`, and
`|h| = maxOpNorm h` is the largest of the operator norms `‖h τ‖`. -/
lemma integrable_norm_holMinorsPi_mul_pow (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu : D.IsDominantWithGap s o u) :
    Integrable fun h : GInf D.E s ↦ ‖holMinorsPi s u h‖ * maxOpNorm h ^ (6 * nStar D) := by
  have hcont : Continuous (holMinorsPi s u) :=
    (isHolOfWeight_holMinorsPi ho hu.dominant).continuous
  have hdom_int : Integrable fun h : GInf D.E s ↦
      2 ^ (6 * nStar D) * ∏ τ : D.Φ, (2 / ‖(h τ : Matrix n n ℂ)‖) ^ (10 * card n ^ 3) :=
    (Integrable.fintype_prod fun _ ↦ integrable_two_div_norm_pow eight_mul_card_sq_lt).const_mul _
  exact hdom_int.mono' (by fun_prop) (.of_forall fun h ↦ by
    simpa [abs_of_nonneg] using norm_holMinorsPi_mul_pow_le h_rank ho hu h)

omit [Nonempty n] in
/-- If the factor `holMinors s (u τ)` of `m_u = holMinorsPi s u` is the discrete series coefficient
of parameter `l τ` at every infinite place `τ`, then `∫ |m_u|²` is the inverse of the product of
the formal degrees of the `l τ`. -/
lemma integral_norm_holMinorsPi_sq_eq_inv_prod {l : D.Φ → HCParam s}
    (hl_coeff : ∀ (τ : D.Φ) (g : USign s), (l τ).dsCoeff g = holMinors s (u τ) g) :
    D.holMinorsNormSq s u = (∏ τ : D.Φ, (l τ).formalDegree)⁻¹ := by
  simp [holMinorsNormSq, holMinorsPi, HCParam.formalDegree, prod_pow,
    ← integral_fintype_prod_volume_eq_prod, hl_coeff]

/-- In rank `1 ≤ n ≤ t = D.t` let the order `o` put the signs `+1` first, and let the weights `u τ`
be dominant within each sign block, with gap `300 n_*` between the blocks (`IsDominantWithGap`).
Then `∫ |m_u|² > 0`, with the integral over `GInf D.E s`, the product of the groups `U(diag s)` over
the infinite places `τ` of `D.E`. Here `m_u = holMinorsPi s u` is the product over `τ` of the
quotients of minors `holMinors s (u τ)` of weight `u τ`. -/
lemma integral_norm_holMinorsPi_sq_pos (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu : D.IsDominantWithGap s o u) :
    0 < D.holMinorsNormSq s u := by
  obtain ⟨hl_gap, hl_coeff⟩ := hasLargeGap_and_dsCoeff_eq_holMinors_pi h_rank ho hu
  simpa only [integral_norm_holMinorsPi_sq_eq_inv_prod hl_coeff, inv_pos] using
    (prod_pos fun τ _ ↦ formalDegree_pos (hl_gap τ))

/-- Let `D` be admissible data, `b = D.b`, `t = D.t`, `n_* = nStar D`, and let the rank satisfy
`1 ≤ n ≤ t`. Let the order `o` put the signs `+1` first. Let the weights `u τ`, `u' τ` at the
infinite places `τ` be dominant within each sign block, with gap `300 n_*` between the blocks
(`IsDominantWithGap`), and let `u` have entries of modulus at most `5 b`. Write
`m_u = holMinorsPi s u` for the product of quotients of minors of weight `u`, and
`|h| = maxOpNorm h` for the largest operator norm of `h` at a place. Then `∫ |m_u|² > 0`, and
`|m_u'(h)| |h| ^ (6 n_*)` is integrable with integral at most `b ^ n_* ∫ |m_u|²`. -/
theorem integral_norm_holMinorsPi_mul_pow_le (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu : D.IsDominantWithGap s o u) (hu' : D.IsDominantWithGap s o u')
    (hu_le : ∀ (τ : D.Φ) (i : n), |(u τ i : ℝ)| ≤ 5 * D.b) :
    0 < D.holMinorsNormSq s u ∧
    Integrable (fun h : GInf D.E s ↦ ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D)) ∧
    ∫ h : GInf D.E s, ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D) ≤
      D.b ^ nStar D * D.holMinorsNormSq s u := by
  have hI_pos : 0 < D.holMinorsNormSq s u :=
    integral_norm_holMinorsPi_sq_pos h_rank ho hu
  have hint := integrable_norm_holMinorsPi_mul_pow h_rank ho hu'
  refine ⟨hI_pos, hint, ?_⟩
  -- At each place the factors of `m_u` and `m_u'` are discrete series coefficients. So the
  -- integrand is at most `2 ^ (6 n_*) ∫ |m_u|²` times a product of tails
  -- `deg * (2 / ‖g‖) ^ (10 n³)`; the formal degrees are those of `u`, with product `(∫ |m_u|²)⁻¹`.
  obtain ⟨hl_gap, hl_coeff⟩ := hasLargeGap_and_dsCoeff_eq_holMinors_pi h_rank ho hu
  let tail (τ : D.Φ) (g : USign s) : ℝ :=
    (HCParam.ofHolWeight s o (u τ)).formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ (10 * card n ^ 3)
  obtain ⟨htail_int, htail_le⟩ : (∀ τ : D.Φ, Integrable (tail τ)) ∧
      ∀ τ : D.Φ, ∫ g, tail τ g ≤ 2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2) :=
    forall_and.1 fun τ ↦ integrable_tail_and_integral_le h_rank rfl (hl_gap τ) (hu_le τ)
  have hI : D.holMinorsNormSq s u =
      (∏ τ, (HCParam.ofHolWeight s o (u τ)).formalDegree)⁻¹ :=
    integral_norm_holMinorsPi_sq_eq_inv_prod hl_coeff
  have hdeg_pos (τ : D.Φ) : 0 < (HCParam.ofHolWeight s o (u τ)).formalDegree :=
    formalDegree_pos (hl_gap τ)
  have hbound (h : GInf D.E s) : ‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D) ≤
      2 ^ (6 * nStar D) * D.holMinorsNormSq s u * ∏ τ, tail τ (h τ) := by
    rw [hI, prod_mul_distrib, mul_assoc, inv_mul_cancel_left₀ (prod_pos fun τ _ ↦ hdeg_pos τ).ne']
    exact norm_holMinorsPi_mul_pow_le h_rank ho hu' h
  calc _ ≤ ∫ h : GInf D.E s,
          2 ^ (6 * nStar D) * D.holMinorsNormSq s u * ∏ τ, tail τ (h τ) :=
        integral_mono hint ((Integrable.fintype_prod htail_int).const_mul _) hbound
    _ = 2 ^ (6 * nStar D) * (∏ τ, ∫ g, tail τ g) * D.holMinorsNormSq s u := by
        rw [integral_const_mul, integral_fintype_prod_volume_eq_prod, mul_right_comm]
    _ ≤ 2 ^ (6 * nStar D) * (∏ _τ : D.Φ, 2 ^ (13 * D.t ^ 3) * D.b ^ (14 * D.t ^ 2)) *
          D.holMinorsNormSq s u := by
        gcongr with τ
        exacts [fun τ _ ↦ integral_nonneg fun g ↦ mul_nonneg (hdeg_pos τ).le (by positivity),
          htail_le τ]
    _ ≤ D.b ^ nStar D * D.holMinorsNormSq s u := by
        grw [prod_const, card_univ, D.two_pow_mul_pow_f_le_b_pow_nStar]

/-- Let `D` be admissible data (`Data P`), `b = D.b`, `t = D.t`, `n_* = nStar D`, and let the index
type `n` be nonempty with `card n ≤ t`. Let `s` be signs and let the order `o` put the indices of
sign `+1` first. Let the weights `u`, `u'` be dominant within each sign block, with gap `300 n_*`
between the blocks (`IsDominantWithGap`), and let the entries of `u` be at most `5 b` in modulus.
Write `m_u = holMinorsPi s u` and `|h| = maxOpNorm h` for `h` in `GInf D.E s`. If `A` is continuous
on `GInf D.E s` and `|A h| ≤ C |h| ^ (6 n_*)`, then `A m_u'` is integrable and
`|∫ A m_u'| ≤ C b ^ n_* ∫ |m_u|²`. -/
theorem integrable_mul_holMinorsPi (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu : D.IsDominantWithGap s o u) (hu' : D.IsDominantWithGap s o u')
    (hu_le : ∀ (τ : D.Φ) (i : n), |(u τ i : ℝ)| ≤ 5 * D.b)
    {A : GInf D.E s → ℂ} {C : ℝ} (hA : Continuous A)
    (hA_le : ∀ h : GInf D.E s, ‖A h‖ ≤ C * maxOpNorm h ^ (6 * nStar D)) :
    Integrable (A * holMinorsPi s u') ∧
    ‖∫ h : GInf D.E s, A h * holMinorsPi s u' h‖ ≤
      C * D.b ^ nStar D * D.holMinorsNormSq s u := by
  obtain ⟨-, hint, hle⟩ :=
    integral_norm_holMinorsPi_mul_pow_le h_rank ho hu hu' hu_le
  have hC : 0 ≤ C := by simpa [maxOpNorm] using (norm_nonneg _).trans (hA_le 1)
  have hcont : Continuous (holMinorsPi s u') :=
    (isHolOfWeight_holMinorsPi ho hu'.dominant).continuous
  have hbound (h : GInf D.E s) : ‖A h * holMinorsPi s u' h‖ ≤
      C * (‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D)) := by
    grw [norm_mul, hA_le, mul_assoc, mul_comm (maxOpNorm h ^ _)]
  refine ⟨(hint.const_mul C).mono' (by fun_prop) (.of_forall hbound), ?_⟩
  calc _ ≤ ∫ h : GInf D.E s, C * (‖holMinorsPi s u' h‖ * maxOpNorm h ^ (6 * nStar D)) :=
        norm_integral_le_of_norm_le (hint.const_mul C) (.of_forall hbound)
    _ ≤ _ := by grw [integral_const_mul, hle, mul_assoc]

/-- Let `D : Data P`, `t = D.t`, `n_* = nStar D`, and let the rank satisfy `1 ≤ n ≤ t`. Let the
order `o` put the signs `+1` first, and let the weights `u τ` be dominant within each sign block,
with gap `300 n_*` between the blocks (`IsDominantWithGap`). Then `holMinorsPi s u`, the product of
quotients of minors of weight `u`, is integrable. -/
theorem integrable_holMinorsPi (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu : D.IsDominantWithGap s o u) :
    Integrable (holMinorsPi s u) := by
  have hbound (h : GInf D.E s) :
      ‖holMinorsPi s u h‖ ≤ ‖holMinorsPi s u h‖ * maxOpNorm h ^ (6 * nStar D) :=
    le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (one_le_maxOpNorm h))
  exact (integrable_norm_holMinorsPi_mul_pow h_rank ho hu).mono'
    (isHolOfWeight_holMinorsPi ho hu.dominant).continuous.aestronglyMeasurable (.of_forall hbound)

/-- Let `D` be admissible data, `b = D.b`, `t = D.t`, `n_* = nStar D`, and let the rank satisfy
`1 ≤ n ≤ t`. Let the order `o` put the signs `+1` first, let the weights `u`, `u'` be dominant
within each sign block, with gap `300 n_*` between the blocks (`IsDominantWithGap`), the entries of
`u` at most `5 b` in modulus. Write `m_u = holMinorsPi s u` and `|h| = maxOpNorm h`. Let `W`, `K`,
`K'` be continuous, `|W| ≤ M`, and `K`, `K'` both within `δ |h| ^ (6 n_*)` of a function `K₀`. If
`∫ W K' m_u' = 0` and `K m_u' W` is integrable, then `|∫ K m_u' W| ≤ 2 δ M b ^ n_* ∫ |m_u|²`. -/
lemma norm_integral_mul_holMinorsPi_mul_le (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu : D.IsDominantWithGap s o u) (hu' : D.IsDominantWithGap s o u')
    (hu_le : ∀ (τ : D.Φ) (i : n), |(u τ i : ℝ)| ≤ 5 * D.b)
    {W K K' K₀ : GInf D.E s → ℂ} {M δ : ℝ} (hW : Continuous W) (hK : Continuous K)
    (hK' : Continuous K') (hW_le : ∀ h : GInf D.E s, ‖W h‖ ≤ M)
    (hK_close : ∀ h : GInf D.E s, ‖K h - K₀ h‖ ≤ δ * maxOpNorm h ^ (6 * nStar D))
    (hK'_close : ∀ h : GInf D.E s, ‖K' h - K₀ h‖ ≤ δ * maxOpNorm h ^ (6 * nStar D))
    (h_orth : ∫ h : GInf D.E s, W h * K' h * holMinorsPi s u' h = 0)
    (h_int : Integrable fun h : GInf D.E s ↦ (K * holMinorsPi s u') h * W h) :
    ‖∫ h : GInf D.E s, (K * holMinorsPi s u') h * W h‖ ≤
      2 * δ * M * D.b ^ nStar D * D.holMinorsNormSq s u := by
  -- Orthogonality lets us replace `K` by the small function `K - K'`.
  have hM : 0 ≤ M := (norm_nonneg _).trans (hW_le 1)
  have hdiff_le (h : GInf D.E s) :
      ‖(W * (K - K')) h‖ ≤ 2 * δ * M * maxOpNorm h ^ (6 * nStar D) :=
    calc ‖W h * (K h - K' h)‖ ≤ M * (‖K h - K₀ h‖ + ‖K' h - K₀ h‖) := by
          grw [norm_mul, hW_le, norm_sub_le_norm_sub_add_norm_sub _ (K₀ h), norm_sub_rev (K₀ h)]
      _ ≤ M * (δ * maxOpNorm h ^ (6 * nStar D) + δ * maxOpNorm h ^ (6 * nStar D)) := by
          grw [hK_close, hK'_close]
      _ = _ := by ring
  obtain ⟨hdiff_int, _⟩ : Integrable (W * (K - K') * holMinorsPi s u') ∧
      ‖∫ h, (W * (K - K')) h * holMinorsPi s u' h‖ ≤
        2 * δ * M * D.b ^ nStar D * D.holMinorsNormSq s u :=
    integrable_mul_holMinorsPi h_rank ho hu hu' hu_le
      (hW.mul (hK.sub hK')) hdiff_le
  have hsub : ∫ h, (K * holMinorsPi s u') h * W h - (W * (K - K') * holMinorsPi s u') h = 0 :=
    (integral_congr_ae (.of_forall fun h ↦ by simp; ring)).trans h_orth
  rw [integral_sub h_int hdiff_int, sub_eq_zero] at hsub
  rwa [hsub]

omit [Nonempty n] in
/-- Let the order `o` put the signs `+1` first, let `u` be dominant within each sign block, write
`m_u = holMinorsPi s u`, and let `f` be holomorphic of weight `u`: it extends analytically to
products with `o`-triangular matrices, on which it transforms by the character `u`. Let `W θ` be a
family of functions on the group whose mean over the circle is the conjugate of `c m_u`, with
`c ≠ 0`. If `f(h) W θ h` is jointly integrable and `|∫ f W θ| ≤ B` whenever this integral converges,
then `(∫ |m_u|²) |f 1| |c| ≤ B`. -/
lemma integral_mul_norm_apply_one_mul_le (ho : IsPosFirstOrder s o)
    (hu_dom : ∀ τ : D.Φ, IsKDominant s o (u τ)) {f : GInf D.E s → ℂ} (hf : IsHolOfWeight s o u f)
    {W : UnitAddCircle → GInf D.E s → ℂ} {c : ℂ} {B : ℝ} (hc : c ≠ 0)
    (hW_mean : ∀ h : GInf D.E s,
      ∫ θ : UnitAddCircle, W θ h = starRingEnd ℂ (holMinorsPi s u h * c))
    (h_int : Integrable (Function.uncurry fun (θ : UnitAddCircle) (h : GInf D.E s) ↦ f h * W θ h)
      (volume.prod volume))
    (h_le : ∀ θ : UnitAddCircle, Integrable (fun h : GInf D.E s ↦ f h * W θ h) →
      ‖∫ h : GInf D.E s, f h * W θ h‖ ≤ B) :
    D.holMinorsNormSq s u * ‖f 1‖ * ‖c‖ ≤ B := by
  -- Exchange the integrals over `θ` and `h`, then use the reproducing formula for `f`.
  have hI_nonneg : 0 ≤ D.holMinorsNormSq s u := integral_nonneg fun h ↦ sq_nonneg _
  let A (h : GInf D.E s) : ℂ := f h * starRingEnd ℂ (holMinorsPi s u h)
  have hA (h : GInf D.E s) : ∫ θ, f h * W θ h = A h * starRingEnd ℂ c := by
    rw [integral_const_mul, hW_mean, map_mul, ← mul_assoc]
  have hA_int : Integrable A := by
    simpa [hA, integrable_mul_const_iff, hc] using h_int.integral_prod_right
  have hrepr : ∫ h, A h = D.holMinorsNormSq s u * f 1 := by
    simpa [A] using hf.integral_mul_conj_holMinorsPi ho hu_dom hA_int
  calc _ = ‖∫ h, ∫ θ, f h * W θ h‖ := by
        simp [hA, integral_mul_const, hrepr, abs_of_nonneg hI_nonneg]
    _ = ‖∫ θ, ∫ h, f h * W θ h‖ := by rw [integral_integral_swap h_int]
    _ ≤ B * (volume : Measure UnitAddCircle).real .univ :=
        norm_integral_le_of_norm_le_const (h_int.prod_right_ae.mono h_le)
    _ = B := by simp [Measure.real]

/-- Given a bounded function `K₀` and a family `K θ` of holomorphic functions of weight `u - u'`
within `δ * maxOpNorm h ^ (6 * nStar D)` of `K₀`, together with a continuous family `W θ` bounded
by `2 * ‖c‖` (with `c ≠ 0`) whose circle mean is `conj (holMinorsPi s u h * c)` and which is
orthogonal to `K θ * holMinorsPi s u'`, we have `‖K₀ 1‖ ≤ (4 * D.b ^ nStar D + 1) * δ`. -/
private lemma norm_apply_one_le_of_circleMean_and_orth (h_rank : card n ≤ D.t)
    (ho : IsPosFirstOrder s o) (hu : D.IsDominantWithGap s o u) (hu' : D.IsDominantWithGap s o u')
    (hu_le : ∀ (τ : D.Φ) (i : n), |(u τ i : ℝ)| ≤ 5 * D.b)
    {K₀ : GInf D.E s → ℂ} {K : UnitAddCircle → GInf D.E s → ℂ}
    {W : UnitAddCircle → GInf D.E s → ℂ} {c : ℂ} {C δ : ℝ}
    (hc : c ≠ 0) (hK₀_le : ∀ h : GInf D.E s, ‖K₀ h‖ ≤ C)
    (hK_hol : ∀ θ, IsHolOfWeight s o (u - u') (K θ))
    (hK_close : ∀ θ h, ‖K θ h - K₀ h‖ ≤ δ * maxOpNorm h ^ (6 * nStar D))
    (hW_cont : Continuous W.uncurry)
    (hW_orth : ∀ θ, ∫ h, W θ h * K θ h * holMinorsPi s u' h = 0)
    (hW_mean : ∀ h, ∫ θ, W θ h = starRingEnd ℂ (holMinorsPi s u h * c))
    (hW_le : ∀ θ h, ‖W θ h‖ ≤ 2 * ‖c‖) :
    ‖K₀ 1‖ ≤ (4 * D.b ^ nStar D + 1) * δ := by
  have hI_pos : 0 < D.holMinorsNormSq s u :=
    integral_norm_holMinorsPi_sq_pos h_rank ho hu
  have hK_le (h : GInf D.E s) : ‖K 0 h‖ ≤ (C + δ) * maxOpNorm h ^ (6 * nStar D) := by
    grw [norm_le_insert' _ (K₀ h), hK_close, hK₀_le, add_mul,
      ← le_mul_of_one_le_right ((norm_nonneg _).trans (hK₀_le h))
        (one_le_pow₀ (one_le_maxOpNorm h))]
  have hK_int : Integrable (K 0 * holMinorsPi s u') :=
    (integrable_mul_holMinorsPi h_rank ho hu hu' hu_le
      (hK_hol 0).continuous hK_le).1
  have hprod_int : Integrable
      (Function.uncurry fun θ h ↦ (K 0 * holMinorsPi s u') h * W θ h) (volume.prod volume) :=
    (hK_int.comp_snd volume).mul_bdd (g := W.uncurry) hW_cont.aestronglyMeasurable
      (.of_forall fun x ↦ hW_le x.1 x.2)
  have hslice (θ : UnitAddCircle) (hθ : Integrable fun h ↦ (K 0 * holMinorsPi s u') h * W θ h) :
      ‖∫ h, (K 0 * holMinorsPi s u') h * W θ h‖ ≤
        2 * δ * (2 * ‖c‖) * D.b ^ nStar D * D.holMinorsNormSq s u :=
    norm_integral_mul_holMinorsPi_mul_le h_rank ho hu hu' hu_le
      (hW_cont.comp (continuous_const.prodMk continuous_id)) (hK_hol 0).continuous
      (hK_hol θ).continuous (hW_le θ) (hK_close 0) (hK_close θ) (hW_orth θ) hθ
  -- `K 0 * m_u'` is holomorphic of weight `u`, and its value at `1` is `K 0 1`.
  have hhol : IsHolOfWeight s o u (K 0 * holMinorsPi s u') := by
    simpa using (hK_hol 0).mul ho.1 (isHolOfWeight_holMinorsPi ho hu'.dominant)
  have h_le : D.holMinorsNormSq s u * ‖K 0 1‖ * ‖c‖ ≤
      2 * δ * (2 * ‖c‖) * D.b ^ nStar D * D.holMinorsNormSq s u := by
    simpa using
      integral_mul_norm_apply_one_mul_le ho hu.dominant hhol hc hW_mean hprod_int hslice
  have hK_one : ‖K 0 1‖ ≤ 4 * δ * D.b ^ nStar D :=
    le_of_mul_le_mul_right (by linarith) (mul_pos hI_pos (norm_pos_iff.2 hc))
  have hK_diff : ‖K 0 1 - K₀ 1‖ ≤ δ := by simpa [maxOpNorm] using hK_close 0 1
  linarith [norm_le_insert (K 0 1) (K₀ 1)]

/-- Let `D` be admissible data (`Data`), of which only these are used: the CM field `E = D.E`, the
set `D.Φ` of its `f` infinite places `τ`, the number `t = D.t`, the weight `b = D.b`, which is very
large against `t`, and `n_* = nStar D = 2 f t³`. For signs `s` on `n` indices, `1 ≤ n ≤ t`, the
group `GInf D.E s` is the product of the groups `U(diag s)` over `τ`, with its Haar measure `dh`,
and `G D.E s` is its product with the finite adelic unitary group. Let the order `o` put the signs
`+1` first. Let the weights `u τ`, `u' τ` be dominant within each sign block, with entries at the
sign `-1` larger by at least `300 n_*` than those at the sign `+1` (`IsDominantWithGap`), and let
`u` have entries of modulus at most `5 b`. Write `m_u' = holMinorsPi s u'` for the product over `τ`
of the quotients of principal minors `holMinors s (u' τ)`, and `|h| = maxOpNorm h` for the largest
operator norm of `h` at a place.

Let `F` on `G D.E s` be continuous and holomorphic of weight `u` in the archimedean variable, with a
peak `z` (`F` is bounded and `|F z|` exceeds half of `sup |F|`), and let `K₀` be bounded. Suppose
that at every peak `x` we have `∫ conj F(x h) K(h) m_u'(h) dh = 0` for some `K` that is holomorphic
of weight `u - u'` and has `|K h - K₀ h| ≤ δ |h| ^ (6 n_*)`. Then `|K₀ 1| ≤ (4 b ^ n_* + 1) δ`. -/
theorem norm_apply_one_le_of_forall_isPeak (h_rank : card n ≤ D.t) (ho : IsPosFirstOrder s o)
    (hu : D.IsDominantWithGap s o u) (hu' : D.IsDominantWithGap s o u')
    (hu_le : ∀ (τ : D.Φ) (i : n), |(u τ i : ℝ)| ≤ 5 * D.b)
    {F : New.G D.E s → ℂ} {z : New.G D.E s} {K₀ : GInf D.E s → ℂ} {C δ : ℝ}
    (hF : Continuous F) (hF_hol : IsAdelicHol o u F) (hz : IsPeak F z)
    (hK₀_le : ∀ h : GInf D.E s, ‖K₀ h‖ ≤ C)
    (h_orth : ∀ x : New.G D.E s, IsPeak F x → ∃ K : GInf D.E s → ℂ,
      IsHolOfWeight s o (u - u') K ∧
      (∀ h : GInf D.E s, ‖K h - K₀ h‖ ≤ δ * maxOpNorm h ^ (6 * nStar D)) ∧
      ∫ h : GInf D.E s, star (F (x * (h, 1))) * K h * holMinorsPi s u' h = 0) :
    ‖K₀ 1‖ ≤ (4 * D.b ^ nStar D + 1) * δ := by
  -- Rotate `z` by a circle `rot θ`: all `z * rot θ` are peaks, so `h_orth` gives functions `K θ`.
  -- Replacing `K θ` by `K 0` has a small cost, the mean over `θ` turns the translate of `F` into
  -- `F z * m_u`, and the reproducing formula evaluates the integral.
  let rot (θ : UnitAddCircle) : GInf D.E s := fun _ ↦ diagTorus s fun i ↦ θ.toCircle ^ o i
  have hpeak (θ : UnitAddCircle) : IsPeak F (z * (rot θ, 1)) := by
    have hF_rot : F (z * (rot θ, 1)) = (∏ τ, ∏ i, (↑(θ.toCircle ^ o i) : ℂ) ^ u τ i) * F z := by
      simpa [Prod.mk_one_one] using (hF_hol z).apply_mul_diagTorus 1 fun i ↦ θ.toCircle ^ o i
    exact hz.of_norm_le (by simp [hF_rot, Circle.norm_coe])
  have hK (θ : UnitAddCircle) : ∃ K : GInf D.E s → ℂ, IsHolOfWeight s o (u - u') K ∧
      (∀ h, ‖K h - K₀ h‖ ≤ δ * maxOpNorm h ^ (6 * nStar D)) ∧
      ∫ h, star (F (z * (rot θ, 1) * (h, 1))) * K h * holMinorsPi s u' h = 0 :=
    h_orth (z * (rot θ, 1)) (hpeak θ)
  choose K hK_hol hK_close hK_orth using hK
  -- `W θ` is the conjugate of the quotient of the rotated translate of `F` by the character.
  let W (θ : UnitAddCircle) (h : GInf D.E s) : ℂ :=
    starRingEnd ℂ (F (z * (rot θ * h, 1)) * ∏ τ, ∏ i, ↑((θ.toCircle ^ o i) ^ u τ i)⁻¹)
  have hW_orth (θ : UnitAddCircle) : ∫ h, W θ h * K θ h * holMinorsPi s u' h = 0 :=
    calc _ = ∫ h, star (F (z * (rot θ, 1) * (h, 1))) * K θ h * holMinorsPi s u' h *
          starRingEnd ℂ (∏ τ, ∏ i, ↑((θ.toCircle ^ o i) ^ u τ i)⁻¹) := by
          congr with h
          simp [W, mul_assoc z]
          ring
      _ = 0 := by rw [integral_mul_const, hK_orth, zero_mul]
  -- As `h ↦ F (z h)` is holomorphic of weight `u`, this quotient has circle mean `m_u * F z`.
  have hW_mean (h : GInf D.E s) : ∫ θ, W θ h = starRingEnd ℂ (holMinorsPi s u h * F z) := by
    rw [← mul_one z, ← Prod.mk_one_one, ← (hF_hol z).circle_mean_holMinorsPi ho hu.dominant h,
      integral_conj]
  have hW_le (θ : UnitAddCircle) (h : GInf D.E s) : ‖W θ h‖ ≤ 2 * ‖F z‖ := by
    simpa [W, Circle.norm_coe] using hz.norm_le (z * (rot θ * h, 1))
  exact norm_apply_one_le_of_circleMean_and_orth h_rank ho hu hu' hu_le
    hz.ne_zero hK₀_le hK_hol hK_close (by fun_prop) hW_orth hW_mean hW_le

end New.Data

end Isolation
