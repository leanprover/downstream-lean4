module

import Mathlib.Algebra.Order.Star.Int
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.RelativeWeight
import TauCeti.RingTheory.MvPolynomial.OrderAt
public import Lib.DiscreteSeries.Theta.FockDualPair

/-!
# Weights of matched pairs and uniqueness of joint harmonics in Fock space

This file studies the weights of matched pairs of the parameters `l` and `l'` of a dual pair
`T : New.FockDualPair`. It proves that the joint harmonic is unique up to a scalar, and that one of
its two weights suffices for this. Here `New.FockDualPair.IsMatchedPair` says that row `r` is
matched with column `c`.

The proof of uniqueness has three steps.
* The weights relative to the vacuum: `New.IsMatch.relWeight_eq_neg`,
  `New.IsMatch.sign_mul_relWeight_nonneg`.
* Both polarisations in a raising operator kill a highest harmonic polynomial, and a row has
  variables of one sign: `New.DiscreteSeries.polarization_eq_zero_of_isCompactPrimitive`,
  `New.DiscreteSeries.polarization_self_eq_smul_of_isCompactPrimitive`.
* Such a polynomial does not vanish at the 0-1 matrix of the matching:
  `New.IsMatch.eval_matchingPoint_ne_zero`.

## Main definitions and results

* `New.IsMatch.unique`, `New.IsJointHarmonic.exists_eq_smul_of_row_weight`: the joint harmonic is
  unique up to a scalar, and its row weight suffices for this.
* `New.IsMatch.eval_matchingPoint_ne_zero`: a pre-joint harmonic does not vanish at the point
  `New.FockDualPair.matchingPoint`, the 0-1 matrix of the matching.

Notions from other files:
* `New.HCParam.HasGap`: `l.HasGap h` says that the entries of `l = 2λ` are distinct and congruent to
  `n − 1` mod 2, where `n` is their number, and `|λ_i − λ_j| ≥ h` whenever `ε_i ≠ ε_j`.
* `New.HCParam.IsKHighest`: `x` is a `K`-highest vector of weight `ν`: each `E a a` acts on it by
  `ν a`, and it is killed by the compact raising operators, the `E a b` with `ε a = ε b` and
  `l b < l a`. The second condition alone is `New.GlModule.IsCompactPrimitive`.
* `New.HCParam.lowestKType`: for a parameter `l = 2λ`, the integer vector `λ + ρ − 2ρ_c`, which is
  the highest weight of the lowest `K`-type.
* `New.FockDualPair.IsPreJointHarmonic`: `Φ ≠ 0` is killed by the compact raising operators of the
  columns and by the Laplacians of both sides, and is `K`-highest of weight `l.lowestKType` for
  rows.
* `New.FockDualPair.relWeight`: the entry in row `r` of the lowest `K`-type for `l`, minus the
  weight of the vacuum on a row of sign `ε r`.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Theta.LocalCorrespondence` for sources.
-/

@[expose] public section

noncomputable section

section JointHarmonicUnique

open Fintype (card)

namespace New

variable {R C ι : Type} [Fintype R] [Fintype C]
  {ε : R → ℤˣ} {ε' : C → ℤˣ} {l : HCParam ε} {l' : HCParam ε'} {T : FockDualPair ε ε' ι}

/-- Every unit of `ℤ` coerces to `1` or `-1`. -/
@[local grind .] theorem DiscreteSeries.int_unit_val_eq_one_or_neg_one (x : ℤˣ) :
    (x : ℤ) = 1 ∨ (x : ℤ) = -1 :=
  Int.isUnit_iff.1 x.isUnit

open MvPolynomial Finset InnerProductSpace ComplexOrder Fischer Fock Int Units DiscreteSeries
  FockDualPair

/-- In a complex inner product space, `⟪x, x⟫` is nonnegative in the order on `ℂ`. -/
private lemma inner_self_nonneg_complex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x : E} : 0 ≤ ⟪x, x⟫_ℂ := by
  rw [← inner_self_ofReal_re, RCLike.ofReal_nonneg]
  exact inner_self_nonneg

/-! ### The weights of rows and columns relative to the vacuum -/

/-- The local lowest `K`-type agrees with Tau Ceti's `TauCeti.lowestKType`. -/
private lemma lowestKType_eq_tauCeti {n : Type} [Fintype n] {s : n → ℤˣ} (f : HCParam s) (i : n) :
    f.lowestKType i = TauCeti.lowestKType s f i := by
  simp [HCParam.lowestKType, paramAddRho, twoRho, TauCeti.lowestKType_def,
    TauCeti.paramAddRho_def, TauCeti.twoRhoOn_def]

/-- The row relative weight `T.relWeight l r` agrees with `TauCeti.fockRelWeight` after absorbing
`T.globalSign` into the column signs. -/
private lemma relWeight_eq_fockRelWeight (r : R) :
    T.relWeight l r = TauCeti.fockRelWeight ε (fun c ↦ T.globalSign * ε' c) T.rowShift l r := by
  have h_card :
      #{c : C | T.globalSign * ε r * ε' c ≠ 1} = #{c : C | ε r ≠ T.globalSign * ε' c} := by
    congr 1
    ext c
    simp only [ne_eq, ← Units.val_inj, Units.val_mul, Units.val_one]
    grind
  rw [relWeight, vacuumWeight, lowestKType_eq_tauCeti, TauCeti.fockRelWeight_def, h_card]
  ring

/-- Negating the column relative weight `T.swap.relWeight l' c` gives Tau Ceti's
`TauCeti.fockRelWeight` for the negated parameter `-l'` and shifted column shift
`card R - T.columnShift`. -/
private lemma neg_swap_relWeight_eq_fockRelWeight {h : ℕ} (hg : l'.HasGap h) (c : C) :
    -T.swap.relWeight l' c =
      TauCeti.fockRelWeight (fun d ↦ T.globalSign * ε' d) ε (card R - T.columnShift) (-l') c := by
  have h_par : Even ((-l') c + card C - 1) := by
    obtain ⟨k, hk⟩ := hg.parity c
    exact ⟨-k + (card C - 1), by simp only [Pi.neg_apply]; omega⟩
  have h_low : TauCeti.lowestKType (fun d ↦ T.globalSign * ε' d) (-l') c = -l'.lowestKType c := by
    have h1 := TauCeti.two_mul_lowestKType (fun d ↦ T.globalSign * ε' d) (l := -l')
      (neg_injective.comp hg.injective) c h_par
    have h2 := TauCeti.two_mul_lowestKType ε' hg.injective c (hg.parity c)
    have h_rho : TauCeti.twoRhoOn (-l') (fun i j ↦ T.globalSign * ε' i = T.globalSign * ε' j) c =
        TauCeti.twoRhoOn (-l') (fun i j ↦ ε' i = ε' j) c := by
      simp only [TauCeti.twoRhoOn_def, _root_.mul_right_inj]
    rw [h_rho, TauCeti.twoRhoOn_neg, TauCeti.twoRhoOn_neg, Pi.neg_apply] at h1
    rw [lowestKType_eq_tauCeti]
    omega
  have h_pred (r : R) :
      ((-T.globalSign) * ε' c * ε r ≠ 1) ↔ ¬(T.globalSign * ε' c ≠ ε r) := by
    simp only [ne_eq, not_not, ← Units.val_inj, Units.val_mul, Units.val_neg, Units.val_one]
    grind
  have h_sum : #{r : R | T.globalSign * ε' c ≠ ε r} +
      #{r : R | (-T.globalSign) * ε' c * ε r ≠ 1} = card R := by
    simpa only [Finset.card_univ, h_pred] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset R))
        (fun r ↦ T.globalSign * ε' c ≠ ε r)
  rw [relWeight, vacuumWeight, TauCeti.fockRelWeight_def, h_low]
  dsimp only [FockDualPair.swap]
  omega

/-- Matched pairs for `T` agree with `TauCeti.DiscreteSeries.IsMatchedPair` for the negated column
parameter `-l'` and signs `T.globalSign * ε'`. -/
private lemma isMatchedPair_iff_tauCeti (r : R) (c : C) :
    T.IsMatchedPair l l' r c ↔
      TauCeti.DiscreteSeries.IsMatchedPair (fun d ↦ T.globalSign * ε' d) ε T.rowShift
        (card R - T.columnShift) (-l') l c r := by
  rw [TauCeti.DiscreteSeries.isMatchedPair_iff]
  simp only [IsMatchedPair, centeredParam, TauCeti.DiscreteSeries.shiftedEntry_def, Pi.neg_apply,
    pairSign]
  refine and_congr (by omega) ?_
  have h_sign : (T.globalSign * ε r * ε' c : ℤˣ) = ε r * (T.globalSign * ε' c) := by ac_rfl
  rw [h_sign]

namespace IsMatch

variable (hm : IsMatch T l l')

include hm

/-- Package a local `IsMatch T l l'` as Tau Ceti's `DiscreteSeries.IsMatching`. -/
private lemma toTauCetiMatching :
    TauCeti.DiscreteSeries.IsMatching (500 * (card C + card R) ^ 3)
      (fun d ↦ T.globalSign * ε' d) ε T.rowShift (card R - T.columnShift) (-l') l where
  left := by
    refine ⟨neg_injective.comp hm.hasGap_column.injective, fun c ↦ ?_, fun i j hij ↦ ?_⟩
    · obtain ⟨k, hk⟩ := hm.hasGap_column.parity c
      exact ⟨-k + (card C - 1), by simp only [Pi.neg_apply]; omega⟩
    · have hij' : ε' i ≠ ε' j := fun h ↦ hij (congrArg (T.globalSign * ·) h)
      simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hm.hasGap_column.gap i j hij'
  right := by
    have hgap := hm.hasGap_row
    rw [add_comm] at hgap
    exact ⟨hgap.injective, hgap.parity, hgap.gap⟩
  right_matched_or_central r := by
    simpa only [← isMatchedPair_iff_tauCeti, TauCeti.DiscreteSeries.shiftedEntry_def] using
      hm.left r
  left_matched_or_central c := by
    have h_shift :
        |TauCeti.DiscreteSeries.shiftedEntry (card R - T.columnShift) (card R) (-l') c| =
          |T.swap.centeredParam l' c| := by
      simp only [TauCeti.DiscreteSeries.shiftedEntry_def, centeredParam, Pi.neg_apply]
      rw [← abs_neg]
      congr 1
      omega
    simpa only [← isMatchedPair_iff_tauCeti, h_shift] using hm.right c

/-- If the parameters `l` of the rows and `l'` of the columns are matched, then `l` has the gap
`500 * card R ^ 3 + A` for every `A` up to the number `card ι` of variables. -/
theorem hasLargeGap [Fintype ι] {A : ℕ} (hA : A ≤ Fintype.card ι) :
    l.HasLargeGap A := by
  -- A matching has the gap `500 * (card R + card C) ^ 3`, and `A ≤ card ι = card R * card C`.
  have card_eq : Fintype.card ι = card R * card C := by
    rw [← Fintype.card_congr T.varEquiv, Fintype.card_prod]
  have mul_le : card R * card C ≤ card R * card C ^ 2 :=
    Nat.mul_le_mul_left (card R) (Nat.le_self_pow two_ne_zero (card C))
  refine hm.hasGap_row.mono ?_
  calc gapThreshold R A
      ≤ 500 * card R ^ 3 + card R * card C ^ 2 :=
        Nat.add_le_add_left ((hA.trans_eq card_eq).trans mul_le) _
    _ ≤ 500 * (card R + card C) ^ 3 := by ring_nf; lia

/-- If `l` and `l'` match, a row is matched with at most one column. -/
theorem col_eq_of_isMatchedPair {r : R} {c d : C}
    (hc : T.IsMatchedPair l l' r c) (hd : T.IsMatchedPair l l' r d) : c = d := by
  grind [hm.hasGap_column.injective]

/-- Let `l`, `l'` match. If row `r` is matched with column `c`, then Λ_r − v_r = −(Λ'_c − v'_c),
where Λ, Λ' are the lowest `K`-types of `l`, `l'` and v, v' the weights of the vacuum `1` for the
row and the column action. -/
theorem relWeight_eq_neg {r : R} {c : C} (hrc : T.IsMatchedPair l l' r c) :
    T.relWeight l r = -T.swap.relWeight l' c := by
  rw [relWeight_eq_fockRelWeight, neg_swap_relWeight_eq_fockRelWeight hm.hasGap_column]
  exact hm.toTauCetiMatching.fockRelWeight_eq ((isMatchedPair_iff_tauCeti r c).1 hrc)

/-- Let `l`, `l'` match and let `s` be a sign. If `s` times the centred parameter
`l r - 2 * γ + card C` exceeds `card C - card R`, then `T.relWeight l r`, the weight of the lowest
`K`-type in row `r` relative to the vacuum, has the sign `s` or is zero. -/
theorem sign_mul_relWeight_nonneg (r : R) (s : ℤˣ)
    (hr : card C - card R < (s : ℤ) * T.centeredParam l r) :
    0 ≤ s * T.relWeight l r := by
  rw [relWeight_eq_fockRelWeight]
  exact hm.toTauCetiMatching.units_mul_fockRelWeight_nonneg r s (by cases card R <;> lia)
    (by simpa only [TauCeti.DiscreteSeries.shiftedEntry_def] using hr)

end IsMatch

/-! ### Highest harmonic polynomials

A compact raising operator `E a b` is the difference of two polarisations. -/

/-- Let `P` be killed by the compact raising operators of the rows for `l`, and let `ε a = ε b` and
`l b < l a`. Then the two polarisations whose difference is `E a b P` are equal: `∑ X_ac ∂_bc P`
over the columns `c` where `(b, c)` has sign `1`, and `∑ X_bc ∂_ac P` over those where it has sign
`-1`. -/
theorem DiscreteSeries.polarization_one_eq_of_lt [DecidableEq R] [DecidableEq C]
    {P : MvPolynomial ι ℂ}
    (h_prim : T.oscRows.IsCompactPrimitive l P) {a b : R} (hab : ε a = ε b) (h_lt : l b < l a) :
    T.polarization P a b 1 = T.polarization P b a (-1) := by
  have h_ne : a ≠ b := fun h ↦ h_lt.ne (congrArg l h.symm)
  have h_E : T.oscRows.E a b P = T.polarization P a b 1 - T.polarization P b a (-1) +
      (if a = b then (T.vacuumWeight (ε a) : ℂ) else 0) • P :=
    oscRows_E_eq_polarization_sub hab
  rw [h_prim a b hab h_lt, ite_eq_right h_ne, zero_smul, add_zero] at h_E
  exact sub_eq_zero.1 h_E.symm

omit [Fintype C] in
/-- If `P` is harmonic for the columns, then the sum over rows of the same sign as `a` of
its mixed derivatives in columns `c` and `d` vanishes when those variables in row `a` have
signs `1` and `-1`, respectively. This sum is the negative of the column Laplacian applied to
`P`. -/
private theorem DiscreteSeries.sum_pderiv_pderiv_eq_zero
    {P : MvPolynomial ι ℂ} (h_harm : T.swap.IsLaplaceHarmonic P) (a : R) (c d : C)
    (hc : T.varSign (a, c) = 1) (hd : T.varSign (a, d) = -1) :
    ∑ b with ε b = ε a, pderiv (T.varEquiv (b, c)) (pderiv (T.varEquiv (b, d)) P) = 0 := by
  have hcd : ε' c ≠ ε' d := by grind [pairSign, neg_units_ne_self]
  have block (b : R) : T.swap.varSign (c, b) = -1 ↔ ε b = ε a := by
    have sign_a : T.globalSign * ε' c * ε a = 1 := (mul_right_comm ..).trans hc
    simp only [pairSign, neg_mul, neg_inj]
    rw [← sign_a, _root_.mul_right_inj]
  have laplacian : T.swap.fockLaplacian c d P =
      -∑ b with ε b = ε a, pderiv (T.varEquiv (b, c)) (pderiv (T.varEquiv (b, d)) P) := by
    simpa [filter_congr fun b _ ↦ block b] using T.swap.fockLaplacian_apply_eq_neg_sum_pderiv hcd P
  exact neg_eq_zero.1 (laplacian.symm.trans (h_harm c d hcd))

omit [Fintype R] in
variable (T) in
/-- For `∂_{r, c} = pderiv (T.varEquiv (r, c))`, the sum of Fischer inner products
`⟪∂_{a, c} (∂_{a, d} P), ∂_{b, c} (∂_{b, d} P)⟫_ℂ` over columns `c` and `d` with
`T.varSign (a, c) = s` and `T.varSign (a, d) = -s`. -/
private def DiscreteSeries.polarizationInnerSum (P : MvPolynomial ι ℂ) (s : ℤˣ) (a b : R) : ℂ :=
  ∑ d with T.varSign (a, d) = -s, ∑ c with T.varSign (a, c) = s,
    ⟪pderiv (T.varEquiv (a, c)) (pderiv (T.varEquiv (a, d)) P),
      pderiv (T.varEquiv (b, c)) (pderiv (T.varEquiv (b, d)) P)⟫_ℂ

omit [Fintype R] in
/-- Changing the sign `s` to `-s` does not change `polarizationInnerSum T P s a b`. -/
private theorem DiscreteSeries.polarizationInnerSum_neg {P : MvPolynomial ι ℂ} (s : ℤˣ)
    (a b : R) :
    polarizationInnerSum T P (-s) a b = polarizationInnerSum T P s a b := by
  simp only [polarizationInnerSum, neg_neg]
  rw [sum_comm]
  refine sum_congr rfl fun d _ ↦ sum_congr rfl fun c _ ↦ ?_
  rw [pderiv_comm (T.varEquiv (a, d)), pderiv_comm (T.varEquiv (b, d))]

omit [Fintype R] in
/-- For rows `a` and `b` with `ε a = ε b`, the Fischer inner product
`⟪T.polarization P b a (-s), T.polarization P a b s⟫_ℂ` equals
`polarizationInnerSum T P s a b`. -/
private theorem DiscreteSeries.inner_polarization_eq {P : MvPolynomial ι ℂ} (s : ℤˣ)
    {a b : R} (hab : ε a = ε b) :
    ⟪T.polarization P b a (-s), T.polarization P a b s⟫_ℂ = polarizationInnerSum T P s a b := by
  -- `X` is adjoint to `pderiv`; no commutator term arises, as the two columns have opposite signs.
  have sign_eq (c : C) : T.varSign (b, c) = T.varSign (a, c) := by simp only [pairSign, hab]
  simp only [polarization, sum_inner, sign_eq, polarizationInnerSum]
  refine sum_congr rfl fun d _ ↦ (inner_sum ..).trans (sum_congr rfl fun c _ ↦ ?_)
  have hcd : T.varEquiv (a, c) ≠ T.varEquiv (b, d) := by
    grind [T.varEquiv.injective.eq_iff, neg_units_ne_self]
  rw [inner_X_mul.1, pderiv_X_mul_of_ne hcd, inner_X_mul.2,
    pderiv_comm (T.varEquiv (b, d))]

/-- If `l` is injective and the compact raising operators of the rows for `l` kill `P`, then
`0 ≤ polarizationInnerSum T P 1 a b` for all rows `a` and `b` with `ε a = ε b`. -/
private theorem DiscreteSeries.polarizationInnerSum_nonneg [DecidableEq R] [DecidableEq C]
    {P : MvPolynomial ι ℂ} (hl : l.Injective) (h_prim : T.oscRows.IsCompactPrimitive l P)
    {a b : R} (hab : ε a = ε b) :
    0 ≤ polarizationInnerSum T P 1 a b := by
  -- `polarizationInnerSum T P 1 a b` is a sum of squared norms for `a = b`, and one squared norm
  -- by `polarization_one_eq_of_lt` otherwise.
  obtain h_lt | h_eq | h_gt := lt_trichotomy (l b) (l a)
  · rw [← inner_polarization_eq 1 hab, polarization_one_eq_of_lt h_prim hab h_lt]
    exact inner_self_nonneg_complex
  · obtain rfl : b = a := hl h_eq
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ inner_self_nonneg_complex
  · rw [← polarizationInnerSum_neg, ← inner_polarization_eq (-1) hab, neg_neg,
      polarization_one_eq_of_lt h_prim hab.symm h_gt]
    exact inner_self_nonneg_complex

/-- If the column Laplacians kill `P`, then the sum of `polarizationInnerSum T P 1 a b` over
all rows `b` with `ε b = ε a` is `0`. -/
private theorem DiscreteSeries.sum_polarizationInnerSum_eq_zero
    {P : MvPolynomial ι ℂ} (h_harm : T.swap.IsLaplaceHarmonic P) (a : R) :
    ∑ b with ε b = ε a, polarizationInnerSum T P 1 a b = 0 := by
  -- Summing `pderiv (T.varEquiv (b, c)) (pderiv (T.varEquiv (b, d)) P)` over the block of `a`
  -- gives a Laplacian of `P`, up to sign.
  simp only [polarizationInnerSum]
  refine sum_comm.trans <| sum_eq_zero fun d hd ↦ sum_comm.trans <| sum_eq_zero fun c hc ↦ ?_
  rw [← inner_sum, sum_pderiv_pderiv_eq_zero h_harm a c d (mem_filter.1 hc).2 (mem_filter.1 hd).2,
    inner_zero_right]

section CompactPrimitive

variable [DecidableEq R] [DecidableEq C] {P : MvPolynomial ι ℂ} (hl : l.Injective)
  (h_prim : T.oscRows.IsCompactPrimitive l P) (h_harm : T.swap.IsLaplaceHarmonic P)
include hl h_prim h_harm

/-- Let the entries of `l` be distinct, let `P` be killed by the compact raising operators of the
rows for `l` and by the Laplacians of the columns. For rows `a`, `b` of equal sign, the
polarisations `∑ X_bc ∂_ac P` over the columns `c` where `(a, c)` has sign `-s` and `∑ X_ac ∂_bc P`
over those where it has sign `s` are orthogonal for the Fischer inner product. For `s = 1` and
`a ≠ b` these are the two parts of `E a b P`. -/
theorem DiscreteSeries.inner_polarization_eq_zero (s : ℤˣ) {a b : R} (hab : ε a = ε b) :
    ⟪T.polarization P b a (-s), T.polarization P a b s⟫_ℂ = 0 := by
  -- The pairing in the claim is `polarizationInnerSum T P s a b`, which does not depend on `s`.
  -- The numbers `polarizationInnerSum T P 1 a b` are `≥ 0`, and their sum over the rows `b`
  -- with `ε b = ε a` is a pairing with the Laplacians of the columns, which is `0`. So all of
  -- them vanish.
  have h_zero : polarizationInnerSum T P 1 a b = 0 :=
    (sum_eq_zero_iff_of_nonneg fun b' hb' ↦
      polarizationInnerSum_nonneg hl h_prim (mem_filter.1 hb').2.symm).1
      (sum_polarizationInnerSum_eq_zero h_harm a) b (mem_filter.2 ⟨mem_univ b, hab.symm⟩)
  rw [inner_polarization_eq s hab]
  obtain rfl | rfl := units_eq_one_or s <;> simp only [polarizationInnerSum_neg, h_zero]

/-- Let the entries of `l` be distinct, let `P` be killed by the compact raising operators of the
rows for `l` and by the Laplacians of the columns. If the rows `a`, `b` have equal sign and
`s * l b < s * l a`, then the polarisation `∑ X_ac ∂_bc P` over the columns `c` where `(b, c)` has
sign `s` is zero. -/
theorem DiscreteSeries.polarization_eq_zero_of_isCompactPrimitive {s : ℤˣ} {a b : R}
    (hab : ε a = ε b) (h_lt : s * l b < s * l a) :
    T.polarization P a b s = 0 := by
  -- The two parts of a raising operator are equal on `P`, and they are orthogonal.
  have pol_eq : T.polarization P b a (-s) = T.polarization P a b s := by
    obtain rfl | rfl := units_eq_one_or s
    · exact (polarization_one_eq_of_lt h_prim hab (by simpa using h_lt)).symm
    · exact polarization_one_eq_of_lt h_prim hab.symm (by simpa using h_lt)
  rw [← inner_self_eq_zero (𝕜 := ℂ)]
  simpa only [pol_eq] using inner_polarization_eq_zero hl h_prim h_harm s hab

/-- Let the entries of `l` be distinct, let `P` be killed by the compact raising operators of the
rows for `l` and by the Laplacians of the columns, and let `E a a` act on it by the entry `Λ_a` of
the lowest `K`-type. Put `k = s * (Λ_a - v)`, where `v` is the weight of the vacuum in row `a`. If
`k ≥ 0`, then `P` has degree `k` in the variables of sign `s` of row `a`, and it does not depend on
the variables of sign `-s` of that row. -/
theorem DiscreteSeries.polarization_self_eq_smul_of_isCompactPrimitive {s : ℤˣ} {a : R}
    (h_wt : T.oscRows.E a a P = (l.lowestKType a : ℂ) • P) (h_nonneg : 0 ≤ s * T.relWeight l a) :
    T.polarization P a a s = ((s * T.relWeight l a : ℤ) : ℂ) • P ∧
      ∀ c : C, T.varSign (a, c) = -s → pderiv (T.varEquiv (a, c)) P = 0 := by
  set k : ℤ := s * T.relWeight l a with hk
  have pol_diag : T.polarization P a a s = T.polarization P a a (-s) + (k : ℂ) • P := by
    have h_E : T.oscRows.E a a P = T.polarization P a a 1 - T.polarization P a a (-1) +
        (T.vacuumWeight (ε a) : ℂ) • P := by simp [oscRows_E_eq_polarization_sub]
    obtain rfl | rfl := units_eq_one_or s <;> simp [hk, sub_smul, ← h_wt, h_E]
  -- Orthogonality reads `‖Q‖ ^ 2 + k * ⟪Q, P⟫ = 0` for `Q = polarization P a a (-s)`, and `⟪Q, P⟫`
  -- is the sum of the squared norms of the derivatives in question.
  have inner_eq : ⟪T.polarization P a a (-s), P⟫_ℂ = ∑ c with T.varSign (a, c) = -s,
      ⟪pderiv (T.varEquiv (a, c)) P, pderiv (T.varEquiv (a, c)) P⟫_ℂ := by
    simp only [polarization, sum_inner, inner_X_mul.1]
  have inner_nonneg : 0 ≤ (k : ℂ) * ⟪T.polarization P a a (-s), P⟫_ℂ := by
    rw [inner_eq]
    exact mul_nonneg (mod_cast h_nonneg) (sum_nonneg fun c _ ↦ inner_self_nonneg_complex)
  have orth : ⟪T.polarization P a a (-s), T.polarization P a a (-s)⟫_ℂ +
      (k : ℂ) * ⟪T.polarization P a a (-s), P⟫_ℂ = 0 := by
    rw [← inner_smul_right, ← inner_add_right, ← pol_diag]
    exact inner_polarization_eq_zero hl h_prim h_harm s rfl
  have pol_zero : T.polarization P a a (-s) = 0 := inner_self_eq_zero.1
    ((add_eq_zero_iff_of_nonneg_left inner_self_nonneg_complex inner_nonneg).1 orth).1
  refine ⟨by rw [pol_diag, pol_zero, zero_add], fun c hc ↦ ?_⟩
  rw [pol_zero, inner_zero_left] at inner_eq
  exact inner_self_eq_zero.1
    ((sum_eq_zero_iff_of_nonneg fun c _ ↦ inner_self_nonneg_complex).1 inner_eq.symm c
      (mem_filter.2 ⟨mem_univ c, hc⟩))

end CompactPrimitive

omit [Fintype R] in
/-- If each mixed derivative `∂_ac ∂_bc Φ` with `ε a ≠ ε b` vanishes, then the Laplacians of the
rows, which are sums of such derivatives up to sign, kill `Φ`. -/
theorem FockDualPair.IsTermwiseHarmonic.isLaplaceHarmonic {Φ : MvPolynomial ι ℂ}
    (hΦ : T.IsTermwiseHarmonic Φ) : T.IsLaplaceHarmonic Φ := by
  intro a b hab
  rw [T.fockLaplacian_apply_eq_neg_sum_pderiv hab, neg_eq_zero]
  exact sum_eq_zero fun c _ ↦ hΦ a b c hab

/-- Let `Φ ≠ 0` be termwise harmonic along rows and columns and `K`-highest for both actions, with
the lowest `K`-type of `l` as weight for the row action and any weight `ν` for the column action.
Then `Φ` is a pre-joint harmonic: nonzero, killed by the compact raising operators of the columns
and by the Laplacians of both sides, and highest of weight `l.lowestKType` for the rows. -/
lemma FockDualPair.IsJointHighest.isPreJointHarmonic [DecidableEq R] [DecidableEq C]
    {Φ : MvPolynomial ι ℂ} {ν : C → ℤ} (hΦ : T.IsJointHighest l l' Φ l.lowestKType ν) :
    T.IsPreJointHarmonic l l' Φ := by
  obtain ⟨-, raise_col⟩ := hΦ.isKHighest_cols
  exact ⟨hΦ.ne_zero, raise_col, hΦ.isTermwiseHarmonic.isLaplaceHarmonic, hΦ.isKHighest_rows,
    hΦ.isTermwiseHarmonic_swap.isLaplaceHarmonic⟩

/-- A combination `P - c • Q` of pre-joint harmonics (nonzero polynomials killed by the Laplacians
and the compact raising operators of both sides, of weight `l.lowestKType` for the rows) is again
one, unless it is zero. -/
theorem FockDualPair.IsPreJointHarmonic.sub_smul [DecidableEq R] [DecidableEq C]
    {P Q : MvPolynomial ι ℂ} {c : ℂ}
    (hP : T.IsPreJointHarmonic l l' P) (hQ : T.IsPreJointHarmonic l l' Q) (h_ne : P ≠ c • Q) :
    T.IsPreJointHarmonic l l' (P - c • Q) := by
  obtain ⟨-, P_raise_col, P_harm_row, ⟨P_weight, P_raise_row⟩, P_harm_col⟩ := hP
  obtain ⟨-, Q_raise_col, Q_harm_row, ⟨Q_weight, Q_raise_row⟩, Q_harm_col⟩ := hQ
  refine ⟨sub_ne_zero.2 h_ne, fun a b hab h_lt ↦ ?_, fun a b hab ↦ ?_,
    ⟨fun a ↦ ?_, fun a b hab h_lt ↦ ?_⟩, fun a b hab ↦ ?_⟩
  · simp [P_raise_col a b hab h_lt, Q_raise_col a b hab h_lt]
  · simp [P_harm_row a b hab, Q_harm_row a b hab]
  · simp [P_weight a, Q_weight a, smul_sub, smul_comm c]
  · simp [P_raise_row a b hab h_lt, Q_raise_row a b hab h_lt]
  · simp [P_harm_col a b hab, Q_harm_col a b hab]

/-! ### The value at the matrix of the matching -/

/-- The 0-1 matrix of the matching, as a point of `ι → ℂ`: the coordinate of the variable `(r, c)`
is `1` if row `r` is matched with column `c`, and `0` if not. -/
noncomputable def FockDualPair.matchingPoint (T : FockDualPair ε ε' ι) (l : HCParam ε)
    (l' : HCParam ε') (i : ι) : ℂ :=
  if T.IsMatchedPair l l' (T.varEquiv.symm i).1 (T.varEquiv.symm i).2 then 1 else 0

/-- The coordinate `(r, c)` of the 0-1 matrix of the matching is nonzero exactly when row `r` is
matched with column `c`. -/
theorem FockDualPair.matchingPoint_ne_zero_iff (r : R) (c : C) :
    T.matchingPoint l l' (T.varEquiv (r, c)) ≠ 0 ↔ T.IsMatchedPair l l' r c := by
  rw [matchingPoint, Equiv.symm_apply_apply, ite_ne_right_iff, and_iff_left one_ne_zero]

/-- The variable `i` is an eigendirection of `F` at the point `x` if `F` is an eigenvector of a
linear vector field `∑ k ∈ S, X (a k) * ∂ (b k)` of which exactly one term, a multiple of `∂ i`,
is nonzero at `x`. -/
inductive DiscreteSeries.IsEigenDirection (F : MvPolynomial ι ℂ) (x : ι → ℂ) (i : ι) : Prop
  /-- The vector field has the terms `X (a k) * ∂ (b k)` for `k ∈ S` and the eigenvalue `μ` on
  `F`. Its term of index `j` differentiates in `i`, and `X (a k)` is nonzero at `x` only for
  `k = j`. -/
  | intro (κ : Type) (S : Finset κ) (a b : κ → ι) (j : κ) (μ : ℂ)
      (mem : j ∈ S) (direction_eq : b j = i) (ne_zero_iff : ∀ k : κ, x (a k) ≠ 0 ↔ k = j)
      (eigen : ∑ k ∈ S, X (a k) * pderiv (b k) F = μ • F) : DiscreteSeries.IsEigenDirection F x i

/-- A nonzero polynomial `H` with zero constant coefficient has a monomial `t + single i 1` of
least degree. So the coefficient of `t` in `pderiv i H` is nonzero, and all coefficients of `H`
of degree at most `t.degree` vanish. -/
private theorem DiscreteSeries.exists_coeff_pderiv_ne_zero_of_coeff_zero {H : MvPolynomial ι ℂ}
    (hH : H ≠ 0) (h_zero : H.coeff 0 = 0) :
    ∃ (i : ι) (t : ι →₀ ℕ), (pderiv i H).coeff t ≠ 0 ∧
      ∀ m : ι →₀ ℕ, m.degree ≤ t.degree → H.coeff m = 0 := by
  classical
  obtain ⟨n, n_mem, n_min⟩ := H.support.exists_min_image Finsupp.degree (support_nonempty.2 hH)
  have n_ne : n ≠ 0 := by
    rintro rfl
    exact mem_support_iff.1 n_mem h_zero
  obtain ⟨i, hi⟩ : ∃ i : ι, n i ≠ 0 := Finsupp.ne_iff.1 n_ne
  obtain ⟨t, rfl⟩ : ∃ t : ι →₀ ℕ, n = t + Finsupp.single i 1 :=
    le_iff_exists_add'.1 (Finsupp.single_le_iff.2 hi.pos)
  refine ⟨i, t, ?_, fun m _ ↦ ?_⟩
  · simpa [coeff_pderiv, Nat.cast_add_one_ne_zero] using mem_support_iff.1 n_mem
  · by_contra h_ne
    grind [n_min m (mem_support_iff.2 h_ne), Finsupp.degree_single]

/-- The operators `X u * ∂ v` preserve total degree, so if every monomial of `H` of degree at most
`t.degree` has zero coefficient, then `(X u * pderiv v H).coeff t = 0`. -/
private lemma DiscreteSeries.coeff_X_mul_pderiv_eq_zero {H : MvPolynomial ι ℂ} {t : ι →₀ ℕ}
    (h_low : ∀ m : ι →₀ ℕ, m.degree ≤ t.degree → H.coeff m = 0) (u v : ι) :
    (X u * pderiv v H).coeff t = 0 := by
  classical
  rw [coeff_X_mul']
  refine ite_eq_right_iff.2 fun hu ↦ ?_
  have h_deg : (t - Finsupp.single u 1 + Finsupp.single v 1).degree = t.degree := by
    conv_rhs => rw [← t.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hu)]
    simp only [map_add, Finsupp.degree_single]
  rw [coeff_pderiv, h_low _ h_deg.le, zero_mul]

/-- A nonzero polynomial `F` that vanishes at `x` depends on a variable `i` that is not an
eigendirection at `x`: `F` is an eigenvector of no linear vector field `∑ k, X (a k) * ∂ (b k)`
whose only nonzero term at `x` is a multiple of `∂ i`. -/
theorem DiscreteSeries.exists_not_isEigenDirection {F : MvPolynomial ι ℂ} {x : ι → ℂ}
    (hF : F ≠ 0) (hx : eval x F = 0) :
    ∃ i : ι, pderiv i F ≠ 0 ∧ ¬IsEigenDirection F x i := by
  classical
  -- Take a monomial of least degree in the Taylor series `H = F (X + x)`. It is not constant, so
  -- its exponent is `t + single i 1` for some variable `i`. Compare the coefficients of `t`.
  set H : MvPolynomial ι ℂ := taylor x F with hH
  have H_ne : H ≠ 0 := by simpa [hH] using hF
  obtain ⟨i, t, coeff_pderiv_ne, coeff_low⟩ :=
    exists_coeff_pderiv_ne_zero_of_coeff_zero H_ne (by simp [hH, ← constantCoeff_eq, hx])
  refine ⟨i, fun h_zero ↦ coeff_pderiv_ne (by simp [hH, h_zero]), ?_⟩
  rintro ⟨κ, S, a, b, j, μ, hj, rfl, only_j, eigen⟩
  refine mul_ne_zero ((only_j j).2 rfl) coeff_pderiv_ne ?_
  calc x (a j) * (pderiv (b j) H).coeff t
      = ∑ k ∈ S, x (a k) * (pderiv (b k) H).coeff t := by
        symm
        refine sum_eq_single_of_mem j hj fun k _ hk ↦ ?_
        rw [of_not_not (mt (only_j k).1 hk), zero_mul]
    _ = (taylor x (∑ k ∈ S, X (a k) * pderiv (b k) F)).coeff t := by
        simp only [map_sum, map_mul, taylor_X, ← pderiv_taylor, ← hH, coeff_sum]
        simp [add_mul, coeff_X_mul_pderiv_eq_zero coeff_low]
    _ = 0 := by simp [eigen, ← hH, coeff_low t le_rfl]

namespace IsMatch

variable (hm : IsMatch T l l')

include hm

/-- Let `l`, `l'` match and let `s` be the sign of the variable `(r, c)`. Call an integer large if
it exceeds `card C - card R`, and let `ξ = l r - 2γ + card C`, with `γ = T.rowShift` the constant of
the row action, be the centred parameter of row `r`. Either `-s * ξ` is large, or one of three pairs
is matched: `(r, c)` itself, with `s * ξ` large; a pair `(r, d)` with `ε' d = ε' c` and
`s * l' d < s * l' c`; or a pair `(a, c)` with `ε a = ε r` and `s * l r < s * l a`. -/
theorem lt_or_exists_isMatchedPair (r : R) (c : C) {s : ℤˣ} (hs : T.varSign (r, c) = s) :
    card C - card R < -(s : ℤ) * T.centeredParam l r ∨
      (card C - card R < (s : ℤ) * T.centeredParam l r ∧ T.IsMatchedPair l l' r c) ∨
      (∃ d : C, ε' d = ε' c ∧ s * l' d < s * l' c ∧ T.IsMatchedPair l l' r d) ∨
      ∃ a : R, ε a = ε r ∧ s * l r < s * l a ∧ T.IsMatchedPair l l' a c := by
  refine or_iff_not_imp_left.2 fun _ ↦ ?_
  -- Row `r` is matched with a column `d`, and the variable `(r, d)` has the sign `s`.
  have r_not_free : ¬|T.centeredParam l r| < card R - card C := by grind [Units.val_neg]
  obtain ⟨d, hrd⟩ : ∃ d : C, T.IsMatchedPair l l' r d := (hm.left r).resolve_right r_not_free
  have sign_rd : T.varSign (r, d) = s := by grind [Units.val_neg, Units.ext_iff]
  have block_d : ε' d = ε' c := mul_left_cancel (sign_rd.trans hs.symm)
  have r_large : |(card R - card C : ℤ)| < s * T.centeredParam l r := by
    simpa only [sign_rd] using hrd.2
  obtain h_lt | h_eq | _ := lt_trichotomy (s * l' d) (s * l' c)
  · exact .inr (.inl ⟨d, block_d, h_lt, hrd⟩)
  · obtain rfl : d = c := hm.hasGap_column.injective (mul_left_cancel₀ s.ne_zero h_eq)
    exact .inl ⟨((le_abs_self _).trans_eq (abs_sub_comm _ _)).trans_lt r_large, hrd⟩
  · -- The parameter of column `c` is further out than that of `d`, so `c` is matched too.
    have c_not_free : ¬|T.swap.centeredParam l' c| < card C - card R := by grind
    obtain ⟨a, hac⟩ : ∃ a : R, T.IsMatchedPair l l' a c := (hm.right c).resolve_right c_not_free
    have a_above : s * l r < s * l a := by grind
    have sign_ac : T.varSign (a, c) = s := by grind [Units.ext_iff]
    have block_a : ε a = ε r := mul_left_cancel (mul_right_cancel (sign_ac.trans hs.symm))
    exact .inr (.inr ⟨a, block_a, a_above, hac⟩)

/-- Let `l`, `l'` match and let row `a` be matched with column `c`. If `F` is an eigenvector of the
polarisation `∑ X_ad ∂_rd` from row `r` to row `a`, summed over the columns `d` where `(r, d)` has
the sign of `(r, c)`, then `(r, c)` is an eigendirection of `F` at the 0-1 matrix of the
matching. -/
theorem isEigenDirection_of_polarization {F : MvPolynomial ι ℂ} {a r : R} {c : C} {μ : ℂ}
    (hac : T.IsMatchedPair l l' a c) (h_eigen : T.polarization F a r (T.varSign (r, c)) = μ • F) :
    IsEigenDirection F (T.matchingPoint l l') (T.varEquiv (r, c)) := by
  have only_c (d : C) : T.matchingPoint l l' (T.varEquiv (a, d)) ≠ 0 ↔ d = c := by
    grind [matchingPoint_ne_zero_iff, hm.col_eq_of_isMatchedPair]
  have field : ∑ d with T.varSign (r, d) = T.varSign (r, c),
      X (T.varEquiv (a, d)) * pderiv (T.varEquiv (r, d)) F = μ • F := h_eigen
  exact ⟨C, _, fun d ↦ T.varEquiv (a, d), fun d ↦ T.varEquiv (r, d), c, μ, by simp, rfl, only_c,
    field⟩

/-- Let `l`, `l'` match and let row `r` be matched with column `d`. If `F` is an eigenvector of the
polarisation from column `c` to column `d` over the variables with the sign of `(r, c)`, then
`(r, c)` is an eigendirection of `F` at the 0-1 matrix of the matching. -/
theorem isEigenDirection_of_swap_polarization {F : MvPolynomial ι ℂ} {r : R} {c d : C} {μ : ℂ}
    (hrd : T.IsMatchedPair l l' r d)
    (h_eigen : T.swap.polarization F d c (T.swap.varSign (c, r)) = μ • F) :
    IsEigenDirection F (T.matchingPoint l l') (T.varEquiv (r, c)) := by
  have h_point : T.swap.matchingPoint l' l = T.matchingPoint l l' := by
    funext i
    obtain ⟨⟨a, b⟩, rfl⟩ := T.varEquiv.surjective i
    have h_pair : T.swap.IsMatchedPair l' l b a ↔ T.IsMatchedPair l l' a b :=
      ⟨fun h ↦ by simpa only [T.swap_swap] using h.swap, fun h ↦ h.swap⟩
    change T.swap.matchingPoint l' l (T.swap.varEquiv (b, a)) = _
    simp only [matchingPoint, Equiv.symm_apply_apply, h_pair]
  rw [← h_point]
  exact hm.swap.isEigenDirection_of_polarization hrd.swap h_eigen

variable [DecidableEq R] [DecidableEq C]

/-- Let `l`, `l'` match. A pre-joint harmonic `F` (nonzero, killed by the Laplacians and the compact
raising operators of both sides, of weight `l.lowestKType` for the rows) does not vanish at the
point `T.matchingPoint l l'`, the 0-1 matrix of the matching. -/
theorem eval_matchingPoint_ne_zero {F : MvPolynomial ι ℂ} (hF : T.IsPreJointHarmonic l l' F) :
    eval (T.matchingPoint l l') F ≠ 0 := by
  -- Otherwise `F` depends on a variable `(r, c)` that is not an eigendirection at the point. In
  -- each case of `lt_or_exists_isMatchedPair` a polarisation contradicts this.
  intro value_zero
  obtain ⟨F_ne, raise_col, harm_row, ⟨weight, raise_row⟩, harm_col⟩ := hF
  replace harm_row : T.swap.swap.IsLaplaceHarmonic F := by rwa [swap_swap]
  obtain ⟨i, pderiv_ne, not_eigen⟩ := exists_not_isEigenDirection F_ne value_zero
  obtain ⟨⟨r, c⟩, rfl⟩ := T.varEquiv.surjective i
  let s : ℤˣ := T.varSign (r, c)
  -- If `u` times the centred parameter of row `r` exceeds `card C - card R`, then of the variables
  -- of row `r`, `F` contains only those of sign `u`, and it is an eigenvector of Euler's field on
  -- them.
  have pure (u : ℤˣ) (hu : card C - card R < (u : ℤ) * T.centeredParam l r) :
      T.polarization F r r u = ((u * T.relWeight l r : ℤ) : ℂ) • F ∧
        ∀ d : C, T.varSign (r, d) = -u → pderiv (T.varEquiv (r, d)) F = 0 :=
    polarization_self_eq_smul_of_isCompactPrimitive hm.hasGap_row.injective raise_row harm_col
      (weight r)
      (hm.sign_mul_relWeight_nonneg r u hu)
  obtain h_large | ⟨h_large, hrc⟩ | ⟨d, block_d, h_lt, hrd⟩ | ⟨a, block_a, h_lt, hac⟩ :=
    hm.lt_or_exists_isMatchedPair r c (s := s) rfl
  · exact pderiv_ne ((pure (-s) h_large).2 c (neg_neg s).symm)
  · exact not_eigen (hm.isEigenDirection_of_polarization hrc (pure s h_large).1)
  · -- The part of sign `s` of a raising operator of the columns kills `F`.
    have kill : T.swap.polarization F d c (T.swap.varSign (c, r)) = (0 : ℂ) • F := by
      rw [zero_smul, show T.swap.varSign (c, r) = -s by
        simp [s, mul_right_comm T.globalSign, pairSign]]
      exact polarization_eq_zero_of_isCompactPrimitive hm.hasGap_column.injective raise_col harm_row
        block_d
        (by simpa using h_lt)
    exact not_eigen (hm.isEigenDirection_of_swap_polarization hrd kill)
  · -- So does the part of sign `s` of a raising operator of the rows.
    have kill : T.polarization F a r s = (0 : ℂ) • F := by
      rw [zero_smul]
      exact polarization_eq_zero_of_isCompactPrimitive hm.hasGap_row.injective raise_row harm_col
        block_a
        h_lt
    exact not_eigen (hm.isEigenDirection_of_polarization hac kill)

/-- Uniqueness of the joint harmonic up to a scalar. If the parameters `l` of the rows and `l'` of
the columns match, then any two pre-joint harmonics of `T` (nonzero polynomials killed by the
Laplacians and the compact raising operators of both sides, of weight `l.lowestKType` for the rows)
are proportional.

This proves the case of the multiplicity one part of Howe's (GL, GL)-duality that is used. -/
theorem unique {P Q : MvPolynomial ι ℂ} (hP : T.IsPreJointHarmonic l l' P)
    (hQ : T.IsPreJointHarmonic l l' Q) :
    ∃ c : ℂ, P = c • Q := by
  -- Let `x` be the 0-1 matrix of the matching. The polynomial `P - (P x / Q x) • Q` vanishes at
  -- `x`. If it were not zero, it would be a pre-joint harmonic, and these do not vanish at `x`.
  let x : ι → ℂ := T.matchingPoint l l'
  let c : ℂ := eval x P / eval x Q
  have value_zero : eval x (P - c • Q) = 0 := by
    rw [map_sub, smul_eval, div_mul_cancel₀ _ (hm.eval_matchingPoint_ne_zero hQ), sub_self]
  exact ⟨c, by_contra fun h_ne ↦ hm.eval_matchingPoint_ne_zero (hP.sub_smul hQ h_ne) value_zero⟩

end IsMatch

/-- Let `Φ` be a joint harmonic for `T`, `l`, `l'`: a nonzero polynomial, with `l` and `l'`
matching, that is `K`-highest for the row and column actions with the weights of the two lowest
`K`-types, and termwise harmonic for `T` and `T.swap`. Termwise harmonic means no monomial contains
two variables of one column from rows of opposite signs, or two variables of one row from columns of
opposite signs. Then every polynomial `P` that is termwise harmonic in both ways, is `K`-highest of
weight `l.lowestKType` for the row action `T.oscRows`, and is killed by the compact raising
operators for `l'` of the column action `T.swap.oscRows` is a scalar multiple `c • Φ`. -/
theorem IsJointHarmonic.exists_eq_smul_of_row_weight [DecidableEq R] [DecidableEq C]
    {Φ P : MvPolynomial ι ℂ} (hΦ : IsJointHarmonic T l l' Φ) (h_harmonic : T.IsTermwiseHarmonic P)
    (h_harmonic_swap : T.swap.IsTermwiseHarmonic P)
    (h_rows : l.IsKHighest T.oscRows l.lowestKType P)
    (h_cols : T.swap.oscRows.IsCompactPrimitive l' P) :
    ∃ c : ℂ, P = c • Φ := by
  obtain rfl | h_ne := eq_or_ne P 0
  · exact ⟨0, (zero_smul ℂ Φ).symm⟩
  · have hP : T.IsPreJointHarmonic l l' P := ⟨h_ne, h_cols, h_harmonic.isLaplaceHarmonic, h_rows,
      h_harmonic_swap.isLaplaceHarmonic⟩
    exact hΦ.unique hP hΦ.isJointHighest.isPreJointHarmonic

end New

end JointHarmonicUnique

end
