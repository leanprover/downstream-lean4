module

public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule
public import Lib.DiscreteSeries.Theta.FockDualPair

/-!
# The block rule for corresponding parameters

The block rule compares two discrete series parameters at one place through their shifted entries.
This file proves that it is equivalent to matching for the oscillator pair and that it is kept by
a swap, a negation and a shift. In the code all
entries are doubled, so that they are integers.

Notions from other files:
* `HCParam s`: an integer vector l = 2λ indexed by the domain of the signs s; `toHCParam s l` is l
  read as such a vector.
* `HasGap h`: the entries of l are distinct, of the parity of n − 1 for n entries, and those of
  opposite signs differ by at least 2h.
* `FockDualPair.std t s γ δ`: the oscillator pair with rows for the signs t, columns for the signs
  s, row shift γ and column shift δ + n' for n' rows (the constants added on the diagonal).
* `IsMatch`: both parameters have gap 500(n+n')³ and each row and each column is either matched,
  with a sign condition, or lies in the central range left by the difference of the ranks.
* `centeredParam`: the entry of a row less twice the row shift, plus the number of columns; `swap`
  exchanges rows and columns.
* `IsMatchedPair`: the centred entries of a row and a column are opposite, and their signs times the
  centred row entry exceed the absolute difference of the ranks.

## Relation to the literature

Known result: the shape of the theta correspondence of discrete series parameters. Only statements
about the parameters, as integer vectors, are proved here. Sources: J.-S. Li, Theta lifting for
unitary representations with nonzero cohomology, Duke Math. J. 61 (1990); A. Paul, First occurrence
for the dual pairs (U(p,q), U(r,s)), Canad. J. Math. 51 (1999), 636–657.
-/

@[expose] public section

noncomputable section

namespace New

open Fintype Finset
open TauCeti.DiscreteSeries (doubledBlock centeredBlock shiftedEntry shiftedEntry_def)

/-- The block rule at one place, for spaces S, T of ranks n, n' with signs s, t, parameters
l = 2λ, l' = 2λ', and γ = wt χ_S + n/2, γ' = wt χ_T + n'/2. It compares the entries of λ shifted
by −wt χ_T with those of λ' shifted by −wt χ_S.

Reference: [Paul, *First Occurrence for the Dual Pairs (U(p,q), U(r,s))*
(Theorem 2.7(b), p. 641)][paul1999]. -/
structure IsBlockRule {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ}
    (γ γ' : ℤ) (l : HCParam s) (l' : HCParam t) : Prop where
  /-- λ has distinct entries in (n−1)/2 + ℤ, and those of opposite signs differ by at least
  500(n+n')³. -/
  hasGap_left : l.HasGap (500 * (card n + card n') ^ 3)
  /-- λ' has distinct entries in (n'−1)/2 + ℤ, and those of opposite signs differ by at least
  500(n+n')³. -/
  hasGap_right : l'.HasGap (500 * (card n + card n') ^ 3)
  /-- If n ≤ n', the shifted entries for T are those for S together with the block [n'−n]. -/
  entries_of_le : card n ≤ card n' →
    univ.image (shiftedEntry γ (card n) l') =
      univ.image (shiftedEntry γ' (card n') l) ∪ doubledBlock (card n' - card n)
  /-- If n' ≤ n, the shifted entries for S are those for T together with the block [n−n']. -/
  entries_of_ge : card n' ≤ card n →
    univ.image (shiftedEntry γ' (card n') l) =
      univ.image (shiftedEntry γ (card n) l') ∪ doubledBlock (card n - card n')
  /-- A positive shifted entry that occurs on both spaces has the same sign on S and T. -/
  sign_of_pos : ∀ (c : n) (r : n'), shiftedEntry γ' (card n') l c = shiftedEntry γ (card n) l' r →
    0 < shiftedEntry γ' (card n') l c → s c = t r
  /-- A negative shifted entry that occurs on both spaces has opposite signs on S and T. -/
  sign_of_neg : ∀ (c : n) (r : n'), shiftedEntry γ' (card n') l c = shiftedEntry γ (card n) l' r →
    shiftedEntry γ' (card n') l c < 0 → s c = -t r

/-- An integer `y` belongs to `centeredBlock e d` if and only if `y = 2 * e + d - 1 - 2 * b` for
some natural number `b < d`. -/
lemma mem_centeredBlock {e y : ℤ} {d : ℕ} :
    y ∈ centeredBlock e d ↔ ∃ b : ℕ, b < d ∧ y = 2 * e + d - 1 - 2 * b :=
  TauCeti.DiscreteSeries.mem_centeredBlock_iff_exists_lt

section BlockRule
variable {n n' : Type} [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {γ γ' : ℤ} {l : HCParam s} {l' : HCParam t}

/-- The centred column parameter of −λ for the oscillator pair is minus the shifted entry. -/
lemma centeredParam_swap_std (c : n) :
    (FockDualPair.std t s γ (-γ')).swap.centeredParam (-l) c =
      -shiftedEntry γ' (card n') l c := by
  simp only [shiftedEntry_def, FockDualPair.centeredParam, Pi.neg_apply]
  ring

variable [Fintype n]

/-- For the oscillator pair with rows for T and columns for S, a row r of λ' and a column c of −λ
are matched if and only if the doubled shifted entries agree and t_r s_c times them exceeds
|n'−n|. -/
lemma isMatchedPair_std_iff (r : n') (c : n) :
    IsMatchedPair (.std t s γ (-γ')) l' (-l) r c ↔
      shiftedEntry γ (card n) l' r = shiftedEntry γ' (card n') l c ∧
        |(card n' : ℤ) - card n| < (t r * s c : ℤˣ) * shiftedEntry γ (card n) l' r := by
  rw [IsMatchedPair, centeredParam_swap_std, neg_neg]
  simp [FockDualPair.centeredParam, pairSign, shiftedEntry_def]

/-- λ' and −λ match for the oscillator pair (`IsMatch`) if and only if both have gap 500(n+n')³,
each doubled shifted entry of λ' is matched with one of λ or has modulus below n'−n, and each
doubled shifted entry of λ is matched with one of λ' or has modulus below n−n'. -/
lemma isMatch_std_iff :
    IsMatch (.std t s γ (-γ')) l' (-l) ↔
      l.HasGap (500 * (card n + card n') ^ 3) ∧
      l'.HasGap (500 * (card n + card n') ^ 3) ∧
      (∀ r : n', (∃ c : n, shiftedEntry γ (card n) l' r = shiftedEntry γ' (card n') l c ∧
          |(card n' : ℤ) - card n| < (t r * s c : ℤˣ) * shiftedEntry γ (card n) l' r) ∨
        |shiftedEntry γ (card n) l' r| < (card n' : ℤ) - card n) ∧
      ∀ c : n, (∃ r : n', shiftedEntry γ (card n) l' r = shiftedEntry γ' (card n') l c ∧
          |(card n' : ℤ) - card n| < (t r * s c : ℤˣ) * shiftedEntry γ (card n) l' r) ∨
        |shiftedEntry γ' (card n') l c| < (card n : ℤ) - card n' := by
  have hrow (r : n') : FockDualPair.centeredParam (.std t s γ (-γ')) l' r =
      shiftedEntry γ (card n) l' r := by rw [shiftedEntry_def]
  constructor
  · intro h
    exact ⟨by simpa [neg_neg, add_comm] using h.hasGap_column.neg,
      by simpa [add_comm] using h.hasGap_row,
      fun r ↦ by simpa only [isMatchedPair_std_iff, hrow] using h.left r,
      fun c ↦ by simpa only [isMatchedPair_std_iff, centeredParam_swap_std, abs_neg]
          using h.right c⟩
  · intro ⟨hgap, hgap', hrows, hcols⟩
    exact ⟨by simpa [add_comm] using hgap', by simpa [add_comm] using hgap.neg,
      fun r ↦ by simpa only [isMatchedPair_std_iff, hrow] using hrows r,
      fun c ↦ by simpa only [isMatchedPair_std_iff, centeredParam_swap_std, abs_neg] using hcols c⟩

/-- The parameter gap is the gap of its signed integer entries. -/
lemma hasGap_iff_tauCeti {ι : Type} [Fintype ι] {ε : ι → ℤˣ} {f : HCParam ε} {g : ℕ} :
    f.HasGap g ↔ TauCeti.DiscreteSeries.HasGap g ε f :=
  ⟨fun h ↦ ⟨h.injective, h.parity, h.gap⟩, fun h ↦ ⟨h.injective, h.parity, h.gap_le⟩⟩

/-- The block rule is the signed-entry block rule with gap 500(n + n′)³. -/
lemma isBlockRule_iff_tauCeti :
    IsBlockRule γ γ' l l' ↔
      TauCeti.DiscreteSeries.IsBlockRule (500 * (card n + card n') ^ 3) s t γ γ' l l' :=
  ⟨fun h ↦ ⟨⟨hasGap_iff_tauCeti.1 h.hasGap_left, hasGap_iff_tauCeti.1 h.hasGap_right⟩,
      h.entries_of_le, h.entries_of_ge, h.sign_of_pos, h.sign_of_neg⟩,
    fun h ↦ ⟨hasGap_iff_tauCeti.2 h.left, hasGap_iff_tauCeti.2 h.right, h.entries_of_le,
      h.entries_of_ge, h.sign_of_pos, h.sign_of_neg⟩⟩

/-- The block rule is symmetric: for spaces S, T of ranks n, n' with signs s, t, parameters l = 2λ,
l' = 2λ', and γ = wt χ_S + n/2, γ' = wt χ_T + n'/2, if `IsBlockRule γ γ' l l'` holds then so does
`IsBlockRule γ' γ l' l`, with the roles of the two spaces exchanged. -/
theorem IsBlockRule.symm (h : IsBlockRule γ γ' l l') : IsBlockRule γ' γ l' l := by
  apply isBlockRule_iff_tauCeti.2
  simpa only [Nat.add_comm (card n) (card n')] using (isBlockRule_iff_tauCeti.1 h).symm

/-- If n ≤ n' and λ', −λ match for the oscillator pair, then each column c is matched with a row r:
the doubled shifted entries agree, and t_r s_c times them exceeds n'−n. -/
lemma IsMatch.exists_row_of_le (h : IsMatch (.std t s γ (-γ')) l' (-l)) (hle : card n ≤ card n')
    (c : n) :
    ∃ r : n', shiftedEntry γ (card n) l' r = shiftedEntry γ' (card n') l c ∧
      |(card n' : ℤ) - card n| < (t r * s c : ℤˣ) * shiftedEntry γ (card n) l' r := by
  obtain ⟨-, -, -, hcols⟩ := isMatch_std_iff.1 h
  have hdiff : (card n : ℤ) - card n' ≤ 0 := by omega
  exact (hcols c).resolve_right (hdiff.trans (abs_nonneg _)).not_gt

/-- Parameters λ, λ' on (S, T) satisfy the block rule for γ, γ' if and only if λ', −λ match for the
oscillator pair with rows for T and columns for S. -/
theorem isBlockRule_iff_isMatch :
    IsBlockRule γ γ' l l' ↔ IsMatch (.std t s γ (-γ')) l' (-l) := by
  rw [isBlockRule_iff_tauCeti, TauCeti.DiscreteSeries.isBlockRule_iff_isMatching, isMatch_std_iff]
  -- `TauCeti.DiscreteSeries.IsMatchedPair` is not exposed, so it is unfolded by hand.
  have e {c r} := @TauCeti.DiscreteSeries.isMatchedPair_iff _ _ _ _ s t γ γ' l l' c r
  exact ⟨fun ⟨⟨hg, hg'⟩, hr, hc⟩ ↦ ⟨hasGap_iff_tauCeti.2 hg, hasGap_iff_tauCeti.2 hg',
      fun r ↦ (hr r).imp_left fun ⟨c, h⟩ ↦ ⟨c, e.1 h⟩,
      fun c ↦ (hc c).imp_left fun ⟨r, h⟩ ↦ ⟨r, e.1 h⟩⟩,
    fun ⟨hg, hg', hr, hc⟩ ↦ ⟨⟨hasGap_iff_tauCeti.1 hg, hasGap_iff_tauCeti.1 hg'⟩,
      fun r ↦ (hr r).imp_left fun ⟨c, h⟩ ↦ ⟨c, e.2 h⟩,
      fun c ↦ (hc c).imp_left fun ⟨r, h⟩ ↦ ⟨r, e.2 h⟩⟩⟩

namespace IsBlockRule

variable (h : IsBlockRule γ γ' l l')
include h

/-- The block rule `IsBlockRule γ γ' l l'` is stated for spaces S, T of ranks n, n' with signs s, t,
doubled parameters l = 2λ, l' = 2λ', and γ = wt χ_S + n/2, γ' = wt χ_T + n'/2. It compares the
entries of λ shifted by −wt χ_T with those of λ' shifted by −wt χ_S. If it holds, then −λ, −λ'
satisfy it on (S⁻, T) for n − γ, n' − γ', that is, for the inverse characters: shifted entries and
the signs of S are negated. Here S⁻ is S with all signs negated, and `toHCParam s l` is l read as a
parameter for the signs s. -/
theorem neg :
    IsBlockRule (card n - γ) (card n' - γ') (toHCParam (-s) (-l)) (toHCParam t (-l')) :=
  isBlockRule_iff_tauCeti.2 (isBlockRule_iff_tauCeti.1 h).neg

/-- If γ and γ' are raised by integers u and u', then λ + u' and λ' + u still satisfy the block
rule: the shifted entries do not change. -/
theorem shift (u u' : ℤ) :
    IsBlockRule (γ + u) (γ' + u') (toHCParam s fun c : n ↦ l c + 2 * u')
      (toHCParam t fun r : n' ↦ l' r + 2 * u) :=
  isBlockRule_iff_tauCeti.2 ((isBlockRule_iff_tauCeti.1 h).shift u u')

end IsBlockRule

end BlockRule

end New

end
