module

import Mathlib.RingTheory.PiTensorProduct
import Std.Tactic.BVDecide.Normalize.BitVec
public import Lib.General.Algebra.AdicCompletion
import TauCeti.LinearAlgebra.Matrix.Divisibility
import Lib.General.Algebra.AbsIntegrallyClosed
import New.Reduction.Lattices.Colength

/-!
# The change of directions

This file gives matrices over the integers of `ℂ_p`, one for each place and height, that change
given directions. For a divisor `π` of `p`, the pairings `∑ β_a ^ p ^ e * β'_a` of new directions at
a place and at its partner become divisible by `π`, apart from the exempt pairs of heights, which
involve a marked place. The valuations of the determinants, one for each column, add up to at most
the deduction: `v(π)` times the sum of the numbers `New.deductionTerm`.

## Main definitions and results

* `New.deductionTerm`: the term of the deduction for a place, a partner and an exponent `e`.
* `New.CongruenceChoice`, `New.exists_congruenceChoice_cost_eq_and_covers`: which congruences are
  imposed for a place and a partner; a choice of cost `New.deductionTerm` covers the pairs of
  heights that are not exempt (`New.IsExemptPair`).
* `New.newDirection`, `New.exists_newDirection_dvd`: integral changes of direction at each place
  and height that make the pairings that are not exempt divisible by `π`, and whose determinants
  cost at most the deduction.

Notions from other files:
* `New.valRingCp p`: the integers of `ℂ_p`.
-/

@[expose] public section

/-!
## Changing the directions

Finitely many congruences on the rows of one matrix are met by elimination, at the price of the
product of the moduli.
-/

section NullFrames

open Finset Matrix

/-- For finitely many linear forms with coefficient vectors `A i` and moduli `α i` over the integers
`valRingCp p` of `ℂ_p`, there is a square matrix `g`, with determinant dividing the product of the
moduli, such that `α i` divides the value of the `i`-th form on every row of `g`. -/
lemma New.exists_det_dvd_prod_and_dvd_mulVec {p : ℕ} [Fact p.Prime] {ι : Type*} {m : ℕ}
    (t : Finset ι) (A : ι → Fin m → valRingCp p) (α : ι → valRingCp p) :
    ∃ g : Matrix (Fin m) (Fin m) (valRingCp p),
      g.det ∣ ∏ i ∈ t, α i ∧ ∀ i ∈ t, ∀ k : Fin m, α i ∣ (g *ᵥ A i) k := by
  -- Apply the coordinate divisibility conditions to the family of columns of `A`.
  obtain ⟨g, hg_det, hg⟩ := (colengthDvd_iInf_comap_span
    (LinearMap.proj (R := valRingCp p) (φ := fun _ : ι ↦ valRingCp p)) α t).exists_matrix
    (fun k i ↦ A i k) (fun _ ↦ Submodule.mem_top)
  simp only [Submodule.mem_iInf] at hg
  refine ⟨g, hg_det, fun i hi k ↦ ?_⟩
  simpa [mulVec, dotProduct, Ideal.mem_span_singleton] using hg k i hi

/-- Let `π` divide `p`, and let `root x` be a `p ^ e`-th root of `x`. If `root π` divides the linear
form `∑ root (y' a) * β a`, then `π` divides the pairing `∑ β a ^ p ^ e * y' a`, as `p ^ e`-th
powers are additive modulo `p`. -/
lemma New.dvd_sum_pow_mul_of_root_dvd {p : ℕ} [Fact p.Prime] {O n : Type*} [CommRing O] [Fintype n]
    {π : O} (hπ : π ∣ (p : O)) {e : ℕ} {root : O → O} (h_root : ∀ x : O, root x ^ p ^ e = x)
    {β y' : n → O} (h_dvd : root π ∣ ∑ a : n, root (y' a) * β a) :
    π ∣ ∑ a : n, β a ^ p ^ e * y' a := by
  have h := Matrix.pow_dvd_dotProduct_pow (e := e) Fact.out (d := root π) (by rwa [h_root])
    (x := β) (y := fun a ↦ root (y' a)) (by simpa only [dotProduct, mul_comm] using h_dvd)
  simpa only [dotProduct, h_root] using h

/-- The value of the form with coefficients `∑ a, x a * y a k` on a row `u` is the pairing of `x`
with the combination of the vectors `y · k` given by `u`. -/
lemma New.dotProduct_sum_mul {O n : Type*} [NonUnitalCommSemiring O] [Fintype n] {h : ℕ}
    (u : Fin h → O)
    (x : n → O) (y : n → ℕ → O) :
    (u ⬝ᵥ fun k : Fin h ↦ ∑ a : n, x a * y a k) =
      ∑ a : n, x a * (u ⬝ᵥ fun k : Fin h ↦ y a k) := by
  simp only [dotProduct, mul_sum, mul_left_comm]
  exact sum_comm

/-- The term of the deduction, in units of `v(π)`, for a place `σ`, a partner `σ'` and an exponent
`e`, when `κ σ h` is the number of columns of height `h` at `σ`, counted only for `h < n'`, and
`ev` is the set of marked places. Let `t σ` be the number of columns of height one (`0` if `σ` is
marked), `r σ` the number of columns of height other than one, and `B σ` the sum of their heights,
that is, their number of boxes. The term is the real number
`min (t σ / p ^ e) (r σ' + t σ') + r σ / p ^ e + min (B σ / p ^ e) (B σ')`. -/
noncomputable def New.deductionTerm {Φ : Type*} [DecidableEq Φ] (p : ℕ) (κ : Φ → ℕ → ℕ) (n' : ℕ)
    (ev : Finset Φ) (σ σ' : Φ) (e : ℕ) : ℝ :=
  let t (σ : Φ) : ℕ := ∑ h ∈ range n', if h = 1 ∧ σ ∉ ev then κ σ h else 0
  let r (σ : Φ) : ℕ := ∑ h ∈ range n', if h = 1 then 0 else κ σ h
  let B (σ : Φ) : ℕ := ∑ h ∈ range n', h * if h = 1 then 0 else κ σ h
  min (t σ / p ^ e : ℝ) (r σ' + t σ') + r σ / p ^ e + min (B σ / p ^ e : ℝ) (B σ')

/-- The pair of heights `h` at the place `σ` and `h'` at the place `σ'` is exempt for the set `ev`
of marked places: `h = 1`, and either `σ` is marked or `h' = 1` and `σ'` is marked. -/
def New.IsExemptPair {Φ : Type*} (ev : Finset Φ) (σ σ' : Φ) (h h' : ℕ) : Prop :=
  h = 1 ∧ (σ ∈ ev ∨ h' = 1 ∧ σ' ∈ ev)

/-- A choice of congruences for a place (the source) and its partner: for each height `h`, which
of four kinds of congruence are imposed on the rows of height `h`. -/
structure New.CongruenceChoice where
  /-- Congruences on all `h` entries of each row at the source. -/
  sourceEntries : ℕ → Bool
  /-- One congruence on the pairing of each row at the source with direction `0` at the partner. -/
  sourcePairing : ℕ → Bool
  /-- Congruences on all `h` entries of each row at the partner. -/
  partnerEntries : ℕ → Bool
  /-- One congruence on the pairing of each row at the partner with direction `0` at the source. -/
  partnerPairing : ℕ → Bool

/-- The two sides of a pairing from a place to its partner. -/
inductive New.PairingSide
  /-- The side of the place itself. -/
  | source
  /-- The side of the partner. -/
  | partner
  deriving DecidableEq

namespace New.PairingSide

instance : Fintype PairingSide where
  elems := {source, partner}
  complete side := by cases side <;> simp

/-- The place of a side, for a pairing from `σ` to `σ'`. -/
def place {Φ : Type*} (side : PairingSide) (σ σ' : Φ) : Φ :=
  match side with
  | source => σ
  | partner => σ'

/-- For a pairing at the exponent `e`, congruences on a side are taken modulo a `p ^ r`-th root of
`π`, where `r` is this number: `e` at the source and `0` at the partner. -/
def rootExponent (side : PairingSide) (e : ℕ) : ℕ :=
  match side with
  | source => e
  | partner => 0

/-- A sum over `PairingSide` splits as `f source + f partner`. -/
lemma sum_univ {M : Type*} [AddCommMonoid M] (f : PairingSide → M) :
    ∑ side : PairingSide, f side = f source + f partner :=
  sum_pair (by decide : source ≠ partner)

end New.PairingSide

namespace New.CongruenceChoice

variable (c : CongruenceChoice)

/-- The number of congruences on a row of height `h` at the source. -/
def sourceCount (h : ℕ) : ℕ :=
  (if c.sourcePairing h then 1 else 0) + h * if c.sourceEntries h then 1 else 0

/-- The number of congruences on a row of height `h` at the partner. -/
def partnerCount (h : ℕ) : ℕ :=
  (if c.partnerPairing h then 1 else 0) + h * if c.partnerEntries h then 1 else 0

/-- The number of congruences on the heights `h < N`, counted once for each of the `κ h` columns
at the source, with weight `1 / p ^ e`, and once for each of the `κ' h` columns at the partner. -/
noncomputable def cost (p e N : ℕ) (κ κ' : ℕ → ℕ) : ℝ :=
  ∑ h ∈ range N, (c.sourceCount h * κ h / p ^ e + c.partnerCount h * κ' h : ℝ)

/-- The pair of heights `h` at the source and `h'` at the partner is covered by one of the four
kinds of congruence. A congruence on a pairing counts only if the height on the other side is
one. -/
def Covers (h h' : ℕ) : Prop :=
  c.partnerPairing h' ∧ h = 1 ∨ c.partnerEntries h' ∨
    c.sourcePairing h ∧ h' = 1 ∨ c.sourceEntries h

/-- Whether a congruence is imposed on the rows of height `h` on the given side, on the pairing
(`none`) or on the entry `k` (`some k`). -/
def imposes (h : ℕ) : PairingSide → Option (Fin h) → Bool
  | .source, none => c.sourcePairing h
  | .source, some _ => c.sourceEntries h
  | .partner, none => c.partnerPairing h
  | .partner, some _ => c.partnerEntries h

lemma sum_imposes_source (h : ℕ) :
    ∑ form : Option (Fin h), (if c.imposes h .source form then 1 else 0) = c.sourceCount h :=
  calc _ = (if c.sourcePairing h then 1 else 0) +
        ∑ _k : Fin h, if c.sourceEntries h then 1 else 0 := Fintype.sum_option _
    _ = c.sourceCount h := by rw [sourceCount, Fin.sum_const, smul_eq_mul]

lemma sum_imposes_partner (h : ℕ) :
    ∑ form : Option (Fin h), (if c.imposes h .partner form then 1 else 0) = c.partnerCount h :=
  calc _ = (if c.partnerPairing h then 1 else 0) +
        ∑ _k : Fin h, if c.partnerEntries h then 1 else 0 := Fintype.sum_option _
    _ = c.partnerCount h := by rw [partnerCount, Fin.sum_const, smul_eq_mul]

/-- Columns of height `1` below `N` when the place is not marked (`!isMarked`). -/
private def oneCols (N : ℕ) (isMarked : Bool) (κ : ℕ → ℕ) : ℕ :=
  ∑ h ∈ range N, if h = 1 ∧ !isMarked then κ h else 0

/-- Columns of height other than `1` below `N`. -/
private def neOneCols (N : ℕ) (κ : ℕ → ℕ) : ℕ :=
  ∑ h ∈ range N, if h = 1 then 0 else κ h

/-- Boxes in columns of height other than `1` below `N`. -/
private def neOneBoxes (N : ℕ) (κ : ℕ → ℕ) : ℕ :=
  ∑ h ∈ range N, h * if h = 1 then 0 else κ h

/-- The congruence choice for a pair of places determined by whether the source and partner are
marked (`σMarked`, `σ'Marked`) and whether the two cost comparisons favour the source
(`oneAtSource`, `neOneAtSource`). -/
private def ofSides (σMarked σ'Marked oneAtSource neOneAtSource : Bool) :
    CongruenceChoice where
  sourceEntries h := if h = 1 then !σMarked && oneAtSource else neOneAtSource
  sourcePairing h := decide (h ≠ 1)
  partnerEntries h := decide (h ≠ 1) && !neOneAtSource
  partnerPairing h := !oneAtSource && (!decide (h = 1) || !σ'Marked)

/-- The weighted congruence count of `ofSides σMarked σ'Marked oneAtSource neOneAtSource` over
heights `h < N`, in terms of `oneCols`, `neOneCols`, and `neOneBoxes`. -/
private lemma cost_ofSides (σMarked σ'Marked oneAtSource neOneAtSource : Bool)
    (p e N : ℕ) (κ κ' : ℕ → ℕ) :
    (ofSides σMarked σ'Marked oneAtSource neOneAtSource).cost p e N κ κ' =
      (((if oneAtSource then oneCols N σMarked κ else 0) + neOneCols N κ +
        if neOneAtSource then neOneBoxes N κ else 0 : ℕ) : ℝ) / p ^ e +
      (((if oneAtSource then 0 else neOneCols N κ' + oneCols N σ'Marked κ') +
        if neOneAtSource then 0 else neOneBoxes N κ' : ℕ) : ℝ) := by
  let c := ofSides σMarked σ'Marked oneAtSource neOneAtSource
  -- The number of congruences on all columns at the source and at the partner, height by height.
  have source_sum : ∑ h ∈ range N, c.sourceCount h * κ h =
      (if oneAtSource then oneCols N σMarked κ else 0) + neOneCols N κ +
        if neOneAtSource then neOneBoxes N κ else 0 := by
    simp only [oneCols, neOneCols, neOneBoxes, ite_sum_zero, ← sum_add_distrib]
    refine sum_congr rfl fun h _ ↦ ?_
    by_cases h_one : h = 1 <;> cases σMarked <;>
      simp [c, ofSides, sourceCount, h_one, add_mul]
  have partner_sum : ∑ h ∈ range N, c.partnerCount h * κ' h =
      (if oneAtSource then 0 else neOneCols N κ' + oneCols N σ'Marked κ') +
        if neOneAtSource then 0 else neOneBoxes N κ' := by
    simp only [oneCols, neOneCols, neOneBoxes, ite_zero_sum, ← sum_add_distrib]
    refine sum_congr rfl fun h _ ↦ ?_
    by_cases h_one : h = 1 <;> cases σ'Marked <;>
      simp [c, ofSides, partnerCount, h_one, ← Bool.not_eq_true, ite_not, add_mul]
  have h_cost : c.cost p e N κ κ' =
      (∑ h ∈ range N, c.sourceCount h * κ h : ℕ) / p ^ e +
        (∑ h ∈ range N, c.partnerCount h * κ' h : ℕ) := by
    simp [cost, sum_add_distrib, Finset.sum_div]
  rw [h_cost, source_sum, partner_sum]

end New.CongruenceChoice

/-- For a place `σ`, a partner `σ'` and an exponent `e` there is a choice of congruences
(`CongruenceChoice`): for each height, whether a row at `σ`, and a row at `σ'`, gets one congruence
on its pairing with direction `0` at the other place, one on each entry, or both. Its `cost`, the
number of congruences on all columns with those at `σ` weighted by `1 / p ^ e`, equals
`deductionTerm`. Each pair of heights `h` at `σ` and `h'` at `σ'` that is not exempt is covered
(`Covers`): there are congruences on the entries of one of the two rows, or on the pairing of one of
them and the other height is one. -/
lemma New.exists_congruenceChoice_cost_eq_and_covers {Φ : Type*} [DecidableEq Φ] (p : ℕ)
    (κ : Φ → ℕ → ℕ) (N : ℕ) (marked : Finset Φ) (σ σ' : Φ) (e : ℕ) :
    ∃ c : CongruenceChoice,
      c.cost p e N (κ σ) (κ σ') = deductionTerm p κ N marked σ σ' e ∧
      ∀ h h' : ℕ, ¬IsExemptPair marked σ σ' h h' → c.Covers h h' := by
  -- The choice always pays for the columns of height other than one at `σ`, and takes the cheaper
  -- side in two comparisons.
  have h_deduction : deductionTerm p κ N marked σ σ' e =
      min (CongruenceChoice.oneCols N (decide (σ ∈ marked)) (κ σ) / p ^ e : ℝ)
          (CongruenceChoice.neOneCols N (κ σ') +
            CongruenceChoice.oneCols N (decide (σ' ∈ marked)) (κ σ')) +
        CongruenceChoice.neOneCols N (κ σ) / p ^ e +
        min (CongruenceChoice.neOneBoxes N (κ σ) / p ^ e : ℝ)
          (CongruenceChoice.neOneBoxes N (κ σ')) := by
    simp only [deductionTerm, CongruenceChoice.oneCols, CongruenceChoice.neOneCols,
      CongruenceChoice.neOneBoxes, Bool.not_eq_true', decide_eq_false_iff_not]
  -- The first minimum decides between the entries of height one at `σ` and the pairings at `σ'`,
  -- the second between the entries of the heights other than one at `σ` and at `σ'`.
  let oneAtSource : Prop :=
    (CongruenceChoice.oneCols N (decide (σ ∈ marked)) (κ σ) / p ^ e : ℝ) ≤
      CongruenceChoice.neOneCols N (κ σ') +
        CongruenceChoice.oneCols N (decide (σ' ∈ marked)) (κ σ')
  let neOneAtSource : Prop :=
    (CongruenceChoice.neOneBoxes N (κ σ) / p ^ e : ℝ) ≤ CongruenceChoice.neOneBoxes N (κ σ')
  refine ⟨.ofSides (decide (σ ∈ marked)) (decide (σ' ∈ marked))
      (decide oneAtSource) (decide neOneAtSource), ?_, fun (h h' : ℕ) not_exempt ↦ ?_⟩
  · rw [CongruenceChoice.cost_ofSides, h_deduction, min_def, min_def]
    simp only [decide_eq_true_eq]
    push_cast
    -- In each case of the two minima, both sides are the same sum.
    split_ifs <;> ring
  · -- A height `h = 1` is covered by the first minimum, since the places concerned are not marked;
    -- otherwise `h' = 1` is covered by the pairing at `σ`, and `h' ≠ 1` by the second minimum.
    simp only [CongruenceChoice.ofSides, CongruenceChoice.Covers, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    grind [IsExemptPair]

/-- The moduli of the congruences on the rows of height `h` at the place `τ`, when `c e σ` is the
choice of congruences for the place `σ` and its partner `pr e σ` at the exponent `e ∈ S`. They are
indexed by `e`, `σ`, the side of the pairing from `σ` to `pr e σ` and the form (`none` for the
pairing, `some k` for an entry). If `τ` is the place of that side and `c e σ` imposes the
congruence, the modulus is `root e` at `σ` and `root 0` at `pr e σ`; otherwise it is `1`. -/
def New.congruenceModulus {O Φ : Type*} [One O] [DecidableEq Φ] (pr : ℕ → Φ → Φ) (S : Finset ℕ)
    (root : ℕ → O) (c : ℕ → Φ → CongruenceChoice) (τ : Φ) (h : ℕ) :
    S × Φ × PairingSide × Option (Fin h) → O :=
  fun (e, σ, side, form) ↦
    if side.place σ (pr e σ) = τ ∧ (c e σ).imposes h side form then root (side.rootExponent e)
    else 1

/-- For a fixed exponent `e ∈ S`, place `σ`, pairing side `side`, and height `h`, the product over
all places `τ` and forms of `‖congruenceModulus pr S root c τ h (e, σ, side, form)‖ ^ κ τ h`
collapses to the single place `side.place σ (pr e σ)`, giving `‖π‖` raised to the number of imposed
congruences times `κ (side.place σ (pr e σ)) h / p ^ side.rootExponent e`. -/
private lemma New.prod_norm_congruenceModulus_side {p : ℕ} [Fact p.Prime] {Φ : Type*}
    [Fintype Φ] [DecidableEq Φ] (pr : ℕ → Φ → Φ) (S : Finset ℕ) (κ : Φ → ℕ → ℕ)
    {π : valRingCp p} {root : ℕ → valRingCp p} (c : ℕ → Φ → CongruenceChoice)
    (e : S) (σ : Φ) (side : PairingSide) (h : ℕ)
    (h_root : root (side.rootExponent e) ^ p ^ side.rootExponent e = π) :
    ∏ τ : Φ, ∏ form : Option (Fin h),
        ‖congruenceModulus pr S root c τ h (e, σ, side, form)‖ ^ κ τ h =
      ‖π‖ ^ (((∑ form : Option (Fin h), if (c e σ).imposes h side form then 1 else 0 : ℕ) *
          κ (side.place σ (pr e σ)) h : ℝ) / p ^ side.rootExponent e) := by
  have norm_root : ‖root (side.rootExponent e)‖ = ‖π‖ ^ (p ^ side.rootExponent e : ℝ)⁻¹ := by
    rw [← h_root, norm_pow, ← Nat.cast_pow,
      Real.pow_rpow_inv_natCast (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  rw [Finset.prod_eq_single (side.place σ (pr e σ))
    (fun τ _ hτ ↦ by simp [congruenceModulus, Ne.symm hτ]) (by simp)]
  simp only [congruenceModulus, true_and, ← pow_boole, norm_pow, ← pow_mul, prod_pow_eq_pow_sum,
    ← sum_mul]
  simp only [norm_root, ← Real.rpow_mul_natCast (norm_nonneg π), Nat.cast_mul, div_eq_inv_mul]

/-- Let `c e σ` be a choice of congruences for each exponent `e ∈ S`, place `σ` and partner
`pr e σ`, let `κ τ h` be the number of columns of height `h` at the place `τ`, and let `root e` be a
`p ^ e`-th root of `π`. The modulus `congruenceModulus` of the congruence indexed by
`(e, σ, side, form)`, on the rows of height `h` at `τ`, is `root e` at the side `σ` and `root 0` at
the side `pr e σ`, if that side is the place `τ` and the congruence is imposed; otherwise it is `1`.
The product of all moduli, over all `τ` and `h < N` and once for each of the `κ τ h` columns, has
norm `‖π‖` raised to the sum over `e` and `σ` of the `cost` of `c e σ`: the number of congruences
imposed on all columns of height less than `N` at `σ`, divided by `p ^ e`, plus the number of those
at `pr e σ`. -/
lemma New.norm_rpow_sum_cost_eq_prod_congruenceModulus {p : ℕ} [Fact p.Prime] {Φ : Type*}
    [Fintype Φ]
    [DecidableEq Φ] (pr : ℕ → Φ → Φ) (S : Finset ℕ) (N : ℕ) (κ : Φ → ℕ → ℕ) {π : valRingCp p}
    {root : ℕ → valRingCp p} (h_root : ∀ e : ℕ, root e ^ p ^ e = π)
    (c : ℕ → Φ → CongruenceChoice) :
    ‖π‖ ^ ∑ e ∈ S, ∑ σ : Φ, (c e σ).cost p e N (κ σ) (κ (pr e σ)) =
      ∏ τ : Φ, ∏ h : Fin N,
        ‖∏ i : S × Φ × PairingSide × Option (Fin h), congruenceModulus pr S root c τ h i‖ ^
          κ τ h := by
  -- Regroup the product of moduli by `(e, σ, side)` and height `h`, with the place `τ` innermost.
  have h_swap :
      ∏ τ : Φ, ∏ h : Fin N,
          ‖∏ i : S × Φ × PairingSide × Option (Fin h), congruenceModulus pr S root c τ h i‖ ^
            κ τ h =
        ∏ e : S, ∏ σ : Φ, ∏ side : PairingSide, ∏ h : Fin N, ∏ τ : Φ,
          ∏ form : Option (Fin h), ‖congruenceModulus pr S root c τ h (e, σ, side, form)‖ ^
            κ τ h := by
    simp only [norm_prod, Fintype.prod_prod_type, ← Finset.prod_pow]
    rw [← Fintype.prod_prod_type']
    simp_rw [Finset.prod_comm (s := (univ : Finset (Φ × Fin N)))]
    simp only [Fintype.prod_prod_type,
      Finset.prod_comm (s := (univ : Finset Φ)) (t := (univ : Finset (Fin N)))]
  -- Evaluate each side at its own place and collect the exponents into `(c e σ).cost`.
  rw [h_swap]
  simp only [prod_norm_congruenceModulus_side pr S κ c _ _ _ _ (h_root _)]
  simp (disch := exact fun _ _ ↦ by positivity) only [← Real.rpow_sum_of_nonneg (norm_nonneg π),
    ← S.sum_coe_sort]
  congr! 3 with e _ σ
  simp [PairingSide.sum_univ, PairingSide.place, PairingSide.rootExponent, CongruenceChoice.cost,
    ← CongruenceChoice.sum_imposes_source, ← CongruenceChoice.sum_imposes_partner,
    sum_range, sum_add_distrib]

/-- Coordinate `a` of the new direction `k` for the place `τ` and the height `h`: the combination
`∑ k' : Fin h, g τ h k k' * y τ a k'` of the given directions `y τ · k'`. -/
def New.newDirection {Φ n R : Type} [Semiring R] (g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) R)
    (y : Φ → n → ℕ → R) (τ : Φ) (h : ℕ) (k : Fin h) (a : n) : R :=
  g τ h k ⬝ᵥ fun k' : Fin h ↦ y τ a k'

/-- The linear forms on the rows of height `h` at the place `τ`, paired with `congruenceModulus`.
They are indexed by `e ∈ S`, `σ`, the side of the pairing from `σ` to `pr e σ`, and the form
(`none` for the pairing with direction `0` at the other place, taking `p ^ e`-th roots at the source
and `p ^ e`-th powers at the partner; `some l` for the `l`-th entry of the row). -/
def New.congruenceForm {O Φ n : Type*} [Semiring O] [Fintype n] (p : ℕ) (pr : ℕ → Φ → Φ)
    (S : Finset ℕ) (root : ℕ → O → O) (y : Φ → n → ℕ → O) (τ : Φ) (h : ℕ) :
    S × Φ × PairingSide × Option (Fin h) → Fin h → O
  | (e, σ, .source, none) => fun k ↦ ∑ a : n, root e (y (pr e σ) a 0) * y τ a k
  | (e, σ, .partner, none) => fun k ↦ ∑ a : n, y σ a 0 ^ p ^ (e : ℕ) * y τ a k
  | (_, _, _, some l) => Pi.single l 1

/-- If every entry of the `k`-th row of `g τ h` is divisible by `d`, then every coordinate of
`newDirection g y τ h k` is divisible by `d`. -/
private lemma New.dvd_newDirection_of_forall_dvd {O Φ n : Type} [CommRing O]
    {g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) O} {y : Φ → n → ℕ → O} {τ : Φ} {h : ℕ} {k : Fin h}
    {d : O} (h_entry : ∀ j : Fin h, d ∣ g τ h k j) (a : n) :
    d ∣ newDirection g y τ h k a := by
  simpa only [newDirection, dotProduct] using dvd_sum fun j _ ↦ (h_entry j).mul_right _

/-- Height-1 source case of `New.dvd_sum_pow_mul_newDirection_of_covers`: when `h = 1` and the
partner congruence form `none` at `(e, τ)` is divisible by `π`, the pairing
`∑ a, newDirection g y τ 1 k a ^ p ^ e * newDirection g y (pr e τ) h' k' a` is divisible by `π`. -/
private lemma New.dvd_sum_pow_mul_newDirection_of_partner_dvd {p : ℕ} {O Φ n : Type} [CommRing O]
    [Fintype n] {π : O} {pr : ℕ → Φ → Φ} {S : Finset ℕ} {root : ℕ → O → O}
    {y : Φ → n → ℕ → O} {g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) O}
    {e : ℕ} (he : e ∈ S) {τ : Φ} {k : Fin 1} {h' : ℕ} {k' : Fin h'}
    (h_dvd : π ∣ g (pr e τ) h' k' ⬝ᵥ
      congruenceForm p pr S root y (pr e τ) h' (⟨e, he⟩, τ, .partner, none)) :
    π ∣ ∑ a : n, newDirection g y τ 1 k a ^ p ^ e * newDirection g y (pr e τ) h' k' a := by
  -- `newDirection g y τ 1 k` is a multiple of the first direction at `τ`, and `π` divides its
  -- pairing with `newDirection g y (pr e τ) h' k'`.
  have h_pair : π ∣ ∑ a : n, y τ a 0 ^ p ^ e * newDirection g y (pr e τ) h' k' a := by
    simpa only [congruenceForm, newDirection, dotProduct_sum_mul] using h_dvd
  have h_factor : ∑ a : n, newDirection g y τ 1 k a ^ p ^ e * newDirection g y (pr e τ) h' k' a =
      g τ 1 k 0 ^ p ^ e * ∑ a : n, y τ a 0 ^ p ^ e * newDirection g y (pr e τ) h' k' a := by
    simp [newDirection, dotProduct, mul_pow, mul_sum, mul_assoc]
  simpa only [h_factor] using h_pair.mul_left _

/-- Height-1 partner case of `New.dvd_sum_pow_mul_newDirection_of_covers`: when `h' = 1`, `π ∣ p`,
`root e` is a `p ^ e`-th root, and the source congruence form `none` at `(e, τ)` is divisible by
`root e π`, the pairing `∑ a, newDirection g y τ h k a ^ p ^ e * newDirection g y (pr e τ) 1 k' a`
is divisible by `π`. -/
private lemma New.dvd_sum_pow_mul_newDirection_of_source_dvd {p : ℕ} [Fact p.Prime] {O Φ n : Type}
    [CommRing O] [Fintype n] {π : O} (hπ : π ∣ (p : O)) {pr : ℕ → Φ → Φ} {S : Finset ℕ}
    {root : ℕ → O → O} {e : ℕ} (h_root_e : ∀ x : O, root e x ^ p ^ e = x)
    {y : Φ → n → ℕ → O} {g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) O}
    (he : e ∈ S) {τ : Φ} {h : ℕ} {k : Fin h} {k' : Fin 1}
    (h_dvd : root e π ∣ g τ h k ⬝ᵥ
      congruenceForm p pr S root y τ h (⟨e, he⟩, τ, .source, none)) :
    π ∣ ∑ a : n, newDirection g y τ h k a ^ p ^ e * newDirection g y (pr e τ) 1 k' a := by
  -- `newDirection g y (pr e τ) 1 k'` is a multiple of the first direction at the partner, and its
  -- pairing with `newDirection g y τ h k` is divisible by `π` through one congruence modulo
  -- `root e π`.
  have h_form : root e π ∣ ∑ a : n, root e (y (pr e τ) a 0) * newDirection g y τ h k a := by
    simpa only [congruenceForm, newDirection, dotProduct_sum_mul] using h_dvd
  have h_pair : π ∣ ∑ a : n, newDirection g y τ h k a ^ p ^ e * y (pr e τ) a 0 :=
    dvd_sum_pow_mul_of_root_dvd hπ h_root_e h_form
  have h_factor : ∑ a : n, newDirection g y τ h k a ^ p ^ e * newDirection g y (pr e τ) 1 k' a =
      g (pr e τ) 1 k' 0 * ∑ a : n, newDirection g y τ h k a ^ p ^ e * y (pr e τ) a 0 := by
    simp [newDirection, dotProduct, mul_sum, mul_left_comm]
  simpa only [h_factor] using h_pair.mul_left _

/-- If the rows of `g τ h` satisfy the congruences of `congruenceForm` modulo `congruenceModulus`
for the choices `c`, where `π ∣ p` and `root e x` is a `p ^ e`-th root of `x`, then for `e ∈ S`
every pair of heights `(h, h')` covered by `c e τ` gives new directions whose pairing
`∑ a, β a ^ p ^ e * β' a` is divisible by `π`. -/
lemma New.dvd_sum_pow_mul_newDirection_of_covers {p : ℕ} [Fact p.Prime] {O Φ n : Type} [CommRing O]
    [DecidableEq Φ] [Fintype n] {π : O} (hπ : π ∣ (p : O)) {pr : ℕ → Φ → Φ} {S : Finset ℕ}
    {root : ℕ → O → O} (h_root : ∀ (e : ℕ) (x : O), root e x ^ p ^ e = x)
    {c : ℕ → Φ → CongruenceChoice} {y : Φ → n → ℕ → O}
    {g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) O}
    (h_dvd : ∀ (τ : Φ) (h : ℕ) (i : S × Φ × PairingSide × Option (Fin h)) (k : Fin h),
      congruenceModulus pr S (fun e : ℕ ↦ root e π) c τ h i ∣
        (g τ h *ᵥ congruenceForm p pr S root y τ h i) k)
    {e : ℕ} (he : e ∈ S) {τ : Φ} {h : ℕ} {k : Fin h} {h' : ℕ} {k' : Fin h'}
    (h_cov : (c e τ).Covers h h') :
    π ∣ ∑ a : n, newDirection g y τ h k a ^ p ^ e * newDirection g y (pr e τ) h' k' a := by
  have source_dvd (form : Option (Fin h)) (h_imposed : (c e τ).imposes h .source form) :
      root e π ∣ g τ h k ⬝ᵥ congruenceForm p pr S root y τ h (⟨e, he⟩, τ, .source, form) := by
    simpa [congruenceModulus, PairingSide.place, PairingSide.rootExponent, h_imposed, mulVec] using
      h_dvd τ h (⟨e, he⟩, τ, .source, form) k
  have partner_dvd (form : Option (Fin h')) (h_imposed : (c e τ).imposes h' .partner form) :
      π ∣ g (pr e τ) h' k' ⬝ᵥ
        congruenceForm p pr S root y (pr e τ) h' (⟨e, he⟩, τ, .partner, form) := by
    have h_root_zero : root 0 π = π := by simpa using h_root 0 π
    simpa [congruenceModulus, PairingSide.place, PairingSide.rootExponent, h_imposed, h_root_zero,
      mulVec] using h_dvd (pr e τ) h' (⟨e, he⟩, τ, .partner, form) k'
  obtain ⟨h_imposed, rfl⟩ | h_imposed | ⟨h_imposed, rfl⟩ | h_imposed := h_cov
  · exact dvd_sum_pow_mul_newDirection_of_partner_dvd he (partner_dvd none h_imposed)
  · -- All entries of the row at the partner are divisible by `π`, hence so is the new direction.
    have h_entry (j : Fin h') : π ∣ g (pr e τ) h' k' j := by
      simpa [congruenceForm] using partner_dvd (some j) h_imposed
    exact dvd_sum fun a _ ↦ (dvd_newDirection_of_forall_dvd h_entry a).mul_left _
  · exact dvd_sum_pow_mul_newDirection_of_source_dvd hπ (h_root e) he (source_dvd none h_imposed)
  · -- All entries of the row at `τ` are divisible by `root e π`, hence so is the source direction.
    have h_entry (j : Fin h) : root e π ∣ g τ h k j := by
      simpa [congruenceForm] using source_dvd (some j) h_imposed
    have h_pow (a : n) : π ∣ newDirection g y τ h k a ^ p ^ e := by
      simpa only [h_root] using
        pow_dvd_pow_of_dvd (dvd_newDirection_of_forall_dvd h_entry a) (p ^ e)
    exact dvd_sum fun a _ ↦ (h_pow a).mul_right _

/-- **Changing the directions.** Let `π` divide `p` in the integers `valRingCp p` of `ℂ_p`, and let
`y τ a k'` be coordinate `a` of direction `k'` at the place `τ`. There are square matrices `g τ h`,
one for each place and height, such that the new directions `newDirection g y τ h k a = ∑ k' : Fin
h, g τ h k k' * y τ a k'` have two properties. First, for `e ∈ S`, the pairing
`∑ a, β a ^ p ^ e * β' a` of a new direction `β` of height `h` at `τ` with a new direction `β'` of
height `h'` at the partner `pr e τ` is divisible by `π`, unless the pair of heights is exempt.
Second, the determinants of the `g τ h`, one for each of the `κ τ h` columns of height `h < N`, have
total valuation at most `v(π)` times the sum of `deductionTerm` over `e ∈ S` and places `τ`. -/
lemma New.exists_newDirection_dvd {p : ℕ} [Fact p.Prime] {Φ n : Type} [Fintype Φ] [DecidableEq Φ]
    [Fintype n] {π : valRingCp p} (hπ : π ∣ p) (pr : ℕ → Φ → Φ) (S : Finset ℕ) (N : ℕ)
    (κ : Φ → ℕ → ℕ) (marked : Finset Φ) (y : Φ → n → ℕ → valRingCp p) :
    ∃ g : Φ → ∀ h : ℕ, Matrix (Fin h) (Fin h) (valRingCp p),
      (∀ e ∈ S, ∀ (τ : Φ) (h : ℕ) (k : Fin h) (h' : ℕ) (k' : Fin h'),
        ¬IsExemptPair marked τ (pr e τ) h h' →
          π ∣ ∑ a : n, newDirection g y τ h k a ^ p ^ e * newDirection g y (pr e τ) h' k' a) ∧
      ‖(π : ℂ_[p])‖ ^ ∑ e ∈ S, ∑ τ : Φ, deductionTerm p κ N marked τ (pr e τ) e ≤
        ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
  -- A pairing from `σ` to `pr e σ` is made divisible by congruences on the rows of `g`, either at
  -- `σ` modulo a `p ^ e`-th root of `π` or at `pr e σ` modulo `π`. The forms depend on `y` only,
  -- so all congruences on one matrix are collected and imposed together.
  have exists_root (e : ℕ) (x : valRingCp p) : ∃ r : valRingCp p, r ^ p ^ e = x :=
    (Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ_[p]).exists_pow_eq (p ^ e) x
  choose root h_root using exists_root
  have exists_choice (e : ℕ) (σ : Φ) : ∃ c : CongruenceChoice,
      c.cost p e N (κ σ) (κ (pr e σ)) = deductionTerm p κ N marked σ (pr e σ) e ∧
      ∀ h h' : ℕ, ¬IsExemptPair marked σ (pr e σ) h h' → c.Covers h h' :=
    exists_congruenceChoice_cost_eq_and_covers p κ N marked σ (pr e σ) e
  choose c cost_eq cover using exists_choice
  let α (τ : Φ) (h : ℕ) : S × Φ × PairingSide × Option (Fin h) → valRingCp p :=
    congruenceModulus pr S (fun e : ℕ ↦ root e π) c τ h
  let A (τ : Φ) (h : ℕ) : S × Φ × PairingSide × Option (Fin h) → Fin h → valRingCp p :=
    congruenceForm p pr S root y τ h
  have exists_matrix (τ : Φ) (h : ℕ) : ∃ g : Matrix (Fin h) (Fin h) (valRingCp p),
      g.det ∣ ∏ i, α τ h i ∧ ∀ i ∈ univ, ∀ k : Fin h, α τ h i ∣ (g *ᵥ A τ h i) k :=
    exists_det_dvd_prod_and_dvd_mulVec univ (A τ h) (α τ h)
  choose g det_dvd row_dvd using exists_matrix
  refine ⟨g, fun e he τ h k h' k' not_exempt ↦
    dvd_sum_pow_mul_newDirection_of_covers hπ h_root
      (fun τ h i k ↦ row_dvd τ h i (mem_univ _) k) he (cover e τ h h' not_exempt), ?_⟩
  -- The cost: `det (g τ h)` divides the product of the moduli, whose norm is known.
  calc ‖π‖ ^ ∑ e ∈ S, ∑ τ : Φ, deductionTerm p κ N marked τ (pr e τ) e
      = ∏ τ : Φ, ∏ h : Fin N, ‖∏ i, α τ h i‖ ^ κ τ h := by
        simp only [← cost_eq]
        exact norm_rpow_sum_cost_eq_prod_congruenceModulus pr S N κ (fun e : ℕ ↦ h_root e π) c
    _ ≤ ∏ τ : Φ, ∏ h : Fin N, ‖((g τ h).det : ℂ_[p])‖ ^ κ τ h := by
      gcongr with τ _ h
      exact valRingCp.dvd_iff_norm_le.1 (det_dvd τ h)

end NullFrames
