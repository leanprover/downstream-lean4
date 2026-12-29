module

import TauCeti.RepresentationTheory.DiscreteSeries.CenterSystem
public import Lib.DiscreteSeries.Theta.BlockRule

/-!
# Inserting a block into a parameter

The parameters of all chains and grids of spaces are built in one way. There are a stem and a finite
set C of centres, each with a length and a kind, down or up. For B ⊆ C the vector λ⁺_B consists of
the stem and the blocks c + [l_c], c ∈ B, and the sign of an entry is −1 to the power of the number
of centres outside B that are down and above it or up and below it. The parameter λ_B is λ⁺_B
lowered by ½ or by 0, as the parity of the rank requires. Everything is at one infinite place, and
entries are doubled.

* `New.CentreSystem`, `New.CentreSystem.IsSeparated`, `New.CentreSystem.IsParam`: the data, the
  conditions on parities and distances, and the parameter λ_B on a space with these signs, up to a
  common sign σ.
* `New.CentreSystem.IsParam.isBlockRule_insert_of_down`,
  `New.CentreSystem.IsParam.isBlockRule_neg_insert_of_up`: the parameters before and after the
  insertion of a block correspond (`New.IsBlockRule`): the parameters themselves for a down centre,
  their negatives for an up centre.

Notions from other files:
* `HCParam s`: integer vectors l = 2λ indexed by the coordinates of a space with signs s.
* `HCParam.HasGap l h`: the entries of λ are distinct and lie in (n − 1)/2 + ℤ, n the rank, and
  entries at coordinates of opposite signs are at least h apart.
* `centeredBlock e d`: the doubled entries of e + [d], where [d] = ((d−1)/2, (d−3)/2, …, (1−d)/2).
* `IsBlockRule γ γ' l l'`, for spaces of ranks n, n': both parameters have a large gap; after
  shifting λ by n'/2 − γ' and λ' by n/2 − γ, the longer one is the shorter one together with a block
  centred at 0; and the two coordinates of a common shifted entry have equal signs if the entry is
  positive and opposite signs if it is negative.
-/

@[expose] public section

namespace New

open Fintype Finset
open TauCeti.DiscreteSeries (CenterSystem centeredBlock)

/-- A stem and a finite set of centres at one place. Each centre has a value, a length and a kind,
down or up. The entries of the stem are doubled; the values of the centres are not. -/
structure CentreSystem (ι : Type) where
  /-- The finite set C of centres. -/
  centres : Finset ι
  /-- The value of a centre. -/
  center : ι → ℤ
  /-- The length of the block that belongs to a centre. -/
  length : ι → ℕ
  /-- The kind of a centre: `true` for up, `false` for down. -/
  isUp : ι → Bool
  /-- The doubled entries of the stem. -/
  stem : Finset ℤ

namespace CentreSystem

section Definitions

variable {ι : Type} [DecidableEq ι] (X : CentreSystem ι)

/-- The doubled entries of the block c + [l_c], centred at the value of c and of length l_c. -/
def block (c : ι) : Finset ℤ := centeredBlock (X.center c) (X.length c)

/-- The doubled entries of λ⁺_B: the stem and the blocks of the centres in B. -/
def entries (B : Finset ι) : Finset ℤ := X.stem ∪ B.biUnion X.block

/-- The rank n_B: the length of the stem plus the lengths of the blocks in B. -/
def rank (B : Finset ι) : ℕ := #X.stem + ∑ c ∈ B, X.length c

/-- The doubled difference of λ⁺_B and λ_B: it is 1 if the length of the stem and #B are odd, and
0 otherwise. -/
def lowering (B : Finset ι) : ℤ := if Odd #X.stem ∧ Odd #B then 1 else 0

/-- The centre c counts for the doubled entry y: it is down and above y/2, or up and below y/2. -/
def CountsFor (c : ι) (y : ℤ) : Prop :=
  if X.isUp c then 2 * X.center c < y else y < 2 * X.center c

instance (c : ι) (y : ℤ) : Decidable (X.CountsFor c y) := by
  unfold CountsFor
  infer_instance

/-- The sign of the doubled entry y of λ⁺_B: it is −1 exactly if an odd number of the centres
outside B count for y. -/
def sign (B : Finset ι) (y : ℤ) : ℤˣ := (-1) ^ #{c ∈ X.centres \ B | X.CountsFor c y}

/-- All lengths have one parity, the stem lies in ½ + ℤ or in ℤ as they are even or odd, and each
centre c is at a distance of at least (h + l_c)/2 from the stem and from the other blocks. -/
structure IsSeparated (h : ℕ) : Prop where
  /-- The blocks have lengths of the same parity as the stem. -/
  length_mod_two : ∀ c ∈ X.centres, X.length c % 2 = #X.stem % 2
  /-- The doubled entries of the stem are odd if its length is even, and even if it is odd. -/
  odd_add_card : ∀ y ∈ X.stem, Odd (y + #X.stem)
  /-- The centres are far from the stem. -/
  stem_far : ∀ c ∈ X.centres, ∀ y ∈ X.stem, (h + X.length c : ℤ) ≤ |y - 2 * X.center c|
  /-- The centres are far from the blocks of the other centres. -/
  block_far : ∀ c ∈ X.centres, ∀ c' ∈ X.centres, c' ≠ c →
    ∀ y ∈ X.block c', (h + X.length c : ℤ) ≤ |y - 2 * X.center c|

/-- The vector l lists 2λ_B on a space of rank n_B, whose signs are those of the entries of λ⁺_B
times the common sign σ. -/
structure IsParam (B : Finset ι) (σ : ℤˣ) {n : Type} [Fintype n] {s : n → ℤˣ} (l : HCParam s) :
    Prop where
  /-- The space has rank n_B. -/
  card_eq : card n = X.rank B
  /-- Before the lowering the entries are those of λ⁺_B. -/
  image_eq : univ.image (fun x : n ↦ l x + X.lowering B) = X.entries B
  /-- The sign of a coordinate is σ times the sign of its entry. -/
  sign_eq : ∀ x : n, s x = σ * X.sign B (l x + X.lowering B)

end Definitions

/-- Dropping centres keeps the separation: if `X` is separated with gap h, then so is the system
with the same data and a subset C of the centres. -/
lemma IsSeparated.subset {ι : Type} {X : CentreSystem ι} {h : ℕ} (hX : X.IsSeparated h)
    {C : Finset ι} (hC : C ⊆ X.centres) : IsSeparated { X with centres := C } h where
  length_mod_two c hc := hX.length_mod_two c (hC hc)
  odd_add_card := hX.odd_add_card
  stem_far c hc := hX.stem_far c (hC hc)
  block_far c hc c' hc' := hX.block_far c (hC hc) c' (hC hc')

variable {ι : Type} [DecidableEq ι] (X : CentreSystem ι) {B : Finset ι} {h : ℕ}

/-- Restrict to the finite type of centres of `X`. The ambient index type can be infinite. -/
private def finiteSystem : CenterSystem X.centres where
  stem := X.stem
  center c := X.center c
  length c := X.length c
  kind c := if X.isUp c then .up else .down

private def selected (B : Finset ι) : Finset X.centres :=
  B.subtype (· ∈ X.centres)

private theorem selected_map (hB : B ⊆ X.centres) :
    (X.selected B).map (Function.Embedding.subtype _) = B :=
  Finset.subtype_map_of_mem fun _ hx ↦ hB hx

private theorem selected_entries (hB : B ⊆ X.centres) :
    X.finiteSystem.entries (X.selected B) = X.entries B := by
  conv_rhs => rw [← X.selected_map hB]
  ext y
  simp [CenterSystem.mem_entries, entries, block, finiteSystem]

private theorem selected_rank (hB : B ⊆ X.centres) :
    X.finiteSystem.rank (X.selected B) = X.rank B := by
  conv_rhs => rw [← X.selected_map hB]
  simp [CenterSystem.rank_def, rank, finiteSystem]

private theorem selected_lowering (hB : B ⊆ X.centres) :
    (X.finiteSystem.lowering (X.selected B) : ℤ) = X.lowering B := by
  conv_rhs => rw [← X.selected_map hB]
  simp only [CenterSystem.lowering_eq_mod_two, finiteSystem, lowering, card_map, ← Nat.odd_mul]
  split_ifs with h <;> simp only [Nat.odd_iff] at h <;> omega

omit [DecidableEq ι] in
private theorem selected_flips (c : X.centres) (y : ℤ) :
    X.finiteSystem.Flips c y ↔ X.CountsFor c y := by
  cases hc : X.isUp c <;> simp [CenterSystem.flips_iff, finiteSystem, CountsFor, hc]

private theorem selected_sign (B : Finset ι) (y : ℤ) :
    X.finiteSystem.sign (X.selected B) y = X.sign B y := by
  classical
  have eq_sets : ((X.selected B)ᶜ.filter fun c ↦ X.finiteSystem.Flips c y).map
      (Function.Embedding.subtype _) = {c ∈ X.centres \ B | X.CountsFor c y} := by
    ext c
    simp [X.selected_flips, selected, and_comm, and_assoc]
  rw [CenterSystem.sign_def, sign, ← eq_sets, Finset.card_map]

omit [DecidableEq ι] in
/-- Restricting a separated `CentreSystem` `X` on `ℕ ⊕ ℕ` to its `Finset` `X.finiteSystem`
preserves separation: the parity condition follows from `X.length_mod_two` at each centre, and
distinctness of block indices lifts cleanly to `ℕ ⊕ ℕ`. -/
private theorem finite_separated (hX : X.IsSeparated h) : X.finiteSystem.IsSeparated h where
  even_length_add_card c := by
    have hpar := hX.length_mod_two c c.property
    change Even (X.length c + #X.stem)
    rw [Nat.even_iff]
    omega
  odd_add_card := hX.odd_add_card
  le_abs_sub_of_mem_stem c := hX.stem_far c c.property
  le_abs_sub_of_mem_centeredBlock c d hcd :=
    hX.block_far c c.property d d.property (fun eq ↦ hcd (Subtype.ext eq.symm))

private theorem selected_insert (B : Finset ι) {c : ι} (hc : c ∈ X.centres) :
    X.selected (insert c B) = insert ⟨c, hc⟩ (X.selected B) := by
  ext x
  simp [selected, Subtype.ext_iff]

private theorem finite_param {n : Type} [Fintype n] {s : n → ℤˣ} {σ : ℤˣ} {l : HCParam s}
    (hB : B ⊆ X.centres) (hl : X.IsParam B σ l) :
    X.finiteSystem.IsParam (X.selected B) σ s l where
  card_eq := hl.card_eq.trans (X.selected_rank hB).symm
  image_eq := by simpa only [X.selected_lowering hB, X.selected_entries hB] using hl.image_eq
  sign_eq i := by simpa only [X.selected_lowering hB, X.selected_sign] using hl.sign_eq i

variable {ι : Type} [DecidableEq ι] {X : CentreSystem ι} {h : ℕ} {B : Finset ι} {c : ι} {y : ℤ}

/-- Inserting a centre `c` into `B` adjoins `X.block c` to the entries `X.entries B`. -/
lemma entries_insert : X.entries (insert c B) = X.entries B ∪ X.block c := by
  rw [entries, entries, biUnion_insert, union_comm (X.block c), union_assoc]

/-- Inserting the block of a centre c outside B changes the sign of the doubled entry y exactly if
c counts for y (it is down and above y/2, or up and below y/2). -/
lemma sign_eq_ite_sign_insert (hc : c ∈ X.centres) (hcB : c ∉ B) :
    X.sign B y = if X.CountsFor c y then -X.sign (insert c B) y else X.sign (insert c B) y := by
  have hnot : (⟨c, hc⟩ : X.centres) ∉ X.selected B := by simpa [selected] using hcB
  by_cases h : X.CountsFor c y <;>
    simp [← X.selected_sign, X.selected_insert B hc, CenterSystem.sign_insert hnot,
      X.selected_flips, h]

variable {n n' : Type} [Fintype n] [Fintype n'] {s : n → ℤˣ} {t : n' → ℤˣ}
  {l : HCParam s} {l' : HCParam t} {σ : ℤˣ}

/-- The finite system read off the selected centres sees the list of `insert c B` as that of the
selected centres of `B` with `c` adjoined: `finite_param` for `insert c B`, with the selection of
`insert c B` rewritten by `selected_insert`. -/
private theorem finite_param_insert (hB : B ⊆ X.centres) (hc : c ∈ X.centres)
    (hl' : X.IsParam (insert c B) σ l') :
    X.finiteSystem.IsParam (insert ⟨c, hc⟩ (X.selected B)) σ t l' := by
  have h := X.finite_param (insert_subset hc hB) hl'
  rwa [X.selected_insert B hc] at h

/-- If l lists 2λ_B on the space with signs s and common sign σ, then it lists 2λ_B on the opposite
space, with signs −s and common sign −σ (`toHCParam (-s) l` is l, read for the signs −s). -/
lemma IsParam.neg_signs (hl : X.IsParam B σ l) : X.IsParam B (-σ) (toHCParam (-s) l) where
  card_eq := hl.card_eq
  image_eq := hl.image_eq
  sign_eq x := by rw [Pi.neg_apply, hl.sign_eq, neg_mul]

/-- Let X be a system with separation h and B a set of its centres. Let l list 2λ_B on a space of
rank n: λ_B consists of the stem and the blocks of the centres in B, lowered by ½ or 0, and the
sign of a coordinate is σ times −1 to the number of centres outside B that count for its entry.
Then l has gap h: its entries are distinct and congruent to n − 1 mod 2, and the entries of λ_B at
coordinates of opposite signs are at least h apart. -/
theorem IsParam.hasGap (hl : X.IsParam B σ l) (hX : X.IsSeparated h) (hB : B ⊆ X.centres) :
    l.HasGap h :=
  hasGap_iff_tauCeti.2 ((X.finite_param hB hl).hasGap (X.finite_separated hX))

/-- Let X be separated with bound h (`IsSeparated h`), B ⊆ `X.centres`, c a centre outside B with
`X.isUp c = false`, B' = B ∪ {c}. Let l list 2λ_B and l' list 2λ_B' for one sign σ on spaces of
ranks `card n`, `card n'`. Here λ_B is the stem of X together with the blocks of the centres in B,
lowered by ½ or 0. If h ≥ 500(`card n` + `card n'`)³, then l and l' satisfy the block rule with
γ = `X.center c` + ⌊`card n`/2⌋ and γ' = `X.center c` + ⌊`card n'`/2⌋. -/
theorem IsParam.isBlockRule_insert_of_down {B' : Finset ι} (hl : X.IsParam B σ l)
    (hl' : X.IsParam B' σ l') (h_insert : B' = insert c B) (hX : X.IsSeparated h)
    (hB : B ⊆ X.centres) (hc : c ∈ X.centres) (hcB : c ∉ B)
    (h_gap : 500 * (card n + card n') ^ 3 ≤ h) (h_down : X.isUp c = false) :
    IsBlockRule (X.center c + (card n : ℤ) / 2) (X.center c + (card n' : ℤ) / 2) l l' := by
  subst B'
  have hnext := X.finite_param_insert hB hc hl'
  apply isBlockRule_iff_tauCeti.2
  simpa only [finiteSystem, Int.natCast_ediv, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
    CenterSystem.IsParam.isBlockRule_insert (X.finite_separated hX)
      (c := ⟨c, hc⟩) (by simpa [selected] using hcB) (by simp [finiteSystem, h_down])
      h_gap (X.finite_param hB hl) hnext

/-- Let X have separation h, let B be a set of its centres, c a centre outside B that is up, B' = B
∪ {c}. Let l list 2λ_B and l' list 2λ_B' for one sign σ on spaces of ranks n, n', where λ_B is the
stem with the blocks of B, lowered by ½ or 0. If h ≥ 500(n + n')³, then −l and −l' satisfy the block
rule with γ = −c + ⌈n/2⌉, γ' = −c + ⌈n'/2⌉: both have the gap 500(n + n')³, the shifted entries of
−l' are those of −l and a block centred at 0, and the coordinates of a common shifted entry have
equal signs if it is positive and opposite signs if it is negative. -/
theorem IsParam.isBlockRule_neg_insert_of_up {B' : Finset ι} (hl : X.IsParam B σ l)
    (hl' : X.IsParam B' σ l') (h_insert : B' = insert c B) (hX : X.IsSeparated h)
    (hB : B ⊆ X.centres) (hc : c ∈ X.centres) (hcB : c ∉ B)
    (h_gap : 500 * (card n + card n') ^ 3 ≤ h) (h_up : X.isUp c = true) :
    IsBlockRule (-X.center c + ((card n : ℤ) + 1) / 2) (-X.center c + ((card n' : ℤ) + 1) / 2)
      (-l) (-l') := by
  subst B'
  have hnext := X.finite_param_insert hB hc hl'
  apply isBlockRule_iff_tauCeti.2
  simpa only [finiteSystem, Int.natCast_ediv, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
    CenterSystem.IsParam.isBlockRule_neg_insert (X.finite_separated hX)
      (c := ⟨c, hc⟩) (by simpa [selected] using hcB) (by simp [finiteSystem, h_up])
      h_gap (X.finite_param hB hl) hnext

end CentreSystem

end New
