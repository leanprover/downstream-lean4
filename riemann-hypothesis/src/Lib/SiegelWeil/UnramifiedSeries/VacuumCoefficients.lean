module

public import Lib.Weil.DualPair.Defs
import Lib.Adelic.AutomorphicForms.PAdicGauge
import Lib.ClassField.HeckeCharacter.SplitTameCharacters

/-!
# Vacuum coefficients and coset representatives

This file defines the coefficients of the vacuum `New.SiegelWeil.vacuumCoeff`, the representatives
`New.SiegelWeil.cosetRep` of the cosets of `localLevel n A`, the series
`New.SiegelWeil.rallisSeries`, and the coefficient sum `New.SiegelWeil.vacuumSum`. It proves the
basic translation and level-invariance identities for `rallisSeries` and shows that the
coefficients and the cosets are multiplicative over two sets of places with disjoint supports.

## Main definitions and results

* `New.SiegelWeil.vacuumCoeff`, `New.SiegelWeil.cosetRep`, `New.SiegelWeil.rallisTerm`,
  `New.SiegelWeil.rallisSeries`, `New.SiegelWeil.vacuumSum`: the coefficients, the coset
  representatives, the summands, the series, and the coefficient sum.
* `New.SiegelWeil.rallisSeries_comp_mul_left`, `New.SiegelWeil.hasLevel_rallisSeries`: left
  translation and level-invariance identities for `rallisSeries`, with no convergence hypothesis.

Notions from other files:
* `localLevel n A`: the points of `Gf E n` integral at the places of `A`; `stdLevel E n`: the points
  integral at all finite places.
* `supportedOn n A`: the points with component `1` outside `A` and its conjugate, whose union is
  `A.conjClosure`; `trivialOn n A`: the points with component `1` at `A`.
* `finMultiplier`: the multiplier of a finite point; its squared modulus is the index
  `[L : L ∩ γ⁻¹ L] = [γ L : L ∩ γ L]` at the point `γ`.
* `AutChar E`: the characters `b` of the norm-one adeles of `E` trivial on the norm-one elements of
  `E`; `detFin 1 g`: the determinant of the finite point `g`, as such an adele with component `1` at
  the infinite places.
* `HasLevel y K`: right translation by each point of `K` fixes the function `y` on the adelic points
  `G E s`, the products of a point of `GInf E s` (the real points, the only part that depends on the
  signs `s : n → ℤˣ`) and a point of `Gf E n`.

## Relation to the literature

Known; see `Lib.SiegelWeil.UnramifiedSeries.RallisSeries` for sources.
-/

@[expose] public section

noncomputable section

namespace New.SiegelWeil

open Matrix MeasureTheory Fintype Space Gf G WeilData NumberField Rows

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]
  {s : n → ℤˣ} {b : AutChar E} {A : Set (FinPlace E)} {y : G E s → ℂ}

section

variable [WeilData E]

/-! ### Vacuum coefficients and coset representatives -/

/-- For `g` in the finite adelic unitary group, the multiplier `finMultiplier g` is the
`glMultiplier` of its underlying matrix in GL_n(𝔸_f). It is unchanged by multiplying `g` on either
side by integral finite points: `finMultiplier (k * g * k') = finMultiplier g` for all `k, k'` in
`stdLevel E n` = G_f ∩ GL_n(Ô). -/
lemma finMultiplier_mul_mul_of_mem_stdLevel {k k' : Gf E n} (hk : k ∈ stdLevel E n)
    (hk' : k' ∈ stdLevel E n) (g : Gf E n) : finMultiplier (k * g * k') = finMultiplier g :=
  glMultiplier_mul_of_mem g.val hk hk'

/-- The multiplier of a product of two finite points of which, at each place, one has component
`1` is the product of their multipliers. -/
lemma finMultiplier_mul_of_forall_atPlace_eq_one_or {g g' : Gf E n}
    (h_atPlace : ∀ w : FinPlace E, g.atPlace w = 1 ∨ g'.atPlace w = 1) :
    finMultiplier (g * g') = finMultiplier g * finMultiplier g' :=
  glMultiplier_mul_of_map_evalAt_eq_one h_atPlace

/-- The number `(b(det g) * finMultiplier g ^ M)⁻¹` for a finite point `g`. For `M` the rank of
the second hermitian space of a pair it is the factor by which `g` changes the matrix coefficient
of a vacuum (`New.SiegelWeil.weilMatrixCoeff_mul`). -/
def vacuumCoeff (M : ℕ) (b : AutChar E) (g : Gf E n) : ℂ :=
  (b.val (detFin 1 g) * finMultiplier g ^ M)⁻¹

end

/-- For a coset `γ` of `localLevel n A`, the finite points integral at `A`, the component above
`A` and its conjugate of a chosen element of `γ`. It represents `γ` (`mk_cosetRep`) and is
supported on `A` and its conjugate. -/
def cosetRep (γ : Gf E n ⧸ localLevel n A) : supportedOn n A :=
  ⟨componentOn n A γ.out, componentOn_mem_supportedOn⟩

/-- The representative `cosetRep q` maps to `q` in `Gf E n ⧸ localLevel n A`. -/
lemma mk_cosetRep (q : Gf E n ⧸ localLevel n A) :
    ((cosetRep q).val : Gf E n ⧸ localLevel n A) = q := by
  conv_rhs => rw [← q.out_eq']
  rw [QuotientGroup.eq, mem_localLevel]
  exact fun w hw ↦ by simp [cosetRep, atPlace_componentOn, hw]

/-- The subgroup `localLevel n A` is open in `Gf E n`. -/
lemma isOpen_coe_localLevel (A : Set (FinPlace E)) : IsOpen (localLevel n A : Set (Gf E n)) :=
  Subgroup.isOpen_mono stdLevel_le_localLevel isOpen_stdLevel

/-- The quotient `Gf E n ⧸ localLevel n A` is countable. -/
lemma countable_quotient_localLevel (A : Set (FinPlace E)) :
    Countable (Gf E n ⧸ localLevel n A) := by
  have := QuotientGroup.discreteTopology (isOpen_coe_localLevel (n := n) A)
  exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance

/-- For `A ⊆ B`, viewing the chosen representatives at `A` as cosets at `B` is injective:
the natural quotient map sends each representative back to its original coset. -/
lemma cosetRep_injective_of_subset {B : Set (FinPlace E)} (hAB : A ⊆ B) :
    Function.Injective fun q : Gf E n ⧸ localLevel n A ↦
      ((cosetRep q).val : Gf E n ⧸ localLevel n B) := by
  have h_level : localLevel n B ≤ localLevel n A := fun _ hg w hw ↦ hg w (hAB hw)
  refine Function.LeftInverse.injective (g := Subgroup.quotientMapOfLE h_level) fun q ↦ ?_
  rw [Subgroup.quotientMapOfLE_apply_mk, mk_cosetRep]

/-- The character `b ∘ det` is trivial on `stdLevel E n ⊓ supportedOn n A`, the integral finite
points whose component is `1` at every place outside `A` and its conjugate. -/
def IsUnramifiedOn (b : AutChar E) (n : Type) [Fintype n] [DecidableEq n]
    (A : Set (FinPlace E)) : Prop :=
  ∀ k ∈ stdLevel E n ⊓ supportedOn n A, b.val (detFin 1 k) = 1

/-- If `b` has weight `γ` at the infinite places and a tame part `ψ` (the characters of the residue
fields through which `b` acts on integral units) that is trivial at `A` and its conjugate, then
`b ∘ det` is trivial on the integral finite points supported there. -/
lemma _root_.New.AutChar.HasWeight.isUnramifiedOn {γ : InfinitePlace E → ℤ}
    {ψ : ∀ w : FinPlace E, MulChar (ResField w) ℂ} (hb : b.HasWeight γ ψ)
    (hψ : ∀ w ∈ A.conjClosure, ψ w = 1) : IsUnramifiedOn b n A :=
  fun _k hk ↦ hb.apply_det_eq_one_of_supportedOn hψ hk

/-- If `b ∘ det` is unramified on the set `A` of finite places (`IsUnramifiedOn b n A`), then it is
unramified on every subset `A'` of `A`. -/
lemma IsUnramifiedOn.mono (hb : IsUnramifiedOn b n A) {A' : Set (FinPlace E)} (h_sub : A' ⊆ A) :
    IsUnramifiedOn b n A' :=
  fun k hk ↦ hb k (inf_le_inf_left (stdLevel E n) (supportedOn_mono h_sub) hk)

/-- Every character `b` is unramified on the empty set of finite places: the only finite point
supported on `∅` is `1`, whose determinant is `1`. -/
lemma IsUnramifiedOn.empty (b : AutChar E) (n : Type) [Fintype n] [DecidableEq n] :
    IsUnramifiedOn b n ∅ := by
  rintro k ⟨-, hk_supp⟩
  have hk_one : k = 1 := eq_of_supportedOn hk_supp (one_mem _) (by simp)
  simp [hk_one, Prod.mk_one_one]

section

variable [WeilData E]

section UnramifiedVacuum

variable (hb : IsUnramifiedOn b n A) (M : ℕ)
include hb

/-- Let `b ∘ det` be trivial on the integral points supported on `A` and its conjugate. The
coefficient of the vacuum is invariant on both sides under these points. -/
lemma vacuumCoeff_mul_mul_of_mem {k k' : Gf E n}
    (hk : k ∈ stdLevel E n ⊓ supportedOn n A) (hk' : k' ∈ stdLevel E n ⊓ supportedOn n A)
    (g : Gf E n) :
    vacuumCoeff M b (k * g * k') = vacuumCoeff M b g := by
  have h_det : detFin 1 (k * g * k') = detFin 1 k * detFin 1 g * detFin 1 k' := by simp [← map_mul]
  rw [vacuumCoeff, vacuumCoeff, h_det, finMultiplier_mul_mul_of_mem_stdLevel hk.1 hk'.1 g, map_mul,
    map_mul, hb _ hk, hb _ hk', one_mul, mul_one]

/-- Let `b ∘ det` be trivial on the integral finite points whose component is `1` outside `A` and
its conjugate (`IsUnramifiedOn`). Then for every `M : ℕ`, the coefficient of the vacuum `vacuumCoeff
M b k = (b(det k) · finMultiplier k ^ M)⁻¹` equals `1` at each such point `k`. -/
lemma vacuumCoeff_eq_one_of_mem {k : Gf E n}
    (hk : k ∈ stdLevel E n ⊓ supportedOn n A) : vacuumCoeff M b k = 1 := by
  simp [vacuumCoeff, hb _ hk, finMultiplier_eq_one_of_mem hk.1]

end UnramifiedVacuum

/-- The coefficient of the vacuum is multiplicative on two finite points of which, at each place,
one has component `1`. -/
lemma vacuumCoeff_mul_of_atPlace (M : ℕ) (b : AutChar E) {g g' : Gf E n}
    (h_atPlace : ∀ w : FinPlace E, g.atPlace w = 1 ∨ g'.atPlace w = 1) :
    vacuumCoeff M b (g * g') = vacuumCoeff M b g * vacuumCoeff M b g' := by
  have h_det : detFin 1 (g * g') = detFin 1 g * detFin 1 g' := by simp [← map_mul]
  rw [vacuumCoeff, vacuumCoeff, vacuumCoeff, h_det,
    finMultiplier_mul_of_forall_atPlace_eq_one_or h_atPlace,
    map_mul, Circle.coe_mul]
  ring

/-- The summand `mc(q) · R(q) y(g)` of `rallisSeries M b A y g` at a coset `q` modulo
`localLevel n A`: the right translate of `y` at `g` by the supported representative `cosetRep q`,
weighted by the vacuum matrix coefficient `vacuumCoeff M b (cosetRep q)`. -/
abbrev rallisTerm (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) (y : G E s → ℂ) (g : G E s)
    (q : Gf E n ⧸ localLevel n A) : ℂ :=
  vacuumCoeff M b (cosetRep q).val * y (g * (1, (cosetRep q).val))

/-- The series `∑ mc(q) R(q) y` of right translates of a function `y` on the adelic points. The sum
is over the cosets `q`, in the finite points, of the subgroup of the points integral at `A`. The
coefficient of the vacuum `mc = vacuumCoeff M b` and the right translation `R` are taken at the
representative `cosetRep q`, which is supported on `A` and its conjugate; see
`mk_eq_mk_iff_of_supportedOn` for the cosets among such points and
`vacuumCoeff_mul_apply_cosetRep` for conditions under which the choice does not matter. The value
is `0` where the terms are not summable. -/
def rallisSeries (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) (y : G E s → ℂ) (g : G E s) : ℂ :=
  ∑' q : Gf E n ⧸ localLevel n A, rallisTerm M b A y g q

end

/-- Two finite points supported on `A` and its conjugate lie in the same coset of the points
integral at `A` exactly when they lie in the same coset of the integral points with such support. -/
lemma mk_eq_mk_iff_of_supportedOn {u u' : Gf E n} (hu : u ∈ supportedOn n A)
    (hu' : u' ∈ supportedOn n A) :
    (u : Gf E n ⧸ localLevel n A) = u' ↔ u⁻¹ * u' ∈ stdLevel E n ⊓ supportedOn n A := by
  rw [QuotientGroup.eq, Subgroup.mem_inf, and_iff_left (mul_mem (inv_mem hu) hu'),
    mem_stdLevel_iff_of_supportedOn (mul_mem (inv_mem hu) hu'), mem_localLevel]

/-- The chosen representative of the coset of a point `u` supported on `A` and its conjugate differs
from `u` on the right by an integral point with such support. -/
lemma inv_mul_cosetRep_mem {u : Gf E n} (hu : u ∈ supportedOn n A) :
    u⁻¹ * (cosetRep (u : Gf E n ⧸ localLevel n A)).val ∈ stdLevel E n ⊓ supportedOn n A :=
  (mk_eq_mk_iff_of_supportedOn hu (cosetRep _).property).1 (mk_cosetRep _).symm

section

variable [WeilData E]

/-- Let `b ∘ det` be unramified on `A`. The coefficient of the vacuum at the chosen representative
of the coset of a point `u` supported on `A` and its conjugate is the coefficient at `u`. -/
lemma vacuumCoeff_cosetRep_mk (hb : IsUnramifiedOn b n A) (M : ℕ) {u : Gf E n}
    (hu : u ∈ supportedOn n A) :
    vacuumCoeff M b (cosetRep (u : Gf E n ⧸ localLevel n A)).val = vacuumCoeff M b u := by
  simpa only [one_mul, mul_inv_cancel_left] using
    vacuumCoeff_mul_mul_of_mem hb M (one_mem _) (inv_mul_cosetRep_mem hu) u

/-- The terms of `rallisSeries` do not depend on the representatives. Let `b ∘ det` be trivial on
the integral points supported on `A` and its conjugate, and let `y` be fixed by these points. The
term of the coset of a point `u` supported on `A` and its conjugate may be computed at `u`. -/
lemma vacuumCoeff_mul_apply_cosetRep (hb : IsUnramifiedOn b n A) (M : ℕ)
    (hy : HasLevel y (stdLevel E n ⊓ supportedOn n A)) {u : Gf E n} (hu : u ∈ supportedOn n A)
    (g : G E s) :
    rallisTerm M b A y g (u : Gf E n ⧸ localLevel n A) =
      vacuumCoeff M b u * y (g * (1, u)) := by
  -- The representative is `u * j` with `j` integral and supported on `A` and its conjugate.
  let j : Gf E n := u⁻¹ * (cosetRep (u : Gf E n ⧸ localLevel n A)).val
  have h_assoc : g * (1, u * j) = g * (1, u) * (1, j) := by simp [mul_assoc]
  have h_rep : (cosetRep (u : Gf E n ⧸ localLevel n A)).val = u * j :=
    (mul_inv_cancel_left u _).symm
  rw [rallisTerm, vacuumCoeff_cosetRep_mk hb M hu, h_rep, h_assoc, hy j (inv_mul_cosetRep_mem hu)]

/-- The modulus of the coefficient of the vacuum at `g` is `‖finMultiplier g‖ ^ (-M)`; it does not
depend on the character. -/
lemma norm_vacuumCoeff (M : ℕ) (b : AutChar E) (g : Gf E n) :
    ‖vacuumCoeff M b g‖ = ‖finMultiplier g‖⁻¹ ^ M := by
  simp [vacuumCoeff, Circle.norm_coe]

/-- The multiplier of the chosen representative of the coset of a point `u` supported on `A` and its
conjugate is the multiplier of `u`. -/
lemma finMultiplier_cosetRep_mk {u : Gf E n} (hu : u ∈ supportedOn n A) :
    finMultiplier (cosetRep (u : Gf E n ⧸ localLevel n A)).val = finMultiplier u := by
  obtain ⟨h_int, -⟩ := Subgroup.mem_inf.1 (inv_mul_cosetRep_mem hu)
  have h_mult : finMultiplier (1 * u * (u⁻¹ * (cosetRep (u : Gf E n ⧸ localLevel n A)).val)) =
      finMultiplier u :=
    finMultiplier_mul_mul_of_mem_stdLevel (one_mem _) h_int u
  rwa [one_mul, mul_inv_cancel_left] at h_mult

/-! ### Translation, level invariance and the vacuum sum -/

/-- The series `rallisSeries M b A y` is `∑_q vacuumCoeff M b (cosetRep q) · R(cosetRep q) y`, a sum
of right translates of a function `y` on the adelic points `G E s`. The sum runs over the cosets
`q`, in the finite points, of the subgroup of points integral at `A`, with representatives supported
on `A` and its conjugate. The series commutes with left translations with no convergence hypothesis:
applied to `g' ↦ y (x * g')` and evaluated at `g`, it equals `rallisSeries M b A y` at `x * g`. -/
lemma rallisSeries_comp_mul_left (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) (y : G E s → ℂ)
    (x g : G E s) :
    rallisSeries M b A (fun g' : G E s ↦ y (x * g')) g = rallisSeries M b A y (x * g) := by
  simp only [rallisSeries, rallisTerm, mul_assoc]

/-- Translating `g` by `(1, a * d)` with `a` integral and supported on `A` and its conjugate, and
`d` trivial at `A` and fixing `y`, permutes the terms of `rallisSeries M b A y` by left
multiplication by `a` on the coset space `Gf E n ⧸ localLevel n A`. -/
private lemma rallisTerm_mul_eq_smul (hb : IsUnramifiedOn b n A) (M : ℕ)
    (hy : HasLevel y (stdLevel E n ⊓ supportedOn n A)) {a d : Gf E n}
    (ha_level : a ∈ stdLevel E n ⊓ supportedOn n A) (hd : d ∈ trivialOn n A)
    (d_fix : ∀ g : G E s, y (g * (1, d)) = y g) (g : G E s) (q : Gf E n ⧸ localLevel n A) :
    rallisTerm M b A y (g * (1, a * d)) q = rallisTerm M b A y g (a • q) := by
  set r : Gf E n := (cosetRep q).val with h_rep
  have hr : r ∈ supportedOn n A := (cosetRep q).property
  have h_coset : a • q = (a * r : Gf E n) := by
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, mk_cosetRep]
  have h_coeff : vacuumCoeff M b (a * r) = vacuumCoeff M b r := by
    simpa using vacuumCoeff_mul_mul_of_mem hb M ha_level (one_mem _) r
  have h_comm : g * (1, a * d) * (1, r) = g * (1, a * r) * (1, d) := by
    simp [mul_assoc, (commute_supportedOn_trivialOn hr hd).eq]
  simp only [h_coset, vacuumCoeff_mul_apply_cosetRep hb M hy (mul_mem ha_level.2 hr), rallisTerm,
    ← h_rep, h_coeff, h_comm, d_fix]

/-- Let `b ∘ det` be trivial on the integral points supported on `A` and its conjugate, and let `y`
be fixed by these points. A finite point `k` integral at `A` that fixes `y` also fixes
`rallisSeries M b A y`, the series of translates of `y` weighted by the coefficients of the
vacuum. -/
lemma rallisSeries_mul_of_mem_localLevel (hb : IsUnramifiedOn b n A) (M : ℕ)
    (hy : HasLevel y (stdLevel E n ⊓ supportedOn n A)) {k : Gf E n} (hk : k ∈ localLevel n A)
    (hk_fix : ∀ g : G E s, y (g * (1, k)) = y g) (g : G E s) :
    rallisSeries M b A y (g * (1, k)) = rallisSeries M b A y g := by
  -- Write `k = a * d` with `a` supported on `A` and its conjugate and `d` trivial at `A`. Both fix
  -- `y`; `d` commutes with the representatives, and `a` permutes the cosets.
  obtain ⟨a, ha : a ∈ supportedOn n A, d, hd : d ∈ trivialOn n A, rfl : k = a * d, -⟩ :=
    k.exists_supportedOn_mul_trivialOn A
  have d_int : d ∈ localLevel n A := fun w hw ↦ by simp [mem_trivialOn.1 hd w hw]
  have a_int : a ∈ localLevel n A := (mul_mem_cancel_right d_int).1 hk
  have a_level : a ∈ stdLevel E n ⊓ supportedOn n A :=
    Subgroup.mem_inf.2 ⟨(mem_stdLevel_iff_of_supportedOn ha).2 a_int, ha⟩
  have d_fix (g : G E s) : y (g * (1, d)) = y g := by
    rw [show g * (1, d) = g * (1, a⁻¹) * (1, a * d) by simp [mul_assoc], hk_fix,
      hy a⁻¹ (inv_mem a_level)]
  rw [rallisSeries, rallisSeries]
  calc ∑' q, rallisTerm M b A y (g * (1, a * d)) q
      = ∑' q, rallisTerm M b A y g (a • q) :=
        tsum_congr (rallisTerm_mul_eq_smul hb M hy a_level hd d_fix g)
    _ = ∑' q, rallisTerm M b A y g q := (MulAction.toPerm a).tsum_eq (rallisTerm M b A y g)

/-- The series `rallisSeries M b A y` (the sum over cosets `q` of the points integral at `A` of the
right translates `R(cosetRep q) y`, weighted by `vacuumCoeff M b (cosetRep q)`) keeps the level. Let
`b ∘ det` be trivial on the integral points supported on `A` and its conjugate (`IsUnramifiedOn`).
Let the subgroup `J` of the finite points contain those points and lie in `localLevel n A`, the
points integral with integral inverse at each place of `A`; then if `y` is right invariant under
`J`, so is `rallisSeries M b A y`. -/
lemma hasLevel_rallisSeries (hb : IsUnramifiedOn b n A) (M : ℕ) {J : Subgroup (Gf E n)}
    (h_ge : stdLevel E n ⊓ supportedOn n A ≤ J) (h_le : J ≤ localLevel n A) (hy : HasLevel y J) :
    HasLevel (rallisSeries M b A y) J := fun k hk ↦
  rallisSeries_mul_of_mem_localLevel hb M (fun j hj ↦ hy j (h_ge hj)) (h_le hk) (hy k hk)

variable (n) in
/-- The sum `∑ mc(q)` of the coefficients of the vacuum `mc = vacuumCoeff M b` over the cosets `q`,
in the finite points, of the subgroup of the points integral at `A`, taken at the representatives
`cosetRep q`. It is the value of the series of the constant function `1` (`rallisSeries_const`),
and it is `0` if the terms are not summable. -/
def vacuumSum (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) : ℂ :=
  ∑' q : Gf E n ⧸ localLevel n A, vacuumCoeff M b (cosetRep q).val

/-- Translations fix a constant function, so its series is the constant times the sum of the
coefficients of the vacuum. -/
lemma rallisSeries_const (M : ℕ) (b : AutChar E) (A : Set (FinPlace E)) (c : ℂ) :
    rallisSeries M b A (fun _ : G E s ↦ c) = fun _ : G E s ↦ vacuumSum n M b A * c :=
  funext fun _ ↦ tsum_mul_right

/-- Let `b ∘ det` be unramified on `A`. The sum `vacuumSum` may be computed with any points `r γ`
that are supported on `A` and its conjugate and represent the cosets of the points integral at
`A`. -/
lemma vacuumSum_eq_tsum (hb : IsUnramifiedOn b n A) (M : ℕ) {ι : Type*} {r : ι → Gf E n}
    (h_supp : ∀ γ : ι, r γ ∈ supportedOn n A)
    (h_rep : ∀ g : Gf E n, ∃! γ : ι, (r γ)⁻¹ * g ∈ localLevel n A) :
    vacuumSum n M b A = ∑' γ : ι, vacuumCoeff M b (r γ) := by
  have h_bij : Function.Bijective fun γ : ι ↦ (r γ : Gf E n ⧸ localLevel n A) := by
    rw [Function.bijective_iff_existsUnique, QuotientGroup.forall_mk]
    simpa only [QuotientGroup.eq] using h_rep
  rw [vacuumSum, ← (Equiv.ofBijective _ h_bij).tsum_eq]
  exact tsum_congr fun γ ↦ vacuumCoeff_cosetRep_mk hb M (h_supp γ)

/-- Over the empty set of places there is one coset, and the sum `vacuumSum` is `1`. -/
lemma vacuumSum_empty (M : ℕ) (b : AutChar E) : vacuumSum n M b ∅ = 1 := by
  have hb : IsUnramifiedOn b n ∅ := IsUnramifiedOn.empty b n
  rw [vacuumSum_eq_tsum hb M (r := fun _ : Unit ↦ 1) (fun _ ↦ one_mem _) (by simp [mem_localLevel]),
    vacuumCoeff_eq_one_of_mem hb M (one_mem _), tsum_const, Nat.card_unique, one_smul]

end

/-! ### Two sets of places with disjoint supports -/

section Union

variable {A₁ A₂ : Set (FinPlace E)}
variable (h_disj : Disjoint A₁.conjClosure A₂)
include h_disj

/-- If `A₂` is disjoint from `A₁` and its conjugate, the points supported on `A₁` and its conjugate
are trivial at `A₂`. -/
lemma supportedOn_le_trivialOn_right : supportedOn n A₁ ≤ trivialOn n A₂ :=
  Gf.supportedOn_le_trivialOn_of_disjoint h_disj.conjClosure_right

/-- If `A₂` is disjoint from `A₁` and its conjugate, the points supported on `A₂` and its conjugate
are trivial at `A₁`. -/
lemma supportedOn_le_trivialOn_left : supportedOn n A₂ ≤ trivialOn n A₁ :=
  Gf.supportedOn_le_trivialOn_of_disjoint h_disj.conjClosure_right.symm

/-- Let `A₂` be disjoint from `A₁` and its conjugate, and let `u₁`, `u₂` be supported on `A₁`, `A₂`
and their conjugates. Then `u₁ * u₂` represents the coset of `g` at `A₁ ∪ A₂` exactly when `u₁`
represents it at `A₁` and `u₂` represents it at `A₂`. -/
lemma mk_mul_eq_mk_iff {u₁ u₂ : Gf E n} (hu₁ : u₁ ∈ supportedOn n A₁)
    (hu₂ : u₂ ∈ supportedOn n A₂) (g : Gf E n) :
    ((u₁ * u₂ : Gf E n) : Gf E n ⧸ localLevel n (A₁ ∪ A₂)) = g ↔
      (u₁ : Gf E n ⧸ localLevel n A₁) = g ∧ (u₂ : Gf E n ⧸ localLevel n A₂) = g := by
  have h_left : ∀ w ∈ A₁, u₂.atPlace w = 1 :=
    mem_trivialOn.1 (supportedOn_le_trivialOn_left h_disj hu₂)
  have h_right : ∀ w ∈ A₂, u₁.atPlace w = 1 :=
    mem_trivialOn.1 (supportedOn_le_trivialOn_right h_disj hu₁)
  have h_at₁ (w) (hw : w ∈ A₁) : ((u₁ * u₂)⁻¹ * g).atPlace w = (u₁⁻¹ * g).atPlace w := by
    simp [h_left w hw]
  have h_at₂ (w) (hw : w ∈ A₂) : ((u₁ * u₂)⁻¹ * g).atPlace w = (u₂⁻¹ * g).atPlace w := by
    simp [h_right w hw]
  simp +contextual only [QuotientGroup.eq, localLevel_union, Subgroup.mem_inf, mem_localLevel,
    h_at₁, h_at₂]

/-- Let `A₂` be disjoint from `A₁` and its conjugate. The cosets at `A₁ ∪ A₂` are the products of a
coset at `A₁` and a coset at `A₂`. The inverse is the pair of natural quotient maps. -/
@[simps]
def localLevelUnionEquiv :
    (Gf E n ⧸ localLevel n A₁) × (Gf E n ⧸ localLevel n A₂) ≃
      Gf E n ⧸ localLevel n (A₁ ∪ A₂) where
  toFun p := ↑((cosetRep p.1).val * (cosetRep p.2).val)
  invFun q :=
    (Subgroup.quotientMapOfLE (s := localLevel n (A₁ ∪ A₂)) (fun _ h w hw ↦ h w (Or.inl hw)) q,
      Subgroup.quotientMapOfLE (s := localLevel n (A₁ ∪ A₂)) (fun _ h w hw ↦ h w (Or.inr hw)) q)
  left_inv p := by
    have h_pair := (mk_mul_eq_mk_iff h_disj (cosetRep p.1).property (cosetRep p.2).property
      ((cosetRep p.1).val * (cosetRep p.2).val)).1 rfl
    exact Prod.ext (h_pair.1.symm.trans (mk_cosetRep p.1))
      (h_pair.2.symm.trans (mk_cosetRep p.2))
  right_inv q := by
    induction q using QuotientGroup.induction_on with
    | H g =>
      exact (mk_mul_eq_mk_iff h_disj (cosetRep _).property (cosetRep _).property g).2
        ⟨mk_cosetRep _, mk_cosetRep _⟩

variable [WeilData E]

/-- For `M : ℕ` and a character `b`, `vacuumCoeff M b g = (b(det g) · finMultiplier g ^ M)⁻¹` is the
factor by which a finite point `g` changes the matrix coefficient of a vacuum when `M` is the rank
of the second hermitian space. If `A₂` is disjoint from `A₁` and its conjugate, then `vacuumCoeff M
b (u₁ * u₂) = vacuumCoeff M b u₁ * vacuumCoeff M b u₂`. This holds whenever `u₁` is a finite point
supported on `A₁` and its conjugate, and `u₂` is one supported on `A₂` and its conjugate; supported
means having component `1` at every other place. -/
lemma vacuumCoeff_mul_of_disjoint (M : ℕ) (b : AutChar E) {u₁ u₂ : Gf E n}
    (hu₁ : u₁ ∈ supportedOn n A₁) (hu₂ : u₂ ∈ supportedOn n A₂) :
    vacuumCoeff M b (u₁ * u₂) = vacuumCoeff M b u₁ * vacuumCoeff M b u₂ :=
  vacuumCoeff_mul_of_atPlace M b
    (atPlace_eq_one_or hu₁ (supportedOn_le_trivialOn_left h_disj hu₂))

end Union

end New.SiegelWeil

end
