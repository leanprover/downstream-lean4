module

import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import Lib.GaloisRep.LocalGlobal.LabelCompatibility
public import Lib.GaloisRep.Main.DivisibleSelmerModules
public import New.Congruences.GaloisRepresentations.LocalData
public import New.Congruences.LocalLoss.Basic
public import New.OneLift.TestedForms
public import New.UpperBound.Objects.Rows
public import Lib.ClassField.Avatar.HeckeBaseChange
public import Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
import Lib.ClassField.Avatar.LocalGlobalCompatibility
import Lib.ClassField.Global.CMSplittingCharacters
import Lib.ClassField.HeckeL.ContinuationAtOne
import Lib.GaloisRep.Main.QuadraticStep
import Lib.General.NumberTheory.FrobeniusOrbits

/-!
# ℓ-adic avatars and hypotheses on conjugate self-dual representations

Fix data `D`, a prime `ℓ` and a descent pair `O` (`New.DescentPair`) with chosen places
`O.chosenPlace`. This file studies the `ℓ`-adic avatars of characters of `U(1)`. It states
hypotheses on conjugate self-dual `ℓ`-adic representations of the absolute Galois group of `D.E`
under which Selmer groups are bounded. These include conditions on the level, the main summands
and the type. The file also defines lift settings and the idempotents of tuples of types acting on
forms. The two primes `p₀`, `p₁` of the data are `D.levelPrime 0` and `D.levelPrime 1`.

## Main definitions and results

The local hypotheses come from `New.Congruences.GaloisRepresentations.LocalData`.

* `New.Selmer.IsMainSummandLike`: the case `S = ∅`, with conditions on the jumps, the ramification
  above `p₀ p₁` and the size of the image.
* `New.Selmer.IsLiftSetting`, `New.Selmer.typeProjection`: descent pairs with type polynomials
  suited to a twist, and the idempotents of tuples of types acting on forms.

Notions from other files:
* `New.DescentPair`: A descent pair: places M and Q, a space W of rank r with numbered basis
  vectors, an embedding of its r indices into a set of n > r indices, weights k⁺ and k⁻, and a
  character μ whose tame part is trivial off these places.
* `New.DescentPair.FormV`: the algebraic forms on the definite space `V = I_n` with the weight and
  level of `O`; the product of the groups `GL_r(k_w)` at the chosen places acts on them.
* `New.conjGal`: The map `g ↦ g^c = c g c`, with `c` complex conjugation.

## Relation to the literature

See `Lib.ClassField.Avatar.LocalGlobalCompatibility` for sources.
-/

@[expose] public section

noncomputable section

/-!
## ℓ-adic avatars of characters of U(1)

For the data `D`, an embedding of `D.E` in `ℚ̄` (`New.Ω`) is fixed.

* `New.Selmer.avatar_conjGal_mul_avatar`: `μ(g^c) μ(g) = cyc(g)^{2j - k}`.
-/

namespace New.Selmer

open Matrix.GeneralLinearGroup Polynomial Units GaloisRep AlgHeckeChar WeilData AutChar.HasWeight

variable {P : Parameters} (D : Data P) (ℓ : ℕ) [ThePrime ℓ]

variable {D ℓ}

variable [PadicIso ℓ]

/-! ### Avatars and the cyclotomic character -/

/-- At a finite place `w` where the tame part `ψ` of `a` is trivial at `w` and `star w`, the
product of the Hecke coefficients of `ha.toAlgebraic k j` at `star w` and `w` equals
`(w.q : ℂ) ^ (k - 2 * j)`. -/
private lemma heckeCoeff_toAlgebraic_star_mul {a : AutChar D.E}
    {e : NumberField.InfinitePlace D.E → ℤ} {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ}
    (ha : a.HasWeight e ψ) (k j : ℤ) {w : FinPlace D.E} (hψ : ψ w = 1) (hψ_star : ψ (star w) = 1) :
    heckeCoeff (ha.toAlgebraic k j).val.1 ∅ (star w) *
        heckeCoeff (ha.toAlgebraic k j).val.1 ∅ w =
      (w.q : ℂ) ^ (k - 2 * j) := by
  -- In the product of the values at `star w` and `w` the factors from `a.baseChange` and `υ`
  -- cancel.
  have bc_star : a.baseChange.atUniformizer (star w) = (a.baseChange.atUniformizer w)⁻¹ :=
    atUniformizer_star hψ hψ_star
  have bc_ne : a.baseChange.atUniformizer w ≠ 0 := Units.ne_zero _
  have υ_cancel : υ.atUniformizer (star w) * υ.atUniformizer w = 1 := by
    rw [mul_comm, upsilon_atUniformizer_mul_star]
  simp [ha.heckeCoeff_toAlgebraic, bc_star, υ_cancel, field, sq, ← mul_zpow, ← Complex.ofReal_mul]

/-- Let `x` be a Frobenius datum whose place does not divide `ℓ`, with the tame part `ψ` of `a`
trivial at the place and at its conjugate, and let `μ` be the avatar of the algebraic Hecke
character `y ↦ a(y / ȳ) υ(y)^{-k} |y|^{j - k/2}`, with `υ` the fixed splitting character. At the
element `g` of the datum, `μ(g^c) μ(g) = cyc(g)^{2j - k}`. -/
lemma avatar_conjGal_mul_frob {a : AutChar D.E} {e : NumberField.InfinitePlace D.E → ℤ}
    {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ) (k j : ℤ)
    (x : FrobeniusDatum D.E) (hψ : ψ x.place = 1) (hψ_star : ψ (star x.place) = 1)
    (hℓ : ↑ℓ ∉ x.place.asIdeal) :
    (ha.toAlgebraic k j).avatar (conjGal x.frob) * (ha.toAlgebraic k j).avatar x.frob =
      cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ x.frob ^ (2 * j - k) := by
  -- `conjGal x.frob` is a Frobenius at `star x.place`. The avatar at a Frobenius is `ιℓ` of the
  -- value of the Hecke character at the uniformiser.
  let coeff : FinPlace D.E → ℂ := heckeCoeff (ha.toAlgebraic k j).val.1 ∅
  -- In the product of the values at `star x.place` and `x.place` the factors from `a.baseChange`
  -- and `υ` cancel.
  have value_mul : coeff (star x.place) * coeff x.place = (x.place.q : ℂ) ^ (k - 2 * j) :=
    heckeCoeff_toAlgebraic_star_mul ha k j hψ hψ_star
  have cyc_eq : (cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ x.frob).val =
      (x.place.q : PadicAlgCl ℓ)⁻¹ := by
    simp [← cyclotomicInv_frob x hℓ, cyclotomicInv]
  have avatar_at : ((ha.toAlgebraic k j).avatar x.frob).val = ιℓ (coeff x.place) :=
    avatar_frob _ x.isPlaceOver hℓ (charUnramifiedAt_toAlgebraic hψ hψ_star k j) x.isFrob_inv
  have avatar_at_star :
      ((ha.toAlgebraic k j).avatar (conjGal x.frob)).val = ιℓ (coeff (star x.place)) :=
    avatar_frob _ x.isPlaceOver.conjPlace_star (by simpa)
      (charUnramifiedAt_toAlgebraic hψ_star (by rwa [star_star]) k j)
      (by simpa using x.isFrob_inv.conjPlace_conjGal)
  ext
  rw [val_mul, avatar_at, avatar_at_star, ← map_mul, value_mul, val_zpow_eq_zpow_val, cyc_eq]
  simp

/-- The ℓ-adic avatar μ of the algebraic Hecke character `a(x / x̄) υ(x)^{-k} |x|^{j - k/2}`
satisfies `μ(g^c) μ(g) = cyc(g)^{2j - k}` for all g. Here `a` is a character of `U(1)` of weight
`e` and tame part `ψ`, `υ` is the fixed splitting character, `cyc` is the cyclotomic character and
`g^c` is `New.conjGal g`. -/
lemma avatar_conjGal_mul_avatar {a : AutChar D.E} {e : NumberField.InfinitePlace D.E → ℤ}
    {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ) (k j : ℤ)
    (g : Gal(Ω/D.E)) :
    (ha.toAlgebraic k j).avatar (conjGal g) * (ha.toAlgebraic k j).avatar g =
      cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ g ^ (2 * j - k) := by
  -- Both sides are continuous, so by density it suffices to check most Frobenius elements.
  have h_frob : ∀ᶠ x in mostFrobenii D.E,
      (ha.toAlgebraic k j).avatar (conjGal x.frob) * (ha.toAlgebraic k j).avatar x.frob =
        cyclotomicCharIn (PadicAlgCl ℓ) Ω ℓ x.frob ^ (2 * j - k) := by
    refine eventually_mostFrobenii
      (eventually_notMem_star_notMem ℓ ha.finite_ramification.toFinset) ?_
    intro x ⟨hw, hw_star, hℓ⟩
    have hψ : ψ x.place = 1 := by simpa using hw
    have hψ_star : ψ (star x.place) = 1 := by simpa using hw_star
    exact avatar_conjGal_mul_frob ha k j x hψ hψ_star hℓ
  exact (dense_of_mostFrobenii h_frob).induction (fun _ hg ↦ hg)
    (isClosed_eq (by fun_prop) (by fun_prop)) g

/-- Let `w` be a split place, `A` a place of `Ω`, and `a` a character of `U(1)` whose tame part `ψ`
is trivial at `w̄`. Let `μ` be the avatar of `y ↦ a(y / ȳ) υ(y)^{-k} |y|^{j - k/2}`, with `υ` the
fixed splitting character. Then inertia at `A` acts on `μ` through the label of `ψ w`, the element
of the residue field that names this character (`New.charName`) through
`T = faithfulChar (ResField w)`: an element with tame exponent `i` of level `f` at `A` over `w` is
killed by `X - ι (T^i label)`. -/
lemma isLabeledAt_avatar {a : AutChar D.E} {e : NumberField.InfinitePlace D.E → ℤ}
    {ψ : (w : FinPlace D.E) → MulChar (ResField w) ℂ} (ha : a.HasWeight e ψ) (k j : ℤ)
    {w : FinPlace D.E} {A : ClosurePlace} {f : ℕ} (hψ_star : ψ (star w) = 1) (hw : w.IsSplit) :
    let T : MulChar (AlgebraicClosure (ResField w)) ℂ := faithfulChar (ResField w)
    IsLabelledAt A T f (PolyKillsAt ((scalar (Fin 1)).comp (ha.toAlgebraic k j).avatar) A)
      (X - C (charName T (ψ w)).val) := by
  -- Let `s` have tame exponent `y`; it lies in inertia. By
  -- `avatarCompatAt_of_hasPrimitiveRoot5040`, `s` is the Artin image of a local unit `x` and is
  -- killed by `X - C (ιℓ c)`, with `c` the value of the character at `x`. This value is `ψ w` at
  -- the residue of `x`, which `IsTameExponent.pow_apply_charName` expresses by the label.
  intro T s y hy
  have ⟨hA, _, hs, _⟩ := hy
  obtain ⟨-, -, weil⟩ := avatarCompatAt_of_hasPrimitiveRoot5040 (ha.toAlgebraic k j) hA
  obtain ⟨x, hx : Valued.v x.val = 1, hxs,
      (kills : PolyKillsAt ((scalar (Fin 1)).comp (ha.toAlgebraic k j).avatar) A s
        (X - C (ιℓ ((ha.toAlgebraic k j).val.1 (locIdele w x) : ℂ))))⟩ :=
    weil s 0 bot_le (inv_mem hs)
  have value : ((ha.toAlgebraic k j).val.1 (locIdele w x) : ℂ) =
      (T ^ y) (algebraMap _ (AlgebraicClosure (ResField w)) (charName T (ψ w)).val) := by
    rw [hy.pow_apply_charName _ hx hxs (ψ w)]
    simp [toAlgebraic, ha.baseChange_finPart_locIdele hw hψ_star hx,
      charUnramifiedAt_upsilon w x hx, hx]
  -- The only root of `X - C (charName T (ψ w))` is that name.
  simpa [T, value] using kills

end New.Selmer

/-!
## The chosen places of the level places

For the level places L = `D.levelPlaces ϑ`, the chosen places of L are chosen in the sense of
`New.Data.IsChosen`, lie above p₀ or p₁ and are outside the modulus of ϑ.
-/


/-- Each chosen place of the level places `D.levelPlaces ϑ` is chosen in the sense of
`New.Data.IsChosen`. -/
lemma New.Data.isChosen_levelPlaces_chosenPlace {P : Parameters} (D : Data P) (ϑ : D.TameChar)
    (i : (D.levelPlaces ϑ).ChosenIndex) : D.IsChosen ((D.levelPlaces ϑ).chosenPlace i) := by
  obtain ⟨k, w, hw, -⟩ := i
  exact hw

/-- Each chosen place of the level places `D.levelPlaces ϑ` is chosen in the sense of
`New.Data.IsChosen`, the tame part of `ϑ` is trivial there, and it lies above `p₀` or `p₁`. -/
lemma New.Selmer.isChosen_chosenPlace {P : Parameters} {D : Data P} (ϑ : D.TameChar)
    (i : (D.levelPlaces ϑ).ChosenIndex) :
    D.IsChosen ((D.levelPlaces ϑ).chosenPlace i) ∧
    ϑ.tamePart ((D.levelPlaces ϑ).chosenPlace i) = 1 ∧
    (D.levelPlaces ϑ).chosenPlace i ∈ placesAboveM D :=
  have h_chosen : D.IsChosen ((D.levelPlaces ϑ).chosenPlace i) :=
    D.isChosen_levelPlaces_chosenPlace ϑ i
  ⟨h_chosen, ϑ.tamePart_eq_one_of_isChosen h_chosen, h_chosen.mem_placesAboveM⟩

namespace New.Selmer

/-!
## Hypotheses on conjugate self-dual representations for Selmer bounds

* `New.Selmer.twistError`: the number `e'_ℓ` of the twisting theorem.

`New.CoeffRing ℓ` are the rings of integers of finite Galois extensions of `ℚ_ℓ`, and
`∀ᶠ O in .atTop` means for all large ones; `New.ellVal` and `New.CoeffRing.normLength` are
normalised so that `ℓ` counts one.
-/

section RowColumnDefs

open Fintype GaloisRep Set

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P}

section

variable {n : Type} [Fintype n] [DecidableEq n]
  (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ) (ψ : AbsGal D →* PadicAlgCl ℓ) (S : Set (FinPlace D.E))
  (R : GalRep ℓ D.E n)

variable (ℓ D) in
/-- The negligible number `e'_ℓ = (4 f + 3) r v_ℓ(D.chosenGroupOrder) + 2 ^ (-ℓ)` that bounds the
Selmer groups, the ramification and the valuations of the `L`-values of a good twist. The integer
`New.Data.chosenGroupOrder` is the order of the product of `GL (D.r * D.t)` over the residue fields
at the chosen places. -/
noncomputable def twistError : NNReal :=
  (4 * D.f + 3) * D.r * padicValNat ℓ D.chosenGroupOrder + (1 / 2) ^ ℓ

/-- The Selmer group of a lattice `ρ` modulo `ℓ ^ m`: the continuous cocycles that are unramified
off `ℓ p₀ p₁`, `Q` and `Q̄`, lie in `H¹_f` above `ℓ` and vanish at the given element `γ`. The last
condition singles out one cocycle in each class when `ρ γ - 1` is invertible. -/
noncomputable def selmerCocycles {O : CoeffRing ℓ} (ρ : AbsGal D →* Matrix n n O)
    (Q : Finset (FinPlace D.E)) (m : ℕ)
    (γ : AbsGal D) : Submodule O (AbsGal D → n → QuotSpan (ℓ ^ m : ↑O)) :=
  selmerModule ρ (placesAboveEllM D ℓ ∪ .conjClosure Q) (crysRelations ρ)
    (QuotSpan (ℓ ^ m : ↑O)) ⊓ (LinearMap.proj γ).ker

section SelmerLength

variable (γ : AbsGal D)

/-- `u` and `ψ'` are models over `O` of `R` and `ψ`, and on the twisted lattice `ψ' u` the element
`γ` is a scalar `ζ'` with `ζ' - 1` a unit. -/
structure IsTwistedLattice {O : CoeffRing ℓ} (u : AbsGal D →* Matrix n n O) (ψ' : AbsGal D →* O)
    (ζ' : ↑O) : Prop where
  /-- `u` is a lattice in `R`. -/
  isLatticeIn : IsLatticeIn R u
  /-- `ψ'` is `ψ`. -/
  twist_eq (g : AbsGal D) : ψ' g = ψ g
  /-- `γ` acts on the twisted lattice by the scalar `ζ'`. -/
  apply_eq_smul : twistRep (.id O) ψ' u γ = ζ' • 1
  /-- `ζ' - 1` is a unit. -/
  isUnit_sub_one : IsUnit (ζ' - 1)
  /-- `γ` lies in an inertia group above a place that does not divide `ℓ`. -/
  mem_inertiaAbove : γ ∈ inertiaAbove (placesDividing D.E ℓ)ᶜ

variable {ψ R γ} in
/-- The cyclotomic character is `1` at `γ`, which lies in inertia at a place not above `ℓ`. -/
lemma IsTwistedLattice.cyclotomicChar_eq_one {O : CoeffRing ℓ} {u : AbsGal D →* Matrix n n O}
    {ψ' : AbsGal D →* O} {ζ' : ↑O} (h : IsTwistedLattice ψ R γ u ψ' ζ') :
    cyclotomicChar Ω ℓ γ = 1 :=
  cyclotomicChar_eq_one_of_mem_inertiaAbove h.mem_inertiaAbove

/-- Over all large coefficient rings, `R` and `ψ` have models `u` and `ψ'` on whose twisted lattice
`γ` acts by a scalar `ζ'` (`IsTwistedLattice`). -/
def HasTwistedLattice : Prop :=
  ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
    ∃ (u : AbsGal D →* Matrix n n O) (ψ' : AbsGal D →* O) (ζ' : ↑O),
      IsTwistedLattice ψ R γ u ψ' ζ'

end SelmerLength

/-- The length of the Selmer group of a lattice `ρ` with coefficients in `Frac(O) / O`: the
continuous cocycles that are unramified off `ℓ p₀ p₁`, `Q` and `Q̄`, lie in `H¹_f` above `ℓ` and
vanish at `γ`. -/
noncomputable def crystallineSelmerLength {O : CoeffRing ℓ}
    (ρ : AbsGal D →* Matrix n n O) (Q : Finset (FinPlace D.E)) (γ : AbsGal D) : ℕ∞ :=
  divisibleSelmerLength ρ (placesAboveEllM D ℓ ∪ .conjClosure Q)
    (crysRelations ρ ∪ {Finsupp.single γ 1})

/-- Over all large coefficient rings `O` there are models `u` and `ψ'` of `R` and `ψ` such that `γ`
acts on the twisted lattice `ψ' u` by a scalar `ζ'` (see `IsTwistedLattice`) and the
Selmer group of `ψ' u` with coefficients in `Frac(O) / O` has length at most `sel`, normalised by
`len O / ℓ = 1`. -/
def HasDivisibleSelmerLengthLe
    (ψ : AbsGal D →* PadicAlgCl ℓ) (R : GalRep ℓ D.E n) (Q : Finset (FinPlace D.E)) (γ : AbsGal D)
    (sel : ENNReal) : Prop :=
  ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
    ∃ (u : AbsGal D →* Matrix n n O) (ψ' : AbsGal D →* O) (ζ' : ↑O),
      IsTwistedLattice ψ R γ u ψ' ζ' ∧
      O.normLength (crystallineSelmerLength (twistRep (.id O) ψ' u) Q γ) ≤ sel

/-- Let `ρ` be a matrix representation over `O` of the absolute Galois group of `E = D.E`, `Q` a
finite set of places of `E` and `γ` an element of the Galois group. Consider the locally constant
cocycles for `ρ` that are unramified at the places prime to `ℓ p₀ p₁` and outside `Q` and `Q̄`, obey
the relations of the crystalline cocycles above `ℓ` (`crysRelations ρ`) and vanish at `γ`. The
module of those with coefficients in `O / ℓ ^ M` (`selmerCocycles`) is at most as long as the module
of those with coefficients in `Frac(O) / O`, whose length is `crystallineSelmerLength`. -/
lemma length_selmerCocycles_le_crystallineSelmerLength
    {O : CoeffRing ℓ} (ρ : AbsGal D →* Matrix n n O) (Q : Finset (FinPlace D.E)) (M : ℕ)
    (γ : AbsGal D) :
    Module.length O (selmerCocycles ρ Q M γ) ≤ crystallineSelmerLength ρ Q γ := by
  have h_sub : selmerCocycles ρ Q M γ ≤
      selmerModule ρ (placesAboveEllM D ℓ ∪ .conjClosure Q)
        (crysRelations ρ ∪ {Finsupp.single γ 1}) (QuotSpan (ℓ ^ M : ↑O)) := by
    rintro z ⟨⟨hz_obey, hz_const⟩, hzγ⟩
    refine ⟨mem_obeying.2 ?_, hz_const⟩
    rw [← Set.union_assoc, Set.forall_mem_union]
    exact ⟨mem_obeying.1 hz_obey, by simpa using hzγ⟩
  exact (length_mono h_sub).trans (length_le_divisibleSelmerLength (NeZero.ne _))

/-- A bound for the Selmer group with divisible coefficients comes with a twisted lattice. -/
lemma HasDivisibleSelmerLengthLe.hasTwistedLattice
    {ψ : AbsGal D →* PadicAlgCl ℓ} {R : GalRep ℓ D.E n} {Q : Finset (FinPlace D.E)} {γ : AbsGal D}
    {sel : ENNReal} (h : HasDivisibleSelmerLengthLe ψ R Q γ sel) :
    HasTwistedLattice ψ R γ :=
  Filter.Eventually.mono h fun _ ⟨u, ψ', ζ', h_lattice, _⟩ ↦ ⟨u, ψ', ζ', h_lattice⟩

/-- A bound for the Selmer group with divisible coefficients holds for every larger bound. -/
lemma HasDivisibleSelmerLengthLe.mono
    {ψ : AbsGal D →* PadicAlgCl ℓ} {R : GalRep ℓ D.E n} {Q : Finset (FinPlace D.E)} {γ : AbsGal D}
    {sel sel' : ENNReal} (h : HasDivisibleSelmerLengthLe ψ R Q γ sel)
    (h_le : sel ≤ sel') : HasDivisibleSelmerLengthLe ψ R Q γ sel' :=
  Filter.Eventually.mono h fun _ ⟨u, ψ', ζ', h_lattice, h_len⟩ ↦
    ⟨u, ψ', ζ', h_lattice, h_len.trans h_le⟩

end

variable [PadicIso ℓ] {n : Type} [Fintype n] [DecidableEq n]
  (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ) (ψ : AbsGal D →* PadicAlgCl ℓ) (S : Set (FinPlace D.E))
  (R : GalRep ℓ D.E n)

variable (D)

/-- A main summand: a conjugate self-dual representation of empty level whose jumps satisfy
`IsMainSummandWeights`, with four more conditions. At the places above `p₀ p₁` prime to `ℓ`, a power
prime to the place kills the image of inertia and two determinants have bounded valuation. The image
of a lattice spans all matrices, and it contains a scalar with prescribed cyclotomic character. Some
inertia element acts by a scalar of large order modulo the maximal ideal. -/
structure IsMainSummandLike : Prop extends IsConjSelfDualOfLevel D t J ∅ R,
  IsMainSummandWeights D (card n) t J where
  /-- At every `A` over a place `v ∣ p₀ p₁` prime to `ℓ`, there are an inertia element `γ` and an
  integer `N` prime to `v` such that `R` is trivial on the `N`-th powers of inertia, and
  `det (R γ - 1)` and `det (R (γ^c)⁻¹ - 1)` have valuation at most `card n` times that of
  `D.chosenGroupOrder`. If `v` is a chosen place, `γ` is the tame generator `hA.tameGenerator`. -/
  inertia_above_M : ∀ v ∈ placesAboveM D \ placesDividing D.E ℓ,
    ∀ ⦃A : ClosurePlace⦄ (hA : IsPlaceOver A v), ∃ (γ : inertiaGroup Gal(Ω/D.E) A) (N : ℕ),
    (D.IsChosen v → γ = hA.tameGenerator) ∧
    A.valuation N.cast = 1 ∧
    (∀ s ∈ inertiaGroup Gal(Ω/D.E) A, R (s ^ N) = 1) ∧
    ellVal ((R γ).val - 1).det ≤ card n * padicValNat ℓ D.chosenGroupOrder ∧
    ellVal ((R (conjGal γ.val)⁻¹).val - 1).det ≤ card n * padicValNat ℓ D.chosenGroupOrder
  /-- For all large coefficient rings `O`, the image of every lattice `u` in `R` spans all matrices
  over `O`. -/
  span_eq_top : ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ u : Gal(Ω/D.E) →* Matrix n n O,
    IsLatticeIn R u → Submodule.span O (Set.range u) = ⊤
  /-- For all large coefficient rings `O` and every lattice `u` in `R` over `O`, some `g` with
  cyclotomic character `p₀ ^ card n` or `p₁ ^ card n` acts on `u` by a scalar. -/
  exists_scalar_cyclotomicChar : ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
    ∀ u : Gal(Ω/D.E) →* Matrix n n O, IsLatticeIn R u →
    ∃ (g : Gal(Ω/D.E)) (i : Fin 2) (α : ↑O),
      (cyclotomicChar Ω ℓ g).val = D.levelPrime i ^ card n ∧ u g = α • 1
  /-- Some inertia element at a place above `p₀` or `p₁` and prime to `ℓ` acts by a scalar `y` such
  that `y ^ (ℓ ^ a * j) - 1` is a unit for all `a` and `1 ≤ j ≤ 4 * card n + 2`. -/
  exists_scalar_inertia :
      ∃ γ ∈ inertiaAbove (placesAboveM D \ placesDividing D.E ℓ), ∃ y : PadicAlgCl ℓ,
        (R γ).val = y • 1 ∧ ∀ a : ℕ, ∀ j ∈ Icc 1 (4 * card n + 2), ‖y ^ (ℓ ^ a * j) - 1‖ = 1

variable {D t J R}

/-- Let `R` be a main summand (`IsMainSummandLike`) of rank `card n`. For all large coefficient
rings `O`, the image of every lattice `u` in `R` spans all matrices over `O`, and some `g` with
cyclotomic character `p₀ ^ card n` or `p₁ ^ card n` acts on `u` by a scalar. -/
theorem IsMainSummandLike.eventually_span_eq_top_and_exists_eq_smul_one
    (hR : IsMainSummandLike D t J R) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ u : Gal(Ω/D.E) →* Matrix n n O, IsLatticeIn R u →
      Submodule.span O (Set.range u) = ⊤ ∧
      ∃ (g : Gal(Ω/D.E)) (i : Fin 2) (α : ↑O),
        (cyclotomicChar Ω ℓ g).val = D.levelPrime i ^ card n ∧ u g = α • 1 := by
  filter_upwards [hR.span_eq_top, hR.exists_scalar_cyclotomicChar] with O h_span h_scalar u hu
  exact ⟨h_span u hu, h_scalar u hu⟩

end RowColumnDefs

/-!
## The normalising character, lift settings, main summands and representations of a type

Conventions: a label is a polynomial over the residue field at a place of `O.chosenPlace`.

* `New.Selmer.normalizingAvatar`, `New.Selmer.normalizingAvatar_eq_of_isFrob_inv`,
  `New.Selmer.normalizedRep`: the normalising character, its Frobenius values, and the twist of a
  representation by it.
-/

section AptTupleDefs

open Polynomial Fintype Set GaloisRep AlgHeckeChar AutChar

variable {ℓ : ℕ} [ThePrime ℓ] {P : Parameters} {D : Data P} [PadicIso ℓ] {r n : Type}
  {m : Type} [Fintype r] [DecidableEq r] [Fintype n] [Fintype m] [DecidableEq m]

/-! ### The normalising character -/

/-- The ℓ-adic avatar of the algebraic Hecke character built from the inverse of the character
`O.charW`, with weight `-card r`. Here `card r` is the dimension of the space `W` of `O`. It
normalises the representations attached to forms on `V`, which has dimension `card n`. -/
abbrev normalizingAvatar (O : DescentPair D.E r n) : Gal(Ω/D.E) →* (PadicAlgCl ℓ)ˣ :=
  ((HasWeight.inv (μ := O.charW)).toAlgebraic (-card r) 0).avatar

/-- The value of the normalising character `New.Selmer.normalizingAvatar O` at `s` when `s⁻¹` fixes
a place `A` over `w ∤ ℓ` and acts there as the `d`-th power of Frobenius: it is the `d`-th power of
the image under the fixed isomorphism `ιℓ` of the inverse of `O.charW.frobValue r w`, the value at a
uniformiser at `w` of the Hecke character of `W` made from `O.charW`, times `q_w ^ (card r / 2)`. -/
lemma normalizingAvatar_eq_of_isFrob_inv {O : DescentPair D.E r n} {w : FinPlace D.E}
    {A : ClosurePlace} (hA : IsPlaceOver A w) (hℓ : ↑ℓ ∉ w.asIdeal) (d : ℕ) {s : AbsGal D}
    (hs : IsFrob A (w.q ^ d) s⁻¹) :
    normalizingAvatar O s = ιℓ (O.charW.frobValue r w)⁻¹ ^ d := by
  -- `s` is the local Artin symbol of some `z` of valuation `exp (-d)`. Off `ℓ` the avatar at `s` is
  -- `ιℓ` of the character at `z`. The character is unramified, so this is the `d`-th power of its
  -- value at the uniformiser `uniformizer w`, and that value unfolds to `frobValue⁻¹`.
  obtain ⟨z, hz : Valued.v z.val = WithZero.exp (-(d : ℤ)), h_art⟩ :=
    hA.exists_localArtin_eq_of_isFrob_pow hs
  let θ := (HasWeight.inv (μ := O.charW)).toAlgebraic (-card r) 0
  have h_unif : ((θ.val.1 (locIdele w (uniformizer w)) : ℂˣ) : ℂ) = (O.charW.frobValue r w)⁻¹ := by
    -- Both sides are the same product of values of `O.charW`, `υ` and `√q_w`.
    simp [θ, frobValue, AutChar.spaceChar, HasWeight.toAlgebraic, HeckeChar.atUniformizer]
    ring
  have h_unr : CharUnramifiedAt θ.val.1 w :=
    HasWeight.charUnramifiedAt_toAlgebraic (by simp) (by simp) _ _
  rw [avatar_localArtin _ hA (.inl hℓ) h_art, h_unr.apply_locIdele_eq_zpow z, hz]
  simp [← h_unif]

variable [DecidableEq n]

variable (O : DescentPair D.E r n) (k : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ)
  (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) (S : Set (FinPlace D.E))
  (R : GalRep ℓ D.E m)

/-- The normalised representation: R twisted by the character `New.Selmer.normalizingAvatar`. -/
abbrev normalizedRep (R : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ)) : Gal(Ω/D.E) →* GL n (PadicAlgCl ℓ) :=
  twistByChar (m := n) (normalizingAvatar O) R

/-! ### Scaled type polynomials -/

/-- The label c_i with its roots multiplied by the element of the residue field that names
(`New.charName`) the character `(O.tamePart w)⁻¹`, where `w = O.chosenPlace i`. -/
def scaledTypePoly (i : O.ChosenIndex) : (ResField (O.chosenPlace i))[X] :=
  (c i).scaleRoots
    (charName (faithfulChar (ResField (O.chosenPlace i))) (O.tamePart (O.chosenPlace i))⁻¹).val

/-- The descent pair `O` with the labels `c` is a lift setting for the twist `ϑ`. Conditions on the
pair: its places are `D.levelPlaces ϑ`. Its character `O.tamePart` is `D.chiMLocal ^ j * ϑ.tamePart`
with `1 ≤ j ≤ D.m`. The numbers `card r` and `O.rankDiff` are odd, with `card r ≤ D.r` and
`O.rankDiff ≤ D.t`. Conditions on the labels: each `c i` is a label of degree `card r`. Its scaled
type polynomial (`New.Selmer.scaledTypePoly`) does not have `1` as a root. Over each prime
`D.levelPrime k`, one of the labels is primitive with `card r = D.r`, or is `X - 1` with
`card r = 1`. -/
structure IsLiftSetting (ϑ : D.Twist) where
  /-- The places of `O` are those of `D.levelPlaces ϑ`. -/
  toLevelPlaces_eq : O.toLevelPlaces = D.levelPlaces ϑ
  /-- The character `O.tamePart` is `D.chiMLocal ^ j * ϑ.tamePart` for some `1 ≤ j ≤ D.m`. -/
  exists_tamePart_eq_chiMLocal_zpow_mul : ∃ j ∈ Icc 1 D.m,
    O.tamePart = D.chiMLocal ^ (j : ℤ) * ϑ.tamePart
  /-- The rank `card r` and the number `O.rankDiff` are odd. -/
  odd : Odd (card r) ∧ Odd O.rankDiff
  /-- `card r ≤ D.r` and `O.rankDiff ≤ D.t`. -/
  rank_le : card r ≤ D.r ∧ O.rankDiff ≤ D.t
  /-- Each `c i` is a label of degree `card r`. -/
  isLabel (i : O.ChosenIndex) : IsLabel (card r) (c i)
  /-- Over each prime `D.levelPrime k` there is a place `O.chosenPlace i` where either
  `card r = D.r` and `c i` is a primitive polynomial (`IsPrimitivePolynomial`), or `card r = 1` and
  `c i = X - 1`. -/
  exists_primitive_or_one (k : Fin 2) : ∃ i : O.ChosenIndex,
    ↑(D.levelPrime k) ∈ (O.chosenPlace i).asIdeal ∧
    (card r = D.r ∧ IsPrimitivePolynomial (card r) (c i) ∨ card r = 1 ∧ c i = X - 1)
  /-- The scaled type polynomial `New.Selmer.scaledTypePoly O c i` does not have `1` as a root. -/
  not_isRoot_scaledTypePoly (i : O.ChosenIndex) : ¬(scaledTypePoly O c i).IsRoot 1

open scoped Classical in
/-- The endomorphism of the space of forms given by the action of the group-algebra idempotent
attached to the tuple of labels c. -/
abbrev typeProjection : Module.End ℂ O.FormV := O.groupAlgAction (tupleIdem r c)

/-- The trace of `u` is `ψ · tr R + ∑_{e < t} cyc⁻¹ ^ e`: on traces, `u` is the sum of the twist
`ψ R` and the first `t` powers of the inverse cyclotomic character. -/
def HasLiftTrace (ψ : AbsGal D →* PadicAlgCl ℓ) (R : GalRep ℓ D.E m) (t : ℕ)
    (u : GalRep ℓ D.E n) : Prop :=
  ∀ g : AbsGal D, (u g).val.trace =
    ψ g * (R g).val.trace + ∑ e ∈ Finset.range t, cyclotomicInv ℓ D.E (PadicAlgCl ℓ) g ^ e

/-- `R` is a main summand (`IsMainSummandLike`), and it serves all twists of `O`: if the character
of a descent pair `V` is `O.u1Char` twisted by `ϑ` and the eigenform `y` for `V` lifts the system of
Hecke eigenvalues `z`, then on traces the normalised representation attached to `y` is the sum of
`ψ R` and the first `V.rankDiff` powers of the inverse cyclotomic character (`HasLiftTrace`), with
`ψ` the avatar of `ϑ⁻¹`. -/
def IsMainSummand (z : FinPlace D.E → ℕ → ℂ) (R : GalRep ℓ D.E r) : Prop :=
  -- (a) `R` is a main summand for some jumps `τ`
  (∃ τ : (D.E →+* ℂ) → Multiset ℤ, IsMainSummandLike D O.rankDiff τ R) ∧
  -- (b) the trace identity, for all data `V` whose character is `O.u1Char` twisted by `ϑ`
  ∀ {ϑ : D.TameChar} {V : DescentPair D.E r n} {y : V.FormV} {H : FinPlace D.E → ℂ[X]}
    {S : GalRep ℓ D.E n},
    V.u1Char = O.u1Char * ϑ.toAutChar → V.HasLiftHeckePolynomial y z → IsEigenform y H →
      Attached H S → HasLiftTrace ϑ.invAvatar R V.rankDiff (normalizedRep V S)

/-- A representation of a type: `R` is conjugate self-dual of twist `1 - k`, jumps `J` and level `S`
(`New.Selmer.IsConjSelfDualOfLevel`), and inertia at the place `O.chosenPlace i` acts through the
roots of the label `c i`, a polynomial over the residue field. -/
structure IsRepOfType extends IsConjSelfDualOfLevel (n := m) D k J S R where
  /-- At each place `A`, an element of inertia over `O.chosenPlace i` is killed by the polynomial
  that `IsLabelledAt` makes from the label `c i` and the tame exponent at level `(card r)!`. -/
  labeled ⦃i : O.ChosenIndex⦄ ⦃A : ClosurePlace⦄ :
      IsLabelledAt A (faithfulChar (ResField (O.chosenPlace i))) (card r).factorial
        (PolyKillsAt R A) (c i)

end AptTupleDefs

/-!
## Lift settings, label idempotents, and split places off the level

Small facts used with a descent pair `O` (`New.DescentPair`) and a tuple `c` of polynomials over the
residue fields at the places `O.chosenPlace i`. Only `New.Selmer.IsLiftSetting.card_le` and
`New.Selmer.IsLiftSetting.isChosen_chosenPlace` assume that the tuple is a lift setting for a twist
(`New.Selmer.IsLiftSetting`). The other facts hold for any tuple `c`.

* `New.Selmer.IsLiftSetting.isSymmetric_typeProjection`,
  `New.Selmer.IsLiftSetting.typeProjection_eq_self_of_mem_range`,
  `New.Selmer.IsLiftSetting.range_typeProjection_mem_invtSubmodule`: the idempotent
  `typeProjection O c` is self-adjoint and fixes its range. Its range is Hecke-stable
  (`New.DescentPair.IsHeckeStable`).
-/

section AptTuples

open Fintype GaloisRep Gf Module.End LinearMap

variable {P : Parameters} {D : Data P}
  {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]

section Labels

namespace IsLiftSetting

variable {O : DescentPair D.E r n}
  {c : (i : O.ChosenIndex) → Polynomial (ResField (O.chosenPlace i))} {ϑ : D.Twist}

/-- If the labels `c` form a lift setting for the twist `ϑ` (`New.Selmer.IsLiftSetting`), the
dimension `card n` of the space `V` of the descent pair is at most twice the rank
`D.n D.m = D.k + D.m * (D.t + 1)`. -/
lemma card_le (hc : IsLiftSetting O c ϑ) : card n ≤ 2 * D.n D.m := by
  -- `card n ≤ D.r + D.t` with `D.t = 5 * D.r`, while `D.n D.m ≥ D.m * D.t ≥ 10000 * D.t`.
  have h_card : card n ≤ D.r + D.t := by grind [hc.rank_le]
  grind [Data.n, mul_le_mul_left D.ten_thousand_le_m D.t]

/-- If the labels `c` form a lift setting for the twist `ϑ` (`New.Selmer.IsLiftSetting`), every
place `O.chosenPlace i` of the descent pair is chosen in the sense of `New.Data.IsChosen`. -/
lemma isChosen_chosenPlace (hc : IsLiftSetting O c ϑ) (i : O.ChosenIndex) :
    D.IsChosen (O.chosenPlace i) := by
  obtain ⟨j, hj⟩ : O.chosenPlace i ∈ Set.range (D.levelPlaces ϑ).chosenPlace := by
    rw [← hc.toLevelPlaces_eq]
    exact Set.mem_range_self i
  exact hj.subst (D.isChosen_levelPlaces_chosenPlace ϑ j)

open scoped Classical in
/-- The idempotent `typeProjection O c`, by which the tuple of labels `c` acts on the forms on the
space `V` of the descent pair `O`, is self-adjoint. -/
lemma isSymmetric_typeProjection [DecidableEq n] : (typeProjection O c).IsSymmetric :=
  O.innerAt_groupAlgAction (isCentralProj_tupleIdem c) _

open scoped Classical in
/-- The idempotent `typeProjection O c` fixes every form `y` in its range. -/
lemma typeProjection_eq_self_of_mem_range [DecidableEq n] {y : O.FormV}
    (hy : y ∈ (typeProjection O c).range) : typeProjection O c y = y :=
  (LinearMap.IsIdempotentElem.mem_range_iff ((isCentralProj_tupleIdem c).1.map _)).1 hy

/-- Let `c` be a tuple of polynomials over the residue fields at the chosen places of the descent
pair `O`, and `typeProjection O c` the idempotent by which the tensor product of their label
idempotents (`New.tupleIdem`) acts on the forms on `V`. The range of `typeProjection O c` is
Hecke-stable (`New.DescentPair.IsHeckeStable`): at every split place `w` such that neither `w` nor
its conjugate is among the places of `O`, and for every complex number `x`, it is stable under the
Hecke polynomial `∑_{i ≤ card n} (-x) ^ i q ^ (i (i - 1) / 2) T_{w,i}`, with `q` the norm of `w` and
`T_{w,i}` the Hecke operators at `w`. -/
lemma range_typeProjection_mem_invtSubmodule [DecidableEq n] :
    O.IsHeckeStable (typeProjection O c).range := by
  intro w hw hw_places x
  -- It suffices that the action of each group element `g` on forms commutes with the Hecke
  -- polynomial. Up to a scalar it is translation by an element that is trivial at `w` and `star w`;
  -- this commutes with the translations by elements `u` supported there, which is enough by
  -- `map_heckePolyOp`.
  refine O.range_groupAlgAction_mem_invtSubmodule fun g ↦ LinearMap.ext fun y ↦ Subtype.ext ?_
  have h_off : ↑(liftResidue (firstBlockHom O.toLevelPlaces O.incl g)) ∈ trivialOn n {w} := by
    grind [liftResidue, mem_trivialOn, mem_supportedOn]
  have h_comm (u : Gf D.E n) (hu : u ∈ supportedOn n {w}) :
      Commute u ↑(liftResidue (firstBlockHom O.toLevelPlaces O.incl g)) :=
    commute_supportedOn_trivialOn hu h_off
  -- The action of `g` is a scalar multiple of this translation, so both pass through the operator.
  refine (map_smul ..).trans (congrArg _ (map_heckePolyOp (algFormRep _ _ _) x fun u hu ↦ ?_).symm)
  rw [← mul_apply_eq_comp, ← (h_comm u hu).map, mul_apply_eq_comp]

end IsLiftSetting

end Labels

/-- Infinitely many places of `E` are split and are, with their conjugates, outside the places of
the descent pair `O`. -/
lemma frequently_isSplit_notMem_places (O : DescentPair D.E r n) :
    ∃ᶠ w : FinPlace D.E in Filter.cofinite, w.IsSplit ∧ w ∉ O.places.conjClosure := by
  classical
  -- Places of prime norm are split and infinite in number; finitely many lie in
  -- `O.places.conjClosure`.
  exact frequently_prime_q.mp (O.places.toFinite.conjClosure.eventually_cofinite_notMem.mono
    fun w hw hq ↦ ⟨isSplit_of_q_prime hq, hw⟩)

end AptTuples

end New.Selmer

end
