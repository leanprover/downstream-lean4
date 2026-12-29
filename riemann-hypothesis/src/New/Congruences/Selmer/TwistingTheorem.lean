module

import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Data.Rat.Cast.OfScientific
public import New.Congruences.FirstOrder.EvenClasses
public import New.Congruences.Selmer.GeneralTheorem
public import New.Congruences.Selmer.MainSummands
public import New.Congruences.GaloisRepresentations.SelmerHypotheses
public import New.Determinant.Twist.FitTwists
import Lib.ClassField.Global.ArtinMap
import Lib.ClassField.Global.NormTheorems
import Lib.General.NumberTheory.LargeResidueField
import Lib.PadicHodge.BlochKato
import New.Congruences.GaloisRepresentations.AttachedRepresentations
import New.Congruences.Selmer.LValueSystems

/-!
# The twisting theorem

The general twisting theorem is applied to the Selmer data of finitely many representations of
main-summand type and to the Stickelberger systems of the ramified pairs, and the Galois character
it gives is read as the `ℓ`-adic avatar of a tame character.

* `New.Selmer.SelmerDatum.TwistedLengthLe.hasDivisibleSelmerLengthLe`: a bound for the twisted
  Selmer group of a datum bounds the crystalline Selmer group of the twisted representation.
* `New.Selmer.exists_mFoldTwist_hasDivisibleSelmerLengthLe`: one tame character whose first `D.m`
  powers have small ramification, short Selmer groups on the main summands, and ratios of `L`-values
  of small valuation.

Notions from other files:
* `New.Selmer.HasDivisibleSelmerLengthLe`: a bound for the length of the Selmer group of a twisted
  representation with coefficients in `Frac(O) / O`.
* `New.Selmer.IsMainSummandLike`: the hypotheses on an `ℓ`-adic representation of the Galois group
  of `D.E` under which its Selmer groups are estimated.
* `New.Selmer.SelmerDatum`: a lattice `T` with Galois action, local conditions and an inertial
  element that acts by a scalar.
* `New.Selmer.SelmerDatum.IsCrystallineFor`: the lattice of the datum lies in a given representation
  and its local conditions are the crystalline ones.
* `New.Selmer.twistError`: the number `e'_ℓ = (4 f + 3) r v(D.chosenGroupOrder) + 2 ^ (-ℓ)`.
* `New.Data.MFoldTwist`: a tame character whose tame part has non-trivial `n`-th power at every
  place of its modulus `Q`, for `1 ≤ n ≤ D.m`.
* `New.Data.CriticalPair.ratio`: the ratio `|L(z, (νϑ^s)⁻¹)| / |L(z, ν⁻¹)|` for a sign `s`, without
  the Euler factors at the chosen places, the modulus and their conjugates.

## Relation to the literature

For finitely many main summands of Galois representations of lifts, one finite-order anticyclotomic
twist ramified at new primes makes, for each of its first m powers, all Selmer groups short and the
ratios of twisted to untwisted Hecke values barely divisible by ℓ. This limits congruences. Twists
of ℓ-power order at new primes that kill a Selmer group or keep L-values barely divisible are known
in the literature. Related work: Mazur–Rubin, Diophantine stability, 2018; Kriz–Nordentoft,
Horizontal p-adic L-functions, 2023; Hida, Non-vanishing modulo p of Hecke L-values, 2004.
-/

@[expose] public section

namespace New.Selmer

open Filter Real

open scoped NNReal ENNReal

section Lemmas

open Matrix Module Finsupp Finset CoeffRing Subalgebra RingHom

variable {ℓ : ℕ} [ThePrime ℓ]

/-- If the image of a complex number `x` under `ιℓ : ℂ ≃ ℚ̄_ℓ` has `ℓ`-adic valuation at most `c`,
then the image of `x⁻¹` has norm at most `ℓ ^ c`. -/
lemma norm_inv_le_exp_of_ellVal_le {ι : PadicIso ℓ} {x : ℂ} {c : ℝ≥0}
    (h_val : ellVal (ιℓ x : PadicAlgCl ℓ) ≤ c) :
    ‖(ιℓ x⁻¹ : PadicAlgCl ℓ)‖ ≤ exp (c * log ℓ) := by
  have h_norm := exp_neg_mul_log_le_norm_of_ellVal_le h_val
  rw [exp_neg] at h_norm
  rw [map_inv₀, norm_inv]
  exact inv_le_of_inv_le₀ (exp_pos _) h_norm

omit [ThePrime ℓ] in
/-- An `O`-linear form `l : O' →ₗ[O] O` commutes with multiplication by a matrix whose entries are
mapped from `O` to `O'`. -/
private lemma linearMap_map_mulVec {O O' n : Type*} [CommRing O] [CommRing O'] [Algebra O O']
    [Fintype n] (l : Dual O O') (A : Matrix n n O) (x : n → O') (j : n) :
    l ((A.map (algebraMap O O') *ᵥ x) j) = (A *ᵥ (l ∘ x)) j := by
  have h_linear (a : O) (y : O') : l (algebraMap O O' a * y) = a * l y := by
    rw [← Algebra.smul_def, l.map_smul, smul_eq_mul]
  simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, h_linear, Function.comp_apply]

omit [ThePrime ℓ] in
/-- An `O`-linear form `l : O' →ₗ[O] O` intertwines `relEval O' (mapRel (algebraMap O O') f)`
with `relEval O f` applied to `g ↦ l ∘ z g`. -/
private lemma linearMap_relEval_mapRel {O O' Γ n : Type*} [CommRing O] [CommRing O']
    [Algebra O O'] [Fintype n] [DecidableEq n] (l : Dual O O') (f : Γ →₀ Matrix n n O)
    (z : Γ → n → O') (i : n) :
    l (relEval O' (mapRel (algebraMap O O') f) z i) = relEval O f (fun g ↦ l ∘ z g) i := by
  rw [relEval_apply, relEval_apply, mapRel, sum_mapRange_index (by simp), sum, sum,
    Finset.sum_apply, Finset.sum_apply, map_sum]
  exact sum_congr rfl fun g _ ↦ linearMap_map_mulVec l (f g) (z g) i

section General

variable {E n : Type} [Field E] [CMFieldWithRoot5040 E] [Fintype n] {O : CoeffRing ℓ}

/-- Let `u` be a Galois representation over a coefficient ring `O ≤ O'`, and let `ψ` be an
`O'`-valued character that is trivial on the chosen decomposition groups above `ℓ`. A linear
relation that holds on the crystalline cocycles of `u` at a place above `ℓ`, with its coefficients
mapped to `O'`, is such a relation for the twist by `ψ` of the extension of `u` to `O'`. -/
lemma mapRel_crysRelations_subset [DecidableEq n] {O' : CoeffRing ℓ} (hO : O ≤ O')
    (u : Gal(Ω/E) →* Matrix n n O) {ψ : Gal(Ω/E) →* O'}
    (hψ : ∀ v ∈ placesDividing E ℓ, ∀ g ∈ decompGroup Gal(Ω/E) (placeOver v), ψ g = 1) :
    mapRel (inclusion hO).toRingHom '' crysRelations u ⊆
      crysRelations
        (twistRep (.id O') ψ ((inclusion hO).toRingHom.mapMatrix.toMonoidHom.comp u)) := by
  let : Algebra O O' := (inclusion hO).toRingHom.toAlgebra
  -- `O'` is finite and torsion-free over `O`, hence projective.
  have h_torsionFree : IsTorsionFree O O' := (inclusion.faithfulSMul hO).to_isTorsionFree
  have h_finite : Module.Finite O O' := Finite.right ℤ_[ℓ] O O'
  -- Let `f` be a relation on `crysCocyclesAt v u`, `v` above `ℓ`; we show that `mapRel _ f` holds
  -- on each crystalline cocycle `z` of the twist at `v`.
  rintro _ ⟨f', hf', rfl⟩
  obtain ⟨v, f, hf, rfl⟩ := Set.mem_iUnion.1 hf'
  refine Set.mem_iUnion.2 ⟨v, mapRel (inclusion hO).toRingHom f, fun z hz ↦ ?_,
    mapDomain_mapRange _ _ _ _ (map_add _)⟩
  -- As `O'` is projective over `O`, it suffices to test the relation with each `O`-linear form.
  suffices h_dual : ∀ (i : n) (l : Dual O O'),
      l (relEval O' (mapRel (inclusion hO).toRingHom f) z i) = 0 from
    funext fun i ↦ (forall_dual_apply_eq_zero_iff O _).1 (h_dual i)
  intro i l
  let lz : decompGroup Gal(Ω/E) (placeOver v.val) → n → ↑O :=
    (l.restrictScalars ℤ_[ℓ]).compLeft n ∘ z
  -- `ψ` is trivial on the decomposition group, so `l` is equivariant there and `l ∘ z` is a
  -- crystalline cocycle of `u`.
  have h_mem : lz ∈ crysCocyclesAt v u := by
    refine Period.crysCocycles.comp_mem hz _ fun g x ↦ funext fun j ↦ ?_
    have hψg : ψ g = 1 := hψ v v.property g g.property
    have h_comp : (l.restrictScalars ℤ_[ℓ]).compLeft n x = l ∘ x := rfl
    have h_mv : l (((u g).map (inclusion hO) *ᵥ x) j) = (u g *ᵥ (l ∘ x)) j :=
      linearMap_map_mulVec l (u g) x j
    simpa [twistRep, hψg, h_comp] using h_mv
  exact (linearMap_relEval_mapRel l f z i).trans (congrFun (hf lz h_mem) i)

/-- Let `Q` be auxiliary for a finite set `S₀` of places of `E`, and let `ψ` satisfy
`IsSmallTwist T Y ε Q ψ`. The character is ramified at every place in `Q` and trivial on the
decomposition groups above `ℓ`, so `Q` is prime to `ℓ`. The conclusion `IsAuxTwist S₀ Q ψ ε`
records this auxiliary set, the same idele description of `ψ`, and a tame-generator sum over
`Q` of at most `ε`, obtained by restricting the sum over `Q ∪ Q̄`. -/
lemma IsSmallTwist.isAuxTwist {S₀ Q : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {ι κ : Type}
    {r : ι → Type} [∀ i : ι, Fintype (r i)] [∀ i : ι, DecidableEq (r i)]
    {T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O (r i)} {Y : κ → StickelbergerSystem ℓ S₀ g₀} {ε : ℝ≥0}
    {ψ : Gal(Ω/E) →* PadicAlgCl ℓ} (hψ : IsSmallTwist T Y ε Q ψ)
    (hQ : IsAuxiliary S₀ Q) :
    IsAuxTwist S₀ Q ψ ε := by
  classical
  let γ (w : FinPlace E) : Gal(Ω/E) := w.isPlaceOver_placeOver.tameGenerator
  refine ⟨hQ, hψ.isFromU1, fun v ↦ γ v, fun v ↦ ?_, ?_⟩
  · have hvℓ := hψ.isFromU1.notMem_of_ramified (hψ.ramified v v.property)
    exact ⟨hvℓ, map_one _, placeOver v.val, v.val.isPlaceOver_placeOver, rfl⟩
  · calc
      ∑ v : Q, ellVal (ψ (γ v) - 1) = ∑ w ∈ Q, ellVal (ψ (γ w) - 1) :=
        Q.sum_coe_sort fun w ↦ ellVal (ψ (γ w) - 1)
      _ ≤ ∑ w ∈ Q ∪ Q.image star, ellVal (ψ (γ w) - 1) := sum_le_sum_of_subset subset_union_left
      _ ≤ ε := hψ.sum_ellVal_tameGenerator_sub_one_le (fun w ↦ placeOver w)
        FinPlace.isPlaceOver_placeOver

end General

/-- Let `T` be a Selmer datum over `O₀`: a Galois lattice `T.ρ` unramified outside the finite set
`T.places ⊆ S₀`, with modules of local cocycles at the places above `ℓ` and an inertial element
`T.γ` that acts by a scalar. Let `O` be a commutative ring, `e : O₀ → O` a ring map, `ρ` the
twist by the `O`-valued character `ψ` of `T.ρ` extended along `e`, and `S = T.places ∪ Q ∪ Q̄`. The
group `Sel_Q(T ψ)`, of length `T.divisibleLength Q e ψ`, consists of the cocycles for `ρ` unramified
outside `S` that obey the images under `e` of the relations `T.classRelations`. If the set of linear
relations `L` contains these images, then the module of cocycles for `ρ` unramified outside `S` that
obey `L` is at most as long as `Sel_Q(T ψ)`, both with coefficients in `Frac(O) / O`. -/
lemma divisibleSelmerLength_le_divisibleLength {E O n : Type} [Field E]
    [CMFieldWithRoot5040 E] [CommRing O] [Fintype n] [DecidableEq n]
    {ρ : Gal(Ω/E) → Matrix n n O} {S : Set (FinPlace E)} {L : Set (Gal(Ω/E) →₀ Matrix n n O)}
    {O₀ : Type} [CommRing O₀] [PadicIntegerRing O₀ ℓ]
    {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} (T : SelmerDatum ℓ S₀ g₀ O₀ n)
    {Q : Finset (FinPlace E)} {e : O₀ →+* O} {ψ : Gal(Ω/E) →* O}
    (hρ : ρ = twistRep e ψ T.ρ) (hS : S = unionWithConj T.places Q)
    (hL : mapRel e '' T.classRelations ⊆ L) :
    divisibleSelmerLength ρ S L ≤ T.divisibleLength Q e ψ := by
  subst hρ hS
  -- Both modules have the same set of places, so there is no ramification condition to check.
  exact length_mono fun z hz ↦ mem_selmerModule_of_eq_zero_on_inertiaAbove hz hL (by simp)

/-- Let `T` be a Selmer datum for `S₀`: a Galois lattice unramified outside `S₀` with local
conditions above `ℓ` and an element `T.γ`, inertial at a place of `S₀`, that acts by a scalar. Let
`Q` be auxiliary for `S₀`, so that neither `Q` nor `Q̄` meets `S₀`. A character `ψ` that comes by
`x ↦ x / x̄` from an idele class character of modulus `Q` trivial above `ℓ` is trivial at `T.γ`. -/
lemma SelmerDatum.apply_γ_eq_one {E O n : Type} [Field E]
    [CMFieldWithRoot5040 E] [CommRing O] [PadicIntegerRing O ℓ] [Fintype n] [DecidableEq n]
    {S₀ Q : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} (T : SelmerDatum ℓ S₀ g₀ O n)
    {ψ : Gal(Ω/E) →* PadicAlgCl ℓ} (hQ : IsAuxiliary S₀ Q)
    (hψ : IsFromU1 (placesDividing E ℓ) Q ψ) : ψ T.γ = 1 := by
  obtain ⟨v, ⟨hvS, -⟩, hγ⟩ := T.γ_mem_inertiaAbove
  have hv : v ∈ S₀ := T.subset hvS
  have hvQ : v ∉ Q := fun hQv ↦ by
    obtain ⟨hv_notMem, -⟩ := hQ v hQv
    exact hv_notMem hv
  have hv'Q : star v ∉ Q := fun hQv' ↦ by
    obtain ⟨-, -, -, hv_notMem⟩ := hQ (star v) hQv'
    exact hv_notMem (by rwa [star_star])
  exact hψ.eq_one_of_mem_inertiaAbove T.γ ⟨v, by simp [Set.conjClosure, hvQ, hv'Q], hγ⟩

variable {P : Parameters} {D : Data P}

/-- Let `D` be admissible data, with CM field `D.E`, primes `p₀, p₁` and level `D.N`;
`badPlaces D ℓ` is the set of places dividing `ℓ p₀ p₁ D.N`. Let `R` be an `ℓ`-adic representation
of the Galois group of `D.E`, and `T` a Selmer datum over `O` that is crystalline for `R`: its
representation `T.ρ` is conjugate to `R` over `ℚ̄_ℓ`, its places are those above `ℓ p₀ p₁` and its
local conditions are the crystalline ones; the inertial element `T.γ` acts by the scalar `T.ζ`. Let
the places of `Q` have prime norm, with `Q`, `Q̄` and the bad places pairwise disjoint, and let `ψ`
come by `x ↦ x / x̄` from an idele class character of modulus `Q` trivial above `ℓ`. Suppose that
for all large coefficient rings `O' ⊇ O` the character `ψ` has values in `O'` and `Sel_Q(T ψ)` has
length at most `b`, where `O' / ℓ` has length `1`. Then for all large `O'` there is a lattice in
`ψ R` on which `T.γ` acts by `T.ζ` and whose crystalline Selmer group for `Q` and `T.γ` has length
at most `b`. -/
lemma SelmerDatum.TwistedLengthLe.hasDivisibleSelmerLengthLe {n : Type} [Fintype n] [DecidableEq n]
    {O : CoeffRing ℓ} {g₀ : AbsGal D} {T : SelmerDatum ℓ (badPlaces D ℓ) g₀ O n}
    {Q : Finset (FinPlace D.E)} {ψ : AbsGal D →* PadicAlgCl ℓ} {b : ℝ≥0∞}
    (hT_length : T.TwistedLengthLe Q ψ b) {R : GalRep ℓ D.E n} (hT : T.IsCrystallineFor R)
    (hQ : IsAuxiliary (badPlaces D ℓ) Q) (hψ : IsFromU1 (placesDividing D.E ℓ) Q ψ) :
    HasDivisibleSelmerLengthLe ψ R Q T.γ b := by
  refine Eventually.mono hT_length fun O' ⟨hO, ψ', hψ', h_le⟩ ↦ ?_
  let e : O →+* O' := (inclusion hO).toRingHom
  have hψ'γ : ψ' T.γ = 1 := Subtype.ext ((hψ' T.γ).trans (T.apply_γ_eq_one hQ hψ))
  obtain ⟨v, ⟨-, hvℓ⟩, hγ⟩ := T.γ_mem_inertiaAbove
  have hψ'ℓ : ∀ w ∈ placesDividing D.E ℓ, ∀ g ∈ decompGroup (AbsGal D) (placeOver w), ψ' g = 1 :=
    fun w hw g hg ↦
      Subtype.ext ((hψ' g).trans (hψ.eq_one_of_mem_decompGroup hw w.isPlaceOver_placeOver hg))
  have h_places : placesAboveEllM D ℓ ∪ Set.conjClosure Q =
      (unionWithConj T.places Q : Set (FinPlace D.E)) := by
    simp [unionWithConj, hT.places_eq, Set.conjClosure]
  let u : AbsGal D →* Matrix n n O' := e.mapMatrix.toMonoidHom.comp T.ρ
  have h_rel : mapRel e '' T.classRelations ⊆
      crysRelations (twistRep (.id O') ψ' u) ∪ {Finsupp.single T.γ 1} := by
    rintro _ ⟨f, hf | rfl, rfl⟩
    · exact .inl (mapRel_crysRelations_subset hO T.ρ hψ'ℓ ⟨f, hT.localRelations_eq.subset hf, rfl⟩)
    · simp [mapRel]
  have h_scalar : twistRep (.id O') ψ' u T.γ = e T.ζ • 1 := by
    have hργ : T.ρ T.γ = T.ζ • 1 := T.ρ_eq_smul_one true
    have huγ : u T.γ = e T.ζ • 1 := by
      change (T.ρ T.γ).map e = e T.ζ • 1
      rw [hργ, map_smul' e T.ζ 1 (map_mul e), Matrix.map_one e (map_zero e) (map_one e)]
    simp [twistRep, huγ, hψ'γ]
  have h_twisted : IsTwistedLattice ψ R T.γ u ψ' (e T.ζ) :=
    { isLatticeIn := hT.isLatticeIn
      twist_eq := hψ'
      apply_eq_smul := h_scalar
      isUnit_sub_one := T.isUnit_ζ_sub_one.map e
      mem_inertiaAbove := ⟨v, hvℓ, hγ⟩ }
  have h_length :
      crystallineSelmerLength (twistRep (.id O') ψ' u) Q T.γ ≤ T.divisibleLength Q e ψ' :=
    divisibleSelmerLength_le_divisibleLength T rfl h_places h_rel
  exact ⟨u, ψ', e T.ζ, h_twisted, (normLength_mono h_length).trans h_le⟩

/-- For each of the two primes `p_i = D.levelPrime i` of the admissible data `D`, the number
`4 v(p_i - 1) + 2 ^ (-ℓ)` is at most
`twistError ℓ D = (4 D.f + 3) D.r v(D.chosenGroupOrder) + 2 ^ (-ℓ)`, where `v` is the `ℓ`-adic
valuation with `v(ℓ) = 1`. -/
lemma four_mul_ellVal_levelPrime_sub_one_add_le_twistError (i : Fin 2) :
    4 * ellVal (D.levelPrime i - 1 : PadicAlgCl ℓ) + ((1 / 2) ^ ℓ : ℝ≥0) ≤ twistError ℓ D := by
  rw [twistError]
  push_cast
  gcongr
  · exact_mod_cast D.nat_le_of_hasLogBound
  · simpa using ellVal_levelPrime_pow_sub_one_le D ℓ i ⟨le_rfl, D.nat_le_of_hasLogBound⟩

variable [PadicIso ℓ]

/-- For a tame character `τ` and `j : ℕ`, `(τ.pow j).invAvatar`, the `ℓ`-adic Galois character
attached to the inverse of `τ ^ j`, is the `j`-th power of `τ.invAvatar`. -/
lemma invAvatar_pow (τ : D.TameChar) (j : ℕ) :
    (τ.pow j).invAvatar = (τ.invAvatar : AbsGal D →* PadicAlgCl ℓ) ^ j := by
  ext g
  -- Both sides are computed on Artin symbols, which exhaust the abelianised Galois group.
  obtain ⟨x, hx⟩ := artinMap_surjective (AbsGal D) g
  simp [Data.TameChar.pow, invAvatar_eq_of_artinMap_eq hx]

/-- Let `τ` be a character of `U(1)(𝔸)` of weight `0` for the CM field `D.E` whose tame part, a
character `τ.tamePart w` of the residue field at each finite place `w`, is supported on `τ.Q`. Let
`τ.invAvatar` be the `ℓ`-adic Galois character that class field theory and the fixed isomorphism
`ℂ ≃ ℚ̄_ℓ` attach to the base change of `τ⁻¹` to `D.E`. If it is non-trivial at an element `g` of an
inertia group above a place `w` of `τ.Q`, then the tame part of `τ` at `w` is non-trivial. -/
lemma tamePart_ne_one_of_invAvatar_ne_one (τ : D.TameChar) {w : FinPlace D.E}
    (hw : w ∈ τ.Q) {g : AbsGal D} (hg : g ∈ inertiaAbove ({w} : Set (FinPlace D.E)))
    (h_ne : (τ.invAvatar : AbsGal D →* PadicAlgCl ℓ) g ≠ 1) : τ.tamePart w ≠ 1 := by
  obtain ⟨w', rfl, _, hA, hgA⟩ := hg
  -- The class of the inertial element `g` is the local Artin symbol of a unit `x` at `w'`.
  obtain ⟨x, hx, h⟩ := hA.exists_localArtin_eq_of_mem_inertiaGroup hgA
  have ha : artinMap (AbsGal D) (locIdele w' x) = g := by simp [hA.artinAt_eq_of_localArtin_eq h]
  exact fun h_triv => h_ne <| by simp [invAvatar_eq_of_artinMap_eq ha,
    τ.hasWeight.charUnramifiedAt h_triv (τ.tamePart_eq_one _ (τ.star_notMem w' hw)) x hx]

open IsDiscreteValuationRing in
/-- Let `D` be admissible data, with CM field `D.E` and primes `p₀, p₁`, and let `badPlaces D ℓ` be
the places dividing `ℓ p₀ p₁ D.N`. Fix an isomorphism `ℂ ≃ ℚ̄_ℓ` and finitely many `ℓ`-adic
representations `R i` of the Galois group of `D.E` that satisfy `IsMainSummandLike`. Let `w` be a
chosen place, that is, one dividing the factor `D.piM` of `p₀ p₁`, prime to `ℓ`. Let
`c = (4 f + 3) · D.r · v(D.chosenGroupOrder)`, where `f = D.f` is the number of infinite places of
`D.E`, `v` is the `ℓ`-adic valuation and `D.chosenGroupOrder` is the product of the orders of
`GL (D.r * D.t)` over the residue fields of the chosen places. Over some coefficient ring `O` every
`R i` has a lattice that carries a Selmer datum `T i` for the bad places and a generator `g₀` of
tame inertia at `w`. It is unramified outside `ℓ p₀ p₁` and its local conditions are the crystalline
ones. Its error term `(T i).β`, a sum of a global term and of local terms among which is the
valuation of `det((T i).ρ g₀ - 1)`, is at most `c` when `O / ℓ` is given length `1`. Finally
`IsTorsionLevel T (c + 2)` holds: `c + 2` exceeds each such `β` by more than `1`, and the residue
field of `O` has more than `2 rank(T i) len(O / ℓ ^ (c + 2)) + 1` elements. -/
lemma exists_selmerData_isTorsionLevel {I : Type} [Finite I] {r : I → Type}
    [∀ i : I, Fintype (r i)] [∀ i : I, DecidableEq (r i)] {R : ∀ i : I, GalRep ℓ D.E (r i)}
    (hR : ∀ i : I, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), IsMainSummandLike D t J (R i))
    {w : FinPlace D.E} (hw : D.IsChosen w) (hwℓ : w ∈ placesAboveM D \ placesDividing D.E ℓ)
    {c : ℕ} (hc : c = (4 * D.f + 3) * D.r * padicValNat ℓ D.chosenGroupOrder) :
    ∃ (O : CoeffRing ℓ) (T : ∀ i : I,
        SelmerDatum ℓ (badPlaces D ℓ) w.isPlaceOver_placeOver.tameGenerator O (r i)),
      (∀ i : I, (T i).IsCrystallineFor (R i)) ∧
      (∀ i : I, O.normLength (T i).β ≤ c) ∧
      IsTorsionLevel T (c + 2) := by
  choose t J h_main using hR
  have h_rank (i : I) : Fintype.card (r i) ≤ D.r := (h_main i).rank_mem.2
  -- All large rings carry the data, and arbitrarily large ones have a large residue field.
  have h_large : ∀ᶠ O : CoeffRing ℓ in atTop, ∀ i : I,
      ∃ T : SelmerDatum ℓ (badPlaces D ℓ) w.isPlaceOver_placeOver.tameGenerator O (r i),
        T.IsCrystallineFor (R i) ∧
        O.normLength T.β ≤
          (4 * D.f + 3) * Fintype.card (r i) * padicValNat ℓ D.chosenGroupOrder :=
    eventually_all.2 fun i ↦ (h_main i).eventually_exists_selmerDatum hw hwℓ
  obtain ⟨O, h_card, h_data⟩ :=
    ((frequently_lt_card_residueField ℓ (2 * D.r * (c + 2))).and_eventually h_large).exists
  choose T hT hβ using h_data
  have hβ_le (i : I) : O.normLength (T i).β ≤ c := by
    grw [hβ i, h_rank i]
    simp [hc]
  have hβ_lt (i : I) : O.normLength (T i).β + 1 < (c + 2 : ℕ) := by
    grw [hβ_le i]
    exact_mod_cast (c + 1).lt_succ_self
  have h_room (i : I) : 2 * Fintype.card (r i) * addVal O (ℓ ^ (c + 2)) + 1 ≤
      (2 * D.r * (c + 2) : ℕ) * addVal O ℓ + 1 := by
    rw [addVal_pow, nsmul_eq_mul, ← mul_assoc]
    gcongr
    exact_mod_cast Nat.mul_le_mul_right (c + 2) (Nat.mul_le_mul_left 2 (h_rank i))
  exact ⟨O, T, hT, hβ_le, hβ_lt, fun i ↦ (h_room i).trans_lt h_card⟩

end Lemmas

section TwistingTheorem

variable {P : Parameters} (D : Data P) (ℓ : ℕ) [ThePrime ℓ] (ι : PadicIso ℓ) {I : Type}

/-- The integral base bound `(4 f + 3) r v_ℓ(D.chosenGroupOrder)` in `twistError ℓ D`. -/
private noncomputable abbrev twistBaseBound : ℕ :=
  (4 * D.f + 3) * D.r * padicValNat ℓ D.chosenGroupOrder

/-- The small tolerance `2 ^ (-ℓ)` added to `twistBaseBound D ℓ` in `twistError ℓ D`. -/
private noncomputable abbrev twistTol : ℝ≥0 := (1 / 2) ^ ℓ

/-- A Stickelberger system `Y` at `w₀` controls the critical `L`-value ratio `k` if every bound
on `Y` at an auxiliary `U(1)`-twist `ξ` transfers to the valuation of `k.1.ratio ξ k.2` up to
`4 v_ℓ(w₀.q - 1)`. -/
private abbrev ControlsRatio (w₀ : FinPlace D.E)
    (k : {p : D.CriticalPair // p.IsRamified} × ℤˣ)
    (Y : StickelbergerSystem ℓ (badPlaces D ℓ) w₀.isPlaceOver_placeOver.tameGenerator) : Prop :=
  ∀ ξ : D.Twist,
    IsAuxiliary (badPlaces D ℓ) ξ.Q → IsFromU1 (placesDividing D.E ℓ) ξ.Q ξ.invAvatar →
    ∀ b : ℝ≥0∞, ellVal (groupRingEval ξ.invAvatar (Y.element ξ.Q)) ≤ Y.β + b →
      ellVal (ιℓ ((k.1 : D.CriticalPair).ratio ξ k.2)) ≤
        4 * ellVal (w₀.q - 1 : PadicAlgCl ℓ) + b

/-- Given an auxiliary set `Q` (`hQ`) and a Galois character `ψ` coming from `U(1)` (`hU1`) whose
powers `ψ ^ j` (`j ∈ D.LiftIndex`, with `1 ∈ D.LiftIndex`) are ramified at every place of `Q`
(`h_ram`), there is an `m`-fold twist `τ : D.MFoldTwist` with modulus `Q` and inverse avatar `ψ`. -/
private lemma exists_mFoldTwist_eq_invAvatar_of_ramified {Q : Finset (FinPlace D.E)}
    {ψ : AbsGal D →* PadicAlgCl ℓ} (h_one : 1 ∈ D.LiftIndex)
    (hQ : IsAuxiliary (badPlaces D ℓ) Q) (hU1 : IsFromU1 (placesDividing D.E ℓ) Q ψ)
    (h_ram : ∀ j ∈ D.LiftIndex, ∀ w ∈ Q, ∃ g ∈ inertiaAbove {w}, (ψ ^ j) g ≠ 1) :
    ∃ τ : D.MFoldTwist, τ.Q = Q ∧ τ.invAvatar = ψ := by
  obtain ⟨τ, rfl, rfl⟩ : ∃ τ : D.TameChar, τ.Q = Q ∧ ψ = τ.invAvatar :=
    exists_tameChar_invAvatar_eq hQ hU1
  have h_pow_ne : ∀ j ∈ D.LiftIndex, ∀ w ∈ τ.Q, τ.tamePart w ^ j ≠ 1 := by
    intro j hj w hw
    obtain ⟨g, hg, h_ne⟩ := h_ram j hj w hw
    exact tamePart_ne_one_of_invAvatar_ne_one (τ.pow j) hw hg
      (by simpa only [invAvatar_pow] using h_ne)
  let τ' : D.MFoldTwist :=
    { toTameChar := τ, tamePart_ne_one := by simpa using h_pow_ne 1 h_one, pow_ne_one := h_pow_ne }
  exact ⟨τ', rfl, rfl⟩

/-- Given admissible data `D`, a prime `ℓ` with `p`-adic isomorphism `ι`, a place `w₀` of norm
`D.levelPrime i₀` (`hq`), Selmer data `T` over a coefficient ring `O` that are crystalline for the
representations `R` (`hT`), with normalised length bound `hβ_le`, Stickelberger systems
`Y` controlling the critical `L`-value ratios (`hY`), and an auxiliary set `Q` (`hQ`) with a
character `ψ` whose powers `ψ ^ j` (`j ∈ D.LiftIndex`, with `1 ∈ D.LiftIndex` by `h_one`) are small
twists for `T` and `Y` at tolerance `(1 / 2) ^ ℓ` (`hψ`), there is an `m`-fold twist
`τ : D.MFoldTwist` whose powers satisfy the auxiliary ramification, divisible Selmer length, and
`L`-value ratio bounds at `twistError ℓ D`. -/
private lemma exists_mFoldTwist_of_isSmallTwist {r : I → Type} [∀ i : I, Fintype (r i)]
    [∀ i : I, DecidableEq (r i)] {R : ∀ i : I, GalRep ℓ D.E (r i)} {w₀ : FinPlace D.E} {i₀ : Fin 2}
    (hq : w₀.q = D.levelPrime i₀) {O : CoeffRing ℓ}
    {T : ∀ i : I, SelmerDatum ℓ (badPlaces D ℓ) w₀.isPlaceOver_placeOver.tameGenerator O (r i)}
    (hT : ∀ i : I, (T i).IsCrystallineFor (R i))
    (hβ_le : ∀ i : I, O.normLength (T i).β ≤ (twistBaseBound D ℓ : ℕ))
    {Y : {p : D.CriticalPair // p.IsRamified} × ℤˣ →
      StickelbergerSystem ℓ (badPlaces D ℓ) w₀.isPlaceOver_placeOver.tameGenerator}
    (hY : ∀ k : {p : D.CriticalPair // p.IsRamified} × ℤˣ, ControlsRatio D ℓ ι w₀ k (Y k))
    {Q : Finset (FinPlace D.E)} {ψ : AbsGal D →* PadicAlgCl ℓ}
    (h_one : 1 ∈ D.LiftIndex) (hQ : IsAuxiliary (badPlaces D ℓ) Q)
    (hψ : ∀ j ∈ D.LiftIndex, IsSmallTwist T Y (twistTol ℓ) Q (ψ ^ j)) :
    ∃ τ : D.MFoldTwist, ∀ j : D.LiftIndex,
      let ξ : D.Twist := τ.powTwist j
      -- The ramification is auxiliary and small.
      IsAuxTwist (badPlaces D ℓ) ξ.Q ξ.invAvatar (twistError ℓ D) ∧
      -- The Selmer groups of the twisted representations are short.
      (∀ i : I, ∃ γ : AbsGal D,
        HasDivisibleSelmerLengthLe ξ.invAvatar (R i) ξ.Q γ (twistError ℓ D)) ∧
      -- The ratios of `L`-values have small valuation.
      ∀ (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ellVal (ιℓ (p.ratio ξ s)) ≤ twistError ℓ D := by
  have h_error : (twistError ℓ D : ℝ≥0∞) = (twistBaseBound D ℓ : ℕ) + twistTol ℓ := by
    simp [twistError, twistTol]
  -- `ψ` is the avatar of the inverse of an `m`-fold twist `τ'`, because `ψ, …, ψ ^ m` ramify at
  -- all primes of `Q`.
  obtain ⟨τ', rfl, rfl⟩ : ∃ τ : D.MFoldTwist, τ.Q = Q ∧ τ.invAvatar = ψ :=
    exists_mFoldTwist_eq_invAvatar_of_ramified D ℓ ι h_one hQ
      (by simpa using (hψ 1 h_one).isFromU1) fun j hj w hw ↦ (hψ j hj).ramified w hw
  have h_pow :
      ∀ j ∈ D.LiftIndex, IsSmallTwist T Y (twistTol ℓ) τ'.Q (τ'.toTameChar.pow j).invAvatar := by
    simpa only [invAvatar_pow] using hψ
  refine ⟨τ', fun ⟨j, hj⟩ ↦ ?_⟩
  have h_small : IsSmallTwist T Y (twistTol ℓ) τ'.Q (τ'.toTameChar.pow j).invAvatar := h_pow j hj
  refine ⟨?_, fun i ↦ ?_, fun p s hp ↦ ?_⟩
  · have hε : twistTol ℓ ≤ twistError ℓ D := le_add_self
    exact (h_small.mono T Y hε).isAuxTwist hQ
  · have h_length : (T i).TwistedLengthLe τ'.Q (τ'.toTameChar.pow j).invAvatar (twistError ℓ D) :=
      (h_small.length_le i).mono (by grw [h_error, hβ_le i])
    exact ⟨(T i).γ, h_length.hasDivisibleSelmerLengthLe (hT i) hQ h_small.isFromU1⟩
  · calc
      ellVal (ιℓ (p.ratio (τ'.toTameChar.pow j) s)) ≤
          4 * ellVal (w₀.q - 1 : PadicAlgCl ℓ) + twistTol ℓ :=
        hY (⟨p, hp⟩, s) (τ'.powTwist ⟨j, hj⟩) hQ h_small.isFromU1 (twistTol ℓ)
          (h_small.ellVal_value_le (⟨p, hp⟩, s))
      _ ≤ twistError ℓ D := by
        rw [hq]
        exact four_mul_ellVal_levelPrime_sub_one_add_le_twistError i₀

/-- The twisting theorem. Let `D` be admissible data for the parameters `P` (a modulus and the field
`K = ℚ(√-d)`), with CM field `D.E`, primes `p₀, p₁` and level `D.N`. The bad places are those
dividing `ℓ p₀ p₁ D.N`; the chosen places are those dividing the factor `D.piM` of `p₀ p₁` from `K`.
Fix an isomorphism `ιℓ : ℂ ≃ ℚ̄_ℓ` (the datum `ι`) and finitely many `ℓ`-adic representations `R i`
of the Galois group of `D.E` that satisfy `IsMainSummandLike D t J` for some `t` and `J`:
`R^c ≅ R^∨(1 - t)`, `J` gives the jumps at the complex embeddings, the image is large and inertia
above `p₀ p₁` is controlled. Let
`e'_ℓ = twistError ℓ D = (4 D.f + 3) D.r v(D.chosenGroupOrder) + 2 ^ (-ℓ)`, with `v` the `ℓ`-adic
valuation. Then there is a character `τ` of `U(1)(𝔸)` of weight `0`, tamely ramified on a finite set
`Q` of places, such that each power `ξ = τ ^ j` with `1 ≤ j ≤ D.m` is ramified at every place of
`Q = ξ.Q` (`D.MFoldTwist`) and satisfies:
* the `ℓ`-adic Galois character `ψ = ξ.invAvatar` attached to `ξ⁻¹` is anticyclotomic and trivial
  above `ℓ`; the places of `Q` have prime norm, and `Q`, `Q̄` and the bad places are pairwise
  disjoint; `∑ v(ψ γ_w - 1) ≤ e'_ℓ` for some tame inertia generators `γ_w`, `w ∈ Q`;
* for each `i` there are an inertial element `γ` away from `ℓ` and a scalar `ζ`, with `ζ - 1` a
  unit, such that over all large coefficient rings `O` the element `γ` acts by `ζ` on a lattice in
  `ψ R i`, and the module of cocycles with coefficients in `Frac(O) / O` that are unramified outside
  `ℓ p₀ p₁`, `Q`, `Q̄`, crystalline above `ℓ` and zero at `γ` has length at most `e'_ℓ` (`O / ℓ` has
  length `1`);
* for each pair `p = (ν, z)` of a character `ν` of `U(1)(𝔸)` of weight `-c` and an integer
  `1 ≤ z ≤ D.t` with `z ≤ c ≤ 4 D.b`, the tame part of `ν` being non-trivial exactly at the chosen
  places, and each sign `s = ±1`, the image under `ιℓ` of `|L(z, (ν ξ^s)⁻¹)| / |L(z, ν⁻¹)|` has
  valuation at most `e'_ℓ`. The Euler factors at the chosen places, in the numerator also at `Q`,
  and at their conjugates are omitted. -/
theorem exists_mFoldTwist_hasDivisibleSelmerLengthLe [Finite I] {r : I → Type}
    [∀ i : I, Fintype (r i)] [∀ i : I, DecidableEq (r i)] {R : ∀ i : I, GalRep ℓ D.E (r i)}
    (hR : ∀ i : I, ∃ (t : ℕ) (J : (D.E →+* ℂ) → Multiset ℤ), IsMainSummandLike D t J (R i)) :
    ∃ τ : D.MFoldTwist, ∀ j : D.LiftIndex,
      let ξ : D.Twist := τ.powTwist j
      -- The ramification is auxiliary and small.
      IsAuxTwist (badPlaces D ℓ) ξ.Q ξ.invAvatar (twistError ℓ D) ∧
      -- The Selmer groups of the twisted representations are short.
      (∀ i : I, ∃ γ : AbsGal D,
        HasDivisibleSelmerLengthLe ξ.invAvatar (R i) ξ.Q γ (twistError ℓ D)) ∧
      -- The ratios of `L`-values have small valuation.
      ∀ (p : D.CriticalPair) (s : ℤˣ), p.IsRamified →
        ellVal (ιℓ (p.ratio ξ s)) ≤ twistError ℓ D := by
  -- Apply the general theorem for the bad places and the tame generator at a chosen place `w₀`
  -- that is prime to `ℓ`, with `ε = 2 ^ (-ℓ)`.
  obtain ⟨w₀, i₀, hw₀, hw₀ℓ, hq⟩ : ∃ (w₀ : FinPlace D.E) (i₀ : Fin 2), D.IsChosen w₀ ∧
      w₀ ∈ placesAboveM D \ placesDividing D.E ℓ ∧ w₀.q = D.levelPrime i₀ :=
    exists_chosen_notMem_placesDividing D ℓ
  obtain ⟨hw₀_above, hw₀_notMem⟩ := hw₀ℓ
  let g₀ : AbsGal D := w₀.isPlaceOver_placeOver.tameGenerator
  have hg₀ : g₀ ∈ inertiaAbove (badPlaces D ℓ \ placesDividing D.E ℓ) :=
    ⟨w₀, ⟨placesAboveEllM_subset_badPlaces D ℓ (.inr hw₀_above), hw₀_notMem⟩,
      placeOver w₀, w₀.isPlaceOver_placeOver, Subtype.property _⟩
  have hm : 1 ≤ D.m := D.nat_le_of_hasLogBound
  have h_one : 1 ∈ D.LiftIndex := ⟨le_rfl, hm⟩
  obtain ⟨O, T, hT, hβ_le, h_level⟩ :
      ∃ (O : CoeffRing ℓ) (T : ∀ i : I, SelmerDatum ℓ (badPlaces D ℓ) g₀ O (r i)),
        (∀ i : I, (T i).IsCrystallineFor (R i)) ∧
        (∀ i : I, O.normLength (T i).β ≤ (twistBaseBound D ℓ : ℕ)) ∧
        IsTorsionLevel T (twistBaseBound D ℓ + 2) :=
    exists_selmerData_isTorsionLevel hR hw₀ ⟨hw₀_above, hw₀_notMem⟩ rfl
  have h_systems (k : {p : D.CriticalPair // p.IsRamified} × ℤˣ) :
      ∃ Y : StickelbergerSystem ℓ (badPlaces D ℓ) g₀, ControlsRatio D ℓ ι w₀ k Y :=
    exists_stickelbergerSystem_ellVal_ratio_le hw₀ hw₀_notMem k.1.property k.2
  choose Y hY using h_systems
  obtain ⟨Q, ψ, hQ, hψ⟩ : ∃ (Q : Finset (FinPlace D.E)) (ψ : AbsGal D →* PadicAlgCl ℓ),
      IsAuxiliary (badPlaces D ℓ) Q ∧ ∀ j ∈ D.LiftIndex, IsSmallTwist T Y (twistTol ℓ) Q (ψ ^ j) :=
    exists_anticyclotomic_twist T Y hg₀ h_level hm (by positivity)
  exact exists_mFoldTwist_of_isSmallTwist D ℓ ι hq hT hβ_le hY h_one hQ hψ

end TwistingTheorem

end New.Selmer
