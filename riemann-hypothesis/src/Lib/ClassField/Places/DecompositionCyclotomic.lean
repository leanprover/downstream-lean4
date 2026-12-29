module

public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.NumberTheory.Cyclotomic.Surjectivity
import TauCeti.NumberTheory.Cyclotomic.ValuationFrobenius
import TauCeti.RingTheory.RootsOfUnity.Basic
public import Lib.General.Topology
public import Lib.ClassField.GaloisCohomology.ContinuousCocycles
public import Lib.ClassField.Places.ProfiniteGalois -- shake: keep (needed public by an exposed definition)
import TauCeti.NumberTheory.Cyclotomic.FixingSubgroup

/-!
# Decomposition and inertia groups, and cyclotomic characters at Frobenii and inertia

This file studies decomposition and inertia groups of valuation subrings in a Galois group, and the
values of cyclotomic characters at Frobenius elements and on inertia groups. For a valuation subring
`A` of `Ω`, `New.decompGroup Γ A` is the stabiliser of `A`. `New.inertiaGroup Γ A` consists of the
elements of `New.decompGroup Γ A` that act trivially modulo the maximal ideal.
`New.cyclotomicCharMod Ω N : Γ →* (ZMod N)ˣ` and `New.cyclotomicChar Ω l : Γ →* ℤ_[l]ˣ` give the
action on the `N`-th roots of unity and on the roots of unity of `l`-power order, and
`New.IsFrob A q σ` says that `σ` preserves `A` and acts as `x ^ q` modulo its maximal ideal.

## Main definitions and results

* `New.cyclotomicCharMod_eq_iff`: the value at `g` is `a` iff `g • ζ = ζ ^ a` whenever `ζ ^ N = 1`.
* `New.IsFrob.cyclotomicCharMod_eq`, `New.IsFrob.cyclotomicChar_eq`: the value at a Frobenius for
  `q` is `q`, away from `N` or `l`; the case `q = 1` is inertia. The reason is
  `New.eq_of_val_sub_lt_one`: distinct `N`-th roots of unity stay distinct modulo the maximal ideal.
* `New.cyclotomicCharMod_surjective`: for the Galois group of `New.Ω` over `ℚ`, the character modulo
  `N` is onto.

Notions from other files:
* `New.IsProGalois`: a profinite group acts on the Galois extension Ω/K as its Galois group, with
  open stabilisers.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

@[expose] public section

noncomputable section

/-!
## Decomposition and inertia groups in a Galois group

Here `Γ` is the Galois group of `Ω / K` (`New.IsProGalois`) and `A` is a valuation subring of `Ω`.
-/

section DecompositionInertia

open MulSemiringAction Set

namespace New

variable {Γ Ω : Type*} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω]
  {A : ValuationSubring Ω} {σ : Γ}
  {K : Type*} [Field K] [Algebra K Ω] [TopologicalSpace Γ] [IsProGalois Γ K Ω]

include K

/-- For the Galois group `Γ` of `Ω / K`, the decomposition group of `A` is closed. -/
instance isClosed_decompGroup : IsClosed (decompGroup Γ A : Set Γ) := by
  have h_eq : (decompGroup Γ A : Set Γ) = ⋂ x : Ω, {σ : Γ | σ • x ∈ A ↔ x ∈ A} := by
    ext σ
    simpa using mem_decompGroup_iff
  rw [h_eq]
  exact isClosed_iInter fun x ↦ isClosed_setOf_smul x fun y ↦ y ∈ A ↔ x ∈ A

omit K [Field K] [Algebra K Ω] [TopologicalSpace Γ] [IsProGalois Γ K Ω] in
/-- For any `σ` in the decomposition group of `A`, pulling `A.valuation` back along the action of
`σ` yields an equivalent valuation. -/
private lemma decompGroup.isEquiv_val_comap (hσ : σ ∈ decompGroup Γ A) :
    (A.valuation.comap (toRingHom Γ Ω σ)).IsEquiv A.valuation :=
  Valuation.isEquiv_of_val_le_one fun {z} ↦ by
    simpa [ValuationSubring.valuation_le_one_iff] using mem_decompGroup_iff.mp hσ z

/-- For `Γ` the Galois group of `Ω / K`, an element `σ` of the decomposition group of `A` preserves
the valuation of `A`: `σ • x` and `x` have the same valuation for every `x` in `Ω`. -/
lemma decompGroup.val_smul (hσ : σ ∈ decompGroup Γ A) (x : Ω) :
    A.valuation (σ • x) = A.valuation x := by
  have h_equiv : (A.valuation.comap (toRingHom Γ Ω σ)).IsEquiv A.valuation :=
    decompGroup.isEquiv_val_comap hσ
  -- A positive power of the valuation of `x` is the valuation of an element of `K`.
  obtain ⟨n, r, hn, -, h_pow⟩ :=
    A.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := K) x)
  -- The equivalent valuation obtained by applying `σ` satisfies the same equality, and `σ` fixes
  -- the base element. Cancel the positive power to compare the original valuations.
  have h_conj : A.valuation (σ • (x ^ n)) = A.valuation (σ • algebraMap K Ω r) :=
    h_equiv.eq_iff.mpr (by simpa only [Valuation.map_pow] using h_pow)
  rw [smul_pow', smul_algebraMap, Valuation.map_pow, ← h_pow] at h_conj
  exact (pow_left_inj₀ zero_le zero_le hn.ne').mp h_conj

/-- For the Galois group `Γ` of `Ω / K`, the inertia group of `A` is closed. -/
instance isClosed_inertiaGroup : IsClosed (inertiaGroup Γ A : Set Γ) := by
  -- inertia is cut out of `decompGroup Γ A` by one condition on `σ • x` for each `x`
  have h_closed : IsClosed {σ : Γ | ∀ x : Ω, A x ≤ 1 → A (σ • x - x ^ 1) < 1} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_setOf_smul x fun y ↦ A x ≤ 1 → A (y - x ^ 1) < 1
  exact isClosed_decompGroup.inter h_closed

end New

end DecompositionInertia

/-!
## Cyclotomic characters modulo N and ℓ-adic at Frobenii and inertia

Here a group `Γ` acts on a field `Ω` by ring automorphisms. `A N = 1` says that `N` is a unit of
`A`.
-/

namespace New

open Function NeZero ZMod HasEnoughRootsOfUnity PadicInt Units rootsOfUnity

variable {Γ Ω : Type*} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω]
  {N q : ℕ} {σ g : Γ} {A : ValuationSubring Ω} (h_frob : IsFrob A q σ) (hN : A N = 1) {ζ : Ω}

section

/-! ### Roots of unity modulo a valuation -/

/-- A ring homomorphism from an integral domain preserves primitivity of an `N`-th root of unity
when `N` is nonzero in the target ring. -/
lemma _root_.IsPrimitiveRoot.map_of_neZero_natCast {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [NeZero (N : S)] {x : R} (hx : IsPrimitiveRoot x N) (f : R →+* S) :
    IsPrimitiveRoot (f x) N := by
  refine ⟨by rw [← map_pow, hx.pow_eq_one, map_one], fun l hl ↦ ?_⟩
  have h_not_mem : (N : R) ∉ RingHom.ker f := by simpa using NeZero.ne (N : S)
  have h_pow : x ^ l = 1 := TauCeti.eq_one_of_pow_eq_one_of_sub_one_mem h_not_mem
    (by rw [pow_right_comm, hx.pow_eq_one, one_pow]) (by simpa [sub_eq_zero] using hl)
  exact hx.dvd_of_pow_eq_one l h_pow

/-- An `N`-th root of unity `x` in `Ω` with `A.valuation (x - 1) < A.valuation N` is `1`. -/
private lemma root_eq_one_of_val_sub_lt {x : Ω} (hx : x ^ N = 1)
    (h_val_lt : A.valuation (x - 1) < A.valuation N) : x = 1 := by
  -- The binomial expansion of x ^ (N + 1) gives N * (x - 1) = -(x - 1)^2 * b.
  obtain ⟨a, _⟩ := (A.valuation_le_iff _ _).mp h_val_lt.le
  obtain ⟨b, _⟩ := sq_dvd_add_pow_sub_sub (a * N) (1 : A) (N + 1)
  contrapose! h_val_lt
  refine (A.valuation_le_iff _ _).mpr ⟨-b, ?_⟩
  simp_all [Subtype.ext_iff]
  grind

/-- If `x` and `y` have the same `N`-th power and that power is a unit of `A`, then
`A.valuation (x - y) < A.valuation N` forces `x = y`. -/
lemma eq_of_pow_eq_of_val_sub_lt {x y : Ω} (h_pow : x ^ N = y ^ N)
    (h_unit : A.valuation (y ^ N) = 1) (h_val_lt : A.valuation (x - y) < A.valuation N) :
    x = y := by
  have hN : N ≠ 0 := fun h ↦ by simp [h] at h_val_lt
  have hy : A.valuation y = 1 :=
    (pow_eq_one_iff_of_nonneg zero_le hN).mp (by simpa only [map_pow] using h_unit)
  have hy_ne : y ≠ 0 := by aesop
  have h_root : (x / y) ^ N = 1 := by rw [div_pow, h_pow, div_self (pow_ne_zero _ hy_ne)]
  have h_close : A.valuation (x / y - 1) < A.valuation N := by
    simpa [div_sub_one hy_ne, hy] using h_val_lt
  exact eq_of_div_eq_one (root_eq_one_of_val_sub_lt h_root h_close)

/-- If `N` is a unit of `A` (`hN`), two `N`-th roots of unity that are congruent modulo the maximal
ideal are equal. -/
lemma eq_of_val_sub_lt_one (hN : A N = 1) {x y : Ω} (hx : x ^ N = 1) (hy : y ^ N = 1)
    (h_lt : A (x - y) < 1) : x = y :=
  eq_of_pow_eq_of_val_sub_lt (hx.trans hy.symm) (by rw [hy, map_one]) (h_lt.trans_eq hN.symm)

end

variable [IsAlgClosed Ω] [CharZero Ω] [NeZero N] {a M : ℕ} [NeZero M]

/-! ### The character modulo `N` -/

/-- `g` acts on an `N`-th root of unity `ζ` as the power of `ζ` given by the character modulo
`N`. -/
lemma smul_eq_pow_cyclotomicCharMod (g : Γ) (hζ : ζ ^ N = 1) :
    g • ζ = ζ ^ (cyclotomicCharMod Ω N g : ZMod N).val :=
  modularCyclotomicCharacter.spec Ω _ (MulSemiringAction.toRingAut Γ Ω g) (mkOfPowEq ζ hζ).property

/-- If `g • ζ = ζ ^ a` for a primitive `N`-th root of unity `ζ`, then the character modulo `N`
takes the value `a` at `g`. -/
lemma cyclotomicCharMod_eq_of_isPrimitiveRoot (hζ : IsPrimitiveRoot ζ N) (hg : g • ζ = ζ ^ a) :
    (cyclotomicCharMod Ω N g).val = a := by
  -- both values are exponents below `N` that give `g • ζ`, and `ζ` is primitive
  apply val_injective N
  have h_pow : ζ ^ (cyclotomicCharMod Ω N g : ZMod N).val = ζ ^ (a : ZMod N).val := by
    rw [← smul_eq_pow_cyclotomicCharMod g hζ.pow_eq_one, hg, val_natCast,
      ← pow_eq_pow_mod a hζ.pow_eq_one]
  exact hζ.pow_inj (val_lt _) (val_lt _) h_pow

/-- Let `Ω` be algebraically closed of characteristic zero and `N ≠ 0`. The character modulo `N`
takes the value `a` at `g` if and only if `g • ζ = ζ ^ a` for every `N`-th root of unity `ζ`. -/
lemma cyclotomicCharMod_eq_iff :
    (cyclotomicCharMod Ω N g).val = a ↔ ∀ ζ : Ω, ζ ^ N = 1 → g • ζ = ζ ^ a := by
  refine ⟨fun h_val ζ hζ ↦ ?_, fun h_all ↦ ?_⟩
  · rw [smul_eq_pow_cyclotomicCharMod g hζ, h_val, val_natCast, ← pow_eq_pow_mod a hζ]
  · -- test on a primitive `N`-th root of unity
    obtain ⟨ζ, hζ⟩ : ∃ ζ : Ω, IsPrimitiveRoot ζ N := prim
    exact cyclotomicCharMod_eq_of_isPrimitiveRoot hζ (h_all ζ hζ.pow_eq_one)

/-- If `M ∣ N`, a value of the character modulo `N` is also its value modulo `M`. -/
lemma cyclotomicCharMod_eq_of_dvd (h_dvd : M ∣ N) (h_val : (cyclotomicCharMod Ω N g).val = a) :
    (cyclotomicCharMod Ω M g).val = a := by
  obtain ⟨c, rfl⟩ := h_dvd
  rw [cyclotomicCharMod_eq_iff] at h_val ⊢
  -- an `M`-th root of unity is also an `(M * c)`-th root of unity
  exact fun ζ hζ ↦ h_val ζ (by rw [pow_mul, hζ, one_pow])

/-- If `M ∣ N`, the kernel of the character modulo `N` lies in that of the character modulo `M`. -/
lemma cyclotomicCharMod_eq_one_of_dvd (h_dvd : M ∣ N) (h_one : cyclotomicCharMod Ω N g = 1) :
    cyclotomicCharMod Ω M g = 1 := by
  simpa using cyclotomicCharMod_eq_of_dvd (a := 1) h_dvd (by simp [h_one])

/-- `New.cyclotomicCharMod_eq_iff` for the units of `Ω` written additively (`DiscreteUnits Ω`, on
which `g` acts by `New.unitsRep`): the value at `g` is `a` if and only if `g` acts on the
`N`-torsion as multiplication by `a`. -/
lemma cyclotomicCharMod_eq_iff_unitsRep :
    (cyclotomicCharMod Ω N g).val = a ↔ ∀ ⦃u : DiscreteUnits Ω⦄,
      N • u = 0 → unitsRep g u = a • u := by
  -- The `N`-torsion of the unit group, written additively, is the group of `N`-th roots of unity.
  refine cyclotomicCharMod_eq_iff.trans
    ⟨fun h u hu ↦ ext (h u.toMul.val (val_inj.mpr hu)), fun h ζ hζ ↦ ?_⟩
  exact val_inj.mpr (h (rootsOfUnity.mkOfPowEq ζ hζ).property)

/-- `g` is in the kernel of the character modulo `N` if and only if it fixes the `N`-torsion of
the units of `Ω`. -/
lemma cyclotomicCharMod_eq_one_iff :
    cyclotomicCharMod Ω N g = 1 ↔ ∀ y : DiscreteUnits Ω, N • y = 0 → unitsRep g y = y := by
  simpa using cyclotomicCharMod_eq_iff_unitsRep (a := 1)

section

include h_frob hN

/-- Let `σ` be a Frobenius for `q` at `A` (`h_frob : IsFrob A q σ`) and let `N` be a unit of `A`
(`hN : A N = 1`). Then the character modulo `N` takes the value `q` at `σ`. -/
lemma IsFrob.cyclotomicCharMod_eq : (cyclotomicCharMod Ω N σ).val = q := by
  exact TauCeti.coe_modularCyclotomicCharacter_eq_of_valuation_sub_pow_lt_one
    (σ := MulSemiringAction.toRingEquiv Γ Ω σ)
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity Ω N) hN
    (fun _ hx ↦ h_frob.valuation_sub_pow_lt_one hx)

/-- Let `Ω` be algebraically closed of characteristic zero, `N ≠ 0` a unit of `A` (`hN`), and `σ`
stabilise `A` with `σ x ≡ x ^ q` on `A` (`h_frob`). Then `σ` fixes the `N`-th roots of unity if
and only if `q ≡ 1 [MOD N]`. -/
lemma IsFrob.mem_ker_cyclotomicCharMod_iff :
    σ ∈ (New.cyclotomicCharMod Ω N).ker ↔ q ≡ 1 [MOD N] := by
  simp [← h_frob.cyclotomicCharMod_eq hN, ← natCast_eq_natCast_iff]

end

/-- An element of the inertia group of `A` lies in the kernel of the character modulo any `N` that
is a unit of `A`. -/
lemma cyclotomicCharMod_eq_one_of_mem_inertiaGroup (hσ : σ ∈ inertiaGroup Γ A) (hN : A N = 1) :
    cyclotomicCharMod Ω N σ = 1 :=
  (hσ.mem_ker_cyclotomicCharMod_iff hN).mpr rfl

/-- Every additive map from `ZMod N` to the units of `Ω` is equivariant, when `g` acts on `ZMod N`
through the character. -/
lemma map_cyclotomicCharMod_mul (μ : ZMod N →+ DiscreteUnits Ω) (g : Γ) (a : ZMod N) :
    μ ((cyclotomicCharMod Ω N g).val * a) = unitsRep g (μ a) := by
  simp [cyclotomicCharMod_eq_iff_unitsRep.mp
    (ZMod.natCast_zmod_val (cyclotomicCharMod Ω N g : ZMod N)).symm, ← map_nsmul, natCast_self]

variable {l : ℕ} [Fact (Nat.Prime l)] {K : Type*} [Field K] [Algebra K Ω]

/-! ### The `l`-adic character -/

/-- The character modulo `l ^ r` is the reduction of the `l`-adic character. -/
lemma cyclotomicCharMod_prime_pow_eq (r : ℕ) :
    cyclotomicCharMod (Γ := Γ) Ω (l ^ r) =
      (map (toZModPow r).toMonoidHom).comp (cyclotomicChar Ω l) := by
  ext
  exact (cyclotomicCharacter.toZModPow ..).symm

/-- `l ^ r` divides `χ_l(σ) - q` in `ℤ_l` if and only if the character modulo `l ^ r` takes the
value `q` at `σ`; here `χ_l` is the `l`-adic cyclotomic character `New.cyclotomicChar Ω l`. -/
lemma pow_dvd_cyclotomicChar_sub_iff (r : ℕ) :
    l.cast ^ r ∣ (cyclotomicChar Ω l σ).val - q ↔ (cyclotomicCharMod Ω (l ^ r) σ).val = q := by
  simp [← Ideal.mem_span_singleton, ← ker_toZModPow, cyclotomicCharMod_prime_pow_eq, sub_eq_zero]

/-- If the cyclotomic character modulo `N` takes the value `a` at `g`, then every divisor `m`
of `N` divides `χ_l(g) - a` in `ℤ_[l]`. -/
lemma dvd_cyclotomicChar_sub_of_mod_eq {m : ℕ} (hm : m ∣ N)
    (h_mod : (cyclotomicCharMod Ω N g).val = a) :
    (m : ℤ_[l]) ∣ (cyclotomicChar Ω l g).val - a := by
  -- Up to a unit, `m` is a power of `l` in `ℤ_[l]`, and modulo that power the `l`-adic cyclotomic
  -- character of `g` is `a`.
  have hm_ne : (m : ℤ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr (ne_zero_of_dvd_ne_zero (NeZero.ne N) hm)
  have h_pow_dvd : (l : ℤ_[l]) ^ multiplicity l m ∣ (cyclotomicChar Ω l g).val - a :=
    (pow_dvd_cyclotomicChar_sub_iff _).mpr
      (cyclotomicCharMod_eq_of_dvd ((pow_multiplicity_dvd l m).trans hm) h_mod)
  exact (PadicInt.unitCoeff_spec hm_ne).dvd.trans (by simpa [PadicInt.valuation] using h_pow_dvd)

/-- Let `Ω` be algebraically closed of characteristic `0`, let `A` be a `ℤ_l`-module (here not the
valuation subring) and `f : A → B` additive with image killed by `l ^ r` (`h_kill`). Then
`f (χ_l(σ) • x) = χ_{l^r}(σ) • f x`, where `χ_l` is the `l`-adic and `χ_{l^r}` the mod `l ^ r`
cyclotomic character. -/
lemma map_cyclotomicChar_smul {A B : Type*} [AddCommMonoid A] [Module ℤ_[l] A] [AddMonoid B]
    (f : A →+ B) (r : ℕ) (h_kill : ∀ x : A, l ^ r • f x = 0) (x : A) :
    f ((cyclotomicChar Ω l σ).val • x) =
      (cyclotomicCharMod Ω (l ^ r) σ : ZMod (l ^ r)).val • f x := by
  -- Write the value of `cyclotomicChar` as its residue plus a multiple of `l ^ r`, which `f` kills.
  obtain ⟨c, hc⟩ : (l : ℤ_[l]) ^ r ∣
      (cyclotomicChar Ω l σ).val - (cyclotomicCharMod Ω (l ^ r) σ : ZMod (l ^ r)).val :=
    (pow_dvd_cyclotomicChar_sub_iff r).mpr (ZMod.natCast_zmod_val _).symm
  rw [eq_add_of_sub_eq hc, add_smul, mul_smul]
  norm_cast
  simp [h_kill]

variable (l)

/-- Let `Γ` act on the algebraically closed field `Ω` of characteristic `0`, let `σ ∈ Γ` be a
Frobenius for the natural number `q` at the valuation subring `A` of `Ω`, and let the prime `l` be
a unit of `A`. Then the `l`-adic cyclotomic character takes the value `q` at `σ`. -/
lemma IsFrob.cyclotomicChar_eq (h_frob : IsFrob A q σ) (hl : A l = 1) :
    (cyclotomicChar Ω l σ).val = q := by
  exact TauCeti.coe_cyclotomicCharacter_eq_of_valuation_sub_pow_lt_one
    (σ := MulSemiringAction.toRingEquiv Γ Ω σ) hl
    (fun _ hx ↦ h_frob.valuation_sub_pow_lt_one hx)

/-- An element of the inertia group of `A` lies in the kernel of the `l`-adic cyclotomic character
when the prime `l` is a unit of `A`. -/
lemma cyclotomicChar_eq_one_of_mem_inertiaGroup (hσ : σ ∈ inertiaGroup Γ A) (hl : A l = 1) :
    cyclotomicChar Ω l σ = 1 :=
  ext (hσ.cyclotomicChar_eq l hl)

variable {Γ' Ω' : Type*} [Group Γ'] [Field Ω'] [MulSemiringAction Γ' Ω'] [IsAlgClosed Ω']
  [CharZero Ω'] {j : Ω →+* Ω'} {g' : Γ'}

/-- Let `Γ`, `Γ'` act on algebraically closed fields `Ω`, `Ω'` of characteristic `0`, let `g ∈ Γ`,
`g' ∈ Γ'` and let `N` be a non-zero natural number. If the ring homomorphism `j : Ω → Ω'`
intertwines `g` and `g'` (`h_comm`), the characters modulo `N` agree at `g` and `g'`. -/
lemma cyclotomicCharMod_eq_of_equivariant (h_comm : ∀ x : Ω, j (g • x) = g' • j x) :
    cyclotomicCharMod Ω N g = cyclotomicCharMod Ω' N g' := by
  -- A single primitive root determines the character, and its image under `j` is still primitive.
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Ω, IsPrimitiveRoot ζ N := prim
  refine Units.ext ((cyclotomicCharMod_eq_of_isPrimitiveRoot (g := g')
    (hζ.map_of_injective j.injective) ?_).trans (ZMod.natCast_zmod_val _)).symm
  rw [← h_comm, smul_eq_pow_cyclotomicCharMod g hζ.pow_eq_one, map_pow]

/-- Let `Γ`, `Γ'` act on algebraically closed fields `Ω`, `Ω'` of characteristic `0`, and let
`j : Ω → Ω'` be a ring homomorphism with `j (g • x) = g' • j x` for all `x` (`h_comm`). Then the
`l`-adic cyclotomic characters at `g` and `g'` agree, for the prime `l`. -/
lemma cyclotomicChar_eq_of_equivariant (h_comm : ∀ x : Ω, j (g • x) = g' • j x) :
    cyclotomicChar Ω l g = cyclotomicChar Ω' l g' := by
  -- An `l`-adic integer is determined by its residues modulo all `l ^ r`.
  simpa [cyclotomicCharMod_prime_pow_eq, ext_of_toZModPow, ← val_inj] using fun r : ℕ ↦
    cyclotomicCharMod_eq_of_equivariant h_comm (N := l ^ r)

variable [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]

include G in
omit [IsAlgClosed Ω] [CharZero Ω] in
/-- For the Galois group `Γ` of `Ω / K`, with `l` a prime natural number, the `l`-adic cyclotomic
character is continuous. -/
lemma continuous_cyclotomicChar : Continuous (cyclotomicChar (Γ := Γ) Ω l) :=
  -- `(… :)`: elaborated first without the expected type, which `Continuous.comp` would otherwise
  -- try to unify by unfolding `cyclotomicCharacter`.
  ((cyclotomicCharacter.continuous l K Ω).comp
    (continuous_of_equivariant_emb (φ := MulSemiringAction.toAlgAut Γ K Ω) 1 fun _ _ ↦ rfl) :)

open IntermediateField Subgroup MonoidHom IsCyclotomicExtension

/-- For the Galois group `Γ` of `Ω / K`, with `Ω` algebraically closed of characteristic `0` and
`N ≠ 0` a natural number, the kernel of the character modulo `N` is open. -/
instance isOpen_ker_cyclotomicCharMod : Fact (cyclotomicCharMod (Γ := Γ) Ω N).ker.IsOpen := by
  -- the kernel contains the open stabiliser of a primitive `N`-th root of unity `ζ`
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Ω, IsPrimitiveRoot ζ N := prim
  refine ⟨isOpen_mono (fun g (hg : g • ζ = ζ) ↦ ?_) (G.isOpen_stabilizer ζ)⟩
  simpa using cyclotomicCharMod_eq_of_isPrimitiveRoot (g := g) (a := 1) hζ (by simpa)

variable (Ω N)

/-! ### Roots of unity and the cyclotomic field -/

/-- An injective additive map from ℤ/N to Ω^× (written additively) whose image is the set of
elements killed by N. It sends a to ζ^a for a chosen primitive N-th root of unity ζ. Here `Ω` is
algebraically closed of characteristic 0, and `N ≠ 0`. -/
def rootPowHom :
    {f : ZMod N →+ DiscreteUnits Ω //
      Injective f ∧ ∀ y : DiscreteUnits Ω, y ∈ f.range ↔ N • y = 0} :=
  have hζ : IsPrimitiveRoot (IsUnit.unit _) N := (prim (M := Ω)).choose_spec.isUnit_unit out
  ⟨ZMod.lift N ⟨zmultiplesHom (DiscreteUnits Ω) (IsUnit.unit _), hζ.zpow_eq_one⟩,
    Subtype.val_injective.comp hζ.zmodEquivZPowers.injective,
    -- the powers of a primitive root are all the `N`-th roots of unity
    by simpa [intCast_surjective.exists, SetLike.ext_iff] using! hζ.zpowers_eq⟩

/-- The value of `rootPowHom Ω N` at `1` is a primitive `N`-th root of unity. -/
lemma isPrimitiveRoot_rootPowHom_one : IsPrimitiveRoot ((rootPowHom Ω N).val 1).toMul N := by
  obtain ⟨h_inj, -⟩ := (rootPowHom Ω N).property
  exact IsPrimitiveRoot.iff_orderOf.mpr ((addOrderOf_injective _ h_inj 1).trans (by simp))

/-- The subgroup of Gal(ℚ̄/ℚ) = `Gal(New.Ω/ℚ)` fixing all N-th roots of unity, for a natural number
`N ≠ 0`: the absolute Galois group of ℚ(ζ_N). -/
abbrev cycloGalGroup : Subgroup Gal(New.Ω/ℚ) := (cyclotomicCharMod New.Ω N).ker

/-- The cyclotomic field ℚ(ζ_N) inside ℚ̄, defined as the fixed field of `New.cycloGalGroup N`. -/
abbrev cycloField : IntermediateField ℚ New.Ω := fixedFieldOf (cycloGalGroup N)

/-- `New.cycloField N` is the cyclotomic extension of `ℚ` generated by the `N`-th roots of unity. -/
instance : IsCyclotomicExtension {N} ℚ (cycloField N) := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : New.Ω, IsPrimitiveRoot ζ N := prim
  have h_char : cyclotomicCharMod (Γ := Gal(New.Ω/ℚ)) New.Ω N = hζ.autToPow ℚ := by
    ext g
    exact congrArg Units.val (hζ.autToPow_eq_modularCyclotomicCharacter N ℚ g).symm
  -- `cycloGalGroup N` fixes the field generated by the `N`-th roots of unity.
  rw [cycloField, cycloGalGroup, h_char, ← hζ.fixingSubgroup_adjoin_nth_roots_eq_ker_autToPow]
  change IsCyclotomicExtension {N} ℚ
    (IntermediateField.fixedField (adjoin ℚ {b : New.Ω | b ^ N = 1}).fixingSubgroup)
  rw [InfiniteGalois.fixedField_fixingSubgroup]
  exact hζ.isCyclotomicExtension_adjoin_nth_roots

/-- For a natural number `N ≠ 0` and the Galois group of `New.Ω` (ℚ̄, an algebraically closed field
of characteristic `0`) over `ℚ`, the character modulo `N` is surjective. -/
lemma cyclotomicCharMod_surjective :
    Surjective (cyclotomicCharMod (Γ := Gal(New.Ω/ℚ)) New.Ω N) :=
  TauCeti.modularCyclotomicCharacter_surjective_of_irreducible
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity New.Ω N)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))

end New

end
