module

import Mathlib.Algebra.CharP.Quotient
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Invariant.Profinite.ValuationSubring
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import TauCeti.Topology.Algebra.MulAction.Discrete
public import Lib.ClassField.GaloisCohomology.ContinuousCocycles
import Lib.ClassField.Places.DecompositionCyclotomic
import Lib.ClassField.Places.ProfiniteGalois
import Lib.ClassField.Places.ValuationSubrings
import Lib.General.Groups.ProfiniteCharacters
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Local fields: Frobenius, uniformisers, normalised valuation, extensions, unramified characters

A local field is a field `k` whose absolute Galois group `Γ` acts on an algebraic closure `Ω` and
stabilises a valuation subring `A` of `Ω` (`New.IsLocalGalois`). The trace `O = A ∩ k`
(`New.valRingBelow k A`) must be a discrete valuation ring whose residue field has finite order `q`
(`New.residueCard k A`); completeness is not assumed. `A.valuation` is multiplicative (at most 1 on
`A`). For a uniformiser `π` of `k`, the additive valuation `New.ordRat k A : Ωˣ → ℚ` is normalised
so that `π` has order `1`; it is defined on `DiscreteUnits Ω`, which is `Ωˣ` written additively
(`x.toMul` is the unit). `valuationVia k A c` is `A.valuation` of the image of `c : k` in `Ω`.

## Main definitions and results

* `New.IsLocalGalois.frobenius_spec`: for a henselian local field `k`, `Γ` contains an arithmetic
  Frobenius `φ`. The products of a power `φ ^ n` (`n ≥ 0`) with an element of inertia are dense in
  `Γ`, and `A` is integral over `A ∩ k`. The three parts are `New.IsLocalGalois.exists_isFrob`,
  `New.IsLocalGalois.denseRange_frob_pow_mul_inertia` and
  `New.IsLocalGalois.isIntegral_valRingBelow`.
* `New.IsLocalGalois.of_finite`: a finite extension `k'` of `k` is local, and its ramification index
  `e` and residue degree `f` satisfy `e * f = [k' : k]`. Moreover `e = 1` if the group of `k'`
  contains inertia.
* `New.existsUnique_unramified_char`: for a local field `k` and `r ∈ ℚ/ℤ` there is exactly one
  continuous character of its absolute Galois group that is trivial on inertia and sends a given
  Frobenius to `r`. It comes from the action on roots of unity of order dividing `q ^ m - 1`, `m`
  the order of `r`. `New.unramifiedCharOfFrobValue` assigns this character to `r` additively.

Notions from other files:
* `New.IsFrob`: `σ` stabilises the valuation subring `A` and `σ • x ≡ x ^ q` modulo the maximal
  ideal for all `x ∈ A`.
* `New.IsUniformizer`: `π` is a uniformiser of `K` for `A`: an element of `K` lies in the maximal
  ideal of `A` exactly when its valuation is at most that of `π`.
* `New.residueCard k A`: the order of the residue field of A ∩ k (zero if infinite).
* `New.ordRat k A`: the order on Ωˣ normalised on k, chosen so that `n * ordRat k A x = a` exactly
  when `x ^ n` and `π ^ a` have the same valuation, for uniformisers `π` of `k`.
* `New.QZ`: the group ℚ/ℤ; it is given the discrete topology.

## Relation to the literature

Known result: Hilbert ramification theory for infinite Galois extensions, here for local fields.
Places are valuation rings of an algebraic closure acted on by an abstract profinite group, and
local fields are only henselian with finite residue field. Source: J. Neukirch, Algebraic Number
Theory, 1999, I §9, II §§7–9, VI §1; J.-P. Serre, Local Fields, 1979, I §7, IV §2; Stacks Project,
tag 09EE.
-/

@[expose] public section

/-! ## Existence of Frobenius; Frobenius and inertia are topological generators -/

section LocalFrobenius

open IsLocalRing FiniteField Polynomial Ideal.Quotient MulSemiringAction Subgroup

/-- If every element of `Γ` maps the valuation subring `A` of `Ω` to itself, then `A`, as the
subring `New.valRingBelow Ω A` of `Ω`, is stable under `Γ`. -/
private lemma New.isInvariantSubring_valRingBelow_of_forall_mem_decompGroup {Γ Ω : Type*}
    [Group Γ] [Field Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}
    (h_decomp : ∀ g : Γ, g ∈ decompGroup Γ A) :
    IsInvariantSubring Γ (valRingBelow Ω A).toSubring := by
  constructor
  intro g x hx
  simpa [mem_decompGroup_iff.mp (h_decomp g) x] using hx

namespace New.IsLocalGalois

variable {Γ K Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field K] [Field Ω] [Algebra K Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [L : IsLocalGalois Γ K A]
include L

/-- Let `Γ` be the absolute Galois group of a henselian local field `K`, `A` the valuation ring of
the algebraic closure `Ω`, and `q` the order of the residue field of `A ∩ K`.
(a) There is an arithmetic Frobenius: `φ ∈ Γ` with `φ • x ≡ x ^ q` modulo the maximal ideal.
(b) For every such `φ`, the products `φ ^ n * i` (`n ≥ 0`, `i` in inertia) are dense in `Γ`.
(c) Every element of `A` (here `New.valRingBelow Ω A`) is integral over `A ∩ K`
(`New.valRingBelow K A`). -/
lemma frobenius_spec :
    -- (a) an arithmetic Frobenius exists
    (∃ φ : Γ, IsFrob A (residueCard K A) φ) ∧
    -- (b) the products of a power of a Frobenius and an inertia element are dense
    (∀ {φ : Γ}, IsFrob A (residueCard K A) φ →
      DenseRange fun p : ℕ × inertiaGroup Γ A ↦ φ ^ p.1 * (p.2 : Γ)) ∧
    -- (c) the valuation ring of `Ω` is integral over that of `K`
    ∀ x : valRingBelow Ω A, IsIntegral (valRingBelow K A) (x : Ω) := by
  -- The extension valuation ring is centred at its maximal ideal. Apply the valuation-ring
  -- Frobenius theorem there, over the ring of integers of the base.
  have h_proGalois : IsProGalois Γ K Ω := L.toIsProGalois
  let B : ValuationSubring Ω := valRingBelow Ω A
  let : TopologicalSpace Ω := ⊥
  have : DiscreteTopology Ω := ⟨rfl⟩
  have : ContinuousSMul Γ Ω := continuousSMul_iff_stabilizer_isOpen.mpr L.isOpen_stabilizer
  let action_B : MulSemiringAction Γ B.toSubring :=
    (New.isInvariantSubring_valRingBelow_of_forall_mem_decompGroup
      L.mem_decompGroup).toMulSemiringAction
  have : SMulDistribClass Γ B Ω := ⟨fun g b x ↦ smul_mul' g (b : Ω) x⟩
  have : SMulCommClass Γ (valRingBelow K A) B :=
    ⟨fun g x y ↦ Subtype.ext (smul_comm g x (y : Ω))⟩
  have h_inv : Algebra.IsInvariant (valRingBelow K A) B Γ := by
    refine ⟨fun ⟨x, hx⟩ h_fix ↦ ?_⟩
    obtain ⟨y, rfl⟩ : ∃ y : K, algebraMap K Ω y = x :=
      L.isInvariant.isInvariant x fun g ↦ congrArg Subtype.val (h_fix g)
    exact ⟨⟨y, hx⟩, rfl⟩
  have h_int : Algebra.IsIntegral (valRingBelow K A) B :=
    (IsFractionRing.injective B Ω).elim_continuousSMul_discreteTopology (G := Γ)
      (fun _ _ ↦ algebraMap.smul' ..) h_inv.isIntegral_of_profinite
  let Q : Ideal B := maximalIdeal B
  have hcenter : A.IsCenteredAt Q := by
    refine ⟨fun x ↦ (A.valuation_le_one_iff _).mp x.property, fun x ↦ ?_⟩
    rw [A.mem_nonunits_iff]
    exact (Valuation.mem_maximalIdeal_iff Ω (A.valuation.comap (algebraMap Ω Ω))).symm
  have hQ_under : Q.under (valRingBelow K A) = maximalIdeal (valRingBelow K A) :=
    Ideal.ext fun x ↦ by simp [Q]
  have : Finite (valRingBelow K A ⧸ Q.under (valRingBelow K A)) := by
    rw [hQ_under]; exact L.finite_residue
  have hcard : Nat.card (valRingBelow K A ⧸ Q.under (valRingBelow K A)) = residueCard K A := by
    rw [hQ_under]; rfl
  have isFrob_iff {g : Γ} {q : ℕ} :
      IsFrob A q g ↔ ∀ x ∈ A, g • x - x ^ q ∈ A.nonunits := by
    simp only [IsFrob, and_iff_right (L.mem_decompGroup g), A.mem_nonunits_iff,
      A.valuation_le_one_iff]
  refine ⟨?_, fun {φ} hφ g ↦ ?_, fun x ↦ (h_int.isIntegral x).algebraMap⟩
  · obtain ⟨φ, -, hφ⟩ := hcenter.exists_mem_stabilizer_forall_smul_sub_pow_mem_nonunits
      (G := Γ) (R := valRingBelow K A)
    exact ⟨φ, isFrob_iff.mpr (by simpa only [hcard] using hφ)⟩
  · open scoped Pointwise in
    have hmul := hcenter.topologicalClosure_zpowers_mul_inertia_eq_stabilizer
      (R := valRingBelow K A) (by simpa only [hcard] using isFrob_iff.mp hφ)
    open scoped Pointwise in
    obtain ⟨s, hs, i, hi, rfl⟩ :
        g ∈ ((Subgroup.zpowers φ).topologicalClosure : Set Γ) * (Q.inertia Γ : Set Γ) :=
      hmul.symm ▸ L.mem_decompGroup g
    have hi_mem : i ∈ inertiaGroup Γ A :=
      New.mem_inertiaGroup_iff.mpr <| isFrob_iff.mpr <| by
        simpa only [pow_one] using hcenter.mem_inertia_iff.mp hi
    let i' : inertiaGroup Γ A := ⟨i, hi_mem⟩
    simpa using map_mem_closure (continuous_mul_const i) ((closure_range_zpow_eq_pow φ).le hs)
      (Set.forall_mem_range.mpr fun n ↦ Set.mem_range_self (n, i'))

lemma exists_isFrob :
    ∃ φ : Γ, IsFrob A (residueCard K A) φ :=
  L.frobenius_spec.left

/-- For an arithmetic Frobenius `φ`, the products `φ ^ n * i` (`n : ℕ`, `i` in the inertia group
of `A`) are dense in `Γ`. -/
lemma denseRange_frob_pow_mul_inertia {φ : Γ}
    (hφ : IsFrob A (residueCard K A) φ) :
    DenseRange fun p : ℕ × inertiaGroup Γ A ↦ φ ^ p.1 * (p.2 : Γ) := by
  obtain ⟨-, h_dense, -⟩ := L.frobenius_spec
  exact h_dense hφ

/-- Every element of `A` (as `New.valRingBelow Ω A`) is integral over `New.valRingBelow K A`. -/
lemma isIntegral_valRingBelow (x : valRingBelow Ω A) :
    IsIntegral (valRingBelow K A) (x : Ω) := by
  obtain ⟨-, -, h_int⟩ := L.frobenius_spec
  exact h_int x

end New.IsLocalGalois

end LocalFrobenius

namespace New

/-!
## Uniformisers and the normalised additive valuation

The idea: the product of the conjugates of x ∈ Ω lies in k and has the valuation of a power of x
(`New.Cohomology.exists_val_eq_pow_index`), so the order of x is a rational number.
-/

section LocalValuation

open IsDiscreteValuationRing Subgroup MulAction Ideal Cohomology Finset Valuation

variable {Γ k Ω : Type*} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω}

/-- A uniformiser `π` of `k` lies in the maximal ideal of `A`: its valuation is below `1`. -/
lemma IsUniformizer.valuationVia_lt_one {π : k} (h : IsUniformizer A π) : valuationVia k A π < 1 :=
  (h π).mpr le_rfl

/-- Two uniformisers of `k` for the same valuation subring `A` have equal valuation. -/
lemma IsUniformizer.valuationVia_eq {π π' : k} (hπ : IsUniformizer A π)
    (hπ' : IsUniformizer A π') : valuationVia k A π = valuationVia k A π' :=
  ((hπ' π).mp hπ.valuationVia_lt_one).antisymm ((hπ π').mp hπ'.valuationVia_lt_one)

lemma dvd_iff_valuationVia_le {x y : valRingBelow k A} :
    x ∣ y ↔ valuationVia k A y ≤ valuationVia k A x :=
  (integer.isIntegers _).dvd_iff_le

/-- Two elements of the valuation subring `A ∩ k` are associated exactly when their valuations
at `A` are equal. -/
lemma associated_iff_valuationVia_eq {x y : valRingBelow k A} :
    Associated x y ↔ valuationVia k A x = valuationVia k A y := by
  simp only [← dvd_dvd_iff_associated, ← ge_antisymm_iff, dvd_iff_valuationVia_le]

/-- If A ∩ k is a discrete valuation ring, then π ∈ k is a uniformiser for A if and only if π
lies in A ∩ k and is irreducible there. -/
lemma isUniformizer_iff_irreducible [IsDiscreteValuationRing (valRingBelow k A)] {π : k} :
    IsUniformizer A π ↔ ∃ h : π ∈ valRingBelow k A, Irreducible (⟨π, h⟩ : valRingBelow k A) := by
  -- Unfold both sides to inequalities of the valuation `v` of `A` read on `k`: the maximal ideal of
  -- `A ∩ k` is `(π)` when `v a < 1 ↔ v a ≤ v π` for all `a` with `v a ≤ 1`.
  -- `↓`: the plain `mem_maximalIdeal_iff` is too late, simp first turns membership into `¬IsUnit`
  simp only [irreducible_iff_uniformizer, Ideal.ext_iff, ↓mem_maximalIdeal_iff, mem_span_singleton,
    dvd_iff_valuationVia_le, ← comap_apply, IsUniformizer, Subtype.forall, mem_valuationSubring_iff,
    exists_prop]
  set v : Valuation k A.ValueGroup := A.valuation.comap (algebraMap k Ω)
  change (∀ x : k, v x < 1 ↔ v x ≤ v π) ↔ v π ≤ 1 ∧ ∀ a : k, v a ≤ 1 → (v a < 1 ↔ v a ≤ v π)
  refine ⟨fun h_unif ↦ ⟨((h_unif π).mpr le_rfl).le, fun a _ ↦ h_unif a⟩,
    fun ⟨hπ_le, h_unif⟩ x ↦ ?_⟩
  -- for `v x > 1 ≥ v π` both sides are false
  exact if hx : v x ≤ 1 then h_unif x hx
    else iff_of_false (fun h_lt ↦ hx h_lt.le) (fun h_le ↦ hx (h_le.trans hπ_le))

/-- If all of Γ = Gal(Ω / k) maps the valuation subring A to itself, then for x ∈ Ω the power
x ^ m, with m the number of conjugates of x (the index of its stabiliser), has the valuation of an
element of k. -/
lemma Cohomology.exists_val_eq_pow_index [h_galois : IsProGalois Γ k Ω]
    (h_decomp : ∀ g : Γ, g ∈ decompGroup Γ A) (x : Ω) :
    ∃ c : k, valuationVia k A c = A.valuation x ^ (stabilizer Γ x).index := by
  -- The product of the finitely many conjugates of `x` is fixed by `Γ`, so it comes from `k`.
  let fintype_orbit : Fintype (orbit Γ x) := (isLocallyConstant_smul x).range_finite.fintype
  have h_fixed (g : Γ) : g • ∏ y : orbit Γ x, (y : Ω) = ∏ y : orbit Γ x, (y : Ω) :=
    smul_prod'.trans (Equiv.prod_comp (toPerm g) fun y : orbit Γ x ↦ (y : Ω))
  obtain ⟨c, hc⟩ : ∃ c : k, algebraMap k Ω c = ∏ y : orbit Γ x, (y : Ω) :=
    h_galois.isInvariant.isInvariant _ h_fixed
  -- All of `Γ` is the decomposition group, so every conjugate has the valuation of `x`.
  have h_val : ∀ y : orbit Γ x, A y = A x := by
    rintro ⟨_, g, rfl⟩
    exact decompGroup.val_smul (h_decomp g) x
  refine ⟨c, ?_⟩
  calc valuationVia k A c = ∏ y : orbit Γ x, A y := by simp [valuationVia, hc]
    _ = A x ^ (stabilizer Γ x).index := by simp [h_val, index_stabilizer]

namespace IsUniformizer

variable (L : IsLocalGalois Γ k A) {π : kˣ} (h : IsUniformizer A π.val)
include L h

/-- If π is a uniformiser of k for A and x in the valuation ring 𝒪 of k has the valuation of
π^a, then #(𝒪/x) = q^a, with q the order of the residue field. -/
lemma card_quotient_span_eq_pow {x : valRingBelow k A} (a : ℕ)
    (hx : valuationVia k A x = valuationVia k A π ^ a) :
    Nat.card (valRingBelow k A ⧸ span {x}) = residueCard k A ^ a := by
  -- `x` generates the `a`-th power of the maximal ideal, which `π` generates.
  have h_dvr : IsDiscreteValuationRing (valRingBelow k A) := L.isDiscreteValuationRing
  obtain ⟨_, hπ_irr⟩ := isUniformizer_iff_irreducible.mp h
  have h_span : span {x} = IsLocalRing.maximalIdeal (valRingBelow k A) ^ a := by
    -- `x` and `π ^ a` are associated because they have the same valuation.
    rw [hπ_irr.maximalIdeal_eq, span_singleton_pow, span_singleton_eq_span_singleton,
      associated_iff_valuationVia_eq]
    simp [hx, valuationVia]
  rw [h_span]
  exact TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow a

/-- A non-zero element of the local field k has the valuation of an integral power of the
uniformiser π. -/
lemma exists_valuationVia_eq_zpow (x : k) (hx : x ≠ 0) :
    ∃ a : ℤ, valuationVia k A x = valuationVia k A π ^ a := by
  -- In the discrete valuation ring, `x = u • π ^ a` with a unit `u`, of valuation `1`.
  have h_dvr : IsDiscreteValuationRing (valRingBelow k A) := L.isDiscreteValuationRing
  obtain ⟨_, hπ_irr⟩ := isUniformizer_iff_irreducible.mp h
  obtain ⟨a, u, rfl⟩ := exists_units_eq_smul_zpow_of_irreducible hπ_irr hx
  have hu : valuationVia k A (u : valRingBelow k A) = 1 :=
    (valuationSubring.isIntegers _).valuation_unit u
  exact ⟨a, by simp [Units.smul_def, Algebra.smul_def, valuationVia, hu]⟩

omit L h in
/-- Given a multiplicative map `v : G → Γ₀` from an additive commutative monoid into a linearly
ordered commutative group with zero and a base `0 < t ≠ 1` such that every `v x` has a positive
power equal to an integer power of `t`, there is an additive homomorphism `f : G →+ ℚ` satisfying
`v x ^ n = t ^ a ↔ n * f x = a` for all `x : G`, `n : ℕ`, and `a : ℤ`. -/
private lemma exists_addMonoidHom_of_pow_eq_zpow {G Γ₀ : Type*} [AddCommMonoid G]
    [LinearOrderedCommGroupWithZero Γ₀]
    (v : G → Γ₀) (hv_mul : ∀ x y : G, v (x + y) = v x * v y)
    {t : Γ₀} (ht_pos : 0 < t) (ht_ne : t ≠ 1)
    (h_pow : ∀ x : G, ∃ (m : ℕ) (b : ℤ), m ≠ 0 ∧ v x ^ m = t ^ b) :
    ∃ f : G →+ ℚ, ∀ (x : G) (n : ℕ) (a : ℤ), v x ^ n = t ^ a ↔ n * f x = a := by
  choose m b hm hb using h_pow
  have hm_ne (x : G) : (m x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hm x)
  -- In both steps clear denominators and use that `a ↦ t ^ a` is injective, as `0 < t ≠ 1`.
  have h_inj : Function.Injective fun a : ℤ ↦ t ^ a := zpow_right_injective₀ ht_pos ht_ne
  have h_add (x y : G) : (b (x + y) / m (x + y) : ℚ) = b x / m x + b y / m y := by
    suffices h_int : b (x + y) * m x * m y = m (x + y) * (m y * b x + m x * b y) by
      have h_int_ℚ : (b (x + y) : ℚ) * m x * m y = m (x + y) * (m y * b x + m x * b y) := by
        exact_mod_cast h_int
      field_simp [hm_ne]
      linear_combination h_int_ℚ
    -- both sides give `v (x + y) ^ (m (x + y) * m x * m y)`
    apply h_inj
    change t ^ (b (x + y) * m x * m y) = t ^ (m (x + y) * (m y * b x + m x * b y) : ℤ)
    simp [zpow_add₀ ht_pos.ne', zpow_mul, ← hb, hv_mul, mul_comm, pow_right_comm, ← mul_pow]
  let f : G →+ ℚ := .mk' (fun x ↦ b x / m x) h_add
  refine ⟨f, fun x n a ↦ ?_⟩
  have h_iff_ℚ : (n : ℚ) * f x = a ↔ n * b x = m x * a := by
    rw [show f x = b x / m x from rfl, ← mul_div_assoc, div_eq_iff (hm_ne x), mul_comm (a : ℚ)]
    exact_mod_cast Iff.rfl
  rw [h_iff_ℚ, ← h_inj.eq_iff, ← pow_left_inj₀ zero_le zero_le (hm x), pow_right_comm, hb x]
  -- both sides now compare powers of `t`
  simp [zpow_mul, mul_comm]

/-- Let `Γ` be the Galois group of `Ω / k`, where `Ω` is algebraically closed of characteristic 0,
`Γ` stabilises the valuation subring `A`, and `A ∩ k` is a discrete valuation ring with finite
residue field (`IsLocalGalois`). If `k` has a uniformiser `π`, then there is an additive map `f`
from `Ωˣ` (written additively as `DiscreteUnits Ω`) to `ℚ` with the following property, which
defines `New.ordRat`: for every uniformiser `p` of `k`, every `x`, every `n : ℕ` and every `a : ℤ`,
the `A`-valuation of `x` raised to the power `n` equals `valuationVia k A p ^ a` exactly when
`n * f x = a`. -/
lemma exists_addMonoidHom_valuation_pow_eq_iff :
    ∃ f : DiscreteUnits Ω →+ ℚ, ∀ p : kˣ, IsUniformizer A p.val →
      ∀ (x : DiscreteUnits Ω) (n : ℕ) (a : ℤ),
        A.valuation x.toMul ^ n = valuationVia k A p ^ a ↔ n * f x = a := by
  -- The product of the `m x` conjugates of `x` has the valuation of `x ^ m x`, and that of some
  -- `π ^ b`; `exists_addMonoidHom_of_pow_eq_zpow` then builds `f x = b / m x`.
  have h_pow (x : DiscreteUnits Ω) :
      ∃ (m : ℕ) (b : ℤ), m ≠ 0 ∧ A.valuation x.toMul ^ m = valuationVia k A π ^ b := by
    let m : ℕ := (stabilizer Γ (x.toMul : Ω)).index
    have hm : m ≠ 0 :=
      index_ne_zero_iff_finite.mpr (quotient_finite_of_isOpen _ (L.isOpen_stabilizer _))
    obtain ⟨c, hc⟩ := exists_val_eq_pow_index L.mem_decompGroup (x.toMul : Ω)
    have hc_ne : c ≠ 0 := by
      rintro rfl
      simpa [valuationVia] using hc.ge
    obtain ⟨b, hb⟩ := h.exists_valuationVia_eq_zpow L c hc_ne
    exact ⟨m, b, hm, hc.symm.trans hb⟩
  obtain ⟨f, hf⟩ := exists_addMonoidHom_of_pow_eq_zpow
    (fun x : DiscreteUnits Ω ↦ A.valuation x.toMul) (fun x y ↦ by simp)
    (by simp [pos_iff]) h.valuationVia_lt_one.ne h_pow
  -- Any two uniformisers have the same valuation, so `f` has the property for every uniformiser.
  exact ⟨f, fun p hp ↦ by simpa only [← h.valuationVia_eq hp] using hf⟩

/-- Let k be a henselian local field with uniformiser π. For x ∈ Ω^×, n ∈ ℕ and a ∈ ℤ, x^n and π^a
have equal A-valuation if and only if n·ord(x) = a, where ord is the order normalised on k. -/
lemma valuation_pow_eq_zpow_iff_mul_ordRat_eq {x : DiscreteUnits Ω} (n : ℕ) (a : ℤ) :
    A.valuation x.toMul ^ n = valuationVia k A π ^ a ↔ n * ordRat k A x = a :=
  valuation_pow_eq_iff_mul_ordRat_eq_of_exists k A (h.exists_addMonoidHom_valuation_pow_eq_iff L) π
    h x n a

/-- Let `k` be a henselian local field with uniformiser `π`. For `x ∈ Ωˣ` and `d ∈ ℤ`, `x` and
`π ^ d` have equal `A`-valuation if and only if `ordRat k A x = d`. -/
lemma valuation_eq_zpow_iff_ordRat_eq {x : DiscreteUnits Ω} (d : ℤ) :
    A.valuation x.toMul = valuationVia k A π ^ d ↔ ordRat k A x = d := by
  simpa only [pow_one, Nat.cast_one, one_mul] using
    h.valuation_pow_eq_zpow_iff_mul_ordRat_eq L (x := x) 1 d

/-- A uniformiser `π` of `k` has order `1` for the order `New.ordRat k A` normalised on `k`. -/
lemma ordRat_eq_one :
    ordRat k A (DiscreteUnits.ofBase Γ Ω (Additive.ofMul π)) = 1 := by
  -- `ofBase` sends `π` to its image in `Ω`
  have h_val : A ((DiscreteUnits.ofBase Γ Ω (Additive.ofMul π) : DiscreteUnits Ω).toMul : Ω) =
      valuationVia k A π := rfl
  exact (h.valuation_eq_zpow_iff_ordRat_eq L 1).mp (by simpa using h_val)

end IsUniformizer

/-- Existence of a uniformizer `π : kˣ` (`IsUniformizer A π.val`) for `IsLocalGalois`. -/
lemma IsLocalGalois.exists_isUniformizer (L : IsLocalGalois Γ k A) :
    ∃ π : kˣ, IsUniformizer A π.val := by
  have h_dvr : IsDiscreteValuationRing (valRingBelow k A) := L.isDiscreteValuationRing
  obtain ⟨π, hπ⟩ := h_dvr.exists_irreducible
  exact ⟨.mk0 (π : k) (by simpa using hπ.ne_zero),
    isUniformizer_iff_irreducible.mpr ⟨π.property, hπ⟩⟩

lemma IsLocalGalois.ordRat_eq_zero (L : IsLocalGalois Γ k A) {x : DiscreteUnits Ω} :
    ordRat k A x = 0 ↔ A x.toMul = 1 := by
  simpa using (L.exists_isUniformizer.choose_spec.valuation_eq_zpow_iff_ordRat_eq L 0).symm

end LocalValuation

/-! ## Finite extensions, ramification index and residue degree -/

section LocalExtension

open Nat IsLocalRing Module Algebra.TensorProduct Ideal Subtype Rat IsIntegralClosure ResidueField

universe w

variable {Γ k : Type*} {Ω : Type w} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω]
  [Algebra k Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [G : IsLocalGalois Γ k A]

/-- The order `q = residueCard k A` of the residue field of `O = A ∩ k` lies in the maximal ideal
of `A`: its valuation `A q` is less than `1`. -/
lemma valuation_residueCard_lt_one : A (residueCard k A) < 1 := by
  -- The order of the residue field is the index of the maximal ideal, and kills `1` modulo it.
  have h_mem : (residueCard k A : valRingBelow k A) ∈ maximalIdeal (valRingBelow k A) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact Ideal.Quotient.index_eq_zero _
  simpa using (Valuation.mem_maximalIdeal_iff k (A.valuation.comap (algebraMap k Ω))).mp h_mem

variable (k A) in
/-- For fields `k` and `k'` inside `Ω`, at the valuation subring `A`: the number `e` is the
ramification index and `f` the residue degree of `k'` over `k`, and their product is `n`. -/
structure IsRamificationData (k' : Type*) [Field k'] [Algebra k' Ω] (n e f : ℕ) : Prop where
  /-- The product of `e` and `f` is `n`. -/
  mul_eq : e * f = n
  /-- The orders of the residue fields satisfy `q' = q ^ f`. -/
  residueCard_eq : residueCard k' A = residueCard k A ^ f
  /-- The normalised additive valuations satisfy `ord' = e • ord`. -/
  ordRat_eq : ordRat k' A = e • ordRat k A

variable (k A) in
/-- The field `k'` inside `Ω` is local with group `V ≤ Γ`, and its ramification index, residue
degree and valuation ring are those of an extension of `k` of degree `V.index`. -/
structure IsLocalExtension (V : Subgroup Γ) (k' : Type*) [Field k'] [Algebra k' Ω] : Prop where
  /-- The field `k'` is local with group `V`. -/
  isLocalGalois : IsLocalGalois V k' A
  /-- There are `e` and `f` with `e * f = V.index`, and `e = 1` if `V` contains inertia. -/
  exists_isRamificationData :
    ∃ e f : ℕ, IsRamificationData k A k' V.index e f ∧ (inertiaGroup Γ A ≤ V → e = 1)
  /-- For the valuation rings, `#(O' / n) = #(O / n) ^ V.index`; an infinite order is `0`. -/
  card_quotient (n : ℕ) :
    Nat.card (valRingBelow k' A ⧸ span {(n : valRingBelow k' A)}) =
      Nat.card (valRingBelow k A ⧸ span {(n : valRingBelow k A)}) ^ V.index

/-- Let `k` be local (the instance `G`) and `k'` local with group `V`, over `k` inside `Ω`, with
uniformisers `π` of `k` and `π'` of `k'`. If `π` has the valuation of `π' ^ e`, then the orders
normalised on `k'` and on `k` satisfy `ordRat k' A = e • ordRat k A`. -/
private lemma ordRat_eq_nsmul_ordRat_of_valuationVia_eq_zpow {V : Subgroup Γ} {k' : Type*}
    [Field k'] [Algebra k' Ω] [Algebra k k'] [IsScalarTower k k' Ω] (L : IsLocalGalois V k' A)
    {π : kˣ} (hπ : IsUniformizer A π.val) {π' : k'ˣ} (hπ' : IsUniformizer A π'.val) {e : ℕ}
    (hπ_val : valuationVia k' A (algebraMap k k' π) = valuationVia k' A π'.val ^ (e : ℤ)) :
    ordRat k' A = e • ordRat k A := by
  refine AddMonoidHom.ext fun x ↦ ?_
  -- `n * ord x = a` means that `x ^ n` has the valuation of the `a`-th power of a uniformiser.
  -- With `ordRat k A x = a / d`, `x ^ d` has the valuation of `π ^ a`, that is of `π' ^ (e * a)`,
  -- so `d * ordRat k' A x = e * a`.
  set r : ℚ := ordRat k A x
  have h_π : valuationVia k A π.val = valuationVia k' A π'.val ^ (e : ℤ) := by
    simpa [valuationVia, IsScalarTower.algebraMap_apply k k' Ω] using hπ_val
  have h_k' : A.valuation x.toMul ^ r.den = valuationVia k' A π'.val ^ ((e : ℤ) * r.num) := by
    rw [zpow_mul, ← h_π]
    exact (hπ.valuation_pow_eq_zpow_iff_mul_ordRat_eq G r.den r.num).mpr (den_mul_eq_num r)
  have h_mul : (r.den : ℚ) * ordRat k' A x = ((e : ℤ) * r.num : ℤ) :=
    (hπ'.valuation_pow_eq_zpow_iff_mul_ordRat_eq L r.den _).mp h_k'
  change ordRat k' A x = e • r
  refine mul_left_cancel₀ (a := (r.den : ℚ)) (by positivity) ?_
  rw [h_mul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ← den_mul_eq_num r]
  ring

/-- If an open subgroup `V` of `Γ` contains inertia and the power `σ ^ f` (`f ≠ 0`) of an
arithmetic Frobenius `σ`, then `V` has index at most `f`. -/
private lemma index_le_of_isFrob_pow_mem {V : OpenSubgroup Γ} {σ : Γ}
    (hσ : IsFrob A (residueCard k A) σ) {f : ℕ} [NeZero f]
    (h_ine : inertiaGroup Γ A ≤ (V : Subgroup Γ)) (h_pow : σ ^ f ∈ (V : Subgroup Γ)) :
    V.index ≤ f := by
  -- The elements `σ ^ m * g` with `g` in inertia are dense, and lie in the coset of `σ ^ (m % f)`.
  have h_cover (γ : Γ) :
      (γ : Γ ⧸ (V : Subgroup Γ)) ∈
        Set.range fun i : Fin f ↦ ((σ ^ i.val : Γ) : Γ ⧸ (V : Subgroup Γ)) := by
    refine isClosed_property (G.denseRange_frob_pow_mul_inertia hσ)
      ((Set.finite_range _).isClosed.preimage (by fun_prop))
      (fun ⟨m, g⟩ ↦ ⟨.ofNat f m, ?_⟩) γ
    -- `σ ^ (m % f)` and `σ ^ m * g` lie in the same coset, as `σ ^ f ∈ V` and `g ∈ V`.
    have h_coset : ((σ ^ (m % f) : Γ) : Γ ⧸ (V : Subgroup Γ)) =
        ((σ ^ m * (g : Γ) : Γ) : Γ ⧸ (V : Subgroup Γ)) := by
      simp [mod_def, h_ine g.property, h_pow, pow_sub, mul_div_le, pow_mul, pow_mem]
    simpa using h_coset
  simpa [Subgroup.index] using card_le_card_of_surjective
    (fun i : Fin f ↦ ((σ ^ i.val : Γ) : Γ ⧸ (V : Subgroup Γ))) (Quotient.ind h_cover)

/-- For a finite extension `k'` of a local field `k` inside `Ω` and a subgroup `V` of `Γ`, the
valuation subring `P = valRingBelow k' A` is integral and Noetherian over `O = valRingBelow k A`,
giving `IsLocalGalois V k' A`, and every principal quotient `P / (x)` has cardinality
`#(O / (x)) ^ [k' : k]`. -/
private lemma isLocalGalois_and_card_quotient_span {V : Subgroup Γ} (k' : Type*) [Field k']
    [Algebra k' Ω] [IsProGalois V k' Ω] [Algebra k k'] [IsScalarTower k k' Ω]
    [FiniteDimensional k k'] :
    IsLocalGalois V k' A ∧ IsNoetherian (valRingBelow k A) (valRingBelow k' A) ∧
      ∀ x : valRingBelow k A,
        Nat.card (valRingBelow k' A ⧸ span {algebraMap (valRingBelow k A) (valRingBelow k' A) x}) =
          Nat.card (valRingBelow k A ⧸ span {x}) ^ finrank k k' := by
  have h_dvr : IsDiscreteValuationRing (valRingBelow k A) := G.isDiscreteValuationRing
  have h_fin : Finite (ResidueField (valRingBelow k A)) := G.finite_residue
  let O : ValuationSubring k := valRingBelow k A
  let P : ValuationSubring k' := valRingBelow k' A
  have charZero_k : CharZero k := (algebraMap k Ω).charZero
  -- each `x : P` is integral over `O` in `Ω`, hence in `k'`, hence in `P`
  have isIntegral_OP : Algebra.IsIntegral O P :=
    ⟨fun x ↦ (G.isIntegral_valRingBelow ⟨algebraMap k' Ω x, x.property⟩).tower_bot_of_field
      |>.tower_bot val_injective⟩
  have isNoetherian_OP : IsNoetherian O P := isNoetherian O k k' P
  have isNoetherianRing_P : IsNoetherianRing P := isNoetherianRing O k k' P
  have faithfulSMul_OP : FaithfulSMul O P := .tower_bot O P k'
  -- `P` is a noetherian valuation ring, not a field, with residue field finite over that of `O`.
  have L : IsLocalGalois V k' A :=
    { mem_decompGroup := fun g ↦ G.mem_decompGroup g
      isDiscreteValuationRing :=
        { not_a_field' := ne_bot_of_liesOver_of_ne_bot h_dvr.not_a_field' _ }
      finite_residue := finite_of_finite h_fin }
  refine ⟨L, isNoetherian_OP, fun x ↦ ?_⟩
  -- `P / x = (O / x) ⊗ P` is free of rank `[k' : k]` over `O / x`.
  have h_equiv : Nat.card (P ⧸ (span {x}).map (algebraMap O P)) =
      Nat.card (Fin (finrank O P) → O ⧸ span {x}) :=
    card_congr ((quotIdealMapEquivQuotTensor P (span {x})).toEquiv.trans
      (basis (O ⧸ span {x}) (finBasis O P)).equivFun.toEquiv)
  simpa [map_span, card_fun, IsFractionRing.finrank_eq O k P k'] using h_equiv

/-- A finite extension of a local field is local. Here `Γ` is the Galois group of an algebraically
closed field `Ω` of characteristic 0 over `k`, stabilising the valuation subring `A`, with `A ∩ k` a
discrete valuation ring with finite residue field. Given an open subgroup `V` of `Γ` and a finite
extension `k'` of `k` inside `Ω` with Galois group `V`, the claim is that `k'` is local in the same
sense with group `V` and ring `A`, and that its ramification index, residue degree and valuation
ring are those of an extension of `k` of degree `V.index`. -/
lemma IsLocalGalois.isLocalExtension (V : OpenSubgroup Γ) (k' : Type*) [Field k'] [Algebra k' Ω]
    [IsProGalois (V : Subgroup Γ) k' Ω] [Algebra k k'] [IsScalarTower k k' Ω]
    [FiniteDimensional k k'] :
    IsLocalExtension k A (V : Subgroup Γ) k' := by
  -- The valuation ring `P` of `k'` is the integral closure of the ring `O` of `k`, hence free of
  -- rank `[k' : k]` over `O`. Counting `O / π` and `P / π` gives `e * f = [k' : k]`; if `V`
  -- contains inertia, then `Γ / V` has at most `f` elements, since the powers of a Frobenius `σ`
  -- meet every coset and `σ ^ f ∈ V`.
  have h_fin : Finite (ResidueField (valRingBelow k A)) := G.finite_residue
  obtain ⟨π, hπ⟩ : ∃ π : kˣ, IsUniformizer A π.val := G.exists_isUniformizer
  obtain ⟨σ, hσ⟩ : ∃ σ : Γ, IsFrob A (residueCard k A) σ := G.exists_isFrob
  have h_index : V.index = finrank k k' :=
    (eq_fixingSubgroup_of_isProGalois (V := (V : Subgroup Γ))).right
  let O : ValuationSubring k := valRingBelow k A
  let P : ValuationSubring k' := valRingBelow k' A
  obtain ⟨L, _, h_card⟩ := isLocalGalois_and_card_quotient_span (V := (V : Subgroup Γ)) k'
  rw [← h_index] at h_card
  obtain ⟨π', hπ'⟩ := L.exists_isUniformizer
  -- The ramification index `e`: `π` has the valuation of `π' ^ e`, and `e ≥ 0` as `π` is integral.
  obtain ⟨e, he⟩ : ∃ e : ℤ, valuationVia k' A (algebraMap k k' π) = valuationVia k' A π' ^ e :=
    hπ'.exists_valuationVia_eq_zpow L _ (by simp)
  -- `v(π') ^ e = v(π) ≤ 1` and `v(π') < 1`.
  have he_nonneg : 0 ≤ e := by
    simpa [pos_iff_ne_zero, hπ'.valuationVia_lt_one, valuationVia, he,
      IsScalarTower.algebraMap_apply k k' Ω]
      using hπ.valuationVia_lt_one.le
  lift e to ℕ using he_nonneg
  let f : ℕ := finrank (ResidueField O) (ResidueField P)
  have hq : residueCard k' A = residueCard k A ^ f := natCard_eq_pow_finrank
  -- Put `q = residueCard k A`. By `IsUniformizer.card_quotient_span_eq_pow`, `O / π` has `q`
  -- elements and `P / π` has `(q ^ f) ^ e`; by `h_card` the latter has `q ^ V.index`.
  have h_ef : e * f = V.index := by
    let π₀ : O := ⟨π, hπ.valuationVia_lt_one.le⟩
    have h_count : residueCard k' A ^ e = Nat.card (O ⧸ span {π₀}) ^ V.index := by
      rw [← h_card π₀, hπ'.card_quotient_span_eq_pow L e he]
    refine Nat.pow_right_injective h_fin.one_lt_card ?_
    simpa [O, π₀, pow_mul', hq, hπ.card_quotient_span_eq_pow G 1] using h_count
  refine ⟨L, ⟨e, f, ⟨h_ef, hq, ordRat_eq_nsmul_ordRat_of_valuationVia_eq_zpow L hπ hπ' he⟩,
    fun (h_ine : inertiaGroup Γ A ≤ (V : Subgroup Γ)) ↦ ?_⟩, fun n ↦ mod_cast h_card n⟩
  -- `σ ^ f` and a Frobenius `τ ∈ V` of `k'` differ by an element of inertia.
  obtain ⟨τ, hτ⟩ : ∃ τ : (V : Subgroup Γ), IsFrob A (residueCard k' A) τ := L.exists_isFrob
  have h_pow : σ ^ f ∈ (V : Subgroup Γ) := by
    have h_frob : IsFrob A (residueCard k' A) (σ ^ f) := by simpa only [hq] using hσ.pow f
    simpa [mul_mem_cancel_right τ.property] using h_ine (h_frob.inv_mul_mem_inertiaGroup hτ)
  have h_pos : 0 < V.index := h_index.trans_gt finrank_pos
  have neZero_f : NeZero f := ⟨by lia⟩
  have h_le : V.index ≤ f := index_le_of_isFrob_pow_mem hσ h_ine h_pow
  -- `0 < e * f = V.index ≤ f` forces `e = 1`.
  nlinarith

/-- A finite extension of a local field is local: `New.IsLocalGalois.isLocalExtension`, with `k'` by
default the fixed field in `Ω` of the open subgroup `V` of `Γ`. -/
lemma IsLocalGalois.of_finite (V : OpenSubgroup Γ)
    (k' : Type w := fixedFieldOf (V : Subgroup Γ)) [Field k'] [Algebra k' Ω]
    [IsProGalois (V : Subgroup Γ) k' Ω] [Algebra k k'] [IsScalarTower k k' Ω]
    [FiniteDimensional k k'] :
    IsLocalExtension k A (V : Subgroup Γ) k' :=
  G.isLocalExtension V k'

/-- The fixed field of an open subgroup `V` of `Γ` is local, a finite extension of `k`
(`New.IsLocalExtension`). -/
lemma IsLocalGalois.isLocalExtension_fixedFieldOf (V : OpenSubgroup Γ) :
    IsLocalExtension k A (V : Subgroup Γ) (fixedFieldOf (V : Subgroup Γ)) :=
  G.isLocalExtension V (fixedFieldOf (V : Subgroup Γ))

/-- Over a local field `k`, an element of `Ωˣ` fixed by the inertia group has integral order,
for the order normalised on `k`. -/
lemma IsLocalGalois.exists_ordRat_eq_intCast {x : DiscreteUnits Ω}
    (h_fixed : ∀ g ∈ inertiaGroup Γ A, unitsRep g x = x) :
    ∃ n : ℤ, ordRat k A x = n := by
  -- The field fixed by the stabiliser `V` of `x` contains `x` and is unramified over `k`, so its
  -- normalised order agrees with that of `k`.
  let V : OpenSubgroup Γ := ⟨MulAction.stabilizer Γ (x.toMul : Ω), G.isOpen_stabilizer _⟩
  have h_ext := G.isLocalExtension_fixedFieldOf V
  obtain ⟨e, f, h_data, h_unram⟩ := h_ext.exists_isRamificationData
  obtain rfl := h_unram fun g hg ↦ congrArg (fun y : DiscreteUnits Ω ↦ y.toMul.val) (h_fixed g hg)
  obtain ⟨π, hπ⟩ := h_ext.isLocalGalois.exists_isUniformizer
  -- In that field `x` has the valuation of an integral power `π ^ n`.
  obtain ⟨n, hn⟩ := hπ.exists_valuationVia_eq_zpow h_ext.isLocalGalois
    ⟨x.toMul, fun g ↦ g.property⟩ (fun h ↦ x.toMul.ne_zero (congrArg Subtype.val h))
  have h_eq := (hπ.valuation_eq_zpow_iff_ordRat_eq h_ext.isLocalGalois (x := x) n).mp hn
  exact ⟨n, by simpa [h_data.ordRat_eq] using h_eq⟩

end LocalExtension

/-!
## Unramified characters with a given value at Frobenius
-/

section UnramifiedCharacters

variable {Γ Ω k : Type*} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
  [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [L : IsLocalGalois Γ k A]

/-- Continuous characters into `ℚ/ℤ` that agree on arithmetic Frobenius and inertia agree on
the whole local Galois group. -/
private lemma qzChar_eq_of_agree_on_frobenius_and_inertia {φ : Γ}
    (hφ : IsFrob A (residueCard k A) φ) {a b : QZChar Γ}
    (h_frob : a.val φ = b.val φ)
    (h_inertia : ∀ g ∈ inertiaGroup Γ A, a.val g = b.val g) : a = b := by
  -- Powers of Frobenius times inertia elements form a dense set.
  refine Subtype.ext ((L.denseRange_frob_pow_mul_inertia hφ).equalizer
    (QZChar.continuous_val a) (QZChar.continuous_val b) ?_)
  ext ⟨n, g⟩
  apply Multiplicative.ofAdd.injective
  change QZChar.toHom a (φ ^ n * (g : Γ)) = QZChar.toHom b (φ ^ n * (g : Γ))
  simp only [map_mul, map_pow, QZChar.toHom_apply, h_frob, h_inertia _ g.property]

/-- Let `Γ` be the absolute Galois group of a local field `k` and `φ` an arithmetic Frobenius
(`New.IsFrob` for `q = residueCard k A`). For every `r` in `QZ = ℚ/ℤ` there is exactly one
continuous character `χ : Γ → ℚ/ℤ` (an element of `New.QZChar Γ`, applied as `χ.val`) that is
trivial on inertia and has `χ φ = r`. -/
lemma existsUnique_unramified_char {φ : Γ} (hφ : IsFrob A (residueCard k A) φ) (r : QZ) :
    ∃! χ : QZChar Γ, (∀ g ∈ inertiaGroup Γ A, χ.val g = 0) ∧ χ.val φ = r := by
  -- Let `m` be the order of `r` and `N = q ^ m - 1`. The action on the `N`-th roots of unity is
  -- unramified, and a character of `(ℤ/N)ˣ` takes the image of `φ` to `r`.
  have h_fin : Finite (IsLocalRing.ResidueField (valRingBelow k A)) := L.finite_residue
  have hq : 1 < residueCard k A := Finite.one_lt_card
  have hN_pos : 0 < residueCard k A ^ addOrderOf r - 1 := by simp [hq, r.isAddTorsion]
  let N : ℕ+ := ⟨residueCard k A ^ addOrderOf r - 1, hN_pos⟩
  have : NeZero (N : ℕ) := ⟨N.ne_zero⟩
  -- `N` is a unit of `A`, as `q` lies in the maximal ideal.
  have hN : A N = 1 := by
    simp [N, Valuation.map_sub_eq_of_lt_right, pow_lt_one, r.isAddTorsion,
      valuation_residueCard_lt_one]
  -- Let `n` be the order of the image of `φ`. Then `φ ^ n`, a `q ^ n`-Frobenius, fixes the `N`-th
  -- roots of unity, so `q ^ m - 1 ∣ q ^ n - 1`, and `m ∣ n`.
  have order_dvd : addOrderOf r ∣ orderOf (cyclotomicCharMod Ω N φ) := by
    have h_mod : residueCard k A ^ orderOf (cyclotomicCharMod Ω N φ) ≡ 1 [MOD N] :=
      ((hφ.pow _).mem_ker_cyclotomicCharMod_iff hN).mp (by simp)
    exact (Nat.pow_sub_one_dvd_pow_sub_one_iff hq).mp h_mod.symm.dvd'
  -- So `i ↦ i • r` factors through the powers of the image of `φ`, and it extends to `(ℤ/N)ˣ`
  -- because `ℚ/ℤ` is divisible.
  have h_ker : (zmultiplesHom (Additive (ZMod N)ˣ) (.ofMul (cyclotomicCharMod Ω N φ))).ker ≤
      (zmultiplesHom QZ r).ker := by
    simpa [zmultiplesHom_ker_eq, Int.mem_zmultiples_iff, Int.ofNat_dvd] using order_dvd
  obtain ⟨e, he⟩ :
      ∃ e : Additive (ZMod N)ˣ →+ QZ, ∀ i : ℤ, e (i • .ofMul (cyclotomicCharMod Ω N φ)) = i • r :=
    QZ.exists_extend _ _ h_ker
  have h_cont := (cyclotomicCharMod Ω N : Γ →* (ZMod N)ˣ).continuous_of_isOpen_ker Fact.out
  let χ : QZChar Γ :=
    ⟨(e ∘ .ofMul) ∘ cyclotomicCharMod Ω N, .comp (by fun_prop) h_cont, by simp⟩
  refine existsUnique_of_exists_of_unique ⟨χ, fun g hg ↦ ?_, ?_⟩ fun a b ha hb ↦
    qzChar_eq_of_agree_on_frobenius_and_inertia hφ (ha.2.trans hb.2.symm) fun g hg ↦
      (ha.1 g hg).trans (hb.1 g hg).symm
  · simp [χ, cyclotomicCharMod_eq_one_of_mem_inertiaGroup hg hN]
  · simpa [χ] using he 1

/-- The additive map sending `r` to the unramified character with Frobenius value `r`. -/
noncomputable def unramifiedCharOfFrobValue {φ : Γ}
    (hφ : IsFrob A (residueCard k A) φ) : QZ →+ QZChar Γ := by
  choose χ hχ h_unique using existsUnique_unramified_char hφ
  refine AddMonoidHom.mk' χ fun r s ↦ (h_unique _ _ ⟨?_, ?_⟩).symm
  · intro g hg
    change (χ r).val g + (χ s).val g = 0
    rw [(hχ r).1 g hg, (hχ s).1 g hg, add_zero]
  · change (χ r).val φ + (χ s).val φ = r + s
    rw [(hχ r).2, (hχ s).2]

/-- The character assigned to `r` vanishes on inertia and sends Frobenius to `r`. -/
lemma unramifiedCharOfFrobValue_spec {φ : Γ} (hφ : IsFrob A (residueCard k A) φ) (r : QZ) :
    (∀ g ∈ inertiaGroup Γ A, (unramifiedCharOfFrobValue hφ r).val g = 0) ∧
      (unramifiedCharOfFrobValue hφ r).val φ = r :=
  (existsUnique_unramified_char hφ r).choose_spec.1

/-- An unramified character is recovered from its value at any arithmetic Frobenius. -/
lemma unramifiedCharOfFrobValue_eq {φ φ' : Γ} (hφ : IsFrob A (residueCard k A) φ)
    (hφ' : IsFrob A (residueCard k A) φ') {χ : QZChar Γ}
    (hχ : inertiaGroup Γ A ≤ QZChar.ker χ) :
    unramifiedCharOfFrobValue hφ (χ.val φ') = χ :=
  ((existsUnique_unramified_char hφ (χ.val φ')).choose_spec.2 χ
    ⟨hχ, (QZChar.toHom χ).eq_iff.mpr (hχ (hφ'.inv_mul_mem_inertiaGroup hφ))⟩).symm

end UnramifiedCharacters

end New
