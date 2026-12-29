module

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Data.Setoid.Basic
import TauCeti.GroupTheory.DoubleCoset.ClassSum
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.GroupTheory.DoubleCoset.Mass
public import Lib.Adelic.Hecke.Basic
public import Lib.Adelic.QuotientMeasure.Basic
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Class sums as integrals over Γ\G, orbit unfolding and means over compact subgroups

For subgroups `Γ`, `K` of a topological group `G`, `New.classSum Γ K f` is the sum of
`f g / #(Γ ∩ g K g⁻¹)` over representatives `g` of `Γ \ G / K`, where
`Γ ∩ g K g⁻¹ = New.classAut Γ K g`. The integral over `Γ \ G` with `vol K = 1` is defined from class
sums as the finite sum `New.classIntegral`, also called the mean (it is an average when `Γ = ⊥` and
`K` is the whole group). No measure theory is used. The mean `New.classIntegral` is used to average
smooth representations over compact subgroups.

## Main definitions and results

* `New.classIntegral`: the class sum at the level `rightStabilizer f ⊓ K`, divided by its index in
  `K`.
* `New.HasFiniteType`: finitely many classes and finite stabilisers, with `K` open and compact.
* `New.classSum_eq_relIndex_smul`: change of level, by the index formula for orbit weights.
* `New.classIntegral_eq_classSum_mul`, `New.classIntegral_eq_inv_smul_classSum`: for left
  Γ-invariant f, the mean can be computed at a smaller open level that fixes f, or one whose
  conjugate by some a lies in K and fixes f (then for the right translate of f by a).
* `New.classIntegral_sum`: for smooth left Γ-invariant functions, the mean commutes with finite
  sums, additive maps and right translation.
* `New.compactMean ρ H`: the mean over H. It is invariant under H on both sides
  (`New.apply_compactMean`, `New.compactMean_apply`), projects onto the H-fixed vectors
  (`New.compactMean_mem_levelSpace`, `New.compactMean_eq_self`), and is self-adjoint for an
  invariant scalar product (`New.IsUnitary.compactMean_adjoint`).

Notions from other files:
* `Subgroup.FixesLeft`: `Γ.FixesLeft f` says that `f (γ * g) = f g` for all γ in Γ and g in G.
* `New.levelSpace π K χ`: For a representation π of G, a subgroup K and a character χ of K (by
  default trivial), the submodule of vectors v with π(k)v = χ(k)v for all k in K.

## Relation to the literature

Known result: weighted class sums for a pair (G,K), as in the theory of abstract Hecke operators and
of algebraic modular forms. They make sense for values in any rational vector space, without a Haar
measure. Source: G. Shimura, Introduction to the Arithmetic Theory of Automorphic Functions
(1971), ch. 3; B. Gross, Algebraic modular forms, Israel J. Math. 113 (1999) 61-93; M. Greenberg and
J. Voight, Lattice methods for algebraic modular forms on classical groups, arXiv 1209.2460.
-/

@[expose] public section

noncomputable section

section ClassMean

open Pointwise DoubleCoset Finset SetLike Function MulAut Subgroup IsTopologicalGroup

namespace New

section Definitions

variable {G W W' : Type*} [Group G]

/-! ### Definitions -/

/-- The subgroup of k in G with f(gk) = f(g) for all g. -/
def rightStabilizer (f : G → W) : Subgroup G :=
  (TauCeti.rightTranslationStabilizer f).copy {k | ∀ g, f (g * k) = f g}
    (Set.ext fun _ ↦ TauCeti.mem_rightTranslationStabilizer.symm)

@[simp] lemma mem_rightStabilizer {f : G → W} {k : G} :
    k ∈ rightStabilizer f ↔ ∀ g : G, f (g * k) = f g := .rfl

variable (Γ K K' : Subgroup G) [AddCommGroup W] [Module ℚ W] (f : G → W) [TopologicalSpace G]

/-- The class sum of `f` at the level `K ∩ Stab f`, divided by the index of that level in `K`. It is
the finite-sum analogue, defined without measure theory, of the integral of `f` over `Γ \ G` for the
Haar measure with `vol K = 1`, and is meant for `(Γ, K)` of finite type and `f` smooth and left
`Γ`-invariant. -/
def classIntegral : W :=
  ((rightStabilizer f).relIndex K : ℚ)⁻¹ • classSum Γ (rightStabilizer f ⊓ K) f

/-- The pair `(Γ, K)` has finite type: `K` is compact and open, `Γ \ G / K` is finite and every
`Γ ∩ g K g⁻¹` is finite. -/
class HasFiniteType : Prop where
  /-- There are finitely many double cosets `Γ g K`. -/
  finite_classes : Finite (DoubleCoset.Quotient (Γ : Set G) K)
  /-- The stabiliser `Γ ∩ g K g⁻¹` of each point `g K` is finite. -/
  finite_aut (g : G) : Finite (classAut Γ K g)
  /-- `K` is open in `G`. -/
  isOpen : IsOpen (K : Set G)
  /-- `K` is compact. -/
  isCompact : IsCompact (K : Set G)

-- `open New.HasFiniteType` turns the two finiteness fields into instances and gives every finite
-- type a `Fintype` instance, at low priority so that a structural `Fintype` instance wins.
scoped[New.HasFiniteType] attribute [instance] HasFiniteType.finite_classes HasFiniteType.finite_aut
scoped[New.HasFiniteType] attribute [instance low] Fintype.ofFinite

open HasFiniteType

/-! ### Smooth invariant functions, double cosets and their stabilisers -/

omit [TopologicalSpace G] in
/-- Every class in Γ\G/K' is the class of x q, with x the representative of a class in Γ\G/K and q
the representative of a coset in K/(K ∩ K'). -/
lemma surjective_doubleCoset_mk_mul :
    Surjective fun x : DoubleCosets Γ K × K ⧸ K'.subgroupOf K ↦
      DoubleCoset.mk Γ K' (x.1.out * x.2.out) := by
  refine Quot.ind fun g ↦ ?_
  -- The representative of the class of `g` is some `γ * g * k`; pair it with the coset of `k⁻¹`,
  -- whose representative is some `k⁻¹ * l` with `l ∈ K'`.
  obtain ⟨γ, hγ, k, hk, h_out⟩ := DoubleCoset.mk_out_eq_mul Γ K g
  lift k to K using hk
  obtain ⟨l, h_out'⟩ := QuotientGroup.mk_out_eq_mul (K'.subgroupOf K) k⁻¹
  exact ⟨(mk Γ K g, ↑k⁻¹), ((eq ..).2 ⟨γ, hγ, l, l.2, by simp [h_out, h_out', mul_assoc]⟩).symm⟩

/-- The set of left Γ-invariant functions G → W whose stabiliser under right translation is open. -/
def smoothInvariants : Set (G → W) :=
  {f : G → W | Γ.FixesLeft f ∧ IsOpen (rightStabilizer f : Set G)}

omit [TopologicalSpace G] in
open scoped Classical in
/-- Let `u` be an injection into `G` whose range contains `Γ` (for example `id`, or the inclusion of
a group that contains `Γ`), and assume `Γ ∩ g K g⁻¹` is finite. The `γ` with `u γ ∈ Γ` and
`g⁻¹ (u γ) h ∈ K` form a finite set, with as many elements as `Γ ∩ g K g⁻¹` if `g` and `h` lie in
one class of `Γ \ G / K` and with none otherwise. -/
lemma exists_transporter {Δ : Type*} {u : Δ → G} (hu : Injective u)
    (hΓ : (Γ : Set G) ⊆ Set.range u) (K : Subgroup G) (g h : G) [Finite (classAut Γ K g)] :
    ∃ s : Finset Δ, (∀ γ : Δ, γ ∈ s ↔ u γ ∈ Γ ∧ g⁻¹ * u γ * h ∈ K) ∧
      #s = if mk Γ K g = mk Γ K h then Nat.card (classAut Γ K g) else 0 := by
  let T : Set G := {γ | γ ∈ Γ ∧ g⁻¹ * γ * h ∈ K}
  let e : {γ : Γ // g⁻¹ * γ * h ∈ K} ≃ T :=
    Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ Γ) (fun γ ↦ g⁻¹ * γ * h ∈ K)
  have : Finite (TauCeti.mackeySubgroup g K Γ) := by rwa [← classAut_eq_mackeySubgroup]
  have := TauCeti.finite_inv_mul_mul_mem (s := g) (H := K) (K := Γ) h
  have : Finite T := Finite.of_equiv _ e
  -- The injection preserves the count because its range contains the transporter.
  have h_range : T ⊆ Set.range u := fun _ hγ ↦ hΓ hγ.1
  have hfin : (u ⁻¹' T).Finite := (Set.toFinite T).preimage hu.injOn
  refine ⟨hfin.toFinset, fun _ ↦ hfin.mem_toFinset, ?_⟩
  rw [← Set.ncard_eq_toFinset_card _ hfin, Set.ncard_preimage_of_injective_subset_range hu h_range,
    ← Nat.card_coe_set_eq, ← Nat.card_congr e, TauCeti.natCard_inv_mul_mul_mem_eq_ite,
    ← classAut_eq_mackeySubgroup]

end Definitions

open HasFiniteType

variable {G W W' : Type*} [Group G] {Γ K K' : Subgroup G} [AddCommGroup W] [Module ℚ W]
  [AddCommGroup W'] [Module ℚ W'] {f : G → W}

/-- The order of the stabiliser `classAut Γ K g` depends only on the class ΓgK. -/
lemma card_classAut_out (g : G) :
    Nat.card (classAut Γ K g) = Nat.card (classAut Γ K (DoubleCoset.mk Γ K g).out) := by
  -- The representative is some `γ * g * k`, and conjugation by `γ` matches the two stabilisers.
  obtain ⟨γ, hγ, k, hk, h_out⟩ := mk_out_eq_mul Γ K g
  rw [h_out, card_classAut_mul_mul hγ hk]

/-- The integral over `Γ \ G` of a complex function commutes with multiplication by a constant. -/
@[simp] lemma classIntegral_const_mul (β : ℂ) (f : G → ℂ) :
    classIntegral Γ K (fun g : G ↦ β * f g) = β * classIntegral Γ K f := by
  rcases eq_or_ne β 0 with rfl | hβ
  · simp [classIntegral, classSum]
  · have h_stab : rightStabilizer (fun g ↦ β * f g) = rightStabilizer f :=
      Subgroup.ext (by simp [hβ])
    rw [classIntegral, h_stab, classIntegral]
    simp only [classSum, mul_finsum, mul_smul_comm]

/-- For subgroups `Γ`, `K` of `G` and `f : G → W`, `classSum Γ K f` is the sum over double cosets
`c ∈ Γ\G/K` of `f(g_c)/#(Γ ∩ g_c K g_c⁻¹)`. The integral `classIntegral Γ K f` is the class sum at
level `K ∩ Stab f` divided by that level's index in `K`. If `K` fixes `f` under right translation,
the two are equal. -/
lemma classIntegral_eq_classSum (hK : K ≤ rightStabilizer f) :
    classIntegral Γ K f = classSum Γ K f := by
  simp [classIntegral, relIndex_eq_one.2 hK, inf_eq_right.2 hK]

omit [AddCommGroup W] [Module ℚ W] in
/-- A left `Γ`-invariant and right `K`-invariant `f` takes the same value at `g` and at the chosen
representative of the double coset `Γ g K`. -/
lemma apply_doubleCoset_out (hl : Γ.FixesLeft f) (hK : K ≤ rightStabilizer f) (g : G) :
    f (mk Γ K g).out = f g :=
  DoubleCoset.apply_out_mk hl (fun x _ hk ↦ (mem_rightStabilizer.mp (hK hk)) x) g

/-! ### Finite sums over the classes -/

variable [TopologicalSpace G]

/-- If `(Γ, K)` has finite type (finitely many classes, finite stabilisers, `K` compact open),
then so has `(Γ, K')` for every open subgroup `K'` of `K`. -/
lemma HasFiniteType.of_le [H : HasFiniteType Γ K] [SeparatelyContinuousMul G] (h_le : K' ≤ K)
    (h_open : IsOpen (K' : Set G)) : HasFiniteType Γ K' := by
  refine ⟨?_, fun g ↦ ?_, h_open,
    H.isCompact.of_isClosed_subset (isClosed_of_isOpen _ h_open) h_le⟩
  · -- The open subgroup `K'` has finite index in the compact group `K`, and every class for `K'`
    -- comes from a class for `K` and a coset of `K'` in `K`.
    have h_index : Finite (K ⧸ K'.subgroupOf K) :=
      Nat.finite_of_card_ne_zero (H.isCompact.relIndex_ne_zero h_open)
    exact .of_surjective _ (surjective_doubleCoset_mk_mul Γ K K')
  · have h_aut : classAut Γ K' g ≤ classAut Γ K g := inf_le_inf_left Γ (comap_mono h_le)
    exact .of_injective _ (Subgroup.inclusion_injective h_aut)

/-- If every stabiliser is trivial, each double coset has weight one in the class sum. -/
lemma classSum_eq_sum_of_free [HasFiniteType Γ K]
    (h_free : ∀ g : G, classAut Γ K g = ⊥) :
    classSum Γ K f = ∑ q : DoubleCosets Γ K, f q.out := by
  simp [classSum, finsum_eq_sum_of_fintype, h_free]

/-- For a pair `(Γ, K)` of finite type (`K` compact open in the topological group `G`, `Γ \ G / K`
finite and every `Γ ∩ g K g⁻¹` finite) in which every stabiliser `classAut Γ K g = Γ ∩ g K g⁻¹` is
trivial, the class sum of the constant function `1` equals the number of double cosets `Γ g K`, as a
real number. Here `classSum Γ K f` is the sum over double cosets `c` in `Γ \ G / K` of
`f(g_c) / #(Γ ∩ g_c K g_c⁻¹)`, where `g_c` is a chosen representative of `c`. -/
lemma card_classes_eq_classSum [HasFiniteType Γ K] (h_free : ∀ g : G, classAut Γ K g = ⊥) :
    (Nat.card (DoubleCosets Γ K) : ℝ) = classSum Γ K 1 := by
  simp [classSum_eq_sum_of_free (f := (1 : G → ℝ)) h_free]

/-- Suppose `(Γ, K)` has finite type and all `Γ ∩ g K g⁻¹` are trivial, and let `f` be right
`K`-invariant with values in `A`. Then `classIntegral Γ K f`, the class sum of `f` at level
`K ∩ Stab f` divided by the index of that level in `K`, is a sum of elements of `A`, one for each
double coset in `Γ \ G / K`. -/
lemma classIntegral_mem_nsmul [HasFiniteType Γ K] (h_free : ∀ g : G, classAut Γ K g = ⊥)
    (hK : K ≤ rightStabilizer f) {A : Set W} (hA : ∀ g : G, f g ∈ A) :
    classIntegral Γ K f ∈ Nat.card (DoubleCosets Γ K) • A := by
  have h_sum : ∑ q : DoubleCosets Γ K, f q.out ∈ ∑ _q : DoubleCosets Γ K, A :=
    Set.finsetSum_mem_finsetSum univ _ _ fun q _ ↦ hA _
  simpa [classIntegral_eq_classSum hK, classSum_eq_sum_of_free (f := f) h_free] using h_sum

/-- The class sum of a nonnegative function that is positive at some class representative is
positive. -/
lemma classSum_pos [HasFiniteType Γ K] [PartialOrder W] [IsOrderedAddMonoid W]
    [PosSMulStrictMono ℚ W] (h_nonneg : ∀ g : G, 0 ≤ f g) {c : DoubleCosets Γ K}
    (hc : 0 < f c.out) : 0 < classSum Γ K f := by
  rw [classSum, finsum_eq_sum_of_fintype]
  have h_weight (q : DoubleCosets Γ K) : (0 : ℚ) < (Nat.card (classAut Γ K q.out) : ℚ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 Nat.card_pos)
  exact sum_pos' (fun q _ ↦ smul_nonneg (h_weight q).le (h_nonneg _))
    ⟨c, mem_univ c, smul_pos (h_weight c) hc⟩

/-- The class sum of the constant function `1` is strictly positive when `(Γ, K)`
has finite type. -/
lemma classSum_one_pos [HasFiniteType Γ K] : (0 : ℝ) < classSum Γ K 1 :=
  classSum_pos (fun _ ↦ zero_le_one) (c := mk Γ K 1) zero_lt_one

/-- Additive maps commute with class sums. -/
lemma map_classSum [HasFiniteType Γ K] {F : Type*} [FunLike F W W'] [AddMonoidHomClass F W W']
    (L : F) (f : G → W) : L (classSum Γ K f) = classSum Γ K fun g : G ↦ L (f g) := by
  simp only [classSum, finsum_eq_sum_of_fintype, map_sum, map_rat_smul]

/-- The class sum commutes with finite sums of functions. -/
lemma classSum_sum [HasFiniteType Γ K] {ι : Type*} (s : Finset ι) (f : ι → G → W) :
    classSum Γ K (fun g : G ↦ ∑ i ∈ s, f i g) = ∑ i ∈ s, classSum Γ K (f i) := by
  simpa only [classSum, finsum_eq_sum_of_fintype, smul_sum] using sum_comm

variable [IsTopologicalGroup G]

/-! ### Change of level -/

omit [AddCommGroup W] [Module ℚ W] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Under `TauCeti.doubleCosetQuotientEquivOrbitRelQuotient`, the reciprocal orbit-stabiliser
cardinality of `mk Γ U g` is `(Nat.card (classAut Γ U g) : ℚ)⁻¹`. -/
private lemma inv_cardStabilizerOnOrbit_doubleCoset_mk (Γ U : Subgroup G) (g : G) :
    (TauCeti.cardStabilizerOnOrbit
        (TauCeti.doubleCosetQuotientEquivOrbitRelQuotient Γ U (mk Γ U g)) : ℚ)⁻¹ =
      (Nat.card (classAut Γ U g) : ℚ)⁻¹ := by
  simp only [TauCeti.cardStabilizerOnOrbit_doubleCosetQuotientEquivOrbitRelQuotient_mk,
    TauCeti.natCard_mackeySubgroup_inv_subgroupOf]
  rw [classAut_eq_mackeySubgroup]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Summing `(cardStabilizerOnOrbit q)⁻¹ • value (π q)` over the `L`-orbits on `G ⧸ Γ` groups by
the natural projection `π` to `K`-orbits (`L ≤ K`), multiplying each coarse orbit weight by
`L.relIndex K`. -/
private lemma finsum_inv_cardStabilizerOnOrbit_smul {L : Subgroup G} (hLK : L ≤ K)
    [L.IsFiniteRelIndex K]
    (value : MulAction.orbitRel.Quotient K (G ⧸ Γ) → W) :
    ∑ᶠ q : MulAction.orbitRel.Quotient L (G ⧸ Γ),
        (TauCeti.cardStabilizerOnOrbit q : ℚ)⁻¹ •
          value (Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le hLK) q) =
      ∑ᶠ p : MulAction.orbitRel.Quotient K (G ⧸ Γ),
        ((L.relIndex K : ℚ) * (TauCeti.cardStabilizerOnOrbit p : ℚ)⁻¹) • value p := by
  simpa only [TauCeti.orbitSum_def, Function.comp_apply, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_finsum, smul_smul] using
    (TauCeti.orbitSum_comp_map_of_le (α := G ⧸ Γ) hLK value)

/-- Change of level and of variable in a class sum, for `(Γ, K)` and `(Γ, K')` of finite type. Let
`L = a⁻¹ K' a ≤ K`, and let `F g` be the value of `f` at the representative of the class
`Γ (g a) K`. Then the class sum `∑ F g / #(Γ ∩ g K' g⁻¹)` over `Γ \ G / K'` is the index `[K : L]`
times the class sum of `f` over `Γ \ G / K`. -/
lemma classSum_eq_relIndex_smul [H : HasFiniteType Γ K] [J : HasFiniteType Γ K']
    {L : Subgroup G} {F : G → W} (hLK : L ≤ K) (a : G) (hL : K'.comap (conj a) = L)
    (hfF : ∀ g : G, f (mk Γ K (g * a)).out = F g) :
    classSum Γ K' F = (L.relIndex K : ℚ) • classSum Γ K f := by
  classical
  set L₀ := K'.map ((conj a).symm : G →* G)
  have h_map : L₀ = L := (Subgroup.map_equiv_eq_comap_symm (conj a).symm K').trans hL
  subst h_map
  -- Identify double cosets with orbits on `G ⧸ Γ`, translating the finer level by `a`.
  let orbitEquiv (U : Subgroup G) := TauCeti.doubleCosetQuotientEquivOrbitRelQuotient Γ U
  let fineEquiv := (quotientConjRight Γ K' a).trans (orbitEquiv L₀)
  let π := Setoid.map_of_le (TauCeti.MulAction.orbitRel_le_of_subgroup_le (X := G ⧸ Γ) hLK)
  let value (p : MulAction.orbitRel.Quotient K (G ⧸ Γ)) := f ((orbitEquiv K).symm p).out
  have : L₀.IsFiniteRelIndex K := by
    rw [← hL]
    exact ⟨H.isCompact.relIndex_ne_zero (J.isOpen.preimage (continuous_conj a))⟩
  have translate_aut (g : G) : classAut Γ L₀ (g * a) = classAut Γ K' g :=
    Subgroup.ext (by simp [mem_classAut, ← hL, conj_apply, mul_assoc])
  calc classSum Γ K' F =
        ∑ᶠ q, (TauCeti.cardStabilizerOnOrbit q : ℚ)⁻¹ • value (π q) := by
        rw [classSum, ← finsum_comp_equiv fineEquiv]
        refine finsum_congr fun q ↦ ?_
        have hq : fineEquiv q = orbitEquiv L₀ (mk Γ L₀ (q.out * a)) := by
          conv_lhs => rw [← out_eq' q]
          simp only [fineEquiv, Equiv.trans_apply, quotientConjRight_apply_mk, L₀]
        rw [hq, inv_cardStabilizerOnOrbit_doubleCoset_mk, translate_aut]
        simp [value, orbitEquiv, π, TauCeti.doubleCosetQuotientEquivOrbitRelQuotient_mk,
          TauCeti.Setoid.map_of_le_mk, ← hfF]
    _ = ∑ᶠ p, ((L₀.relIndex K : ℚ) * (TauCeti.cardStabilizerOnOrbit p : ℚ)⁻¹) • value p :=
        -- The weights above each coarse orbit sum to its weight times the index.
        finsum_inv_cardStabilizerOnOrbit_smul hLK value
    _ = (L₀.relIndex K : ℚ) • classSum Γ K f := by
        rw [classSum, smul_finsum, ← finsum_comp_equiv (orbitEquiv K)]
        refine finsum_congr fun p ↦ ?_
        have hp := inv_cardStabilizerOnOrbit_doubleCoset_mk Γ K p.out
        rw [out_eq'] at hp
        simp [hp, value, orbitEquiv, mul_smul]

/-- For `K' ≤ K` with `(Γ, K)` and `(Γ, K')` of finite type, the class sum of `1` at level `K'` is
`[K : K']` times that at level `K`. -/
lemma classSum_one_of_le [HasFiniteType Γ K] [HasFiniteType Γ K'] (h_le : K' ≤ K) :
    classSum Γ K' 1 = (K'.relIndex K : ℝ) * classSum Γ K 1 := by
  rw [classSum_eq_relIndex_smul (f := 1) (F := 1) h_le 1 (Subgroup.ext (by simp)) fun _ ↦ rfl,
    Rat.smul_def, Rat.cast_natCast]

/-- For left `Γ`-invariant `f`, and `(Γ, K)`, `(Γ, K')` of finite type, the integral is
`[K : K']⁻¹` times the class sum for `K'` of `g ↦ f (g * a)`, whenever `K' ≤ K` and `a⁻¹ K' a`
(written `K'.comap (conj a)`) lies in both `K` and the right stabiliser of `f`. -/
lemma classIntegral_eq_classSum_mul [H : HasFiniteType Γ K] [J : HasFiniteType Γ K']
    (hl : Γ.FixesLeft f) (a : G) (h_le : K'.comap (conj a) ≤ rightStabilizer f ⊓ K) (hK' : K' ≤ K) :
    classIntegral Γ K f = (K'.relIndex K : ℚ)⁻¹ • classSum Γ K' fun g : G ↦ f (g * a) := by
  -- Compare the class sums at the levels `K'` and `S = Stab f ∩ K` through `L = a⁻¹ K' a ≤ S`.
  set S : Subgroup G := rightStabilizer f ⊓ K with hS
  set L : Subgroup G := K'.comap (conj a)
  have hL_open : IsOpen (L : Set G) := J.isOpen.preimage (continuous_conj a)
  have HS : HasFiniteType Γ S := H.of_le inf_le_right (isOpen_mono h_le hL_open)
  have h_sum : classSum Γ K' (fun g ↦ f (g * a)) = (L.relIndex S : ℚ) • classSum Γ S f :=
    classSum_eq_relIndex_smul h_le a rfl fun _ ↦ apply_doubleCoset_out hl inf_le_left _
  -- Comparing the two class sums of `1` gives `[K : L] = [K : K']`.
  have h_mass := classSum_eq_relIndex_smul (Γ := Γ) (f := (1 : G → ℝ)) (F := 1)
    (h_le.trans inf_le_right) a rfl (fun _ ↦ rfl)
  rw [classSum_one_of_le hK', Rat.smul_def, Rat.cast_natCast] at h_mass
  have h_index : K'.relIndex K = L.relIndex K := by
    exact_mod_cast mul_right_cancel₀ (classSum_one_pos (Γ := Γ) (K := K)).ne' h_mass
  have h_ne : (L.relIndex S : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (HS.isCompact.relIndex_ne_zero hL_open)
  calc classIntegral Γ K f = (S.relIndex K : ℚ)⁻¹ • classSum Γ S f := by
        rw [classIntegral, hS, inf_relIndex_right]
    _ = (K'.relIndex K : ℚ)⁻¹ • classSum Γ K' fun g : G ↦ f (g * a) := by
        rw [h_index, ← relIndex_mul_relIndex _ S _ h_le inf_le_right, h_sum, Nat.cast_mul,
          mul_inv_rev, mul_smul, inv_smul_smul₀ h_ne]

/-- For left `Γ`-invariant `f`, the integral is `[K : K']⁻¹` times the class sum at a level
`K' ≤ K` that fixes `f`, for `(Γ, K)` and `(Γ, K')` of finite type. -/
lemma classIntegral_eq_inv_smul_classSum [HasFiniteType Γ K] [HasFiniteType Γ K']
    (hl : Γ.FixesLeft f) (h_fix : K' ≤ rightStabilizer f) (hK' : K' ≤ K) :
    classIntegral Γ K f = (K'.relIndex K : ℚ)⁻¹ • classSum Γ K' f := by
  simpa only [mul_one] using
    classIntegral_eq_classSum_mul hl 1 (fun k hk ↦ le_inf h_fix hK' (by simpa using hk)) hK'

/-! ### Additivity and translation invariance -/

/-- Let `(Γ, K)` have finite type, let the `f i` be smooth and left `Γ`-invariant, `φ i` additive
maps and `F g = ∑ i ∈ s, φ i (f i (g * a i))`. Then the integral of `F` is the sum of the `φ i` of
the integrals of the `f i`: the integral is additive, commutes with additive maps of the values and
does not change under right translation. -/
lemma classIntegral_sum [H : HasFiniteType Γ K] {ι : Type*} {F : G → W'} (s : Finset ι)
    (φ : ι → W →+ W') (a : ι → G) {f : ι → G → W} (hf : ∀ i : ι, f i ∈ smoothInvariants Γ)
    (hF : ∀ g : G, F g = ∑ i ∈ s, φ i (f i (g * a i))) :
    classIntegral Γ K F = ∑ i ∈ s, φ i (classIntegral Γ K (f i)) := by
  -- Compute every integral at one level `M`: the `k ∈ K` such that, for each `i ∈ s`, the
  -- conjugate `(a i)⁻¹ * k * a i` lies in `K` and fixes `f i`.
  have hf_left (i : ι) : Γ.FixesLeft (f i) := (hf i).1
  have hf_open (i : ι) : IsOpen (rightStabilizer (f i) : Set G) := (hf i).2
  let M : Subgroup G := K ⊓ ⨅ i : s, (rightStabilizer (f i) ⊓ K).comap (conj (a i)⁻¹)
  have hM_open : IsOpen (M : Set G) := by
    rw [coe_inf, coe_iInf]
    exact H.isOpen.inter (isOpen_iInter_of_finite fun i ↦
      ((hf_open i).inter H.isOpen).preimage (continuous_conj _))
  have hM : HasFiniteType Γ M := H.of_le inf_le_left hM_open
  have h_conj (i : ι) (hi : i ∈ s) : M.comap (conj (a i)) ≤ rightStabilizer (f i) ⊓ K :=
    fun k hk ↦ by simpa [mul_assoc] using mem_iInf.1 (Subgroup.mem_inf.1 hk).2 ⟨i, hi⟩
  have hF_left : Γ.FixesLeft F := fun γ hγ g ↦ by simp only [hF, mul_assoc, hf_left _ γ hγ]
  have hF_right : M ≤ rightStabilizer F := fun k hk g ↦ by
    rw [hF, hF]
    refine sum_congr rfl fun i hi ↦ congrArg (φ i) ?_
    have h_mem : (a i)⁻¹ * k * a i ∈ rightStabilizer (f i) :=
      (h_conj i hi (by simpa [mul_assoc] using hk)).1
    simpa [mul_assoc] using h_mem (g * a i)
  -- Class sums are finite rational combinations of values, so the `φ i` commute with them.
  rw [classIntegral_eq_inv_smul_classSum hF_left hF_right inf_le_left, funext hF, classSum_sum,
    smul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [classIntegral_eq_classSum_mul (hf_left i) (a i) (h_conj i hi) inf_le_left, map_rat_smul,
    map_classSum]

end New

end ClassMean

/-! ## Linearity of the integral over `Γ \ G`, and smooth functions -/

section Linearity

open Finset MulAut Subgroup IsTopologicalGroup

namespace New

variable {G W W' : Type*} [Group G] {Γ K : Subgroup G} [AddCommGroup W] [Module ℚ W]
  [AddCommGroup W'] [Module ℚ W'] {f : G → W} [TopologicalSpace G] [IsTopologicalGroup G]

/-- Let `(Γ, K)` have finite type. The integral `classIntegral Γ K` over `Γ \ G` is additive on
`smoothInvariants Γ`, the left `Γ`-invariant functions fixed on the right by an open subgroup. -/
lemma classIntegral_add [HasFiniteType Γ K] {g : G → W} (hf : f ∈ smoothInvariants Γ)
    (hg : g ∈ smoothInvariants Γ) :
    classIntegral Γ K (f + g) = classIntegral Γ K f + classIntegral Γ K g := by
  -- The case of the two summands `f` and `g` of `classIntegral_sum`.
  simpa using classIntegral_sum (F := f + g) (f := ![f, g]) univ (fun _ ↦ .id W) 1
    (Fin.forall_fin_two.2 ⟨hf, hg⟩) (by simp)

/-- Let `(Γ, K)` have finite type, let `f` be smooth and left `Γ`-invariant, `L` an additive map and
`F g = L (f (g * a))`. Then the integral of `F` over `Γ \ G` is `L` of the integral of `f`: the
integral commutes with additive maps and does not change under right translation. -/
lemma classIntegral_map_mul_right [HasFiniteType Γ K] (L : W →+ W') {F : G → W'} (a : G)
    (hf : f ∈ smoothInvariants Γ) (hF : ∀ g : G, F g = L (f (g * a))) :
    classIntegral Γ K F = L (classIntegral Γ K f) := by
  -- The case of a single summand, translated by `a`, of `classIntegral_sum`.
  simpa using classIntegral_sum {a} (fun _ ↦ L) id (fun _ ↦ hf) (by simpa using hF)

variable (R : Type*) [CommSemiring R] [Module R W]

/-- The smooth functions `G → W`, those fixed under right translation by an open subgroup, as a
subrepresentation of the right regular representation. -/
def smoothFunctions : Subrepresentation (rightRegular R G W) where
  toSubmodule :=
    -- A linear combination is fixed by the intersection of the two stabilisers.
    .ofLinearComb {f : G → W | IsOpen (rightStabilizer f : Set G)} ⟨0, by simp [rightStabilizer]⟩
      fun f hf g hg _ _ ↦ isOpen_mono (H₁ := rightStabilizer f ⊓ rightStabilizer g)
        (fun k hk x ↦ by simp [hk.1 x, hk.2 x]) (hf.inter hg)
  apply_mem_toSubmodule a f hf := by
    -- The translate of `f` by `a` is fixed by the conjugate `a * rightStabilizer f * a⁻¹`.
    refine ((rightStabilizer f).comap (conj a⁻¹).toMonoidHom).isOpen_mono (fun k hk g ↦ ?_)
      (hf.preimage (continuous_conj _))
    simpa [mul_assoc] using hk (g * a)

end New

end Linearity

/-!
## Unfolding class sums along an orbit

`New.classSum_card_orbit`: under `New.HasFiniteType`, if `G` acts on a set and `H` is the stabiliser
of a point `e`, the class sum of the number of points of `Γ e ∩ g K e` is the class sum of `1` for
the preimages of `Γ` and `K` in `H`.
-/

section OrbitClassSum

namespace New

open MulAction DoubleCoset Function Finset HasFiniteType

open Classical in
/-- The class sum of the function that is `#(Γ ∩ g K g⁻¹)` on the double coset `Γ g₀ K` and `0`
elsewhere is `1`: only the class of `g₀` contributes, and its weight cancels. -/
lemma classSum_ite_card_classAut {G : Type*} [Group G] [TopologicalSpace G] {Γ K : Subgroup G}
    [HasFiniteType Γ K] (g₀ : G) :
    classSum Γ K (fun g : G ↦ ((if DoubleCoset.mk Γ K g = DoubleCoset.mk Γ K g₀ then
      Nat.card (classAut Γ K g) else 0 : ℕ) : ℝ)) = 1 := by
  rw [classSum, finsum_eq_single _ (DoubleCoset.mk Γ K g₀) fun c hc ↦ by simp [out_eq', hc],
    out_eq', ite_eq_left rfl, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]

private lemma doubleCosetClassSum_eq_classSum {G W : Type*} [Group G] [AddCommGroup W]
    [Module ℚ W] (Γ K : Subgroup G) (f : G → W) :
    TauCeti.doubleCosetClassSum Γ K f = classSum Γ K f := by
  simp only [TauCeti.doubleCosetClassSum_def, classSum, classAut_eq_mackeySubgroup]

open Pointwise in
/-- Let `G` act on `X`, let `ι` embed `H` with image the stabiliser of `e`, and let `Δ`, `L` be the
preimages of `Γ`, `K`; both pairs have finite type (finitely many classes, finite stabilisers,
compact open levels). Then the class sum for `(Γ, K)` of the number of points of `Γ e ∩ g K e`,
that is `∑ #(Γ e ∩ g K e) / #(Γ ∩ g K g⁻¹)` over `Γ \ G / K`, is the class sum of `1` for
`(Δ, L)`. -/
lemma classSum_card_orbit (G H : Type*) {X : Type*} [Group G] [Group H] [MulAction G X]
    [TopologicalSpace G] [TopologicalSpace H] {Γ K : Subgroup G} {Δ L : Subgroup H}
    [HasFiniteType Γ K] [HasFiniteType Δ L] (e : X) (ι : H →* G) (hι : Injective ι)
    (he : stabilizer G e = ι.range) (hΔ : Δ = Γ.comap ι) (hL : L = K.comap ι) :
    classSum Γ K (fun g : G ↦ ((orbit Γ e ∩ g • orbit K e).ncard : ℝ)) = classSum Δ L 1 := by
  subst Δ
  subst L
  have finite_stabilizer (h : H) : Finite (TauCeti.mackeySubgroup (ι h) K Γ) := by
    rw [← classAut_eq_mackeySubgroup]
    infer_instance
  -- Apply the rational-valued unfolding formula and then pass to real coefficients.
  have h_sum :=
    (TauCeti.doubleCosetClassSum_ncard_orbit_inter Γ K e ι hι he finite_stabilizer).trans
      (TauCeti.doubleCosetClassSum_one (Γ := Γ.comap ι) (K := K.comap ι)).symm
  have h_real := congrArg (Rat.castHom ℝ).toAddMonoidHom h_sum
  rw [TauCeti.map_doubleCosetClassSum, TauCeti.map_doubleCosetClassSum] at h_real
  have cast_rat (q : ℚ) : (Rat.castHom ℝ).toAddMonoidHom q = (q : ℝ) := rfl
  simpa only [Function.comp_def, cast_rat, Rat.cast_natCast, Rat.cast_one,
    doubleCosetClassSum_eq_classSum, Pi.one_def] using h_real

end New

end OrbitClassSum

/-!
## Smooth and unitary representations and the mean over a compact subgroup

Averaging a smooth representation over a compact subgroup, without Haar measure, via Tau Ceti's
`Representation.smoothAverage`.

* `New.map_compactMean_of_const`: a semilinear map that is constant on the `H`-orbit of `x` takes
  the same value at the mean of `x`.
* `New.map_compactMean_of_factor`: the case of `φ ∘ ρ g` with `φ` invariant under a subgroup `K`
  and `H ⊆ (g⁻¹ K g) · Stab x`.
-/

section CompactMean

open Subgroup Topology ComplexOrder DoubleCoset Module

namespace New

section Unitary

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)

/-- The sesquilinear form `B` is positive definite and invariant under `ρ`. -/
structure IsUnitary (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop where
  /-- `B x x` is a positive real number for `x ≠ 0`. -/
  pos (x : V) (hx : x ≠ 0) : 0 < B x x
  /-- Every `ρ g` preserves `B`. -/
  map_map_eq (g : G) (x y : V) : B (ρ g x) (ρ g y) = B x y

variable {ρ} in
/-- For a `ρ`-invariant scalar product `B`, the adjoint of `ρ g` is `ρ g⁻¹`. -/
lemma IsUnitary.adjoint_eq_inv {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : IsUnitary ρ B) (g : G) (x y : V) :
    B (ρ g x) y = B x (ρ g⁻¹ y) := by
  rw [← hB.map_map_eq g x, ρ.self_inv_apply]

end Unitary

variable {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ G V) (H : Subgroup G) {x : V}

/-- `New.levelSpace ρ H 1` equals Tau Ceti's `Representation.invariants (ρ.comp H.subtype)`. -/
lemma levelSpace_one_eq_invariants :
    levelSpace ρ H 1 = Representation.invariants (ρ.comp H.subtype) := by
  ext x
  simp [Representation.mem_invariants]

variable [TopologicalSpace G]

/-- The representation `ρ` is smooth: every vector is fixed by all `g` in some neighbourhood
of `1`. -/
class IsSmoothRep (ρ : Representation ℂ G V) : Prop where
  /-- The vector `x` is fixed by all `g` in some neighbourhood of `1`. -/
  eventually_fixed (x : V) : ∀ᶠ g : G in 𝓝 1, ρ g x = x

/-- `New.IsSmoothRep ρ` is equivalent to Tau Ceti's `Representation.IsSmooth ρ`. -/
lemma isSmoothRep_iff_isSmooth [SeparatelyContinuousMul G] : IsSmoothRep ρ ↔ ρ.IsSmooth :=
  ⟨fun h ↦ ⟨fun x ↦ Subgroup.isOpen_of_mem_nhds _ (g := 1) (h.eventually_fixed x)⟩,
   fun h ↦ ⟨fun x ↦ (h.isOpen_stabilizer x).mem_nhds (ρ.stabilizer x).one_mem⟩⟩

/-- Every `New.IsSmoothRep` representation is smooth in the sense of Tau Ceti. -/
instance IsSmoothRep.isSmooth [SeparatelyContinuousMul G] [IsSmoothRep ρ] : ρ.IsSmooth :=
  (isSmoothRep_iff_isSmooth ρ).1 ‹_›

variable [IsTopologicalGroup G] [IsSmoothRep ρ] [CompactSpace H]

/-- The mean of `ρ` over a compact subgroup `H`, given by Tau Ceti's averaging projector
`Representation.smoothAverage`. -/
@[irreducible] def compactMean : Module.End ℂ V :=
  Representation.smoothAverage (ρ.comp H.subtype) (TauCeti.hasUnitProOrder_of_algebra ℂ)

/-- `New.compactMean ρ H` agrees with Tau Ceti's `Representation.smoothAverage` on `H`. -/
lemma compactMean_eq_smoothAverage :
    compactMean ρ H =
      Representation.smoothAverage (ρ.comp H.subtype) (TauCeti.hasUnitProOrder_of_algebra ℂ) := by
  unfold compactMean; rfl

variable {ρ H}

/-! ### Properties of the mean -/

/-- The mean over `H` of any vector is fixed by `H`. -/
@[simp] lemma apply_compactMean {h : G} (hh : h ∈ H) (x : V) :
    ρ h (compactMean ρ H x) = compactMean ρ H x := by
  rw [compactMean_eq_smoothAverage]
  exact Representation.apply_smoothAverage_apply (ρ.comp H.subtype) _ ⟨h, hh⟩ x

/-- Vectors in one `H`-orbit have the same mean over `H`. -/
@[simp] lemma compactMean_apply {h : G} (hh : h ∈ H) (x : V) :
    compactMean ρ H (ρ h x) = compactMean ρ H x := by
  rw [compactMean_eq_smoothAverage]
  exact Representation.smoothAverage_apply_apply (ρ.comp H.subtype) _ ⟨h, hh⟩ x

/-- A semilinear map `φ` that takes the value `c` on the whole `H`-orbit of `x` takes the value `c`
at the mean of `x` over `H`. -/
lemma map_compactMean_of_const {σ : ℂ →+* ℂ} (φ : V →ₛₗ[σ] W) {c : W}
    (h_const : ∀ k ∈ H, φ (ρ k x) = c) : φ (compactMean ρ H x) = c := by
  have hH : TauCeti.HasUnitProOrder ℂ H := TauCeti.hasUnitProOrder_of_algebra ℂ
  have hS := Representation.IsSmooth.isOpen_stabilizer (ρ := ρ.comp H.subtype) x
  have := (Representation.stabilizer (ρ.comp H.subtype) x).quotient_finite_of_isOpen hS
  have := Fintype.ofFinite (H ⧸ Representation.stabilizer (ρ.comp H.subtype) x)
  rw [compactMean_eq_smoothAverage,
    Representation.smoothAverage_apply_of_le (ρ.comp H.subtype) hH hS le_rfl,
    map_smulₛₗ, finsum_eq_sum_of_fintype, map_sum, Ring.inverse_eq_inv', map_inv₀, map_natCast]
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, h_const _ (Subtype.prop _),
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne') c

/-- If `φ` is `K`-invariant and `H ⊆ (g⁻¹ K g) · Stab x`, then `φ ∘ ρ g` takes the same value on `x`
and on its mean over `H`. -/
lemma map_compactMean_of_factor {K : Subgroup G} {φ : V →ₗ[ℂ] W} {g : G}
    (hφ : ∀ k ∈ K, ∀ z : V, φ (ρ k z) = φ z)
    (h_factor : ∀ k ∈ H, ∃ u : G, g * u * g⁻¹ ∈ K ∧ ρ (u⁻¹ * k) x = x) :
    φ (ρ g (compactMean ρ H x)) = φ (ρ g x) := by
  refine map_compactMean_of_const (φ ∘ₗ ρ g) fun k hk ↦ ?_
  obtain ⟨u, hu, h_fix⟩ := h_factor k hk
  -- `g * k = (g * u * g⁻¹) * g * (u⁻¹ * k)`; the first factor lies in `K`, the last fixes `x`.
  calc φ (ρ g (ρ k x)) = φ (ρ (g * u * g⁻¹) (ρ g (ρ (u⁻¹ * k) x))) := by simp
    _ = φ (ρ g x) := by rw [hφ _ hu, h_fix]

/-- The mean over `H` lies in `levelSpace ρ H`, the space of `H`-fixed vectors. -/
lemma compactMean_mem_levelSpace (x : V) : compactMean ρ H x ∈ levelSpace ρ H := by simp

@[simp] lemma compactMean_eq_self (x : V) (hx : x ∈ levelSpace ρ H 1) : compactMean ρ H x = x := by
  rw [compactMean_eq_smoothAverage]
  exact Representation.smoothAverage_apply_of_mem_invariants (ρ.comp H.subtype) _
    (levelSpace_one_eq_invariants ρ H ▸ hx)

/-- For `ρ` smooth with invariant scalar product `B`, the mean of `ρ` over a compact subgroup `H`
is self-adjoint for `B`. -/
lemma IsUnitary.compactMean_adjoint {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : IsUnitary ρ B) (x y : V) :
    B (compactMean ρ H x) y = B x (compactMean ρ H y) := by
  rw [compactMean_eq_smoothAverage]
  exact (Representation.isSelfAdjoint_smoothAverage (ρ.comp H.subtype) _ B
    (fun k ↦ hB.map_map_eq k) y x).symm

end New

end CompactMean

/-!
## Commutation, integrality and a bound for class sums

Under `New.HasFiniteType`, the class sum commutes with a second class sum and with multiplication by
a constant.
-/

namespace New

open HasFiniteType Finset Nat

variable {G G' W : Type*} [Group G] [Group G'] {Γ K : Subgroup G} {Γ' K' : Subgroup G'}
  [AddCommMonoid W] [Module ℚ W] [TopologicalSpace G] [TopologicalSpace G'] [HasFiniteType Γ K]
  [HasFiniteType Γ' K'] {A : Type*} [Semiring A] [Algebra ℚ A]

/-- Class sums over `Γ \ G / K` and over `Γ' \ G' / K'` commute. -/
lemma classSum_comm (f : G → G' → W) :
    classSum Γ K (fun g : G ↦ classSum Γ' K' (f g)) =
      classSum Γ' K' fun g' : G' ↦ classSum Γ K fun g : G ↦ f g g' := by
  simpa only [classSum, finsum_eq_sum_of_fintype, smul_sum, smul_smul, mul_comm] using sum_comm

/-- Left multiplication distributes into `classSum Γ K`: `a * classSum Γ K f` equals `classSum Γ K
(a * f ·)`. -/
lemma mul_classSum (a : A) (f : G → A) :
    a * classSum Γ K f = classSum Γ K fun g : G ↦ a * f g := by
  simp only [classSum, finsum_eq_sum_of_fintype, mul_sum, mul_smul_comm]

@[simp] lemma classSum_mul (a : A) (f : G → A) :
    classSum Γ K f * a = classSum Γ K fun g : G ↦ f g * a := by
  simp only [classSum, finsum_eq_sum_of_fintype, sum_mul, smul_mul_assoc]

/-- Integrality of class sums: if the order of every stabiliser `Γ ∩ g K g⁻¹` divides `M` and `f`
takes values in the additive submonoid `p`, then `M` times the class sum of `f` lies in `p`. -/
lemma smul_classSum_mem {S : Type*} [SetLike S W] [AddSubmonoidClass S W] (p : S) {M : ℕ}
    (hM : ∀ g : G, Nat.card (classAut Γ K g) ∣ M) {f : G → W} (hf : ∀ g : G, f g ∈ p) :
    M • classSum Γ K f ∈ p := by
  simp only [classSum, finsum_eq_sum_of_fintype, smul_sum]
  refine sum_mem fun c _ ↦ ?_
  -- The weight `M / #classAut` of each class is a natural number.
  rw [← cast_smul_eq_nsmul ℚ, smul_smul, ← div_eq_mul_inv, ← cast_div_charZero (hM _)]
  simpa only [cast_smul_eq_nsmul] using nsmul_mem (hf _) _

/-- If the real function `f` is bounded above by `C ≥ 0`, its class sum is at most the number of
double cosets `Γ \ G / K` times `C`, since every weight `1 / #(Γ ∩ g K g⁻¹)` is at most `1`. -/
lemma classSum_le_card_mul {f : G → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ g : G, f g ≤ C) :
    classSum Γ K f ≤ Nat.card (DoubleCosets Γ K) * C :=
  calc classSum Γ K f = ∑ c : DoubleCosets Γ K, (Nat.card (classAut Γ K c.out) : ℚ)⁻¹ • f c.out :=
        finsum_eq_sum_of_fintype _
    _ ≤ ∑ _c : DoubleCosets Γ K, (1 : ℚ) • C := by grw [hf, Nat.cast_inv_le_one]
    _ = _ := by simp

/-- If `√(f g) ≤ M` for every `g`, the class sum of the real function `f` is at most the number of
double cosets `Γ \ G / K` times `M ^ 2`. -/
lemma classSum_le_card_mul_sq {f : G → ℝ} {M : ℝ} (h_sqrt : ∀ g : G, √(f g) ≤ M) :
    classSum Γ K f ≤ Nat.card (DoubleCosets Γ K) * M ^ 2 :=
  classSum_le_card_mul (sq_nonneg M) fun g ↦ (Real.sqrt_le_iff.1 (h_sqrt g)).2

end New

end
