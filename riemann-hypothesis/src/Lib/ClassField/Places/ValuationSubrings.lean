module

import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
import TauCeti.NumberTheory.NumberField.Ideal.DegreeOne
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.RingTheory.Valuation.InfiniteGalois
import TauCeti.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.Valuation.Center
import TauCeti.RingTheory.Valuation.NontrivialComap
public import Mathlib.RingTheory.Valuation.Extension
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Valuation.IsTrivialOn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import Lib.Adelic.Adeles.Basic
public import Lib.General.Algebra.AdicCompletion
public import Lib.General.Topology
public import Lib.ClassField.GaloisCohomology.ContinuousCocycles
import Lib.ClassField.Places.ProfiniteGalois

/-!
# Valuation subrings over primes, primes from p-adic embeddings, and the efg formula

Places of an extension `Ω` of a number field `K` are treated as valuation subrings of `Ω` lying over
primes of `𝓞 K`. An embedding `σ` of a number field `E` into an ultrametric normed field over `ℚ_p`
induces a prime of `E` above `p` and extends to the finite adeles of `E`. The formula
`g * (e * f) = [L : K]` is restated in terms of finite places.

## Main definitions and results

* `New.IsPlaceOver.isEquiv`, `New.IsPlaceOver.unique`: `A` induces the `v`-adic valuation up to
  equivalence, and determines `v`.
* `New.FinPlace.isPlaceOver_placeOver`, `New.exists_isPlaceOver_of_val_ne_one`: every `v` has a
  valuation subring of `New.Ω` over it; for `Ω/K` algebraic, every `A` whose valuation is not `1` at
  some nonzero element lies over some `v`.
* `New.finite_ramified`: almost all inertia groups lie in a given open subgroup of `Γ`.
* `New.IsPlaceOver.exists_smul`: the Galois group `Γ` is transitive on the `A` over `v`.
* `New.placeOfEmb`: the prime induced by `σ`; it consists of the integers with `‖σ x‖ < 1`
  (`New.mem_placeOfEmb`) and contains `p` (`New.natCast_mem_placeOfEmb`).
* `New.exists_placeOfEmb_extension`, `New.placeOfEmbExtension`: `σ` extends continuously to the
  completion of `E` at that prime via Tau Ceti's `RingHom.adicCompletionExtension`.
* `New.adeleExtension`: the resulting ring homomorphism on finite adeles; it is continuous, extends
  `σ` and sends integral adeles to elements of norm at most one (`New.norm_adeleExtension_le_one`).

Notions from other files:
* `New.FinPlace K`: a nonzero prime of `𝓞 K`; `v.q` is its absolute norm; a `New.ClosurePlace` is a
  valuation subring of `New.Ω`, the algebraic closure of `ℚ`.
* `A x`, for a valuation subring `A` of `Ω`: the value `A.valuation x`; for `x : K`,
  `valuationVia K A x` is `A.valuation (algebraMap K Ω x)`.
* `New.IsProGalois Γ K Ω`: `Γ` is a profinite Galois group of `Ω / K` with open stabilisers.
* `New.inertiaGroup Γ A`: the `σ` in `Γ` that stabilise `A` and act trivially modulo its maximal
  ideal.
* `New.PadicField`: a normed field that is a normed algebra over `ℚ_p`, not necessarily complete.

## Relation to the literature

Known; see `Lib.ClassField.Places.LocalFields` for sources.
-/

@[expose] public section

noncomputable section

/-!
## Places of extensions of number fields as valuation subrings over primes

Places of an extension `Ω` of a number field `K` are handled as valuation subrings `A` of `Ω`.
`New.IsPlaceOver A v` says that an integer of `K` is in the maximal ideal of `A` exactly when it
lies in the prime `v`. The tool is the centre `New.Cohomology.centerPrime K A`, a prime ideal of
`𝓞 K`.
-/

section Places

open New NumberField IsDedekindDomain.HeightOneSpectrum Pointwise Ideal Cohomology WithZero
  Valuation Nat IsScalarTower RingOfIntegers IsLocalRing Algebra IsGaloisGroup
variable {K Ω Γ : Type*} [Field K] [Field Ω] [Algebra K Ω] [Group Γ] [MulSemiringAction Γ Ω]
  {A A' : ValuationSubring Ω} {w : Valuation K ℤᵐ⁰}

namespace New.Cohomology

/-! ### The centre of a valuation subring -/

variable (A) in
/-- The image in `Ω` of an integer of `K` lies in every valuation subring `A` of `Ω`: it is
integral over `ℤ`, and a valuation subring is integrally closed. -/
theorem algebraMap_ringOfIntegers_mem (x : 𝓞 K) : algebraMap K Ω x ∈ A :=
  Subring.isIntegrallyClosedIn_iff.mp inferInstance x.prop.algebraMap.tower_top

/-- The centre of the valuation subring `A` on `K`: the ideal of those integers of `K` whose image
in `Ω` lies in the maximal ideal of `A`. -/
def centerPrime (K : Type*) [Field K] [Algebra K Ω] (A : ValuationSubring Ω) : Ideal (𝓞 K) :=
  (A.valuation.comap (algebraMap K Ω)).centerIdeal (𝓞 K)
    fun x ↦ A.valuation_le_one ⟨_, algebraMap_ringOfIntegers_mem A x⟩

/-- An element `x : 𝓞 K` lies in `centerPrime K A` if and only if
`valuationVia K A x < 1`. -/
lemma mem_centerPrime {x : 𝓞 K} : x ∈ centerPrime K A ↔ valuationVia K A x < 1 :=
  Valuation.mem_centerIdeal

/-- For a tower `K ⊆ k ⊆ Ω`, the valuation of `A` on `k` extends the one on `K` (here
`algebraMap K _` is the map from `K` to `Ω`). -/
instance {k : Type*} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] :
    (A.valuation.comap <| algebraMap K _).HasExtension (A.valuation.comap (algebraMap k Ω)) := by
  constructor
  rw [algebraMap_eq K k Ω]
  exact Valuation.IsEquiv.refl

/-- If `A` induces on `K` a valuation equivalent to `w`, and `w` takes the value `exp (-1)`, then
the uniformisers for `A` in `K` (the `π` with `valuationVia K A x < 1 ↔ valuationVia K A
x ≤ valuationVia K A π` for all `x : K`) are the elements with `w π = exp (-1)`. -/
theorem isUniformizer_iff_of_isEquiv (h_equiv : (A.valuation.comap (algebraMap K Ω)).IsEquiv w)
    (h_exists : ∃ p : K, w p = exp (-1)) {π : K} :
    IsUniformizer A π ↔ w π = exp (-1) := by
  -- Both sides of `IsUniformizer` transfer to `w`, where `w x < 1` means `w x ≤ exp (-1)`.
  have h_lt (x : K) : A.valuation (algebraMap K Ω x) < 1 ↔ w x ≤ exp (-1) :=
    h_equiv.lt_one_iff_lt_one.trans TauCeti.lt_one_iff_le_exp_neg_one
  have h_le (x : K) :
      A.valuation (algebraMap K Ω x) ≤ A.valuation (algebraMap K Ω π) ↔ w x ≤ w π :=
    h_equiv x π
  simp only [IsUniformizer, valuationVia, h_lt, h_le]
  obtain ⟨p, hp⟩ := h_exists
  refine ⟨fun h_unif ↦ ?_, fun h_π x ↦ by rw [h_π]⟩
  -- Test with `x = π` and with `x = p`, of valuation `exp (-1)`.
  have h_π_le : w π ≤ exp (-1) := (h_unif π).mpr le_rfl
  have h_le_π : exp (-1) ≤ w π := hp.ge.trans ((h_unif p).mp hp.le)
  exact le_antisymm h_π_le h_le_π

end Cohomology

instance : (centerPrime K A).IsPrime := Valuation.isPrime_centerIdeal _

variable {v v' : FinPlace K} (h : IsPlaceOver A v)
  {L : Type*} [Field L] [Algebra K L] [Algebra L Ω] [IsScalarTower K L Ω]

namespace IsPlaceOver

/-! ### Properties of a valuation subring over a prime -/

/-- As `v` is maximal, `A` lies over `v` as soon as its centre contains `v`. -/
theorem of_le_centerPrime [NumberField K]
    (h_le : v.asIdeal ≤ centerPrime K A) : IsPlaceOver A v := by
  -- The maximal ideal `v` lies in the proper ideal `centerPrime K A`, so the two are equal.
  have h_eq : v.asIdeal = centerPrime K A := v.isMaximal.eq_of_le IsPrime.ne_top' h_le
  exact fun x ↦ by rw [h_eq, mem_centerPrime]

/-- If `A` lies over a prime `u` of `L`, it lies over the prime of `K` below `u`. -/
lemma isPlaceOver_below {u : FinPlace L} (hu : IsPlaceOver A u) : IsPlaceOver A (u.below K) :=
  fun x ↦ by simpa [algebraMap_apply K L Ω] using hu (mapRingHom (algebraMap K L) x)

include h

/-- If `A` lies over `v`, then its centre in `𝓞 Ω` lies over the prime `v` of `𝓞 K`. -/
lemma centerPrime_liesOver : (centerPrime Ω A).LiesOver v.asIdeal :=
  ⟨ext fun x ↦ (h x).symm.trans
    (mem_centerPrime (A := A) (x := algebraMap (𝓞 K) (𝓞 Ω) x)).symm⟩

/-- A localization with denominators outside `v` maps into every valuation ring above `v`. -/
lemma algebraMap_mem_of_isLocalization {R : Subalgebra (𝓞 K) K}
    {M : Submonoid (𝓞 K)} [IsLocalization M R] (hM : M ≤ v.asIdeal.primeCompl) (x : R) :
    algebraMap R Ω x ∈ A := by
  -- `x * m = c` with `c` in `𝓞 K` and a denominator `m ∈ M`, which is a unit at `A`.
  obtain ⟨⟨c, m⟩, hx : x * algebraMap (𝓞 K) R m = algebraMap (𝓞 K) R c⟩ := IsLocalization.surj M x
  have hm_unit : 1 ≤ A.valuation (algebraMap R Ω (algebraMap (𝓞 K) R m)) :=
    not_lt.mp fun hm_lt ↦ hM m.prop ((h m).mp hm_lt)
  have h_le : A.valuation (algebraMap R Ω (x * algebraMap (𝓞 K) R m)) ≤ 1 := by
    rw [A.valuation_le_one_iff, hx]
    exact Cohomology.algebraMap_ringOfIntegers_mem A c
  refine A.mem_of_valuation_le_one _ (le_of_mul_le_of_one_le_left ?_ hm_unit)
  rwa [← map_mul, ← map_mul]

/-- If `A` lies over `v`, its valuation restricted to `K` is equivalent to the `v`-adic one. -/
lemma isEquiv [NumberField K] :
    (A.valuation.comap (algebraMap K Ω)).IsEquiv (v.valuation K) := by
  -- On integers, valuation less than one is membership in the maximal ideal.
  have h_liesOver : A.LiesOver v := (A.liesOver_iff).mpr fun x ↦ by
    rw [A.mem_nonunits_iff]
    exact h x
  exact h_liesOver.isEquiv

/-- When `A` lies over `v`, `valuationVia K A x = 1` holds if and only if
`v.valuation K x = 1`. -/
lemma valuationVia_eq_one_iff [NumberField K] {x : K} :
    valuationVia K A x = 1 ↔ v.valuation K x = 1 :=
  h.isEquiv.eq_one_iff_eq_one

/-- A valuation subring lies over at most one prime of `K`. -/
lemma unique (h' : IsPlaceOver A v') : v = v' :=
  -- Both primes are the centre of `A` in `𝓞 Ω`, pulled back to `𝓞 K`.
  v.ext (h.centerPrime_liesOver.over.trans h'.centerPrime_liesOver.over.symm)

/-- In a tower of fields `K ⊆ L ⊆ Ω`, if `A` lies over the finite place `v` of `K`, then
it lies over a finite place of `L` above `v`. -/
lemma exists_above :
    ∃ u : FinPlace L, IsPlaceOver A u ∧ u.below K = v := by
  have := h.centerPrime_liesOver
  -- The centre on the integers of `Ω` contracts to a nonzero prime on the integers of `L`,
  -- since its contraction to the integers of `K` is `v`.
  let u : FinPlace L := ⟨(centerPrime Ω A).under (𝓞 L), inferInstance,
    Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot _⟩
  have hu : IsPlaceOver A u := fun x ↦
    (mem_centerPrime (x := algebraMap (𝓞 L) (𝓞 Ω) x)).symm
  exact ⟨u, hu, hu.isPlaceOver_below.unique h⟩

/-- When `A` lies over `v`, `A n < 1` holds for a natural number `n` if and
only if `(n : 𝓞 K) ∈ v.asIdeal`. -/
lemma valuation_natCast_lt_one_iff {n : ℕ} : A n < 1 ↔ ↑n ∈ v.asIdeal :=
  mod_cast h n

/-- When `A` lies over `v`, `A n = 1` holds for a natural number `n` if and
only if `(n : 𝓞 K) ∉ v.asIdeal`. -/
lemma valuation_natCast_eq_one_iff {n : ℕ} : A n = 1 ↔ ↑n ∉ v.asIdeal := by
  simp [← h n, le_antisymm_iff]

/-- When `A` lies over `v`, the valuation of `v.q` in `A` is strictly less
than `1`. -/
lemma valuation_q_lt_one [NumberField K] : A v.q < 1 :=
  h.valuation_natCast_lt_one_iff.mpr (absNorm_mem _)

/-- If `A` lies over `v`, its uniformisers in `K` are the elements of `v`-adic valuation
`exp (-1)`. -/
lemma isUniformizer_iff [NumberField K] {π : K} :
    IsUniformizer A π ↔ v.valuation K π = exp (-1) :=
  isUniformizer_iff_of_isEquiv h.isEquiv (v.valuation_exists_uniformizer K)

/-- An element `g` of `Γ` whose action commutes with `K` carries a place over `v` to a place over
`v`. -/
lemma smul [SMulCommClass Γ K Ω] (g : Γ) : IsPlaceOver (g • A) v :=
  fun x ↦ by simpa using (smul_apply_smul_lt_one_iff g).trans (h x)

end IsPlaceOver

/-- A valuation ring lies over `v` exactly when it restricts to the valuation ring of `v`. -/
theorem isPlaceOver_iff_comap_eq [NumberField K] :
    IsPlaceOver A v ↔ A.comap (algebraMap K Ω) = (v.valuation K).valuationSubring := by
  have restrict_eq : (A.valuation.comap (algebraMap K Ω)).valuationSubring =
      A.comap (algebraMap K Ω) := SetLike.ext fun x ↦ A.valuation_le_one_iff _
  rw [← restrict_eq, ← isEquiv_iff_valuationSubring]
  exact ⟨fun h ↦ h.isEquiv, fun h x ↦ h.lt_one_iff_lt_one.trans (v.valuation_lt_one_iff_mem x)⟩

/-- The chosen place `placeOver v` of `New.Ω`, the algebraic closure of `ℚ`, lies over `v`. -/
lemma FinPlace.isPlaceOver_placeOver [NumberField K] [Algebra K New.Ω] (v : FinPlace K) :
    IsPlaceOver (placeOver v) v := by
  -- It is enough to find one valuation subring over `v`.
  suffices h_ex : ∃ A : ClosurePlace, IsPlaceOver A v from
    isPlaceOver_placeOver_of_exists v h_ex
  obtain ⟨A, hA⟩ := (v.valuation K).valuationSubring.exists_comap_eq (algebraMap K New.Ω)
  -- The extension restricts to the valuation ring of `v`, hence has its strict unit ball on `K`.
  exact ⟨A, isPlaceOver_iff_comap_eq.mpr hA⟩

section RatPlace

variable {p : ℕ} (hp : p.Prime)

/-- The place of `ℚ` at a prime number `p`: the prime ideal `(p)` of `𝓞 ℚ`. -/
def ratPlace : FinPlace ℚ :=
  ofPrime (p := span {(p : 𝓞 ℚ)}) (by
    apply (irreducible_of_irreducible_absNorm ?_).prime
    rwa [RingOfIntegers.absNorm_span_natCast_of_finrank_eq_one (Module.finrank_self ℚ)])

/-- For a prime `p`, the residue cardinality of `ratPlace hp` equals `p`. -/
lemma q_ratPlace : (ratPlace hp).q = p :=
  RingOfIntegers.absNorm_span_natCast_of_finrank_eq_one (Module.finrank_self ℚ) p

/-- `p` is a unit at every place of `ℚ` other than the place at `p`. -/
lemma valuation_eq_one_of_ne_ratPlace {w : FinPlace ℚ} (hw : w ≠ ratPlace hp) :
    w.valuation ℚ p = 1 := by
  have h_generator : Rat.HeightOneSpectrum.natGenerator (ratPlace hp) = p :=
    (Rat.HeightOneSpectrum.absNorm_asIdeal (ratPlace hp)).symm.trans (q_ratPlace hp)
  simpa only [h_generator] using Rat.HeightOneSpectrum.valuation_natGenerator_of_ne hw

/-- `p` is a uniformiser at the place of `ℚ` at `p`. -/
lemma valuation_ratPlace : (ratPlace hp).valuation ℚ p = exp (-1) := by
  exact ((ratPlace hp).valuation_of_algebraMap _).trans
    ((ratPlace hp).intValuation_singleton (Nat.cast_ne_zero.mpr hp.ne_zero) rfl)

/-- Every `New.ClosurePlace` whose valuation at `p` is less than `1` lies over the place of `ℚ`
at `p`. -/
lemma isPlaceOver_ratPlace_of_valuation_lt_one {A : ClosurePlace} (hA : A.valuation p < 1) :
    IsPlaceOver A (ratPlace hp) := by
  -- The place is the ideal `(p)`, so it is enough that `p` lies in the centre of `A`.
  refine .of_le_centerPrime ((span_singleton_le_iff_mem _).mpr ?_)
  simpa [mem_centerPrime, valuationVia] using hA

include hp in
/-- The place of `ℚ` attached to a prime number `p`: (a) it has norm `p`, and `p` is a unit at every
other place; (b) `p` is a uniformiser there; (c) every `New.ClosurePlace` whose valuation at `p` is
less than `1` lies over it. -/
lemma exists_rat_place_of_prime :
    ∃ v : FinPlace ℚ,
      -- (a)
      (v.q = p ∧ ∀ w : FinPlace ℚ, w ≠ v → w.valuation ℚ p = 1) ∧
      -- (b)
      v.valuation ℚ p = exp (-1) ∧
      -- (c)
      ∀ A : ClosurePlace, A.valuation p < 1 → IsPlaceOver A v :=
  ⟨ratPlace hp, ⟨q_ratPlace hp, fun _ hw ↦ valuation_eq_one_of_ne_ratPlace hp hw⟩,
    valuation_ratPlace hp, fun _ hA ↦ isPlaceOver_ratPlace_of_valuation_lt_one hp hA⟩

end RatPlace

variable [NumberField K] [NumberField L]

variable (K) [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]

variable [Algebra.IsAlgebraic K Ω] in
instance : Algebra.IsAlgebraic (𝓞 K) Ω :=
  IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic K Ω)

instance : IsGaloisGroup Γ (𝓞 K) (𝓞 Ω) := by
  have h_frac : IsFractionRing (𝓞 Ω) Ω :=
    IsIntegralClosure.isFractionRing_of_algebraic (𝓞 K) (𝓞 Ω) (by simp)
  exact G.of_isFractionRing ..

variable [Algebra.IsAlgebraic K Ω] in
/-- For `Ω / K` algebraic, a valuation subring `A` whose valuation is not `1` at some nonzero `x`
lies over a prime of `K`. -/
lemma exists_isPlaceOver_of_val_ne_one {x : Ω} (hx : x ≠ 0) (hx_val : A x ≠ 1) :
    ∃ v : FinPlace K, IsPlaceOver A v := by
  -- Nontriviality descends to `K`, so the centre on its ring of integers is nonzero.
  let : A.valuation.IsNontrivial := ⟨x, A.valuation.ne_zero_iff.mpr hx, hx_val⟩
  let := A.valuation.isNontrivial_comap_algebraMap (K := K)
  have h_ne_bot : centerPrime K A ≠ ⊥ := Valuation.centerIdeal_ne_bot _
  exact ⟨⟨centerPrime K A, inferInstance, h_ne_bot⟩, .of_le_centerPrime le_rfl⟩

variable {K}

/-! ### The action of the Galois group on places -/

/-- Only finitely many places ramify in a finite extension: for an open subgroup `U` of `Γ`, for
all but finitely many primes `v` of `K` the inertia group of every `A` over `v` lies in `U`. Here
`Γ` is a profinite Galois group of the Galois extension `Ω / K` (`New.IsProGalois`). -/
lemma finite_ramified {U : Subgroup Γ} (hU : U.IsOpen) :
    ∀ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      ∀ A : ValuationSubring Ω, IsPlaceOver (K := K) A v → inertiaGroup Γ A ≤ U := by
  -- The inertia groups above `v` tend to `1` as `v` leaves every finite set: as `Γ` is compact, it
  -- is enough that `1` is their only cluster point. Then almost all of them lie in the open `U`.
  let l : Filter Γ := .bind .cofinite fun v : FinPlace K ↦
    .principal {g | ∃ A : ValuationSubring Ω, IsPlaceOver A v ∧ g ∈ inertiaGroup Γ A}
  suffices h_lim : l ≤ nhds 1 from
    Filter.Eventually.mono (h_lim (hU.mem_nhds U.one_mem)) fun v hv A hA σ hσ ↦ hv ⟨A, hA, hσ⟩
  refine le_nhds_of_unique_clusterPt fun g hg ↦
    (faithful (𝓞 K)).eq_of_smul_eq_smul fun x : 𝓞 Ω ↦ ?_
  -- If a cluster point `g` moves an integer `x`, so do all `σ` near `g`, in the same way.
  by_contra hx
  refine hg.frequently ((isLocallyConstant_smul (x : Ω)).eventually_eq g) ?_
  -- But an inertia element `σ` above `v` with `σ x = g x` makes `v` divide the nonzero ideal `I`.
  let I : Ideal (𝓞 K) := (span {g • x - (1 : Γ) • x}).under (𝓞 K)
  have hI : I ≠ ⊥ := under_ne_bot _ (span_singleton_eq_bot.ne.mpr (sub_ne_zero.mpr hx))
  refine (finite_factors hI).eventually_cofinite_notMem.mono ?_
  rintro v hv σ ⟨A, hA, -, h_ine⟩ hσ
  -- Inertia is the Frobenius condition with exponent `1`: `σ • x - x` lies in the maximal ideal.
  have h_small : A.valuation (σ • (x : Ω) - (x : Ω) ^ 1) < 1 :=
    h_ine x (A.valuation_le_one ⟨_, algebraMap_ringOfIntegers_mem A x⟩)
  have h_mem : g • x - (1 : Γ) • x ∈ centerPrime Ω A := by
    simpa [mem_centerPrime, hσ, valuationVia, -New.smul_algebraMap_eq_algebraMap_smul] using h_small
  -- So `v`, the prime of `𝓞 K` under the centre of `A`, contains `I`.
  have hI_le : I ≤ v.asIdeal := by
    rw [hA.centerPrime_liesOver.over]
    exact comap_mono ((span_singleton_le_iff_mem _).mpr h_mem)
  exact hv (dvd_iff_le.mpr hI_le)

variable (Γ)

include h

/-- The Galois group acts transitively on the places over `v`: if `A` lies over `v` (the section
hypothesis `h : IsPlaceOver A v`) and so does `A'`, then `g • A = A'` for some `g` in `Γ`. Here
`Γ` is a profinite Galois group of `Ω / K` (`G : IsProGalois Γ K Ω`). -/
lemma IsPlaceOver.exists_smul (hA' : IsPlaceOver A' v) : ∃ g : Γ, g • A = A' := by
  apply ValuationSubring.exists_smul_eq_of_comap_eq_of_surjective (toAlgAut_surjective Γ)
  -- Both valuation subrings restrict to the valuation ring of `v` on `K`.
  exact (isPlaceOver_iff_comap_eq.mp h).trans (isPlaceOver_iff_comap_eq.mp hA').symm

end New

end Places

/-!
## The prime induced by a p-adic embedding and its extension to finite adeles

Conventions: `New.FinPlace E` is the type of nonzero primes of `𝓞 E`, `New.LocField w` the
completion at `w` with valuation `v`, and `New.Ô E` the ring of integral finite adeles. The field
`F` is a normed field over `ℚ_p` (`New.PadicField F p`) whose norm is ultrametric.
-/

section PadicEmbedding

open NumberField Valued NormedField Valuation ComplexConjugate IntermediateField Module
  IsDenseInducing NNReal

namespace New

variable {E : Type*} [Field E] [NumberField E] {p : ℕ} [Fact p.Prime]
  {F : Type*} [NormedField F] [IsUltrametricDist F] [PadicField F p] (σ : E →+* F)

omit [Fact p.Prime] [PadicField F p] in
/-- The image under `ι : R →+* F` of an integral element `x : R` over `ℤ`
has norm at most `1`. -/
lemma norm_le_one_of_isIntegral {R : Type*} [CommRing R] (ι : R →+* F) {x : R}
    (hx : IsIntegral ℤ x) : ‖ι x‖ ≤ 1 :=
  -- The valuation ring of `‖ι ·‖` is integrally closed in `R`.
  (integer.isIntegers (valuation.comap ι)).mem_of_integral hx.tower_top

omit [NumberField E] in
lemma norm_ringOfIntegers_le (x : 𝓞 E) : ‖σ x‖ ≤ 1 := norm_le_one_of_isIntegral σ x.prop

/-! ### The prime induced by an embedding -/

/-- The prime of `E` induced by an embedding `σ : E →+* F` into an ultrametric normed field over
`ℚ_p`: the centre on the integers of `E` of the valuation ring `{x : E | ‖σ x‖ ≤ 1}`. An integer `x`
of `E` lies in it exactly when `‖σ x‖ < 1` (`New.mem_placeOfEmb`). -/
def placeOfEmb : FinPlace E where
  asIdeal := Cohomology.centerPrime E (valuation.comap σ).valuationSubring
  isPrime := inferInstance
  ne_bot h_bot := by
    -- The centre is not zero: it contains `p ≠ 0`, as `‖p‖ < 1`.
    have h_norm_p : valuation.comap σ (p : E) < 1 := by
      simpa [← NNReal.coe_lt_coe, norm_p_eq_inv] using
        inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)
    have h_mem : (p : 𝓞 E) ∈ Cohomology.centerPrime E (valuation.comap σ).valuationSubring :=
      Cohomology.mem_centerPrime.mpr
        ((isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one.mp h_norm_p)
    exact NeZero.ne (p : 𝓞 E) (h_bot.le h_mem)

/-- The valuation `‖σ ·‖` on `E` is equivalent to the valuation of `E` at the prime
`New.placeOfEmb σ`. -/
lemma isEquiv_placeOfEmb : (valuation.comap σ).IsEquiv ((placeOfEmb σ).valuation E) :=
  (isEquiv_valuation_valuationSubring _).trans (IsPlaceOver.of_le_centerPrime le_rfl).isEquiv

@[simp]
lemma mem_placeOfEmb (x : 𝓞 E) : x ∈ (placeOfEmb σ).asIdeal ↔ ‖σ x‖ < 1 :=
  Cohomology.mem_centerPrime.trans (isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one.symm

attribute [irreducible] placeOfEmb

/-- The ring homomorphism from `ℂ` to `ℂ_p` obtained by composing an isomorphism `ι` from `ℂ` onto
the algebraic closure of `ℚ_p` with the inclusion into `ℂ_p`. -/
abbrev complexToCp (ι : ℂ ≃+* PadicAlgCl p) : ℂ →+* ℂ_[p] :=
  (algebraMap (PadicAlgCl p) ℂ_[p]).comp ι.toRingHom

/-- The prime of `E` above `p` induced by the complex embedding `σ` followed by the isomorphism
`ιℓ` from `ℂ` to the algebraic closure of `ℚ_p` that `[PadicIso p]` fixes. -/
abbrev inducedPrime [PadicIso p] (σ : E →+* ℂ) : FinPlace E := placeOfEmb (ιℓ.toRingHom.comp σ)

/-- The prime `New.placeOfEmb σ` contains `p`, as `‖p‖ < 1` in `F`. -/
@[simp high]
lemma natCast_mem_placeOfEmb : (p : 𝓞 E) ∈ (placeOfEmb σ).asIdeal := by
  simpa [norm_p_eq_inv] using inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)

variable [CharZero F] in
/-- The subfield `ℚ_p(σ E)` of `F` generated over `ℚ_p` by the image of `σ` is finite over `ℚ_p`. -/
instance : FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range σ)) := by
  -- The degree of `ℚ_p(σ E)` over `ℚ_p` is at most that of `σ E` over `ℚ`, which is finite.
  let σE : IntermediateField ℚ F := σ.toRatAlgHom.fieldRange
  have h_finite : FiniteDimensional ℚ σE :=
    σ.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  -- Given directly: instance search for `Module.Free` here times out.
  have : Module.Free ℚ_[p] (adjoin ℚ_[p] (Set.range σ)) := Module.Free.of_divisionRing _ _
  exact rank_lt_aleph0_iff.mp
    ((σE.adjoin_rank_le_of_isAlgebraic_right ℚ_[p]).trans_lt (rank_lt_aleph0 ℚ σE))

/-! ### Extension to the completion and to finite adeles -/

/-- Let `F` be an ultrametric normed field over `ℚ_p`, possibly incomplete. An embedding `σ` of
the number field `E` into `F` extends to a continuous ring homomorphism `φ` on the completion of
`E` at `New.placeOfEmb σ`, the prime of integers `x` with `‖σ x‖ < 1`. Its values lie in the
subfield `ℚ_p(σ E)` of `F`, and `‖φ x‖ ≤ ‖φ y‖` holds exactly when `v x ≤ v y` for the valuation
`Valued.v` of the completion. The chosen extension is `New.placeOfEmbExtension σ`. -/
lemma exists_placeOfEmb_extension :
    ∃ φ : LocField (placeOfEmb σ) →+* F,
      Continuous φ ∧
      (∀ x : E, φ (algebraMap E (LocField (placeOfEmb σ)) x) = σ x) ∧
      (∀ x : LocField (placeOfEmb σ), φ x ∈ adjoin ℚ_[p] (Set.range σ)) ∧
      (valuation.comap φ).IsEquiv Valued.v := by
  -- Both constructions pick out the integers whose images have norm less than one.
  have h_prime : placeOfEmb σ = σ.padicPrime p := by
    ext x
    rw [mem_placeOfEmb, RingHom.mem_padicPrime_iff]
  rw [h_prime]
  refine ⟨σ.adicCompletionExtension p, σ.continuous_adicCompletionExtension p,
    σ.adicCompletionExtension_coe p, ?_, ?_⟩
  · intro x
    -- The algebra generated by the image lies in the corresponding intermediate field.
    have h_adjoin : Algebra.adjoin ℚ_[p] (Set.range σ) ≤
        (adjoin ℚ_[p] (Set.range σ)).toSubalgebra :=
      Algebra.adjoin_le (subset_adjoin _ _)
    exact h_adjoin (σ.adicCompletionExtension_mem_adjoin p x)
  · intro x y
    change ‖σ.adicCompletionExtension p x‖₊ ≤ ‖σ.adicCompletionExtension p y‖₊ ↔ v x ≤ v y
    exact NNReal.coe_le_coe.symm.trans (σ.norm_adicCompletionExtension_le_iff p x y)

/-- The extension of `σ` to the completion of `E` at the prime `New.placeOfEmb σ`, chosen by
`New.exists_placeOfEmb_extension`: continuous, extending `σ`, with values in `ℚ_p(σ E)`. -/
def placeOfEmbExtension : LocField (placeOfEmb σ) →+* F := (exists_placeOfEmb_extension σ).choose

lemma continuous_placeOfEmbExtension : Continuous (placeOfEmbExtension σ) :=
  (exists_placeOfEmb_extension σ).choose_spec.1

/-- The norm valuation of `F` pulled back along `New.placeOfEmbExtension σ` is equivalent to the
valuation `Valued.v` of the completion at `New.placeOfEmb σ`. -/
lemma valuation_comap_placeOfEmbExtension_isEquiv :
    (valuation.comap (placeOfEmbExtension σ)).IsEquiv Valued.v :=
  let ⟨_, _, _, h_equiv⟩ := (exists_placeOfEmb_extension σ).choose_spec
  h_equiv

/-- The extension of `σ` to the finite adeles of `E`: take the component at the prime
`New.placeOfEmb σ`, then apply `New.placeOfEmbExtension σ`. -/
def adeleExtension : 𝔸f E →+* F :=
  (placeOfEmbExtension σ).comp (evalAt (placeOfEmb σ))

@[simp]
lemma adeleExtension_algebraMap (x : E) : adeleExtension σ x = σ x :=
  let ⟨_, h_ext, _⟩ := (exists_placeOfEmb_extension σ).choose_spec
  h_ext x

@[fun_prop]
lemma continuous_adeleExtension : Continuous (adeleExtension σ) :=
  (continuous_placeOfEmbExtension σ).comp (by fun_prop)

/-- Two finite adeles `x` and `y` have images of the same norm under the extension of `σ`
exactly when their components at the prime `New.placeOfEmb σ` have the same valuation. -/
lemma norm_adeleExtension_eq_iff {x : 𝔸f E} (y : 𝔸f E) :
    ‖adeleExtension σ x‖ = ‖adeleExtension σ y‖ ↔ v (x (placeOfEmb σ)) = v (y (placeOfEmb σ)) :=
  -- Equal norms are equal values of the valuation `‖placeOfEmbExtension σ ·‖₊`.
  coe_inj.trans (valuation_comap_placeOfEmbExtension_isEquiv σ).eq_iff

/-- The extension of `σ` sends every finite adele `x` that is integral at all primes to an element
of norm at most one. -/
lemma norm_adeleExtension_le_one {x : 𝔸f E} (hx : x ∈ Ô E) : ‖adeleExtension σ x‖ ≤ 1 :=
  (valuation_comap_placeOfEmbExtension_isEquiv σ).le_one_iff_le_one.mpr
    (mem_Ô.mp hx (placeOfEmb σ))

variable [IsCMField E]

/-! ### Compatibility with complex conjugation -/

/-- For a CM field `E`, the prime induced by `σ` composed with complex conjugation is the complex
conjugate of the prime induced by `σ`. -/
lemma placeOfEmb_comp_star : placeOfEmb (σ.comp conj) = star (placeOfEmb σ) := by
  -- An integer `x` lies in either prime exactly when `‖σ (star x)‖ < 1`.
  ext x
  rw [mem_placeOfEmb, mem_star_place, mem_placeOfEmb, coe_star_ringOfIntegers]
  rfl

/-- For a CM field `E`, applying the extension of `σ` to the complex conjugate of a finite adele
gives the extension of `σ` composed with complex conjugation. -/
lemma adeleExtension_star :
    ∀ x : 𝔸f E, adeleExtension σ (star x) = adeleExtension (σ.comp conj) x :=
  -- Both sides are continuous and agree on `E`, which is dense in the finite adeles.
  denseRange_algebraMap_finAdele.eq fun a ↦ by
    rw [star_algebraMap_finAdele, adeleExtension_algebraMap, adeleExtension_algebraMap]
    rfl

/-- Evaluating the finite idele `y * star y⁻¹` at `σ` gives the value of `y` at `σ` divided by
its value at the conjugate embedding. -/
lemma adeleExtension_mul_star_inv (y : (𝔸f E)ˣ) :
    adeleExtension σ (y.val * star (y⁻¹).val) =
      adeleExtension σ y.val / adeleExtension (σ.comp conj) y.val := by
  -- The conjugate embedding reads `y` at the conjugate prime.
  have h_star : adeleExtension σ (star (y⁻¹).val) = (adeleExtension (σ.comp conj) y.val)⁻¹ := by
    rw [adeleExtension_star, map_units_inv]
  rw [map_mul, h_star, div_eq_mul_inv]

/-- The embedding `x ↦ ι (Φ v (conj x))` of `E` into `F`, for `ι : ℂ →+* F` and an infinite
place `v` with chosen complex embedding `Φ v`. -/
abbrev weightEmbedding {E : Type*} [Field E] [CMType E]
    (ι : ℂ →+* F) (v : InfinitePlace E) : E →+* F :=
  (ι.comp (Φ v)).comp (starRingEnd E)

/-- Composing `ι` with the conjugate of the chosen complex embedding gives the weight embedding. -/
lemma comp_star_Φ_eq_weightEmbedding {K L : Type*} [Field K] [CMType K] [NormedField L]
    (ι : ℂ →+* L) (w : InfinitePlace K) :
    ι.comp (star (Φ w)) = weightEmbedding ι w :=
  congrArg ι.comp (IsCMField.isConj_complexConj K (Φ w))

end New

end PadicEmbedding

/-!
## The formula efg = n for Galois extensions of number fields

`New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg` restates Mathlib's formula
`g * (e * f) = [L : K]` for a finite place `w` of a Galois extension `L / K` of number fields,
counting places (`New.FinPlace`) over `w.below K` instead of prime ideals.
-/

section EfgFormula

open NumberField IsDedekindDomain HeightOneSpectrum Ideal New

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]

/-- The place `w` of `L` lies over the place of `K` below it. -/
instance (w : FinPlace L) : w.asIdeal.LiesOver (w.below K).asIdeal := ⟨rfl⟩

/-- The finite places of `L` above `v` count the prime ideals of `𝓞 L` over the ideal of `v`. -/
lemma New.FinPlace.ncard_above_eq_ncard_primesOver (v : FinPlace K) :
    {u : FinPlace L | u.below K = v}.ncard = (v.asIdeal.primesOver (𝓞 L)).ncard := by
  have h_iff (u : FinPlace L) :
      u.below K = v ↔ u.asIdeal ∣ v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [← liesOver_iff_dvd_map u.isPrime.ne_top]
    refine ⟨fun hu ↦ ?_, fun hu ↦ asIdeal_injective hu.over.symm⟩
    rw [← hu]
    infer_instance
  exact Set.ncard_congr' ((Equiv.subtypeEquivRight h_iff).trans (equivPrimesOver _ (ne_bot _)))

variable [IsGalois K L] (w : FinPlace L)

/-- For a Galois extension `L / K` of number fields and a finite place `w` of `L`: the number of
places of `L` over the place of `K` below `w`, times the ramification index and the inertia
degree of `w`, is `[L : K]`.

This is a special case of [Milne, *Algebraic Number Theory*
(Theorem 3.34, (11), p. 59)][milne-ant2020]. -/
lemma New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg :
    {u : FinPlace L | u.below K = w.below K}.ncard *
        (w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K)) =
      Module.finrank K L := by
  -- The primes over `w.below K` all have the ramification index and inertia degree of `w`.
  rw [ncard_above_eq_ncard_primesOver, ← IsGalois.card_aut_eq_finrank,
    ← (w.below K).asIdeal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (𝓞 L),
    ramificationIdxIn_eq_ramificationIdx _ w Gal(L/K), inertiaDegIn_eq_inertiaDeg _ w Gal(L/K)]

end EfgFormula

end
