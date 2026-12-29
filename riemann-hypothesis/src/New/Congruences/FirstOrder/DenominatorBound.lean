module

public import New.Congruences.FirstOrder.TaylorWilesRootChains
import Mathlib.Analysis.InnerProductSpace.Semisimple
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import Lib.GaloisRep.Main.ThetaLift
import Lib.PadicComparison.ToricTower
import New.Congruences.FirstOrder.AuxiliaryPrimeTie
import New.Congruences.FirstOrder.HeckeStrings
import New.Congruences.FirstOrder.RibetElement
import New.Congruences.GaloisRepresentations.BaseLevelOfLabel

/-!
# The bound for denominators

The bound that Ribet's method gives for the denominator of the orthogonal projection to `Z`: an
operator on `Z`, with eigenvalues of bounded valuation, takes the projection of every integral form
orthogonal to the false lifts to an integral form. `O` is a descent pair of hermitian spaces of
ranks `r < n` (`New.DescentPair`). `Z` is a subspace of its forms spanned by vectors in the ranges
of the idempotents `New.Selmer.typeProjection O c` of types `c` in lift setting.

The operator bound is not a scalar denominator bound: it controls the determinant by
bounding the valuations of eigenvalues. The factor `D.chosenGroupOrder` is used to clear
stabilizer denominators in the pairing with integral forms, after projection integrality
has been established. Both properties are needed in `DenominatorLe`.

The *chain* at a place of norm `q` is `∏ (X - q ^ i)`, `i < t'`, with `t' = O.rankDiff`.
The cyclotomic-character generator lemmas, the weak-lift predicates (`New.Selmer.IsWeakLift`,
`New.Selmer.IsNonzeroIn`, `New.Selmer.IsLiftWithTwistedLattice`), `New.Selmer.liftValuationBound`,
and the Taylor-Wiles place selection (`New.Selmer.exists_taylorWilesPlaces_hasRootChain`) live in
`New.Congruences.FirstOrder.TaylorWilesRootChains` and are re-exported here.

* `New.Selmer.typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts`: a form orthogonal
  to the false lifts differs from its projection to `Z`, in each type, only outside the weak lifts.
* `New.Selmer.exists_operator_ellVal_le_liftValuationBound`: the bound for denominators. An operator
  on `Z` has eigenvalues of valuation at most
  `New.Selmer.liftValuationBound` and takes projections of integral forms orthogonal to the false
  lifts to integral forms.
* `New.Selmer.denominatorLe_clearingBound`: if `Z` is spanned by lifts whose twisted main summands
  have small Selmer groups with divisible coefficients (`New.Selmer.IsLiftGenerator`), then
  `New.Selmer.DenominatorLe` holds with exponent `β log ℓ`, where
  `β = New.Selmer.clearingBound D ℓ`. Its operator is `D.chosenGroupOrder` times that of
  `exists_operator_ellVal_le_liftValuationBound` (`New.Selmer.exists_operator_det_clearingBound`).

Notions from other files:
* `New.Selmer.AbsGal`: the absolute Galois group of the CM field `D.E` of the data `D`.
* `New.Data.chosenGroupOrder`: the product, over the chosen places above `D.levelPrime 0` and
  `D.levelPrime 1`, of the orders of the groups `GL (D.r * D.t)` over the residue fields.
* `New.Patching.Isotypic`: a system, that is the space of forms with given Hecke eigenvalues at
  almost all places. `B.Eigensystem L` is the set of systems that contain a nonzero form of level
  `L` over the base data `B`; the base level is `L = ![]`.
* `New.Selmer.normalizedRep`: the twist of a Galois representation by the character
  `normalizingAvatar O`.
* `New.Selmer.IsAuxTwist`: the character is anticyclotomic, its modulus avoids the given places and
  its ramification has bounded valuation.

## Relation to the literature

For a twist with short Selmer groups, an operator of bounded ℓ-adic valuation clears the denominator
of the projection to theta lifts on integral forms orthogonal to the false lifts. The bound counts
local losses, class number, level, odd classes and congruences between the characters; the orders of
the even classes, where Vandiver's conjecture lives, do not enter. Ribet-type bounds, Taylor–Wiles
primes in the residually reducible case and the mass formula case are treated in the following
works. Related work: Dasgupta–Kakde–Silliman–Wang, The residually indistinguishable case of Ribet's
method for GL2, 2023; Dotto–Thorne, Modularity of residually reducible representations of rank 2,
2026; Martin–Wakatsuki, Mass formulas and Eisenstein congruences in higher rank, 2024.
-/

@[expose] public section

namespace New.Selmer

open Polynomial Fintype Module Filter Patching Isotypic Real LinearMap LevelPlaces.LevelForm
  Submodule IsLiftSetting NeZero OddPart PadicInt Units


/-- A continuous representation of a compact group over `ℚ̄_ℓ` keeps a lattice, so its
characteristic polynomials have integral coefficients. -/
lemma norm_charpoly_coeff_le_one_of_continuous {ℓ : ℕ} [ThePrime ℓ] {G n : Type} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Fintype n] [DecidableEq n]
    {ρ : G →* GL n (PadicAlgCl ℓ)} (hρ : Continuous ρ) (g : G) (i : ℕ) :
    ‖(ρ g).val.charpoly.coeff i‖ ≤ 1 := by
  obtain ⟨O, u, hu⟩ : ∃ (O : CoeffRing ℓ) (u : G →* Matrix n n O), IsLatticeIn ρ u :=
    (eventually_exists_isLatticeIn hρ).exists
  simp [hu.charpoly_eq_map]

/-- Let `u x g` be matrices over `ℚ̄_ℓ` with integral characteristic polynomials, and suppose that
for each `x` some `u x g` does not have the eigenvalue `1`. Then for each `x` there is `elt x` such
that `det (1 - u x (elt x))` is a nonzero element `value x` of the valuation ring of `ℚ̄_ℓ`. -/
lemma exists_det_one_sub_ne_zero {ℓ : ℕ} [ThePrime ℓ] {Y G n : Type} [Fintype n] [DecidableEq n]
    (u : Y → G → Matrix n n (PadicAlgCl ℓ))
    (h_int : ∀ (x : Y) (g : G) (i : ℕ), ‖(u x g).charpoly.coeff i‖ ≤ 1)
    (h_reg : ∀ x : Y, ∃ g : G, ¬(u x g).charpoly.IsRoot 1) :
    ∃ (elt : Y → G) (value : Y → EllAdicIntegers),
      (∀ x : Y, algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value x) = (1 - u x (elt x)).det) ∧
      ∀ x : Y, value x ≠ 0 := by
  have h_eval (M : Matrix n n (PadicAlgCl ℓ)) : (1 - M).det = M.charpoly.eval 1 := by
    rw [Matrix.eval_charpoly, map_one]
  have h_exists (x : Y) : ∃ g : G, (1 - u x g).det ≠ 0 := by
    simpa only [h_eval, Polynomial.IsRoot.def] using h_reg x
  choose elt h_elt using h_exists
  have h_mem (x : Y) : (1 - u x (elt x)).det ∈ intQpBar ℓ := by
    rw [h_eval, Polynomial.eval_eq_sum_range]
    have h_coeff (i : ℕ) : (u x (elt x)).charpoly.coeff i ∈ intQpBar ℓ := h_int x (elt x) i
    exact sum_mem fun i _ ↦ mul_mem (h_coeff i) (pow_mem (one_mem _) i)
  let value (x : Y) : EllAdicIntegers := ⟨(1 - u x (elt x)).det, h_mem x⟩
  have h_value (x : Y) :
      algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value x) = (1 - u x (elt x)).det := rfl
  refine ⟨elt, value, h_value, fun x h_zero ↦ h_elt x ?_⟩
  rw [← h_value, h_zero, map_zero]

/-- Let `u x g` be matrices over `ℚ̄_ℓ` with integral characteristic polynomials, `x` in a finite
type. There are finitely many elements `elt k` and nonzero elements `value k` of the valuation ring
of `ℚ̄_ℓ` such that the product of the `value k - det (1 - u x (elt k))` vanishes at every `x` for
which some `u x g` does not have the eigenvalue `1`. -/
lemma exists_prod_sub_det_one_sub_eq_zero {ℓ : ℕ} [ThePrime ℓ] {Y G n : Type} [Finite Y] [Fintype n]
    [DecidableEq n] (u : Y → G → Matrix n n (PadicAlgCl ℓ))
    (h_int : ∀ (x : Y) (g : G) (i : ℕ), ‖(u x g).charpoly.coeff i‖ ≤ 1) :
    ∃ (K : Type) (_ : Fintype K) (elt : K → G) (value : K → EllAdicIntegers),
      (∀ k : K, value k ≠ 0) ∧
      ∀ x : Y, (∃ g : G, ¬(u x g).charpoly.IsRoot 1) →
        ∏ k : K,
          (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value k) - (1 - u x (elt k)).det) = 0 := by
  -- One factor for each such `x`.
  let Reg : Type := {x : Y // ∃ g : G, ¬(u x g).charpoly.IsRoot 1}
  obtain ⟨elt, value, h_value, h_ne⟩ : ∃ (elt : Reg → G) (value : Reg → EllAdicIntegers),
      (∀ x : Reg,
        algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value x) = (1 - u x.val (elt x)).det) ∧
      ∀ x : Reg, value x ≠ 0 :=
    exists_det_one_sub_ne_zero (fun (x : Reg) (g : G) ↦ u x.val g) (fun x ↦ h_int x.val)
      fun x ↦ x.prop
  refine ⟨Reg, Fintype.ofFinite Reg, elt, value, h_ne, fun x hx ↦ ?_⟩
  exact Finset.prod_eq_zero (i := ⟨x, hx⟩) (by simp) (sub_eq_zero.2 (h_value ⟨x, hx⟩))

/-- A nonzero `ℓ`-adic integer divides a positive power of `ℓ`. -/
lemma exists_dvd_prime_pow_succ {ℓ : ℕ} [ThePrime ℓ] {b : EllAdicIntegers} (hb : b.val ≠ 0) :
    ∃ ν : ℕ, b ∣ (ℓ : EllAdicIntegers) ^ (ν + 1) := by
  have h_finite : ellVal (ℓ := ℓ) b.val ≠ ⊤ := by simpa [ellVal] using hb
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ellVal (ℓ := ℓ) b.val < ν := ENNReal.exists_nat_gt h_finite
  have coe_eq (a : EllAdicIntegers) : a.val = algebraMap EllAdicIntegers (PadicAlgCl ℓ) a := rfl
  exact ⟨ν, dvd_iff_ellVal_le.mpr (hν.le.trans (by simp [coe_eq]))⟩

section LiftSpan

variable {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]

/-- The character `normalizingAvatar O` is unramified away from `ℓ`, so it is trivial at the tame
generator of a place `A` over `w ∤ ℓ`. -/
lemma normalizingAvatar_tameGenerator {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    (O : DescentPair D.E r n) {w : FinPlace D.E} {A : ClosurePlace} (hA : IsPlaceOver A w)
    (hw : ↑ℓ ∉ w.asIdeal) :
    (normalizingAvatar O hA.tameGenerator : PadicAlgCl ℓ) = 1 := by
  rw [normalizingAvatar_eq_of_isFrob_inv hA hw 0 (inv_mem hA.tameGenerator.prop), pow_zero]

/-- There is a common Ribet element for a finite family `sys` of systems, with normalised Galois
representations `N x`. Assume the following. The types `c` form a lift setting for `O` and the twist
`ϑ`, whose ramification is at most `ram`. The places `w j`, with tame generators `tame j` and
Frobenius elements `φ j`, form a triangle (`IsPrimeTriangle`) with bounds `D.halfGap * h` and
`D.halfGap ^ 22 * h`, where `h` is at most the valuation of `D.chosenGroupOrder`, the product of the
orders of general linear groups over the chosen residue fields. Each `N x` has the weights `wt` and
the type made from `c` and `O.rankDiff` eigenvalues `1` (`IsRepOfType`), and
`(N x g - ϑ.invAvatar g) (N x g - 1) = 0` on inertia above `ϑ.Q` and its conjugate. Each system in
`𝓧` lifts a row with a twisted lattice, and for `sys x₀` the Selmer length of the twisted row is at
most the finite `sel` (`IsLiftWithTwistedLattice`). The module `𝒥` holds `ℓ ^ ν` times all traces of
the `N x`, and the traces of the relations, with polynomials `e j` of value `1` at `1`, that tie
`tame j` to `φ j` (`IsTraceIdeal`). Then one family `f` of polynomials in the `X j` multiplies every
family `x ↦ det (1 - N x g)` into `𝒥`, has on `𝓧` no monomial properly dividing `∏ X j`, and has at
`x₀` a coefficient `d` of `∏ X j` with `D.chosenGroupOrder ^ 2 * d` of valuation at most
`liftValuationBound ℓ O ram sel`. -/
lemma exists_isCommonRibetElement_ellVal_le {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n] {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : IsLiftSetting O c ϑ)
    {ram : ENNReal} (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    {J : Type} [Fintype J] [LinearOrder J] {ν h : ℕ} {w : J → FinPlace D.E} {tame φ : J → AbsGal D}
    {exponent : J →o {e : Fin O.rankDiff // 0 < (e : ℕ)}} {g₀ : AbsGal D}
    (h_le : h ≤ padicValNat ℓ D.chosenGroupOrder)
    (h_tri : IsPrimeTriangle ν w tame φ g₀ O.rankDiff exponent (D.halfGap * h) (D.halfGap ^ 22 * h))
    {Y : Type} [Fintype Y] {sys : Y → Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    {wt : (D.E →+* ℂ) → Multiset ℤ}
    (h_isRepOfType : ∀ x : Y, IsRepOfType O O.rankDiff wt
      (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
      (Set.conjClosure ϑ.Q ∪ (Set.range w).conjClosure) (normalizedRep O (sys x).galRep))
    (h_quad : ∀ x : Y, ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
      ((normalizedRep O (sys x).galRep g).val - ϑ.invAvatar g • 1) *
        ((normalizedRep O (sys x).galRep g).val - 1) = 0)
    {𝓧 : Set (Isotypic (stdSpace D.E n) (O.columnCount, O.detExp))} (x₀ : sys ⁻¹' 𝓧) {sel : ENNReal}
    (h_lift : ∀ x ∈ 𝓧, IsLiftWithTwistedLattice O ϑ sel (sys x₀) x)
    (h_sel_ne_top : sel ≠ ⊤) {S : Subalgebra EllAdicIntegers (Y → MvPolynomial J (PadicAlgCl ℓ))}
    {𝒥 : Submodule S (Y → MvPolynomial J (PadicAlgCl ℓ))} {e : J → EllAdicIntegers[X]}
    (h𝒥 : IsTraceIdeal 𝒥 (fun (x : Y) (g : AbsGal D) ↦ (normalizedRep O (sys x).galRep g).val)
      (ℓ ^ ν : EllAdicIntegers) tame φ (fun j : J ↦ j) e)
    (he : ∀ j : J, (e j).eval 1 = 1) :
    ∃ d : PadicAlgCl ℓ,
      IsCommonRibetElement 𝒥
        (fun (g : AbsGal D) (x : Y) ↦ (1 - (normalizedRep O (sys x).galRep g).val).det) x₀ d ∧
      ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * d) ≤ liftValuationBound ℓ O ram sel := by
  choose jumps R hR h_trace γ h_lattice h_selmer using
    fun x : sys ⁻¹' 𝓧 ↦ h_lift (sys x) x.prop
  obtain ⟨d, hd, hd_le⟩ :=
    ribet_columns hc hϑ h_le h_tri h_isRepOfType h_quad hR h_trace h_lattice h𝒥 he
    x₀ (h_selmer x₀ rfl) h_sel_ne_top
  refine ⟨d, hd, ?_⟩
  calc ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * d)
      ≤ ellVal ((D.chosenGroupOrder : PadicAlgCl ℓ) ^ 2) + ellVal d := ellVal_mul_le
    _ = ellVal d + 2 * padicValNat ℓ D.chosenGroupOrder := by
        rw [ellVal_pow, ellVal_natCast (NeZero.ne _), add_comm, Nat.cast_ofNat]
    _ ≤ liftValuationBound ℓ O ram sel := hd_le

/-- The operator at a base system `x₀ ∈ 𝓧`. Let the types `c` form a lift setting for the pair `O`
and the twist `ϑ`, of ramification at most `ram`. Let each system in `𝓧` lift a row with a twisted
lattice, the Selmer length for `x₀` being at most the finite `sel`. Let `B` be base data. At every
level made of places outside `badPlaces D ℓ`, let each system of `B` have as normalised
representation `N x` one of the weights `wt` and the type made from `c` (`IsRepOfType`), with
`(N x g - ϑ.invAvatar g) (N x g - 1)` zero on inertia above `ϑ.Q` and its conjugate. Then at some
level `L` there are eigenvalues `s` such that: (a) `D.chosenGroupOrder ^ 2 * s x₀` has valuation at
most `liftValuationBound ℓ O ram sel = sel + 2 * O.rankDiff * ram + card r * localDefectBound D
ℓ + denominatorError D ℓ`; (b) if `l` and `y` are forms of base level, `D.chosenGroupOrder • l` is
integral, `y` is supported on `𝓧` and `l`, `y` have the same components outside the base systems
that are not weak lifts (weak lift: all characteristic polynomials have the root `1`), then
`D.chosenGroupOrder • D.chosenGroupOrder • B.diagOp s y` is integral. Here `B.diagOp s` scales each
system `x` by `s x`, and `D.chosenGroupOrder` is the product of the orders of general linear groups
over the chosen residue fields. -/
lemma exists_ellVal_le_and_diagOp_mem_ellIntegralForms {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] [Nonempty n] {O : DescentPair D.E r n} {ϑ : D.Twist}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : IsLiftSetting O c ϑ)
    {ram : ENNReal} (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    {𝓧 : Set (Isotypic (stdSpace D.E n) (O.columnCount, O.detExp))} {sel : ENNReal}
    {x₀ : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    (h_lift : ∀ x ∈ 𝓧, IsLiftWithTwistedLattice O ϑ sel x₀ x)
    (h_sel_ne_top : sel ≠ ⊤) {wt : (D.E →+* ℂ) → Multiset ℤ}
    (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder)
    (h_isRepOfType : ∀ (K : Type) [Finite K] (u : K → FinPlace D.E),
      (∀ k : K, u k ∉ badPlaces D ℓ) →
      ∀ x ∈ B.Eigensystem u, IsRepOfType O O.rankDiff wt
        (fun i : O.ChosenIndex ↦ scaledTypePoly O c i * (X - 1) ^ O.rankDiff)
        (Set.conjClosure ϑ.Q ∪ (Set.range u).conjClosure) (normalizedRep O x.galRep))
    (h_quad : ∀ (K : Type) [Finite K] (u : K → FinPlace D.E), (∀ k : K, u k ∉ badPlaces D ℓ) →
      ∀ x ∈ B.Eigensystem u, ∀ g ∈ inertiaAbove (Set.conjClosure ϑ.Q),
        ((normalizedRep O x.galRep g).val - ϑ.invAvatar g • 1) *
          ((normalizedRep O x.galRep g).val - 1) = 0)
    (hx₀ : x₀ ∈ 𝓧) (hx₀B : x₀ ∈ B.Eigensystem ![]) :
    ∃ J : Type, ∃ (_ : Finite J) (L : J → FinPlace D.E) (s : B.Eigensystem L → PadicAlgCl ℓ),
      -- (a)
      (∀ x : B.Eigensystem L, x.val = x₀ →
        ellVal (ℓ := ℓ) (D.chosenGroupOrder ^ 2 * s x) ≤ liftValuationBound ℓ O ram sel) ∧
      -- (b)
      ∀ l ∈ B.formsOfLevel ![], D.chosenGroupOrder • l ∈ BaseLevel.ellIntegralForms →
        ∀ y ∈ B.formsOfLevel ![],
        (∀ s₁ : B.Eigensystem L → PadicAlgCl ℓ,
          (∀ x : B.Eigensystem L, x.val ∈ 𝓧 → s₁ x = 0) → B.diagOp s₁ y = 0) →
        (∀ s₁ : B.Eigensystem L → PadicAlgCl ℓ,
          (∀ x : B.Eigensystem L, x.val ∈ B.Eigensystem ![] → ¬IsWeakLift O x.val → s₁ x = 0) →
          B.diagOp s₁ l = B.diagOp s₁ y) →
        D.chosenGroupOrder • D.chosenGroupOrder • B.diagOp s y ∈ BaseLevel.ellIntegralForms := by
  -- Apply `exists_diagOp_mem_ellIntegralForms` to the functions `δ g x = det (1 - N x g)` and the
  -- product `δ₀ = ∏ k, (value k - δ (elt k))`, which vanishes at the base systems that are not weak
  -- lifts.
  let N (x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) : GalRep ℓ D.E n :=
    normalizedRep O x.galRep
  have h_int {K : Type} [Finite K] {u : K → FinPlace D.E} (hu : ∀ k : K, u k ∉ badPlaces D ℓ)
      (x : B.Eigensystem u) (g : Gal(Ω/D.E)) (i : ℕ) : ‖(N x g).val.charpoly.coeff i‖ ≤ 1 :=
    norm_charpoly_coeff_le_one_of_continuous (h_isRepOfType K u hu x x.prop).continuous g i
  have h_int_base : ∀ (x : B.Eigensystem ![]) (g : Gal(Ω/D.E)) (i : ℕ),
      ‖(N x g).val.charpoly.coeff i‖ ≤ 1 := h_int (by simp)
  obtain ⟨K, _, elt, value, h_value_ne, h_factor⟩ :
      ∃ (K : Type) (_ : Fintype K) (elt : K → Gal(Ω/D.E)) (value : K → EllAdicIntegers),
        (∀ k : K, value k ≠ 0) ∧ ∀ x : B.Eigensystem ![], ¬IsWeakLift O x.val →
          ∏ k : K, (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value k) -
            (1 - (N x (elt k)).val).det) = 0 := by
    simpa only [IsWeakLift, not_forall] using
      exists_prod_sub_det_one_sub_eq_zero (fun (x : B.Eigensystem ![]) g ↦ (N x g).val) h_int_base
  -- A triangle of places of level `ℓ ^ (ν + 1)`, a power that the constant `bound` divides.
  choose h h_le h_small g₁ hg₁_gen hg₁_dvd using exists_cyclotomicChar_pow_sub_one_dvd D ℓ
  choose τ₀ R₀ hR₀ h_trace₀ _ using h_lift x₀ hx₀
  choose J _ _ exponent h_places using
    exists_taylorWilesPlaces_hasRootChain hc hϑ B h_int_base hR₀ h_trace₀ h_small hg₁_gen hg₁_dvd
  let bound : EllAdicIntegers := (2 * (card n).factorial : ℕ) *
    ((∏ k : K, value k) * D.chosenGroupOrder ^ 2) ^ (card J + 1)
  have h_bound_ne : bound.val ≠ 0 := by
    have coe_eq (a : EllAdicIntegers) : a.val = algebraMap EllAdicIntegers (PadicAlgCl ℓ) a := rfl
    have h_prod : ∏ k : K, (value k).val ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun k _ h_zero ↦ h_value_ne k (Subtype.ext h_zero)
    simpa [bound, NeZero.ne, coe_eq, map_ofNat] using h_prod
  choose ν h_dvd using exists_dvd_prime_pow_succ h_bound_ne
  choose Q h_tri h_good h_offLevel e he h_string using h_places (ν + 1) ν.succ_pos
  -- `N x` is the twist of `x.galRep` by `normalizingAvatar O`, which is continuous, so integral.
  let a : AbsGal D →* EllAdicIntegers :=
    ((coeHom (PadicAlgCl ℓ)).comp (normalizingAvatar O)).codRestrict (intQpBar ℓ)
      fun g ↦ (ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace
        ⟨normalizingAvatar O, (by fun_prop : Continuous (normalizingAvatar O))⟩ g).le
  have h_twist : BaseLevel.IsGalRepTwist N a := fun _ _ ↦ rfl
  have h_tame (j : J) : a (Q.frobData j).isPlaceOver.tameGenerator = 1 := by
    obtain ⟨h_notMem, -⟩ := h_tri.isTameGeneratorFamily j
    exact Subtype.ext (normalizingAvatar_tameGenerator O (Q.frobData j).isPlaceOver h_notMem)
  have hx₀Q : x₀ ∈ B.Eigensystem Q.place := by
    obtain ⟨f, ⟨hf_sys, hf_level⟩, hf_ne⟩ := hx₀B
    exact ⟨f, ⟨hf_sys, B.formsOfLevel_base_le Q.place hf_level⟩, hf_ne⟩
  let 𝓨 : Set (B.Eigensystem Q.place) := Subtype.val ⁻¹' 𝓧
  let x₁ : 𝓨 := ⟨⟨x₀, hx₀Q⟩, hx₀⟩
  -- A base system at which `δ₀` does not vanish is a weak lift.
  have h_string' (j : J) (x : B.Eigensystem Q.place) (hx : x.val ∈ B.Eigensystem ![])
      (h_ne : ∏ k : K, (algebraMap EllAdicIntegers (PadicAlgCl ℓ) (value k) -
        (1 - (N x (elt k)).val).det) ≠ 0)
      (h_cong : BaseLevel.IsCongruent N x.val x₀) :
      HasRootChain (x.val.heckePolyAt (Q.place j)) ((e j).map (algebraMap EllAdicIntegers ℂ))
        (Q.place j).q (algebraMap EllAdicIntegers ℂ (a (Q.frobData j).frob))⁻¹ O.rankDiff :=
    h_string j ⟨x, hx⟩ h_cong (not_not.1 (mt (h_factor ⟨x, hx⟩) h_ne))
  have h_rankDiff : O.rankDiff ≠ 0 := by simpa [Nat.sub_eq_zero_iff_le] using O.rank_lt
  obtain ⟨s, h_val, h_op⟩ := B.exists_diagOp_mem_ellIntegralForms Q h_offLevel h_twist h_tame
    (fun (g : Gal(Ω/D.E)) (x : B.Eigensystem Q.place) ↦ (1 - (N x.val g).val).det) elt value 𝓨 x₁ e
    h_rankDiff (h_int h_good) h_string' h_dvd
    (m := D.chosenGroupOrder ^ 2) (bound := liftValuationBound ℓ O ram sel) fun _ _ h𝒥 ↦
      exists_isCommonRibetElement_ellVal_le hc hϑ h_le h_tri (𝓧 := 𝓧)
        (sys := fun x : B.Eigensystem Q.place ↦ x.val)
        (fun x ↦ h_isRepOfType J Q.place h_good x x.prop)
        (fun x ↦ h_quad J Q.place h_good x x.prop) x₁ h_lift h_sel_ne_top h𝒥 he
  refine ⟨J, inferInstance, Q.place, s, fun x hx ↦ ?_, fun l hl hl_int y hy h_supp h_agree ↦ ?_⟩
  · obtain rfl : x = x₁ := Subtype.ext hx
    exact h_val
  · refine h_op l hl D.chosenGroupOrder hl_int y hy h_supp fun s' hs' ↦ ?_
    exact h_agree s' fun x hx h_not_weak ↦ hs' x (h_factor ⟨x, hx⟩ h_not_weak)

/-- There is a split place `w`, off the places of `O` and their conjugates, at which the Hecke
polynomial operator, evaluated at the number `O.liftHeckeRoot w` (the inverse of the largest root
`υ q ^ (O.rankDiff - 1)` of the chain that a theta lift has in its Hecke polynomial, with `q` the
norm of `w` and `υ` the Frobenius value of `O.charW`), kills every nonzero form `v` of base level
that lies in a system `x` which is a weak lift: at every Galois element the characteristic
polynomial of the normalised representation of `x` has the root `1`. -/
lemma exists_heckePolyOnForms_eq_zero {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n] {O : DescentPair D.E r n}
    (B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder) :
    ∃ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure),
      ∀ (x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) (v : O.FormV),
      v.toSmoothForm ∈ x.val ⊓ B.formsOfLevel ![] →
      v.toSmoothForm ≠ 0 →
      IsWeakLift O x →
      O.heckePolyOnForms hw hS (O.liftHeckeRoot w) v = 0 := by
  obtain ⟨w, ⟨-, -, hℓ, h_eigen⟩, hw, hS⟩ :
      ∃ w : FinPlace D.E, B.IsOffLevel (ℓ := ℓ) ![] w ∧ w.IsSplit ∧ w ∉ O.places.conjClosure :=
    ((B.eventually_isOffLevel (L := ![])).and_frequently
      (frequently_isSplit_notMem_places O)).exists
  refine ⟨w, hw, hS, fun x v hv hv₀ h_weak ↦ ?_⟩
  have h_hecke : HasHeckePolyAt (toSmoothForm v :
    Gf D.E n → WeylIndex n (O.columnCount, O.detExp).1 → ℂ) w hw
      (x.heckePolyAt w) :=
    hasHeckePolyAt_of_mem_eigenformsAt (h_eigen x ⟨v.toSmoothForm, hv, hv₀⟩ hv) hw
  -- The numbers `O.charW.frobValue r w * q ^ i`, `i < O.rankDiff`, are roots of the Hecke
  -- polynomial of `v` at `w`. The last of them is `(O.liftHeckeRoot w)⁻¹`, so the reversed
  -- polynomial, by which `O.heckePolyOnForms` acts, vanishes at `O.liftHeckeRoot w`.
  have h_root : (x.heckePolyAt w).IsRoot (O.charW.frobValue r w * w.q ^ (O.rankDiff - 1)) :=
    isRoot_hecke_chain (mem_inf.1 hv).1 hv₀ h_weak hℓ h_hecke (by simp [O.rank_lt])
  obtain ⟨h_fix, t, h_poly, ht⟩ := h_hecke
  have h_root_ne : O.charW.frobValue r w * w.q ^ (O.rankDiff - 1) ≠ 0 := by
    simp [w.ne_bot]
  have h_eval : heckePolyEval n w t (O.liftHeckeRoot w) = 0 := by
    rw [h_poly, IsRoot.def, eval_heckePoly w t h_root_ne] at h_root
    rw [DescentPair.liftHeckeRoot]
    exact (mul_eq_zero.1 h_root).resolve_left (pow_ne_zero _ h_root_ne)
  rw [O.heckePolyOnForms_eq_smul hw hS (hasHeckePolynomial_of_heckeSplit h_fix ht), h_eval,
    zero_smul]

/-- Let `typeProjection O c` be the action on forms of the idempotent of the tuple of types `c`,
with range in the image of the element `E` of the group algebra. Let `Z` be stable under it and
under the Hecke polynomial operators `O.heckePolyOnForms`, and let `y` be orthogonal to the false
lifts: the forms in `Zᗮ` and the image of `E` that, at some split place, the Hecke polynomial
operator at its lift Hecke root `O.liftHeckeRoot`, the value expected of a lift, kills. If at one
split place `w` this operator kills the nonzero isotypic forms in the range of `typeProjection O c`
that lie outside `M`, then `typeProjection O c` takes the component of `y` orthogonal to `Z` into
`M`. -/
lemma typeProjection_sub_starProjection_mem {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n] {O : DescentPair D.E r n}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z M : Submodule ℂ O.FormV} {y : O.FormV}
    (hZ_hecke : O.IsHeckeStable Z)
    (hZ_type : Z ∈ (typeProjection O c).invtSubmodule)
    (h_le : (typeProjection O c).range ≤ (O.groupAlgAction E).range)
    (hy : O.IsOrthogonalToFalseLifts E Zᗮ y)
    {w : FinPlace D.E} {hw : star w ≠ w} {hS : w ∉ O.places.conjClosure}
    (h_kill : ∀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp),
      ∀ v ∈ (typeProjection O c).range,
      IsNonzeroIn v x → v ∉ M → O.heckePolyOnForms hw hS (O.liftHeckeRoot w) v = 0) :
    typeProjection O c (y - Z.starProjection y) ∈ M := by
  -- Let `U` be the part of the range orthogonal to `Z`, and `K` the forms in `U` that the Hecke
  -- polynomial kills, which are false lifts. Then `U ⊓ Kᗮ ≤ M`, and the form lies in `U ⊓ Kᗮ`.
  let U : Submodule ℂ O.FormV := (typeProjection O c).range ⊓ Zᗮ
  let K : Submodule ℂ O.FormV := U ⊓ (O.heckePolyOnForms hw hS (O.liftHeckeRoot w)).ker
  have hU : O.IsHeckeStable U := fun u hu hu_off ξ ↦
    Sublattice.inf_mem (range_typeProjection_mem_invtSubmodule u hu hu_off ξ)
      (orthogonal_mem_invtSubmodule_heckePolyOnForms hZ_hecke u hu hu_off ξ)
  have hK : O.IsHeckeStable K := fun u hu hu_off ξ ↦ by
    refine Sublattice.inf_mem (hU u hu hu_off ξ) fun v ↦ ?_
    -- The operators at `u` and `w` commute.
    simp +contextual [O.heckePolyOnForms_comm hw]
  have h_inf_le : U ⊓ Kᗮ ≤ M := by
    refine le_of_isotypic_mem (fun u hu hu_off j ↦ Sublattice.inf_mem (hU u hu hu_off (j : ℕ))
      (orthogonal_mem_invtSubmodule_heckePolyOnForms hK u hu hu_off (j : ℕ))) ?_
    rintro x v ⟨⟨hv_range, hv_orth⟩, hv_perp⟩ ⟨hx_mem, hx_ne⟩
    -- An isotypic `v` outside `M` would lie in `K`, so be orthogonal to itself.
    by_contra hM
    have hvK : v ∈ K := ⟨⟨hv_range, hv_orth⟩, h_kill x v hv_range ⟨hx_mem, hx_ne⟩ hM⟩
    exact inner_self_ne_zero.2 (ne_zero_of_map hx_ne) (hv_perp v hvK)
  have h_mem_U : typeProjection O c (y - Z.starProjection y) ∈ U :=
    ⟨mem_range_self _ _,
      isSymmetric_typeProjection.orthogonalComplement_mem_invtSubmodule hZ_type (by simp)⟩
  refine h_inf_le ⟨h_mem_U, ?_⟩
  rintro u ⟨⟨hu_range, hu_orth⟩, hu_ker⟩
  -- `typeProjection O c` is symmetric and fixes `u`; both `y` and its projection to `Z` are
  -- orthogonal to the false lifts at `w`, among which is `u`.
  have h_test : y - Z.starProjection y ∈ (O.falseLiftsAt hw hS E Zᗮ)ᗮ :=
    sub_mem (hy w hw hS) (orthogonal_le inf_le_right (by simp))
  have hu_false : u ∈ O.falseLiftsAt hw hS E Zᗮ := ⟨⟨h_le hu_range, hu_ker⟩, hu_orth⟩
  rw [← isSymmetric_typeProjection, typeProjection_eq_self_of_mem_range hu_range, h_test u hu_false]

/-- A lift generator of `Z`: a form in `Z`, in the range of an apt projection inside the image of
`E`, that lifts a system with a main summand whose twist by `ϑ.invAvatar` has a Selmer group with
divisible coefficients of length at most `sel` (`HasDivisibleSelmerLengthLe`). -/
structure IsLiftGenerator (ϑ : D.Twist) {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n] (O : DescentPair D.E r n) (E : MonoidAlgebra ℂ (O.ChosenGL r))
    (Z : Submodule ℂ O.FormV) (sel : ENNReal) (y : O.FormV) : Prop where
  /-- The form lies in `Z`. -/
  mem : y ∈ Z
  /-- The form is in the range of `typeProjection O c` for a type `c` in lift setting, inside the
  image of `E`. -/
  exists_type : ∃ c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X],
    y ∈ (typeProjection O c).range ∧ IsLiftSetting O c ϑ ∧
    (typeProjection O c).range ≤ (O.groupAlgAction E).range
  /-- The form lifts a system with a main summand `R` for a pair `V` with
  `O.u1Char = V.u1Char * ϑ.toAutChar`, and the Selmer group with divisible coefficients of the
  twisted main summand has length at most `sel`. -/
  exists_hasLiftHeckePolynomial : ∃ z : FinPlace D.E → ℕ → ℂ, O.HasLiftHeckePolynomial y z ∧
    ∃ (R : GalRep ℓ D.E r) (V : DescentPair D.E r n),
      IsMainSummand V z R ∧ O.u1Char = V.u1Char * ϑ.toAutChar ∧
      ∃ γ : AbsGal D, HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ sel

/-- A lift generator for the bound `sel` on the length of its Selmer group is one for every larger
bound. -/
lemma IsLiftGenerator.mono {ϑ : D.Twist} {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n] {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {sel sel' : ENNReal} {y : O.FormV}
    (hy : IsLiftGenerator ϑ O E Z sel y) (h_le : sel ≤ sel') :
    IsLiftGenerator ϑ O E Z sel' y := by
  obtain ⟨z, hz, R, V, hR, hμ, γ, h_sel⟩ := hy.exists_hasLiftHeckePolynomial
  exact ⟨hy.mem, hy.exists_type, z, hz, R, V, hR, hμ, γ, h_sel.mono h_le⟩

/-- A lift (`O.HasLiftHeckePolynomial`: a form whose Hecke polynomials are those of the lift of some
eigenvalues `z`) is an eigenvector of every Hecke polynomial operator, so the span of a set of lifts
is Hecke-stable (`IsHeckeStable`). -/
lemma span_mem_invtSubmodule_heckePolyOnForms {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n] {O : DescentPair D.E r n}
    {S : Set O.FormV} (hS : ∀ y ∈ S, ∃ z : FinPlace D.E → ℕ → ℂ, O.HasLiftHeckePolynomial y z) :
    O.IsHeckeStable (span ℂ S) := by
  intro w hw hw_off ξ
  refine span_le.2 fun y hy ↦ ?_
  obtain ⟨z, hz⟩ : ∃ z : FinPlace D.E → ℕ → ℂ, O.HasLiftHeckePolynomial y z := hS y hy
  change O.heckePolyOnForms hw hw_off ξ y ∈ span ℂ S
  rw [O.heckePolyOnForms_eq_smul hw hw_off (hz w hw hw_off) ξ]
  exact smul_mem _ _ (subset_span hy)

/-- Let `v` be a lift generator (`IsLiftGenerator`) for the pair of hermitian spaces `O`: a form in
`Z`, in the range of `typeProjection O c'` for some tuple of types `c'` compatible with the twist
`ϑ` (a lift setting) and with this range in the image of `E`, that lifts Hecke eigenvalues of a
rank-`r` main summand whose twisted Selmer group has length at most `sel`. Then for every `c`,
either `typeProjection O c` kills `v`, or `v` lies in its range and is a nonzero form of some system
`x`, a space of forms with given Hecke eigenvalues. -/
lemma IsLiftGenerator.typeProjection_eq_zero_or_mem_range {ϑ : D.Twist} {r n : Type} [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV} {sel : ENNReal} {v : O.FormV}
    (hv : IsLiftGenerator ϑ O E Z sel v)
    (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    typeProjection O c v = 0 ∨
      v ∈ (typeProjection O c).range ∧
      ∃ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp), IsNonzeroIn v x := by
  classical
  refine or_iff_not_imp_left.2 fun h_ne ↦ ⟨?_, ?_⟩
  · obtain ⟨c', hc', -⟩ := hv.exists_type
    obtain rfl : c = c' := by
      by_contra h_label_ne
      have h_orth : typeProjection O c * typeProjection O c' = 0 := by
        rw [← map_mul, tupleIdem_orthogonal.ortho h_label_ne, map_zero]
      apply h_ne
      rw [← typeProjection_eq_self_of_mem_range hc', ← mul_apply_eq_comp, h_orth,
        LinearMap.zero_apply]
    exact hc'
  · -- Otherwise the line of `v` has no nonzero isotypic form, so it lies in the kernel.
    by_contra h_none
    obtain ⟨z, hz, -⟩ := hv.exists_hasLiftHeckePolynomial
    have h_lifts : ∀ y ∈ ({v} : Set O.FormV), ∃ z : FinPlace D.E → ℕ → ℂ,
      O.HasLiftHeckePolynomial y z := by
      rintro y rfl
      exact ⟨z, hz⟩
    have h_line : span ℂ {v} ≤ (typeProjection O c).ker := by
      refine le_of_isotypic_mem (fun w hw hS j ↦
        span_mem_invtSubmodule_heckePolyOnForms h_lifts w hw hS (j : ℕ)) ?_
      rintro x y hy ⟨hy_mem, hy_ne⟩
      obtain ⟨a, rfl⟩ : ∃ a : ℂ, a • v = y := mem_span_singleton.1 hy
      rw [map_smul] at hy_mem hy_ne
      obtain ⟨ha, hv_ne⟩ := smul_ne_zero_iff.1 hy_ne
      exact absurd ⟨x, (smul_mem_iff _ ha).1 hy_mem, hv_ne⟩ h_none
    exact h_ne (h_line (mem_span_singleton_self v))

/-- Let `v` be a lift generator (`IsLiftGenerator`): a form in `Z`, of a type forming a lift setting
for `ϑ` whose forms all lie in the image of `E`, that lifts Hecke eigenvalues with a main summand
whose twist has a Selmer group of length at most `sel`. Let `v` be a nonzero form of the system `x`.
Then `x` lifts an `r`-dimensional Galois representation `R` with the properties of a main summand
for weights `wt` (`IsMainSummandLike`): the trace of the normalised representation of `x` is that of
`R` twisted by `ϑ.invAvatar`, the avatar of `ϑ⁻¹`, plus the first `O.rankDiff` powers of the inverse
cyclotomic character (`HasLiftTrace`). For some Galois element `γ` that acts on a lattice in the
twist by the scalar `y`, the Selmer group with divisible coefficients of the twist, with auxiliary
places `ϑ.Q`, has length at most `sel`. -/
lemma IsLiftGenerator.exists_isMainSummandLike {ϑ : D.Twist} {r n : Type} [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV} {sel : ENNReal} {v : O.FormV}
    (hv : IsLiftGenerator ϑ O E Z sel v)
    {x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)} (hvx : IsNonzeroIn v x) :
    ∃ (wt : (D.E →+* ℂ) → Multiset ℤ) (R : GalRep ℓ D.E r),
      IsMainSummandLike (n := r) D O.rankDiff wt R ∧
      HasLiftTrace ϑ.invAvatar R O.rankDiff (normalizedRep O x.galRep) ∧
      ∃ γ : AbsGal D, HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ sel := by
  obtain ⟨z, hz, R, V, ⟨⟨τ, hR⟩, h_trace⟩, hμ, γ, h_sel⟩ := hv.exists_hasLiftHeckePolynomial
  have h_lift : HasLiftTrace ϑ.invAvatar R O.rankDiff (normalizedRep O x.galRep) :=
    h_trace hμ hz (isEigenform hvx.mem hvx.ne_zero) (attached_galRep hvx.mem hvx.ne_zero)
  -- `V.rankDiff` and `O.rankDiff` are both `card n - card r` by definition.
  have hR_O : IsMainSummandLike D O.rankDiff τ R := hR
  exact ⟨τ, R, hR_O, h_lift, γ, h_sel⟩

/-- The span of the lift generators (`IsLiftGenerator`) is Hecke-stable (`IsHeckeStable`): the
Hecke polynomial operators at the split places `w` such that neither `w` nor its conjugate lies in
`O.places` preserve it. The lift generators are the forms in `Z`, of a type compatible with the
twist `ϑ` (a lift setting) whose forms all lie in the image of `E`, that lift Hecke eigenvalues of a
rank-`r` main summand whose twist has a Selmer group of length at most `sel`. -/
lemma span_isLiftGenerator_mem_invtSubmodule_heckePolyOnForms {ϑ : D.Twist} {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV} {sel : ENNReal} :
    O.IsHeckeStable (span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}) := by
  refine span_mem_invtSubmodule_heckePolyOnForms fun y hy ↦ ?_
  obtain ⟨z, hz, -⟩ := IsLiftGenerator.exists_hasLiftHeckePolynomial hy
  exact ⟨z, hz⟩

/-- For every tuple `c` of types, the action `typeProjection O c` on forms of the idempotent of `c`
preserves the span of the lift generators (`IsLiftGenerator`): the forms in `Z`, of a type
compatible with the twist `ϑ` (a lift setting) whose forms all lie in the image of `E`, that lift
Hecke eigenvalues of a rank-`r` main summand whose twist has a Selmer group of length at most
`sel`. -/
lemma span_isLiftGenerator_mem_invtSubmodule_typeProjection {ϑ : D.Twist} {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV} {sel : ENNReal}
    (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ∈ (typeProjection O c).invtSubmodule := by
  refine span_le.2 fun v hv ↦ ?_
  change typeProjection O c v ∈ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}
  obtain h_zero | ⟨h_range, -⟩ := IsLiftGenerator.typeProjection_eq_zero_or_mem_range hv c
  · simp [h_zero]
  · rw [typeProjection_eq_self_of_mem_range h_range]
    exact subset_span hv

/-- Consider the span of the lift generators (`IsLiftGenerator`): the forms in `Z`, of a type
compatible with the twist `ϑ` (a lift setting) whose forms all lie in the image of `E`, that lift
Hecke eigenvalues of a rank-`r` main summand whose twist has a Selmer group of length at most
`sel`. It is Hecke-stable (`IsHeckeStable`): the Hecke polynomial operators `O.heckePolyOnForms`
preserve it at every value and every split place `w` such that neither `w` nor its conjugate lies in
`O.places`, the places of the level. It is also stable under `typeProjection O c`, the action on
forms of the idempotent of the tuple of types `c`. -/
lemma span_isLiftGenerator_mem_invtSubmodule {ϑ : D.Twist} {r n : Type} [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV} {sel : ENNReal}
    (c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]) :
    O.IsHeckeStable (span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}) ∧
    span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ∈ (typeProjection O c).invtSubmodule :=
  ⟨span_isLiftGenerator_mem_invtSubmodule_heckePolyOnForms,
    span_isLiftGenerator_mem_invtSubmodule_typeProjection c⟩

/-- Let the types `c` form a lift setting for the pair `O` and the twist `ϑ`, auxiliary for the bad
places with ramification at most `ram`. Let `Z` be stable under the Hecke polynomials and under
`typeProjection O c`, whose range lies in the image of `E`, and let `y` be orthogonal to the false
lifts: the forms in `Zᗮ` and the image of `E` that a Hecke polynomial at its lift Hecke root kills.
If every nonzero isotypic form in the range of `typeProjection O c` outside `M` belongs to a weak
lift, then `typeProjection O c (y - Z.starProjection y)` lies in `M`. -/
lemma typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts (ϑ : D.Twist)
    {ram : ENNReal} (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram)
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]} (hc : IsLiftSetting O c ϑ)
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z M : Submodule ℂ O.FormV} {y : O.FormV}
    (hZ_hecke : O.IsHeckeStable Z)
    (hZ_type : Z ∈ (typeProjection O c).invtSubmodule)
    (h_le : (typeProjection O c).range ≤ (O.groupAlgAction E).range)
    (hy : O.IsOrthogonalToFalseLifts E Zᗮ y)
    (h_weak : ∀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp),
      ∀ v ∈ (typeProjection O c).range,
      IsNonzeroIn v x → v ∉ M → IsWeakLift O x) :
    typeProjection O c (y - Z.starProjection y) ∈ M := by
  -- One Hecke polynomial kills the forms of base level whose systems are weak lifts.
  obtain ⟨h_aux, -⟩ := hϑ
  obtain ⟨B, h_base⟩ : ∃ B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp)
    D.chosenGroupOrder,
      ∀ v ∈ (typeProjection O c).range, v.toSmoothForm ∈ B.formsOfLevel ![] := by
    obtain ⟨_, B, h_base, -⟩ := exists_baseLevel hc h_aux
    exact ⟨B, h_base⟩
  obtain ⟨w, hw, hS, h_kill⟩ := exists_heckePolyOnForms_eq_zero B
  exact typeProjection_sub_starProjection_mem hZ_hecke hZ_type h_le hy fun x v hv hx hM ↦
    h_kill x v ⟨hx.mem, h_base v hv⟩ hx.ne_zero (h_weak x v hv hx hM)

/-- A form is integral at the place of `ℂ_ℓ` given by `ιℓ` (gauge at most `1` everywhere) if and
only if its algebraic form has `ℓ`-integral coordinates at the points integral above `ℓ`. -/
lemma mem_integralForms_ofIso_iff {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n] {O : DescentPair D.E r n} {y : O.FormV} :
    y ∈ integralForms (PadicPlace.ofIso ιℓ) ↔ y.toSmoothForm ∈ BaseLevel.ellIntegralForms := by
  constructor
  · intro hy g hg
    -- `using!` reads the value `y g` as the value of the algebraic form of `y`
    simpa [PadicPlace.ιₚ_ofIso]
      using! (weylGauge_le_one_iff (ι := PadicPlace.ofIso ιℓ) (y g) hg).1 (hy g)
  · intro hy
    refine weylGauge_le_one_of_integralAbove (ι := PadicPlace.ofIso ιℓ) _ fun g hg ↦ ?_
    simpa [PadicPlace.ιₚ_ofIso] using! hy g hg

/-- Let `v₀` be a lift generator for the bound `sel` on the Selmer length, and a nonzero form
(`IsNonzeroIn`) of the system `x₀`. Every system `x` that contains a nonzero lift generator, with no
bound on the Selmer length, lifts a row `R` (`IsMainSummandLike`) with a twisted lattice
(`HasTwistedLattice`): the trace of the normalised representation of `x` is that of `R` twisted by
`ϑ.invAvatar`, the avatar of `ϑ⁻¹`, plus the powers `e < O.rankDiff` of the inverse cyclotomic
character, some Galois element acts on a lattice in this twist by a scalar, and for `x = x₀` the
Selmer group with divisible coefficients of the twist can be taken of length at most `sel`. -/
lemma IsLiftGenerator.exists_isMainSummandLike_hasTwistedLattice {ϑ : D.Twist} {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Nonempty n]
    {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    {sel : ENNReal} {v₀ v : O.FormV}
    {x₀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
    (hv₀ : IsLiftGenerator ϑ O E Z sel v₀) (hx₀ : IsNonzeroIn v₀ x₀)
    (hv : IsLiftGenerator ϑ O E Z ⊤ v) (hx : IsNonzeroIn v x) :
    ∃ (wt : (D.E →+* ℂ) → Multiset ℤ) (R : GalRep ℓ D.E r),
      IsMainSummandLike (n := r) D O.rankDiff wt R ∧
      HasLiftTrace ϑ.invAvatar R O.rankDiff (normalizedRep O x.galRep) ∧
      ∃ γ : AbsGal D, HasTwistedLattice ϑ.invAvatar R γ ∧
        (x = x₀ → HasDivisibleSelmerLengthLe ϑ.invAvatar R ϑ.Q γ sel) := by
  by_cases h_eq : x = x₀
  · subst h_eq
    obtain ⟨τ, R, hR, h_trace, γ, h_sel⟩ := hv₀.exists_isMainSummandLike hx₀
    exact ⟨τ, R, hR, h_trace, γ, h_sel.hasTwistedLattice, fun _ ↦ h_sel⟩
  · obtain ⟨τ, R, hR, h_trace, γ, h_sel⟩ := hv.exists_isMainSummandLike hx
    exact ⟨τ, R, hR, h_trace, γ, h_sel.hasTwistedLattice, fun h ↦ absurd h h_eq⟩

/-- At each system `x`, `B.diagOp s' ∘ toSmoothForm ∘ typeProjection O c` multiplies a form of `x`
in the range of `typeProjection O c` by `ιℓ.symm (s' x)`. -/
lemma diagOp_toSmoothForm_typeProjection {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n] {O : DescentPair D.E r n} {B : BaseLevel (stdSpace D.E n) (O.columnCount,
      O.detExp) D.chosenGroupOrder}
    {J : Type} {L : J → FinPlace D.E}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    (s' : B.Eigensystem L → PadicAlgCl ℓ) (x : B.Eigensystem L) {v : O.FormV}
    (hv : v ∈ (typeProjection O c).range) (hx : IsNonzeroIn v x.val) :
    B.diagOp s' (typeProjection O c v).toSmoothForm = ιℓ.symm (s' x) • v.toSmoothForm := by
  rw [typeProjection_eq_self_of_mem_range hv]
  exact B.diagOp_apply s' x hx.mem

/-- Let `L` be a family of places and `s` a function on `B.Eigensystem L`, the systems that contain
a nonzero form of level `L` over the base data `B`; the operator `B.diagOp s` scales each such
system `x` by `ιℓ.symm (s x)`. Let the forms of type `c`, the range of `typeProjection O c`, have
base level, and let `s` vanish at every system that contains a nonzero lift generator of `Z` for the
twist `ϑ`. Then `B.diagOp s` kills the component `typeProjection O c z` of type `c` of every form
`z` in the span of these lift generators. -/
lemma diagOp_typeProjection_eq_zero_of_mem_span {ϑ : D.Twist} {r n : Type} [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV} {sel : ENNReal}
    {B : BaseLevel (stdSpace D.E n) (O.columnCount, O.detExp) D.chosenGroupOrder}
    {J : Type} {L : J → FinPlace D.E}
    {c : ∀ i : O.ChosenIndex, (ResField (O.chosenPlace i))[X]}
    (h_base : ∀ y ∈ (typeProjection O c).range, y.toSmoothForm ∈ B.formsOfLevel ![])
    {s : B.Eigensystem L → PadicAlgCl ℓ}
    (hs : ∀ x : B.Eigensystem L,
      (∃ v : O.FormV, IsLiftGenerator ϑ O E Z sel v ∧ IsNonzeroIn v x.val) → s x = 0)
    {z : O.FormV} (hz : z ∈ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}) :
    B.diagOp s (typeProjection O c z).toSmoothForm = 0 := by
  have h_ker : span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y} ≤
      (B.diagOp s ∘ₗ toSmoothForm ∘ₗ typeProjection O c).ker := by
    refine span_le.2 fun v hv ↦ mem_ker.2 ?_
    rcases IsLiftGenerator.typeProjection_eq_zero_or_mem_range hv c with h_zero | ⟨hvc, x, hvx⟩
    · simp [h_zero]
    · let x' : B.Eigensystem L :=
        ⟨x, v.toSmoothForm, ⟨hvx.mem, B.formsOfLevel_base_le L (h_base v hvc)⟩, hvx.ne_zero⟩
      simp [diagOp_toSmoothForm_typeProjection s x' hvc hvx, hs x' ⟨v, hv, hvx⟩]
  exact mem_ker.1 (h_ker hz)

end LiftSpan

/-- An operator for one lift generator. Let `ϑ` have ramification at most `ram` (`IsAuxTwist`), let
`Z` be spanned by lift generators for the bound `⊤`, and let `v₀ ≠ 0` be one for the finite `sel`.
Then a linear map `G` from the forms `O.FormV` to their algebraic forms has every lift generator as
an eigenvector, with an eigenvalue at `v₀` of `ℓ`-adic valuation at most
`liftValuationBound ℓ O ram sel`, which is `sel + 2 * O.rankDiff * ram + card r * localDefectBound D
ℓ + denominatorError D ℓ`. Let `y` be integral at `ιℓ` and orthogonal to the false lifts: the forms
in `Zᗮ` and the image of `E` that, at some split place, the Hecke polynomial at `O.liftHeckeRoot`
kills. Then every form whose algebraic form is `G` of the projection of `y` to `Z` is integral at
`ιℓ`. -/
lemma exists_linearMap_eq_smul_mem_integralForms {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] (ϑ : D.Twist) {ram sel : ENNReal}
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram) (h_sel_ne_top : sel ≠ ⊤)
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z ⊤ y})
    {v₀ : O.FormV} (hv₀ : IsLiftGenerator ϑ O E Z sel v₀) (hv₀_ne : v₀ ≠ 0) :
    ∃ G : O.FormV →ₗ[ℂ] (stdSpace D.E n).forms (O.columnCount, O.detExp),
      (∀ v : O.FormV, IsLiftGenerator ϑ O E Z ⊤ v → ∃ μ : ℂ, G v = μ • v.toSmoothForm) ∧
      (∀ μ : ℂ, G v₀ = μ • v₀.toSmoothForm →
        ellVal (ℓ := ℓ) (ιℓ μ) ≤ liftValuationBound ℓ O ram sel) ∧
      ∀ y : O.FormV, y ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y →
        ∀ w : O.FormV, w.toSmoothForm = G (Z.starProjection y) →
          w ∈ integralForms (PadicPlace.ofIso ιℓ) := by
  -- For a type `c` of `v₀`, `G` is `D.chosenGroupOrder ^ 2` times
  -- `B.diagOp s ∘ toSmoothForm ∘ typeProjection O c`, with `s` from
  -- `exists_ellVal_le_and_diagOp_mem_ellIntegralForms`.
  set A : Set O.FormV := {y : O.FormV | IsLiftGenerator ϑ O E Z ⊤ y} with hA
  have hZ : span ℂ A = Z := span_eq_of_le _ (fun y hy ↦ IsLiftGenerator.mem hy) h_span
  let 𝓧 : Set (Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)) :=
    {x | ∃ v ∈ A, IsNonzeroIn v x}
  choose c hv₀c hc h_le using hv₀.exists_type
  have h_system : ∃ x₀ : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp),
    IsNonzeroIn v₀ x₀ := by
    have h_ne : typeProjection O c v₀ ≠ 0 :=
      (typeProjection_eq_self_of_mem_range hv₀c).trans_ne hv₀_ne
    obtain ⟨-, h_system⟩ := (hv₀.typeProjection_eq_zero_or_mem_range c).resolve_left h_ne
    exact h_system
  choose x₀ hx₀ using h_system
  have : Nonempty n := card_pos_iff.1 O.rank_lt.pos
  choose _ B h_base h_int h_col h_quad using exists_baseLevel hc hϑ.1
  have hx₀_mem : x₀ ∈ 𝓧 := ⟨v₀, hv₀.mono le_top, hx₀⟩
  have hx₀_base : x₀ ∈ B.Eigensystem ![] :=
    ⟨v₀.toSmoothForm, ⟨hx₀.mem, h_base v₀ hv₀c⟩, hx₀.ne_zero⟩
  choose J _ L s h_val h_op using exists_ellVal_le_and_diagOp_mem_ellIntegralForms hc hϑ (𝓧 := 𝓧)
    (x₀ := x₀)
    (fun x ⟨v, hv, hvx⟩ ↦ hv₀.exists_isMainSummandLike_hasTwistedLattice hx₀ hv hvx)
    h_sel_ne_top B h_col h_quad hx₀_mem hx₀_base
  -- `G s'` multiplies a form of type `c` at the system `x` by `s'` at `sys x`.
  let sys {x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)} {v : O.FormV}
      (hv : v ∈ (typeProjection O c).range) (hx : IsNonzeroIn v x) : B.Eigensystem L :=
    ⟨x, v.toSmoothForm, ⟨hx.mem, B.formsOfLevel_base_le L (h_base v hv)⟩, hx.ne_zero⟩
  let G (s' : B.Eigensystem L → PadicAlgCl ℓ) :
      O.FormV →ₗ[ℂ] (stdSpace D.E n).forms (O.columnCount, O.detExp) :=
    B.diagOp s' ∘ₗ toSmoothForm ∘ₗ typeProjection O c
  obtain ⟨hT, hZc⟩ :=
    span_isLiftGenerator_mem_invtSubmodule (ϑ := ϑ) (E := E) (Z := Z) (sel := ⊤) c
  rw [← hA, hZ] at hT hZc
  refine ⟨(D.chosenGroupOrder : ℂ) ^ 2 • G s, fun v hv ↦ ?_, fun μ hμ ↦ ?_,
    fun y hy_int hy w hw_eq ↦ ?_⟩
  · rcases hv.typeProjection_eq_zero_or_mem_range c with h_zero | ⟨hvc, x, hvx⟩
    · exact ⟨0, by simp [G, h_zero]⟩
    · exact ⟨(D.chosenGroupOrder : ℂ) ^ 2 * ιℓ.symm (s (sys hvc hvx)),
        by simp [G, diagOp_toSmoothForm_typeProjection s (sys hvc hvx) hvc hvx, smul_smul]⟩
  · -- the eigenvalue at `v₀` is `D.chosenGroupOrder ^ 2` times the value of `s` at `x₀`
    have h_eq : μ = (D.chosenGroupOrder : ℂ) ^ 2 * ιℓ.symm (s (sys hv₀c hx₀)) := by
      refine smul_left_injective ℂ hx₀.ne_zero (hμ.symm.trans ?_)
      simp [G, diagOp_toSmoothForm_typeProjection s (sys hv₀c hx₀) hv₀c hx₀, smul_smul]
    rw [h_eq, map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply]
    exact h_val (sys hv₀c hx₀) rfl
  -- The component of type `c` of the projection of `y` is supported on `𝓧`.
  have h_supp (s' : B.Eigensystem L → PadicAlgCl ℓ)
      (hs' : ∀ x : B.Eigensystem L, x.val ∈ 𝓧 → s' x = 0) : G s' (Z.starProjection y) = 0 :=
    diagOp_typeProjection_eq_zero_of_mem_span h_base hs' (h_span (Z.starProjection_apply_mem y))
  -- It agrees with the component of type `c` of `y` at the weak lifts.
  have h_agree (s' : B.Eigensystem L → PadicAlgCl ℓ)
      (hs' : ∀ x : B.Eigensystem L, x.val ∈ B.Eigensystem ![] → ¬IsWeakLift O x.val → s' x = 0) :
      G s' y = G s' (Z.starProjection y) := by
    refine (LinearMap.sub_mem_ker_iff (f := G s')).1
      (typeProjection_sub_starProjection_mem_of_isOrthogonalToFalseLifts ϑ hϑ hc
      (M := (B.diagOp s' ∘ₗ toSmoothForm).ker) hT hZc h_le hy fun x v hv hx h_notMem ↦ ?_)
    by_contra h_notWeak
    have h_zero : s' (sys hv hx) = 0 :=
      hs' (sys hv hx) ⟨v.toSmoothForm, ⟨hx.mem, h_base v hv⟩, hx.ne_zero⟩ h_notWeak
    exact h_notMem (by simp [B.diagOp_apply s' (sys hv hx) hx.mem, h_zero])
  have h_ell : D.chosenGroupOrder • D.chosenGroupOrder • G s (Z.starProjection y) ∈
      BaseLevel.ellIntegralForms :=
    h_op _ (h_base _ ⟨y, rfl⟩) (h_int y (mem_integralForms_ofIso_iff.1 hy_int)) _
      (h_base _ ⟨Z.starProjection y, rfl⟩) h_supp h_agree
  rw [mem_integralForms_ofIso_iff, hw_eq]
  simpa [sq, mul_smul, Nat.cast_smul_eq_nsmul ℂ] using h_ell

/-- Let `b` be a basis of `Z`, and let each diagonal operator `toLin b b (diagonal (l k))` take to
forms integral at `ιℓ` the projections to `Z` of forms integral at `ιℓ` and orthogonal to the false
lifts. Then one diagonal operator `toLin b b (diagonal μ)` does so, with
`‖ιℓ (l k k)‖ ≤ ‖ιℓ (μ k)‖` for every `k`. -/
private lemma exists_diagonal_mem_integralForms_norm_ge {P : Parameters} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] {r n : Type} [Fintype r] [DecidableEq r] [Fintype n]
    [DecidableEq n] {O : DescentPair D.E r n} {E : MonoidAlgebra ℂ (O.ChosenGL r)}
    {Z : Submodule ℂ O.FormV} {m : ℕ} (b : Basis (Fin m) ℂ Z) (l : Fin m → Fin m → ℂ)
    (h_good : ∀ (k : Fin m) (y : O.FormV), y ∈ integralForms (PadicPlace.ofIso ιℓ) →
      O.IsOrthogonalToFalseLifts E Zᗮ y → (Matrix.toLin b b (Matrix.diagonal (l k))
        (Z.orthogonalProjectionOnto y) : O.FormV) ∈ integralForms (PadicPlace.ofIso ιℓ)) :
    ∃ μ : Fin m → ℂ, (∀ y : O.FormV, y ∈ integralForms (PadicPlace.ofIso ιℓ) →
      O.IsOrthogonalToFalseLifts E Zᗮ y → (Matrix.toLin b b (Matrix.diagonal μ)
        (Z.orthogonalProjectionOnto y) : O.FormV) ∈ integralForms (PadicPlace.ofIso ιℓ)) ∧
      ∀ k : Fin m, ‖ιℓ (l k k)‖ ≤ ‖ιℓ (μ k)‖ := by
  let Good : Set (Module.End ℂ Z) := {Λ | ∀ y : O.FormV,
    y ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y →
      (Λ (Z.orthogonalProjectionOnto y) : O.FormV) ∈ integralForms (PadicPlace.ofIso ιℓ)}
  have h_comb (G' : Fin m → Module.End ℂ Z) (d : Fin m → PadicAlgCl ℓ)
      (hG' : ∀ p : Fin m, G' p ∈ Good) (hd : ∀ p : Fin m, ‖d p‖ ≤ 1) :
      ∑ p : Fin m, ιℓ.symm (d p) • G' p ∈ Good := by
    intro y hy_int hy
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul]
    have h_nnnorm (p : Fin m) : ‖d p‖₊ ≤ 1 := hd p
    exact sum_mem fun p _ ↦
      (integralForms _).smul_mem ⟨ιℓ.symm (d p), by simpa [PadicPlace.ιₚ_ofIso] using h_nnnorm p⟩
        (hG' p y hy_int hy)
  exact exists_diagonal_mem_norm_ge b h_comb l h_good

/-- Bound for denominators. Let the twist `ϑ` have ramification at most `ram` (`IsAuxTwist`), let
`sel` be finite, and let `Z` be spanned by lift generators: forms in `Z`, of a type compatible with
`ϑ` (a lift setting) inside the image of the group-algebra element `E`, that lift Hecke eigenvalues
with main summands whose twisted Selmer groups with divisible coefficients have length at most
`sel`. Then an operator `Λ` on `Z` has eigenvalues of valuation at most
`liftValuationBound ℓ O ram sel`, which is `sel + 2 * O.rankDiff * ram + card r * localDefectBound D
ℓ + denominatorError D ℓ`, and takes to forms integral at `ιℓ` the projections to `Z` of forms
integral at `ιℓ` and orthogonal to the false lifts, which are the forms in `Zᗮ` and the image of `E`
that, at some split place, the Hecke polynomial at `O.liftHeckeRoot`, the value expected of a lift,
kills. Here `ιℓ` is the fixed isomorphism from `ℂ` to the algebraic closure of `ℚ_ℓ`. -/
theorem exists_operator_ellVal_le_liftValuationBound {P : Parameters} {D : Data P} {ℓ : ℕ}
    [ThePrime ℓ] [PadicIso ℓ] (ϑ : D.Twist) {ram sel : ENNReal}
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar ram) (h_sel_ne_top : sel ≠ ⊤)
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}) :
    ∃ Λ : Module.End ℂ Z,
      (∀ μ : ℂ, Λ.HasEigenvalue μ → ellVal (ℓ := ℓ) (ιℓ μ) ≤ liftValuationBound ℓ O ram sel) ∧
      ∀ y : O.FormV, y ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y →
        (Λ (Z.orthogonalProjectionOnto y) : O.FormV) ∈ integralForms (PadicPlace.ofIso ιℓ) := by
  -- Choose a basis `b` of `Z` among the lift generators. The operators of
  -- `exists_linearMap_eq_smul_mem_integralForms` for the basis vectors, moved to `Z`, are diagonal
  -- in `b`, and one integral combination of them serves all basis vectors at once
  -- (`exists_diagonal_mem_norm_ge`).
  set A : Set O.FormV := {y : O.FormV | IsLiftGenerator ϑ O E Z sel y}
  let ι : Type := Fin (finrank ℂ (span ℂ A))
  obtain ⟨ω, hωA, hω_span, h_indep⟩ : ∃ ω : ι → O.FormV, (∀ k : ι, ω k ∈ A) ∧
      span ℂ (Set.range ω) = span ℂ A ∧ LinearIndependent ℂ ω :=
    exists_fun_fin_finrank_span_eq ℂ A
  have h_eq : span ℂ (Set.range ω) = Z :=
    hω_span.trans (span_eq_of_le _ (fun y hy ↦ IsLiftGenerator.mem hy) h_span)
  let b : Basis ι ℂ Z := (Basis.span h_indep).map (LinearEquiv.ofEq _ _ h_eq)
  have hb (k : ι) : (b k : O.FormV) = ω k := by simp [b, Basis.span_apply]
  have h_span_top : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z ⊤ y} :=
    h_span.trans (span_mono fun y hy ↦ IsLiftGenerator.mono hy le_top)
  choose G hG_eig hG_bound hG_int using fun k : ι ↦
    exists_linearMap_eq_smul_mem_integralForms ϑ hϑ h_sel_ne_top h_span_top (hωA k)
      (h_indep.ne_zero k)
  have h_eigenvalue (k p : ι) : ∃ μ : ℂ, G k (ω p) = μ • (ω p).toSmoothForm :=
    hG_eig k (ω p) (IsLiftGenerator.mono (hωA p) le_top)
  choose eig h_eig using h_eigenvalue
  have h_good (k : ι) (y : O.FormV) (hy_int : y ∈ integralForms (PadicPlace.ofIso ιℓ))
      (hy : O.IsOrthogonalToFalseLifts E Zᗮ y) :
      (Matrix.toLin b b (Matrix.diagonal (eig k)) (Z.orthogonalProjectionOnto y) : O.FormV) ∈
        integralForms (PadicPlace.ofIso ιℓ) := by
    -- both sides are linear in the vector of `Z` and agree on the basis `b`
    have h_lin : (toSmoothForm : O.FormV →ₗ[ℂ] (stdSpace D.E n).forms (O.columnCount, O.detExp)) ∘ₗ
        Z.subtype ∘ₗ Matrix.toLin b b (Matrix.diagonal (eig k)) = G k ∘ₗ Z.subtype :=
      b.ext fun p ↦ by simp [Matrix.diagonal, hb, h_eig]
    exact hG_int k y hy_int hy _ (LinearMap.congr_fun h_lin (Z.orthogonalProjectionOnto y))
  obtain ⟨μ, hμ_good, hμ_ge⟩ :=
    exists_diagonal_mem_integralForms_norm_ge (m := finrank ℂ (span ℂ A)) b eig h_good
  refine ⟨Matrix.toLin b b (Matrix.diagonal μ), fun ν hν ↦ ?_, hμ_good⟩
  obtain ⟨k, rfl⟩ : ∃ k : ι, μ k = ν := (hasEigenvalue_toLin_diagonal_iff μ b).1 hν
  calc ellVal (ιℓ (μ k)) ≤ ellVal (ιℓ (eig k k)) := ellVal_le_ellVal (hμ_ge k)
    _ ≤ liftValuationBound ℓ O ram sel := hG_bound k (eig k k) (h_eig k k)

/-- If `N * ιℓ μ` has `ℓ`-adic valuation at most `B` for every eigenvalue `μ` of `Λ`, then the
determinant of `N • Λ` has `ℓ`-adic norm at least `exp (-(finrank ℂ Z * (B * log ℓ)))`. -/
lemma exp_le_norm_det_smul_of_ellVal_le {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {Z : Type}
    [AddCommGroup Z] [Module ℂ Z] [Module.Finite ℂ Z] (N : ℕ) (Λ : Module.End ℂ Z) (B : NNReal)
    (h_eig : ∀ μ : ℂ, Λ.HasEigenvalue μ → ellVal ((N : PadicAlgCl ℓ) * ιℓ μ) ≤ B) :
    exp (-(finrank ℂ Z * (B * log ℓ))) ≤ ‖ιℓ (LinearMap.det ((N : ℂ) • Λ))‖ := by
  -- The determinant is the product of the eigenvalues, each of norm at least `ε = ℓ ^ (-B)`.
  let ε : NNReal := ⟨exp (-(B * log ℓ)), (exp_pos _).le⟩
  have h_eig' (μ : ℂ) (hμ : Λ.HasEigenvalue μ) : ε ≤ ‖(N : PadicAlgCl ℓ) * ιℓ μ‖₊ :=
    exp_neg_mul_log_le_norm_of_ellVal_le (h_eig μ hμ)
  have h_pow : exp (-(finrank ℂ Z * (B * log ℓ))) = exp (-(B * log ℓ)) ^ finrank ℂ Z := by
    rw [← exp_natCast_mul, mul_neg]
  rw [h_pow, LinearMap.det_smul, map_mul, map_pow, map_natCast]
  exact_mod_cast pow_finrank_le_nnnorm_det Λ _ h_eig'

/-- The operator form of the bound for denominators with the clearing bound. Let the twist `ϑ` have
ramification at most `twistError ℓ D`, the small number `(4 f + 3) r v_ℓ(N) + 2 ^ (-ℓ)` with
`N = D.chosenGroupOrder`, with respect to the places above `ℓ` and the level (`badPlaces D ℓ`), and
let `Z` be spanned by lift generators (`IsLiftGenerator`): forms in `Z` of suitable type that lift
Hecke eigenvalues with main summands whose twisted Selmer groups have length at most
`twistError ℓ D`. Then some operator `Λ` on `Z` has a determinant of `ℓ`-adic norm at least
`exp (-(finrank ℂ Z * (card r * (β * log ℓ))))`, where `β = clearingBound D ℓ` adds the local
losses, error terms and `v_ℓ(N)`. It takes the projection to `Z` of every form `y'` integral at `ιℓ`
and orthogonal to the false lifts to a form integral at `ιℓ`. Its pairings with test forms integral
at the conjugate place `ιℓ ∘ conj` are integral at `ιℓ`: the first variable of the inner product is
conjugate-linear. -/
theorem exists_operator_det_clearingBound {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    [PadicIso ℓ] (ϑ : D.Twist) (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D))
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z (twistError ℓ D) y}) :
    ∃ Λ : Module.End ℂ Z,
      exp (-(finrank ℂ Z * (card r * (clearingBound D ℓ * log ℓ)))) ≤ ‖ιℓ (LinearMap.det Λ)‖ ∧
      (∀ y' : O.FormV, y' ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y'
        →
        (Λ (Z.orthogonalProjectionOnto y') : O.FormV) ∈ integralForms (PadicPlace.ofIso ιℓ)) ∧
      ∀ y y' : O.FormV,
        y ∈ integralForms (PadicPlace.ofIso ιℓ).conj →
        y' ∈ integralForms (PadicPlace.ofIso ιℓ) → O.IsOrthogonalToFalseLifts E Zᗮ y' →
        ‖ιℓ (inner ℂ y (Λ (Z.orthogonalProjectionOnto y') : O.FormV))‖ ≤ 1 := by
  -- If no generator is nonzero, then `Z = ⊥` and the identity serves. Otherwise some generator
  -- exists; its lift-setting type bounds the rank and the automorphism groups, and
  -- `D.chosenGroupOrder • Λ` serves, with `Λ` of `exists_operator_ellVal_le_liftValuationBound`.
  set A : Set O.FormV := {y : O.FormV | IsLiftGenerator ϑ O E Z (twistError ℓ D) y}
  by_cases! h_gen : ∀ v ∈ A, v = 0
  · have h_bot : Z ≤ ⊥ := h_span.trans (span_eq_bot.2 h_gen).le
    have h_rank : finrank ℂ Z = 0 := Submodule.finrank_eq_zero.2 (eq_bot_iff.2 h_bot)
    have h_zero (z : Z) : (z : O.FormV) = 0 := (mem_bot ℂ).1 (h_bot z.prop)
    refine ⟨1, by simp [h_rank], fun y' _ _ ↦ ?_, fun y y' _ _ _ ↦ ?_⟩ <;>
      simp [h_zero, -Valuation.valuationSubring_comap]
  obtain ⟨v, hv, -⟩ := h_gen
  obtain ⟨c, -, hc, -⟩ := IsLiftGenerator.exists_type hv
  have h_rank_pos : 1 ≤ card r := hc.odd.1.pos
  obtain ⟨h_r_le, h_rankDiff_le⟩ := hc.rank_le
  have h_budget : liftValuationBound ℓ O (twistError ℓ D) (twistError ℓ D) +
      padicValNat ℓ D.chosenGroupOrder ≤ card r * clearingBound D ℓ :=
    add_denominatorError_le_mul_clearingBound ⟨h_rank_pos, h_r_le⟩ h_rankDiff_le le_rfl le_rfl
  obtain ⟨Λ, h_eig, h_int⟩ :=
    exists_operator_ellVal_le_liftValuationBound ϑ hϑ ENNReal.coe_ne_top h_span
  refine ⟨(D.chosenGroupOrder : ℂ) • Λ, ?_, fun y' hy' hy'_test ↦ ?_, fun y y' hy hy' hy'_test ↦ ?_⟩
  · -- the determinant is the product of the eigenvalues, each of valuation at most
    -- `card r * clearingBound D ℓ`
    have h_val (μ : ℂ) (hμ : Λ.HasEigenvalue μ) :
        ellVal ((D.chosenGroupOrder : PadicAlgCl ℓ) * ιℓ μ) ≤ card r * clearingBound D ℓ := by
      grw [ellVal_mul_le, ellVal_natCast (NeZero.ne _), h_eig μ hμ, add_comm]
      exact h_budget
    calc exp (-(finrank ℂ Z * (card r * (clearingBound D ℓ * log ℓ))))
        = exp (-(finrank ℂ Z * (((card r * clearingBound D ℓ : NNReal) : ℝ) * log ℓ))) := by
          push_cast
          ring_nf
      _ ≤ ‖ιℓ (LinearMap.det ((D.chosenGroupOrder : ℂ) • Λ))‖ :=
          exp_le_norm_det_smul_of_ellVal_le _ Λ _ h_val
  · -- an integer multiple of an integral form is integral
    rw [LinearMap.smul_apply, Submodule.coe_smul, Nat.cast_smul_eq_nsmul ℂ]
    exact nsmul_mem (h_int y' hy' hy'_test) _
  · -- Projection integrality alone need not give an integral pairing: the class stabilizer
    -- orders divide `D.chosenGroupOrder`, which clears their denominators. The first variable
    -- is integral at the conjugate place, as required by the Hermitian pairing.
    have h_pair : ‖(PadicPlace.ofIso ιℓ).ιₚ
        (D.chosenGroupOrder • inner ℂ y (Λ (Z.orthogonalProjectionOnto y') : O.FormV))‖ ≤ 1 :=
      y.norm_nsmul_inner_le_one _ (PadicPlace.ofIso ιℓ)
        (D.card_classAut_dvd_chosenGroupOrder hc.card_le levelOf_le_stdLevel) hy
        (h_int y' hy' hy'_test)
    rw [LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right_eq_smul,
      Nat.cast_smul_eq_nsmul ℂ]
    simpa [PadicPlace.ιₚ_ofIso, ← PadicComplex.norm_extends ℓ D.chosenGroupOrder] using h_pair

/-- Denominators for a good twist. Let `ι.ιℓ` be the isomorphism from `ℂ` to the algebraic closure
of `ℚ_ℓ` that `ι` chooses, and `ψ = ϑ.invAvatar` the `ℓ`-adic avatar of `ϑ⁻¹` for it. Let
`β = clearingBound D ℓ`, the sum of the local losses, the error terms and the valuation of
`D.chosenGroupOrder`; the small number `twistError ℓ D` is one of these terms. Assume: (i) the set
`ϑ.Q` is auxiliary for `ψ` and the places above `ℓ` and the level (`badPlaces D ℓ`), with
ramification at most `twistError ℓ D` (`IsAuxTwist`); (ii) `Z` is spanned by lift generators
(`IsLiftGenerator`): vectors of `Z` of a type `c` that forms a lift setting inside the image of `E`,
each lifting Hecke eigenvalues `z` with a main summand `R` for some pair `V` with
`O.u1Char = V.u1Char * ϑ.toAutChar`, where the Selmer group of `ψ R` with divisible coefficients has
length at most `twistError ℓ D`. Then `DenominatorLe` holds for `E` and `Z` with exponent `β log ℓ`:
some operator on `Z` with determinant of `ℓ`-adic norm at least
`exp (-(finrank ℂ Z * (card r * (β * log ℓ))))` takes the projection to `Z` of each form integral at
`ι.ιℓ` and orthogonal to the false lifts to a form that is integral at `ι.ιℓ` and has integral
pairings with the forms integral at all places above `ℓ`. -/
theorem denominatorLe_clearingBound {P : Parameters} {D : Data P} {ℓ : ℕ} [ThePrime ℓ]
    (ι : PadicIso ℓ) (ϑ : D.Twist)
    (hϑ : IsAuxTwist (badPlaces D ℓ) ϑ.Q ϑ.invAvatar (twistError ℓ D))
    {r n : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {E : MonoidAlgebra ℂ (O.ChosenGL r)} {Z : Submodule ℂ O.FormV}
    (h_span : Z ≤ span ℂ {y : O.FormV | IsLiftGenerator ϑ O E Z (twistError ℓ D) y}) :
    DenominatorLe ι.ιℓ O E Z (clearingBound D ℓ * log ℓ) := by
  obtain ⟨Λ, h_det, h_int, h_pair⟩ := exists_operator_det_clearingBound ϑ hϑ h_span
  refine ⟨Λ, h_det, fun y hy hy_test ↦ ⟨?_, fun y' hy' ↦ ?_⟩⟩
  · exact h_int y hy hy_test
  · exact h_pair y' y (hy' _) hy hy_test

end New.Selmer
