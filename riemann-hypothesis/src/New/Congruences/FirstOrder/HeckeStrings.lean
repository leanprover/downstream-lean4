module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.Analysis.Normed.Ring.CompactMonoid
import TauCeti.Analysis.Polynomial.Monic.Ultrametric
import TauCeti.Analysis.Polynomial.Ultra
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.RingTheory.Valuation.IntegralCombination
public import Lib.LocalGL.SphericalChainLemma
public import New.Congruences.GaloisRepresentations.SelmerHypotheses
public import Lib.GaloisRep.Main.AllRanks
import Lib.GaloisRep.Main.QuadraticStep
import Lib.General.Algebra.SeriesBounds
import Lib.General.LinearAlgebra.Eigenvalues

/-!
# Chains of roots for weak lifts, and Hecke-stable subspaces of forms

Let `O` be a descent pair, with spaces W and V of ranks r < n, put t = n − r, and let `f` be a
nonzero eigenform on V with Galois representation R. Its normalised representation is u = R ⊗ χ. The
case of interest is that det (1 − u(g)) = 0 for all g, the condition that defines weak lifts.

Notions from other files:
* `New.Parameters`, `New.Data`: the fixed parameters P and admissible data D over them (numerical
  scales, ranks, levels); D determines the CM field E = `D.E`.
* `New.DescentPair`: places, weights and a hermitian space W of rank r, beside the definite space
  V = `New.stdSpace` of rank n > r; `New.DescentPair.rankDiff` is t = n − r. The forms on V have
  the weight (`columnCount`, `detExp`): column numbers and a power of the determinant at each
  infinite place.
* `New.DescentPair.IsHeckeStable`: a subspace of forms is stable under the Hecke polynomial
  operators at the split places off the places of the pair.
* `New.Patching.Isotypic`: spaces of forms with given Hecke eigenvalues at almost all places; such a
  space `x` has Hecke polynomials `x.heckePolyAt w` and a Galois representation `x.galRep`.
* `New.Selmer.normalizedRep`: the twist of a Galois representation by the ℓ-adic character
  χ = `New.Selmer.normalizingAvatar`, the avatar of an algebraic Hecke character made from W.
* `Ω`: a fixed algebraic closure of ℚ, so that Gal(Ω/E) is the absolute Galois group of E.
* `New.mostFrobenii`: a filter on the triples of a place, a place of `Ω` over it and a geometric
  Frobenius element there.
* `ιℓ`: the fixed isomorphism ι from `ℂ` to `ℚ̄_ℓ`.

## Main definitions and results

* `New.Selmer.exists_diagonal_mem_norm_ge`: diagonal operators, one for each vector of a basis, are
  combined into one operator with an eigenvalue at each vector at least as large in norm.
* `New.Selmer.isRoot_hecke_chain`: if det (1 − u(g)) = 0 for all g, the Hecke polynomial at a split
  place w ∤ ℓ has the chain of roots X₀, X₀q, …, X₀q^(t−1), where q is the norm of w and
  ι(X₀) = χ(Frob_w)⁻¹.
* `New.Selmer.eventually_exists_hasRootChain`: for most Frobenius elements φ, if u has integral
  characteristic polynomials with root 1 and that of u(φ) is congruent to a product of S and ∏_{j<t}
  (X − c(φ)^j), with c the inverse cyclotomic character, for a polynomial S with ‖S(1)‖ ≥ 1, the
  rescaled Hecke polynomial is ∏ (X − q^i) times a divisor of an integral polynomial with value 1 at
  1.
* `New.Selmer.orthogonal_mem_invtSubmodule_heckePolyOnForms`, `New.Selmer.le_of_isotypic_mem`: the
  orthogonal complement of a Hecke-stable subspace Z is Hecke stable, and Z lies in a subspace N
  once every nonzero form of Z in an isotypic space lies in N.
-/

@[expose] public section

/-!
## A single operator from several diagonal operators

Take operators that are diagonal in one basis, one for each basis vector. Some integral combination
has at every basis vector an eigenvalue of norm at least that of the operator chosen for it, since
finitely many hyperplanes do not cover a space over the infinite residue field of `ℚ̄_ℓ`.
-/

section DeterminantBound

open Module Matrix NormedField

/-- Let `Good` be a set of operators on `Z` that contains every combination of `m` of its members
with `ℓ`-adically integral coefficients. If for each `k` the operator that is diagonal in the basis
`b` with eigenvalues `l k` lies in `Good`, then some operator in `Good`, diagonal in `b`, has
eigenvalues `μ k` with `‖μ k‖ ≥ ‖l k k‖` for every `k`. Norms are `ℓ`-adic, through the fixed
isomorphism `ιℓ` from `ℂ` to `ℚ̄_ℓ`. -/
lemma New.Selmer.exists_diagonal_mem_norm_ge {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {Z : Type}
    [AddCommGroup Z] [Module ℂ Z] {m : ℕ} (b : Basis (Fin m) ℂ Z) {Good : Set (Module.End ℂ Z)}
    (h_comb : ∀ (G : Fin m → Module.End ℂ Z) (d : Fin m → PadicAlgCl ℓ),
      (∀ p : Fin m, G p ∈ Good) → (∀ p : Fin m, ‖d p‖ ≤ 1) →
        ∑ p : Fin m, ιℓ.symm (d p) • G p ∈ Good)
    (l : Fin m → Fin m → ℂ) (h_good : ∀ k : Fin m, Matrix.toLin b b (diagonal (l k)) ∈ Good) :
    ∃ μ : Fin m → ℂ, Matrix.toLin b b (diagonal μ) ∈ Good ∧
      ∀ k : Fin m, ‖ιℓ (l k k)‖ ≤ ‖ιℓ (μ k)‖ := by
  -- Pull back the `ℓ`-adic valuation along `ιℓ : ℂ ≃+* ℚ̄_ℓ` and apply Tau Ceti's diagonal theorem.
  let v : Valuation ℂ NNReal := (valuation (K := PadicAlgCl ℓ)).comap ιℓ.toRingHom
  let e : v.valuationSubring ≃+* (valuation (K := PadicAlgCl ℓ)).valuationSubring :=
    { toFun x := ⟨ιℓ x.1, x.2⟩
      invFun y := ⟨ιℓ.symm y.1, by
        change valuation (ιℓ (ιℓ.symm y.1)) ≤ 1
        rw [ιℓ.apply_symm_apply]; exact y.2⟩
      left_inv x := Subtype.ext (ιℓ.symm_apply_apply x.1)
      right_inv y := Subtype.ext (ιℓ.apply_symm_apply y.1)
      map_mul' _ _ := Subtype.ext (map_mul ιℓ _ _)
      map_add' _ _ := Subtype.ext (map_add ιℓ _ _) }
  have : Infinite (IsLocalRing.ResidueField v.valuationSubring) :=
    (IsLocalRing.ResidueField.mapEquiv e).toEquiv.infinite_iff.mpr inferInstance
  obtain ⟨μ, hμ_good, hμ_le⟩ := v.exists_toLin_diagonal_mem_and_map_le b
    (fun G c hG hc ↦ by
      simpa [RingEquiv.symm_apply_apply] using
        h_comb G (fun p ↦ ιℓ (c p)) hG (fun p ↦ by exact_mod_cast hc p))
    l h_good
  exact ⟨μ, hμ_good, fun k ↦ by exact_mod_cast hμ_le k⟩

/-- Let `Λ` be an operator on a complex space `Z` of finite dimension `N`, and `ιℓ` the fixed
isomorphism from `ℂ` to `ℚ̄_ℓ`. If `c * ιℓ μ` has norm at least `ε` for every eigenvalue `μ` of
`Λ`, then `c ^ N * ιℓ (det Λ)` has norm at least `ε ^ N`. -/
lemma New.Selmer.pow_finrank_le_nnnorm_det {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {Z : Type}
    [AddCommGroup Z] [Module ℂ Z] [Module.Finite ℂ Z] (Λ : Module.End ℂ Z) (c : PadicAlgCl ℓ)
    {ε : NNReal} (h_eig : ∀ μ : ℂ, Λ.HasEigenvalue μ → ε ≤ ‖c * ιℓ μ‖₊) :
    ε ^ finrank ℂ Z ≤ ‖c ^ finrank ℂ Z * ιℓ (LinearMap.det Λ)‖₊ := by
  -- Over `ℂ` the determinant is the product of the roots of the characteristic polynomial, with
  -- multiplicity; these roots are the eigenvalues, and there are `finrank ℂ Z` of them.
  have h_card : Multiset.card Λ.charpoly.roots = finrank ℂ Z := by
    rw [IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree]
  have h_det : c ^ finrank ℂ Z * ιℓ (LinearMap.det Λ) =
      (Λ.charpoly.roots.map fun μ ↦ c * ιℓ μ).prod := by
    rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), map_multiset_prod,
      Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, h_card]
  rw [h_det, Multiset.nnNorm_prod_map, ← h_card, ← Multiset.card_map fun μ ↦ ‖c * ιℓ μ‖₊]
  refine Multiset.pow_card_le_prod (Multiset.forall_mem_map_iff.2 fun μ hμ ↦ h_eig μ ?_)
  exact (Module.End.hasEigenvalue_iff_isRoot_charpoly Λ μ).2 (Polynomial.isRoot_of_mem_roots hμ)

end DeterminantBound

namespace New.Selmer

/-!
## The Hecke polynomial as a chain times an integral factor

Congruences are coefficientwise modulo the maximal ideal of the integers of ℚ̄_ℓ (norm < 1).
-/

section HeckeString

open Matrix Polynomial Fintype GaloisRep ComplexOrder IsUltrametricDist Patching

variable {ℓ : ℕ} [ThePrime ℓ]

/-- Let B be monic, C integral, AB ≡ C ≡ A'B coefficientwise modulo the maximal ideal of the
integers `intQpBar ℓ` of ℚ̄_ℓ, and ‖A'(1)‖ ≥ 1. Then A divides an integral polynomial e with
e(1) = 1. -/
lemma exists_integral_multiple_eval_one {A A' B C : (PadicAlgCl ℓ)[X]} (hB : B.Monic)
    (hC : ∀ i : ℕ, ‖C.coeff i‖ ≤ 1) (hAB : ∀ i : ℕ, ‖(A * B - C).coeff i‖ < 1)
    (hA'B : ∀ i : ℕ, ‖C.coeff i - (A' * B).coeff i‖ < 1) (hA'_one : 1 ≤ ‖eval 1 A'‖) :
    ∃ e : (intQpBar ℓ)[X], A ∣ e.map (intQpBar ℓ).subtype ∧ e.eval 1 = 1 := by
  obtain ⟨e, he_dvd, he_int, he_one⟩ := hB.exists_dvd_eval_eq_one hC hAB
    (fun i ↦ by simpa only [coeff_sub, norm_sub_rev] using hA'B i) norm_one.le hA'_one
  obtain ⟨e₀, rfl⟩ : ∃ e₀ : (intQpBar ℓ)[X], e₀.map (intQpBar ℓ).subtype = e :=
    (mem_lifts _).mp <| (lifts_iff_coeff_lifts _).mpr fun i ↦ ⟨⟨_, he_int i⟩, rfl⟩
  refine ⟨e₀, he_dvd, Subtype.ext ?_⟩
  change (intQpBar ℓ).subtype (e₀.eval 1) = 1
  rwa [← eval_one_map]

/-- Let `p` be a polynomial over an ultrametric normed field, and let `y^j − 1` have norm one for
`1 ≤ j ≤ deg p`. Then for some `i` every root `μ` of `p` has `‖1 − y^i μ‖ ≥ 1`, that is, `y^i μ` is
not congruent to one modulo the maximal ideal. -/
lemma exists_one_le_nnnorm_one_sub_pow_mul_root {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p : K[X]} {y : K}
    (hy : ∀ j ∈ Set.Icc 1 p.natDegree, ‖y ^ j - 1‖ = 1) :
    ∃ i : ℕ, ∀ μ ∈ p.roots, 1 ≤ ‖1 - y ^ i * μ‖₊ := by
  obtain ⟨i, -, hi⟩ := p.exists_le_natDegree_forall_mem_roots_one_le_norm_one_sub_pow_mul
    fun j hj1 hj2 ↦ (hy j ⟨hj1, hj2⟩).ge
  exact ⟨i, hi⟩

/-- Let `T` be a continuous map from a topological space `X` to `n × n` matrices over an
algebraically closed ultrametric normed field `K`. Let `δ_i` be a sequence in `X` with
`T(δ_i) = y^i A`, and let `y^j − 1` have norm one for `1 ≤ j ≤ 4n + 2`. Then for some `i`,
`‖det(1 − T(φ))‖ ≥ 1` for all `φ` near `δ_i`. -/
lemma exists_eventually_one_le_norm_eval_charpoly {X K n : Type*} [TopologicalSpace X]
    [NormedField K] [IsAlgClosed K] [IsUltrametricDist K] [Fintype n] [DecidableEq n]
    {T : X → Matrix n n K} (hT : Continuous T) (δ : ℕ → X) {y : K} {A : Matrix n n K}
    (hTδ : ∀ i : ℕ, T (δ i) = y ^ i • A) (hy : ∀ j ∈ Set.Icc 1 (4 * card n + 2), ‖y ^ j - 1‖ = 1) :
    ∃ i : ℕ, ∀ᶠ φ : X in nhds (δ i), 1 ≤ ‖(T φ).charpoly.eval 1‖ := by
  -- Choose i with 1 ≢ y^i μ for the eigenvalues μ of A. The bound on det(1 − T(φ)) is open.
  obtain ⟨i, hi⟩ : ∃ i : ℕ, ∀ μ ∈ A.charpoly.roots, 1 ≤ ‖1 - y ^ i * μ‖₊ :=
    exists_one_le_nnnorm_one_sub_pow_mul_root fun j hj ↦
      hy j ⟨hj.1, hj.2.trans (by rw [charpoly_natDegree_eq_dim]; omega)⟩
  have h_one_le : 1 ≤ ‖(1 - T (δ i)).det‖₊ := by
    rw [hTδ, det_one_sub_smul_eq_prod_roots_of_isAlgClosed, Multiset.nnNorm_prod_map]
    exact Multiset.one_le_prod_map hi
  -- The open unit ball is closed, so its complement pulls back to a neighbourhood of δ i.
  have h_closed : IsClosed ((fun φ : X ↦ (1 - T φ).det) ⁻¹' Metric.ball 0 1) :=
    (isClosed_ball 0 1).preimage ((continuous_const.sub hT).matrix_det)
  have h_mem : δ i ∈ ((fun φ : X ↦ (1 - T φ).det) ⁻¹' Metric.ball 0 1)ᶜ := by
    simpa using NNReal.coe_mono h_one_le
  use i
  filter_upwards [h_closed.compl_mem_nhds h_mem] with φ hφ
  simpa [eval_charpoly] using hφ

/-- Let `M` be an `n × n` matrix over a normed field and `u` a scalar of norm one. Call two numbers
congruent if their difference has norm less than one. If the `i`-th coefficients of `H` and of
`char M` are congruent, then so are those of `u^n · H(u⁻¹X)` and `char (uM)`. -/
lemma norm_coeff_comp_sub_charpoly_smul_lt_one {K n : Type*} [NormedField K] [Fintype n]
    [DecidableEq n] {M : Matrix n n K} {H : K[X]} {u : K} (hu : ‖u‖ = 1)
    {i : ℕ} (h_lt : ‖(M.charpoly - H).coeff i‖ < 1) :
    ‖(C (u ^ card n) * H.comp (C u⁻¹ * X) - (u • M).charpoly).coeff i‖ < 1 := by
  have hu_ne : u ≠ 0 := norm_pos_iff.1 (one_pos.trans_eq hu.symm)
  have h_coeff : (u • M).charpoly.coeff i * u ^ i = u ^ card n * M.charpoly.coeff i := by
    simpa only [comp_C_mul_X_coeff, coeff_C_mul] using
      congrArg (fun P : K[X] ↦ P.coeff i) (Matrix.charpoly_smul_comp_C_mul_X M u)
  rw [coeff_sub, coeff_C_mul, comp_C_mul_X_coeff, inv_pow, ← mul_assoc,
    ← div_eq_mul_inv, (eq_div_iff (pow_ne_zero i hu_ne)).2 h_coeff, ← sub_div, ← mul_sub]
  simpa [norm_div, norm_mul, norm_pow, hu, norm_sub_rev] using h_lt

/-- If `S : K[X]` mapped by a ring homomorphism `φ : K →+* L` annihilates a matrix
`M : Matrix n n L`, and `(u • M).charpoly` has `1` as a root where `u : Lˣ` equals `φ a⁻¹`, then
`a` is a root of `S`. -/
private lemma isRoot_of_aeval_map_eq_zero_of_isRoot_charpoly_smul {K L n : Type*}
    [Field K] [Field L] [Fintype n] [DecidableEq n] {φ : K →+* L}
    {M : Matrix n n L} {S : K[X]} {u : Lˣ} {a : K} (hu : (u : L) = φ a⁻¹)
    (h_kill : aeval M (S.map φ) = 0) (h_one : ((u : L) • M).charpoly.IsRoot 1) :
    S.IsRoot a := by
  have h_kill_twist : aeval ((u : L) • M) ((S.map φ).comp ((u : L)⁻¹ • X)) = 0 := by
    rw [aeval_comp, map_smul, aeval_X, inv_smul_smul₀ u.ne_zero]
    exact h_kill
  have h_root_twist := isRoot_of_isRoot_charpoly h_kill_twist h_one
  rw [hu, IsRoot, eval_comp, eval_smul, eval_X, smul_eq_mul, mul_one, map_inv₀, inv_inv]
    at h_root_twist
  exact .of_map h_root_twist φ.injective

/-- If s⁻¹ is an arithmetic Frobenius at a place `A` of `Ω` over w ∤ ℓ, that is, s is a geometric
one, then χ(s) = ι(X₀⁻¹), where X₀ = `O.charW.frobValue r w` and ι = `ιℓ` is the fixed isomorphism
from ℂ to ℚ̄_ℓ. -/
lemma normalizingAvatar_eq_of_isFrob [PadicIso ℓ] {P : Parameters} {D : Data P} {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] (O : DescentPair D.E r n)
    {w : FinPlace D.E} {A : ClosurePlace} (hA : IsPlaceOver A w) (hℓ : ↑ℓ ∉ w.asIdeal)
    {s : AbsGal D} (hs_inv : IsFrob A w.q s⁻¹) :
    (normalizingAvatar O s).val = ιℓ (O.charW.frobValue r w)⁻¹ := by
  simpa using normalizingAvatar_eq_of_isFrob_inv (O := O) hA hℓ 1 (s := s) (by rwa [pow_one])

variable {P : Parameters} {D : Data P} {r n : Type} [Fintype n] [DecidableEq n] [PadicIso ℓ]
  [Fintype r] [DecidableEq r]

section RootChain

variable {O : DescentPair D.E r n} {x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp)}
  {f : (stdSpace D.E n).forms (O.columnCount, O.detExp)} (hf : f ∈ x.val) (hf_ne : f ≠ 0)
  (h_one : ∀ g : Gal(Ω/D.E), (normalizedRep O x.galRep g).val.charpoly.IsRoot 1)
include hf hf_ne h_one

/-- Let `f` be a nonzero form on the definite space V of highest weight `(O.columnCount, O.detExp)`:
column numbers and a power of the determinant at each infinite place. Let `f` lie in the isotypic
space `x`, a space of forms with given Hecke eigenvalues at almost all places. Let
χ = `normalizingAvatar O` be the ℓ-adic character attached, via ιℓ, to the Hecke character of W.
Assume every g in Gal(Ω/E) has eigenvalue 1 on `normalizedRep O x.galRep`, the twist of `x.galRep`
by χ. Let w ∤ ℓ be a split place of norm q where `f` has Hecke polynomial S. Then each X₀q^i with
i < n − r is a root of S. Here X₀ = `O.charW.frobValue r w` is the inverse of χ at a geometric
Frobenius, read in ℂ. -/
lemma isRoot_hecke_chain {w : FinPlace D.E} {hw : star w ≠ w} {S : ℂ[X]} {i : ℕ}
    (hℓ : ↑ℓ ∉ w.asIdeal)
    (hS : HasHeckePolyAt f.val w hw S) (hi : i < O.rankDiff) :
    S.IsRoot (O.charW.frobValue r w * w.q ^ i) := by
  have : Nonempty n := Fintype.card_pos_iff.mp O.rank_lt.pos
  -- A geometric Frobenius `s⁻¹` at `w` has eigenvalue one on the normalised representation, which
  -- makes `frobValue` a root of `S`; as `‖frobValue‖ ^ 2 = w.q ^ card r`, unitarity gives the whole
  -- chain (`Patching.isRoot_chain_of_norm`).
  have hA : IsPlaceOver (placeOver w) w := w.isPlaceOver_placeOver
  obtain ⟨s, _⟩ : ∃ s : AbsGal D, IsFrob (placeOver w) w.q s := hA.exists_isFrob (AbsGal D)
  have hs_inv : IsFrob (placeOver w) w.q s⁻¹⁻¹ := by rwa [inv_inv]
  -- Local-global compatibility: the Hecke polynomial kills geometric Frobenius.
  have h_compat : IsCompatibleAt f.val (card n) w x.galRep (placeOver w) :=
    (sphericalCompat_std w).isCompatibleAt f.property (x.isEigenform hf hf_ne)
      (x.attached_galRep hf hf_ne) hS.1 hA
  have h_kill : aeval (x.galRep s⁻¹).val (S.map ιℓ.toRingHom) = 0 :=
    (h_compat.polyKillsAt hS (s := s⁻¹) hs_inv).1 (hA.valuation_natCast_eq_one_iff.2 hℓ)
  have h_root : S.IsRoot (O.charW.frobValue r w) :=
    isRoot_of_aeval_map_eq_zero_of_isRoot_charpoly_smul
      (normalizingAvatar_eq_of_isFrob O hA hℓ hs_inv) h_kill (h_one s⁻¹)
  have h_norm : ‖O.charW.frobValue r w‖ ^ 2 * w.q ^ O.rankDiff = w.q ^ card n := by
    simp [AutChar.frobValue, sq, ← mul_pow, ← pow_add, O.rank_lt.le]
  obtain ⟨h_sph, t, h_poly, h_eig⟩ := hasHeckePolyAt_iff_localFormRep.1 hS
  exact Patching.isRoot_chain_of_norm isUnitary_localFormRep h_sph hf_ne h_poly h_eig h_root h_norm
    hi

/-- Let `O` be a descent pair, `f` a nonzero form on V in the space `x` of forms of weight
`(O.columnCount, O.detExp)` with given Hecke eigenvalues, and let every g in Gal(Ω/E), Ω an
algebraic closure of ℚ, have the eigenvalue 1 on the twist of `x.galRep` by the ℓ-adic character
χ = `normalizingAvatar O`. Let σ = `y.frob` be a geometric Frobenius at a split place w = `y.place`,
w ∤ ℓ, of norm q, where `f` has Hecke polynomial H, and ι = `ιℓ` the fixed isomorphism from ℂ to
ℚ̄_ℓ. Then ∏_{i<n−r}(X − q^i) divides H(ι⁻¹(χ(σ))⁻¹·X). -/
lemma prod_X_sub_C_dvd_comp_of_hasHeckePolyAt (y : FrobeniusDatum D.E)
    {hw : star y.place ≠ y.place} {H : ℂ[X]} (hℓ : ↑ℓ ∉ y.place.asIdeal)
    (hH : HasHeckePolyAt f.val y.place hw H) :
    ∏ i ∈ Finset.range O.rankDiff, (X - C (y.place.q ^ i : ℂ)) ∣
      H.comp (C (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ * X) := by
  have h_chi : (normalizingAvatar O y.frob).val = ιℓ (O.charW.frobValue r y.place)⁻¹ :=
    normalizingAvatar_eq_of_isFrob O y.isPlaceOver hℓ y.isFrob_inv
  have h_inj : Function.Injective fun i : ℕ ↦ (y.place.q ^ i : ℂ) :=
    (pow_right_strictMono₀ (Nat.one_lt_cast.2 y.place.one_lt_q)).injective
  rw [h_chi, RingEquiv.symm_apply_apply, inv_inv]
  refine Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C h_inj).set_pairwise _) fun i hi ↦ ?_
  rw [dvd_iff_isRoot, IsRoot, eval_comp, eval_mul, eval_C, eval_X]
  exact isRoot_hecke_chain hf hf_ne h_one hℓ hH (Finset.mem_range.1 hi)

omit hf hf_ne h_one in
/-- For a prime `ℓ` with fixed isomorphism `ιℓ : ℂ ≃+* ℚ̄_ℓ`, a finite type `n`, an `n × n`
matrix `M` over `ℚ̄_ℓ`, `H : ℂ[X]`, `χ : ℚ̄_ℓ` of norm one, `q : ℂ`, `t : ℕ`, and `S : ℚ̄_ℓ[X]`
with `‖S(1)‖ ≥ 1`, if `∏_{i<t} (X − q^i)` divides `H(ιℓ⁻¹(χ)⁻¹·X)`, `M.charpoly` is congruent
coefficientwise modulo the maximal ideal (norm less than one) to the image of `H` under `ιℓ`,
`(χ • M).charpoly` has coefficients of norm at most one, and `(χ • M).charpoly` is congruent to
`S · ∏_{j<t} (X − ιℓ(q)^j)`, then there exists an `ℓ`-adically integral polynomial
`e : EllAdicIntegers[X]` with `e(1) = 1` such that `H(ιℓ⁻¹(χ)⁻¹·X)` is `∏_{i<t} (X − q^i)` times
a divisor of `e` mapped into `ℂ` (`HasRootChain`). -/
private lemma exists_hasRootChain_of_charpoly_congr {M : Matrix n n (PadicAlgCl ℓ)}
    {H : ℂ[X]} {χ : PadicAlgCl ℓ} {q : ℂ} {t : ℕ} {S : (PadicAlgCl ℓ)[X]} (hχ : ‖χ‖ = 1)
    (h_chain : ∏ i ∈ Finset.range t, (X - C (q ^ i)) ∣ H.comp (C (ιℓ.symm χ)⁻¹ * X))
    (h_char : ∀ i : ℕ, ‖(M.charpoly - H.map ιℓ.toRingHom).coeff i‖ < 1)
    (h_int : ∀ i : ℕ, ‖(χ • M).charpoly.coeff i‖ ≤ 1) (hS : 1 ≤ ‖eval 1 S‖)
    (h_cong : ∀ i : ℕ,
      ‖(χ • M).charpoly.coeff i -
        (S * ∏ j ∈ Finset.range t, (X - C (ιℓ q ^ j))).coeff i‖ < 1) :
    ∃ e : EllAdicIntegers[X],
      HasRootChain H (e.map (algebraMap EllAdicIntegers ℂ)) q (ιℓ.symm χ)⁻¹ t ∧
      e.eval 1 = 1 := by
  -- The product of the X − q^i, with image B under `ιℓ`, divides `H(ιℓ⁻¹(χ)⁻¹·X)` with a quotient
  -- `T`. Since `M.charpoly` is congruent to `H.map ιℓ.toRingHom`, we get
  -- `χ^n · ιℓ(T) · B ≡ char (χ • M) ≡ S · B`, and `exists_integral_multiple_eval_one` applies.
  obtain ⟨T, hT⟩ := h_chain
  set B : (PadicAlgCl ℓ)[X] := ∏ j ∈ Finset.range t, (X - C (ιℓ q ^ j))
  -- The same factorisation after applying `ιℓ`.
  have hB : (∏ i ∈ Finset.range t, (X - C (q ^ i))).map ιℓ.toRingHom = B := by
    refine (Polynomial.map_prod _ _ _).trans (Finset.prod_congr rfl fun j _ ↦ ?_)
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_pow]
    rfl
  have hT_map : T.map ιℓ.toRingHom * B = (H.map ιℓ.toRingHom).comp (C χ⁻¹ * X) := by
    rw [mul_comm, ← hB, ← Polynomial.map_mul, ← hT, Polynomial.map_comp]
    simp only [Polynomial.map_mul, map_C, map_X, map_inv₀, RingEquiv.toRingHom_eq_ofClass,
      RingHom.coe_ofClass, RingEquiv.apply_symm_apply]
  have h_near (i : ℕ) :
      ‖(C (χ ^ card n) * T.map ιℓ.toRingHom * B - (χ • M).charpoly).coeff i‖ < 1 := by
    rw [mul_assoc, hT_map]
    exact norm_coeff_comp_sub_charpoly_smul_lt_one hχ (h_char i)
  obtain ⟨e, h_dvd, he_one⟩ :=
    exists_integral_multiple_eval_one (monic_prod_X_sub_C _ _) h_int h_near h_cong hS
  -- Carry the divisibility back to `ℂ` along the inverse of `ιℓ`.
  have h_back := Polynomial.map_dvd ιℓ.symm.toRingHom (dvd_of_mul_left_dvd h_dvd)
  rw [Polynomial.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Polynomial.map_id,
    Polynomial.map_map] at h_back
  -- `EllAdicIntegers` is `intQpBar ℓ`, mapped to `ℂ` through the inverse of `ιℓ`, by definition.
  exact ⟨e, ⟨T, hT, h_back⟩, he_one⟩

/-- Let `O` be a descent pair, `f` a nonzero form on V in the space `x` of forms with given Hecke
eigenvalues, and u the twist of `x.galRep` by the ℓ-adic character χ = `normalizingAvatar O`. Assume
that all characteristic polynomials of u are integral and have the root 1. Write t = `O.rankDiff` (=
n − r), ι = `ιℓ` for the isomorphism from ℂ to ℚ̄_ℓ and c = `cyclotomicInv` for the inverse
cyclotomic character. The following holds for most geometric Frobenius elements φ = `y.frob`, at
places w = `y.place`: every nonempty open subset of Gal(Ω/E) has a nonempty open part in which it
holds for almost all w. If det (X − u(φ)) is congruent, coefficientwise modulo the maximal ideal, to
S · ∏_{i<t} (X − c(φ)^i) with ‖S(1)‖ ≥ 1, then the rescaled Hecke polynomial H_w(X₀X) of `x`,
X₀ = ι⁻¹(χ(φ))⁻¹, is the chain ∏_{i<t} (X − q_w^i) times a divisor of an ℓ-adically integral
polynomial e with e(1) = 1 (`HasRootChain`). -/
lemma eventually_exists_hasRootChain
    (h_charpoly_int : ∀ (g : Gal(Ω/D.E)) (i : ℕ),
      ‖(normalizedRep O x.galRep g).val.charpoly.coeff i‖ ≤ 1) :
    ∀ᶠ y : FrobeniusDatum D.E in mostFrobenii D.E, ∀ S : (PadicAlgCl ℓ)[X], 1 ≤ ‖eval 1 S‖ →
      -- the characteristic polynomial at Frobenius is congruent to `S` times the chain
      (∀ i : ℕ,
        ‖(normalizedRep O x.galRep y.frob).val.charpoly.coeff i -
          (S * ∏ j ∈ Finset.range O.rankDiff,
            (X - C (cyclotomicInv ℓ D.E (PadicAlgCl ℓ) y.frob ^ j))).coeff i‖ < 1) →
      ∃ e : EllAdicIntegers[X],
        HasRootChain (x.heckePolyAt y.place) (e.map (algebraMap EllAdicIntegers ℂ)) y.place.q
          (ιℓ.symm (normalizingAvatar O y.frob).val)⁻¹ O.rankDiff ∧
        e.eval 1 = 1 := by
  have : Nonempty n := Fintype.card_pos_iff.mp O.rank_lt.pos
  -- For most Frobenius elements, `(x.galRep y.frob).val` approximates `x.heckePolyAt y.place`
  -- and the root chain divides the rescaled Hecke polynomial, so
  -- `exists_hasRootChain_of_charpoly_congr` applies with `χ = (normalizingAvatar O y.frob).val`
  -- and `q = y.place.q`.
  filter_upwards [(x.attached_galRep hf hf_ne).eventually_norm_coeff_le one_half_pos,
    tendsto_place_mostFrobenii.eventually (x.isEigenform hf hf_ne).2,
    tendsto_place_mostFrobenii.eventually (eventually_notMem_star_notMem ℓ ∅)]
    with y h_att h_eig ⟨_, _, hℓ⟩ S hS h_cong
  obtain ⟨_, h_hecke⟩ := h_eig y.prime_q
  let χ : PadicAlgCl ℓ := (normalizingAvatar O y.frob).val
  have hχ : ‖χ‖ = 1 := ContinuousMonoidHom.norm_apply_eq_one_of_compactSpace
    ⟨_, AlgHeckeChar.continuous_avatar _⟩ _
  have h_twist : (normalizedRep O x.galRep y.frob).val = χ • (x.galRep y.frob).val := rfl
  have h_approx (i : ℕ) :
      ‖((x.galRep y.frob).val.charpoly - (x.heckePolyAt y.place).map ιℓ.toRingHom).coeff i‖ < 1 :=
    (h_att y.frob rfl i).trans_lt one_half_lt_one
  have h_int := h_charpoly_int y.frob
  rw [h_twist] at h_int h_cong
  rw [cyclotomicInv_frob y hℓ, ← map_natCast ιℓ y.place.q] at h_cong
  exact exists_hasRootChain_of_charpoly_congr hχ
    (prod_X_sub_C_dvd_comp_of_hasHeckePolyAt hf hf_ne h_one y hℓ h_hecke)
    h_approx h_int hS h_cong

end RootChain

end HeckeString

/-!
## Hecke-stable subspaces of forms: orthogonal complements, eigenforms

Hecke-stable subspaces Z of the space `New.DescentPair.FormV` of forms on the definite space V of a
descent pair (`New.DescentPair`); `New.DescentPair.heckePolyOnForms` is the Hecke polynomial at a
split place as an operator.
-/

section HeckeStableSubspaces

open Patching LevelPlaces.LevelForm Submodule

/-- Let `O` be a descent pair over the CM field E = `D.E` of admissible data `D`, and `Z` a subspace
of `O.FormV`, the forms of the level and weight of `O` on its definite space, with their inner
product. If `Z` is Hecke-stable, then so is its orthogonal complement: the adjoint of a Hecke
polynomial operator at `w` is one at the conjugate place. -/
lemma orthogonal_mem_invtSubmodule_heckePolyOnForms {P : Parameters} {D : Data P} {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {Z : Submodule ℂ O.FormV} (hZ_stable : O.IsHeckeStable Z) : O.IsHeckeStable Zᗮ := by
  intro w hw hS X
  -- The adjoint of a Hecke operator at `w` is a Hecke operator at `star w`, and it preserves `Z`.
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem]
  refine fun y hy ↦ (mem_orthogonal Z _).2 fun z hz ↦ ?_
  have hS' : star w ∉ O.places.conjClosure := star_notMem_conjClosure hS
  have h_adj : inner ℂ (O.heckePolyOnForms hw hS X y) z =
      inner ℂ y (O.heckePolyOnForms (star_injective.ne hw) hS' (star X) z) :=
    innerAt_heckePolyOnForms (.refl ℂ) y z hw hS X
  rw [inner_eq_zero_symm, h_adj, inner_eq_zero_symm]
  exact (mem_orthogonal Z y).1 hy _ (hZ_stable (star w) (star_injective.ne hw) hS' (star X) hz)

/-- Every form `y : O.FormV`, viewed as a smooth form on the definite space `stdSpace D.E n`, is
fixed by `stdLevel D.E n ⊓ Gf.trivialOn n S` whenever `(S : Set (FinPlace D.E)) = O.places`. -/
private lemma toSmoothForm_mem_levelSpace {P : Parameters} {D : Data P} {r n : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] {O : DescentPair D.E r n}
    {S : Finset (FinPlace D.E)} (hS : (S : Set (FinPlace D.E)) = O.places) (y : O.FormV) :
    toSmoothForm y ∈ levelSpace ((stdSpace D.E n).formTranslation (O.columnCount, O.detExp))
      (stdLevel D.E n ⊓ Gf.trivialOn n S) := by
  -- An integral point `g` that is trivial at `S` lies in the level, so it fixes `y`.
  refine mem_levelSpace.2 fun ⟨g, hg⟩ ↦ ?_
  have h_level : g ∈ levelOf O.placeAt ⊥ := inf_trivialOn_le_levelOf (by rwa [hS] at hg)
  have h_alg := y.algFormRep_eq_self_of_mem h_level
  change (stdSpace D.E n).formTranslation (O.columnCount, O.detExp) g (toSmoothForm y) =
    (1 : ℂ) • toSmoothForm y
  rw [one_smul]
  exact Subtype.ext (congrArg Subtype.val h_alg)

/-- Let `O` be a descent pair over the CM field E = `D.E` of admissible data `D`, and `Z`, `N`
subspaces of `O.FormV`, the forms of the level and weight of `O` on its definite space
V = `stdSpace D.E n`. Let `Z` be stable under the Hecke polynomial operators `O.heckePolyOnForms`,
evaluated at the integers from zero to the rank, at all split places off the places of `O` and
their conjugates. If every form of `Z` that, viewed as a smooth form on V, is nonzero and lies in
an isotypic space lies in `N`, then `Z ≤ N`. -/
lemma le_of_isotypic_mem {P : Parameters} {D : Data P} {r n : Type} [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] {O : DescentPair D.E r n} {Z N : Submodule ℂ O.FormV}
    (hZ_stable : ∀ (w : FinPlace D.E) (hw : star w ≠ w) (hS : w ∉ O.places.conjClosure)
      (j : Fin (Fintype.card n + 1)), Z ∈ (O.heckePolyOnForms (w := w) hw hS (j : ℕ)).invtSubmodule)
    (h_iso : ∀ x : Isotypic (stdSpace D.E n) (O.columnCount, O.detExp), ∀ v : O.FormV, v ∈ Z →
      v.toSmoothForm ∈ x.val ∧ v.toSmoothForm ≠ 0 → v ∈ N) : Z ≤ N := by
  classical
  -- View the forms as smooth forms. The image `Z'` of `Z` is spherical off the chosen places `S`
  -- and stable under the Hecke operators off `S` and its conjugate, so it is spanned by eigenforms;
  -- these lie in `N`.
  let S : Finset (FinPlace D.E) := Finset.univ.image O.placeAt
  have hS : (S : Set (FinPlace D.E)) = O.places := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  let Z' : Submodule ℂ ((stdSpace D.E n).forms (O.columnCount, O.detExp)) := Z.map toSmoothForm
  let τ : Representation ℂ _ ((stdSpace D.E n).forms (O.columnCount, O.detExp)) :=
    (stdSpace D.E n).formTranslation (O.columnCount, O.detExp)
  have h_sph : Z' ≤ levelSpace τ (stdLevel D.E n ⊓ Gf.trivialOn n S) := by
    rintro _ ⟨y, -, rfl⟩
    exact toSmoothForm_mem_levelSpace hS y
  have h_stable (w : FinPlace D.E) (hw : star w ≠ w) (h_out : w ∉ S) (h_out' : star w ∉ S)
      (i : ℕ) : ∀ f ∈ Z', heckeSplit τ (w := w) hw i f ∈ Z' := by
    rintro _ ⟨y, hy, rfl⟩
    have h_off : w ∉ O.places.conjClosure := hS ▸ fun h ↦ h.elim h_out h_out'
    have h_poly (j : Fin (Fintype.card n + 1)) : heckePolyOp τ hw (j : ℕ) (toSmoothForm y) ∈ Z' :=
      ⟨O.heckePolyOnForms hw h_off (j : ℕ) y, hZ_stable w hw h_off j hy, rfl⟩
    -- The operators sending `toSmoothForm y` into `Z'` form a subspace containing the sampled
    -- Hecke polynomial operators, hence also every `heckeSplit`.
    exact heckeSplit_mem_of_heckePolyOp (Z'.comap (.applyₗ (toSmoothForm y))) h_poly i
  rw [← map_le_map_iff_of_injective (f := toSmoothForm) Subtype.val_injective]
  refine (le_span_isSphericalOff Z' h_sph h_stable).trans (span_le.2 ?_)
  rintro _ ⟨⟨v, hv, rfl⟩, Q, h_eig⟩
  obtain ⟨x, hx⟩ := exists_isotypic_of_isSphericalOff h_eig
  exact ⟨v, h_iso x v hv hx, rfl⟩

end HeckeStableSubspaces

end New.Selmer
