module

import TauCeti.Algebra.Polynomial.Eval.SemiconjScalar
import TauCeti.GroupTheory.Index.PrimeQuotient
import TauCeti.RingTheory.Valuation.Discrete.TameCharacter
import TauCeti.RingTheory.Valuation.ValuationSubring

import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Lib.GaloisRep.Main.AllRanks
public import Lib.LocalGL.Iwahori.SphericalExponents
public import Lib.GaloisRep.LocalGlobal.LocalFormTypes
public import Lib.Weil.Unramified.HeckeGL
import Lib.ClassField.Global.AlbertBrauerHasseNoether
import Lib.ClassField.Global.ArtinMap
import Lib.ClassField.Global.ExistenceTheorem
import Lib.ClassField.Places.DecompositionCompletion
import Lib.ClassField.Places.TameInertia
import Lib.GaloisRep.BaseChange.IwahoriEigenforms
import Lib.GaloisRep.Main.OddRank
import Lib.General.Algebra.LevelModulus
import Lib.General.NumberTheory.FrobeniusOrbits
import Lib.LocalGL.Iwahori.HeckeDegrees
import Lib.LocalGL.Iwahori.QuadraticRelation
import Lib.LocalGL.Iwahori.SortedExponents
import Lib.PadicComparison.Descent.TestCategory
import Lib.PadicHodge.Crystalline.Regularity

/-!
# Local-global compatibility at split places for Iwahori eigencharacters and parahoric types

Let `r` be an `ℓ`-adic Galois representation attached to an eigenform on a definite unitary group
over a CM field `E`, and let `w` be a split place. Level information on the form at `w` gives
polynomials that kill geometric Frobenius and inertia elements under `r`, in the sense of
`New.GaloisRep.PolyKillsAt`. At pro-`p` Iwahori level, with eigencharacter `New.torusChar ξ`, the
characters `ξ i` are tamely ramified and, when sorted, give the roots of such polynomials. For `w`
not above `ℓ`, when a parahoric subgroup acts by scalars there are analogous polynomials for the
Frobenius and inertia matrices. For the stabiliser in `GL_N(𝒪_w)` of a line modulo `w`, the Hecke
operator of `diag (ϖ, 1, …, 1)` acts like Frobenius on the image of `T - 1`, for the matrix `T` of
an inertia element, in the sense of an identity between traces. Here `p` is the residue
characteristic of `w`.

## Main definitions and results

* `New.GaloisRep.Attached.local_global_of_eigencharacter`: the main result, for `ξ i` sorted by size
  at a uniformiser.
* `New.Patching.IsParahoricCompatible`: commuting matrices `F`, `T` are killed by polynomials read
  off given scalars and an exponent that is not zero on a given vector.
* `New.Patching.isParahoricCompatible_galRep`: the Frobenius and inertia matrices have this property
  for a non-zero pro-`p` Iwahori fixed form on which a parahoric subgroup acts by scalars that tell
  its blocks apart.
* `New.Patching.hecke_eq_frob_on_parahoricEigenspace`: for the stabiliser in `GL_N(𝒪_w)` of a line
  modulo `w`, acting by a scalar character that is not of order dividing `N !` at the unit, the
  Hecke operator of `diag (ϖ, 1, …, 1)` acts like Frobenius on the image of `T - 1`, with `T` the
  inertia matrix, in the sense of an identity between traces.

Notions from other files:
* `New.GaloisRep.PolyKillsAt r A s P`: `P (r s) = 0` if `ℓ` is a unit at `A`; above `ℓ`, for every
  Weil pair `(s, k)`, `r` is potentially crystalline and `P` kills `New.Period.linearFrob`.
* `New.IsFrob A q σ`: `σ` stabilises `A` and acts as `x ↦ x ^ q` on its residue field.
* `New.Patching.localFormRep V κ hw`: the representation of `GL_N(E_w)`, with `N` the cardinality
  of `n`, on the forms of weight `κ` on `V` at the split place `w`.
* `New.IsIwahoriEigen ρ ξ x`: `x ≠ 0` is fixed by the pro-`p` Iwahori subgroup, and
  `U_t x = ξ t • x` for dominant diagonal `t`.
* `New.torusChar θ`: the character `t ↦ ∏ i, θ i (t i) * |t i| ^ (N - 1 - i)` of the diagonal torus
  of `GL_N`.

## Relation to the literature

Known; see `Lib.GaloisRep.LocalGlobal.LabelCompatibility` for sources.
-/

@[expose] public section

/-!
## Compatibility for a sorted Iwahori eigencharacter

Let `f` be an eigenform on the standard definite unitary group over the CM field `E`, `r` an
`ℓ`-adic Galois representation attached to it (`New.GaloisRep.Attached`), `w` a split place and `A`
a place of `Ω` above `w`. Suppose that at `w` the form is an eigenvector at the pro-`p` Iwahori
level (`New.IsIwahoriEigen`) for the torus character `New.torusChar ξ`, that is
`t ↦ ∏ i, ξ i (t i) * |t i| ^ (N - 1 - i)` with `N` the cardinality of `n`.
-/

namespace New

open Polynomial Valued Subgroup WithZero QuotientGroup Period Patching Fintype ComplexOrder Ideal
  MonoidHom Set Finite Algebra QZChar Int

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {E n : Type} [Field E] [CMType E]
  {w : FinPlace E} [Fintype n] [DecidableEq n]
  {κ : Weight E} {P : FinPlace E → ℂ[X]} {ξ : Fin (card n) → (LocField w)ˣ →* ℂˣ}
  {hw : Star.star w ≠ w} {f : (stdSpace E n).forms κ}

/-- Let `f` be a pro-`p` Iwahori eigenvector at `w` with eigencharacter `torusChar ξ`. Then the
absolute value and the characters `ξ i` are trivial on the `y` congruent to `1` modulo `w`. -/
lemma IsIwahoriEigen.apply_eq_one_of_principal_unit
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    {y : (LocField w)ˣ} (hy : v (y.val - 1) < 1) :
    normAbsChar.prod (MonoidHom.pi ξ) y = 1 := by
  obtain ⟨hf_ne, hf_fixed, hU⟩ := hf_iwahori
  have hy_val : v y.val = 1 := by simpa using v.map_one_add_of_lt hy
  -- The diagonal matrix `t` with `y` at `i` is dominant and lies in the pro-`p` Iwahori subgroup,
  -- so `U_t` is the identity on `f` and its eigenvalue is `1`.
  have h_torus_one (i : Fin (card n)) : (torusChar ξ (Pi.mulSingle i y)).val = 1 := by
    have h_dom : Pi.mulSingle i y ∈ dominantTorus := by
      simp [dominantTorus, Monotone, apply_ite, hy_val, Pi.mulSingle_apply]
    have h_mem : diagGL (Pi.mulSingle i y) ∈ proIwahori :=
      diagGL_mem_proIwahori.2 fun j ↦ by rcases eq_or_ne j i with rfl | hj <;> simp [*]
    have h_smul : (torusChar ξ (Pi.mulSingle i y)).val • f = f := by
      rw [← hU _ h_dom, compactMean_apply h_mem, compactMean_eq_self _ hf_fixed]
    exact smul_left_injective ℂ hf_ne (h_smul.trans (one_smul ℂ f).symm)
  simpa [normAbsChar, hy_val, funext_iff] using h_torus_one

/-- Let `f` be a pro-`p` Iwahori eigenvector at `w` with eigencharacter `torusChar ξ`. Then the
absolute value and the characters `ξ i` kill the `(q - 1)`-th power of every local unit, where
`q = w.q` is the size of the residue field. -/
lemma IsIwahoriEigen.char_pow_q_sub_one_eq_one
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    (y : (LocField w)ˣ) (hy : v y.val = 1) :
    normAbsChar.prod (MonoidHom.pi ξ) (y ^ (w.q - 1)) = 1 := by
  -- Fermat's little theorem in the residue field: `y ^ (w.q - 1)` is `1` modulo `w`,
  -- so `IsIwahoriEigen.apply_eq_one_of_principal_unit` applies to it.
  let a : (ResField w)ˣ :=
    .mk0 ⟦⟨y.val, hy.le⟩⟧ (mt (Valuation.residue_eq_residue_iff_sub_lt_one _).1 (by simp [hy]))
  have h_pow : (a : ResField w) ^ (w.q - 1) = 1 := by
    rw [← card_ResField]
    exact algebraMap_pow_card_pred_eq_one a
  exact hf_iwahori.apply_eq_one_of_principal_unit
    ((Valuation.residue_eq_residue_iff_sub_lt_one _).1 h_pow)

omit [PadicIso ℓ] [CMType E] in
/-- Let `s`, `φ` lie in the decomposition group of a place `A` above `w`, with `φ` a Frobenius. If
`∏ (X - a i)` kills `φ⁻¹`, with `a i ≠ 0`, and `∏ (X - α i * a i ^ m)` kills `s * φ⁻¹ ^ m` for all
`m > 0`, then `∏ (X - α i)` kills `s`. Here "kills" is `New.GaloisRep.PolyKillsAt` for `r`:
vanishing at the matrix away from `ℓ`, at the linear Frobenius above `ℓ`. -/
lemma GaloisRep.PolyKillsAt.of_mul_frob_pow [EmbeddedNumberField E] {r : GalRep ℓ E n}
    {A : ClosurePlace} {N : ℕ} {α a : Fin N → PadicAlgCl ℓ}
    {s φ : decompGroup Gal(Ω/E) A} (hA : IsPlaceOver A w) (hφ : IsFrob A w.q φ.val)
    (ha : ∀ i : Fin N, a i ≠ 0) (hφa : PolyKillsAt r A (φ⁻¹).val (∏ i : Fin N, (X - C (a i))))
    (hpow : ∀ m > (0 : ℕ),
      PolyKillsAt r A (s * φ⁻¹ ^ m).val (∏ i : Fin N, (X - C (α i * a i ^ m)))) :
    PolyKillsAt r A s.val (∏ i : Fin N, (X - C (α i))) := by
  -- Both clauses are `eval₂_prod_eq_zero_of_mul_pow`, the same statement for two elements of a
  -- ring: for the matrices `r s` and `r φ⁻¹` away from `ℓ`, and for `linearFrob` at `s` and at
  -- `φ⁻¹` above `ℓ`.
  refine ⟨fun hℓ ↦ ?_, ?_⟩
  · refine eval₂_prod_eq_zero_of_mul_pow (Algebra.commutes · (r s).val)
      (Algebra.commutes · (r φ⁻¹.val).val) (hφa.1 hℓ) (fun i ↦ (ha i).isUnit) fun m hm ↦ ?_
    change aeval ((r s).val * (r φ⁻¹.val).val ^ m) (∏ i : Fin N, (X - C (α i * a i ^ m))) = 0
    simpa using (hpow m hm).1 hℓ
  intro L _ d hs
  -- Above `ℓ` we have `w.q = ℓ ^ deg`, and `φ⁻¹` is a Weil element of degree `deg`.
  have hℓ_lt : A.valuation ℓ < 1 := by
    rw [show A = (intQpBar ℓ).comap L.e from L.inducesPlace.1.1.symm]
    exact valuation_comap_intQpBar_lt_one L.e
  obtain ⟨deg, hq, -⟩ := w.exists_q_eq_pow (hA.valuation_natCast_lt_one_iff.mp hℓ_lt)
  have hφW : IsWeilPair (L.toGp φ⁻¹) deg := by simpa [IsWeilPair, L.isFrob_iff, ← hq]
  obtain ⟨hpcr, hφ_kill⟩ := hφa.2 hφW
  refine ⟨hpcr, eval₂_prod_eq_zero_of_mul_pow (commute_coeffEnd_linearFrob hpcr hs)
    (commute_coeffEnd_linearFrob hpcr hφW) hφ_kill (fun i ↦ (ha i).isUnit) fun m hm ↦ ?_⟩
  -- `linearFrob` is multiplicative on Weil pairs.
  rw [← linearFrob_pow hpcr hφW, ← linearFrob_mul hpcr hs (hφW.pow m)]
  exact ((hpow m hm).2 (hs.mul (hφW.pow m))).2

/-- For a unitary representation `ρ` of `GL m (LocField w)` with invariant scalar product `B`,
a `localIntGL m w`-invariant vector `g`, and a bi-invariant Hecke function `c`, if
`B g (T y) = μ * B g y` for every spherical vector `y`, then `T g = μ • g`. -/
private lemma heckeFun_eq_smul_of_isUnitary {m : Type} [Fintype m] [DecidableEq m]
    {ρ : Rep.{0, 0, 0} ℂ (GL m (LocField w))} {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} (hB : IsUnitary ρ.ρ B)
    {c : GL m (LocField w) → ℂ} (hbi : IsHeckeFunction (localIntGL m w) c) {g : ρ}
    (hg : g ∈ levelSpace ρ.ρ (localIntGL m w)) {μ : ℂ}
    (h_eigen : ∀ y ∈ levelSpace ρ.ρ (localIntGL m w),
      B g (heckeFun ρ.ρ (localIntGL m w) c y) = μ * B g y) :
    heckeFun ρ.ρ (localIntGL m w) c g = μ • g := by
  let K : Subgroup (GL m (LocField w)) := localIntGL m w
  -- Let `T` be the Hecke operator of `c` and `T'` its adjoint, which commutes with `T` on
  -- spherical vectors.
  let T : Module.End ℂ ρ := heckeFun ρ.ρ K c
  let T' : Module.End ℂ ρ := heckeFun ρ.ρ K fun a ↦ starRingEnd ℂ (c a⁻¹)
  have hbi' : IsHeckeFunction K _ := hbi.dual (starRingEnd ℂ)
  have adjoint (y : ρ) (hy : y ∈ levelSpace ρ.ρ K) : B (T g) y = B g (T' y) :=
    (hbi.heckeFun_adjoint B hg hB.map_map_eq hy).2
  have normal : B (T g) (T g) = μ * B (T g) g := by
    rw [adjoint (T g) (hbi.heckeFun_mem hg), adjoint _ hg, ← h_eigen (T' g) (hbi'.heckeFun_mem hg)]
    exact congrArg _ (hbi.heckeFun_comm hbi' hg).symm
  have hTg : B g (T g) = μ * B g g := h_eigen g hg
  -- Hence `T g - μ • g` is orthogonal to `T g` and to `g`, so to itself.
  by_contra hne
  refine (hB.pos _ (sub_ne_zero.mpr hne)).ne' ?_
  change B (T g - μ • g) (T g - μ • g) = 0
  simp [normal, hTg]

namespace IsIwahoriEigen

variable (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
  [EmbeddedNumberField E]
include hf_iwahori

/-- Let the eigenform `f` for the system `P` of Hecke polynomials be a pro-`p` Iwahori eigenvector
at `w` with eigencharacter `torusChar ξ`. If the `ξ i` are unramified and `‖ξ i ϖ‖` is antitone in
`i` for a uniformiser `ϖ`, then some eigenform for the same system `P` is spherical at `w` with
Hecke roots `ξ i ϖ` (`New.HasHeckePolyAt`). -/
lemma exists_hasHeckePolyAt {ϖ : (LocField w)ˣ} (he : IsEigenform f.val P)
    (hϖ : v ϖ.val = WithZero.exp (-1))
    (hunr : ∀ y : (LocField w)ˣ, v y.val = 1 → ∀ i : Fin (card n), (ξ i y).val = 1)
    (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i ϖ).val‖) :
    ∃ g : (stdSpace E n).forms κ,
      IsEigenform g.val P ∧
      HasHeckePolyAt g.val w hw (∏ i : Fin (card n), (X - C (ξ i ϖ).val)) := by
  -- `f` gives an exponent `(torusChar ξ, B u)` with `u` in the span of the translates of `f`, for
  -- an invariant scalar product `B`. The form is the mean `g` of `u` over `K = GL_N(𝒪_w)`: it is
  -- not zero by `IsExponent.eq_zero_of_eq_zero_on_spherical`, and Satake's formula
  -- `IsExponent.apply_partialHecke` gives its Hecke eigenvalues.
  let ρ : Rep.{0, 0, 0} ℂ (GL (Fin (card n)) (LocField w)) := localFormRep (stdSpace E n) κ hw
  obtain ⟨B, hB⟩ : ∃ B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ, IsUnitary ρ.ρ B := ⟨_, isUnitary_localFormRep⟩
  obtain ⟨u, hu_mem, hu_ne, hexp⟩ := hf_iwahori.exists_isExponent hB self_mem_cyclicSpan
  let K : Subgroup (GL (Fin (card n)) (LocField w)) := localIntGL (Fin (card n)) w
  let S : Submodule ℂ ρ := levelSpace ρ.ρ K
  let g : (stdSpace E n).forms κ := compactMean ρ.ρ K u
  have hg : g ∈ S := compactMean_mem_levelSpace u
  have B_g (y : ρ) (hy : y ∈ S) : B g y = B u y := by
    rw [hB.compactMean_adjoint, compactMean_eq_self y hy]
  have hg_ne : g ≠ 0 := fun hzero ↦ hu_ne <|
    hexp.eq_zero_of_eq_zero_on_spherical hϖ hunr hξ_antitone fun y hy ↦ by
      simp [← B_g y hy, hzero]
  -- The Hecke eigenvalues are `e_j (ξ i ϖ) / q ^ (j (j - 1) / 2)`, with `e_j` elementary symmetric.
  let roots : Multiset ℂ := List.ofFn fun i : Fin (card n) ↦ (ξ i ϖ).val
  let t (j : ℕ) : ℂ := roots.esymm j / w.q ^ j.choose 2
  refine ⟨g, he.of_mem_cyclicSpan (by simpa using compactMean_mem_cyclicSpan 1 hu_mem) hg_ne,
    hasHeckePolyAt_iff_localFormRep.mpr ⟨hg, t, ?_, fun j ↦ ?_⟩⟩
  · -- Vieta's formula
    rw [show ∏ i : Fin (card n), (X - C (ξ i ϖ).val) = (roots.map (X - C ·)).prod by
      simp [roots, List.map_ofFn, Fin.prod_ofFn, Function.comp_def],
      Multiset.prod_X_sub_X_eq_sum_esymm]
    simp [roots, t, heckePoly, mul_div_cancel₀, mul_assoc, (zero_lt_one.trans w.one_lt_q).ne']
  -- Satake's formula says that `B g (T y) = t j * B g y` for spherical `y`.
  have hbi : IsHeckeFunction (A := ℂ) K _ := isHeckeFunction_basicDoubleCoset j
  refine heckeFun_eq_smul_of_isUnitary hB hbi hg fun y hy ↦ ?_
  change B g (heckeGL ρ.ρ j y) = t j * B g y
  rw [B_g (heckeGL ρ.ρ j y) (hbi.heckeFun_mem hy), B_g y hy, ← partialHecke_zero_eq_heckeGL]
  exact hexp.apply_partialHecke hϖ hy bot_le j

/-- Let `f` be a pro-`p` Iwahori eigenvector at `w` with eigencharacter `torusChar ξ`. If
`‖ξ i (uniformizer w)‖` is antitone in `i`, so is `‖ξ i x‖` for `x` of order `k ≥ 0`. -/
lemma antitone_norm (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i (uniformizer w)).val‖)
    {x : (LocField w)ˣ} {k : ℕ} (hx_val : v x.val = WithZero.exp (-k : ℤ)) :
    Antitone fun i : Fin (card n) ↦ ‖(ξ i x).val‖ := by
  exact v.antitone_norm_of_unit_pow_eq_one w.q_sub_one_pos
    (fun y hy i ↦ congrFun (congrArg Prod.snd (hf_iwahori.char_pow_q_sub_one_eq_one y hy)) i)
    (v_uniformizer w) hx_val hξ_antitone

/-- Let `f` be a pro-`p` Iwahori eigenvector at `w` with eigencharacter `torusChar ξ`. If `x` has
order `k > 0`, the `y` with `(|y|, ξ y)` a power of `(|x|, ξ x)` form a subgroup of finite index. -/
lemma finiteIndex_comap_zpowers {x : (LocField w)ˣ} {k : ℕ}
    (hx_val : v x.val = WithZero.exp (-k : ℤ)) (hk : 0 < k) :
    ((zpowers (normAbsChar.prod (MonoidHom.pi ξ) x)).comap
      (normAbsChar.prod (MonoidHom.pi ξ))).FiniteIndex := by
  -- The subgroup contains the `k * (q - 1)`-th powers, which have finite index.
  have : NeZero (k * (w.q - 1)) := ⟨(mul_pos hk w.q_sub_one_pos).ne'⟩
  have : (powMonoidHom (α := (LocField w)ˣ) (k * (w.q - 1))).range.FiniteIndex :=
    ⟨(index_pow_local_le _ w).1⟩
  refine finiteIndex_of_le <| (v.powMonoidHom_range_le_comap_zpowers (fun y hy i ↦
    congrFun (congrArg Prod.snd (hf_iwahori.char_pow_q_sub_one_eq_one y hy)) i) hx_val).trans
    fun _ ⟨a, ha⟩ ↦ ⟨a, by
      simpa [normAbsChar, ← zpow_mul, mul_comm] using congrArg
        ((zpowersHom ℂˣ (Units.mk0 (Nat.card 𝓀[LocField w] : ℂ) NeZero.out)).prodMap (.id _)) ha⟩

/-- Let `f` be a pro-`p` Iwahori eigenvector at `w` with eigencharacter `torusChar ξ`, and let `A`
be a place above `w`. If `x` and `y` have the same local Artin symbol at `A`,
then the absolute value and the `ξ i` agree at `x` and `y`. -/
lemma eq_of_localArtin_eq {A : ClosurePlace} (hA : IsPlaceOver A w) {x y : (LocField w)ˣ}
    (hart : localArtin Gal(Ω/E) A w y = localArtin Gal(Ω/E) A w x) :
    normAbsChar.prod (MonoidHom.pi ξ) y = normAbsChar.prod (MonoidHom.pi ξ) x := by
  -- Take a uniformiser `π` in `E` and `z` with `z ^ (q - 1) = π`. The symbol of the unit `y / x` is
  -- trivial, so by the tame symbol `y / x` is congruent to `z / z = 1`.
  obtain ⟨π, hπ, -⟩ := hA.exists_uniformizer Gal(Ω/E)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E Ω π) w.q_sub_one_pos
  have hz_ne : z ≠ 0 := ne_zero_pow w.q_sub_one_pos.ne' (by simp [hz])
  have h_symb : localArtin Gal(Ω/E) A w (y / x) = 1 := (div_mem_ker_iff _).mpr hart
  have hunit : v (y / x).val = 1 := by simp [hA.valuation_eq_of_localArtin_eq hart]
  have h_one : v ((y / x).val - 1) < 1 := by
    simpa [hz_ne] using
      hA.valuation_sub_lt_one_iff_of_localArtin_eq (s := 1) (x := 1) (hA.isUniformizer_iff.mpr hπ)
        hunit h_symb hz
  exact (div_mem_ker_iff _).mp (hf_iwahori.apply_eq_one_of_principal_unit h_one)

end IsIwahoriEigen

omit [DecidableEq n] in
/-- Let `ξ i` be characters of the completion at `w` and let `x` have order `k`. If `(|y|, ξ y)` is
a power of `(|x|, ξ x)` for every `y`, then `x` is a uniformiser and the `ξ i` are unramified. -/
lemma IsIwahoriEigen.order_eq_one_and_unramified [EmbeddedNumberField E] {x : (LocField w)ˣ}
    {k : ℕ} (hx_val : v x.val = WithZero.exp (-k : ℤ))
    (hgen : ∀ y : (LocField w)ˣ,
      normAbsChar.prod (MonoidHom.pi ξ) y ∈ zpowers (normAbsChar.prod (MonoidHom.pi ξ) x)) :
    k = 1 ∧
    ∀ y : (LocField w)ˣ, v y.val = 1 → ∀ i : Fin (card n), (ξ i y).val = 1 := by
  -- Compare absolute values through the injectivity of `a ↦ q ^ a`.
  have hq_inj {a b : ℤ} : (w.q : ℂ) ^ a = w.q ^ b ↔ a = b :=
    (zpow_right_strictMono₀ (by simp : (1 : ℂ) < w.q)).injective.eq_iff
  refine (v.eq_one_and_unramified_of_forall_mem_zpowers (v_uniformizer w) hx_val fun y ↦
    ?_).imp_right fun h y hy i ↦ congrArg Units.val (h y hy i)
  obtain ⟨a, ha⟩ := hgen y
  refine ⟨a, Prod.ext (Multiplicative.toAdd.injective <| hq_inj.mp ?_) (Prod.ext_iff.mp ha).2⟩
  simpa [← zpow_mul, mul_comm, coe_normAbsChar_locField, norm_locField_eq_q_zpow] using
    congrArg Units.val (Prod.ext_iff.mp ha).1

variable [Nonempty n] [WeilData E]

/-- If a prime `p` divides the finite index of a subgroup `D` of a commutative group `G`, there is a
non-trivial character `χ` of `G` with values in `ℚ/ℤ` that is killed by `p` and trivial on `D`. -/
lemma exists_char_trivial_of_prime_dvd_index {G : Type} [CommGroup G] (D : Subgroup G)
    [D.FiniteIndex] {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ D.index) :
    ∃ (χ : G →* Multiplicative QZ) (x₀ : G),
      χ x₀ ≠ 1 ∧ (∀ y : G, χ y ^ p = 1) ∧ ∀ y ∈ D, χ y = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨χ, x₀, hx₀, hp_kill, hD⟩ := D.exists_hom_of_prime_dvd_index hp hp_dvd
    (ζ := Multiplicative.ofAdd (QZ.ofZMod p 1))
    (by simp [← ofAdd_nsmul, ← map_nsmul, ZMod.natCast_self])
  exact ⟨χ, x₀, by simp [hx₀, map_ne_zero_iff _ QZ.ofZMod_injective], hp_kill, hD⟩

/-- If a character `χ` of `G` is trivial on the subgroup `D` of finite index and on the image of
`N : G' →* G` but not at `x₀`, then the preimage of `D` under `N` has smaller index than `D`. -/
lemma index_comap_lt_of_char_ne_one {G G' M : Type*} [CommGroup G] [Group G'] [Group M]
    {D : Subgroup G} [D.FiniteIndex] {N : G' →* G} {χ : G →* M} {x₀ : G} (hχ₀ : χ x₀ ≠ 1)
    (hχD : ∀ y ∈ D, χ y = 1) (hχN : ∀ z : G', χ (N z) = 1) :
    (D.comap N).index < D.index := by
  -- The class of `x₀` modulo `D` is not in the image of `G'`.
  rw [← ker_mk' D, comap_ker, index_ker, ker_mk']
  refine card_subtype_lt (x := (x₀ : G ⧸ D)) fun ⟨z, hz⟩ ↦ hχ₀ ?_
  have h_mem : (N z)⁻¹ * x₀ ∈ D := QuotientGroup.eq.1 hz
  simpa [hχN] using hχD _ h_mem

/-- The unramified case of `New.GaloisRep.Attached.local_global_of_eigencharacter`. Let `r` be
attached to the Hecke polynomials `P` of the eigenform `f` on the standard space over the CM field
`E`, where `f` is a pro-`p` Iwahori eigenvector at the split place `w` for `torusChar ξ`, each `ξ i`
is trivial on units, and `‖ξ i ϖ‖` is antitone in `i` for a uniformiser `ϖ`. If `A` lies above `w`
and `s⁻¹` is a Frobenius at `A`, then `r` is of finite type at `A` (trivial on inertia near `1` if
`ℓ` is a unit at `A`, and potentially crystalline), its Hodge–Tate jumps at `A` are
`jumps κ (card n)`, and `∏ i, (X - ιℓ (ξ i ϖ))` kills `r(s)` at `A` in the sense of
`New.GaloisRep.PolyKillsAt`. -/
lemma GaloisRep.Attached.local_global_of_eigencharacter_of_unramified
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {r : GalRep ℓ E n} {A : ClosurePlace} (he : IsEigenform f.val P)
    (hr : Attached P r) (hA : IsPlaceOver A w) {s : Gal(Ω/E)} (hs_frob : IsFrob A w.q s⁻¹)
    {ϖ : (LocField w)ˣ} (hϖ : v ϖ.val = WithZero.exp (-1))
    (hunr : ∀ y : (LocField w)ˣ, v y.val = 1 → ∀ i : Fin (card n), (ξ i y).val = 1)
    (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i ϖ).val‖) :
    IsFiniteTypeAt r A ∧
    HasJumpsAt r A (jumps κ (card n)) ∧
    PolyKillsAt r A s (∏ i : Fin (card n), (X - C (ιℓ (ξ i ϖ)))) := by
  -- By `sphericalCompat_std` at a spherical form `g` for `P`, `r` is unramified or crystalline at
  -- `A`, has the jumps of `κ`, and the Hecke polynomial kills `s`.
  obtain ⟨g, hg, hgw⟩ : ∃ g : (stdSpace E n).forms κ, IsEigenform g.val P ∧
      HasHeckePolyAt g.val w hw (∏ i : Fin (card n), (X - C (ξ i ϖ).val)) :=
    hf_iwahori.exists_hasHeckePolyAt he hϖ hunr hξ_antitone
  obtain ⟨hgood, hjump, hpoly⟩ : IsCompatibleAt g.val (card n) w r A :=
    (sphericalCompat_std w g.property hg).2 hr hgw.1 A hA
  refine ⟨(isGoodAt_iff.1 hgood).1, hjump, ?_⟩
  simpa [Polynomial.map_prod] using hpoly hw _ hgw s hs_frob

/-- The subgroup of `(LocField w)ˣ` of elements whose image under `(|·|, ξ)` lies in the cyclic
subgroup generated by the image of `x`. -/
private noncomputable abbrev charPowerSubgroup {E ι : Type} [Field E] [NumberField E]
    {w : FinPlace E} (ξ : ι → (LocField w)ˣ →* ℂˣ) (x : (LocField w)ˣ) : Subgroup (LocField w)ˣ :=
  (zpowers (normAbsChar.prod (.pi ξ) x)).comap (normAbsChar.prod (.pi ξ))

/-- Lifting a Frobenius-power element and lowering the subgroup index across a step extension
`stepField μ / E`. Since the local character `χ` matches `symmetrize μ` at `u.below E` and kills
`charPowerSubgroup ξ x` while `μ` is locally trivial, the Artin symbol `s` of `x` lies in both
kernels and restricts to `s' ∈ Gal(Ω/stepField μ)`. Reading `s'` as a Frobenius power at `u` gives
a local element `y ∈ (LocField u)ˣ` whose norm `N y` shares the Artin symbol of `x`, hence the
same `(|·|, ξ)`-value. Because `N` preserves absolute values, the pulled-back subgroup for
`(ξ ∘ N, y)` is `(charPowerSubgroup ξ x).comap N`, whose index drops strictly since `χ` kills
norms and `charPowerSubgroup ξ x` but not `x₀`. -/
private lemma exists_step_lift_index_lt {E ι : Type} [Field E] [CMType E] [EmbeddedNumberField E]
    {A : ClosurePlace} {μ : QZChar Gal(Ω/E)} {u : FinPlace (stepField μ)}
    {ξ : ι → (LocField (u.below E))ˣ →* ℂˣ}
    {s : decompGroup Gal(Ω/E) A} {x : (LocField (u.below E))ˣ} {k : ℕ}
    [(charPowerSubgroup ξ x).FiniteIndex]
    (h_artin_eq : ∀ {a b : (LocField (u.below E))ˣ},
      localArtin Gal(Ω/E) A (u.below E) a = localArtin Gal(Ω/E) A (u.below E) b →
      normAbsChar.prod (.pi ξ) a = normAbsChar.prod (.pi ξ) b)
    (hA : IsPlaceOver A (u.below E)) (hAu : IsPlaceOver A u)
    {χ : (LocField (u.below E))ˣ →* Multiplicative QZ} {x₀ : (LocField (u.below E))ˣ}
    (hχ₀ : χ x₀ ≠ 1) (hχD : ∀ z ∈ charPowerSubgroup ξ x, χ z = 1)
    (hμw : ∀ z : (LocField (u.below E))ˣ,
      abelianLift μ (artinAt Gal(Ω/E) (u.below E) z) = 1)
    (hμχ : ∀ z : (LocField (u.below E))ˣ,
      abelianLift (symmetrize μ) (artinAt Gal(Ω/E) (u.below E) z) = χ z)
    (hs_frob : IsFrob A ((u.below E).q ^ k) s.val⁻¹)
    (hx_artin : localArtin Gal(Ω/E) A (u.below E) x = s) (hk_pos : 0 < k) :
    ∃ (hs_sym : s.val ∈ QZChar.ker (symmetrize μ)) (hs_μ : s.val ∈ QZChar.ker μ)
      (s' : decompGroup Gal(Ω/stepField μ) A) (y : (LocField u)ˣ) (k' : ℕ),
      s'.val = stepKerInclusion μ ⟨s, hs_sym, hs_μ⟩ ∧
      IsFrob A (u.q ^ k') s'.val⁻¹ ∧
      localArtin Gal(Ω/stepField μ) A u y = s' ∧
      0 < k' ∧
      (∀ i : ι, ξ i (localNorm E u y) = ξ i x) ∧
      (charPowerSubgroup (fun i ↦ (ξ i).comp (localNorm E u)) y).index <
        (charPowerSubgroup ξ x).index := by
  let N : (LocField u)ˣ →* (LocField (u.below E))ˣ := localNorm E u
  -- The Artin symbol of `x` is the class of `s`. Since `χ x = 1`, `s` lies in the kernel of
  -- `symmetrize μ` and fixes the step field.
  have hx_ker : abelianLift (symmetrize μ) (artinAt Gal(Ω/E) (u.below E) x) = 1 :=
    (hμχ x).trans (hχD x (mem_zpowers _))
  have h_artin : artinAt Gal(Ω/E) (u.below E) x = s.val :=
    hA.artinAt_eq_of_localArtin_eq hx_artin
  have hs_sym : s.val ∈ QZChar.ker (symmetrize μ) := (h_artin ▸ hx_ker :)
  have hs_μ : s.val ∈ QZChar.ker μ := (h_artin ▸ hμw x :)
  let s' : Gal(Ω/stepField μ) := stepKerInclusion μ ⟨s, hs_sym, hs_μ⟩
  -- The restricted element fixes the residue field at u, so its base Frobenius exponent
  -- is a multiple of the residue degree. Read the same element as a power at u.
  obtain ⟨k', rfl, hs'_frob⟩ := hAu.exists_isFrob_pow_above (K := E)
    (show IsFrob A ((u.below E).q ^ k) s'⁻¹ from hs_frob)
  -- Take `y` in the completion at `u` of order `k'` with symbol `s'`. Then `N y` and `x` have the
  -- same symbol and the same order.
  obtain ⟨y, -, hy_artin⟩ := hAu.exists_localArtin_eq hs'_frob k'
  have hart : localArtin Gal(Ω/E) A (u.below E) (N y) = s :=
    (hAu.localArtin_localNorm (Γ := Gal(Ω/stepField μ))
      (AlgEquiv.restrictScalarsHom E)).localArtin_localNorm hy_artin
  have hNy : normAbsChar.prod (.pi ξ) (N y) = normAbsChar.prod (.pi ξ) x :=
    h_artin_eq (hart.trans hx_artin.symm)
  -- The group for `(ξ ∘ N, y)` is `D.comap N`, as `N` keeps the absolute value. Its index is
  -- smaller: `χ` kills norms and `D` but not `x₀`.
  have hpull :
      normAbsChar.prod (.pi fun i ↦ (ξ i).comp N) = (normAbsChar.prod (.pi ξ)).comp N :=
    MonoidHom.ext fun z ↦
      Prod.ext (by ext; simp [N, coe_normAbsChar_locField, norm_localNorm]) rfl
  have hχN (z : (LocField u)ˣ) : χ (N z) = 1 :=
    (hμχ _).symm.trans
      (abelianLift_artinAt_eq_one_of_mem_closure (L := stepField μ) adeleNorm_mem_closure)
  have hD_eq :
      charPowerSubgroup (fun i ↦ (ξ i).comp N) y = (charPowerSubgroup ξ x).comap N := by
    rw [charPowerSubgroup, hpull, MonoidHom.comp_apply, hNy, ← Subgroup.comap_comap]
  refine ⟨hs_sym, hs_μ, ⟨s', inv_mem_iff.mp hs'_frob.left⟩, y, k', rfl, hs'_frob, hy_artin,
    Nat.pos_of_mul_pos_left hk_pos, fun i ↦ congrFun (congrArg Prod.snd hNy) i, ?_⟩
  rw [hD_eq]
  exact index_comap_lt_of_char_ne_one hχ₀ hχD hχN

/-- The case `k > 0` of `New.GaloisRep.Attached.local_global_of_eigencharacter`, with the `ξ i`
sorted at `x`. Let `r` be attached to the eigenform `f`, a pro-`p` Iwahori eigenvector for
`torusChar ξ` at the split place `w` (`star w ≠ w`). Let `A` lie above `w`, let `s⁻¹` act as the
`q ^ k`-th power map on the residue field of `A`, and let `x` have the class of `s`
as local Artin symbol. Then `r` is of finite type at `A`: it is trivial on inertia near `1` if `ℓ`
is a unit at `A`, and it is potentially crystalline along every embedding inducing `A`. It also has
the jumps of `κ`, and `∏ i, (X - ιℓ (ξ i x))` kills `s` (that is, kills `r s` if `ℓ` is a unit at
`A`). -/
lemma GaloisRep.Attached.local_global_of_eigencharacter_of_pos
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {r : GalRep ℓ E n} {A : ClosurePlace} (he : IsEigenform f.val P)
    (hr : Attached P r) (hA : IsPlaceOver A w) (s : decompGroup Gal(Ω/E) A)
    (x : (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w)ˣ) (k : ℕ)
    (hs_frob : IsFrob A (w.q ^ k) s.val⁻¹) (hx_artin : localArtin Gal(Ω/E) A w x = s)
    (hk_pos : 0 < k)
    (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i x).val‖) :
    IsFiniteTypeAt r A ∧
    HasJumpsAt r A (jumps κ (card n)) ∧
    PolyKillsAt r A s.val (∏ i : Fin (card n), (X - C (ιℓ (ξ i x)))) := by
  -- Induct on the index of the group `D` of the `y` with `(|y|, ξ y)` a power of `(|x|, ξ x)`.
  -- Index one forces `k = 1` and `ξ` unramified: the spherical case. Otherwise base change to a
  -- cyclic extension of prime degree in which `x` is a norm lowers the index.
  let D : Subgroup (LocField w)ˣ := charPowerSubgroup ξ x
  induction hidx : D.index using Nat.strong_induction_on generalizing E k with
  | _ idx ih => ?_
  have hx_val := hA.valuation_eq_of_localArtin_frob_pow hs_frob hx_artin
  have : D.FiniteIndex := hf_iwahori.finiteIndex_comap_zpowers hx_val hk_pos
  by_cases h_index : D.index = 1
  · obtain ⟨rfl, hunr⟩ := IsIwahoriEigen.order_eq_one_and_unramified hx_val
      ((eq_top_iff' D).1 (index_eq_one.1 h_index))
    rw [pow_one] at hs_frob
    exact hr.local_global_of_eigencharacter_of_unramified hf_iwahori he hA hs_frob hx_val hunr
      hξ_antitone
  -- Duality for the finite group `(LocField w)ˣ ⧸ D` gives `χ` of prime order that is trivial on
  -- `D`.
  obtain ⟨p, hp, hp_dvd⟩ := D.index.exists_prime_and_dvd h_index
  obtain ⟨χ, x₀, hχ₀, hχp, hχD⟩ := exists_char_trivial_of_prime_dvd_index D hp hp_dvd
  have h_tame (y : (LocField w)ˣ) (hy : v y.val = 1) : χ (y ^ (w.q - 1)) = 1 :=
    hχD _ (by simp [D, Subgroup.mem_comap, hf_iwahori.char_pow_q_sub_one_eq_one y hy, one_mem])
  -- As `χ` is tame, Grunwald's theorem gives a Galois character `μ` such that the field
  -- `stepField μ` cut out by `symmetrize μ` has degree `p` and one place `u` above `w`. Under the
  -- Artin map at `w`, `μ` is trivial (`hμw`) and `symmetrize μ` is `χ` (`hμχ`).
  obtain ⟨μ, u, ⟨_inst⟩, _hstep, -, hu, hbelow, hAu, hμw, hμχ⟩ :=
    exists_step_of_local_char hw hA hp χ hχ₀ hχp h_tame
  obtain rfl : u.below E = w := (hbelow u).2 rfl
  -- Base change `f` to `f'`, with eigencharacter `ξ i ∘ N` for the local norm `N`. What holds at
  -- `A` for its representation `r'` descends to `r`.
  obtain ⟨f', P', he', hsame, hf'_iwahori⟩ :=
    exists_baseChange_isIwahoriEigen hu hbelow (by simp [*]) hf_iwahori
  obtain ⟨r', hr'⟩ := (sphericalCompat_std u f'.property he').1
  have h_down : DescendsAt μ r' r A := hsame.descendsAt hr' he' he hr A
  obtain ⟨hs_sym, hs_μ, s', y, k', hs'_eq, hs'_frob, hy_artin, hk'_pos, hξy, hlt⟩ :=
    exists_step_lift_index_lt (fun h ↦ hf_iwahori.eq_of_localArtin_eq hA h) hA hAu hχ₀ hχD hμw
      hμχ hs_frob hx_artin hk_pos
  simp_rw [← hξy] at hξ_antitone ⊢
  obtain ⟨hfin, hjump, hpoly⟩ :
      IsFiniteTypeAt r' A ∧ HasJumpsAt r' A (jumps κ.baseChange (card n)) ∧
        PolyKillsAt r' A s'.val (∏ i : Fin (card n), (X - C (ιℓ (ξ i (localNorm E u y))))) :=
    ih _ (hlt.trans_eq hidx) hf'_iwahori he' hr' hAu s' y k' hs'_frob hy_artin hk'_pos
      hξ_antitone rfl
  exact ⟨h_down.isFiniteTypeAt hfin, h_down.hasJumpsAt _ hjump,
    h_down.polyKillsAt ⟨s, hs_sym, hs_μ⟩ _ (hs'_eq ▸ hpoly)⟩

/-- Local-global compatibility at a split place with a sorted pro-`p` Iwahori eigencharacter. Let
`r` be attached to the eigenform `f`, which at the split place `w` is a pro-`p` Iwahori eigenvector
for `New.torusChar ξ`, with `‖ξ i ϖ‖` antitone in `i` for the uniformiser `ϖ = New.uniformizer w`.
Let `A` lie above `w`, let `s⁻¹` act as the `q ^ k`-th power map on the residue field of `A`, and
let the local Artin symbol of `x` be the class of `s`. This determines the order of `x` as `k`.
Then (a) `r` is of finite type at `A` (`New.GaloisRep.IsFiniteTypeAt`: trivial on inertia near `1`
away from `ℓ`, potentially crystalline above `ℓ`), (b) it has the Hodge–Tate jumps of `κ`, and (c)
`∏ i, (X - ιℓ (ξ i x))` kills `s` (`New.GaloisRep.PolyKillsAt`). Parts (a) and (b) do not involve
`s`, `x`, `k`; they stand here because one induction proves all three. Here `q = w.q` is the size
of the residue field at `w` and `ιℓ` is the fixed isomorphism of `ℂ` with `ℚ̄_ℓ`. -/
lemma GaloisRep.Attached.local_global_of_eigencharacter
    (hf_iwahori : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar ξ) f)
    [EmbeddedNumberField E] {r : GalRep ℓ E n} {A : ClosurePlace} (he : IsEigenform f.val P)
    (hr : Attached P r) (hξ_antitone : Antitone fun i : Fin (card n) ↦ ‖(ξ i (uniformizer w)).val‖)
    (hA : IsPlaceOver A w) (s : decompGroup Gal(Ω/E) A)
    (x : (IsDedekindDomain.HeightOneSpectrum.adicCompletion E w)ˣ) (k : ℕ)
    (hs_frob : IsFrob A (w.q ^ k) s.val⁻¹) (hx_artin : localArtin Gal(Ω/E) A w x = s) :
    IsFiniteTypeAt r A ∧
    HasJumpsAt r A (jumps κ (card n)) ∧
    PolyKillsAt r A s.val (∏ i : Fin (card n), (X - C (ιℓ (ξ i x)))) := by
  have hx_val := hA.valuation_eq_of_localArtin_frob_pow hs_frob hx_artin
  obtain hk_pos | rfl : 0 < k ∨ k = 0 := k.eq_zero_or_pos.symm
  · exact hr.local_global_of_eigencharacter_of_pos hf_iwahori he hA s x k hs_frob hx_artin
      hk_pos (hf_iwahori.antitone_norm hξ_antitone hx_val)
  -- For `k = 0`, multiply `s` by positive powers of the symbol `φ⁻¹` of the uniformiser.
  obtain ⟨φ, hφ, hϖ⟩ : ∃ φ : decompGroup Gal(Ω/E) A,
      IsFrob A w.q φ.val ∧ localArtin Gal(Ω/E) A w (uniformizer w) = ↑φ⁻¹ :=
    hA.exists_isFrob_localArtin_eq_inv (Γ := Gal(Ω/E)) (v_uniformizer w)
  obtain ⟨hfin, hjump, hφ_kill⟩ : IsFiniteTypeAt r A ∧ HasJumpsAt r A (jumps κ (card n)) ∧
      PolyKillsAt r A (φ⁻¹).val (∏ i : Fin (card n), (X - C (ιℓ (ξ i (uniformizer w))))) :=
    hr.local_global_of_eigencharacter_of_pos hf_iwahori he hA φ⁻¹ (uniformizer w) 1 (by simpa) hϖ
      one_pos hξ_antitone
  refine ⟨hfin, hjump, .of_mul_frob_pow hA hφ (by simp) hφ_kill fun m hm ↦ ?_⟩
  have h_frob : IsFrob A (w.q ^ m) (s * φ⁻¹ ^ m).val⁻¹ := by
    simpa using (hφ.pow m).mul_iff.2 hs_frob
  have h_art : localArtin Gal(Ω/E) A w (x * uniformizer w ^ m) = ↑(s * φ⁻¹ ^ m) := by
    simp [hx_artin, hϖ]
  have h_val : v (x * uniformizer w ^ m).val = WithZero.exp (-m : ℤ) := by simp [hx_val]
  obtain ⟨-, -, h_kill⟩ := hr.local_global_of_eigencharacter_of_pos hf_iwahori he hA _ _ m h_frob
    h_art hm (hf_iwahori.antitone_norm hξ_antitone h_val)
  simpa using h_kill

end New

/-!
## Frobenius and inertia for parahoric types

At a finite place `w ≠ w̄` of `E` not above `ℓ`, the action of `GL_N(E_w)`, with `N` the cardinality
of `n`, on a form `y` of an isotypic space `x` (`New.Patching.localFormRep`) is compared with the
Galois representation `x.galRep` attached to `x`. A place `A` of the algebraic closure above `w` is
fixed. `New.proIwahori` is the pro-`p` Iwahori subgroup and `ιℓ : ℂ ≃+* ℚ̄_ℓ`.
-/

section TypeFrobenius

open NumberField Matrix Polynomial Finset Valued Pi Nat Algebra Fintype

namespace New.Patching

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ]
  {E n : Type} [Field E] [CMType E] [Algebra E Ω] [Fintype n] [DecidableEq n] [Nonempty n]
  {V : Space E n 1} {κ : Weight E} [V.IsStd] [WeilData E]
  {w : FinPlace E} {hw : star w ≠ w} {A : ClosurePlace}
  {ϖ u : (LocField w)ˣ} {s τ : decompGroup Gal(Ω/E) A} {x : Isotypic V κ} {y : V.forms κ}

/-- `IsParahoricCompatible ρ z ϖ d F T` says that the matrices `F`, `T` behave as those of a
geometric Frobenius that comes from `ϖ` and of an inertia element, as seen by the vector `z` of `ρ`:
they commute, `T` is killed by every polynomial that vanishes at all `ιℓ (d i)`, and there are
characters `θ i`, with an exponent functional that is not zero on `z`, such that
`∏ i, (X - ιℓ (θ i ϖ * d i ^ b))` kills `F * T ^ b` for every natural number `b`. -/
structure IsParahoricCompatible {E : Type} [Field E] [NumberField E] {w : FinPlace E}
    {N : ℕ} (ρ : Rep ℂ (GL (Fin N) (LocField w))) [IsSmoothRep ρ.ρ]
    (z : ρ) (ϖ : (LocField w)ˣ) (d : Fin N → ℂ) (F T : Matrix n n (PadicAlgCl ℓ)) : Prop where
  /-- Every polynomial that vanishes at all `ιℓ (d i)` kills `T`. -/
  aeval_inertia_eq_zero :
    ∀ p : (PadicAlgCl ℓ)[X], (∀ i : Fin N, p.IsRoot (ιℓ (d i))) → aeval T p = 0
  /-- `F` and `T` commute. -/
  commute : Commute F T
  /-- There are characters `θ i` such that some exponent `l` for the torus character of `θ`
  (`New.IsExponent`) is not zero on `z`, and `∏ i, (X - ιℓ (θ i ϖ * d i ^ b))` kills `F * T ^ b`
  for all `b`. -/
  exists_characters : ∃ θ : Fin N → (LocField w)ˣ →* ℂˣ,
    (∃ l : ρ →ₗ[ℂ] ℂ, IsExponent ρ (torusChar θ) l ∧ l z ≠ 0) ∧
    ∀ b : ℕ, aeval (F * T ^ b) (∏ i : Fin N, (X - C (ιℓ (θ i ϖ * d i ^ b)))) = 0

/-- Given an attached Galois representation `R` for a Hecke system `P`, an Iwahori eigenform `z`
for the sorted torus character `θ ∘ σ` that is a `P`-eigenform, and an exponent functional for `θ`
non-zero on `y`, `R s` and `R τ` satisfy `IsParahoricCompatible` for `d i = θ i u`. -/
private lemma isParahoricCompatible_of_isIwahoriEigen {R : GalRep ℓ E n}
    {P : FinPlace E → Polynomial ℂ} (h_att : GaloisRep.Attached P R)
    (hA : IsPlaceOver A w) (hϖ_artin : localArtin Gal(Ω/E) A w ϖ = s)
    (hs_frob : IsFrob A w.q s.val⁻¹) (hu_artin : localArtin Gal(Ω/E) A w u = τ)
    (hτ : τ.val ∈ inertiaGroup Gal(Ω/E) A) (hℓ : (ℓ : 𝓞 E) ∉ w.asIdeal)
    {y : localFormRep (stdSpace E n) κ hw} {θ : Fin (card n) → (LocField w)ˣ →* ℂˣ}
    {σ : Equiv.Perm (Fin (card n))} {d : Fin (card n) → ℂ} (hθ_u : ∀ i, (θ i u : ℂ) = d i)
    (h_exp : ∃ l : localFormRep (stdSpace E n) κ hw →ₗ[ℂ] ℂ,
      IsExponent (localFormRep (stdSpace E n) κ hw) (torusChar θ) l ∧ l y ≠ 0)
    (h_anti : Antitone ((fun i ↦ ‖(θ i (uniformizer w) : ℂ)‖) ∘ σ))
    {z : localFormRep (stdSpace E n) κ hw}
    (z_eig : IsIwahoriEigen (localFormRep (stdSpace E n) κ hw) (torusChar (θ ∘ σ)) z)
    (z_form : IsEigenform z.val P) :
    IsParahoricCompatible (localFormRep (stdSpace E n) κ hw) y ϖ d (R s).val (R τ).val := by
  have hℓ_unit : A.valuation ℓ = 1 := hA.valuation_natCast_eq_one_iff.2 hℓ
  -- if `g⁻¹` acts as the `w.q ^ k`-th power on the residue field and `g` is the local Artin symbol
  -- of `ε`, of order `k`, then `∏ i, (X - ιℓ (θ (σ i) ε))` kills `g`
  have h_poly (g : decompGroup Gal(Ω/E) A) (ε : (LocField w)ˣ) (k : ℕ)
      (hg : IsFrob A (w.q ^ k) g.val⁻¹) (h_art : localArtin Gal(Ω/E) A w ε = g) :
      GaloisRep.IsFiniteTypeAt R A ∧
      GaloisRep.PolyKillsAt R A g.val (∏ i, (X - C (ιℓ (θ (σ i) ε)))) :=
    (h_att.local_global_of_eigencharacter z_eig z_form h_anti hA g ε k hg h_art).imp_right And.right
  -- inertia has finite image, so an inertial `g` that comes from a unit `ε` is semisimple, with
  -- eigenvalues among the `ιℓ (θ i ε)`
  have h_inertia (g : decompGroup Gal(Ω/E) A) (ε : (LocField w)ˣ)
      (hg : g.val ∈ inertiaGroup Gal(Ω/E) A) (h_art : localArtin Gal(Ω/E) A w ε = g)
      (p : (PadicAlgCl ℓ)[X]) (hp : ∀ i, p.IsRoot (ιℓ (θ (σ i) ε))) :
      aeval (R g).val p = 0 := by
    obtain ⟨h_fin, h_kill⟩ := h_poly g ε 0 (inv_mem hg) h_art
    exact h_fin.aeval_eq_zero_of_roots hℓ_unit hg h_kill p
      (by simpa [eval_prod, prod_eq_zero_iff, sub_eq_zero] using hp)
  refine ⟨fun p hp ↦ ?_, ?_, θ, h_exp, fun b ↦ ?_⟩
  · exact h_inertia τ u hτ hu_artin p fun i ↦ by simpa only [hθ_u] using hp (σ i)
  · -- the commutator of `s` and `τ` is inertial and comes from the unit `1`
    have h_conj : IsFrob A 1 (s.val * τ.val * s.val⁻¹) := by
      convert IsFrob.conj hτ s.val
      exact s.prop.symm
    have h_comm : aeval (R (s * τ / s / τ)).val (X - 1 : (PadicAlgCl ℓ)[X]) = 0 :=
      h_inertia (s * τ / s / τ) 1 (div_mem h_conj hτ) (by simp) (X - 1) (by simp)
    simpa [commute_iff_eq, div_eq_iff_eq_mul, Units.ext_iff, sub_eq_zero] using h_comm
  · -- `s * τ ^ b` is a geometric Frobenius that comes from `ϖ * u ^ b`
    have h_frob : IsFrob A (w.q ^ 1) (s * τ ^ b).val⁻¹ := by
      simpa using (zpow_mem hτ (-b)).mul_iff.2 hs_frob
    obtain ⟨-, h_kill, -⟩ :=
      h_poly (s * τ ^ b) (ϖ * u ^ b) 1 h_frob (by simp [hϖ_artin, hu_artin])
    rw [← Equiv.prod_comp σ]
    simpa [hθ_u] using h_kill hℓ_unit

/-- Let `A` lie above `w ∤ ℓ`. Let the local Artin map send the uniformiser `ϖ` to `s`, the inverse
of a Frobenius element, and the unit `u` to the inertia element `τ`. Let `y ≠ 0` in the isotypic
space `x` be fixed by the pro-`p` Iwahori subgroup at `w`, let the parahoric subgroup with blocks
`f` act on `y` by scalars `c`, and write `d i` for the scalar of the diagonal matrix with `u` in
slot `i` and `1` elsewhere. Assume that slots with the same `d` lie in one block. Then the matrices
`F` of `s` and `T` of `τ` commute, and `T` is killed by every polynomial that vanishes at all
`ιℓ (d i)`. Also, there are characters `θ i` and an exponent for `New.torusChar θ` (a linear
functional as in `New.IsExponent`) that is not zero on `y`, such that
`∏ i, (X - ιℓ (θ i ϖ * d i ^ b))` kills `F * T ^ b` for every natural number `b`
(`New.Patching.IsParahoricCompatible`). -/
lemma isParahoricCompatible_galRep (hA : IsPlaceOver A w)
    (hϖ_artin : localArtin Gal(Ω/E) A w ϖ = s) (hs_frob : IsFrob A w.q s.val⁻¹)
    (hu_artin : localArtin Gal(Ω/E) A w u = τ)
    (hτ : τ.val ∈ inertiaGroup Gal(Ω/E) A) (hℓ : (ℓ : 𝓞 E) ∉ w.asIdeal) (hy : y ∈ x.val)
    (hy_ne : y ≠ 0) (f : ℕ → ℕ) {c : GL (Fin (card n)) (LocField w) → ℂ}
    (hy_type : y ∈ parahoricEigenspace (localFormRep V κ hw) f c)
    (h_blocks : ∀ i k : Fin (card n),
      c (diagGL (mulSingle i u)) = c (diagGL (mulSingle k u)) → f i = f k) :
    IsParahoricCompatible (localFormRep V κ hw) y ϖ
      (fun i : Fin (Fintype.card n) ↦ c (diagGL (mulSingle i u))) (x.galRep s).val
      (x.galRep τ).val := by
  -- `exists_sorted_isIwahoriEigen_of_diagGL_smul` gives characters `θ` with an exponent and, for a
  -- sorted rearrangement of them, an eigenvector `z` in the system `x`; local-global compatibility
  -- at `z` gives the polynomials.
  have hu := hA.valuation_eq_one_of_localArtin_inertia hτ hu_artin
  cases Space.IsStd.eq_stdSpace V
  let ρ := localFormRep (stdSpace E n) κ hw
  obtain ⟨y_fixed, h_par⟩ := hy_type
  -- a permutation that keeps the `d i` keeps the blocks, so its matrix is in the parahoric group
  have h_perm (σ : Equiv.Perm (Fin (card n)))
      (hσ : ∀ i, c (diagGL (mulSingle i u)) = c (diagGL (mulSingle (σ i) u))) :
      permGL σ ∈ blockParahoric (F := LocField w) f := by
    refine ⟨permGL_mem_intGL σ, fun i j hij ↦ ?_⟩
    rw [h_blocks j (σ j) (hσ j)] at hij
    simp [σ.symm_apply_eq, Fin.ext_iff, ne_of_apply_ne f hij.ne']
  obtain ⟨θ, h_exp, hθ, σ, h_anti, z, z_mem, z_eig⟩ :
      ∃ θ : Fin (card n) → (LocField w)ˣ →* ℂˣ,
        (∃ l : ρ →ₗ[ℂ] ℂ, IsExponent ρ (torusChar θ) l ∧ l y ≠ 0) ∧
        (∀ i (ε : (LocField w)ˣ), v ε.val = 1 → θ i ε = c (diagGL (mulSingle i ε))) ∧
        ∃ σ : Equiv.Perm (Fin (card n)), Antitone ((fun i ↦ ‖(θ i (uniformizer w) : ℂ)‖) ∘ σ) ∧
          ∃ z ∈ cyclicSpan ρ.ρ y, IsIwahoriEigen ρ (torusChar (θ ∘ σ)) z :=
    exists_sorted_isIwahoriEigen_of_diagGL_smul (v_uniformizer w) y_fixed
      (fun t ht ↦ h_par _ ⟨ht, fun i j hij ↦ by simp [Fin.ext_iff, ne_of_apply_ne f hij.ne']⟩)
      (fun σ hσ ↦ ⟨c (permGL σ), h_par _ (h_perm σ fun i ↦ hσ i u hu)⟩) isUnitary_localFormRep hy_ne
  have z_form : IsEigenform z.val x.heckePolyAt :=
    (x.isEigenform hy hy_ne).of_mem_cyclicSpan z_mem z_eig.ne_zero
  exact isParahoricCompatible_of_isIwahoriEigen (x.attached_galRep hy hy_ne) hA hϖ_artin hs_frob
    hu_artin hτ hℓ (fun i ↦ hθ i u hu) h_exp h_anti z_eig z_form

omit [Nonempty n] in
/-- Let `F` and `T` commute, let `T` be semisimple with eigenvalues among `d 0, 1, …, 1`, where
`d 0 ≠ 0` and `d 0 ^ N ! ≠ 1`, and let `∏ i, (X - α i * d i ^ b)` kill `F * T ^ b` for every `b`,
with all `α i ≠ 0`. Then `F * (T - 1) = α 0 • (T - 1)`: `F` is the scalar `α 0` on the image of
`T - 1`. -/
lemma mul_sub_one_eq_smul_sub_one {k : Type*} {N : ℕ} [Field k] [NeZero N] {F T : Matrix n n k}
    {α d : Fin N → k} (hd : ∀ i : Fin N, i ≠ 0 → d i = 1) (hd_ne : d 0 ≠ 0) (hζ : d 0 ^ N ! ≠ 1)
    (hα : ∀ i : Fin N, α i ≠ 0) (hFT : Commute F T)
    (hT : ∀ p : k[X], (∀ i : Fin N, p.IsRoot (d i)) → aeval T p = 0)
    (hF : ∀ b : ℕ, aeval (F * T ^ b) (∏ i : Fin N, (X - C (α i * d i ^ b))) = 0) :
    F * (T - 1) = α 0 • (T - 1) := by
  have hT_semi : (T - 1) * T = d 0 • (T - 1) := by
    have h_roots (i : Fin N) : ((X - 1) * (X - C (d 0))).IsRoot (d i) := by
      by_cases hi : i = 0 <;> simp [hi, hd]
    simpa [mul_sub (T - 1), sub_eq_zero, algebraMap_eq_smul_one] using hT _ h_roots
  have h_inj : Function.Injective fun b : Fin N ↦ d 0 ^ b.val := by
    refine .of_lt_imp_ne fun i j hij (h_eq : d 0 ^ i.val = d 0 ^ j.val) ↦ hζ ?_
    have h_pow : d 0 ^ (j.val - i.val) = 1 := by simp [pow_sub₀ _ hd_ne hij.le, ← h_eq, hd_ne]
    exact orderOf_dvd_iff_pow_eq_one.1
      ((orderOf_dvd_of_pow_eq_one h_pow).trans (dvd_factorial (by lia) (by lia)))
  exact TauCeti.mul_sub_one_eq_smul_sub_one_of_aeval_prod_eq_zero hd hd_ne h_inj (fun i _ ↦ hα i)
    hFT hT_semi fun b ↦ hF b.val

/-- Let `E` be a CM field, `n` a finite nonempty index type, `V : Space E n 1` a standard definite
space, `κ : Weight E`, `ℓ` a prime with `PadicIso ℓ` (giving `ιℓ : ℂ ≃+* PadicAlgCl ℓ`), and `w` a
split finite place of `E` (`star w ≠ w`) with `(ℓ : 𝓞 E) ∉ w.asIdeal`. Let `A` be a place of `Ω`
above `w`, and let `ϖ`, `u : (LocField w)ˣ` map under `localArtin Gal(Ω/E) A w` to `s` (the inverse
of a Frobenius element at `A`) and `τ` (in the inertia group of `A`). Let `y` in the isotypic space
`x : Isotypic V κ` lie in `parahoricEigenspace` for the block labelling `min 1` and character
`g ↦ χ (g 0 0)` on `GL (Fin (card n)) (LocField w)`, where `χ : LocField w → ℂ` satisfies
`χ u ≠ 0` and `χ u ^ (card n)! ≠ 1`. Put
`U = heckeCoset (localFormRep V κ hw).ρ proIwahori (diagGL (mulSingle 0 ϖ))`,
`F = (x.galRep s).val`, and `T = (x.galRep τ).val - 1`. Then for all
`B`, `M : Matrix n n (PadicAlgCl ℓ)`,
`ιℓ.symm (B * T * M).trace • U y = ιℓ.symm (B * F * T * M).trace • y`. -/
private lemma hecke_eq_frob_on_parahoricEigenspace_degree_one (hA : IsPlaceOver A w)
    (hϖ_artin : localArtin Gal(Ω/E) A w ϖ = s)
    (hs_frob : IsFrob A w.q s.val⁻¹)
    (hu_artin : localArtin Gal(Ω/E) A w u = τ) (hτ : τ.val ∈ inertiaGroup Gal(Ω/E) A)
    (hℓ : (ℓ : 𝓞 E) ∉ w.asIdeal) (hy : y ∈ x.val) (χ : LocField w → ℂ) (hχ : χ u ≠ 0)
    (hζ : χ u ^ (card n)! ≠ 1) {M : Matrix n n (PadicAlgCl ℓ)}
    (hy_type : y ∈ parahoricEigenspace (localFormRep V κ hw) (min 1)
      (χ ∘ fun g : GL (Fin (card n)) (LocField w) ↦ g 0 0))
    (B : Matrix n n (PadicAlgCl ℓ)) :
    let U := heckeCoset (localFormRep V κ hw).ρ proIwahori (diagGL (mulSingle 0 ϖ))
    let F := (x.galRep s).val
    let T := (x.galRep τ).val - 1
    ιℓ.symm (B * T * M).trace • U y = ιℓ.symm (B * F * T * M).trace • y := by
  intro U F T
  let ρ := localFormRep V κ hw
  let S : Submodule ℂ (V.forms κ) := x.val ⊓ parahoricEigenspace ρ (min 1) (χ ∘ fun g ↦ g 0 0)
  have hϖ : v ϖ.val = WithZero.exp (-1) := by
    simpa using hA.valuation_eq_of_localArtin_frob_pow (m := 1) (by simpa using hs_frob) hϖ_artin
  -- Degree one. If the difference `z` of the two sides is not zero, `isParahoricCompatible_galRep`
  -- gives it an exponent `l` with characters `θ` and `l z ≠ 0`. But both `U` (seen by `l`) and `F`
  -- (on the image of `T`) act by `θ 0 ϖ`, so `l z = 0`.
  let z := ιℓ.symm (B * T * M).trace • U y - ιℓ.symm (B * F * T * M).trace • y
  refine eq_of_sub_eq_zero (by_contra fun z_ne : z ≠ 0 ↦ ?_)
  have Uy_mem : U y ∈ S := ⟨x.map_mem (heckeFun_mem_localGroupAlgebra hw _) hy,
    parahoricEigenspace_mem_invtSubmodule ρ hϖ hy_type⟩
  obtain ⟨hz, z_type⟩ : z ∈ S := sub_mem (S.smul_mem _ Uy_mem) (S.smul_mem _ ⟨hy, hy_type⟩)
  have χ_one : χ 1 = 1 :=
    smul_left_injective ℂ z_ne (by simpa using (z_type.2 1 (one_mem _)).symm)
  -- the unit `u` gives `χ u ≠ 1` in slot `0` and `1` in the others: it separates the two blocks
  have χ_ne : χ u ≠ 1 := fun h ↦ hζ (by rw [h, one_pow])
  have χ_slot (i : Fin (card n)) : χ (diagGL (mulSingle i u) 0 0) = 1 ↔ i ≠ 0 := by
    by_cases hi : i = 0 <;> simp [hi, χ_ne, χ_one, eq_comm]
  have blocks (i k : Fin (card n))
      (h_eq : χ (diagGL (mulSingle i u) 0 0) = χ (diagGL (mulSingle k u) 0 0)) :
      min 1 i.val = min 1 k.val := by
    have h_iff : i ≠ 0 ↔ k ≠ 0 := by rw [← χ_slot, ← χ_slot, h_eq]
    rw [← Fin.val_ne_zero_iff, ← Fin.val_ne_zero_iff] at h_iff
    omega
  obtain ⟨τ_roots, comm, θ, ⟨l, hl, lz_ne⟩, sτ_roots⟩ :
      IsParahoricCompatible ρ z ϖ (fun i ↦ χ (diagGL (mulSingle i u) 0 0)) F (x.galRep τ).val :=
    isParahoricCompatible_galRep hA hϖ_artin hs_frob hu_artin hτ hℓ hz z_ne _ z_type blocks
  have l_U : l (U y) = θ 0 ϖ * l y := by
    -- `U y` is `w.q ^ (card n - 1)` times the mean over `proIwahori` of
    -- `ρ (diag (ϖ, 1, …, 1)) y`, and this degree cancels the modulus factor in `torusChar`
    obtain ⟨dominant, U_eq⟩ : mulSingle 0 ϖ ∈ dominantTorus ∧ U y = (w.q : ℂ) ^ (card n - 1) •
        compactMean ρ.ρ proIwahori (ρ.ρ (diagGL (mulSingle 0 ϖ)) y) :=
      heckeCoset_mulSingle_zero_eq hϖ hy_type.1
    have l_diag : l (ρ.ρ (diagGL (mulSingle 0 ϖ)) y) = torusChar θ (mulSingle 0 ϖ) * l y := by
      simpa only [compactMean_eq_self (ρ := ρ.ρ) y hy_type.1] using hl dominant y
    rw [U_eq, map_smul, hl.apply_compactMean, l_diag]
    simp [coe_normAbsChar_locField, norm_locField_eq_q_zpow, hϖ, field]
    exact mul_div_cancel_left₀ _
        (pow_ne_zero _ (by exact_mod_cast (zero_lt_one.trans w.one_lt_q).ne'))
  have F_mul_T : F * T = ιℓ (θ 0 ϖ) • T :=
    mul_sub_one_eq_smul_sub_one (α := fun i ↦ ιℓ (θ i ϖ))
      (fun i hi ↦ by simp only [(χ_slot i).2 hi, map_one])
      (by simpa using hχ) (by simpa using (ιℓ.injective.ne_iff' (map_one ιℓ)).2 hζ) (by simp)
      comm τ_roots (by simpa only [map_mul, map_pow] using sτ_roots)
  exact lz_ne (by
    simp [z, l_U, mul_assoc B F T, F_mul_T, mul_left_comm (ιℓ.symm _), mul_assoc])

/-- Let `A` lie above `w ∤ ℓ`. Let the local Artin map send the uniformiser `ϖ` to `s`, the inverse
of a Frobenius element, and the unit `u` to the inertia element `τ`. Let `y` in the isotypic space
`x` be fixed by the pro-`p` Iwahori subgroup at `w`, and let the stabiliser in `GL_N(𝒪_w)` of the
first coordinate line modulo `w` act on `y` by `χ` of the top left entry
(`New.Patching.parahoricEigenspace`), where `χ u ≠ 0` and `χ u ^ (card n)! ≠ 1`. Let `U` be the
Hecke operator of `diag (ϖ, 1, …, 1)`, `F` the matrix of `s` and `T` that of `τ` minus `1`. Then
`tr (T M) • G(U) y = tr (G(F) T M) • y` through `ιℓ`, for every complex polynomial `G` and every
matrix `M`: `U` acts like `F` on the image of `T`. -/
lemma hecke_eq_frob_on_parahoricEigenspace (hA : IsPlaceOver A w)
    (hϖ_artin : localArtin Gal(Ω/E) A w ϖ = s)
    (hs_frob : IsFrob A w.q s.val⁻¹)
    (hu_artin : localArtin Gal(Ω/E) A w u = τ) (hτ : τ.val ∈ inertiaGroup Gal(Ω/E) A)
    (hℓ : (ℓ : 𝓞 E) ∉ w.asIdeal) (hy : y ∈ x.val) (χ : LocField w → ℂ) (hχ : χ u ≠ 0)
    (hζ : χ u ^ (card n)! ≠ 1) (G : ℂ[X]) {M : Matrix n n (PadicAlgCl ℓ)}
    (hy_type : y ∈ parahoricEigenspace (localFormRep V κ hw) (min 1)
      (χ ∘ fun g : GL (Fin (card n)) (LocField w) ↦ g 0 0)) :
    let U := heckeCoset (localFormRep V κ hw).ρ proIwahori (diagGL (mulSingle 0 ϖ))
    let F := (x.galRep s).val
    let T := (x.galRep τ).val - 1
    ιℓ.symm (T * M).trace • aeval U G y =
      ιℓ.symm (aeval F (G.map ιℓ.toRingHom) * T * M).trace • y := by
  intro U F T
  have degree_one (B : Matrix n n (PadicAlgCl ℓ)) :
      ιℓ.symm (B * T * M).trace • U y = ιℓ.symm (B * F * T * M).trace • y :=
    hecke_eq_frob_on_parahoricEigenspace_degree_one hA hϖ_artin hs_frob hu_artin hτ hℓ hy χ hχ hζ
      hy_type B
  -- Horner induction on `G`: the step from `p` to `p * X` applies `U` and uses degree one
  induction G using recOnHorner with
  | M0 => simp
  | MC p a _ _ ih => simp [ih, add_mul, add_smul, smul_smul, mul_comm, algebraMap_eq_smul_one]
  | MX p _ ih =>
    nth_rw 1 [← X_mul]
    simpa [degree_one] using congrArg U ih

end New.Patching

end TypeFrobenius
