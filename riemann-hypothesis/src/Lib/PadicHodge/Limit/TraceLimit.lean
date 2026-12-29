module

import Mathlib.RingTheory.Finiteness.Nilpotent
import TauCeti.Analysis.Matrix.Trace.BoundedDenominator
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.LinearAlgebra.Matrix.Diagonal.Factorization
import TauCeti.RepresentationTheory.Trace.Limit
public import Lib.GaloisRep.Main.LocalConditions
public import Lib.PadicHodge.Limit.CrystallineLimit
public import Lib.General.NumberTheory.PadicLimitsValuation
public import Lib.PadicHodge.PeriodRings.DeRhamPeriods
import Lib.ClassField.Places.TameInertia
import Lib.General.LinearAlgebra.TensorChains
import Lib.PadicHodge.Crystalline.HodgeTateForms
import Lib.PadicHodge.Crystalline.HodgeTateJumps
import Lib.PadicHodge.Crystalline.Regularity

/-!
# Hodge–Tate jumps with bounded denominators and local conditions at limits of traces

The multiplicities of Hodge–Tate jumps can be read from traces with uniformly bounded denominators,
which lets jumps pass to `p`-adic limits of representations. These bounded denominators are used to
prove `New.GaloisRep.local_clauses_of_trace_limit`.

For a matrix relation the trace limit alone is not enough. The candidate matrix lies in the
span of the image of the representation, and its trace against every group element is zero.
Non-degeneracy of the trace form on this span then gives the relation itself. Uniform
convergence permits testing on group-ring elements that vary with the approximation index.

## Overview of this theory

One period ring `B = New.Period.Bmax` defines crystalline and potentially crystalline
representations `T` of a group `Γ` mapping to `G_p = Gal(ℚ̄_p/ℚ_p)`, such as `G_K` with `K/ℚ_p`
finite. This ring is Colmez's `B_max`, not Fontaine's `B_cris`, and their comparison is not
formalised. `B` also gives a linear Frobenius and the crystalline cocycles `Z_f(T)`. The Hodge–Tate
jumps of `T` form a multiset of integers, defined via `ℂ_p ⊗ T`.

* `New.Period.ax_mem_closure_fixedField`, `New.Period.tate_eq_zero_of_cyclotomicGp_twist`: for a
  subgroup `J` of `G_p`, `ℂ_p^J` lies in the closure of `ℚ̄_p^J`. An element of `ℂ_p(i)`, `i ≠ 0`,
  fixed by an open subgroup is `0`.
* `New.Period.IsAdmissible.of_jointly_injective`: being crystalline, or potentially crystalline,
  passes to subrepresentations of finite direct sums.
* `New.Period.crysCocycles.finrank_eq`: let `T` be a potentially crystalline `ℤ_p`-lattice with
  jumps `J`. Then `Z_f(T)` is finitely generated of rank `rk T + n · #(negative jumps)`, where `n`
  is the index of the image of `Γ` in `G_p`.
* `New.GaloisRep.local_clauses_of_trace_limit`: let `r` be a continuous Galois representation with
  non-degenerate trace form. Let its trace be a uniform limit of linear combinations of traces of
  continuous representations unramified or crystalline at a place `A`. Require finitely many
  approximations, or the same jumps for all terms. Then `r` is unramified or crystalline at `A`. Its
  jumps follow if their multiplicities are compatible with the limit. A polynomial killing an
  element `s` at `A` passes to `r`, given bounded degrees and convergence weighted by each
  coefficient.

The development proves only the parts of the standard theory that it uses: of the Ax–Sen–Tate
theorem only Ax's weaker form, and of Tate's theorem only the statement on `H⁰`. The notions below
take the place of Fontaine's admissible representations, of the Weil–Deligne representation and of
the Bloch–Kato rank formula. For local–global compatibility of automorphic Galois representations,
only the passage to limits is proved, with `r` given. Crystalline means that the invariants span
`B ⊗ T`.

In place of the Weil–Deligne representation stands `New.Period.linearFrob`. For `s ∈ Γ` and `m ∈ ℕ`,
it is a chosen `B`-linear endomorphism of `B ⊗ T`. It agrees with `φ^m s ⊗ s` on `D_pcris(T)` when
one exists, where `φ` is the Frobenius of `B`. In place of `H¹_f` stands the rank of `Z_f(T)`.

Organisation of `Lib.PadicHodge`. (1) `PeriodRings`: Ax's theorem, `A_inf`, Fontaine's map `θ`,
`B`, the period `t` of `ℤ_p(1)`, `B_dR`. (2) `TateSen`: Tate's theorem, invariants of `B_dR`.
(3) `Crystalline`: `Basic` (definitions, twists), `HodgeTateJumps`, `Regularity` (regularity of
`B`, using `Kisin`). (4) `BlochKato`: the rank, by the fundamental exact sequence; duality is in
`Lib.ClassField.LocalDuality.CrystallineDuality`. (5) `Limit`: the trace-limit theorem.

## Main definitions and results

* `New.Period.exists_uniform_trace_sum_eq_jump`: the multiplicity of one jump is `t` times a sum of
  traces with coefficients of norm at most `1`, where `t` is the same for every crystalline lattice
  with jumps in `[0, n]` and depends only on `Γ`, `n` and the jump.

Notions from other files:
* `New.GaloisRep.HasJumpsAt`: For each local datum at `A` with embedding `e` and each `g` in
  `Gal(ℚ̄_ℓ/ℚ_ℓ)`, the Hodge–Tate jumps of `r` at `g`, with multiplicity, are `J` at the embedding
  `ι_ℓ⁻¹ ∘ g⁻¹ ∘ e` of `E` in `ℂ`.
* `New.Period.IsKilledBy`: the form of `PolyKillsAt` above ℓ. For a Weil pair (s, k), with s acting
  on residues as x ↦ x^(1/ℓ^k), it says that the representation T is potentially crystalline. It
  also says that P kills the operator β = `linearFrob` on `Bmax ℓ` ⊗ T, which acts as φ^k s on the
  elements fixed by all g near 1.
* `New.Period.IsPotentiallyCrystalline`: the elements of B⊗T fixed by all g with j(g) near 1 span
  B⊗T over B.

## Relation to the literature

Known result: Limits of crystalline representations with bounded weights are crystalline. Here the
hypothesis is a uniform limit of traces with unbounded coefficients and ranks, and crystallinity is
Liu's theorem applied to the image of the group ring. The file also proves limit formulas for the
multiplicities of jumps and for killing polynomials. Source: T. Liu, Torsion p-adic Galois
representations and a conjecture of Fontaine, Ann. Sci. ENS 40 (2007) 633–674; L. Berger, Limites de
représentations cristallines, Compositio Math. 140 (2004) 1473–1498; for the passage from traces to
the image of the group ring, P. Wake, C. Wang-Erickson, Deformation conditions for
pseudorepresentations, Forum Math. Sigma 7 (2019).
-/

@[expose] public section

/-!
## Bounded denominators of Hodge–Tate projectors for jumps in [0, n]

Here the instance `𝒥 : OverGp Γ p` gives a map from `Γ` to the absolute Galois group of `ℚ_p`.
`New.Period.IsCrystallineUpTo n ρ` says that `ρ` is crystalline with all jumps in `[0, n]`.
`New.Period.jump` is the multiplicity of a jump.
-/

section HodgeTateProjectors

open Module Matrix IsScalarTower RingHom Function Algebra Submodule.Quotient New.Period.BdRPlus
  algebraMap

/-- If `((a : BPlus) : BdRPlus) = xi ^ m * (w - xi * v)` for some `a : Amax` and `v : BdRPlus`,
then `‖thetaBdR (p ^ (2 * m) * w)‖ ≤ 1`. -/
private lemma New.Period.norm_thetaBdR_pow_mul_le_one {p : ℕ} [ThePrime p] {m : ℕ}
    {w : BdRPlus} {a : Amax} {v : BdRPlus}
    (ha : ((a : BPlus) : BdRPlus) = (xi : BdRPlus) ^ m * (w - xi * v)) :
    ‖thetaBdR ((p : BdRPlus) ^ (2 * m) * w)‖ ≤ 1 := by
  obtain ⟨a', ha'⟩ : (xi : BPlus) ^ m ∣ (a : BPlus) := xi_pow_dvd_iff.mp ⟨_, ha⟩
  -- The quotient `a'` lies in `BPlus`, and `p ^ (2 * m) * a'` comes from some `a'' ∈ Amax`, because
  -- `ξ` divides `mu` (`amaxImage.p_pow_mul_mem_of_dvd_mu`).
  obtain ⟨a'', ha''⟩ : p ^ (2 * m) * a' ∈ amaxImage :=
    amaxImage.p_pow_mul_mem_of_dvd_mu ⟨_, xi_mul_tau.symm⟩ ⟨a, by simpa [smul_def]⟩
  -- Cancel `ξ ^ m` and apply `θ`, which kills `ξ`: the element in question is `θ a''`.
  have h_theta : thetaBdR ((p : BdRPlus) ^ (2 * m) * w) = (thetaAmax a'' : ℂ_[p]) := by
    simp_all [← thetaBPlus_algebraMap_Amax, ← thetaBdR_algebraMap_BPlus, ← algebraMap_apply,
      prime_xi.ne_zero]
  rw [h_theta, ← mem_valRingCp]
  exact (thetaAmax a'').prop

/-- Bounded denominators in `BdRPlus`. Let `R` be a coefficient ring (the integers of a finite
Galois extension of `ℚ_p` in `ℚ̄_p`) and let `e ∈ Amax` be nonzero in `BdR`. Then some
`κ ∈ BdRPlus` with `θ κ ≠ 0`, where `θ = thetaBdR : BdRPlus → ℂ_p`, has `‖θ (κ * z)‖ ≤ 1` for
every `z` such that `e • z` is the image of some `y` under the map `Amax ⊗ R → BdRPlus`. -/
lemma New.Period.exists_norm_thetaBdR_mul_le {p : ℕ} [ThePrime p] (R : CoeffRing p) {e : Amax}
    (he_ne_zero : algebraMap Amax BdR e ≠ 0) :
    ∃ κ : BdRPlus,
      thetaBdR κ ≠ 0 ∧
      ∀ {z : BdRPlus} {y : TensorProduct ℤ_[p] Amax R},
        (toAlgHom ℤ_[p] R BdRPlus).liftEquiv ℤ_[p] Amax R BdRPlus y = e • z →
          ‖thetaBdR (κ * z)‖ ≤ 1 := by
  -- Write `e = ξ ^ m * δ` with `δ` a unit of `BdRPlus` and `ξ = xi`.
  obtain ⟨m, δ, hδ⟩ : ∃ m : ℕ, Associated ((xi : BdRPlus) ^ m) (algebraMap Amax BdRPlus e) :=
    exists_associated_xi_pow
      (ne_zero_of_map ((algebraMap_apply Amax BdRPlus BdR e).symm.trans_ne he_ne_zero))
  set O : TensorProduct ℤ_[p] Amax R →ₐ[Amax] BdRPlus :=
    (toAlgHom ℤ_[p] R BdRPlus).liftEquiv ℤ_[p] Amax R BdRPlus
  -- `N` is `A + ξ ^ (m + 1) B`, for `A` the image of `Amax` in `B = BdRPlus`.
  let N : Submodule Amax BdRPlus :=
    (((toAlgHom Amax BPlus BdRPlus).toLinearMap ∘ₗ Algebra.linearMap Amax BPlus).coprod
      (.mulLeft Amax (xi ^ (m + 1) • 1))).range
  -- A power of `p` moves each `O y` into `N`; by finite generation one power `p ^ c` serves all.
  obtain ⟨c, hc⟩ :
      IsNilpotent (p : End Amax (TensorProduct ℤ_[p] Amax R ⧸ N.comap O.toLinearMap)) := by
    refine End.isNilpotent_iff_of_finite.mpr (Quot.ind fun y ↦ ?_)
    obtain ⟨l, a, v, h⟩ := exists_Ainf_approx (O y) (m + 1)
    exact ⟨l, mod_cast (mk_eq_zero _).mpr ⟨(a, v), by simp [← h, smul_def, ← algebraMap_apply]⟩⟩
  have hκ : thetaBdR ((p : BdRPlus) ^ (2 * m) * ((δ : BdRPlus) * (p : BdRPlus) ^ c)) ≠ 0 := by
    simp [← isUnit_iff, NeZero.ne]
  refine ⟨(p : BdRPlus) ^ (2 * m) * ((δ : BdRPlus) * (p : BdRPlus) ^ c), hκ, fun {z y} h ↦ ?_⟩
  -- So `p ^ c * e * z = a + ξ ^ (m + 1) * v`, and `ξ ^ m` divides `a` since `e = ξ ^ m * δ`.
  -- `p ^ c` kills the class of `y` modulo the preimage of `N`.
  have h_pow_y : ((p ^ c : ℕ) : End Amax (_ ⧸ N.comap O.toLinearMap)) ⟦y⟧ = 0 := by
    rw [p.cast_pow c, hc, LinearMap.zero_apply]
  obtain ⟨a, v, ha⟩ : ∃ (a : Amax) (v : BdRPlus),
      ((a : BPlus) : BdRPlus) = (xi : BdRPlus) ^ m * (δ * (p ^ c * z) - xi * v) := by
    simpa [N, h, smul_def, ← hδ, pow_succ, mul_assoc, mul_left_comm (_ ^ c), ← mul_sub,
      ← eq_sub_iff_add_eq] using (mk_eq_zero _).mp h_pow_y
  simpa only [mul_assoc] using norm_thetaBdR_pow_mul_le_one ha

/-- The canonical `Amax`-algebra map `Amax ⊗ R → BdRPlus`. -/
private noncomputable abbrev New.Period.amaxTensorMap {p : ℕ} [ThePrime p] (R : CoeffRing p) :
    TensorProduct ℤ_[p] Amax R →ₐ[Amax] BdRPlus :=
  (toAlgHom ℤ_[p] R BdRPlus).liftEquiv ℤ_[p] Amax R BdRPlus

/-- Choose a coefficient subring `R : CoeffRing p` containing the elements of
`localFieldOf Γ` of norm at most `1`, a finite extension of `ℚ_p`, and a bound `κ : BdRPlus`
with `thetaBdR κ ≠ 0` such that if the image of `y : Amax ⊗ R` in `BdRPlus` is `e • z`, then
`‖thetaBdR (κ * z)‖ ≤ 1`. -/
private lemma New.Period.exists_coeffRing_norm_bound_of_overGp {p : ℕ} [ThePrime p]
    (Γ : Type) [Group Γ] [OverGp Γ p] {e : Amax} (he_ne_zero : algebraMap Amax BdR e ≠ 0) :
    ∃ (R : CoeffRing p) (κ : BdRPlus),
      thetaBdR κ ≠ 0 ∧
      (∀ x ∈ localFieldOf Γ, ‖x‖ ≤ 1 → x ∈ (R : Subalgebra ℤ_[p] (PadicAlgCl p))) ∧
      ∀ {z : BdRPlus} {y : TensorProduct ℤ_[p] Amax R},
        amaxTensorMap R y = e • z → ‖thetaBdR (κ * z)‖ ≤ 1 := by
  obtain ⟨R, hR⟩ : ∃ R : CoeffRing p,
      ∀ x ∈ localFieldOf Γ, ‖x‖ ≤ 1 → x ∈ (R : Subalgebra ℤ_[p] (PadicAlgCl p)) := by
    obtain ⟨s, hs⟩ := (localFieldOf Γ).essFiniteType_iff.mp inferInstance
    rw [← hs]
    exact CoeffRing.exists_mem_of_mem_adjoin s
  obtain ⟨κ, hκ, h_bound⟩ := exists_norm_thetaBdR_mul_le R he_ne_zero
  exact ⟨R, κ, hκ, hR, fun hy ↦ h_bound hy⟩

/-- An invariant period matrix `U` over `Amax` with `U * U' = e • 1` (`e ≠ 0` in `BdR`) becomes a
Hodge frame `U * Y = hodgeMatrix W k` with `W` invertible over `BdRPlus`, `det Y = 1`, and a lift
`y` of `Y` to `Amax ⊗ R` for any coefficient subring `R` containing the unit ball of
`localFieldOf Γ`. -/
private lemma New.Period.exists_hodgeFrame_tensor_lift {p : ℕ} [ThePrime p] (Γ : Type) [Group Γ]
    [OverGp Γ p] {e : Amax} (he_ne_zero : algebraMap Amax BdR e ≠ 0) {R : CoeffRing p}
    (hR : ∀ x ∈ localFieldOf Γ, ‖x‖ ≤ 1 → x ∈ (R : Subalgebra ℤ_[p] (PadicAlgCl p)))
    {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι] [DecidableEq ι]
    (ε : Basis ι ℤ_[p] T) {ρ : Representation ℤ_[p] Γ T} {U U' : Matrix ι ι Amax}
    (hUU' : U * U' = e • 1)
    (hU : ∀ g : Γ,
      ((ρ g).toMatrix ε ε).map ((↑) : ℤ_[p] → Amax) * U.map (fun x : Amax ↦ toGp g • x) = U) :
    ∃ (Y : SpecialLinearGroup ι (PadicAlgCl p)) (W : GL ι BdRPlus) (k : ι → ℤ)
      (y : Matrix ι ι (TensorProduct ℤ_[p] Amax R)),
      IsHodgeFrame (⊤ : Filter Γ) (fun g : Γ ↦ (ρ g).toMatrix ε ε)
        ((algebraMap Amax BdR).mapMatrix U) Y W.val k ∧
      (amaxTensorMap R).mapMatrix y = (algebraMap (PadicAlgCl p) BdRPlus).mapMatrix Y.val := by
  -- The invariant matrix `U` becomes a Hodge frame: `U * Y = hodgeMatrix W k = W * diag (t ^ k)`,
  -- with `W` invertible over `BdRPlus` and `Y` algebraic, fixed, integral, of determinant `1`.
  have hU_unit : IsUnit ((algebraMap Amax BdR).mapMatrix U) :=
    isUnit_of_mul_isUnit_left (y := (algebraMap Amax BdR).mapMatrix U')
      (by simp [← Matrix.map_mul, hUU', smul_eq_diagonal_mul, he_ne_zero, Pi.isUnit_iff])
  -- `U` is invariant over `BdR` too, being invariant over `Amax` (`hU`).
  obtain ⟨Y, W, k, hF⟩ := exists_isHodgeFrame Γ le_top hU_unit fun g ↦ by
    simpa [comp_def, ← IsScalarTower.algebraMap_apply] using
      congrArg (algebraMap Amax BdR).mapMatrix (hU g)
  obtain ⟨W, rfl⟩ := hF.isUnit
  -- `Y` is fixed and integral, so its entries lie in `R`.
  have hY_mem (i l : ι) : Y.val i l ∈ (R : Subalgebra ℤ_[p] (PadicAlgCl p)) :=
    hR _ (by simpa using fun g ↦ congrFun₂ (hF.eventually_map_eq g) i l) (hF.norm_le_one i l)
  exact ⟨Y, W, k, of fun i l ↦ 1 ⊗ₜ ⟨Y.val i l, hY_mem i l⟩, hF,
    by ext; simp [amaxTensorMap]⟩

/-- Hodge–Tate projectors of lattices with jumps in `[0, n]` have bounded denominators (`𝒥` maps `Γ`
to `Gp p` with open image). Some `t ∈ ℂ_p`, depending on `Γ`, `n`, `w` only, serves each crystalline
`T` with jumps in `[0, n]`, basis `ε`, `x ∈ T`. Some `z` has (a) `‖z s‖ ≤ 1` and (b) for potentially
crystalline `r` and `ℤ_p`-linear `u` with `u (g y) = r g * u y`, `u x = 1`,
`t * ∑ s, z s * γ (trace (u (ε s)))` is the multiplicity of the jump `w` of `r` at `γ`. -/
lemma New.Period.exists_uniform_trace_sum_eq_jump {p : ℕ} [ThePrime p] (Γ : Type) [Group Γ]
    [𝒥 : OverGp Γ p] (n : ℕ) (w : ℤ) :
    ∃ t : ℂ_[p],
      ∀ {T ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Fintype ι] (ε : Basis ι ℤ_[p] T)
        {ρ : Representation ℤ_[p] Γ T} (x : T),
      IsCrystallineUpTo (R := ℤ_[p]) n ρ →
      ∃ z : ι → ℂ_[p],
        (∀ s : ι, ‖z s‖ ≤ 1) ∧
        ∀ (γ : PadicAlgCl p →ₐ[ℤ_[p]] ℂ_[p]) (r : PadicRep Γ p)
          (u : T →ₗ[ℤ_[p]] Matrix r.Index r.Index (PadicAlgCl p)),
          (∀ (g : Γ) (y : T), u (ρ g y) = (r.rep g).val * u y) →
          u x = 1 →
          IsPotentiallyCrystalline (matrixRep r.rep) →
          t * ∑ s : ι, z s * γ (u (ε s)).trace = jump (matrixRep r.rep) γ w := by
  classical
  -- In a Hodge frame `W` of `T`, conjugating the weight-`w` diagonal projector by `W` produces
  -- bounded-denominator trace coefficients with denominators cleared by one `κ`.
  -- `e` is a uniform denominator: every such `T` has a period matrix `U` over `Amax`, with
  -- invariant columns, and `U'` with `U * U' = e • 1`.
  obtain ⟨e, he_unit, h_unif⟩ := Lift.uniform_period_bound Γ n
  have he_ne_zero : algebraMap Amax BdR e ≠ 0 :=
    (algebraMap_apply _ Bmax BdR e).trans_ne (he_unit.map _).ne_zero
  obtain ⟨R, κ, hκ, hR, h_bound⟩ :=
    New.Period.exists_coeffRing_norm_bound_of_overGp Γ he_ne_zero
  -- `O` is the map `Amax ⊗ R → BdRPlus`.
  set O : TensorProduct ℤ_[p] Amax R →ₐ[Amax] BdRPlus := amaxTensorMap R
  refine ⟨(thetaBdR κ)⁻¹, fun {T ι} _ _ _ ε ρ x h_crys ↦ ?_⟩
  have : Module.Finite ℤ_[p] T := Finite.of_basis ε
  obtain ⟨U, U', hUU', hU⟩ := (h_unif ε h_crys).right
  obtain ⟨⟨Y, hY_det⟩, W, k, y, hF, hy⟩ :=
    New.Period.exists_hodgeFrame_tensor_lift Γ he_ne_zero hR ε hUU' hU
  -- `β l` has weight `k l`, and its values on `ε` are row `l` of `(θ W)⁻¹`.
  let Wθ : GL ι ℂ_[p] := Units.map thetaBdR.toRingHom.mapMatrix.toMonoidHom W
  obtain ⟨β, hβ, hβW⟩ := (hasJumps_of_rows (ρ := ρ) (γ := ofId ℤ_[p] ℂ_[p]) ε Wθ⁻¹ k
    (.of_forall fun g ↦ inv_mul_apply_of_isHodgeTateFrame (P := Wθ) <|
      (congrArg (fun M ↦ IsHodgeTateFrame M Wθ k (toGp g)) (Matrix.ext fun _ _ ↦
        (IsScalarTower.algebraMap_apply ℤ_[p] (PadicAlgCl p) ℂ_[p] _).symm)).mp
        (isHodgeTateFrame_of_hodgeMatrix (hF.eventually_mul_smul_eq g)))).right
  -- Diagonal matrices commute, so `U * O y = W * diag (t ^ k)` semiconjugates the projector.
  have hconj := RingHom.semiconjBy_diagonal_of_mul_eq_mul_diagonal (algebraMap BdRPlus BdR)
    (IsFractionRing.injective BdRPlus BdR) (U := (algebraMap Amax BdRPlus).mapMatrix U)
    (Y := O.mapMatrix y) (W := W) ({i | w = k i}.indicator (1 : ι → BdRPlus)) <| by
      have hmul := hF.mul_map_eq; rw [hy]
      simp only [hodgeMatrix, RingHom.mapMatrix_apply, Matrix.map_map] at hmul ⊢; exact hmul
  obtain ⟨z, hz, h_formula⟩ :=
    ε.exists_forall_norm_le_one_and_inv_mul_sum_mul_trace_eq_card_filter O
      (thetaBdR.restrictScalars ℤ_[p]) hκ (fun _ ⟨_, hm⟩ ↦ h_bound hm) (x := x) hUU'
      (by rw [hy, ← RingHom.map_det, hY_det, map_one]) hconj
      (v := fun i ↦ algebraMap Amax _ (algebraMap ℤ_[p] Amax (ε.repr x i)))
      (funext fun i ↦ (O.commutes _).trans (IsScalarTower.algebraMap_apply _ _ _ _).symm)
      (fun l s ↦ (hβW l s).trans (by simp [Wθ, Units.coe_map_inv]))
  refine ⟨z, hz, fun γ r u hu hx h_pcr ↦ ?_⟩
  obtain ⟨P, k₁, -, h_jumps, b, hb, hbP⟩ :=
    h_pcr.exists_isHodgeTateFrame (Pi.basisFun (PadicAlgCl p) r.Index) γ
  -- `u` takes `θ z` to the projector onto the jump `w` of `r` in this frame, so the
  -- multiplicity of `w` among the weights `k₁` is the trace that `h_formula` reads off.
  rw [h_jumps w, Multiset.count_map, ← Finset.filter_val, Finset.card_val, ← h_formula P k₁
    (fun t ↦ (u t).map γ) (by simp [hx]) fun i c ↦ ?_]
  · exact congrArg ((thetaBdR κ)⁻¹ * ·)
      (Finset.sum_congr rfl fun s _ ↦ congrArg (z s * ·) (AddMonoidHom.map_trace γ _))
  · -- Entry `(i, c)` of `P⁻¹ * γ (u ·)` has weight `k₁ i`, hence lies in the `k₁ i`-span.
    let φ : hodgeTateMaps ρ (ofId ℤ_[p] ℂ_[p]) (k₁ i) :=
      hodgeTateMaps.pull (φ := algebraMap ℤ_[p] (PadicAlgCl p))
        ⟨applyVec u (Pi.single c 1), by simp⟩ (by simp [hu, -mulVec_single]) ⟨b i, hb i⟩
    refine ⟨φ.val, Submodule.span_induction (fun _ hx ↦ Submodule.subset_span hx)
      (Submodule.zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _) (fun a f _ hf ↦
        (LinearMap.ext (f := (a : ℂ_[p]) • f) (g := a • f) fun y ↦
          IsScalarTower.algebraMap_smul ℂ_[p] a (f y)) ▸ Submodule.smul_mem _ _ hf)
      (hodgeTateMaps.mem_span_same_weight hβ φ.prop (β.mem_span _)), fun t ↦ ?_⟩
    change b i (u t *ᵥ Pi.single c 1) = ((↑P⁻¹ : Matrix r.Index r.Index ℂ_[p]) * (u t).map γ) i c
    simp [pi_eq_sum_univ' (col _ c), ← hbP, ↓Matrix.mul_apply, mul_comm]

end HodgeTateProjectors

/-!
## Goodness, jumps and killing polynomials at limits of traces

The conditions are `New.GaloisRep.IsGoodAt` (unramified off ℓ, crystalline above ℓ),
`New.GaloisRep.JumpsRelAt` (a relation on the multiplicities of the Hodge–Tate jumps) and
`New.GaloisRep.PolyKillsAt` (a polynomial kills a given element). Off ℓ these are linear relations
in the group ring, which pass to the limit because the trace form is non-degenerate
(`New.IsTraceNondeg`). Above ℓ one first bounds all jumps, so that the periods have bounded
denominators, and then reduces to such relations.
-/

section LocalLimit

open Matrix Polynomial MonoidAlgebra Finset Module Metric IsUltrametricDist Submodule Set New.Period
  hodgeTateMaps TensorProduct Function LinearMap Amax Filter

namespace New.GaloisRep

variable {ℓ : ℕ} [ThePrime ℓ] {G m I : Type} [Group G] [Fintype m] [DecidableEq m]
  {r : G →* GL m (PadicAlgCl ℓ)} {ι : I → Type} [∀ η : I, Fintype (ι η)]

/-- Elements of `ℤ_[ℓ]` have norm at most `1` in `PadicAlgCl ℓ`. -/
private lemma norm_algebraMap_padicInt_le_one (c : ℤ_[ℓ]) :
    ‖algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) c‖ ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply ℤ_[ℓ] ℚ_[ℓ], PadicAlgCl.norm_extends]
  exact c.prop

/-- If the combinations of the traces of the `ρ η x` with coefficients `a η x` tend uniformly on `G`
to `b` times the trace of `r`, they do so uniformly on the group ring `ℤ_ℓ[G]`: for each `ε > 0`,
eventually along `F` the error is at most `ε` at every `y`. Representations act on the group ring
by `groupRingHom`, their linear extension; `⟨r⟩` is `r` as a `PadicRep`. -/
lemma eventually_trace_sub_sum_mem_closedBall {F : Filter I}
    {a : (η : I) → ι η → PadicAlgCl ℓ}
    {ρ : (η : I) → ι η → PadicRep G ℓ} {b : PadicAlgCl ℓ}
    (h_conv : TendstoUniformly
      (fun (η : I) (g : G) ↦ ∑ x : ι η, a η x * ((ρ η x).rep g).val.trace)
      (fun g : G ↦ b * (r g).val.trace) F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η : I in F, ∀ y : ℤ_[ℓ][G],
      b * (groupRingHom ⟨r⟩ y).trace - ∑ x : ι η, a η x * (groupRingHom (ρ η x) y).trace ∈
        closedBall 0 ε :=
  TauCeti.RepresentationTheory.eventually_trace_sub_sum_mem_closedBall
    (r := (Units.coeHom _).comp r) (ρ := fun η x ↦ (Units.coeHom _).comp (ρ η x).rep)
    norm_algebraMap_padicInt_le_one h_conv hε

/-- Linear relations pass to the limit. Let `r` have non-degenerate trace form, `F` be a proper
filter, `S` a finite set of indices `l`, and let the traces of the `ρ η x` weighted by `a * c l`
tend uniformly to `b l` times the trace of `r`. If the group ring elements `y θ l` satisfy the
relation with coefficients `c l θ x` in each `ρ θ x`, and their combination with coefficients `b l`
has a value `M` in `r` that does not depend on `θ`, then `M = 0`. -/
lemma matrix_eq_zero_of_relation_of_limit (F : Filter I) [NeBot F]
    (hr_nondeg : IsTraceNondeg r)
    (a : (η : I) → ι η → PadicAlgCl ℓ) (ρ : (η : I) → ι η → PadicRep G ℓ) (S : Finset ℕ)
    {b : ℕ → PadicAlgCl ℓ} {c : ℕ → (η : I) → ι η → PadicAlgCl ℓ}
    (h_conv : ∀ l : ℕ, TendstoUniformly
      (fun (η : I) (g : G) ↦ ∑ x : ι η, (a * c l) η x * ((ρ η x).rep g).val.trace)
      (fun g : G ↦ b l * (r g).val.trace) F)
    (y : I → ℕ → ℤ_[ℓ][G])
    (hy_rel : ∀ (θ : I) (x : ι θ), ∑ l ∈ S, c l θ x • groupRingHom (ρ θ x) (y θ l) = 0)
    {M : Matrix m m (PadicAlgCl ℓ)}
    (hM_eq : ∀ θ : I, (∑ l ∈ S, b l • groupRingHom ⟨r⟩ (y θ l) : Matrix m m (PadicAlgCl ℓ)) = M) :
    M = 0 :=
  TauCeti.RepresentationTheory.matrix_eq_zero_of_trace_limit_relation
    (r := (Units.coeHom _).comp r) (ρ := fun η x ↦ (Units.coeHom _).comp (ρ η x).rep)
    norm_algebraMap_padicInt_le_one hr_nondeg S (fun l _ ↦ h_conv l) y hy_rel hM_eq

end New.GaloisRep

/-- Let the maps `x ↦ u o x *ᵥ v` intertwine a lattice `lat` with potentially crystalline `σ o`,
let `(toGp s, k)` be a Weil pair (`s` acts on residues as `x ↦ x ^ (1 / ℓ ^ k)`), and let `y` lie in
the `Amax`-span of the invariant periods of `lat` (elements of `Amax ⊗ T` fixed by `Γ`). Then one
`y' ∈ Amax ⊗ T` represents `linearFrob` of `s` on the image of `y` in every `σ o`; here
`periodTensorMap Amax Bmax f` is the map `a ⊗ x ↦ a ⊗ f x` into `Bmax ⊗ _`. -/
lemma New.GaloisRep.exists_periodTensorMap_eq_linearFrob {ℓ : ℕ} [ThePrime ℓ] {Γ T κ : Type}
    [Group Γ] [OverGp Γ ℓ] [AddCommGroup T] [Module ℤ_[ℓ] T] {n : κ → Type} [∀ o : κ, Fintype (n o)]
    {lat : Representation ℤ_[ℓ] Γ T}
    {σ : (o : κ) → Representation (PadicAlgCl ℓ) Γ (n o → PadicAlgCl ℓ)}
    (hσ : ∀ o : κ, IsPotentiallyCrystalline (σ o))
    {u : (o : κ) → T →ₗ[ℤ_[ℓ]] Matrix (n o) (n o) (PadicAlgCl ℓ)}
    (h_equiv : ∀ (o : κ) (v : n o → PadicAlgCl ℓ) (g : Γ) (x : T),
      applyVec (u o) v (lat g x) = σ o g (applyVec (u o) v x))
    {s : Γ} {k : ℕ} (hs : IsWeilPair (toGp s) k) {y : Amax ⊗[ℤ_[ℓ]] T}
    (hy : y ∈ span Amax (fixedPeriods lat Amax ⊤)) :
    ∃ y' : Amax ⊗[ℤ_[ℓ]] T, ∀ (o : κ) (v : n o → PadicAlgCl ℓ),
      periodTensorMap Amax Bmax (applyVec (u o) v) y' =
        linearFrob (σ o) s k (periodTensorMap Amax Bmax (applyVec (u o) v) y) := by
  -- On invariant elements `linearFrob` acts by φ ^ k s on periods and by s on `T`, which keeps
  -- `Amax ⊗ T`; extend by linearity.
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_iff_linearCombination Amax _ _).1 hy
  refine ⟨∑ t ∈ c.support, c t • tensorAction Amax
    ((Multiplicative.ofAdd k, toGp s) : FrobGal) (lat s) t.val, fun o v ↦ ?_⟩
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul_of_tower]
  refine sum_congr rfl fun t _ ↦ congrArg (c t • ·) ?_
  exact .symm <| (linearFrob_apply (hσ o) hs
    (fixedPeriods.periodTensorMap_mem (.of_forall (h_equiv o v))
      ((nearOne _).univ_mem' t.property))).trans (tensorAction_periodTensorMap (h_equiv o v _) ..)

namespace New.GaloisRep

variable {ℓ : ℕ} [ThePrime ℓ] {E m I : Type} [Field E] [EmbeddedNumberField E] [Fintype m]
  [DecidableEq m] {ι : I → Type} [∀ η : I, Fintype (ι η)]

section Chart

/-- The map `g ↦ χ(g) ^ (-d) · [g]` from the decomposition group at `A` to the group ring, where `χ`
is the cyclotomic character. A representation read along it is its Tate twist by `χ ^ (-d)`. -/
noncomputable def tateTwistHom (A : ClosurePlace) [PadicPlaceEmbedding E A ℓ] (d : ℕ) :
    decompGroup Gal(Ω/E) A →* ℤ_[ℓ][Gal(Ω/E)] :=
  singleHom.comp (((Units.coeHom ℤ_[ℓ]).comp (χ⁻¹ ^ d)).prod (decompGroup Gal(Ω/E) A).subtype)

variable {A : ClosurePlace} [PadicPlaceEmbedding E A ℓ]

/-- Read along `tateTwistHom A d`, an element `g` acts as `χ(g) ^ (-d)` times its action in `σ`. -/
lemma viaGroupRing_tateTwistHom {d : ℕ} {σ : PadicRep Gal(Ω/E) ℓ} (g : decompGroup Gal(Ω/E) A)
    (x : σ.Index → PadicAlgCl ℓ) :
    viaGroupRing (tateTwistHom A d) σ g x = (χ g ^ (-d : ℤ)).val • decompRep σ.rep A g x := by
  simp [tateTwistHom]

/-- A continuous representation `σ` has finitely many Hodge–Tate jumps at `A`: the integers `k`
of nonzero multiplicity at some `γ : ℚ̄_ℓ → ℂ_ℓ`, for the restriction of `σ` to the decomposition
group at `A`, form a finite set. -/
lemma finite_setOf_jump_ne_zero {σ : PadicRep Gal(Ω/E) ℓ} (hσ : Continuous σ.rep) :
    {k : ℤ | ∃ γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ], jump (decompRep σ.rep A) γ k ≠ 0}.Finite := by
  -- The image `L` of the group ring is a lattice, so its jumps are bounded. A jump of `σ` is a jump
  -- of `L`, by pulling back along y ↦ y v.
  let Δ : Subgroup Gal(Ω/E) := decompGroup Gal(Ω/E) A
  obtain ⟨L, q, u, _, _, -, hu, -⟩ :=
    exists_finite_groupRing_quotient Δ (τ := fun _ : Unit ↦ σ) fun _ ↦ hσ
  obtain ⟨n, h_bound⟩ := exists_jump_bound (γ := Algebra.ofId ℤ_[ℓ] ℂ_[ℓ])
    (ρ := actionRep _ L (q.toMonoidHom.comp (.comp (of ℤ_[ℓ] Gal(Ω/E)) Δ.subtype)))
  refine (finite_Icc (-(n : ℤ)) n).subset fun k ⟨γ, hk⟩ ↦
    h_bound k fun h_jump_zero ↦ hk <| jump_eq_zero_iff.mpr fun f hf ↦ f.ext fun v ↦ ?_
  -- A form `f` of weight `k` for `σ` gives, for each vector `v`, the form `y ↦ f (y v)` of
  -- weight `k` for `L`; that one is zero, so `f v = 0`.
  have h_pull := jump_eq_zero_iff.mp h_jump_zero _ (pull (asSemilinear (applyVec (u ())) (v, γ))
    (by simp [hu, asSemilinear]) ⟨_, hf⟩).prop
  -- At `y = 1` the pulled-back form is `f v`; `simp` does not unfold `pull`.
  exact (congrArg f (by simp [asSemilinear])).trans (LinearMap.congr_fun h_pull 1)

/-- If the twist of `σ` by `χ ^ (-d)` is crystalline and every jump of `σ` at `A` has absolute
value at most `d`, then the twist is crystalline with jumps in `[0, 2 d]`: the twist adds `d` to
every jump. -/
lemma isCrystallineUpTo_tateTwistHom {d : ℕ} {σ : PadicRep Gal(Ω/E) ℓ}
    (h_twist : IsCrystalline (viaGroupRing (tateTwistHom A d) σ))
    (h_bound : ∀ (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (k : ℤ),
      jump (decompRep σ.rep A) γ k ≠ 0 → k.natAbs ≤ d) :
    IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) σ) := by
  refine ⟨h_twist, fun γ k hk ↦ ?_⟩
  have h_shift : (k - d).natAbs ≤ d := h_bound γ _ <| by
    rw [← jump_twist_cyclotomicGp _ (viaGroupRing_tateTwistHom (d := d))]
    simpa using hk
  omega

end Chart

/-- The trace of `r` is the uniform limit along `F` of the sums ∑ᵢ a η i · tr ρ η i, where the
`ρ η i` are unramified or crystalline at `A`, and are finitely many or share their jumps. -/
structure IsTraceLimit [PadicIso ℓ] (r : GalRep ℓ E m) (A : ClosurePlace) (F : Filter I)
    (a : (η : I) → ι η → PadicAlgCl ℓ) (ρ : (η : I) → ι η → PadicRep Gal(Ω/E) ℓ) : Prop where
  /-- The limit is continuous. -/
  continuous_limit : Continuous r
  /-- The trace form of the limit is non-degenerate. -/
  isTraceNondeg : IsTraceNondeg r
  /-- Each `ρ η i` is continuous. -/
  continuous_approx (η : I) (i : ι η) : Continuous (ρ η i).rep
  /-- Each `ρ η i` is unramified or crystalline at `A`. -/
  isGoodAt_approx (η : I) (i : ι η) : IsGoodAt (ρ η i).rep A
  /-- There are finitely many `η`, or all `ρ η i` have the same jumps. -/
  finite_or_hasJumpsAt : Finite I ∨
    ∃ J : (E →+* ℂ) → Multiset ℤ, ∀ (η : I) (i : ι η), HasJumpsAt (ρ η i).rep A J
  /-- The combinations of traces converge uniformly along `F` to the trace of `r`. -/
  tendstoUniformly_trace :
    TendstoUniformly (fun (η : I) (g : Gal(Ω/E)) ↦ ∑ i : ι η, a η i * ((ρ η i).rep g).val.trace)
      (fun g : Gal(Ω/E) ↦ (r g).val.trace) F

namespace IsTraceLimit

variable [PadicIso ℓ] {r : GalRep ℓ E m} {A : ClosurePlace} {F : Filter I}
  {a : (η : I) → ι η → PadicAlgCl ℓ} {ρ : (η : I) → ι η → PadicRep Gal(Ω/E) ℓ}

/-- An exact finite linear combination of traces of representations good at `A` gives a constant
trace limit when the representations are continuous and the limit has non-degenerate trace form. -/
theorem of_trace_eq_sum {T : Type} [Fintype T] {b : T → PadicAlgCl ℓ}
    {σ : T → PadicRep Gal(Ω/E) ℓ} (hr : Continuous r) (hr_nondeg : IsTraceNondeg r)
    (hσ_cont : ∀ i, Continuous (σ i).rep) (hσ_good : ∀ i, IsGoodAt (σ i).rep A)
    (htr : ∀ g : Gal(Ω/E), (r g).val.trace = ∑ i, b i * ((σ i).rep g).val.trace) :
    IsTraceLimit r A (pure ()) (fun _ ↦ b) fun _ ↦ σ where
  continuous_limit := hr
  isTraceNondeg := hr_nondeg
  continuous_approx _ := hσ_cont
  isGoodAt_approx _ := hσ_good
  finite_or_hasJumpsAt := .inl inferInstance
  tendstoUniformly_trace := by simp [htr, Metric.tendstoUniformly_iff]

/-- `Amax` has a `p`-adic basis, for the ideal of `ℤ_p` generated by `p`. -/
lemma _root_.New.Period.nonempty_adicBasis_span_natCast (p : ℕ) [ThePrime p] :
    Nonempty (Lift.AdicBasis (Ideal.span {(p : ℤ_[p])}) Amax) := by
  rw [← PadicInt.maximalIdeal_eq_span_p]
  exact nonempty_adicBasis _ PadicInt.maximalIdeal_eq_span_p

/-- The convergence of traces is uniform on the group ring: for every `ε > 0`, eventually along
`F`, the trace of every `y ∈ ℤ_ℓ[Gal(Ω/E)]` on `r` differs by at most `ε` from the combination
∑ᵢ a η i · (trace of `y` on `ρ η i`). -/
lemma eventually_norm_trace_sub_le (h : IsTraceLimit r A F a ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η : I in F, ∀ y : ℤ_[ℓ][Gal(Ω/E)],
      ‖(groupRingHom ⟨r⟩ y).trace - ∑ i : ι η, a η i * (groupRingHom (ρ η i) y).trace‖ ≤ ε := by
  simpa using eventually_trace_sub_sum_mem_closedBall (b := 1) (r := r) (ρ := ρ)
    (by simpa using h.tendstoUniformly_trace) hε

/-- In a chart at `A` (an embedding `PadicPlaceEmbedding E A ℓ`), the integers that occur as jumps
of some `ρ η i` at some `γ : ℚ̄_ℓ → ℂ_ℓ` form a finite set. -/
lemma finite_setOf_jump_approx_ne_zero (h : IsTraceLimit r A F a ρ) [PadicPlaceEmbedding E A ℓ] :
    {k : ℤ | ∃ (η : I) (i : ι η) (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]),
      jump (decompRep (ρ η i).rep A) γ k ≠ 0}.Finite := by
  rcases h.finite_or_hasJumpsAt with h_fin | ⟨J, h_same⟩
  · simpa only [ofPred_exists] using finite_iUnion fun η ↦
      finite_iUnion fun i ↦ finite_setOf_jump_ne_zero (h.continuous_approx η i)
  · -- Every `γ : Q̄_ℓ → ℂ_ℓ` is an element `g γ` of `Gp ℓ` followed by the inclusion.
    choose g hg using exists_gp_eq_algHom (p := ℓ)
    refine (finite_iUnion fun τ ↦ (J τ).finite_toSet).subset ?_
    rintro k ⟨η, i, γ, hk⟩
    exact mem_iUnion.mpr ⟨_, Multiset.count_ne_zero.mp ((h_same η i (hg γ) k).trans_ne hk)⟩

variable [NeBot F]

section LimitProperties

variable (h : IsTraceLimit r A F a ρ)
include h

/-- In a chart at `A`, one Tate twist, by `χ ^ (-d)` (`tateTwistHom A d`), makes `r` and all
`ρ η i` crystalline with jumps in `[0, 2 d]` (`IsCrystallineUpTo (2 * d)`). -/
lemma exists_isCrystallineUpTo_tateTwistHom [PadicPlaceEmbedding E A ℓ] :
    ∃ d : ℕ, IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) ⟨r⟩) ∧
      ∀ (η : I) (i : ι η), IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) (ρ η i)) := by
  -- Take `d` above all jumps. The twist of `r` is crystalline as a limit.
  obtain ⟨d, hd⟩ := (((finite_setOf_jump_ne_zero (A := A) (σ := ⟨r⟩) h.continuous_limit).union
    h.finite_setOf_jump_approx_ne_zero).image Int.natAbs).bddAbove
  have h_approx η i := isCrystallineUpTo_tateTwistHom
    ((h.isGoodAt_approx η i).2.tate_twist _ viaGroupRing_tateTwistHom)
    fun γ k hk ↦ hd ⟨k, .inr ⟨η, i, γ, hk⟩, rfl⟩
  exact ⟨d, isCrystallineUpTo_tateTwistHom
    (isCrystalline_of_trace_limit _ h.continuous_limit h.isTraceNondeg h_approx h.continuous_approx
      fun ε hε ↦ (h.eventually_norm_trace_sub_le hε).exists.imp fun η hη y hy ↦ by
        simpa [hy] using hη y)
    fun γ k hk ↦ hd ⟨k, .inl ⟨γ, hk⟩, rfl⟩, h_approx⟩

/-- In a chart at `A` (an embedding `PadicPlaceEmbedding E A ℓ`), the restriction of `r` to the
decomposition group at `A` is crystalline. -/
lemma isCrystalline [PadicPlaceEmbedding E A ℓ] :
    IsCrystalline (decompRep r A) := by
  obtain ⟨d, ⟨h_twist_crys, -⟩, -⟩ := h.exists_isCrystallineUpTo_tateTwistHom
  -- the twist by `χ ^ d` undoes `tateTwistHom A d`
  have h_untwist (g : decompGroup Gal(Ω/E) A) (x : m → PadicAlgCl ℓ) :
      decompRep r A g x = (χ g ^ (d : ℤ)).val • viaGroupRing (tateTwistHom A d) ⟨r⟩ g x := by
    rw [viaGroupRing_tateTwistHom]
    simp [smul_smul, ← mul_pow]
  exact h_twist_crys.tate_twist d h_untwist

/-- A limit of traces of representations that are unramified or crystalline at `A` is unramified or
crystalline at `A`. -/
theorem isGoodAt : IsGoodAt r A := by
  refine ⟨fun hA s hs ↦ ?_, h.isCrystalline⟩
  -- Off ℓ, the relation s - 1 = 0 on inertia passes to the limit.
  have h_unram (θ : I) (x : ι θ) : (ρ θ x).rep s = 1 := (h.isGoodAt_approx θ x).left hA s hs
  have h_rel : (r s).val - 1 = 0 :=
    matrix_eq_zero_of_relation_of_limit F h.isTraceNondeg a ρ {0} (b := fun _ ↦ 1)
      (c := fun _ ↦ 1) (fun _ ↦ by simpa using h.tendstoUniformly_trace)
      (fun _ _ ↦ .single s 1 - 1) (by simp [h_unram]) (by simp)
  exact Units.ext (sub_eq_zero.mp h_rel)

/-- Suppose the trace of `r` is the uniform limit along the nontrivial filter `F` of the sums
∑ᵢ a η i · tr (ρ η i), where the `ρ η i` are unramified or crystalline at the place `A` and are
either finitely many or share their jumps (`IsTraceLimit r A F a ρ`). Suppose also that we fix an
embedding of Ω into ℚ̄_ℓ inducing `A`, with a compatible map from the decomposition group to
Gal(ℚ̄_ℓ/ℚ_ℓ) (`PadicPlaceEmbedding E A ℓ`). Then for every `γ` and `w`, the multiplicity of the
Hodge–Tate jump `w` at `γ` of `r` restricted to the decomposition group at `A` is the limit along
`F` of ∑ᵢ a η i · (the multiplicity of `w` at `γ` for the corresponding restriction of `ρ η i`). -/
theorem tendsto_jump [PadicPlaceEmbedding E A ℓ] (γ : PadicAlgCl ℓ →ₐ[ℤ_[ℓ]] ℂ_[ℓ]) (w : ℤ) :
    Tendsto (fun η : I ↦ ∑ i : ι η, a η i * jump (decompRep (ρ η i).rep A) γ w) F
      (nhds (jump (decompRep r A) γ w)) := by
  -- After a common twist the image `L θ` of the group ring in r and the `ρ θ x`, listed as `X θ o`,
  -- is a crystalline lattice. `exists_uniform_trace_sum_eq_jump` reads the multiplicity of w in
  -- `X θ o` as `t * ∑ s, z θ s * γ (trace at y θ s)`, with `t` independent of θ and `‖z θ s‖ ≤ 1`.
  let Δ : Subgroup Gal(Ω/E) := decompGroup Gal(Ω/E) A
  let X (η : I) : Option (ι η) → PadicRep Gal(Ω/E) ℓ := Option.elim' ⟨r⟩ (ρ η)
  obtain ⟨d, h_limit, h_approx⟩ := h.exists_isCrystallineUpTo_tateTwistHom
  have h_in (θ : I) : ∀ o, IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) (X θ o)) :=
    Option.rec h_limit (h_approx θ)
  choose L q u hL using fun η ↦ exists_finite_groupRing_quotient Δ (τ := X η)
    (Option.rec h.continuous_limit (h.continuous_approx η))
  have hL_free (η : I) : Free ℤ_[ℓ] (L η) := (hL η).free
  have hL_finite (η : I) : Module.Finite ℤ_[ℓ] (L η) := (hL η).finite
  have h_iso {x : PadicAlgCl ℓ} : ‖γ x‖ = ‖x‖ := by
    obtain ⟨g, hg⟩ := exists_gp_eq_algHom γ
    simp [hg, ← UniformSpace.Completion.algEquiv_smul_coe]
  -- In the twist the jump w is w - (-d).
  obtain ⟨t, ht⟩ := exists_uniform_trace_sum_eq_jump Δ (2 * d) (w - -d)
  choose z hz h_proj using fun θ ↦ ht (finBasis ℤ_[ℓ] (L θ)) 1 ((hL θ).isCrystallineUpTo (h_in θ))
  choose y hy using fun θ s ↦ (hL θ).surjective (finBasis ℤ_[ℓ] _ s)
  have h_read (θ : I) (o : Option (ι θ)) : γ (jump (decompRep (X θ o).rep A) γ w : PadicAlgCl ℓ) =
      t * ∑ s, z θ s * γ (groupRingHom (X θ o) (y θ s)).trace := by
    have h₀ := h_proj θ γ ⟨.toHomUnits _⟩ (u θ o) (by simp [(hL θ).factors]) (by simp)
      (h_in θ o).left.isPotentiallyCrystalline
    rw [map_natCast, ← jump_twist_cyclotomicGp (-d : ℤ) viaGroupRing_tateTwistHom, ← h₀]
    exact congrArg (t * ·) (Finset.sum_congr rfl fun s _ ↦ by rw [← hy, ← (hL θ).factors]; rfl)
  exact (Metric.tendstoUniformly_iff.mpr fun ε hε ↦
      (h.eventually_norm_trace_sub_le (half_pos hε)).mono fun η hη g ↦
        (dist_eq_norm _ _).trans_lt ((hη g).trans_lt (half_lt_self hε))
    ).tendsto_sum_mul_of_isUltrametricDist (γ := γ.toRingHom) (fun _ ↦ h_iso) t y z
    (.of_forall hz) (.of_forall fun θ ↦ h_read θ none) (.of_forall fun θ i ↦ h_read θ (some i))

/-- Let the jump multiplicities of `ρ η i` be `R'`-related to `J' η i`. Suppose that `n` is
`R`-related to the multiplicity in `J` whenever numbers `x η i` are `R'`-related to the
multiplicities in `J' η i` and ∑ᵢ a η i · x η i tends to `n`. Then the jump multiplicities of `r`
are `R`-related to `J`. -/
theorem jumpsRelAt {R R' : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ}
    {J' : (η : I) → ι η → (E →+* ℂ) → Multiset ℤ}
    (h_jump : ∀ (η : I) (i : ι η), JumpsRelAt (ρ η i).rep A R' (J' η i))
    (h_rel : ∀ (τ : E →+* ℂ) (u : ℤ) (x : (η : I) → ι η → ℕ) (n : ℕ),
      (∀ (η : I) (i : ι η), R' ((J' η i τ).count u) (x η i)) →
      Tendsto (fun η : I ↦ ∑ i : ι η, a η i * x η i) F (nhds n) →
      R ((J τ).count u) n) :
    JumpsRelAt r A R J :=
  fun _ γ _ hg u ↦ h_rel _ u _ _ (fun η i ↦ h_jump η i hg u) (h.tendsto_jump γ u)

/-- The traces of `ρ η i`, weighted by the trace-limit weights `a η i` and by each coefficient of
`Q η i`, converge uniformly along `F` to the trace of `r` weighted by the corresponding coefficient
of `P`. -/
abbrev CoeffTraceLimit (_ : IsTraceLimit r A F a ρ) (P : (PadicAlgCl ℓ)[X])
    (Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]) : Prop :=
  ∀ l : ℕ, TendstoUniformly
    (fun (η : I) (g : Gal(Ω/E)) ↦
      ∑ i : ι η, a η i * (Q η i).coeff l * ((ρ η i).rep g).val.trace)
    (fun g : Gal(Ω/E) ↦ P.coeff l * (r g).val.trace) F

/-- Relations in the group ring pass to the limit. Let the traces weighted by the coefficients of
the `Q η i` and of `P` converge (`h_coeff`). If the group ring elements `y θ l` satisfy, in each
`ρ θ x`, the relation with the coefficients of `Q θ x`, and their combination with the
coefficients of `P` has in `r` a value `M` that does not depend on `θ`, then `M = 0`. -/
lemma eq_zero_of_relation {n : ℕ} {P : (PadicAlgCl ℓ)[X]}
    {Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]} (h_coeff : h.CoeffTraceLimit P Q)
    (y : I → ℕ → ℤ_[ℓ][Gal(Ω/E)])
    (hy_rel : ∀ (θ : I) (x : ι θ),
      ∑ l ∈ range n, (Q θ x).coeff l • groupRingHom (ρ θ x) (y θ l) = 0)
    {M : Matrix m m (PadicAlgCl ℓ)}
    (hM_eq : ∀ θ : I,
      (∑ l ∈ range n, P.coeff l • groupRingHom ⟨r⟩ (y θ l) : Matrix m m (PadicAlgCl ℓ)) = M) :
    M = 0 :=
  matrix_eq_zero_of_relation_of_limit F h.isTraceNondeg a ρ (range n)
    (c := fun l η x ↦ (Q η x).coeff l) h_coeff y hy_rel hM_eq

end LimitProperties

omit [PadicIso ℓ] in
/-- The tensors `Y N ∈ Amax ⊗ T`, read through `u` at the vector `v` and combined with the
coefficients of `Q`. When the `Y N` represent the powers of a Frobenius `β`, the image under
`periodTensorMap` is a multiple of `Q(β) (1 ⊗ v)` (`periodTensorMap_sum_lTensor_eq`). -/
private noncomputable abbrev coeffTensorSum {T : Type} [Ring T] [Algebra ℤ_[ℓ] T]
    {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ)
    (u : T →ₐ[ℤ_[ℓ]] Matrix κ κ (PadicAlgCl ℓ))
    (Y : ℕ → Amax ⊗[ℤ_[ℓ]] T) (Q : (PadicAlgCl ℓ)[X]) (v : κ → PadicAlgCl ℓ) :
    Amax ⊗[ℤ_[ℓ]] (κ → PadicAlgCl ℓ) :=
  ∑ N ∈ range n, lTensor Amax (Q.coeff N • applyVec u.toLinearMap v) (Y N)

omit [PadicIso ℓ] in
/-- The `Q`-weighted group-ring sum obtained by reading each `Y N ∈ Amax ⊗[ℤ_[ℓ]] T` through a
linear form `f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]`, lifting along a surjection `q`, and evaluating under
`groupRingHom σ`. -/
private noncomputable abbrev coeffGroupRingSum {T : Type} [Ring T] [Algebra ℤ_[ℓ] T]
    {σ : PadicRep Gal(Ω/E) ℓ} (n : ℕ) {q : ℤ_[ℓ][Gal(Ω/E)] →ₐ[ℤ_[ℓ]] T} (hq : (⇑q).Surjective)
    (Y : ℕ → Amax ⊗[ℤ_[ℓ]] T) (Q : (PadicAlgCl ℓ)[X]) (f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) :
    Matrix σ.Index σ.Index (PadicAlgCl ℓ) :=
  ∑ N ∈ range n, Q.coeff N • groupRingHom σ (surjInv hq (lift (lsmul ℤ_[ℓ] T ∘ₗ f) (Y N)))

omit [PadicIso ℓ] in
/-- Untwisting the powers of a Weil element. Let the twist of `σ` by `χ ^ (-d)` be crystalline with
jumps in `[0, 2 d]`, `σ` crystalline at `A`, `(s, k)` a Weil pair, and `Y N ∈ Amax ⊗ T` represent
(`hY`) the linear Frobenius of `s ^ N` (degree `N k`) of the twist on `ℓ ^ (k d (n - N)) δ ⊗ 1`. For
`deg Q < n`, `periodTensorMap` sends `coeffTensorSum n u Y Q v` to
`(δ • (ℓ ^ (k d)) ^ n) • Q(β) (1 ⊗ v)`, `β = linearFrob (decompRep σ.rep A) ⟨s, hs⟩ k`. -/
private lemma periodTensorMap_sum_lTensor_eq [L : PadicPlaceEmbedding E A ℓ] {s : Gal(Ω/E)}
    (hs : s ∈ decompGroup Gal(Ω/E) A) {k d n : ℕ} (hw : IsWeilPair (L.toGp ⟨s, hs⟩) k)
    {σ : PadicRep Gal(Ω/E) ℓ}
    (h_twist : IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) σ))
    (h_crys : IsCrystalline (decompRep σ.rep A)) {T : Type} [Ring T] [Algebra ℤ_[ℓ] T]
    (u : T →ₐ[ℤ_[ℓ]] Matrix σ.Index σ.Index (PadicAlgCl ℓ)) (δ : Amax)
    (Y : ℕ → Amax ⊗[ℤ_[ℓ]] T) (v : σ.Index → PadicAlgCl ℓ)
    (hY : ∀ N : ℕ, periodTensorMap Amax Bmax (applyVec u.toLinearMap v) (Y N) =
      linearFrob (viaGroupRing (tateTwistHom A d) σ) (⟨s, hs⟩ ^ N) (N * k)
        (periodTensorMap Amax Bmax (applyVec u.toLinearMap v)
          ((ℓ ^ (k * d)) ^ (n - N) • δ ⊗ₜ[ℤ_[ℓ]] 1)))
    {Q : (PadicAlgCl ℓ)[X]} (hQ : Q.natDegree < n) :
    periodTensorMap Amax Bmax id (coeffTensorSum n u Y Q v) =
      (δ • (ℓ ^ (k * d) : Bmax) ^ n) • Q.eval₂ (coeffEnd (PadicAlgCl ℓ) (σ.Index → PadicAlgCl ℓ))
        (linearFrob (decompRep σ.rep A) ⟨s, hs⟩ k) (1 ⊗ₜ v) := by
  -- Untwisting gives a factor ℓ ^ (k d N), which completes the exponent n - N to n.
  have h_pow (N : ℕ) : linearFrob (viaGroupRing (tateTwistHom A d) σ) (⟨s, hs⟩ ^ N) (N * k) =
      ((ℓ ^ (k * d) : Bmax) • linearFrob (decompRep σ.rep A) ⟨s, hs⟩ k) ^ N := by
    rw [linearFrob_pow h_twist.left.isPotentiallyCrystalline hw,
      linearFrob_twist_cyclotomicGp h_crys.isPotentiallyCrystalline hw d viaGroupRing_tateTwistHom]
  choose G hG using fun N ↦ (Y N).exists_finset
  -- apply `Q.coeff N` to `hY N`, untwist by `h_pow`, and sum over `N < n`
  have h_term (N : ℕ) := congrArg
    (coeffEnd (PadicAlgCl ℓ) (σ.Index → PadicAlgCl ℓ) (Q.coeff N)) (hY N)
  simp only [h_pow, map_nsmul] at h_term
  have h_sum := Finset.sum_congr (rfl : range n = range n) fun N _ ↦ h_term N
  -- `pow_add` with `mem_range_le` (`N ≤ n`) merges `ℓ ^ (k d N)` and `ℓ ^ (k d (n - N))`
  simpa +contextual [eval₂_eq_sum_range' _ hQ, smul_sum, periodTensorMap, hG, smul_comm _ δ,
    tmul_eq_smul_one_tmul δ, ← Nat.cast_smul_eq_nsmul Bmax, smul_smul, ← pow_add,
    mem_range_le, _root_.smul_pow] using h_sum

omit [PadicIso ℓ] in
/-- A `ℤ_[ℓ]`-linear form `f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]` reads `coeffTensorSum n u Y Q' v` as the
matching group-ring combination `coeffGroupRingSum n hq Y Q' f` acting on `v`. -/
private lemma lift_lsmul_sum_lTensor {T : Type} [Ring T] [Algebra ℤ_[ℓ] T] {n : ℕ}
    {σ : PadicRep Gal(Ω/E) ℓ} {q : ℤ_[ℓ][Gal(Ω/E)] →ₐ[ℤ_[ℓ]] T} (hq : (⇑q).Surjective)
    {u : T →ₐ[ℤ_[ℓ]] Matrix σ.Index σ.Index (PadicAlgCl ℓ)}
    (hu : ∀ z : ℤ_[ℓ][Gal(Ω/E)], u (q z) = groupRingHom σ z)
    (Y : ℕ → Amax ⊗[ℤ_[ℓ]] T) (Q' : (PadicAlgCl ℓ)[X]) (v : σ.Index → PadicAlgCl ℓ)
    (f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) :
    lift (lsmul ℤ_[ℓ] (σ.Index → PadicAlgCl ℓ) ∘ₗ f) (coeffTensorSum n u Y Q' v) =
      coeffGroupRingSum (σ := σ) n hq Y Q' f *ᵥ v := by
  choose G hG using fun N ↦ (Y N).exists_finset
  simp only [coeffTensorSum, coeffGroupRingSum, ← hu, surjInv_eq hq]
  simp [hG, sum_mulVec, smul_mulVec, smul_sum, smul_comm (Q'.coeff _)]

/-- Passing period-tensor polynomial relations to the trace limit. Suppose `h` is a trace limit
whose traces weighted by the coefficients of `Q η i` converge uniformly to those weighted by `P`
(`h_coeff`). Suppose each `q θ : ℤ_[ℓ][Gal(Ω/E)] →ₐ[ℤ_[ℓ]] T θ` is surjective, `groupRingHom ⟨r⟩`
and `groupRingHom (ρ θ x)` factor through `q θ` via `u₀ θ` and `u₁ θ x`, and
`Y θ N ∈ Amax ⊗[ℤ_[ℓ]] T θ` satisfy two hypotheses under `periodTensorMap Amax Bmax id`: for `r`,
the `P`-weighted tensor sum at `θ` has the same image as at `t₀` (`hM₀`), and for each `ρ θ x`,
the `Q θ x`-weighted tensor sum maps to `0` (`hM₁`). Then for every linear form
`f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]`, `coeffGroupRingSum (σ := ⟨r⟩) n (hq t₀) (Y t₀) P f = 0`. -/
private lemma sum_coeff_smul_groupRingHom_eq_zero (h : IsTraceLimit r A F a ρ) {n : ℕ}
    {P : (PadicAlgCl ℓ)[X]} {Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]}
    (h_coeff : h.CoeffTraceLimit P Q)
    {T : I → Type} [∀ θ, Ring (T θ)] [∀ θ, Algebra ℤ_[ℓ] (T θ)]
    {q : ∀ θ, ℤ_[ℓ][Gal(Ω/E)] →ₐ[ℤ_[ℓ]] T θ} (hq : ∀ θ, (⇑(q θ)).Surjective)
    {u₀ : ∀ θ, T θ →ₐ[ℤ_[ℓ]] Matrix m m (PadicAlgCl ℓ)}
    {u₁ : ∀ θ (x : ι θ), T θ →ₐ[ℤ_[ℓ]] Matrix (ρ θ x).Index (ρ θ x).Index (PadicAlgCl ℓ)}
    (hu₀ : ∀ θ z, u₀ θ (q θ z) = groupRingHom ⟨r⟩ z)
    (hu₁ : ∀ θ x z, u₁ θ x (q θ z) = groupRingHom (ρ θ x) z)
    (Y : ∀ θ, ℕ → Amax ⊗[ℤ_[ℓ]] T θ) (t₀ : I)
    (hM₀ : ∀ (θ : I) (v : m → PadicAlgCl ℓ),
      periodTensorMap Amax Bmax id (coeffTensorSum n (u₀ θ) (Y θ) P v) =
        periodTensorMap Amax Bmax id (coeffTensorSum n (u₀ t₀) (Y t₀) P v))
    (hM₁ : ∀ (θ : I) (x : ι θ) (v : (ρ θ x).Index → PadicAlgCl ℓ),
      periodTensorMap Amax Bmax id (coeffTensorSum n (u₁ θ x) (Y θ) (Q θ x) v) = 0)
    (f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) :
    coeffGroupRingSum (σ := ⟨r⟩) n (hq t₀) (Y t₀) P f = 0 := by
  let relElt (θ : I) (N : ℕ) : ℤ_[ℓ][Gal(Ω/E)] :=
    surjInv (hq θ) (lift (lsmul ℤ_[ℓ] (T θ) ∘ₗ f) (Y θ N))
  refine h.eq_zero_of_relation (n := n) h_coeff relElt
    (fun θ x ↦ ext_iff_mulVec.mpr fun v ↦ ?_) fun θ ↦ ext_iff_mulVec.mpr fun v ↦ ?_
  · -- The `Q θ x`-weighted tensor sum vanishes in `Bmax`, hence in `Amax`.
    have hMx : coeffTensorSum n (u₁ θ x) (Y θ) (Q θ x) v = 0 :=
      periodTensorMap_injective ((hM₁ θ x v).trans (map_zero _).symm)
    have h_read_x := lift_lsmul_sum_lTensor (n := n) (hq θ) (hu₁ θ x) (Y θ) (Q θ x) v f
    simpa only [hMx, map_zero, zero_mulVec] using h_read_x.symm
  · -- For `r` the weighted sum does not depend on `θ`.
    have h_indep :
        coeffTensorSum n (u₀ θ) (Y θ) P v = coeffTensorSum n (u₀ t₀) (Y t₀) P v :=
      periodTensorMap_injective (hM₀ θ v)
    dsimp only [relElt]
    rw [← lift_lsmul_sum_lTensor (σ := ⟨r⟩) (n := n) (hq θ) (hu₀ θ) (Y θ) P v f,
      ← lift_lsmul_sum_lTensor (σ := ⟨r⟩) (n := n) (hq t₀) (hu₀ t₀) (Y t₀) P v f, h_indep]

omit [PadicIso ℓ] in
/-- Uniform-denominator Frobenius representatives for a family of representations `τ θ o`. If each
`τ θ o` is continuous and crystalline at `A`, its twist by `χ ^ (-d)` (`tateTwistHom A d`) is
crystalline with jumps in `[0, 2 d]`, and `(s, k)` is a Weil pair, then there exist a uniform
denominator `δ : Amax` with `IsUnit (algebraMap Amax Bmax δ)`, finite group-ring quotients
`q θ : ℤ_[ℓ][Gal(Ω/E)] →ₐ[ℤ_[ℓ]] T θ` (surjective) with factoring maps `u θ o` satisfying
`u θ o (q θ z) = groupRingHom (τ θ o) z`, and tensors `frobPow θ N ∈ Amax ⊗[ℤ_[ℓ]] T θ`. For every
`θ`, `o`, polynomial `Q'` with `Q'.natDegree < n`, and vector `v`, `periodTensorMap Amax Bmax id`
sends `coeffTensorSum n (u θ o) (frobPow θ) Q' v` to `(δ • (ℓ ^ (k * d)) ^ n) • Q'(β) (1 ⊗ₜ v)`,
where `β = linearFrob (decompRep (τ θ o).rep A) ⟨s, hs⟩ k`. -/
private lemma exists_frobPow_periodTensorMap_eq [L : PadicPlaceEmbedding E A ℓ] {s : Gal(Ω/E)}
    (hs : s ∈ decompGroup Gal(Ω/E) A) {k d n : ℕ} (hw : IsWeilPair (L.toGp ⟨s, hs⟩) k)
    {κ : I → Type} [∀ θ, Finite (κ θ)] (τ : (θ : I) → κ θ → PadicRep Gal(Ω/E) ℓ)
    (h_in : ∀ θ o, IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) (τ θ o)))
    (h_crys : ∀ θ o, IsCrystalline (decompRep (τ θ o).rep A))
    (h_cont : ∀ θ o, Continuous (τ θ o).rep) :
    ∃ (δ : Amax) (T : I → AlgCat ℤ_[ℓ])
      (q : ∀ θ, ℤ_[ℓ][Gal(Ω/E)] →ₐ[ℤ_[ℓ]] T θ)
      (u : ∀ θ o, T θ →ₐ[ℤ_[ℓ]] Matrix (τ θ o).Index (τ θ o).Index (PadicAlgCl ℓ))
      (frobPow : ∀ θ, ℕ → Amax ⊗[ℤ_[ℓ]] T θ),
      IsUnit (algebraMap Amax Bmax δ) ∧
      (∀ θ, (⇑(q θ)).Surjective) ∧
      (∀ θ o z, u θ o (q θ z) = groupRingHom (τ θ o) z) ∧
      ∀ (θ : I) (o : κ θ) {Q' : (PadicAlgCl ℓ)[X]}, Q'.natDegree < n →
        ∀ v : (τ θ o).Index → PadicAlgCl ℓ,
          periodTensorMap Amax Bmax id (coeffTensorSum n (u θ o) (frobPow θ) Q' v) =
          (δ • (ℓ ^ (k * d) : Bmax) ^ n) •
            Q'.eval₂ (coeffEnd (PadicAlgCl ℓ) ((τ θ o).Index → PadicAlgCl ℓ))
              (linearFrob (decompRep (τ θ o).rep A) ⟨s, hs⟩ k) (1 ⊗ₜ v) := by
  let Δ : Subgroup Gal(Ω/E) := decompGroup Gal(Ω/E) A
  -- The lattice `T θ` is the image of the group ring in the representations `τ θ o`.
  choose T q u hT using fun η ↦ exists_finite_groupRing_quotient Δ (τ := τ η) (h_cont η)
  have hT_free (η : I) : Free ℤ_[ℓ] (T η) := (hT η).free
  have hT_finite (η : I) : Module.Finite ℤ_[ℓ] (T η) := (hT η).finite
  have hu (η : I) (o : κ η) (z : ℤ_[ℓ][Gal(Ω/E)]) :
      u η o (q η z) = groupRingHom (τ η o) z :=
    (hT η).factors o z
  -- `δ : Amax` is a unit in `Bmax`, and `δ ⊗ t` lies in the span of the invariants for every
  -- crystalline lattice with jumps in `[0, 2 d]`.
  obtain ⟨δ, hδ, h_unif⟩ := Lift.uniform_period_bound Δ (2 * d)
  have h_span (θ : I) (N : ℕ) : (ℓ ^ (k * d)) ^ (n - N) • δ ⊗ₜ[ℤ_[ℓ]] (1 : T θ) ∈
      span Amax (fixedPeriods
        (actionRep ℤ_[ℓ] (T θ) ((q θ).toMonoidHom.comp (tateTwistHom A d))) Amax ⊤) :=
    nsmul_mem ((h_unif (finBasis ℤ_[ℓ] (T θ)) ((hT θ).isCrystallineUpTo (h_in θ))).left 1) _
  -- `frobPow θ N` represents `linearFrob` of `s ^ N` on the element of `h_span`.
  choose frobPow h_frobPow using fun θ N ↦ exists_periodTensorMap_eq_linearFrob
    (fun o ↦ (h_in θ o).left.isPotentiallyCrystalline) (u := fun o ↦ (u θ o).toLinearMap)
    (by simp [hu]) (hw.pow N) (h_span θ N)
  refine ⟨δ, T, q, u, frobPow, hδ, fun θ ↦ (hT θ).surjective, hu, fun θ o Q' hQ' v ↦ ?_⟩
  exact periodTensorMap_sum_lTensor_eq hs hw (h_in θ o) (h_crys θ o) (u θ o) δ (frobPow θ) v
    (fun N ↦ h_frobPow θ N o v) hQ'

omit [PadicIso ℓ] in
/-- Vanishing of a scaled period tensor from linear-form vanishing. Suppose
`q : ℤ_[ℓ][Gal(Ω/E)] →ₐ[ℤ_[ℓ]] T` is surjective, `u` satisfies `u (q z) = groupRingHom σ z`,
`δ : Amax` satisfies `IsUnit (algebraMap Amax Bmax δ)`, and `periodTensorMap Amax Bmax id` sends
`coeffTensorSum n u Y P v` to `(δ • (ℓ ^ e) ^ n) • w`. If `coeffGroupRingSum n hq Y P f = 0` holds
for every `ℤ_[ℓ]`-linear form `f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]`, then `w = 0`. -/
private lemma eq_zero_of_forall_lsmul_eq_zero {e n : ℕ} {σ : PadicRep Gal(Ω/E) ℓ}
    {T : Type} [Ring T] [Algebra ℤ_[ℓ] T] {q : ℤ_[ℓ][Gal(Ω/E)] →ₐ[ℤ_[ℓ]] T}
    (hq : (⇑q).Surjective) {u : T →ₐ[ℤ_[ℓ]] Matrix σ.Index σ.Index (PadicAlgCl ℓ)}
    (hu : ∀ z : ℤ_[ℓ][Gal(Ω/E)], u (q z) = groupRingHom σ z)
    {δ : Amax} (hδ : IsUnit (algebraMap Amax Bmax δ)) (Y : ℕ → Amax ⊗[ℤ_[ℓ]] T)
    {P : (PadicAlgCl ℓ)[X]} {v : σ.Index → PadicAlgCl ℓ}
    {w : Bmax ⊗[ℤ_[ℓ]] (σ.Index → PadicAlgCl ℓ)}
    (hM : periodTensorMap Amax Bmax id (coeffTensorSum n u Y P v) = (δ • (ℓ ^ e : Bmax) ^ n) • w)
    (h_zero : ∀ f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ], coeffGroupRingSum (σ := σ) n hq Y P f = 0) :
    w = 0 := by
  -- `c` is an `ℓ`-adic basis of `Amax`.
  obtain ⟨c⟩ := nonempty_adicBasis_span_natCast ℓ
  -- The coordinates of `Amax` separate points, so the weighted tensor sum vanishes; `δ` and `ℓ`
  -- cancel.
  have hMr : coeffTensorSum n u Y P v = 0 := by
    refine tensor_eq_zero_of_separating c.eq_zero_of_coord _ fun i ↦ ?_
    exact (lift_lsmul_sum_lTensor hq hu Y P v _).trans
      ((congrArg (· *ᵥ v) (h_zero _)).trans (zero_mulVec v))
  have h_scaled : (δ • (ℓ ^ e : Bmax) ^ n) • w = 0 :=
    hM.symm.trans ((congrArg (periodTensorMap Amax Bmax id) hMr).trans (map_zero _))
  simpa [hδ.ne_zero, Algebra.smul_def δ, (NeZero.of_faithfulSMul ℚ_[ℓ] _ ℓ).out,
    -map_eq_zero, -isUnit_map_iff] using h_scaled

/-- The case of `polyKillsAt` at a place `A` above `ℓ`, given by an embedding `L` of Ω in ℚ̄_ℓ.
Assume the trace of `r` is the uniform limit along `F` of ∑ᵢ `a η i`·tr `ρ η i` (`h`). Let `Q η i`
kill `s` on `ρ η i`, let all degrees be below `n`, and let the traces also converge when weighted by
each coefficient of `Q η i` and of `P` (`h_coeff`). If `(s, k)` is a Weil pair through `L` (`s⁻¹` is
a Frobenius for `ℓ ^ k`), then the restriction of `r` to the decomposition group is potentially
crystalline and `P` kills its linearized Frobenius in degree `k` (`IsKilledBy`). -/
theorem isKilledBy (h : IsTraceLimit r A F a ρ) [L : PadicPlaceEmbedding E A ℓ] {s : Gal(Ω/E)}
    (hs : s ∈ decompGroup Gal(Ω/E) A) {k n : ℕ} {P : (PadicAlgCl ℓ)[X]}
    {Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]} (hP : P.natDegree < n)
    (hQ : ∀ (η : I) (i : ι η), (Q η i).natDegree < n)
    (h_kill : ∀ (η : I) (i : ι η), PolyKillsAt (ρ η i).rep A s (Q η i))
    (h_coeff : h.CoeffTraceLimit P Q) (hw : IsWeilPair (L.toGp ⟨s, hs⟩) k) :
    IsKilledBy (decompRep r A) ⟨s, hs⟩ k P := by
  -- The powers of the Weil element have bounded denominators on the twisted lattices `T θ`, and
  -- linear forms on `Amax` turn relations between them into group ring relations.
  obtain ⟨t₀⟩ : Nonempty I := F.nonempty_of_neBot
  let X (η : I) : Option (ι η) → PadicRep Gal(Ω/E) ℓ := Option.elim' ⟨r⟩ (ρ η)
  obtain ⟨d, h_limit, h_approx⟩ := h.exists_isCrystallineUpTo_tateTwistHom
  have h_in (θ : I) (o : Option (ι θ)) :
      IsCrystallineUpTo (2 * d) (viaGroupRing (tateTwistHom A d) (X θ o)) :=
    o.rec h_limit (h_approx θ)
  have h_crys (θ : I) (o : Option (ι θ)) : IsCrystalline (decompRep (X θ o).rep A) :=
    o.rec h.isCrystalline fun x ↦ (h.isGoodAt_approx θ x).right
  have h_cont (η : I) (o : Option (ι η)) : Continuous (X η o).rep :=
    o.rec h.continuous_limit (h.continuous_approx η)
  obtain ⟨δ, T, q, u, frobPow, hδ, hq, hu, hM⟩ :=
    exists_frobPow_periodTensorMap_eq hs hw (n := n) X h_in h_crys h_cont
  -- On each `ρ θ x`, `Q θ x` kills `s`, so the `Q θ x`-weighted tensor sum maps to `0`.
  have h_Q_zero (θ : I) (x : ι θ) (v : (ρ θ x).Index → PadicAlgCl ℓ) :
      periodTensorMap Amax Bmax id
        (coeffTensorSum n (u θ (some x)) (frobPow θ) (Q θ x) v) = 0 :=
    (hM θ (some x) (hQ θ x) v).trans <|
      (congrArg (fun φ ↦ (δ • (ℓ ^ (k * d) : Bmax) ^ n) • φ (1 ⊗ₜ[ℤ_[ℓ]] v))
        ((h_kill θ x).right hw).2).trans (by rw [LinearMap.zero_apply, smul_zero]; rfl)
  have h_zero (f : Amax →ₗ[ℤ_[ℓ]] ℤ_[ℓ]) :=
    sum_coeff_smul_groupRingHom_eq_zero h h_coeff hq
      (fun θ z ↦ hu θ none z) (fun θ x z ↦ hu θ (some x) z) frobPow t₀
      (fun θ v ↦ (hM θ none hP v).trans (hM t₀ none hP v).symm) h_Q_zero f
  refine ⟨h.isCrystalline.isPotentiallyCrystalline, (isBaseChange ..).algHom_ext _ _ fun v ↦ ?_⟩
  exact eq_zero_of_forall_lsmul_eq_zero (hq t₀) (hu t₀ none) hδ (frobPow t₀)
    (hM t₀ none hP v) h_zero

/-- If `Q η i` kills `s` on `ρ η i`, all degrees are below `n`, and the traces also converge when
weighted by each coefficient of `Q η i` and of `P`, then `P` kills `s` on `r`. -/
theorem polyKillsAt (h : IsTraceLimit r A F a ρ) {s : Gal(Ω/E)} {n : ℕ} {P : (PadicAlgCl ℓ)[X]}
    {Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]} (hP : P.natDegree < n)
    (hQ : ∀ (η : I) (i : ι η), (Q η i).natDegree < n)
    (h_kill : ∀ (η : I) (i : ι η), PolyKillsAt (ρ η i).rep A s (Q η i))
    (h_coeff : h.CoeffTraceLimit P Q) :
    PolyKillsAt r A s P := by
  refine ⟨fun hA ↦ ?_, @fun chart hs k hw ↦ h.isKilledBy hs hP hQ h_kill h_coeff hw⟩
  -- Off ℓ, the relations `Q θ x (s) = 0` in the `ρ θ x` pass to `P (s) = 0` in `r`.
  exact h.eq_zero_of_relation (n := n) h_coeff (fun _ l ↦ .single s 1 ^ l)
    (by simp [← aeval_eq_sum_range', (h_kill _ _).left hA, hQ]) (by simp [aeval_eq_sum_range' hP])

/-- A polynomial that kills `s` on every approximating representation also kills it on the trace
limit. -/
theorem polyKillsAt_of_forall (h : IsTraceLimit r A F a ρ) {s : Gal(Ω/E)} {P : (PadicAlgCl ℓ)[X]}
    (h_kill : ∀ (η : I) (i : ι η), PolyKillsAt (ρ η i).rep A s P) : PolyKillsAt r A s P := by
  refine h.polyKillsAt (n := P.natDegree + 1) (Q := fun _ _ ↦ P) (Nat.lt_add_one _)
    (fun _ _ ↦ Nat.lt_add_one _) h_kill fun l ↦ ?_
  simpa only [Function.comp_def, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm] using
    (uniformContinuous_const_smul (P.coeff l)).comp_tendstoUniformly h.tendstoUniformly_trace

end IsTraceLimit

/-- Limits of traces keep the local clauses: unramified or crystalline, the jumps, and the
polynomials that kill a Weil element (`IsTraceLimit.isGoodAt`, `.jumpsRelAt`, `.polyKillsAt`). -/
lemma local_clauses_of_trace_limit [PadicIso ℓ] {r : GalRep ℓ E m} {A : ClosurePlace}
    {F : Filter I} [NeBot F] {a : (η : I) → ι η → PadicAlgCl ℓ}
    {ρ : (η : I) → ι η → PadicRep Gal(Ω/E) ℓ}
    (h : IsTraceLimit r A F a ρ) {R R' : ℕ → ℕ → Prop} {J : (E →+* ℂ) → Multiset ℤ}
    {J' : (η : I) → ι η → (E →+* ℂ) → Multiset ℤ}
    (h_jump : ∀ (η : I) (i : ι η), JumpsRelAt (ρ η i).rep A R' (J' η i))
    (h_rel : ∀ (τ : E →+* ℂ) (u : ℤ) (x : (η : I) → ι η → ℕ) (n : ℕ),
      (∀ (η : I) (i : ι η), R' ((J' η i τ).count u) (x η i)) →
      Tendsto (fun η : I ↦ ∑ i : ι η, a η i * x η i) F (nhds n) →
      R ((J τ).count u) n) :
    IsGoodAt r A ∧
    JumpsRelAt r A R J ∧
    ∀ ⦃s : Gal(Ω/E)⦄ ⦃n : ℕ⦄ ⦃P : (PadicAlgCl ℓ)[X]⦄ ⦃Q : (η : I) → ι η → (PadicAlgCl ℓ)[X]⦄,
      P.natDegree < n →
      (∀ (η : I) (i : ι η), (Q η i).natDegree < n ∧ PolyKillsAt (ρ η i).rep A s (Q η i)) →
      h.CoeffTraceLimit P Q →
      PolyKillsAt r A s P :=
  ⟨h.isGoodAt, h.jumpsRelAt h_jump h_rel, fun _ _ _ _ hP hQ h_coeff ↦
    h.polyKillsAt hP (fun η i ↦ (hQ η i).left) (fun η i ↦ (hQ η i).right) h_coeff⟩

end New.GaloisRep

end LocalLimit
