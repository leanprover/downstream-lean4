module

public import Aesop.BuiltinRules
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SpanningColumns
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.BaseChange
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.DiagonalFrame
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Eigenspace
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Finite
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Subobject
import TauCeti.NumberTheory.Padics.Complex.HodgeTate.Twist
import TauCeti.RingTheory.DiscreteValuationRing.ColumnReduction
import TauCeti.RingTheory.TensorProduct.IsBaseChange
public import Lib.Adelic.Hecke.ClassSums
public import Lib.PadicHodge.TateSen
import Lib.PadicHodge.Crystalline.HodgeTateForms

/-!
# Hodge frames and Hodge–Tate jumps under operations on representations

This file works with the period ring B_dR⁺, its uniformiser `t` and its residue map θ to ℂ_p. An
invertible matrix `U` of de Rham periods with `N g · g U = U` for `g` near 1 is brought into the
form `New.Period.hodgeMatrix W k` by an algebraic change of basis, and the columns of θ(W) are then
Hodge–Tate vectors. From this the file builds Hodge–Tate frames of potentially crystalline
representations, counts their jumps, and computes the jumps under base change, restriction of
scalars, twists, duals and submodules of products.

## Main definitions and results

* `New.Period.exists_isHodgeFrame`: an invertible `U` over B_dR with `N g · g U = U` becomes
  `hodgeMatrix W k`, with `W` invertible over B_dR⁺, after an algebraic change of basis of
  determinant 1.
* `New.Period.IsPotentiallyCrystalline.exists_isHodgeTateFrame`: there is an invertible `P` over
  `ℂ_[p]` whose columns are Hodge–Tate vectors of weights `k` (`New.Period.IsHodgeTateFrame`); the
  `k i` are the jumps, and the rows of `P⁻¹` form a basis of Hodge–Tate maps
  (`New.Period.hodgeTateMaps`).
* `New.Period.IsPotentiallyCrystalline.exists_hasJumps`: the number of jumps is the rank.
* `New.Period.jump_baseChange`, `New.Period.IsPotentiallyCrystalline.sum_jump_eq_jump_overZp`:
  extension, restriction of scalars.
* `New.Period.jump_twist_of_period`, `New.Period.jump_twist_cyclotomicGp`,
  `New.Period.hasJumps_of_cyclotomicGp_zpow`: twists shift jumps.
* `New.Period.exists_jump_of_jointly_injective`: a jump of a submodule of ∏ S_i is a jump of some
  S_i.

Notions from other files:
* `New.Period.BdRPlus`, `New.Period.BdR` (built for the prime p fixed by the instance `ThePrime p`,
  hence written without `p`): the discrete valuation ring B_dR⁺, with uniformiser `t`
  (`New.Period.tPeriod`) and residue map θ to ℂ_p (`New.Period.thetaBdR`), and its fraction field
  B_dR.
* `New.cyclotomicGp`: The p-adic cyclotomic character χ of G_p = Gal(Q̄_p over Q_p) (`New.Gp`);
  `New.Period.χ` is its composite with `toGp : Γ → G_p`, the map supplied by the class `OverGp Γ p`;
  the "open image" of `toGp` assumed in the lemmas comes with this class.
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along `toGp` of the filter of
  neighbourhoods of the identity.
* `New.Period.IsPotentiallyCrystalline`: ρ is potentially crystalline: the vectors of Bmax ⊗ T (Bmax
  the crystalline period ring B_max, a ℤ_p-algebra on which G_p acts) fixed by `toGp g ⊗ ρ g` for
  `g` near 1 span Bmax ⊗ T.
* `New.Period.hodgeTateMaps`, `New.Period.jump`: the space of γ-semilinear forms f on T with f(g
  x) = χ(g)^(−u) · g f(x) for g near 1, and its dimension, the multiplicity of the jump u.
* `New.Period.overZp`: A representation of Γ on a module T over a Z_p-algebra R, regarded as a
  Z_p-linear representation.
* `New.Period.HasJumps`: The property of a multiset J of integers that for every integer u the
  multiplicity of the jump u of T at γ equals its count in J.

## Relation to the literature

Known; see `Lib.PadicHodge.Crystalline.Regularity` for sources.
-/

@[expose] public section

noncomputable section

namespace New.Period

/-!
## The Hodge frame of a Galois-invariant matrix of de Rham periods

`New.Period.BdRPlus` is the discrete valuation ring B_dR⁺ with uniformiser `t`
(`New.Period.tPeriod`; `New.Period.tUnit` as a unit of the field B_dR) and residue map
`New.Period.thetaBdR` to ℂ_p. Galois acts on `t` by the cyclotomic character.

* `New.Period.hodgeMatrix W k`: the matrix `W · diag (t ^ k i)`.

Group elements are `toGp g` with `g` along a filter `F` coarser than `New.Period.nearOne Γ`.
-/

section HodgeFrame

open Matrix nonZeroDivisors BdRPlus IsDiscreteValuationRing IsScalarTower Finset RingHom Function
  Units Filter algebraMap

variable {p : ℕ} [ThePrime p] {ι : Type*} [Fintype ι] {A : Type*} [CommRing A]
  [Algebra A (PadicAlgCl p)] [Algebra A BdR] [IsScalarTower A (PadicAlgCl p) BdR]

/-- The columns of `P` are Hodge–Tate vectors of weights `k` for the semilinear map
`v ↦ N (g • v)` of `ℂ_p ^ ι`: it multiplies the column `j` by `χ(g) ^ (-k j)`, where `χ` is the
cyclotomic character. -/
def IsHodgeTateFrame (N P : Matrix ι ι ℂ_[p]) (k : ι → ℤ) (g : Gp p) : Prop :=
  ∀ j : ι, N *ᵥ (g • P.col j) = ((cyclotomicGp g ^ (-k j) : ℤ_[p]ˣ) : ℤ_[p]) • P.col j

/-- In the coordinates given by a Hodge–Tate frame `P`, the map `v ↦ N (g • v)` acts on the
coordinate `j` by `x ↦ χ(g) ^ (-k j) • g • x`. -/
lemma IsHodgeTateFrame.mulVec_twist {N P : Matrix ι ι ℂ_[p]} {k : ι → ℤ} {g : Gp p}
    (h_frame : IsHodgeTateFrame N P k g) (w : ι → ℂ_[p]) :
    P *ᵥ (fun j : ι ↦ ((cyclotomicGp g ^ (-k j) : ℤ_[p]ˣ) : ℤ_[p]) • g • w j) =
      N *ᵥ (g • (P *ᵥ w)) := by
  have htw := PadicComplex.mulVec_twist_of_col_eq (fun j ↦ by
    rw [twist_eq_algebraMap_chi, _root_.algebraMap_smul]; exact h_frame j) w
  simpa only [twist_eq_algebraMap_chi, ← Algebra.smul_def] using htw

variable [DecidableEq ι]

/-- The matrix `W · diag (t ^ k i)` over `B_dR`, where `t` is the period `tUnit`. -/
noncomputable def hodgeMatrix (W : Matrix ι ι BdRPlus) (k : ι → ℤ) : Matrix ι ι BdR :=
  W.map (↑) * diagonal fun i ↦ ((tUnit ^ k i : BdRˣ) : BdR)

/-- `Y`, `W`, `k` form a Hodge frame for the matrix `U` over `B_dR` and the family `N` along the
filter `F` on `Γ`: the algebraic, integral, fixed change of basis `Y` turns `U` into the invariant
matrix `W · diag (t ^ k i)` with `W` invertible over `B_dR⁺`. -/
structure IsHodgeFrame {Γ : Type*} [Group Γ] [OverGp Γ p] (F : Filter Γ) (N : Γ → Matrix ι ι A)
    (U : Matrix ι ι BdR) (Y : SpecialLinearGroup ι (PadicAlgCl p)) (W : Matrix ι ι BdRPlus)
    (k : ι → ℤ) : Prop where
  /-- The matrix `W` is invertible over `B_dR⁺`. -/
  isUnit : IsUnit W
  /-- The entries of `Y` are fixed by `g`, eventually along `F`. -/
  eventually_map_eq : ∀ᶠ g : Γ in F, (Y : Matrix ι ι (PadicAlgCl p)).map (toGp g) = Y
  /-- The product `U Y` is `W · diag (t ^ k i)`. -/
  mul_map_eq : U * (Y : Matrix ι ι (PadicAlgCl p)).map (↑) = hodgeMatrix W k
  /-- The matrix `W · diag (t ^ k i)` is fixed by `M ↦ N g * g • M`, eventually along `F`. -/
  eventually_mul_smul_eq :
    ∀ᶠ g : Γ in F, (N g).map (↑) * toGp g • hodgeMatrix W k = hodgeMatrix W k
  /-- The entries of `Y` are integral. -/
  norm_le_one : ∀ i l : ι, ‖Y i l‖ ≤ 1

/-- If `W · diag (t ^ k i)` is fixed by `M ↦ N * g • M`, then `θ(W)` is a Hodge–Tate frame of
weights `k` at `g` for `N`, whose entries are read in `ℂ_[p]`. -/
lemma isHodgeTateFrame_of_hodgeMatrix {W : Matrix ι ι BdRPlus} {k : ι → ℤ} {N : Matrix ι ι A}
    {g : Gp p} (h_inv : N.map (↑) * g • hodgeMatrix W k = hodgeMatrix W k) :
    IsHodgeTateFrame (N.map fun a : A ↦ ((a : PadicAlgCl p) : ℂ_[p])) (W.map thetaBdR) k g := by
  intro l
  funext i
  -- Cancel `t ^ k l` in the entry `(i, l)` of `h_inv`, using `g • t ^ k l = χ(g) ^ k l • t ^ k l`.
  have h_entry : (∑ m, (N i m : PadicAlgCl p) • g • W m l) *
      algebraMap ℤ_[p] BdRPlus ((cyclotomicGp g ^ k l : ℤ_[p]ˣ) : ℤ_[p]) = W i l := by
    apply IsFractionRing.injective BdRPlus BdR
    -- Without `-val_zpow_eq_zpow_val`, `simp` splits `↑(tUnit ^ k l)` before `smul_tUnit_zpow`.
    simpa [smul_tUnit_zpow, ← mul_assoc, ← IsScalarTower.algebraMap_apply, ← sum_mul,
      -val_zpow_eq_zpow_val, Algebra.smul_def, hodgeMatrix, diagonal, Matrix.mul_apply] using
      congrFun₂ h_inv i l
  -- Apply `θ` and move the power of `χ(g)` to the other side.
  have h_theta : cyclotomicGp g ^ k l • ∑ m, ((N i m : PadicAlgCl p) : ℂ_[p]) *
      g • thetaBdR (W m l) = thetaBdR (W i l) := by
    simp [← h_entry, Units.smul_def, mul_comm, PadicComplex.coe_eq, Algebra.cast,
      smul_sum, Algebra.smul_def, sum_mul]
  rw [_root_.zpow_neg]
  exact eq_inv_smul_iff.2 h_theta

/-- If `W · diag (t ^ k i)` is eventually invariant under `M ↦ N g * g • M` and `W` is not
invertible over `B_dR⁺`, then `θ(W)` has a nonzero Hodge–Tate-stable kernel, so it contains an
integral, eventually fixed vector `a` over `ℚ̄_p` supported on a single weight `k i` with
`a i = 1`. -/
private lemma exists_hodgeFrame_kernel_vec {Γ : Type*} [Group Γ] [OverGp Γ p] {F : Filter Γ}
    (hF : nearOne Γ ≤ F) {W : Matrix ι ι BdRPlus} {k : ι → ℤ} {N : Γ → Matrix ι ι A}
    (h_inv : ∀ᶠ g : Γ in F, (N g).map (↑) * toGp g • hodgeMatrix W k = hodgeMatrix W k)
    (hW_nu : ¬IsUnit W) :
    ∃ (i : ι) (a : ι → PadicAlgCl p),
      (fun x ↦ (a x : ℂ_[p])) ∈ LinearMap.ker (W.map thetaBdR).mulVecLin ∧
      (∀ x, a x ∈ intQpBar p) ∧
      (∀ x, k x = k i ∨ a x = 0) ∧
      a i = 1 ∧
      ∀ x, ∀ᶠ g : Γ in F, toGp g (a x) = a x := by
  -- A non-unit `W` over `B_dR⁺` reduces modulo `t` to a singular matrix `θ(W)`, so its kernel is
  -- nontrivial. Since `h_inv` makes `ker θ(W)` stable under the `-k`-twisted Galois action,
  -- `le_of_hodgeTate_stable` forces the existence of an integral fixed kernel vector on one weight.
  by_contra h_no
  apply hW_nu
  suffices h_ker : LinearMap.ker (W.map thetaBdR).mulVecLin ≤ ⊥ by
    rw [isUnit_iff_isUnit_det, BdRPlus.isUnit_iff, AlgHom.map_det, ← Matrix.det_mulVecLin]
    exact fun h0 ↦ (LinearMap.bot_lt_ker_of_det_eq_zero h0).not_ge h_ker
  refine le_of_hodgeTate_stable ((nhds_one_le_map_nearOne Γ).trans (map_mono hF)) (-k) _ ⊥
    (fun v (hv : W.map thetaBdR *ᵥ v = 0) ↦ h_inv.mono fun g hg ↦
      ((isHodgeTateFrame_of_hodgeMatrix hg).mulVec_twist v).trans <| by simp [hv])
    fun a i a_ker a_int a_supp a_one a_fix ↦ False.elim <| h_no ⟨i, a, a_ker, a_int,
      fun x ↦ (a_supp x).imp_left (neg_injective ·), a_one,
      fun x ↦ eventually_map.mp (a_fix x)⟩

/-- Let `Γ` map to `Gp p` by `j` with open image, let `F` be a filter on `Γ` with `nearOne Γ ≤ F`
(`nearOne Γ` is the pull-back along `j` of the neighbourhoods of `1`), and let `N g` be matrices
over a ring `A` that maps compatibly to ℚ̄_p and `B_dR`. An invertible matrix `U` over `B_dR` with
`N g * j(g) • U = U` for `F`-almost all `g` (with `j(g)` acting entrywise) has a Hodge frame
`IsHodgeFrame F N U Y W k`: a change of basis `Y` of determinant one over ℚ̄_p, integral and fixed
as `IsHodgeFrame` requires, turns `U` into `W · diag (t ^ k i)` with `W` invertible over `B_dR⁺` and
`k : ι → ℤ`.

A variant of the existence of bases of B_dR^+⊗T adapted to the Hodge filtration, for de Rham T. -/
lemma exists_isHodgeFrame (Γ : Type*) [Group Γ] [OverGp Γ p] {F : Filter Γ} (hF : nearOne Γ ≤ F)
    {U : Matrix ι ι BdR} {N : Γ → Matrix ι ι A} (hU : IsUnit U)
    (hU_inv : ∀ᶠ g : Γ in F, (N g).map ((↑) : A → BdR) * U.map (fun x : BdR ↦ toGp g • x) = U) :
    ∃ (Y : SpecialLinearGroup ι (PadicAlgCl p)) (W : Matrix ι ι BdRPlus) (k : ι → ℤ),
      IsHodgeFrame F N U Y W k := by
  -- Apply DVR column reduction in the submonoid `H₀` of integral, eventually fixed matrices in
  -- `SL_ι(ℚ̄_p)`; a singular `θ(W)` has an integral fixed kernel vector giving a column step.
  let H₀ : Submonoid (SpecialLinearGroup ι (PadicAlgCl p)) :=
    { carrier := {Z | Z.val ∈ (intQpBar p).matrix ∧ ∀ᶠ g : Γ in F, Z.val.map (toGp g) = Z.val}
      one_mem' := ⟨by simp, by simp⟩
      mul_mem' := fun ⟨h1, f1⟩ ⟨h2, f2⟩ ↦ ⟨mul_mem h1 h2,
        (f1.and f2).mono fun _ ⟨g1, g2⟩ ↦ by simp [Matrix.map_mul, g1, g2]⟩ }
  let H : Submonoid (SpecialLinearGroup ι BdRPlus) :=
    H₀.map (SpecialLinearGroup.map (algebraMap (PadicAlgCl p) BdRPlus))
  have h_eq {Y : SpecialLinearGroup ι (PadicAlgCl p)} {W : Matrix ι ι BdRPlus} {k : ι → ℤ} :
      (U * (Y.map (algebraMap _ BdRPlus)).val.map (algebraMap BdRPlus BdR) =
        W.map (↑) * diagonal fun j ↦ algebraMap BdRPlus BdR tPeriod ^ k j) ↔
      U * Y.val.map (↑) = hodgeMatrix W k := by
    simp [hodgeMatrix, tUnit, Matrix.map_map, ← IsScalarTower.algebraMap_apply, comp_def]
  have h_inv {Y : SpecialLinearGroup ι (PadicAlgCl p)} {W : Matrix ι ι BdRPlus} {k : ι → ℤ}
      (hY : ∀ᶠ g : Γ in F, Y.val.map (toGp g) = Y) (hUY : U * Y.val.map (↑) = hodgeMatrix W k) :
      ∀ᶠ g : Γ in F, (N g).map (↑) * toGp g • hodgeMatrix W k = hodgeMatrix W k :=
    hUY ▸ (hU_inv.and hY).mono fun g ⟨hg, hY⟩ ↦ by
      rw [show toGp g • (U * Y.val.map ((↑) : PadicAlgCl p → BdR)) = U.map (toGp g • ·) *
        (Y.val.map (toGp g)).map (↑) by simp [← ext_iff, Matrix.mul_apply, smul_sum], hY,
        ← mul_assoc, hg]
  have h_step (W : Matrix ι ι BdRPlus) (Y' : SpecialLinearGroup ι BdRPlus) (k : ι → ℤ)
      (hY' : Y' ∈ H)
      (hUY : U * Y'.val.map (algebraMap BdRPlus BdR) =
        W.map (↑) * diagonal fun j ↦ algebraMap BdRPlus BdR tPeriod ^ k j)
      (hW_nu : ¬IsUnit W) :
      ∃ (i : ι) (a : ι → BdRPlus),
        (∀ x, k x = k i ∨ a x = 0) ∧
        W.map (IsLocalRing.residue BdRPlus) *ᵥ (IsLocalRing.residue BdRPlus) ∘ a = 0 ∧
        ∃ E ∈ H, E.val = updateCol 1 i a := by
    obtain ⟨Y, ⟨_, Y_fix⟩, rfl⟩ := hY'
    obtain ⟨i, a, a_ker, a_int, a_supp, a_one, a_fix⟩ :=
      exists_hodgeFrame_kernel_vec hF (h_inv Y_fix (h_eq.1 hUY)) hW_nu
    let E₀ : SpecialLinearGroup ι (PadicAlgCl p) :=
      ⟨updateCol 1 i a, by simp [← cramer_apply, a_one]⟩
    -- `E₀ = updateCol 1 i a` inherits integrality and Galois invariance entrywise from `a`.
    have hE₀_mem : E₀ ∈ H₀ :=
      ⟨fun x l ↦ by simp [E₀, updateCol_apply, Matrix.one_apply, ite_mem, a_int],
        (eventually_all.2 a_fix).mono fun g hg ↦ by simp [E₀, map_updateCol, hg, comp_def]⟩
    -- Since `θ(W) *ᵥ a = 0`, every entry of `W *ᵥ a` lies in `ker θ = maximalIdeal B_dR⁺`.
    have hWa_res : W.map (IsLocalRing.residue BdRPlus) *ᵥ
        (IsLocalRing.residue BdRPlus) ∘ (algebraMap (PadicAlgCl p) BdRPlus ∘ a) = 0 := by
      funext m
      rw [← RingHom.map_mulVec, Pi.zero_apply, IsLocalRing.residue_eq_zero_iff,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, BdRPlus.isUnit_iff, not_not]
      exact Eq.trans (by simp [mulVec, dotProduct, PadicComplex.coe_eq])
        (congrFun (LinearMap.mem_ker.1 a_ker) m)
    refine ⟨i, algebraMap (PadicAlgCl p) BdRPlus ∘ a,
      fun x ↦ (a_supp x).imp_right (by simp [·]), hWa_res,
      E₀.map _, ⟨E₀, hE₀_mem, rfl⟩,
      by rw [SpecialLinearGroup.map_apply_coe]; simp [E₀, map_updateCol]⟩
  obtain ⟨_, W, k, ⟨Y, ⟨Y_int, Y_fix⟩, rfl⟩, hW, hUY⟩ :=
    prime_tPeriod.irreducible.exists_isUnit_mul_diagonal_zpow H hU h_step
  exact ⟨Y, W, k, hW, Y_fix, h_eq.1 hUY, h_inv Y_fix (h_eq.1 hUY), Y_int⟩

end HodgeFrame

/-!
## Hodge–Tate frames and jumps of potentially crystalline modules

For `ρ` potentially crystalline (`New.Period.IsPotentiallyCrystalline`) on a free `R`-module with
basis `e`, with `R` algebraic over `ℤ_[p]` and `toGp` of open image, the Hodge–Tate decomposition is
written in matrices.

The frame is the image under θ (`New.Period.thetaBdR`) of a basis adapted to the Hodge filtration
(`New.Period.exists_isHodgeFrame`).
-/

private lemma eventually_smul_algHom_eq {p : ℕ} [ThePrime p] {Γ R : Type*} [Group Γ] [CommRing R]
    [Algebra ℤ_[p] R] [Algebra.IsAlgebraic ℤ_[p] R] [OverGp Γ p] (γ : R →ₐ[ℤ_[p]] ℂ_[p]) (r : R) :
    ∀ᶠ g : Γ in nearOne Γ, toGp g • γ r = γ r :=
  let ⟨δ, hδ⟩ := exists_algHom_lift γ
  (eventually_nearOne_apply_eq Γ (δ r)).mono fun g hg ↦ by
    rw [hδ, UniformSpace.Completion.algEquiv_smul_coe, hg]

section HodgeTateFrame

open Filter Finset Matrix Module Submodule LinearMap

variable {p : ℕ} [ThePrime p]
  {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [Algebra.IsAlgebraic ℤ_[p] R] [OverGp Γ p] {ρ : Representation R Γ T}
  {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι R T)

/-- The rows of the inverse of an invertible Hodge–Tate frame `P` satisfy
`P⁻¹ N = diag (χ(g) ^ (-k i)) · g(P⁻¹)`. -/
lemma inv_mul_apply_of_isHodgeTateFrame {N : Matrix ι ι ℂ_[p]} {k : ι → ℤ} {g : Gp p}
    {P : GL ι ℂ_[p]} (h_frame : IsHodgeTateFrame N P k g) (i l : ι) :
    ((P⁻¹ : GL ι ℂ_[p]) * N : Matrix ι ι ℂ_[p]) i l =
      ((cyclotomicGp g ^ (-k i) : ℤ_[p]ˣ) : ℤ_[p]) • g • P⁻¹ i l := by
  -- Apply `mulVec_twist` to the column `l` of `P⁻¹` and multiply by `P⁻¹`.
  set Pinv : Matrix ι ι ℂ_[p] := ((P⁻¹ : GL ι ℂ_[p]) : Matrix ι ι ℂ_[p]) with hPinv
  have h_entry : (Pinv *ᵥ (P *ᵥ fun j : ι ↦
      ((cyclotomicGp g ^ (-k j) : ℤ_[p]ˣ) : ℤ_[p]) • g • (Pinv *ᵥ col 1 l) j)) i =
      (Pinv *ᵥ (N *ᵥ (g • (P *ᵥ (Pinv *ᵥ col 1 l))))) i := by rw [h_frame.mulVec_twist]
  -- Cancel `P⁻¹ P` on the left and `P P⁻¹` on the right.
  simp only [mulVec_mulVec, hPinv, Units.inv_mul, Units.mul_inv, one_mulVec] at h_entry
  simpa [hPinv, Matrix.one_apply, mulVec_apply_eq_sum] using h_entry.symm

/-- Let `R` be algebraic over `ℤ_[p]` and `e` a finite basis of `T`. Let `Q` be invertible over
`ℂ_[p]` with `Q · γ(ρ g) = diag (χ(g) ^ (-k i)) · g(Q)` for `g` near `1`, where `ρ g` is written
as a matrix in the basis `e`. Then the `k i` are the jumps of `ρ` at `γ`, and the `γ`-semilinear
forms whose values on `e` are the rows of `Q` form a basis, the `i`-th in
`New.Period.hodgeTateMaps` for the weight `k i`. -/
lemma hasJumps_of_rows {γ : R →ₐ[ℤ_[p]] ℂ_[p]} (Q : GL ι ℂ_[p]) (k : ι → ℤ)
    (h_rows : ∀ᶠ g : Γ in nearOne Γ, ∀ i l : ι,
      ((Q : Matrix ι ι ℂ_[p]) * ((ρ g).toMatrix e e).map γ) i l =
        ((χ g ^ (-k i) : ℤ_[p]ˣ) : ℤ_[p]) • toGp g • Q i l) :
    HasJumps ρ γ (univ.val.map k) ∧
    ∃ b : Basis ι ℂ_[p] (T →ₛₗ[(γ : R →+* ℂ_[p])] ℂ_[p]),
      (∀ i : ι, b i ∈ hodgeTateMaps ρ γ (k i)) ∧ ∀ i l : ι, b i (e l) = Q i l := by
  obtain ⟨b, hb, hval⟩ := PadicComplex.exists_basis_hodgeTateMaps_of_rows e
    (eventually_smul_algHom_eq γ) Q.isUnit
    (h_rows.mono fun g hg i l ↦ by rw [twist_eq_algebraMap_chi, ← Algebra.smul_def]; exact hg i l)
  have hb' i := (hodgeTateMaps_eq_tauceti (Γ := Γ) (ρ := ρ) (γ := γ) (k i)).symm ▸ hb i
  exact ⟨hasJumps_of_basis hb', b, hb', hval⟩

variable [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T]

namespace IsPotentiallyCrystalline

variable (h : IsPotentiallyCrystalline ρ)
include h

omit [Algebra.IsAlgebraic ℤ_[p] R] in
/-- Let `ρ` be potentially crystalline and `δ : R → ℚ̄_p` a `ℤ_[p]`-algebra map. Then the vectors
`v : ι → B_dR` with `δ(ρ g) · (toGp g • v) = v` for `g` near `1` span `B_dR ^ ι`; here `ρ g` is
written as a matrix in the basis `e`. This is the implication 'potentially crystalline ⇒
potentially de Rham', in coordinates. -/
lemma top_le_span_fixed
    (δ : R →ₐ[ℤ_[p]] PadicAlgCl p) :
    ⊤ ≤ span BdR {v : ι → BdR | ∀ᶠ g : Γ in nearOne Γ,
      (((ρ g).toMatrix e e).map δ).map (algebraMap (PadicAlgCl p) BdR) *ᵥ toGp g • v = v} := by
  -- Let `L : Bmax ⊗ T → (ι → BdR)` send `b ⊗ x` to `b` times the coordinates of `x`, read in
  -- `BdR` through `δ`. It is equivariant near `1`, so it maps the fixed vectors, which span
  -- `Bmax ⊗ T` by `h`, to fixed vectors; and its image contains the standard basis.
  let coords : T →ₗ[ℤ_[p]] ι → BdR :=
    ((IsScalarTower.toAlgHom ℤ_[p] (PadicAlgCl p) BdR).comp δ).toLinearMap.compLeft ι ∘ₗ
      e.equivFun.toLinearMap
  let L : TensorProduct ℤ_[p] Bmax T →ₗ[Bmax] ι → BdR := liftBaseChange Bmax coords
  have h_equivariant (y : TensorProduct ℤ_[p] Bmax T) : ∀ᶠ g : Γ in nearOne Γ,
      (((ρ g).toMatrix e e).map δ).map (algebraMap (PadicAlgCl p) BdR) *ᵥ toGp g • L y =
        L (tensorAction Bmax (toGp g) (ρ g) y) := by
    induction y using TensorProduct.inductionOn with
    | tmul b x =>
      -- Near `1`, `toGp g` fixes the finitely many coordinates `δ (e.repr x i)`.
      filter_upwards [eventually_all.2 fun i ↦ eventually_nearOne_apply_eq Γ (δ (e.repr x i))]
        with g hg
      -- Written out in coordinates, the two sides are sums with equal terms.
      simp [L, coords, funext_iff, tensorAction, ← toMatrix_mulVec_repr e, mulVec_eq_sum,
        Algebra.smul_def, mul_sum, hg, Algebra.cast, mul_assoc, mul_comm, mul_left_comm]
    | add y z hy hz =>
      filter_upwards [hy, hz] with g hgy hgz
      simp only [map_add, smul_add, mulVec_add, hgy, hgz]
  have h_basis (i : ι) : L (1 ⊗ₜ e i) = Pi.basisFun BdR ι i := by
    simp [L, coords, funext_iff, Finsupp.single_apply, Pi.single_apply, eq_comm]
  refine ((eq_top_iff_forall_basis_mem (Pi.basisFun BdR ι)).2 fun i ↦ ?_).ge
  have h_mem : L (1 ⊗ₜ e i) ∈ (span Bmax (fixedPeriods ρ Bmax (nearOne Γ))).map L :=
    mem_map_of_mem (h.ge mem_top)
  rw [← h_basis, ← restrictScalars_mem Bmax]
  -- It suffices that `L` maps each fixed vector `y` to a fixed vector.
  refine (L.map_span_le _ _).2 (fun y hy ↦ subset_span (R := BdR) ?_) h_mem
  have hy_fix : ∀ᶠ g : Γ in nearOne Γ, tensorAction Bmax (toGp g) (ρ g) y = y := hy
  filter_upwards [h_equivariant y, hy_fix] with g hg hfix
  rw [hg, hfix]

/-- For `toGp` with open image and `R` algebraic over ℤ_p, the Hodge–Tate frame of a potentially
crystalline `ρ` along `γ`: an invertible matrix `P` over `ℂ_[p]` and integers `k i` such that (a)
near `1` the columns of `P` are Hodge–Tate vectors of weights `k` for the matrix of `ρ g` in the
basis `e`; (b) the `k i` are the jumps of `ρ` at `γ`; (c) the semilinear maps whose values on `e`
are the rows of `P⁻¹` form a basis, the `i`-th of weight `k i`. -/
lemma exists_isHodgeTateFrame
    (γ : R →ₐ[ℤ_[p]] ℂ_[p]) :
    ∃ P : GL ι ℂ_[p], ∃ k : ι → ℤ,
      -- (a)
      (∀ᶠ g : Γ in nearOne Γ,
        IsHodgeTateFrame (((ρ g).toMatrix e e).map γ) (P : Matrix ι ι ℂ_[p]) k (toGp g)) ∧
      -- (b)
      HasJumps ρ γ (univ.val.map k) ∧
      -- (c)
      ∃ b : Basis ι ℂ_[p] (T →ₛₗ[(γ : R →+* ℂ_[p])] ℂ_[p]),
        (∀ i : ι, b i ∈ hodgeTateMaps ρ γ (k i)) ∧ ∀ i l : ι, b i (e l) = P⁻¹ i l := by
  -- Lift `γ` to `δ` with algebraic values, and take a basis `U` of invariant vectors over `BdR`.
  obtain ⟨δ, hδ⟩ := exists_algHom_lift γ
  obtain ⟨U, hU⟩ := TauCeti.exists_gl_forall_col_mem_of_span (h.top_le_span_fixed e δ)
  -- The Hodge frame `hodgeMatrix W k` is still invariant, with `W` invertible over `BdRPlus`.
  obtain ⟨Y, W, k, h_hodge⟩ :=
    exists_isHodgeFrame Γ le_rfl U.isUnit ((eventually_all.2 hU).mono fun _ ↦ ext_col)
  -- The image of `W` under `thetaBdR` is the required matrix.
  let P : GL ι ℂ_[p] := .map thetaBdR h_hodge.isUnit.unit
  have h_frame : ∀ᶠ g : Γ in nearOne Γ,
      IsHodgeTateFrame (((ρ g).toMatrix e e).map γ) (P : Matrix ι ι ℂ_[p]) k (toGp g) := by
    rw [funext hδ]
    exact h_hodge.eventually_mul_smul_eq.mono fun _ ↦ isHodgeTateFrame_of_hodgeMatrix
  exact ⟨P, k, h_frame, hasJumps_of_rows e P⁻¹ k
    (h_frame.mono fun _ ↦ inv_mul_apply_of_isHodgeTateFrame)⟩

/-- Let `toGp` have open image, R be algebraic over Z_p, and T be finite free over R and potentially
crystalline. Then at each γ: R → C_p the jumps of T, with multiplicity, form a multiset of
cardinality the rank of T.

This is the equality between the number of Hodge–Tate weights of a potentially crystalline
representation and its rank (Brinon–Conrad), for R algebraic over Z_p, with weights counted as jumps
at each embedding γ: R → C_p of the coefficients. -/
lemma exists_hasJumps [Free R T]
    [Module.Finite R T] (γ : R →ₐ[ℤ_[p]] ℂ_[p]) :
    ∃ J : Multiset ℤ, J.card = finrank R T ∧ HasJumps ρ γ J := by
  have : Nontrivial R := γ.domain_nontrivial
  -- The weights `k` of a Hodge–Tate frame in a basis of `T` are the jumps; there are `finrank R T`.
  obtain ⟨-, k, -, h_jumps, -⟩ := h.exists_isHodgeTateFrame (finBasis R T) γ
  exact ⟨univ.val.map k, by simp, h_jumps⟩

end IsPotentiallyCrystalline

end HodgeTateFrame

/-!
## Hodge–Tate jumps under operations on representations

Here Γ maps to G_p by `toGp`, with open image, and acts on an R-module T; γ : R → ℂ_p is a
ℤ_p-algebra map. `New.Period.hodgeTateMaps ρ γ u` is the Q̄_p-space of γ-semilinear forms f on T
with f(g x) = χ(g)^(−u) · g f(x) for g near 1 (`New.Period.nearOne`), and `New.Period.jump ρ γ u`,
its dimension, is the multiplicity of the jump u; so χ^c has the jump −c.

* `New.Period.jump_baseChange`, `New.Period.jump_twist_of_period`: extension of scalars, twists.
* `New.Period.exists_jump_bound`: the jumps at γ are bounded.
* `New.Period.jump_eq_of_pairing`: duals.
-/

section Jumps

open LinearEquiv Filter Module Submodule LinearMap Finset hodgeTateMaps Algebra
  RingHomClass Fintype Finite IsAlgebraic Matrix

section

variable {p : ℕ} [ThePrime p]
  {Γ R T T' R' ι κ : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [AddCommGroup T'] [OverGp Γ p]
  {ρ ρ' : Representation R Γ T} [CommRing R'] [Module R' T'] [Algebra ℤ_[p] R']
  {σ : Representation R' Γ T'} {γ' : R' →ₐ[ℤ_[p]] ℂ_[p]} {φ : R' →+* R} {u : ℤ}
  {γ : R →ₐ[ℤ_[p]] ℂ_[p]}

/-! ### Pull-back of forms, base change and twists -/

/-- For a φ-semilinear map i: T' → T equivariant near 1, the Q̄_p-linear map f ↦ f∘i between the
spaces `New.Period.hodgeTateMaps` for u, of T at γ and T' at γ' = γ∘φ. -/
def hodgeTateMaps.pull [RingHomCompTriple φ (RingHom.ofClass γ) γ'] (i : T' →ₛₗ[φ] T)
    (hi : ∀ᶠ g : Γ in nearOne Γ, ∀ x : T', i (σ g x) = ρ g (i x)) :
    hodgeTateMaps ρ γ u →ₗ[PadicAlgCl p] hodgeTateMaps σ γ' u where
  toFun f :=
    ⟨f.val ∘ₛₗ i, fun x ↦ by
      filter_upwards [hi, f.property (i x)] with g h_equiv h_weight
      exact (congrArg f.val (h_equiv x)).trans h_weight⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The local Hodge–Tate jump multiplicity agrees with `PadicComplex.hodgeTateJump`. -/
private lemma jump_eq_padicComplex :
    jump ρ γ u = PadicComplex.hodgeTateJump toGp ρ (RingHom.ofClass γ) u := by
  rw [jump, PadicComplex.hodgeTateJump_def, hodgeTateMaps_eq_tauceti]

/-- Extension of scalars. Let R' be algebraic over Z_p, and let f: T → T' be semilinear along φ:
R → R', map a basis to a basis, and be equivariant near 1. Then the jump u has the same multiplicity
for T' at γ' as for T at γ'∘φ; T need not be potentially crystalline. This is the invariance of
Hodge–Tate weights under extension of coefficients. -/
lemma jump_baseChange {φ : R →ₐ[ℤ_[p]] R'} (f : T →ₛₗ[RingHom.ofClass φ] T') (b : Basis ι R T)
    (b' : Basis ι R' T') (hb : ∀ i : ι, f (b i) = b' i)
    (hf : ∀ᶠ g : Γ in nearOne Γ, ∀ x : T, f (ρ g x) = σ g (f x)) [Algebra.IsAlgebraic ℤ_[p] R'] :
    jump σ γ' u = jump ρ (γ'.comp φ) u := by
  -- Regard `R'` and `T'` over `R` via `φ` so `f` exhibits `T'` as a base change of `T`.
  let : Algebra R R' := (RingHom.ofClass φ).toAlgebra
  let : Module R T' := Module.compHom T' (RingHom.ofClass φ)
  have : IsScalarTower R R' T' := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : RingHomCompTriple (algebraMap R R') (RingHom.ofClass γ') (RingHom.ofClass (γ'.comp φ)) :=
    ⟨(γ'.toRingHom_comp φ).symm⟩
  let h : T →ₗ[R] T' := ⟨f.toAddHom, f.map_smul'⟩
  rw [jump_eq_padicComplex, jump_eq_padicComplex]
  exact PadicComplex.hodgeTateJump_baseChange u h (b.isBaseChange_of_map_basis b' h hb)
    (eventually_smul_algHom_eq γ') fun x ↦ hf.mono fun g hg ↦ hg x

/-- If ρ'(g) = a(g)ρ(g) with scalars a(g) in R, and some nonzero y in C_p has γ(a(g))y = χ(g)^(−v)·g
y near 1, then the multiplicity of the jump u+v of ρ' at γ equals that of u for ρ. -/
lemma jump_twist_of_period (a : Γ → R) {v : ℤ} {y : ℂ_[p]} (hy : y ≠ 0)
    (h_period : ∀ᶠ g : Γ in nearOne Γ, γ (a g) * y = (χ g ^ (-v)).val • toGp g • y)
    (h_twist : ∀ (g : Γ) (x : T), ρ' g x = a g • ρ g x) :
    jump ρ' γ (u + v) = jump ρ γ u := by
  rw [jump_eq_padicComplex, jump_eq_padicComplex]
  exact PadicComplex.hodgeTateJump_twist_of_period a hy
    (h_period.mono fun g hg ↦ by simpa [twist_eq_algebraMap_chi, Algebra.smul_def] using! hg)
    (fun x ↦ .of_forall fun g ↦ h_twist g x) u

variable [Module.Finite R T]

/-! ### Bounds, duals and cyclotomic twists -/

/-- For `toGp` with open image and T finite over R, the jump u has multiplicity zero at γ exactly
when there is no non-zero form of weight u. -/
lemma jump_eq_zero_iff : jump ρ γ u = 0 ↔ ∀ f ∈ hodgeTateMaps ρ γ u, f = 0 :=
  finrank_eq_zero.trans eq_bot_iff

/-- For `toGp` with open image and T finitely generated over R, there is a natural number a such
that every jump k of T at γ (nonzero multiplicity) satisfies −a ≤ k ≤ a. -/
lemma exists_jump_bound : ∃ a : ℕ, ∀ k : ℤ, jump ρ γ k ≠ 0 → -a ≤ k ∧ k ≤ a := by
  have h_range : Set.range (toGp : Γ →* Gp p) ∈ nhds (1 : Gp p) :=
    (OverGp.isOpen_range (Γ := Γ) (p := p)).out.mem_nhds (one_mem (MonoidHom.range toGp))
  simpa only [jump_eq_padicComplex] using
    PadicComplex.exists_bound_of_hodgeTateJump_ne_zero (ρ := ρ) (γ := RingHom.ofClass γ) h_range

variable [Algebra.IsAlgebraic ℤ_[p] R] [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [Free R T]

/-- Let R be algebraic over Z_p, `toGp` have open image, and T be finite free and potentially
crystalline (`hρ`). Let b: T' → Hom_R(T,R) be bijective with b(gx,gy) = χ(g)^c b(x,y). Then the
jump u of T' at γ has the multiplicity of the jump −u−c of T. This is the rule for Hodge–Tate
weights under a perfect pairing into a cyclotomic twist. -/
lemma jump_eq_of_pairing [Module R T'] {σ : Representation R Γ T'} (hρ : IsPotentiallyCrystalline ρ)
    (b : T' ≃ₗ[R] T →ₗ[R] R) (c : ℤ)
    (h_equiv : ∀ (g : Γ) (x : T') (y : T), b (σ g x) (ρ g y) = (χ g ^ c).val • b x y) :
    jump σ γ u = jump ρ γ (-u - c) := by
  obtain ⟨P, k, h_frame, -⟩ := hρ.exists_isHodgeTateFrame (Free.chooseBasis R T) γ
  rw [jump_eq_padicComplex, jump_eq_padicComplex]
  exact PadicComplex.hodgeTateJump_eq_of_pairing (eventually_smul_algHom_eq γ)
    ((PadicComplex.isHodgeTateFrame_iff ..).mpr ⟨P.isUnit, h_frame.mono fun g hg j ↦ by
      rw [twist_eq_algebraMap_chi, algebraMap_smul]; exact hg j⟩) b
    (a := fun g ↦ (χ g ^ c).val • 1)
    (.of_forall fun g ↦ by simp [twist_eq_algebraMap_chi, Algebra.smul_def])
    (fun x y ↦ .of_forall fun g ↦ by rw [smul_one_smul, h_equiv g x y]) u

/-- For R algebraic over Z_p, `toGp` with open image and T finite free over R, if ρ(g)x = χ(g)^c x
for all g and x, then the only jump at γ is −c, with multiplicity the rank of T. -/
lemma hasJumps_of_cyclotomicGp_zpow (c : ℤ) (h : ∀ (g : Γ) (x : T), ρ g x = (χ g ^ c).val • x) :
    HasJumps ρ γ (Multiset.replicate (finrank R T) (-c)) := by
  -- The coordinate forms of a basis, the rows of the identity matrix, all have weight `-c`.
  have : Nontrivial R := γ.domain_nontrivial
  let e : Basis (Fin (finrank R T)) R T := finBasis R T
  have h_rows (g : Γ) (i l : Fin (finrank R T)) :
      ((1 : GL (Fin (finrank R T)) ℂ_[p]).val * ((ρ g).toMatrix e e).map γ) i l =
        (χ g ^ (-(-c))).val • toGp g • (1 : GL (Fin (finrank R T)) ℂ_[p]) i l := by
    simp +contextual [h, LinearMapClass.map_smul_of_tower (S := R), Matrix.one_apply,
      toMatrix_apply, apply_ite]
  obtain ⟨h_jumps, -⟩ := hasJumps_of_rows e 1 (fun _ ↦ -c) (.of_forall h_rows)
  simpa using h_jumps

omit [Module.Finite R T] [Algebra.IsAlgebraic ℤ_[p] R] [Free R T] in
/-- Let Γ be a group with an open-image map to Gal(Q̄_p/Q_p), and let ρ, ρ' be representations of Γ
on an R-module T, where R is a ℤ_p-algebra. Suppose ρ' is the twist of ρ by
the c-th power of the p-adic cyclotomic character χ pulled back to Γ, that is, ρ' g x = χ(g)^c • ρ g
x. Then for every ℤ_p-algebra map γ : R → ℂ_p, the multiplicity `jump ρ' γ (u - c)` of the
Hodge–Tate jump u − c of ρ' at γ equals the multiplicity `jump ρ γ u` of the jump u of ρ. -/
lemma jump_twist_cyclotomicGp (c : ℤ)
    (h_twist : ∀ (g : Γ) (x : T), ρ' g x = (χ g ^ c).val • ρ g x) :
    jump ρ' γ (u - c) = jump ρ γ u := by
  -- The case `y = 1`, `a g = χ(g) ^ c` of `jump_twist_of_period`: the cyclotomic character needs no
  -- period.
  rw [sub_eq_add_neg]
  exact jump_twist_of_period (fun g ↦ (χ g ^ c).val • (1 : R)) one_ne_zero
    (.of_forall fun g ↦ by simp) fun g x ↦ by rw [smul_one_smul, h_twist g x]

end

section

variable {p : ℕ} [ThePrime p]
  {Γ R T T' R' ι κ : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
  [AddCommGroup T'] [OverGp Γ p]
  {ρ ρ' : Representation R Γ T} [CommRing R'] [Module R' T'] [Algebra ℤ_[p] R']
  {σ : Representation R' Γ T'} {γ' : R' →ₐ[ℤ_[p]] ℂ_[p]} {φ : R' →+* R} {u : ℤ}
  {γ : R →ₐ[ℤ_[p]] ℂ_[p]} [Module.Finite R T]
  [Algebra.IsAlgebraic ℤ_[p] R] [Free R T] [IsDomain R] [Fintype κ]
  {S : ι → Type _} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℤ_[p] (S i)]
  [∀ i, IsScalarTower ℤ_[p] R (S i)] [∀ i, Free R (S i)] [∀ i, Module.Finite R (S i)]
  {τ : ∀ i : ι, Representation R Γ (S i)} (h_potCrys : ∀ i : ι, IsPotentiallyCrystalline (τ i))
  (e : Basis κ R' T') {δ : ι → R →ₐ[ℤ_[p]] ℂ_[p]} [∀ i, RingHomCompTriple φ (RingHom.ofClass (δ i)) γ']
  (f : ∀ i : ι, T' →ₛₗ[φ] S i)
  (h_equiv : ∀ i : ι, ∀ᶠ g : Γ in nearOne Γ, ∀ x : T', f i (σ g x) = τ i g (f i x))
  (h_indep :
    LinearIndependent ℂ_[p] fun (a : κ) (l : Σ i : ι, Fin (finrank R (S i))) ↦
      δ l.fst ((finBasis R (S l.fst)).coord l.snd (f l.fst (e a))))

/-! ### Modules that map to a family S_i -/

include h_indep h_potCrys h_equiv in
/-- Let `toGp` have open image, R be a domain algebraic over Z_p, and each S_i be finite free and
potentially crystalline over R (`h_potCrys`). Let f_i: T' → S_i be φ-semilinear and equivariant
near 1 (`h_equiv`), with δ_i∘φ = γ'. Let e be a finite basis of T'. Suppose (`h_indep`) that the
vectors (δ_i(l(f_i e_a)))_{i,l}, indexed by a, are ℂ_p-independent, where l runs over the
coordinates of S_i. Then every jump of T' at γ' is a jump of some S_i at δ_i. -/
lemma exists_jump_of_linearIndependent : jump σ γ' u ≠ 0 → ∃ i : ι, jump (τ i) (δ i) u ≠ 0 := by
  choose _ k _ _ b hb _ using fun i ↦ (h_potCrys i).exists_isHodgeTateFrame (finBasis R _) (δ i)
  have (i : ι) : Module.Finite _ (PadicComplex.hodgeTateMaps toGp (τ i) (RingHom.ofClass (δ i)) u) :=
    hodgeTateMaps_eq_tauceti (Γ := Γ) (ρ := τ i) (γ := δ i) u ▸ finite_hodgeTateMaps (ρ := τ i) u
  simp only [jump_eq_padicComplex]
  exact PadicComplex.exists_hodgeTateJump_ne_zero_of_linearIndependent (j := toGp) (σ := σ)
    (γ' := RingHom.ofClass γ') (τ := τ) (δ := fun i ↦ RingHom.ofClass (δ i)) f
    (fun i x ↦ (h_equiv i).mono fun g hg ↦ hg x)
    (fun i y ↦ hodgeTateMaps_eq_tauceti (Γ := Γ) (ρ := τ i) (γ := δ i) (k i y) ▸ hb i y)
    e (fun i ↦ finBasis R (S i)) h_indep (fun i ↦ (b i).span_eq.ge)
    ((OverGp.isOpen_range (Γ := Γ) (p := p)).out.mem_nhds (one_mem _))

include h_potCrys in
/-- Let R be a domain algebraic over Z_p, `toGp` of open image, and T finite free with jointly
injective (`h_inj`) equivariant (`hf`) R-linear maps f_i to finitely many finite free potentially
crystalline S_i (`h_potCrys`). Then every jump of T at γ is a jump of some S_i at γ.

This is a weak form, without multiplicities, of the additivity of Hodge–Tate weights in exact
sequences. -/
lemma exists_jump_of_jointly_injective [Fintype ι] (f : ∀ i : ι, T →ₗ[R] S i)
    (hf : ∀ (i : ι) (g : Γ) (x : T), f i (ρ g x) = τ i g (f i x))
    (h_inj : ∀ x : T, (∀ i : ι, f i x = 0) → x = 0) :
    jump ρ γ u ≠ 0 → ∃ i : ι, jump (τ i) γ u ≠ 0 := by
  let := γ.toAlgebra
  have : FaithfulSMul R ℂ_[p] := faithfulSMul_tower_top ℤ_[p] R ℂ_[p]
  -- The coordinates of the `f i` on a basis of `T` are independent over `R`, so over `ℂ_[p]`.
  let coords : T →ₗ[R] (Σ i : ι, Fin (finrank R (S i))) → R :=
    (Pi.basis fun i ↦ finBasis R (S i)).equivFun.toLinearMap ∘ₗ pi f
  have h_ker : ker coords = ⊥ := by simpa [coords, ker_eq_bot', funext_iff]
  exact exists_jump_of_linearIndependent h_potCrys (finBasis R T) f (fun i ↦ .of_forall (hf i))
    (linearIndependent_algebraMap_comp_iff.2 ((finBasis R T).linearIndependent.map' coords h_ker))

variable [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [Module ℤ_[p] T'] [FaithfulSMul ℤ_[p] R]
  (f : ∀ i : ι, T' →ₗ[ℤ_[p]] S i) (e : Basis κ ℤ_[p] T')

/-! ### Restriction of scalars from R to ℤ_p -/

/-- Let R ⊃ Z_p be an algebraic domain and each S_i finite free over R. Let the f_i: T' → S_i be
Z_p-linear and jointly injective, and let (e_a) be a finite Z_p-basis of T'. Then the vectors
v_a = (γ(l-th coordinate of f_i e_a))_{i,γ,l} are C_p-linearly independent, where γ runs over the
Z_p-algebra maps R → C_p. -/
lemma linearIndependent_algHom_coord (h_inj : ∀ x : T', (∀ i : ι, f i x = 0) → x = 0) :
    LinearIndependent ℂ_[p]
      fun (a : κ) (l : Σ i : ι × (R →ₐ[ℤ_[p]] ℂ_[p]), Fin (finrank R (S i.fst))) ↦
        l.fst.snd ((finBasis R (S l.fst.fst)).coord l.snd (f l.fst.fst (e a))) := by
  classical
  -- The claim: the space of linear relations `a : κ → ℂ_[p]` among the vectors is zero. It is
  -- stable under the Galois group, so by `le_of_hodgeTate_stable` it suffices to kill the fixed
  -- algebraic relations of norm at most one. These have coefficients in `ℤ_[p]`.
  rw [Fintype.linearIndependent_iff', ← le_bot_iff]
  refine le_of_hodgeTate_stable le_top 0 _ ⊥ (fun a ha g ↦ ?_) ?_
  · -- Apply `g` to the relation at the embedding `g⁻¹ ∘ γ`.
    ext ⟨⟨i, γ⟩, l⟩
    simpa [smul_sum] using congrArg (fun y : ℂ_[p] ↦ g • y)
      (congrFun ha ⟨(i, (MulSemiringAction.toAlgHom _ _ g⁻¹).comp γ), l⟩)
  intro a _ h_rel h_norm _ _ h_fix
  obtain ⟨b, rfl⟩ : ∃ b : κ → ℚ_[p], (fun k ↦ algebraMap ℚ_[p] (PadicAlgCl p) (b k)) = a := by
    choose b hb using fun k ↦ (InfiniteGalois.mem_bot_iff_fixed (a k)).2 (h_fix k)
    exact ⟨b, funext hb⟩
  let c (k : κ) : ℤ_[p] := ⟨b k, by simpa using h_norm k⟩
  -- One embedding `γ` is enough: it is injective, as `R` is an algebraic domain.
  let γ : R →ₐ[ℤ_[p]] ℂ_[p] := IsAlgClosed.lift
  algebraize [γ.toRingHom]
  have hγ : Function.Injective γ := (faithfulSMul_tower_top ℤ_[p] R _).algebraMap_injective
  have h_coord (i : ι) (l : Fin (finrank R (S i))) :
      (finBasis R (S i)).coord l (f i (∑ k, c k • e k)) = 0 :=
    -- the relation `h_rel` at the embedding `γ`
    (map_eq_zero_iff γ hγ).1 (by simpa [smul_def'] using! congrFun h_rel ⟨(i, γ), l⟩)
  have h_sum : ∑ k, c k • e k = 0 :=
    h_inj _ fun i ↦ (finBasis R (S i)).forall_coord_eq_zero_iff.1 (h_coord i)
  have hc (k : κ) : c k = 0 := linearIndependent_iff.1 e.linearIndependent c h_sum k
  simpa [c, funext_iff] using fun k ↦ congrArg Subtype.val (hc k)

/-- For Z_p-linear maps f_i: T' → S_i and a pair (i, k) in ι × κ, the map f_i regarded as semilinear
along the structure map Z_p → R; it does not depend on k. -/
def asSemilinear (i : ι × κ) : T' →ₛₗ[algebraMap ℤ_[p] R] S i.fst := ⟨f i.fst, by simp⟩

/-- Composing the structure map ℤ_p → R with γ gives the structure map ℤ_p → ℂ_p. -/
instance : RingHomCompTriple (algebraMap (ℤ_[p]) R) (RingHom.ofClass γ) (RingHom.ofClass (ofId ℤ_[p] ℂ_[p])) :=
  ⟨γ.comp_algebraMap⟩

variable [Module.Finite ℤ_[p] R]

/-- The ℤ_p-algebra maps R → ℂ_p, finitely many as R is finite over ℤ_p, form a `Fintype`. -/
instance : Fintype (R →ₐ[ℤ_[p]] ℂ_[p]) := ofFinite _

omit [Algebra.IsAlgebraic ℤ_[p] R] in
/-- A domain R that is finite free over ℤ_p has rank_{ℤ_p} R embeddings into ℂ_p over ℤ_p. -/
@[simp]
lemma card_algHom_eq_finrank : Fintype.card (R →ₐ[ℤ_[p]] ℂ_[p]) = finrank ℤ_[p] R := by
  refine le_antisymm (card_eq_nat_card.trans_le (card_algHom_le_finrank ℤ_[p] R ℂ_[p])) ?_
  -- The values of the embeddings on a basis of `R` give `finrank ℤ_[p] R` independent vectors
  -- with one coordinate for each embedding.
  simpa using (linearIndependent_algHom_coord (R := R) (![.id] : Fin 1 → R →ₗ[ℤ_[p]] R)
    (finBasis ℤ_[p] R) (by simp)).fintype_card_le_finrank

omit [Algebra.IsAlgebraic ℤ_[p] R] in
open scoped Classical in
/-- Let `toGp` have open image, R be a domain finite free over ℤ_p, and T be finite free over R and
potentially crystalline. With γ running over the ℤ_p-algebra maps R → ℂ_p: (a) the multiplicity of
the jump u of T as a ℤ_p-module is ∑_γ jump_γ(u); (b) for ζ ∈ R and w ∈ ℂ_p, a set F of ℤ_p-linear
forms f of weight u with f(ζt) = w·f(t) spans over ℂ_p a space of dimension at most the sum of
jump_γ(u) over the γ with γ(ζ) = w. Part (a) is the formula for the graded dimensions of D_dR as a
sum over the embeddings of the coefficients. -/
lemma IsPotentiallyCrystalline.sum_jump_eq_jump_overZp (h : IsPotentiallyCrystalline ρ) :
    -- (a)
    (∀ u : ℤ, ∑ γ : R →ₐ[ℤ_[p]] ℂ_[p], jump ρ γ u = jump (overZp ρ) (ofId ℤ_[p] ℂ_[p]) u) ∧
    -- (b)
    ∀ (ζ : R) (w : ℂ_[p]) (u : ℤ) (F : Set (T →ₛₗ[RingHom.ofClass (ofId ℤ_[p] ℂ_[p])] ℂ_[p])),
      (∀ f ∈ F,
        f ∈ hodgeTateMaps (overZp ρ) (ofId ℤ_[p] ℂ_[p]) u ∧
        ∀ t : T, f (ζ • t) = w * f t) →
      finrank ℂ_[p] (span ℂ_[p] F) ≤ ∑ γ : R →ₐ[ℤ_[p]] ℂ_[p] with γ ζ = w, jump ρ γ u := by
  -- Because `R` is finite (hence algebraic) over `ℤ_[p]`, every embedding `R → ℂ_[p]` lands in
  -- `ℚ̄_p` (`exists_algHom_lift`), giving a bijection `e` between `ℚ̄_p`- and `ℂ_[p]`-embeddings.
  have : Algebra.IsAlgebraic ℤ_[p] R := (Algebra.IsIntegral.of_finite ℤ_[p] R).isAlgebraic
  let e : (R →ₐ[ℤ_[p]] PadicAlgCl p) ≃ (R →ₐ[ℤ_[p]] ℂ_[p]) :=
    Equiv.ofBijective ((IsScalarTower.toAlgHom ℤ_[p] (PadicAlgCl p) ℂ_[p]).comp ·)
      ⟨fun _ _ h ↦ AlgHom.ext fun r ↦ FaithfulSMul.algebraMap_injective _ ℂ_[p] (congr($h r)),
        fun γ ↦ let ⟨δ, hδ⟩ := exists_algHom_lift γ; ⟨δ, AlgHom.ext fun r ↦ (hδ r).symm⟩⟩
  have : Fintype (R →ₐ[ℤ_[p]] PadicAlgCl p) := Fintype.ofEquiv _ e.symm
  -- The `ℚ̄_p`-algebra maps `ℚ̄_p ⊗[ℤ_[p]] R → ℚ̄_p` correspond to `R →ₐ[ℤ_[p]] ℚ̄_p`, whose count
  -- equals `finrank ℤ_[p] R = finrank ℚ̄_p (ℚ̄_p ⊗[ℤ_[p]] R)` by `card_algHom_eq_finrank`, so the
  -- base-changed algebra splits as a finite product of copies of `ℚ̄_p` (`IsFiniteSplit`).
  have : IsFiniteSplit (PadicAlgCl p) (TensorProduct ℤ_[p] (PadicAlgCl p) R) :=
    IsFiniteSplit.of_finrank_le_card_algHom <| by
      rw [Module.finrank_baseChange, ← Nat.card_congr (TensorProduct.liftEquivRight ℤ_[p] _ R _),
        Nat.card_congr e, Nat.card_eq_fintype_card, card_algHom_eq_finrank]
  have : RingHomCompTriple (algebraMap ℤ_[p] (PadicAlgCl p)) (algebraMap (PadicAlgCl p) ℂ_[p])
      (RingHom.ofClass (ofId ℤ_[p] ℂ_[p])) := ⟨(IsScalarTower.algebraMap_eq ..).symm⟩
  have h_res : overZp ρ = ρ.restrictScalars ℤ_[p] := by ext; simp [overZp]
  have (u : ℤ) (φ : R →ₐ[ℤ_[p]] PadicAlgCl p) : Module.Finite (PadicAlgCl p)
      (PadicComplex.hodgeTateMaps toGp ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp ↑φ) u) :=
    let ⟨_, _, _, _, b, _, _⟩ := h.exists_isHodgeTateFrame (finBasis R T) (e φ)
    have : Module.Finite ℂ_[p] (T →ₛₗ[RingHom.ofClass (e φ)] ℂ_[p]) := .of_basis b
    PadicComplex.finite_hodgeTateMaps (γ := RingHom.ofClass (e φ))
      ((OverGp.isOpen_range (Γ := Γ) (p := p)).out.mem_nhds (one_mem _)) u
  refine ⟨fun u ↦ ?_, fun ζ w u F hF ↦ ?_⟩
  · rw [jump_eq_padicComplex, h_res, PadicComplex.hodgeTateJump_restrictScalars (R₀ := ℤ_[p]) u]
    exact (Fintype.sum_equiv e _ _ fun φ ↦ by rw [jump_eq_padicComplex]; rfl).symm
  · refine (PadicComplex.finrank_span_le_sum_hodgeTateJump_of_apply_smul_eq (R₀ := ℤ_[p]) (ρ := ρ)
      u ζ w F fun f hf ↦ ⟨by rw [← h_res, ← hodgeTateMaps_eq_tauceti]; exact (hF f hf).1,
        (hF f hf).2⟩).trans_eq ?_
    simp_rw [Finset.sum_filter]
    exact Fintype.sum_equiv e _ _ fun φ ↦ by simp only [jump_eq_padicComplex]; rfl

end

end Jumps

end New.Period

end
