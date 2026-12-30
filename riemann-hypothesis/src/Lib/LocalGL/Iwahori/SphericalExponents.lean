module

public import Lib.Adelic.Adeles.Basic
public import Lib.LocalGL.Iwahori.ParahoricStructure
import Lib.LocalGL.Iwahori.HeckeDegrees
import Lib.LocalGL.Iwahori.QuadraticRelation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.RepresentationTheory.Iwahori.Parahoric.Descent
import TauCeti.RepresentationTheory.Iwahori.Parahoric.Swap
import TauCeti.RepresentationTheory.Smooth.UOperator.Basic

/-!
# Exponents that survive on spherical vectors, and a Hecke operator on parahoric eigenvectors

Let `F` be a field with a valuation in `ℤᵐ⁰` and compact ring of integers `𝒪`, with maximal ideal
`𝔭`, uniformiser `ϖ` and residue field of order `q`, and let `K0 = New.proIwahori` be the pro-`p`
Iwahori subgroup of `GL_N(𝒪)`. An exponent is a linear form that is an eigenform for the torus
character `New.torusChar θ = ∏ θ_i(t_i) |t_i| ^ (N - 1 - i)`. This file proves that a non-zero
exponent for `New.torusChar θ` with unramified `θ_i` and non-increasing `|θ_i(ϖ)|` is non-zero on
the vectors fixed by `GL_N(𝒪)`. The proof uses orbit sums for the parahoric subgroups
`P = New.blockParahoric (min m)`, whose columns before `m` lie in `𝔭` below the diagonal, and the
permutation matrices `New.permGL`. For `F` the completion of a number field at a finite place, it
also shows that the Hecke operator of `diag (ϖ, 1, …, 1)` keeps the `New.proIwahori`-fixed
eigenvectors, with eigenvalue depending only on the top left entry, of the stabiliser of a line,
`New.blockParahoric (min 1)`, the matrices in `GL_N(𝒪)` whose first column is in `𝔭` below the
corner.

## Main definitions and results

* `New.Patching.parahoricEigenspace`: for a level function `f` and a function `c` on the group, the
  vectors fixed by `New.proIwahori` on which each `k` in the parahoric subgroup of `f` acts by the
  scalar `c k`.
* `New.Patching.parahoricEigenspace_mem_invtSubmodule`: the Hecke operator of `diag (ϖ, 1, …, 1)`
  keeps this space when `f = min 1` and `c` is a function of the top left entry.
* `New.IsExponent.eq_zero_of_eq_zero_on_spherical`: if `l ≠ 0`, the `θ_i` are unramified and
  `|θ_i(ϖ)|` is non-increasing in `i`, then `l` is non-zero on the vectors fixed by `GL_N(𝒪)`.

Notions from other files:
* `New.blockParahoric`: For a level function b on the indices, the g in GL_N(𝒪) with g_ij in the
  maximal ideal whenever b(j) < b(i).
* `New.IsExponent`: For a character ξ of the torus, the linear form l satisfies l(ρ(t) · mean of x
  over K0) = ξ(t) l(x) for all x and all dominant t.
* `New.heckeCoset`: The Hecke operator of the double coset KgK: the sum of ρ(h) over chosen
  representatives h of the cosets hK in KgK.
* `New.compactMean`: The mean of ρ(h)x over h in a compact subgroup H, for a smooth ρ.

## Relation to the literature

Known result: exponents, U-operators and spherical vectors at pro-p Iwahori level. Here the group is
GL_n at pro-p Iwahori level with tame characters, and eigenforms of the operators U_t on fixed
vectors replace Jacquet modules. No regularity is assumed and ties between roots are allowed.
Source: Casselman, The unramified principal series of p-adic groups I, Compositio 40 (1980), Prop.
2.4, 2.5, 3.6; Haines–Kottwitz–Prasad, Iwahori–Hecke algebras (arXiv math/0309168) §1.
-/

@[expose] public section

noncomputable section

/-!
## Orbit sums for a parahoric subgroup

* `New.exists_v_entry_eq_one_of_mem_intGL`: a matrix of `GL_N(𝒪)` and its inverse have unit entries
  in matching positions of a column and a row.
* `New.sum_by_last_nonzero_coord`: the count of residue vectors by their last non-zero coordinate.
* `New.exists_compactMean_and_swap_eq_sum`: vectors whose values under an Iwahori-invariant form are
  explicit sums over the translates of `x` by the swaps `(m j)`.
-/

namespace New

open Matrix Valued Finset Equiv IsLocalRing WithZero Function

attribute [local instance low] Fintype.ofFinite

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰] {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)}
  {m : Fin N} {x : ρ} {φ : ρ →ₗ[ℂ] ℂ}

/-- For `k` in `GL_N(𝒪)` there is an index `r` such that the entries `k r m` and `k⁻¹ m r` are both
units. -/
lemma exists_v_entry_eq_one_of_mem_intGL {k : GL (Fin N) F} (hk : k ∈ intGL (Fin N) 𝒪[F])
    (m : Fin N) :
    ∃ r : Fin N, v (k⁻¹ m r) = 1 ∧ v (k r m) = 1 := by
  obtain ⟨k₀, rfl⟩ := hk
  obtain ⟨r, hr₁, hr₂⟩ := Matrix.GeneralLinearGroup.exists_isUnit_inv_apply_and_apply k₀ m
  exact ⟨r, by rw [← map_inv]; exact (Valuation.integer.isIntegers v).valuation_unit hr₁.unit,
    (Valuation.integer.isIntegers v).valuation_unit hr₂.unit⟩

open scoped Classical in
/-- Let `κ` be a finite type with a distinguished zero and cardinality `q`. Let `j(c)` be the last
nonzero coordinate of a vector `c : Fin N → κ`. The sum of `a (j(c))` over vectors nonzero on `I`
with `j(c) ≥ m` equals `∑ q^{j+1} (1 − 1/q)^{|I ∪ {j}|} a j` over the `j ≥ m` that bound `I` from
above. -/
lemma sum_by_last_nonzero_coord {κ K : Type*} [Fintype κ] [Zero κ] [Field K] [CharZero K]
    (a : Fin N → K) (I : Finset (Fin N)) :
    letI q : K := Nat.card κ
    ∑ c : Fin N → κ with ∀ s ∈ I, c s ≠ 0, ∑ j ≥ m with c j ≠ 0 ∧ ∀ r > j, c r = 0, a j =
      ∑ j : Fin N with m ≤ j ∧ I ⊆ Iic j,
        q ^ N * ((1 - q⁻¹) ^ #(insert j I) / q ^ #(Ioi j)) * a j := by
  -- Sum first over `j`. The vectors `c` with last non-zero coordinate `j` and non-zero on `I` form
  -- the box `∏ r, allowed j r` if `j` bounds `I`, and there are none otherwise.
  set q : K := ↑(Nat.card κ)
  let allowed (j r : Fin N) : Finset κ := {a | (r ∈ insert j I → a ≠ 0) ∧ (r ∈ Ioi j → a = 0)}
  refine (sum_comm' (s' := fun j ↦ Fintype.piFinset (allowed j)) (by grind)).trans
    (sum_congr rfl fun j hj ↦ ?_)
  -- a coordinate has `q - 1` values on `insert j I`, one value after `j`, and `q` values elsewhere
  have card_allowed (r : Fin N) : (#(allowed j r) : K) =
      q * ((if r ∈ insert j I then 1 - q⁻¹ else 1) / if r ∈ Ioi j then q else 1) := by
    split_ifs with h_insert h_Ioi h_Ioi
    · grind
    · simp_all [q, allowed, mul_sub, ← card_subtype, NeZero.one_le, -mem_Ioi]
    · simp_all [q, allowed, ← card_subtype, -mem_Ioi]
    · simp_all [q, allowed, -mem_Ioi]
  simp only [sum_const, nsmul_eq_mul, Fintype.card_piFinset, Nat.cast_prod,
    card_allowed, prod_mul_distrib, prod_div_distrib, prod_ite_mem_eq, prod_const, card_fin]

private lemma blockParahoric_eq_map {α : Type*} [LinearOrder α] {b : ℕ → ℕ} {τ : Fin N → α}
    (hτ : ∀ i j : Fin N, b j.val < b i.val ↔ τ i < τ j) : blockParahoric (F := F) b =
      (TauCeti.parahoricSubgroup τ 𝓂[F]).map (GeneralLinearGroup.map 𝒪[F].subtype) := by
  ext g; simp only [mem_blockParahoric, intGL, MonoidHom.mem_range, Subgroup.mem_map,
    TauCeti.mem_parahoricSubgroup, ← hτ]
  exact ⟨fun ⟨⟨k, hk⟩, h⟩ ↦ by subst hk; exact ⟨k, fun i j hi ↦ (Valuation.mem_maximalIdeal_iff
      _ _).mpr (h i j hi), rfl⟩, fun ⟨k, h, hk⟩ ↦ by subst hk; exact ⟨⟨k, rfl⟩, fun i j hi ↦
        (Valuation.mem_maximalIdeal_iff _ _).mp (h i j hi)⟩⟩

private lemma blockParahoric_min_eq_map (m : Fin N) : blockParahoric (F := F) (min (m : ℕ)) =
    (TauCeti.parahoricSubgroup (fun i : Fin N ↦ OrderDual.toDual (min i m)) 𝓂[F]).map
      (GeneralLinearGroup.map 𝒪[F].subtype) := blockParahoric_eq_map fun _ _ ↦ by
  simp only [OrderDual.toDual_lt_toDual, Fin.lt_def, Fin.val_min]; omega

private lemma blockParahoric_min_N_eq_map : blockParahoric (F := F) (min N) =
    (TauCeti.iwahori (Fin N) 𝒪[F]).map (GeneralLinearGroup.map 𝒪[F].subtype) := by
  rw [TauCeti.iwahori, ← TauCeti.parahoricSubgroup_toDual_eq_upperTriangularCongruenceSubgroup]
  exact blockParahoric_eq_map fun i j ↦ by simp [min_eq_right i.isLt.le, min_eq_right j.isLt.le]

private lemma blockParahoric_update_eq_map (m : Fin N) :
    blockParahoric (F := F) (update (min (m : ℕ)) m N) = (TauCeti.parahoricSubgroup (update
      (fun i : Fin N ↦ WithBot.some (OrderDual.toDual (min i m))) m ⊥) 𝓂[F]).map
        (GeneralLinearGroup.map 𝒪[F].subtype) := blockParahoric_eq_map fun i j ↦ by
  grind [update_apply, Fin.val_eq_val, WithBot.bot_lt_coe, WithBot.not_lt_bot, WithBot.coe_lt_coe,
    OrderDual.toDual_lt_toDual, Fin.lt_def, Fin.val_min]

private lemma mem_levelSpace_of_invariants {K : Subgroup (GL (Fin N) F)}
    {H : Subgroup (GL (Fin N) 𝒪[F])} (hK : K = H.map (GeneralLinearGroup.map 𝒪[F].subtype)) {y : ρ}
    (hy : y ∈ Representation.invariants ((ρ.ρ.comp (GeneralLinearGroup.map 𝒪[F].subtype)).comp
      H.subtype)) : y ∈ levelSpace ρ.ρ K := mem_levelSpace.mpr fun ⟨_, h⟩ ↦ by
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp (hK ▸ h); exact (hy ⟨k, hk⟩).trans (one_smul ℂ _).symm

variable [CompactSpace 𝒪[F]]

/-- Let `F` be a field valued in `ℤᵐ⁰` with compact `𝒪[F]`, `ρ` a smooth representation of
`GL_N(F)`, `φ : ρ →ₗ[ℂ] ℂ`, `m : Fin N`, `P = blockParahoric (min m)` (the `p` in `GL_N(𝒪)` with
`p i j ∈ 𝔭` whenever `j < i` and `j < m`), and `x : ρ` fixed by the `p ∈ P` with column `m` in `𝔭`
off the diagonal, and `φ` invariant under the Iwahori group `blockParahoric (min N)`. For `q` the
order of `𝓀[F]` and `a j = (q - 1) q ^ j φ (ρ (permGL (swap m j)) x)` there are `y` and `z`, `z`
fixed by the `p ∈ P` with row `m` in `𝔭` off the diagonal, with (a) `φ` of the mean of `y` over `P`
equal to `∑_{j ≥ m} a j`; (b) `φ (ρ (permGL (swap m i)) z) = a i + (1 - 1 / q) ∑_{j > i} a j` for
`i ≥ m`. -/
lemma exists_compactMean_and_swap_eq_sum [IsSmoothRep ρ.ρ]
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (hφ : ∀ k ∈ blockParahoric (min N), ∀ z : ρ, φ (ρ k z) = φ z) :
    let q : ℂ := Nat.card 𝓀[F]
    let a (j : Fin N) : ℂ :=
      q ^ N * ((1 - q⁻¹) / q ^ j.rev.val) * φ (ρ (permGL (Equiv.swap m j)) x)
    ∃ y : ρ, ∃ z ∈ levelSpace ρ.ρ (blockParahoric (update (min m) m N)),
      -- (a) the value of the mean of `y`
      φ (compactMean ρ.ρ (blockParahoric (min m)) y) = ∑ j ≥ m, a j ∧
      -- (b) the values of the swapped vectors `z`
      ∀ i ≥ m, φ (ρ (permGL (Equiv.swap m i)) z) = (1 - q⁻¹) * ∑ j > i, a j + a i := by
  let ι := GeneralLinearGroup.map (n := Fin N) 𝒪[F].subtype
  obtain ⟨y, hy, z, hz, hy_sum, hz_sum⟩ := Representation.exists_parahoric_invariant_and_swap_sum
    (ρ.ρ.comp ι) φ m x
    (fun p hp h ↦ hx (ι p) (blockParahoric_min_eq_map (F := F) m ▸ Subgroup.mem_map_of_mem _ hp)
      fun r hr ↦ (Valuation.mem_maximalIdeal_iff _ _).mp (h r hr))
    (fun k hk z ↦ hφ (ι k) (blockParahoric_min_N_eq_map (F := F) ▸ Subgroup.mem_map_of_mem _ hk) z)
  set q : ℂ := ↑(Nat.card 𝓀[F]); have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmap σ : (ρ.ρ.comp ι) (TauCeti.permutationGL σ) = ρ (permGL σ) := by
    rw [MonoidHom.comp_apply, TauCeti.map_permutationGL, ← permGL_eq_tauCeti]
  have hcoeff (j : Fin N) : (((Nat.card 𝓀[F] - 1) * Nat.card 𝓀[F] ^ #{r | r < j} : ℕ) : ℂ) =
      q ^ N * ((1 - q⁻¹) / q ^ j.rev.val) := by
    rw [filter_gt_eq_Iio, Fin.card_Iio, Fin.val_rev]; push_cast [Nat.cast_sub Nat.card_pos]
    change (q - 1) * q ^ _ = _; field_simp
    rw [mul_comm q, mul_assoc _ q, ← pow_succ', mul_assoc, ← pow_add, Nat.add_sub_cancel' j.isLt]
  refine ⟨y, z, mem_levelSpace_of_invariants (blockParahoric_update_eq_map m) hz, ?_, fun i hi ↦ ?_⟩
  · rw [compactMean_eq_self _ (mem_levelSpace_of_invariants (blockParahoric_min_eq_map m) hy),
      hy_sum, filter_le_eq_Ici]; simp only [hmap, nsmul_eq_mul, hcoeff]
  · have hi' := hz_sum i hi
    simp only [hmap, filter_lt_eq_Ioi, nsmul_eq_mul, hcoeff, Nat.cast_sub Nat.card_pos,
      Nat.cast_one] at hi'
    change q * _ = (q - 1) * _ + q * _ at hi'; apply mul_left_cancel₀ hq; rw [hi']; field_simp

end New

/-!
## A Hecke operator on eigenvectors of the stabiliser of a line

* `New.Patching.exists_clear_first_row`: one element of `New.proIwahori` clears the first row of a
  matrix in this stabiliser.
* `New.Patching.conj_diagGL_mulSingle_zero_mem_blockParahoric`: if the first row of a matrix of this
  stabiliser is cleared, its conjugate by `diag (ϖ, 1, …, 1)` lies in the stabiliser.
* `New.Patching.parahoricEigenspace_mem_invtSubmodule`: the Hecke operator of `diag (ϖ, 1, …, 1)`
  keeps the `proIwahori`-fixed vectors on which the stabiliser acts through a function of the top
  left entry.
-/

section HeckeOnLineStabiliser

open Valued WithZero Matrix Subgroup Pi

namespace New.Patching

variable {E : Type*} [Field E] [NumberField E] {w : FinPlace E} {N : ℕ} [NeZero N]
  {g : GL (Fin N) (LocField w)} (ρ : Rep ℂ (GL (Fin N) (LocField w))) [IsSmoothRep ρ.ρ]

/-- One row operation clears the first row: if `g` lies in `blockParahoric (min 1)`, some `u` in
`proIwahori` makes the first row of `u * g` vanish off the corner. -/
lemma exists_clear_first_row (hg : g ∈ blockParahoric (min 1)) :
    ∃ u ∈ proIwahori, ∀ j ≠ (0 : Fin N), (u * g :) 0 j = 0 := by
  obtain ⟨⟨g₀, rfl⟩, hg⟩ := hg
  obtain ⟨u₀, hu₀, hrow⟩ := TauCeti.exists_mem_iwahoriOne_mul_row_bot_eq_zero (R := 𝒪[LocField w])
    ((TauCeti.mem_parahoricSubgroup _ _).mpr fun i j hij ↦ (Valuation.mem_maximalIdeal_iff _ _).mpr
      (hg i j <| by
        rcases Bool.lt_iff.mp hij with ⟨hi, hj⟩; rw [of_decide_eq_true hj]
        exact lt_min (α := ℕ) zero_lt_one (Fin.pos_iff_ne_zero.mpr (of_decide_eq_false hi))))
  refine ⟨GeneralLinearGroup.map 𝒪[LocField w].subtype u₀,
    by rw [proIwahori_eq_map_iwahoriOne]; exact Subgroup.mem_map_of_mem _ hu₀, fun j hj ↦ ?_⟩
  rw [← map_mul, GeneralLinearGroup.map_apply, show (0 : Fin N) = ⊥ from rfl, hrow j hj, map_zero]

/-- The vectors fixed by the pro-p Iwahori group on which each `k` in the parahoric subgroup of the
level function `f` acts by the scalar `c k`. -/
noncomputable def parahoricEigenspace (f : ℕ → ℕ) (c : GL (Fin N) (LocField w) → ℂ) :
    Submodule ℂ ρ :=
  levelSpace ρ.ρ proIwahori ⊓
    { carrier := {z : ρ | ∀ k ∈ blockParahoric f, ρ k z = c k • z}
      add_mem' := by simp_all
      zero_mem' := by simp
      smul_mem' := by simp_all [smul_comm (c _)] }

/-- For a uniformiser `ϖ` and `t = diag (ϖ, 1, …, 1)`: if `m` lies in `blockParahoric (min 1)` and
its first row vanishes off the corner, then `t⁻¹ * m * t` lies in `blockParahoric (min 1)`. -/
lemma conj_diagGL_mulSingle_zero_mem_blockParahoric {ϖ : (LocField w)ˣ} (hϖ : v ϖ.val = exp (-1))
    {m : GL (Fin N) (LocField w)} (hm : m ∈ blockParahoric (min 1)) (h_row : ∀ j ≠ 0, m 0 j = 0) :
    (diagGL (mulSingle 0 ϖ))⁻¹ * m * diagGL (mulSingle 0 ϖ) ∈ blockParahoric (min 1) := by
  -- conjugation by `t` only scales row `0` and column `0`, and row `0` of `m` is cleared
  set d : Fin N → (LocField w)ˣ := mulSingle 0 ϖ
  have h_log_le (a b : Fin N) : m a b = 0 ∨
      (v (d b).val).log + (if min 1 (b : ℕ) < min 1 (a : ℕ) then 1 else 0) ≤
        (v (d a).val).log + if min 1 (b : ℕ) < min 1 (a : ℕ) then 1 else 0 := by
    grind [Units.val_one, log_one, log_exp]
  simpa using (conj_monomial_mem_blockParahoric d 1 ⊤ ⟨hm, fun _ ↦ trivial⟩ h_log_le).left

/-- For a uniformiser `ϖ` (`v ϖ = exp (-1)`) and `t = diag (ϖ, 1, …, 1)`, the Hecke operator of the
double coset of `t` under `proIwahori` keeps `parahoricEigenspace ρ (min 1) (χ ∘ (· 0 0))`. This
space consists of the `proIwahori`-fixed vectors on which each `k` in the parahoric subgroup of the
level function `min 1` acts by the scalar `χ (k 0 0)`. That parahoric is the `k` in `GL_N(𝒪)` with
`k i 0` in the maximal ideal for `i ≠ 0`. -/
lemma parahoricEigenspace_mem_invtSubmodule {ϖ : (LocField w)ˣ} (hϖ : v ϖ.val = exp (-1))
    {χ : LocField w → ℂ} :
    let t : GL (Fin N) (LocField w) := diagGL (mulSingle 0 ϖ)
    parahoricEigenspace ρ (min 1) (χ ∘ fun k : GL (Fin N) (LocField w) ↦ k 0 0) ∈
      (heckeCoset ρ.ρ proIwahori t).invtSubmodule := by
  intro t y ⟨hy_fixed, (hy : ∀ k ∈ blockParahoric (min 1), ρ k y = χ (k 0 0) • y)⟩
  have hI₁ : TauCeti.HasUnitProOrder ℂ (proIwahori (F := LocField w) (n := Fin N)) :=
    TauCeti.hasUnitProOrder_of_algebra ℂ
  have havg : compactMean ρ.ρ proIwahori (ρ t y) = ρ.ρ.uOperator proIwahori hI₁ t y := by
    rw [compactMean_eq_smoothAverage, Representation.uOperator_apply]
  have hclear (m : GL (Fin N) (LocField w)) (hm : m ∈ blockParahoric (min 1)) :
      ∃ u ∈ proIwahori, t⁻¹ * (u * m) * t ∈ blockParahoric (min 1) ∧
        χ ((t⁻¹ * (u * m) * t :) 0 0) = χ ((u * m :) 0 0) := by
    obtain ⟨u, hu, h_row⟩ := exists_clear_first_row hm
    exact ⟨u, hu, conj_diagGL_mulSingle_zero_mem_blockParahoric hϖ
      (mul_mem (proIwahori_le_blockParahoric (by omega) hu) hm) h_row,
      by simp [t, ← map_inv, mul_comm]⟩
  -- `proIwahori` fixes the mean, and the Hecke operator is `w.q ^ (N - 1)` times it
  rw [Submodule.mem_comap, (heckeCoset_mulSingle_zero_eq (ρ := ρ.ρ) hϖ hy_fixed).right]
  exact Submodule.smul_mem _ _ ⟨compactMean_mem_levelSpace _, fun k hk ↦ by
    simpa [havg, t] using
      Representation.apply_uOperator_of_forall_exists_conj_mem ρ.ρ proIwahori hI₁
      (proIwahori_le_blockParahoric (by omega)) (TauCeti.hasUnitProOrder_of_algebra ℂ)
      (fun g ↦ by simpa using hy_fixed g) hy hclear hk⟩

end New.Patching

end HeckeOnLineStabiliser

/-!
## Unramified sorted exponents on spherical vectors

The proof descends from `GL_N(𝒪)` to the Iwahori group through the parahoric groups
`New.blockParahoric (min m)`, using the vectors built in `New.exists_compactMean_and_swap_eq_sum`.
-/

section SphericalExponent

open WithZero Valued Finset Equiv Pi Function

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰] {N : ℕ} {ϖ : Fˣ}

/-- Let `p` lie in the parahoric subgroup `blockParahoric (min m)`, with column `m` in `𝔭` off the
diagonal, and let `b = diag (1, …, ϖ⁻¹, …, 1)` with `ϖ⁻¹` at `m`, for a uniformiser `ϖ`. Then
`b⁻¹ p b` lies in the parahoric subgroup `blockParahoric (update (min m) m N)`, whose row `m` lies
in `𝔭` off the diagonal. -/
lemma New.conj_diagGL_mulSingle_mem_blockParahoric {m : Fin N} (hϖ : v ϖ.val = exp (-1))
    {p : GL (Fin N) F} (hp : p ∈ blockParahoric (min (m : ℕ)))
    (hp_col : ∀ r ≠ m, v (p r m) < 1) :
    (diagGL (mulSingle m ϖ⁻¹))⁻¹ * p * diagGL (mulSingle m ϖ⁻¹) ∈
      blockParahoric (update (min (m : ℕ)) m N) := by
  -- `p` lies in the parahoric of the level function that is `min i m + 1` off `m` and `0` at `m`;
  -- conjugation by `b` multiplies row `m` by `ϖ` and divides column `m` by `ϖ`.
  let c : ℕ → ℕ := update (min (m : ℕ)) m N
  let c' : ℕ → ℕ := update (fun i : ℕ ↦ min i m + 1) m 0
  set d : Fin N → Fˣ := mulSingle m ϖ⁻¹ with hd
  have hp_level : p ∈ blockParahoric c' := by grind
  have h_log_le (a b : Fin N) : p a b = 0 ∨
      log (v (d b).val) + (if c b < c a then 1 else 0) ≤
        log (v (d a).val) + if c' b < c' a then 1 else 0 := by
    simp [c, c', hd, apply_ite (α := Fˣ), apply_ite v, apply_ite log, hϖ, mulSingle_apply,
      update_apply]
    lia
  simpa using (conj_monomial_mem_blockParahoric d 1 ⊤ ⟨hp_level, fun _ ↦ trivial⟩ h_log_le).left

variable [CompactSpace 𝒪[F]] {ρ : Rep ℂ (GL (Fin N) F)} [New.IsSmoothRep ρ.ρ]
  {θ : Fin N → Fˣ →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ}

/-- For an exponent `l` of character `torusChar θ`, a vector `z` fixed by the parahoric subgroup
`blockParahoric (update (min m) m N)` and `b = diag (1, …, ϖ⁻¹, …, 1)` with `ϖ⁻¹` at `m`, one has
`l ((m i) b z) = θ_i(ϖ)⁻¹ q ^ (N - 1 - i) l ((m i) z)`. Here `(m i)` is the permutation matrix
`permGL (Equiv.swap m i)` and `q` is the order of the residue field. -/
lemma New.IsExponent.apply_swap_diagGL_mulSingle (hl : IsExponent ρ (torusChar θ) l)
    (hϖ : v ϖ.val = exp (-1)) {m : Fin N} {z : ρ}
    (hz : z ∈ levelSpace ρ.ρ (blockParahoric (update (min (m : ℕ)) m N))) (i : Fin N) :
    l (ρ (permGL (Equiv.swap m i)) (ρ (diagGL (mulSingle m ϖ⁻¹)) z)) =
      (θ i ϖ).val⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ i.rev.val * l (ρ (permGL (Equiv.swap m i)) z) := by
  -- `(m i) b = diag (mulSingle i ϖ⁻¹) (m i)`, which `apply_monomial_translate` evaluates.
  set t : Fin N → Fˣ := mulSingle i ϖ⁻¹
  set σ : Perm (Fin N) := Equiv.swap m i
  have h_val_le (a b : Fin N) (h_lt : σ b < σ a) : v (t (σ b)).val ≤ v (t (σ a)).val ∨
      update (min (m : ℕ)) m N a ≤ update (min (m : ℕ)) m N b ∧
        v (t (σ b)).val ≤ v (t (σ a)).val * exp 1 := by
    simp +decide [t, σ, apply_ite, ite_apply, hϖ, mulSingle_apply, update_apply]
    grind
  have h_prod : permGL σ * diagGL (mulSingle m ϖ⁻¹) = diagGL t * permGL σ := by
    simp [t, σ, diagGL_mul_permGL, mulSingle_comp_equiv]
  have h_char : (torusChar θ t : ℂ) = (θ i ϖ).val⁻¹ * (Nat.card 𝓀[F] : ℂ) ^ i.rev.val := by
    simp [t, hϖ, normAbsChar]
  rw [← mul_apply_eq_comp, ← map_mul, h_prod, ← h_char]
  exact hl.apply_monomial_translate hϖ hz And.left σ h_val_le

/-- The descent step, for an exponent `(torusChar θ, l)` with `‖θ_i(ϖ)‖` non-increasing in `i`. Let
`l` be Iwahori-invariant and vanish on the averages over the parahoric `P = blockParahoric (min m)`,
and let `x` be fixed by the `p ∈ P` whose column `m` lies in `𝔭` off the diagonal. Write `(m i)` for
the permutation matrix `permGL (Equiv.swap m i)`. If `l ((m i) x) = 0` for all `i ≥ j` (where
`j : Fin (N + 1)`, so that `j = N` asks nothing), then `l x = 0`. -/
lemma New.IsExponent.eq_zero_of_apply_permGL_swap_eq_zero (hl : IsExponent ρ (torusChar θ) l)
    (hϖ : v ϖ.val = exp (-1)) (hθ_anti : Antitone fun i : Fin N ↦ ‖(θ i ϖ).val‖)
    (h_invariant : ∀ k ∈ blockParahoric (min N), ∀ z : ρ, l (ρ k z) = l z) {m : Fin N}
    (h_mean_eq_zero : ∀ y : ρ, l (compactMean ρ.ρ (blockParahoric (min m)) y) = 0)
    (j : Fin (N + 1)) (x : ρ)
    (hx : ∀ p ∈ blockParahoric (min m), (∀ r ≠ m, v (p r m) < 1) → ρ p x = x)
    (h_swap : ∀ i : Fin N, j ≤ i.castSucc → l (ρ (permGL (Equiv.swap m i)) x) = 0) :
    l x = 0 := by
  by_cases hj : j = 0
  · have h0 := h_swap m (hj ▸ bot_le)
    rwa [swap_self, ← Perm.one_def, map_one, map_one, one_apply_eq_self] at h0
  let ι := Matrix.GeneralLinearGroup.map (n := Fin N) 𝒪[F].subtype
  have hcol {p : GL (Fin N) 𝒪[F]} (hp : p ∈ TauCeti.parahoricSubgroupMinCol 𝓂[F] m) :
      ι p ∈ blockParahoric (min (m : ℕ)) ∧ ∀ r ≠ m, v ((ι p) r m) < 1 :=
    let ⟨h₁, h₂⟩ := (TauCeti.mem_parahoricSubgroupMinCol _ _ _).mp hp
    ⟨blockParahoric_min_eq_map (F := F) m ▸ Subgroup.mem_map_of_mem _ h₁,
      fun r hr ↦ (Valuation.mem_maximalIdeal_iff _ _).mp (h₂ r hr)⟩
  refine Representation.map_eq_zero_of_minCol_invariants_of_min_invariants_eq_zero (ρ.ρ.comp ι) l
    (m := m) (T := fun z ↦ ρ (diagGL (mulSingle m ϖ⁻¹)) z) (c := fun i ↦ (θ i ϖ).val)
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt Finite.one_lt_card))
    (fun _ _ _ _ ↦ Units.ne_zero _)
    (fun k hk h_root ↦ (lt_mul_of_one_lt_left (norm_pos_iff.mpr (θ m ϖ).ne_zero)
      (Nat.one_lt_cast.mpr (Finite.one_lt_card (α := 𝓀[F])))).not_ge (by
        have h : ‖(θ k ϖ).val‖ ≤ _ := hθ_anti hk.le
        rwa [h_root, norm_mul, Complex.norm_natCast] at h))
    (fun k hk z ↦ h_invariant (ι k) (blockParahoric_min_N_eq_map (F := F) ▸
      Subgroup.mem_map_of_mem _ hk) z)
    (fun y hy ↦ compactMean_eq_self _
      (mem_levelSpace_of_invariants (blockParahoric_min_eq_map m) hy) ▸ h_mean_eq_zero y)
    (fun z hz ⟨p, hp⟩ ↦ (Representation.inv_apply_eq_iff ρ.ρ).mp (by
      obtain ⟨q, hq, hq'⟩ := Subgroup.mem_map.mp (blockParahoric_update_eq_map (F := F) m ▸
        New.conj_diagGL_mulSingle_mem_blockParahoric hϖ (hcol hp).1 (hcol hp).2)
      dsimp only [MonoidHom.comp_apply, Subgroup.coe_subtype]
      rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul, ← hq']; exact hz ⟨q, hq⟩))
    (fun z hz i _ ↦ by
      simp only [ι, MonoidHom.comp_apply, TauCeti.map_permutationGL, smul_eq_mul, nsmul_eq_mul,
        filter_lt_eq_Ioi, Fin.card_Ioi, Nat.cast_pow]
      rw [← permGL_eq_tauCeti, hl.apply_swap_diagGL_mulSingle hϖ (mem_levelSpace_of_invariants
        (blockParahoric_update_eq_map m) hz) i, Fin.val_rev, Nat.sub_sub, add_comm 1,
        ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (θ i ϖ).ne_zero, one_mul])
    fun ⟨p, hp⟩ ↦ hx (ι p) (hcol hp).1 (hcol hp).2

/-- Let `l` be an exponent of the smooth representation `ρ` with character `torusChar θ`. That is,
`l` is `proIwahori`-invariant and `l (ρ t x) = ∏ i, θ i (t i) |t i| ^ (N - 1 - i) · l x` for
`proIwahori`-fixed `x` and dominant diagonal `t`. Assume all `θ i` are trivial on the units of `𝒪`
and `‖θ i ϖ‖` is non-increasing in `i` for the uniformiser `ϖ`. If `l` vanishes on the vectors fixed
by `GL_N(𝒪)`, then `l` is zero: a converse to the fact that spherical representations have a sorted
exponent of unramified characters.

This is a form, in terms of exponents, of one direction of the description of spherical
representations of `GL_N` in the Langlands–Zelevinsky classification: a nonzero sorted unramified
exponent forces a spherical vector. -/
lemma New.IsExponent.eq_zero_of_eq_zero_on_spherical {x : ρ} (hϖ : v ϖ.val = exp (-1))
    (hl : IsExponent ρ (torusChar θ) l)
    (hθ_unit : ∀ y : Fˣ, v y.val = 1 → ∀ i : Fin N, (θ i y).val = 1)
    (hθ_anti : Antitone fun i : Fin N ↦ ‖(θ i ϖ).val‖)
    (h_sph : ∀ y ∈ levelSpace ρ.ρ (intGL (Fin N) 𝒪[F]), l y = 0) :
    l x = 0 := by
  have h_invariant k (hk : k ∈ blockParahoric (min N)) z : l (ρ k z) = l z := by
    obtain ⟨k₀, hk₀, rfl⟩ := Subgroup.mem_map.mp (blockParahoric_min_N_eq_map (F := F) ▸ hk)
    let d i := (TauCeti.isUnit_diag_of_mem_upperTriangularCongruenceSubgroup
      (IsLocalRing.ringJacobson_eq_maximalIdeal 𝒪[F]).ge hk₀ i).unit
    let dF i := Units.map (𝒪[F].subtype : 𝒪[F] →* F) (d i)
    have hv i : v (dF i).val = 1 := (Valuation.integer.isIntegers v).valuation_unit (d i)
    rw [← one_mul (l (ρ _ z)), ← show (torusChar θ dF⁻¹ : ℂ) = 1 by
        simp [torusChar, monoidHomMulEquiv, hθ_unit, hv, normAbsChar],
      ← hl.apply_diagGL_unit (by simp [hv]), ← mul_apply_eq_comp, ← map_mul]
    exact hl.apply_proIwahori _ (by
      rw [proIwahori_eq_map_iwahoriOne, diagGL_eq_tauCeti, map_inv]; dsimp only [dF]
      rw [← TauCeti.map_diagGL 𝒪[F].subtype d, ← map_inv, ← map_mul]
      exact Subgroup.mem_map_of_mem _
        ((TauCeti.inv_diagGL_mul_mem_upperUnitriangularCongruenceSubgroup_iff hk₀).mpr
          fun _ ↦ by rw [IsUnit.unit_spec, sub_self]; exact zero_mem _)) z
  -- By induction on `m`, `l` vanishes on the averages over each parahoric `blockParahoric (min m)`.
  have h_mean_eq_zero (m : Fin (N + 1)) (y : ρ) :
      l (compactMean ρ.ρ (blockParahoric (min m)) y) = 0 := by
    induction m using Fin.induction generalizing y with
    | zero => simp_all [mem_blockParahoric]
    | succ m ih =>
      -- There is no `i ≥ N`, so at `j = N` the descent step assumes no vanishing. The `p` in
      -- `blockParahoric (min m)` with column `m` in `𝔭` off the diagonal lie in
      -- `blockParahoric (min (m + 1))`, so they fix the mean.
      refine hl.eq_zero_of_apply_permGL_swap_eq_zero hϖ hθ_anti h_invariant ih (.last N) _ ?_
        (by simp)
      grind [New.apply_compactMean]
  rw [← map_compactMean_of_const l fun k hk ↦ h_invariant k hk x]
  exact h_mean_eq_zero (Fin.last N) x

end SphericalExponent

end
