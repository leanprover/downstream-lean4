module

import TauCeti.Algebra.Ring.Frobenius.Factorization
import TauCeti.Data.Matrix.Transition
import TauCeti.LinearAlgebra.LinearIndependent.ExtendedCoordinates
import TauCeti.LinearAlgebra.Matrix.Determinant.LeftKernel
import TauCeti.LinearAlgebra.Matrix.Diagonal.Frame
import TauCeti.LinearAlgebra.Matrix.MulVec.Solution
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Basic
import TauCeti.LinearAlgebra.SModEq.Basic
import TauCeti.RingTheory.Jacobson.LiftingTheExponent
public import Lib.PadicHodge.Crystalline.HodgeTateJumps
public import Lib.General.NumberTheory.CoefficientRings
public import Lib.PadicHodge.Kisin.Bicommutant
import Lib.PadicHodge.Crystalline.FixedRatios
import Lib.PadicHodge.Crystalline.Regularity

/-!
# Period matrices over a chart: lattice bases and existence for crystalline lattices

This file studies period matrices over a chart `c` (`New.Lift.Chart`). `A_inf ⊂ B⁺ = A_max[1/p]` are
the period rings `New.Period.Ainf`, `New.Period.BPlus`, and `amaxImage` is the image of `A_max` in
`B⁺`. A chart gives a subring `S` of `A_inf` with elements `z` and `E`. Here `E` is `ξ` times a
unit, and `ξ` generates the kernel of `θ`. `S_B` denotes `New.Lift.Chart.bicommutant`. Write
`μ = [ε] - 1` (`New.Period.mu`) and `τ = [ε^{1/p}] - 1` (`New.Period.tau`). Then `E τ` is `μ` times
a unit.

## Main definitions and results

* `New.Lift.Chart.IsPeriodMatrix`: period matrices `U` over `B⁺` of height `h`.
* `New.Lift.Chart.IsPeriodMatrix.exists_basis`: a basis `Q`, `Z` for `U`
  (`New.Lift.Chart.IsPeriodBasis`): the `x` over `A_inf` with `E ^ h x ∈ U S_B ^ d` are the `S`-span
  of the columns of a nonsingular matrix `Q`.
* `New.Lift.Chart.IsChartOf.exists_mem_bicommutant_of_fixed`: elements of `New.Period.Bmax` fixed by
  `Γ` come from `c.bicommutant`, an `S`-subalgebra of `New.Period.BPlus` in which `p` is invertible
  (defined as a commutant, `New.Lift.Chart.bicommutant`).
* `New.Lift.Chart.IsChartOf.exists_isPeriodMatrixOf`: if the Hodge–Tate jumps lie in `[-a, b]`, an
  invariant basis `M` gives the period matrix `(E τ) ^ a M` of height `a + b`
  (`New.Lift.Chart.IsPeriodMatrix`).

Notions from other files:
* `New.Period.mu`, `New.Period.tau`, `New.Period.xi`: The elements μ = [ε] − 1, τ = [ε^{1/p}] − 1
  and ξ = ∑_{i<p} [ε^{1/p}]^i of A_inf, with ξτ = μ; brackets denote Teichmüller lifts, and ε = (1,
  ζ_p, ζ_{p²}, …) is `New.Period.epsTilt`.
* `New.Lift.Chart.z`, `New.Lift.Chart.E`: For a chart, the images in S of X and of the series X^e
  A + p, A a unit of Λ[[X]]. Here Λ = `New.Lift.WittFq` = W(F_{p^f}).
* `New.Period.jump`: The multiplicity of an integer as a Hodge–Tate jump of ρ at an embedding.
* `New.Lift.Chart.IsChartOf`: The field of the chart contains the field fixed by the image of j:
  Γ → G_p: every g in G_p that fixes Λ pointwise and fixes θ(z) lies in the image of j.
* `New.Lift.Chart.extendToBPlus`: a chosen `S`-linear extension to `B⁺` of an `S`-linear map
  `A_inf → A_inf`; it maps `amaxImage` into itself.
* `New.Period.frobEnd`: the Frobenius endomorphism `φ` of the period rings.

## Relation to the literature

Known; see `Lib.PadicHodge.Kisin.PeriodMatrixFrame` for sources.
-/

@[expose] public section

/-!
## Lifting the exponent and bases for period matrices

Denominators are bounded uniformly: first in `A_max`, then in `A_inf` by
`New.Period.exists_Ainf_eq_of_contraction`.
-/

section PeriodMatrixBasis

namespace New.Lift

open Period Ainf BPlus Fintype RingHom Function Algebra Matrix Amax Fact Ideal

variable {p : ℕ} [ThePrime p] {d : Type}
  (c : Chart) [Fintype d] [DecidableEq d]
  (U : Matrix d d BPlus) (h : ℕ) (v : Ainfˣ)

@[simp]
lemma tau_ne_zero : tau ≠ 0 := ne_zero_of_map theta_tau_ne_zero

/-! ### Lifting the exponent -/

/-- If `x - 1` is not a unit of `A_inf` and `p ∤ m`, then `1 + x + ⋯ + x ^ (m - 1)` is a unit. -/
lemma isUnit_geom_sum {x : Ainf} {m : ℕ} (hx : ¬IsUnit (x - 1)) (hm : ¬p ∣ m) :
    IsUnit (∑ i ∈ Finset.range m, x ^ i) := by
  -- The sum is `m` modulo `x - 1`, and `A_inf` is `(x - 1)`-adically complete.
  have h_complete : IsAdicComplete (span {x - 1}) Ainf := isAdicComplete_span_singleton hx
  have hm_unit : IsUnit (m : Ainf) := WittVector.isUnit_natCast_iff.mpr hm
  exact isUnit_of_dvd_sub hm_unit (sub_one_dvd_geom_sum_sub x m)

/-- Lifting the exponent. Let f: A_inf → R be a surjective ring map, v a non-unit dividing x − 1,
with p·f(x − 1)·f(v) dividing f(x − 1)^p. For n ≠ 0, f(x^n − 1) divides p^{v_p(n)} f(x − 1). -/
lemma lifting_the_exponent {R : Type*} [CommRing R] {f : Ainf →+* R} (hf : Surjective f)
    (x v : Ainf) {n : ℕ} (hv : ¬IsUnit v) (hvx : v ∣ x - 1)
    (h_dvd : p * f (x - 1) * f v ∣ f (x - 1) ^ p) (hn : n ≠ 0) :
    f (x ^ n - 1) ∣ p ^ multiplicity p n * f (x - 1) := by
  have := isAdicComplete_span_singleton hv
  obtain ⟨u, hu⟩ := TauCeti.exists_map_pow_sub_one_eq_mul_unit hf out
    (IsAdicComplete.le_jacobson (span {v}) (subset_span rfl)) hvx h_dvd
    (WittVector.isUnit_natCast_iff.mpr (Nat.not_dvd_divMaxPow (out : p.Prime).one_lt hn))
  exact hu ▸ (u.isUnit.map f).mul_right_dvd.mpr dvd_rfl

namespace Chart

/-- Let `b` be in `B⁺` and let `φ` be `frobEnd`. If `φ(τ) ^ n` divides `φ(b)`, then `τ ^ n` divides
`b`. The case `n = 1`: if `φ(τ)` divides `φ(a)`, then `θ(φ^j a) = 0` for all `j ≥ 1`, which gives
`τ ∣ a`. -/
lemma tau_pow_dvd_of_frobEnd_tau_pow_dvd {b : BPlus} {n : ℕ}
    (h_dvd : frobEnd (ainfToBPlus tau) ^ n ∣ frobEnd b) : ainfToBPlus tau ^ n ∣ b := by
  have h_mu : (mu : Ainf) ≠ 0 := ne_zero_of_map constantCoeff_mu_ne_zero
  have h_nzd : frobEnd (ainfToBPlus tau) ∈ nonZeroDivisors BPlus := by simp [h_mu]
  have h_one (a : BPlus) (h_dvd_one : frobEnd (ainfToBPlus tau) ∣ frobEnd a) :
      ainfToBPlus tau ∣ a := by
    obtain ⟨q, hq⟩ := h_dvd_one
    have h_theta : ∀ j : ℕ, thetaBPlus (frobEnd^[j + 1] a) = 0 := by simp [hq]
    exact a.dvd_of_thetaBPlus_frobEnd_eq_zero tau_dvd_of_theta_frobEnd h_theta
  exact pow_dvd_of_map (map_mul frobEnd _) h_nzd h_one h_dvd

/-- `E τ` and `μ` are associated in `A_inf`, as `E` is `ξ` up to a unit and `ξ τ = μ`. -/
lemma associated_E_mul_tau_mu : Associated (c.E * tau) mu := by
  rw [← xi_mul_tau]
  exact c.associated_E_xi.mul_right tau

/-- `E` is associated in `A_inf` to its translate `g E` by any `g` in `Gal(ℚ̄_p/ℚ_p)`. -/
lemma associated_smul_E (g : Gp p) : Associated c.E.val (g • c.E.val) := by
  -- `E` generates the kernel of `θ`, which every `g` preserves, so `E` divides each translate.
  have h_dvd (g : Gp p) : c.E.val ∣ g • c.E.val := by
    simp [c.associated_E_xi.dvd_iff_dvd_left, ← theta_eq_zero_iff_xi_dvd, theta_E]
  exact (associated_smul_of_dvd g (h_dvd g) (h_dvd g⁻¹)).symm

/-- For a chart `c`, take `S` to be its ring inside `A_inf` and `φ` the Frobenius of `S`. The chart
is a Λ-algebra map Λ[[X]] → A_inf sending a series X^e A + p to `E`, which is ξ times a unit. Then
for `n ≠ 0`, the element `[ε] ^ n - 1` of `A_inf` is associated to the product of
`τ = [ε^{1/p}] - 1` with the `φ^a(E) = c.frobE a` for `a ≤ v_p(n)`, where `[ε]` is the Teichmüller
lift of `epsTilt`, ε = (1, ζ_p, ζ_{p²}, …) ∈ O^♭. -/
lemma associated_teichmuller_pow_sub_one {n : ℕ} (hn : n ≠ 0) :
    Associated (WittVector.teichmuller p epsTilt ^ n - 1)
      (tau * ∏ a ∈ Finset.range (multiplicity p n + 1), (c.frobE a).val) := by
  simp_rw [frobE, c.coe_phi_pow]
  exact (frobEnd : Ainf →+* Ainf).associated_pow_sub_one_mul_prod_of_isUnit_geom_sum
    (frobEnd_teichmuller epsTilt) (frobEnd_tau.trans mu_eq)
    (mu_eq ▸ mul_comm c.E.val tau ▸ c.associated_E_mul_tau_mu.symm)
    (isUnit_geom_sum (fun h ↦ (h.map theta).ne_zero (by simp [theta_teichmuller, untilt_epsTilt]))
      (Nat.not_dvd_divMaxPow (out : p.Prime).one_lt hn))

/-- For `n ≠ 0`, the element `[ε] ^ n - 1` divides `τ E (p ^ v_p(n) + β z)` in `A_inf` for some
`β`. -/
lemma exists_tau_mul_E_eq_mul_epsTilt_pow_sub_one {n : ℕ} (hn : n ≠ 0) :
    ∃ α β : Ainf,
      tau * c.E * (p ^ multiplicity p n + β * c.z) = α * (.teichmuller p epsTilt ^ n - 1) := by
  rw [show c.E.val = (c.frobE 0).val by simp [frobE]]
  exact TauCeti.exists_mul_pow_add_mul_eq_mul (f := fun a ↦ (c.frobE a).val)
    (c.associated_teichmuller_pow_sub_one hn).dvd
    fun a _ ↦ c.dvd_iff_coe_dvd.mp (c.z_dvd_frobE_sub_p (a + 1))

/-- `U` over `B⁺` is a period matrix of height `h`, with the unit `v` of `A_inf` as Frobenius
factor: `U` divides `(E τ) ^ h`; `φ(U) = v U F` with `F` over `S_B` and invertible over `B⁺`; every
`g` satisfying `c.FixesThetaZ` (`g` fixes Λ pointwise and fixes θ(z)) acts on `U` through matrices
over `A_inf`; and divisibility of `U y` by `E ^ h` is kept when `c.extendToBPlus f` is applied to
`y`. -/
structure IsPeriodMatrix where
  /-- `U` divides the scalar matrix `(E τ) ^ h` over `B⁺`; here `E τ` is `μ` up to a unit. -/
  exists_mul_eq_smul_one : ∃ W : Matrix d d BPlus, U * W = (c.E * tau) ^ h • 1
  /-- `φ(U) = v U F` for a matrix `F` with entries in `S_B` that has a left inverse over `B⁺`. -/
  exists_frob : ∃ F F' : Matrix d d BPlus,
    (∀ i j : d, F i j ∈ c.bicommutant) ∧ F' * F = 1 ∧ U.map frobEnd = v • (U * F)
  /-- If `g` satisfies `c.FixesThetaZ`, then `U = ρ g(U)` for a matrix `ρ` over `A_inf`. -/
  exists_gal (g : Gp p) :
    c.FixesThetaZ g → ∃ ρ : Matrix d d Ainf, Matrix.map ρ ainfToBPlus * g • U = U
  /-- If `E ^ h` divides `U y`, it divides `U y'`, where `y'` is `y` with the extension
  `c.extendToBPlus f` of an `S`-linear map `f` applied to each coordinate. -/
  extendToBPlus_stable (f : Ainf →ₗ[c.S] Ainf) (y : d → BPlus) :
      (∃ w : d → BPlus, U *ᵥ y = c.E.val ^ h • w) →
      ∃ w : d → BPlus, U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ h • w

/-- `E` is nonzero, being associated to the prime `ξ`. -/
lemma E_ne_zero : c.E.val ≠ 0 := (c.associated_E_xi.symm.prime prime_xi).ne_zero

/-- `E` is nonzero as an element of the subring `S`. -/
lemma E_ne_zero' : c.E ≠ 0 := fun h_E_zero ↦ c.E_ne_zero (congrArg Subtype.val h_E_zero)

/-- Let `f`, `f'` be `S`-linear maps `A_inf → A_inf` with `φ ∘ f' = f ∘ φ`, where `φ` is `frobEnd`.
Then the same holds for their extensions `c.extendToBPlus` to `B⁺`: the difference of the two
sides is additive, keeps `amaxImage` and vanishes on the image of `A_inf`. -/
lemma frobEnd_extendToBPlus_eq_extendToBPlus_frobEnd_of_comm {f f' : Ainf →ₗ[c.S] Ainf}
    (h_comm : ∀ a : Ainf, frobEnd (f' a) = f (frobEnd a)) (b : BPlus) :
    frobEnd (c.extendToBPlus f' b) = c.extendToBPlus f (frobEnd b) := by
  let G : BPlus →+ BPlus :=
    .mk' (fun a ↦ frobEnd (c.extendToBPlus f' a) - c.extendToBPlus f (frobEnd a))
      fun _ _ ↦ by simp [sub_add_sub_comm]
  have hG_int (a : BPlus) (ha : a ∈ amaxImage) : G a ∈ amaxImage := by
    apply_rules [sub_mem, extendToBPlus_mem_amaxImage, smul_mem_amaxImage]
  have hG_zero (a : Ainf) : G (ainfToBPlus a) = 0 := by simp [G, h_comm, extendToBPlus_ainfToBPlus]
  exact sub_eq_zero.mp (eq_zero_of_map_ainfToBPlus_eq_zero G hG_int hG_zero)

/-- Let `ψ` be a right inverse of `φ = frobEnd` on `A_inf`, and let `φ` be injective. For an
`S`-linear map `f` on `A_inf`, the map `ψ ∘ f ∘ φ` is again `S`-linear, since `φ` maps `S` into
itself. -/
private noncomputable def frobeniusConj (f : Ainf →ₗ[c.S] Ainf) {ψ : Ainf → Ainf}
    (φ_inj : Injective (frobEnd : Ainf → Ainf)) (hψ : ∀ a : Ainf, frobEnd (ψ a) = a) :
    Ainf →ₗ[c.S] Ainf where
  toFun := ψ ∘ f ∘ frobEnd
  map_add' a₁ a₂ := φ_inj (by simp [hψ])
  map_smul' s a := by
    have h_φ_coe : ((c.φ s : c.S) : Ainf) = frobEnd (s : Ainf) := rfl
    apply φ_inj
    simpa [smul_def, hψ, h_φ_coe] using f.map_smul' (c.φ s) (frobEnd a)

omit [DecidableEq d] in
/-- Let `e` divide `μ`. There is `k`, depending only on `U`, `h` and `e`, such that
`U y = e ^ h w` with `y` over the image of `A_max` puts `p ^ k w` over the image of `A_max`. -/
lemma exists_p_pow_mul_mem_amaxImage {e : Ainf} (he : e ∣ mu) :
    ∃ k : ℕ, ∀ {y w : d → BPlus}, U *ᵥ y = e ^ h • w →
      (∀ i : d, y i ∈ amaxImage) → ∀ i : d, p ^ k * w i ∈ amaxImage := by
  -- `p ^ k` clears the denominators of `U`; `amaxImage.p_pow_mul_mem_of_dvd_mu` then removes
  -- `e ^ h` at the cost of a further factor `p ^ (2 * h)`.
  obtain ⟨⟨_, k, rfl⟩, hk⟩ : ∃ b : Submonoid.powers (p : Amax), ∀ ij : d × d,
      IsLocalization.IsInteger Amax ((b : Amax) • U.uncurry ij) :=
    IsLocalization.exist_integer_multiples_of_finite (.powers (p : Amax)) U.uncurry
  refine ⟨2 * h + k, fun {y w} h_Uy hy i ↦ ?_⟩
  have h_U_int (j : d) : (p : BPlus) ^ k * U i j ∈ amaxImage :=
    (hk (i, j)).imp fun a ha ↦ by simpa [Algebra.smul_def, uncurry] using ha
  have h_int : e ^ h • (p ^ k * w i) ∈ amaxImage := by
    rw [← mul_smul_comm, ← Pi.smul_apply, ← h_Uy, mulVec, dotProduct, Finset.mul_sum]
    exact sum_mem fun j _ ↦ by simpa [mul_assoc] using mul_mem (h_U_int j) (hy j)
  simpa [pow_add, mul_assoc] using amaxImage.p_pow_mul_mem_of_dvd_mu he h_int

variable {c U h v}

/-- Let `W` invert `U` up to `(E τ) ^ h`, let `F'` be a left inverse of `F`, and suppose that
`U a = r x'` implies `F φ(a) = φ(r) y` for every `r` in `A_inf` and `a` over `B⁺`, where `φ` is
`frobEnd`. Then `U y' = E ^ h x'` has a solution `y'` over `B⁺`: `φ (W x')` is divisible by
`φ(τ) ^ h`, hence `W x'` by `τ ^ h` (`tau_pow_dvd_of_frobEnd_tau_pow_dvd`), and
`y' = τ ^ (-h) W x'`. -/
lemma exists_mulVec_eq_smul_of_frobEnd {W F F' : Matrix d d BPlus} {x' : d → Ainf}
    {y : d → BPlus} (hW : ∀ x : d → BPlus, U *ᵥ W *ᵥ x = (c.E * tau) ^ h • x) (hF' : F' * F = 1)
    (h_frob : ∀ {r : Ainf} {a : d → BPlus}, U *ᵥ a = r • ainfToBPlus ∘ x' →
      F *ᵥ frobEnd ∘ a = frobEnd (ainfToBPlus r) • y) :
    ∃ y' : d → BPlus, U *ᵥ y' = c.E.val ^ h • ainfToBPlus ∘ x' := by
  have h_eq := (map_pow ainfToBPlus (c.E.val * tau) h).trans (by rw [map_mul, mul_pow])
  rw [← algebraMap_smul BPlus, map_pow]
  exact TauCeti.exists_mulVec_eq_smul_of_map_mulVec (W := W) (F := F) (F' := F')
    (φ := (frobEnd : BPlus →+* BPlus)) (by rw [← h_eq, algebraMap_smul]; exact hW _) hF'
    (fun _ hd ↦ tau_pow_dvd_of_frobEnd_tau_pow_dvd (map_pow (frobEnd : BPlus →+* BPlus) _ h ▸ hd))
    (mem_nonZeroDivisors_of_ne_zero (by simp [tau_ne_zero])) (h_eq ▸ h_frob (hW _))

omit [DecidableEq d] in
/-- Let `P` be an `S`-submodule of `A_inf ^ d` whose members `j` have vectors `y j` over `S_B`
with the same `A_inf`-linear relations as the `j`. Then the rank of `P` over `S` is at most `d`:
the coordinates `c.extendedCoord i` turn an `A_inf`-relation among members of `P` into
`S`-relations. -/
lemma rank_le_card_of_sum_smul_eq_zero_iff {P : Submodule c.S (d → Ainf)}
    (y : P → d → c.bicommutant)
    (h_rel : ∀ {b : Finset P} {a : b → Ainf},
      ∑ j : b, a j • Subtype.val ∘ y j = 0 ↔ ∑ j : b, a j • ((j : P) : d → Ainf) = 0) :
    Module.rank c.S P ≤ card d := by
  exact TauCeti.rank_le_card_of_extended_coordinates c.adicBasis.coord c.extendedCoord
    (fun _ ↦ c.adicBasis.eq_zero_of_coord) (fun _ ↦ c.extendToBPlus_ainfToBPlus _)
    (fun _ _ hb ↦ c.extendToBPlus_mul _ hb) y h_rel

/-- `Q` over `A_inf` and `Z` over `B⁺` form a basis for the period matrix `U` of height `h`: `Q` is
nonsingular, `Z` lies over `c.bicommutant` with `U Z = E ^ h Q`, the columns of `Q` span the `x`
that have solutions over `c.bicommutant`, and `Q` controls divisibility for solutions over `B⁺`. -/
structure IsPeriodBasis (c : Chart) (U : Matrix d d BPlus) (h : ℕ) (Q : Matrix d d Ainf)
    (Z : Matrix d d BPlus) : Prop where
  /-- `Q` is nonsingular. -/
  det_ne_zero : Q.det ≠ 0
  /-- The entries of `Z` lie in `c.bicommutant`. -/
  mem_bicommutant : ∀ i j : d, Z i j ∈ c.bicommutant
  /-- `U Z = E ^ h Q` over `B⁺`. -/
  mul_eq : U * Z = c.E.val ^ h • Q.map ainfToBPlus
  /-- Every `x` over `A_inf` with `U y = E ^ h x` for some `y` over `c.bicommutant` is `Q s` with
  `s` over `c.S`. -/
  exists_mulVec_eq : ∀ (x : d → Ainf) (y : d → BPlus), (∀ i : d, y i ∈ c.bicommutant) →
    U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x → ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x
  /-- If `U y = E ^ h x` with `y` over `B⁺`, `p ∤ δ` and `l Q = δ g`, then `δ` divides `l · x`. -/
  dvd_dotProduct : ∀ (x : d → Ainf) (y : d → BPlus), U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
    ∀ (δ : Ainf) (l g : d → Ainf), ¬↑p ∣ δ → l ᵥ* Q = δ • g → δ ∣ l ⬝ᵥ x

namespace IsPeriodMatrix

variable (hU : c.IsPeriodMatrix U h v)
include hU

/-- A period matrix acts injectively on vectors over `B⁺`, since it has a right inverse up to a
nonzero scalar. -/
lemma mulVec_injective : Injective U.mulVec := by
  obtain ⟨W, hW⟩ := hU.exists_mul_eq_smul_one
  have h_scalar : ainfToBPlus ((c.E.val * tau) ^ h) ≠ 0 := by
    simp [c.E_ne_zero, tau_ne_zero]
  rw [← algebraMap_smul BPlus ((c.E.val * tau) ^ h)] at hW
  exact Matrix.mulVec_injective_of_mul_eq_smul_one (IsRegular.of_ne_zero h_scalar).left hW

/-- The field `exists_mul_eq_smul_one` read on vectors: there is a matrix `W` over `B⁺` with
`U (W x) = (E τ) ^ h x` for every vector `x`. -/
lemma exists_mulVec_mulVec_eq_smul :
    ∃ W : Matrix d d BPlus, ∀ x : d → BPlus, U *ᵥ W *ᵥ x = (c.E * tau) ^ h • x := by
  obtain ⟨W, hW⟩ := hU.exists_mul_eq_smul_one
  exact ⟨W, fun x ↦ by rw [mulVec_mulVec, hW, smul_mulVec, one_mulVec]⟩

/-- A single power `p ^ m` puts every vector `w` with `U (c.extendToBPlus f ∘ y) = E ^ h w` into
`amaxImage`, where `y` over `B⁺` runs through the solutions of `U y = E ^ h x` with `x` over
`A_inf`, and `f` through the `S`-linear maps `A_inf → A_inf`. -/
lemma exists_pow_mul_mem_amaxImage :
    ∃ m : ℕ, ∀ {x : d → Ainf} {y w : d → BPlus} {f : Ainf →ₗ[c.S] Ainf},
      U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
      U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ h • w →
      ∀ i : d, p ^ m * w i ∈ amaxImage := by
  obtain ⟨W, hW⟩ : ∃ W : Matrix d d BPlus, ∀ x : d → BPlus, U *ᵥ W *ᵥ x = (c.E * tau) ^ h • x :=
    hU.exists_mulVec_mulVec_eq_smul
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ {y w : d → BPlus}, W *ᵥ y = (c.E * tau) ^ h • w →
      (∀ i : d, y i ∈ amaxImage) → ∀ i : d, p ^ n * w i ∈ amaxImage :=
    exists_p_pow_mul_mem_amaxImage W h c.associated_E_mul_tau_mu.dvd
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ {y w : d → BPlus}, U *ᵥ y = c.E.val ^ h • w →
      (∀ i : d, y i ∈ amaxImage) → ∀ i : d, p ^ k * w i ∈ amaxImage :=
    exists_p_pow_mul_mem_amaxImage U h (dvd_of_mul_right_dvd c.associated_E_mul_tau_mu.dvd)
  refine ⟨k + n, fun {x y w f} hy hw i ↦ ?_⟩
  -- `W` inverts `U` up to `(E τ) ^ h`, so `p ^ n y` is integral; `c.extendToBPlus f` preserves
  -- `amaxImage`
  have hWU : W *ᵥ U *ᵥ y = (c.E * tau) ^ h • y := hU.mulVec_injective (by rw [hW, mulVec_smul])
  -- the entries of `U y = E ^ h x` lie in `amaxImage`
  have hUy_int (j : d) : (U *ᵥ y) j ∈ amaxImage := by
    rw [hy, Pi.smul_apply]
    exact amaxImage.smul_mem (amaxImage.algebraMap_mem (x j)) _
  have h_eq : U *ᵥ (p ^ n • c.extendToBPlus f ∘ y) = c.E.val ^ h • p ^ n • w := by
    rw [smul_comm, ← hw, ← mulVec_smul]
  have h_hat_int (j : d) : (p ^ n • c.extendToBPlus f ∘ y) j ∈ amaxImage := by
    simpa [map_p_pow_mul] using c.extendToBPlus_mem_amaxImage f _ (hn hWU hUy_int j)
  simpa [pow_add, mul_assoc] using hk h_eq h_hat_int i

/-- If `U` is a period matrix with `φ(U) = v U F`, `U y = E ^ h x`, and `x'` satisfies
`φ (x' i) = v * E ^ h * x i`, then any vector `a` with `U a = r x'` satisfies
`F φ(a) = φ(r) y`. -/
private lemma mulVec_frobEnd_eq_smul_of_mulVec_eq_smul {F : Matrix d d BPlus}
    (hUF : U.map frobEnd = v • (U * F)) {x x' : d → Ainf} {y a : d → BPlus} {r : Ainf}
    (hx' : ∀ i : d, frobEnd (x' i) = ((v : Ainf) * c.E.val ^ h) * x i)
    (hy : U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x)
    (ha : U *ᵥ a = r • ainfToBPlus ∘ x') :
    F *ᵥ frobEnd ∘ a = frobEnd (ainfToBPlus r) • y := by
  have h_map : U.map frobEnd *ᵥ frobEnd ∘ a =
      frobEnd (ainfToBPlus r) • frobEnd ∘ ainfToBPlus ∘ x' := by
    simpa [map_mulVec, funext_iff, smul_def (A := BPlus)] using congrArg (frobEnd ∘ ·) ha
  have h_x' : frobEnd ∘ ainfToBPlus ∘ x' = ((v : Ainf) * c.E.val ^ h) • ainfToBPlus ∘ x :=
    funext fun i ↦ by simp [hx', smul_def (A := BPlus)]
  -- cancel `v` in `v U F φ(a) = φ(r) v E ^ h x = φ(r) v U y`
  apply hU.mulVec_injective
  simpa [hUF, h_x', hy, smul_mulVec, ← mulVec_mulVec, mulVec_smul, Units.smul_def,
    smul_def (A := BPlus), mul_assoc, mul_left_comm, funext_iff] using h_map

/-- Descent along Frobenius. Let `U` be a period matrix of height `h` with Frobenius factor `v` for
the chart `c` (`IsPeriodMatrix`), and let `f` be a `c.S`-linear map of `A_inf`. Suppose
`U y = E ^ h x` with `x` over `A_inf`, and `U (c.extendToBPlus f ∘ y) = E ^ h w`. Then there are
`x'`, `y'`, `w'`, `f'` satisfying the same two equations with `φ w' = v E ^ h w`, where `φ` is
`frobEnd`. The proof takes `x' = φ⁻¹ (v E ^ h x)` and `f' = φ⁻¹ f φ`. -/
lemma exists_frobenius_preimage {x : d → Ainf} {y w : d → BPlus}
    {f : Ainf →ₗ[c.S] Ainf} (hy : U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x)
    (hw : U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ h • w) :
    ∃ (x' : d → Ainf) (y' w' : d → BPlus) (f' : Ainf →ₗ[c.S] Ainf),
      U *ᵥ y' = c.E.val ^ h • ainfToBPlus ∘ x' ∧
      U *ᵥ c.extendToBPlus f' ∘ y' = c.E.val ^ h • w' ∧
      ∀ i : d, frobEnd (w' i) = (v * c.E.val ^ h) • w i := by
  -- Solve `U y' = E ^ h x'` by `y' = τ ^ (-h) W x'`, which lies over `B⁺` because `φ (W x')` is
  -- divisible by `φ(τ) ^ h`; then apply `φ` to the equation of `w'` and cancel `φ(E) ^ h`.
  obtain ⟨W, hW⟩ := hU.exists_mulVec_mulVec_eq_smul
  obtain ⟨F, F', hF, hF', hUF⟩ := hU.exists_frob
  have φ_inj : Injective (frobEnd : Ainf → Ainf) := frobEnd_bijective.injective
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Ainf → Ainf, ∀ a : Ainf, frobEnd (ψ a) = a :=
    frobEnd_bijective.surjective.hasRightInverse
  let x' : d → Ainf := ψ ∘ (v • c.E.val ^ h • x)
  -- apply `φ` to `U a = r x'` and use `φ U = v U F`
  have h_frob {r : Ainf} {a : d → BPlus} (ha : U *ᵥ a = r • ainfToBPlus ∘ x') :
      F *ᵥ frobEnd ∘ a = frobEnd (ainfToBPlus r) • y :=
    hU.mulVec_frobEnd_eq_smul_of_mulVec_eq_smul hUF
      (fun i ↦ by simp [x', hψ, Units.smul_def, mul_assoc]) hy ha
  obtain ⟨y', hUy'⟩ : ∃ y' : d → BPlus, U *ᵥ y' = c.E.val ^ h • ainfToBPlus ∘ x' :=
    exists_mulVec_eq_smul_of_frobEnd hW hF' h_frob
  let f' : Ainf →ₗ[c.S] Ainf := frobeniusConj c f φ_inj hψ
  obtain ⟨w', hw'⟩ := hU.extendToBPlus_stable f' y' ⟨_, hUy'⟩
  refine ⟨x', y', w', f', hUy', hw', fun i ↦ ?_⟩
  -- `φ f' = f φ` on `A_inf`, hence on `B⁺` for the extensions
  have h_comm : frobEnd ∘ c.extendToBPlus f' ∘ y' = c.extendToBPlus f ∘ frobEnd ∘ y' :=
    funext fun j ↦ c.frobEnd_extendToBPlus_eq_extendToBPlus_frobEnd_of_comm (fun _ ↦ hψ _) (y' j)
  -- `c.extendToBPlus f` is linear over `c.bicommutant`, which contains the entries of `F` and `φ E`
  have h_hat : F *ᵥ c.extendToBPlus f ∘ frobEnd ∘ y' =
      frobEnd (ainfToBPlus (c.E.val ^ h)) • c.extendToBPlus f ∘ y := by
    have h_φE_mem : ainfToBPlus (frobEnd c.E.val) ^ h ∈ c.bicommutant := by
      simpa using pow_mem (c.frobEnd_mem_bicommutant (c.ainfToBPlus_mem_bicommutant c.E)) h
    simpa [mulVec, dotProduct, hF, h_φE_mem, funext_iff, extendToBPlus_mul] using
      congrArg (c.extendToBPlus f ∘ ·) (h_frob hUy')
  -- apply `φ` to the equation of `w'` and cancel `φ(E) ^ h`, which is nonzero
  have h_φE_ne : frobEnd (ainfToBPlus c.E.val) ^ h ≠ 0 := by
    simp [map_eq_zero_iff _ φ_inj, c.E_ne_zero']
  refine mul_left_cancel₀ h_φE_ne ?_
  calc frobEnd (ainfToBPlus c.E.val) ^ h * frobEnd (w' i)
      = frobEnd ((c.E.val ^ h • w') i) := by simp [smul_def (A := BPlus)]
    _ = (v • U *ᵥ frobEnd (ainfToBPlus (c.E.val ^ h)) • c.extendToBPlus f ∘ y) i := by
      rw [← hw', map_mulVec, h_comm, hUF, smul_mulVec, ← mulVec_mulVec, h_hat]
    _ = frobEnd (ainfToBPlus c.E.val) ^ h * (v * c.E.val ^ h) • w i := by
      simp [hw, mulVec_smul, Units.smul_def, smul_def (A := BPlus), mul_left_comm, mul_assoc]

/-- Let `U` be a period matrix of height `h` with Frobenius factor `v` for the chart `c`
(`IsPeriodMatrix`). A single power `p ^ N` puts into the image of `A_inf` every vector `w` with
`U (c.extendToBPlus f ∘ y) = E ^ h w`, for every `c.S`-linear map `f` of `A_inf` and every `y` over
`BPlus` with `U y = E ^ h x`, `x` over `A_inf`. These vectors lie in `amaxImage` after one power of
`p` and are closed under descent along Frobenius, so `exists_Ainf_eq_of_contraction` applies. -/
lemma exists_ainfToBPlus_eq_pow_mul :
    ∃ N : ℕ, ∀ {x : d → Ainf} {y w : d → BPlus} {f : Ainf →ₗ[c.S] Ainf},
      U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
      U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ h • w →
      ∃ a : d → Ainf, ∀ i : d, ainfToBPlus (a i) = p ^ N * w i := by
  obtain ⟨m, hm⟩ := hU.exists_pow_mul_mem_amaxImage
  obtain ⟨η, hη⟩ : c.E.val ∣ xi := c.associated_E_xi.dvd
  -- `exists_Ainf_eq_of_contraction`: if `V` lies in `amaxImage` and each `a ∈ V` has
  -- `ξ ^ h a = u φ a'` with `a' ∈ V` and a fixed `u`, then `p ^ (h + 1) V` lies over `Ainf`
  let V : Set BPlus := {a | ∃ (x : d → Ainf) (y w : d → BPlus) (f : Ainf →ₗ[c.S] Ainf) (i : d),
    U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x ∧ U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ h • w ∧
      p ^ m * w i = a}
  have hV_int : ∀ a ∈ V, a ∈ amaxImage := by
    rintro _ ⟨x, y, w, f, i, hy, hw, rfl⟩
    exact hm hy hw i
  have hV_desc : ∀ a ∈ V, ∃ a' ∈ V, xi ^ h • a = (η ^ h * ↑v⁻¹ : Ainf) • frobEnd a' := by
    rintro _ ⟨x, y, w, f, i, hy, hw, rfl⟩
    obtain ⟨x', y', w', f', hy', hw', hφ⟩ := hU.exists_frobenius_preimage hy hw
    refine ⟨p ^ m * w' i, ⟨x', y', w', f', i, hy', hw', rfl⟩, ?_⟩
    -- `φ w' = v E ^ h w` and `ξ = E η`
    simp [hφ, hη, smul_smul, mul_comm _ η, mul_pow, mul_assoc]
  refine ⟨h + 1 + m, fun {x y w f} hy hw ↦ ?_⟩
  have h_lift (i : d) : ∃ a : Ainf, ainfToBPlus a = p ^ (h + 1) * (p ^ m * w i) :=
    exists_Ainf_eq_of_contraction V h _ hV_int hV_desc _ ⟨x, y, w, f, i, hy, hw, rfl⟩
  choose a ha using h_lift
  exact ⟨a, fun i ↦ by rw [ha, pow_add _ _ m, mul_assoc]⟩

set_option synthInstance.maxHeartbeats 40000 in
/-- Let `U` over `B⁺` be a period matrix of height `h` with Frobenius factor `v`. The `x` over
`A_inf` for which `U y = E ^ h x` has a solution `y` with entries in `S_B` (`c.bicommutant`) form
an `S`-module spanned by the columns of a square matrix `Q` over `A_inf`; moreover `U Z = E ^ h Q`
for a matrix `Z` with entries in `S_B`. -/
lemma exists_spanning_matrix :
    ∃ (Q : Matrix d d Ainf) (Z : Matrix d d BPlus),
      (∀ i j : d, Z i j ∈ c.bicommutant) ∧
      U * Z = c.E.val ^ h • Q.map ainfToBPlus ∧
      ∀ (x : d → Ainf) (y : d → BPlus),
        (∀ i : d, y i ∈ c.bicommutant) →
        U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
        ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x := by
  let g : (d → Ainf) →ₗ[Ainf] d → BPlus := c.E.val ^ h • (Algebra.linearMap Ainf BPlus).compLeft d
  let P : Submodule c.S (d → Ainf) :=
    (mulVecBilin ℕ _ U ∘ₗ c.bicommutant.val.toLinearMap.compLeft d).range.comap
      (g.restrictScalars _)
  -- each member `j` of `P` has a solution `y j` over `S_B` of `U (y j) = E ^ h j`
  have h_sol : ∀ j : P, ∃ y : d → c.bicommutant, U *ᵥ Subtype.val ∘ y = g j := P.coe_mem
  choose y hy using h_sol
  -- members of `P` and their solutions `y` have the same `Ainf`-relations
  have h_rel {b : Finset P} {a : b → Ainf} :
      ∑ j : b, a j • Subtype.val ∘ y j = 0 ↔ ∑ j : b, a j • ((j : P) : d → Ainf) = 0 := by
    have hg : Injective g := fun _ _ ↦ by simp [g, smul_def, funext_iff, c.E_ne_zero']
    rw [← hU.mulVec_injective.eq_iff, ← g.map_eq_zero_iff hg]
    simp [hy, mulVec_sum, mulVec_smul]
  -- the coordinates `c.extendedCoord i` bound the rank of `P` by `card d`
  have h_rank : Module.rank c.S P ≤ card d := rank_le_card_of_sum_smul_eq_zero_iff y h_rel
  -- `z` is injective on `P / p P` since `p` does not divide `z` and is invertible in `S_B`
  have h_sat_P (a b : P) (hab : c.z • a = (p : c.S) • b) : ∃ w : P, a = (p : c.S) • w := by
    obtain ⟨u, hu, hup⟩ := c.exists_bicommutant_mul_p_eq_one
    obtain ⟨w, yw, hwy, haw⟩ := TauCeti.exists_eq_smul_of_mem_subalgebra_of_smul_eq_smul
      (c := ainfToBPlus (c.E.val ^ h)) (z := c.z) (p := (p : c.S)) hu (by rwa [map_natCast])
      (fun _ _ h' ↦ by
        rw [map_natCast] at h' ⊢; exact (prime_p.dvd_or_dvd ⟨_, h'⟩).resolve_left c.not_p_dvd_z)
      (by rw [algebraMap_smul]; exact hy a) (congrArg Subtype.val hab)
    exact ⟨⟨w, yw, by rw [algebraMap_smul] at hwy; exact hwy⟩, Subtype.ext haw⟩
  -- `P` is also `(p, z)`-adically separated, `p`-torsion free and of bounded rank, hence free
  -- over the complete ring `c.S`
  have h_torsion : ∀ a : P, (p : c.S) • a = 0 → (p : c.S) = 0 ∨ a = 0 := by simp
  obtain ⟨⟨κ, b⟩, -⟩ : Module.Free c.S P ∧ Module.Finite c.S P :=
    free_finite_of_rank_le rfl
      (IsHausdorff.of_injective c.maxIdeal P.subtype P.injective_subtype)
      h_sat_P (card d) h_rank h_torsion
  obtain ⟨Q, Z, hZ, hUZ, hQ⟩ := b.exists_spanning_matrix_of_mulVec_eq_smul
    (c := ainfToBPlus (c.E.val ^ h)) h_rank fun k ↦ ⟨y (b k), by rw [algebraMap_smul]; exact hy _⟩
  exact ⟨Q, Z, hZ, by rwa [algebraMap_smul] at hUZ,
    fun x y₀ hy₀ hx ↦ hQ x ⟨fun i ↦ ⟨y₀ i, hy₀ i⟩, hx⟩⟩

omit [Fintype d] [DecidableEq d] hU in
/-- If `u * p = 1` in `B⁺` and `p ^ k * (u ^ (m + k) * ainfToBPlus t)` lies in `amaxImage`,
then `p ^ m` divides `t` in `Amax`, so `t` lies in `(p, ξ) ^ m` in `A_inf`. -/
private lemma mem_span_pow_of_p_pow_mul_mem_amaxImage {m k : ℕ} {u : BPlus}
    (hup : u * p = 1) {t : Ainf}
    (ht : (p : BPlus) ^ k * (u ^ (m + k) * ainfToBPlus t) ∈ amaxImage) :
    t ∈ span {(p : Ainf), xi} ^ m := by
  obtain ⟨a, ha⟩ := ht
  -- multiply `ha` by `p ^ m`: as `u p = 1`, the image of `p ^ m a` in `B⁺` is that of `t`
  have h_t : ainfToBPlus t =
      (p : BPlus) ^ m * (IsScalarTower.toAlgHom Ainf Amax BPlus).toRingHom a := by
    rw [ha]
    simp [← pow_add, ← mul_assoc, ← mul_pow, hup, mul_comm _ u]
  refine mem_span_pow_of_p_pow_dvd ⟨a, injective_Amax_BPlus ?_⟩
  change ainfToBPlus t = (IsScalarTower.toAlgHom Ainf Amax BPlus).toRingHom ((p : Amax) ^ m * a)
  rwa [map_mul, map_pow, map_natCast]

section Spanning

-- `Q` spans the solutions over `c.bicommutant`: every `x` over `A_inf` with `U y = E ^ h x` for
-- some `y` over `c.bicommutant` is `Q s` with `s` over `c.S`
variable {Q : Matrix d d Ainf}
  (hQ : ∀ (x : d → Ainf) (y : d → BPlus),
    (∀ i : d, y i ∈ c.bicommutant) →
    U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
    ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x)
include hQ

/-- For each topological-basis coordinate `i` of the chart `c`, if `U y = E ^ h x` and `Q` spans
the solutions over `c.bicommutant` (`hQ`), then after clearing denominators by `p ^ N` (where `N`
is given by `hN`), the `i`-th coordinate vector `p ^ N • c.extendedCoord i ∘ y` maps under `U` to
`E ^ h • Q s_i` for some `s_i` over `c.S`. -/
private lemma exists_extendedCoord_span
    {x : d → Ainf} {y : d → BPlus} (hy : U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x)
    {N : ℕ} (hN : ∀ {x : d → Ainf} {y w : d → BPlus} {f : Ainf →ₗ[c.S] Ainf},
      U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
      U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ h • w →
      ∃ a : d → Ainf, ∀ i : d, ainfToBPlus (a i) = p ^ N * w i) :
    ∃ s : c.adicBasis.Index → d → c.S, ∀ i : c.adicBasis.Index,
      U *ᵥ (p ^ N • c.extendedCoord i ∘ y) =
        c.E.val ^ h • ainfToBPlus ∘ (Q *ᵥ Subtype.val ∘ s i) := by
  -- the vectors `x' i = p ^ N E ^ (-h) U (c.extendedCoord i ∘ y)` lie over `Ainf`, and in `Q S ^ d`
  have h_stable : ∀ i : c.adicBasis.Index,
      ∃ w : d → BPlus, U *ᵥ c.extendedCoord i ∘ y = c.E.val ^ h • w :=
    fun i ↦ hU.extendToBPlus_stable _ y ⟨ainfToBPlus ∘ x, hy⟩
  choose w hw using h_stable
  have h_int : ∀ i : c.adicBasis.Index,
      ∃ a : d → Ainf, ∀ j : d, ainfToBPlus (a j) = p ^ N * w i j :=
    fun i ↦ hN hy (hw i)
  choose x' hx' using h_int
  have hx'_eq (i : c.adicBasis.Index) :
      U *ᵥ (p ^ N • c.extendedCoord i ∘ y) = c.E.val ^ h • ainfToBPlus ∘ x' i := by
    have h_vec : p ^ N • w i = ainfToBPlus ∘ x' i := funext fun j ↦ by simp [hx']
    rw [mulVec_smul, hw, smul_comm, h_vec]
  have h_span : ∀ i : c.adicBasis.Index, ∃ s : d → c.S, Q *ᵥ Subtype.val ∘ s = x' i :=
    fun i ↦ hQ (x' i) _ (fun _ ↦ nsmul_mem (c.extendedCoord_mem_bicommutant i _) _) (hx'_eq i)
  choose s hs using h_span
  exact ⟨s, fun i ↦ by rw [hx'_eq i, hs i]⟩

/-- The approximation step of `dvd_dotProduct_of_spanning`. Let `U` be a period matrix of height `h`
with Frobenius factor `v` for `c` (`IsPeriodMatrix`). Let `Q` over `A_inf` be such that every `x`
with `U y = E ^ h x` for some `y` over `S_B = c.bicommutant` equals `Q s` with `s` over `c.S`. Let
`U y = E ^ h x` with `x` over `A_inf` and `y` over `BPlus`, and let `l Q = δ g` over `A_inf`. Then
for some `N` and every `m`, some `z` has `l · (p ^ N x) - δ z` in the ideal `(p, ξ) ^ m` of
`A_inf`. -/
lemma exists_dotProduct_pow_smul_sub_mul_mem_span_pow
    (x : d → Ainf) (y : d → BPlus) (hy : U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x) (δ : Ainf)
    (l g : d → Ainf) (hl : l ᵥ* Q = δ • g) :
    ∃ N : ℕ, ∀ m : ℕ, ∃ z : Ainf, l ⬝ᵥ p ^ N • x - δ * z ∈ span {(p : Ainf), xi} ^ m := by
  obtain ⟨u, -, hup⟩ := c.exists_bicommutant_mul_p_eq_one
  obtain ⟨N, hN⟩ := hU.exists_ainfToBPlus_eq_pow_mul
  obtain ⟨k, hk⟩ :=
    exists_p_pow_mul_mem_amaxImage U h (dvd_of_mul_right_dvd c.associated_E_mul_tau_mu.dvd)
  obtain ⟨s, hs⟩ := hU.exists_extendedCoord_span hQ hy hN
  refine ⟨N, fun m ↦ ?_⟩
  -- expand `y` in the topological basis up to `p ^ (m + k)`
  obtain ⟨G, hG⟩ : ∃ G : Finset c.adicBasis.Index, ∀ i : d, ∃ r ∈ amaxImage,
      y i - ∑ j ∈ G, c.adicBasis.b j • c.extendedCoord j (y i) = p ^ (m + k) * r :=
    (Filter.eventually_all.mpr fun j ↦ c.eventually_approx_sum_extendedCoord (y j) (m + k)).exists
  choose r hr hyr using hG
  refine ⟨g ⬝ᵥ ∑ j ∈ G, c.adicBasis.b j • Subtype.val ∘ s j, ?_⟩
  -- as `δ g = l Q`, the difference is `l · t` for the error vector `t`
  rw [← smul_eq_mul, ← smul_dotProduct, ← hl, ← dotProduct_mulVec, ← dotProduct_sub]
  set t : d → Ainf := p ^ N • x - Q *ᵥ ∑ j ∈ G, c.adicBasis.b j • Subtype.val ∘ s j with ht
  change l ⬝ᵥ t ∈ span {(p : Ainf), xi} ^ m
  -- the error `t`, divided by `p ^ (m + k)`, has an integral solution; `hk` loses `p ^ k`, so
  -- `p ^ m` divides `t` in `Amax`, which puts `t` in `(p, ξ) ^ m` (`mem_span_pow_of_p_pow_dvd`)
  have h_error :
      U *ᵥ (p ^ N • u ^ (m + k) • (y - ∑ j ∈ G, c.adicBasis.b j • c.extendedCoord j ∘ y)) =
        c.E.val ^ h • u ^ (m + k) • ainfToBPlus ∘ t := by
    have h_coord (j : c.adicBasis.Index) :
        p ^ N • (U *ᵥ c.extendedCoord j ∘ y) =
          c.E.val ^ h • ainfToBPlus ∘ (Q *ᵥ Subtype.val ∘ s j) := by
      simpa only [mulVec_smul] using hs j
    rw [mulVec_smul, mulVec_smul, mulVec_sub, smul_comm (p ^ N) (u ^ (m + k))]
    simp [ht, hy, h_coord, G.mul_sum, G.smul_sum, smul_comm (c.E.val ^ h), smul_comm (p ^ N),
      ← smul_def, mulVec_smul, mulVec_sum, smul_sub, funext_iff]
  -- entry by entry, it suffices that `p ^ m` divides `t i` in `Amax`
  have h_mem (j : d) :
      (u ^ (m + k) • (y - ∑ i ∈ G, c.adicBasis.b i • c.extendedCoord i ∘ y)) j ∈ amaxImage := by
    simp [hyr, hr, hup, ← mul_assoc, ← mul_pow]
  refine sum_mem fun i _ ↦ mul_mem_left _ _
    (mem_span_pow_of_p_pow_mul_mem_amaxImage hup (hk h_error (fun j ↦ nsmul_mem (h_mem j) _) i))

/-- Let `U` be a period matrix of height `h` (`hU`), and let `Q` span the solutions over
`c.bicommutant` (`hQ`): every `x` over `A_inf` with `U y = E ^ h x` for some `y` over
`c.bicommutant` is `Q s` with `s` over `c.S`. Let `U y = E ^ h x` with `y` over `B⁺` only. If `δ`,
not divisible by `p`, divides the row `l Q` (`l Q = δ g`), then `δ` divides `l · x`. -/
lemma dvd_dotProduct_of_spanning
    (x : d → Ainf) (y : d → BPlus) (hy : U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x) (δ : Ainf)
    (l g : d → Ainf) (hδ : ¬↑p ∣ δ) (hl : l ᵥ* Q = δ • g) :
    δ ∣ l ⬝ᵥ x := by
  -- `δ` divides `l · (p ^ N x)` as the ideal of `δ` is closed for the `(p, ξ)`-adic topology
  -- (`dvd_of_forall_exists_sub_mem_span_pow`); `p ∤ δ` then removes `p ^ N`.
  obtain ⟨N, h_approx⟩ := hU.exists_dotProduct_pow_smul_sub_mul_mem_span_pow hQ x y hy δ l g hl
  have h_dvd := dvd_of_forall_exists_sub_mem_span_pow
    prime_p.not_isUnit prime_xi.not_isUnit hδ h_approx
  rw [dotProduct_smul, nsmul_eq_mul, Nat.cast_pow] at h_dvd
  exact dvd_of_dvd_prime_pow_mul prime_p hδ h_dvd

end Spanning

/-- Every period matrix `U` has a basis `Q`, `Z` in the sense of `New.Lift.Chart.IsPeriodBasis`:
the nonsingular `Q` over `A_inf` spans the `x` with `U y = E ^ h x` solvable over `c.bicommutant`,
and `U Z = E ^ h Q`. -/
lemma exists_basis :
    ∃ (Q : Matrix d d Ainf) (Z : Matrix d d BPlus), c.IsPeriodBasis U h Q Z := by
  obtain ⟨Q, Z, hZ, hUZ, hQ⟩ := hU.exists_spanning_matrix
  have h_dvd := hU.dvd_dotProduct_of_spanning hQ
  refine ⟨Q, Z, ⟨?_, hZ, hUZ, hQ, h_dvd⟩⟩
  -- if `l Q = 0`, every power of `z` divides `τ ^ h l x`, for all `x`; only `0` is divisible by
  -- all powers of `z`, so `l = 0`
  obtain ⟨W, hW⟩ := hU.exists_mulVec_mulVec_eq_smul
  have := (isAdicComplete_span_singleton (a := c.z.val) c.not_isUnit_z).toIsHausdorff
  refine det_ne_zero_of_forall_pow_dvd (z := c.z.val) (pow_ne_zero h tau_ne_zero)
    fun l hl x n ↦ h_dvd (tau ^ h • x) (W *ᵥ ainfToBPlus ∘ x) ?_ (c.z.val ^ n) l 0
      (c.not_p_dvd_z ∘ prime_p.dvd_of_dvd_pow) (by simp [hl])
  simp [hW, smul_def, mul_pow, mul_assoc, funext_iff]

end IsPeriodMatrix

end Chart

end New.Lift

end PeriodMatrixBasis

/-!
## Period matrices of crystalline lattices with bounded jumps

`ρ` is a representation of `Γ` on a free `ℤ_p`-module with basis `e` (matrices
`New.Period.repMatrix ρ e g`), `𝒥.toGp` maps `Γ` onto an open subgroup of `Gal(ℚ̄_p/ℚ_p)`, and `c`
is a chart for it (`hc : IsChartOf c 𝒥.toGp`). Here `Bmax = BPlus [1/μ]`, `BdRPlus ⊂ BdR` with
`t = tUnit`, `hodgeMatrix P k = P diag (t ^ k i)`, `hodgeFil s` is the filtration `t ^ s BdRPlus`,
and the prime `p` is fixed by the instance `[ThePrime p]`.
-/

namespace New.Lift.Chart

open Period Module Function Algebra Matrix RingHom BdRPlus algebraMap Basis MulSemiringAction

variable {p : ℕ} [ThePrime p] {T Γ ι : Type} [AddCommGroup T] [Module ℤ_[p] T] [Group Γ] [Fintype ι]
  [DecidableEq ι] [𝒥 : OverGp Γ p] {ρ : Representation ℤ_[p] Γ T} (a b : ℕ) {c : Chart}

/-- The columns of `M` are the coordinates, in the basis `e`, of vectors of `B ⊗ T` fixed by `Γ`:
`ρ(g) * g M = M`, where `ρ(g)` is the matrix of `ρ g` in `e` and `g` acts on entries through
`toGp`. -/
def _root_.New.Period.HasInvariantColumns (ρ : Representation ℤ_[p] Γ T) (e : Basis ι ℤ_[p] T)
    {B : Type} [Semiring B] [Algebra ℤ_[p] B] [SMul (Gp p) B] (M : Matrix ι ι B) : Prop :=
  ∀ g : Γ, (repMatrix ρ e g).map (algebraMap ℤ_[p] B) * M.map (toGp g • ·) = M

/-- Matrices over `BPlus` as matrices over `Bmax`, entry by entry. -/
noncomputable def matrixIncl : Matrix ι ι BPlus →ₐ[BPlus] Matrix ι ι Bmax :=
  (ofId BPlus Bmax).mapMatrix

@[simp]
lemma matrixIncl_apply (U : Matrix ι ι BPlus) : matrixIncl U = U.map (algebraMap BPlus Bmax) :=
  rfl

/-- Matrices over `BPlus` are determined by their images over `Bmax`. -/
lemma matrixIncl_injective : Injective (matrixIncl (ι := ι)) :=
  map_injective injective_BPlus_Bmax

/-- `U` over `BPlus` is the period matrix of `ρ` in the basis `e` made from the matrix `M` over
`Bmax` with invariant columns by the factor `(E τ) ^ a`. Here `v` is the unit `μ / (E τ)`. Its
height is `a + b` and its Frobenius factor is `v ^ a`. -/
structure IsPeriodMatrixOf (ρ : Representation ℤ_[p] Γ T) (a b : ℕ) (c : Chart)
    (e : Basis ι ℤ_[p] T) (M : Matrix ι ι Bmax) (U : Matrix ι ι BPlus) (v : Ainfˣ) : Prop where
  /-- The columns of `M` are invariant vectors. -/
  hasInvariantColumns : HasInvariantColumns ρ e M
  /-- The unit `v` is `μ / (E τ)`. -/
  E_mul_tau_mul : c.E * tau * v.val = mu
  /-- `U` is a period matrix of height `a + b` with Frobenius factor `v ^ a`. -/
  isPeriodMatrix : c.IsPeriodMatrix U (a + b) (v ^ a)
  /-- `U = (E τ) ^ a M` over `Bmax`. -/
  map_eq_smul : matrixIncl U = (c.E * tau) ^ a • M

/-- The action of an element of `FrobGal` on matrices over `Bmax`, entry by entry; `(.ofAdd n, 1)`
acts as `φ ^ n` and `(1, g)` as `g` in `Gal(ℚ̄_p/ℚ_p)`. -/
noncomputable abbrev _root_.New.Period.matrixAction (m : FrobGal) :
    Matrix ι ι Bmax →+* Matrix ι ι Bmax :=
  (MulSemiringAction.toRingHom FrobGal Bmax m).mapMatrix

/-- The twist `φ ^ n M` of an invertible matrix over `Bmax` by a power of Frobenius. -/
noncomputable abbrev _root_.New.Period.frobTwist (n : ℕ) (M : GL ι Bmax) : GL ι Bmax :=
  Units.map (matrixAction (.ofAdd n, 1)).toMonoidHom M

/-- A crystalline `ρ` (`Bmax ⊗ T` has a `Bmax`-basis of `Γ`-invariant vectors) has an invertible
matrix over `Bmax` with invariant columns. -/
lemma _root_.New.Period.IsCrystalline.exists_hasInvariantColumns (h : IsCrystalline ρ)
    (e : Basis ι ℤ_[p] T) : ∃ M : GL ι Bmax, HasInvariantColumns ρ e M.val := by
  -- `M` holds the coordinates, in the basis `e`, of a basis of invariant vectors.
  obtain ⟨s, u, hu⟩ := h.exists_basis le_top
  let u' : Basis ι Bmax (TensorProduct ℤ_[p] Bmax T) := u.reindex (u.indexEquiv (e.baseChange Bmax))
  have hu' (g : Γ) (i : ι) : tensorAction Bmax (toGp g) (ρ g) (u' i) = u' i := by
    simpa [u'] using hu _ g
  let : Invertible ((e.baseChange Bmax).toMatrix u') := (e.baseChange Bmax).invertibleToMatrix u'
  exact ⟨unitOfInvertible ((e.baseChange Bmax).toMatrix u'), fun g ↦ ext_col fun i ↦
    (equivFun_tensorAction ρ e g (u' i)).symm.trans
      (congrArg (e.baseChange Bmax).equivFun (hu' g i))⟩

section InvariantColumns

variable {e : Basis ι ℤ_[p] T}

/-- Frobenius commutes with the Galois action, so `φ ^ n M` has invariant columns if `M` has. -/
lemma _root_.New.Period.HasInvariantColumns.frobTwist {M : GL ι Bmax}
    (hM : HasInvariantColumns ρ e M.val) (n : ℕ) :
    HasInvariantColumns ρ e (frobTwist n M).val := by
  intro g
  have h_inv : (repMatrix ρ e g).map (↑) * matrixAction (1, toGp g) M.val = M.val := hM g
  change (repMatrix ρ e g).map (↑) * matrixAction (1, toGp g) (Period.frobTwist n M).val =
    (Period.frobTwist n M).val
  refine .trans ?_ (congrArg (matrixAction (.ofAdd n, 1)) h_inv)
  simp [comp_def, smul_smul]

/-- An invertible matrix `M` over `Bmax` with invariant columns has a Hodge frame
`M Y = W diag (t ^ k i)` with `Y` fixed by `Γ`, and this product has invariant columns. -/
lemma _root_.New.Period.HasInvariantColumns.exists_hodge_frame {M : GL ι Bmax}
    (hM : HasInvariantColumns ρ e M.val) :
    ∃ (Y : SpecialLinearGroup ι (PadicAlgCl p)) (W : GL ι BdRPlus) (k : ι → ℤ),
      (∀ g : Γ, Y.val.map (toGp g) = Y.val) ∧
      M.val.map (algebraMap Bmax BdR) * Y.val.map (algebraMap (PadicAlgCl p) BdR) =
        hodgeMatrix W.val k ∧
      HasInvariantColumns ρ e (hodgeMatrix W.val k) := by
  have hM_dR : HasInvariantColumns ρ e (M.val.map (algebraMap Bmax BdR)) := fun g ↦ by
    refine .trans ?_ (congrArg (fun X : Matrix ι ι Bmax ↦ X.map (ofId Bmax BdR)) (hM g))
    simp [comp_def]
  obtain ⟨Y, W', k, h_frame⟩ :=
    Period.exists_isHodgeFrame Γ le_top (M.isUnit.map (mapMatrix _)) hM_dR
  obtain ⟨W, rfl⟩ := h_frame.isUnit
  exact ⟨Y, W, k, Filter.eventually_top.mp h_frame.eventually_map_eq, h_frame.mul_map_eq,
    Filter.eventually_top.mp h_frame.eventually_mul_smul_eq⟩

/-- If `W diag (t ^ k i)` has invariant columns, then each `k i` is a Hodge–Tate jump of `ρ`. -/
lemma _root_.New.Period.HasInvariantColumns.jump_ne_zero {W : GL ι BdRPlus} {k : ι → ℤ}
    (hW : HasInvariantColumns ρ e (hodgeMatrix W.val k)) (i : ι) :
    jump ρ (ofId ℤ_[p] ℂ_[p]) (k i) ≠ 0 := by
  -- The rows of `θ(W)⁻¹` are Hodge–Tate forms of weights `k`.
  have h_jumps : HasJumps ρ (ofId ℤ_[p] ℂ_[p]) (Finset.univ.val.map k) := by
    refine (hasJumps_of_rows e (.map (thetaBdR : BdRPlus →+* ℂ_[p]) W)⁻¹ k
      (.of_forall fun g ↦ ?_)).1
    exact inv_mul_apply_of_isHodgeTateFrame (isHodgeTateFrame_of_hodgeMatrix (hW g))
  exact (h_jumps (k i)).trans_ne (by simp)

/-- A matrix `B` with `B Q = P diag (t ^ k i)`, `Q` invertible over `BdRPlus` and `s ≤ k i` for all
`i`, has entries in `hodgeFil s`. -/
lemma _root_.New.Period.mem_hodgeFil_of_mul_eq_hodgeMatrix {B : Matrix ι ι BdR} {k : ι → ℤ}
    {s : ℤ} {P : Matrix ι ι BdRPlus} (Q : GL ι BdRPlus) (hk : ∀ i : ι, s ≤ k i)
    (hB : B * Q.val.map (algebraMap BdRPlus BdR) = hodgeMatrix P k) (i l : ι) :
    B i l ∈ hodgeFil s := by
  exact apply_mem_span_singleton_zpow_of_mul_eq_mul_diagonal_zpow (t₀ := tPeriod) rfl hk hB i l

omit [Fintype ι] [DecidableEq ι] in
/-- If all Frobenius twists of `B` have entries in `hodgeFil (-m)`, then `(E τ) ^ m B` lies over
`BPlus`. -/
lemma exists_map_eq_pow_smul (c : Chart) (B : Matrix ι ι Bmax) (m : ℕ)
    (hB : ∀ (n : ℕ) (i l : ι),
      algebraMap Bmax BdR (((.ofAdd n, 1) : FrobGal) • B i l) ∈ hodgeFil (-m)) :
    ∃ C : Matrix ι ι BPlus, C.map (algebraMap BPlus Bmax) = (c.E * tau) ^ m • B := by
  choose C hC using
    fun i l ↦ pow_smul_mem_range_BPlus (B i l) m c.associated_E_mul_tau_mu.dvd' fun n ↦ hB n i l
  exact ⟨of C, ext hC⟩

/-- Let the jumps of `ρ` lie in `[-a, b]` and let `M` be invertible over `Bmax` with invariant
columns. Then `(E τ) ^ a M` and `(E τ) ^ b M⁻¹` lie over `BPlus`. -/
lemma exists_map_eq_pow_smul_of_hasInvariantColumns (c : Chart) {e : Basis ι ℤ_[p] T}
    {M : GL ι Bmax} (hM : HasInvariantColumns ρ e M.val)
    (hab : ∀ k : ℤ, jump ρ (ofId ℤ_[p] ℂ_[p]) k ≠ 0 → -(a : ℤ) ≤ k ∧ k ≤ (b : ℤ)) :
    (∃ U : Matrix ι ι BPlus, matrixIncl U = (c.E * tau) ^ a • M.val) ∧
      ∃ U' : Matrix ι ι BPlus, matrixIncl U' = (c.E * tau) ^ b • M.inv := by
  -- Hodge frames `φ ^ n M * Y n = W n * t ^ k n` for every Frobenius twist; the `k n i` are jumps.
  choose Y W k _ h_hodge h_inv using fun n ↦ (hM.frobTwist n).exists_hodge_frame
  have hk (n : ℕ) (i : ι) : -(a : ℤ) ≤ k n i ∧ k n i ≤ b := hab _ ((h_inv n).jump_ne_zero i)
  refine ⟨c.exists_map_eq_pow_smul _ a fun n ↦ ?_, c.exists_map_eq_pow_smul _ b fun n ↦ ?_⟩
  · exact mem_hodgeFil_of_mul_eq_hodgeMatrix (.map _ (Y n).toGL) (fun i ↦ (hk n i).left) (h_hodge n)
  · -- Invert the frame: `(φ ^ n M)⁻¹ * W n = Y n * t ^ (-k n)`.
    exact GeneralLinearGroup.inv_apply_mem_span_singleton_zpow_of_mul_eq_mul_diagonal_zpow
      (t₀ := tPeriod) (M := (frobTwist n M).map (algebraMap Bmax BdR)) (W := W n)
      (Y := (Y n).val.map (↑)) rfl (fun i ↦ (hk n i).right) (Matrix.map_map ▸ h_hodge n)

/-- Let `c` be a chart for `toGp` (`hc`). An element of `Bmax` fixed by `Γ` comes from
`c.bicommutant`. -/
lemma IsChartOf.exists_mem_bicommutant_of_fixed (hc : IsChartOf c 𝒥.toGp) {b : Bmax}
    (hb : ∀ g : Γ, toGp g • b = b) :
    ∃ s ∈ c.bicommutant, algebraMap BPlus Bmax s = b := by
  -- `p ^ m * b` is a constant `w` in `WittFq c.f`, and `p` has an inverse `u` in `c.bicommutant`;
  -- so `b` is the image of `u ^ m * w`.
  have h_comm : ∀ g : Γ, (1 : Bmax) * toGp g • b = toGp g • (1 : Bmax) * b := by simpa using hb
  obtain ⟨m, w, hw⟩ := exists_pow_mul_eq_wittFq_mul_of_isChartOf hc (b := b) one_ne_zero h_comm
  obtain ⟨u, hu, hup⟩ := c.exists_bicommutant_mul_p_eq_one
  -- the witness is `u ^ m * w`
  refine ⟨_, mul_mem (pow_mem hu m) (ainfToBPlus_mem_bicommutant w), ?_⟩
  have h_pow : (u * p) ^ m • b = b := by rw [hup, one_pow, one_smul]
  simpa [smul_def, mul_pow, hw, ← IsScalarTower.algebraMap_apply, mul_assoc] using h_pow

/-- Let `c` be a chart of `𝒥.toGp : Γ →* G_p` (`hc`), let `M` be invertible over `Bmax` with columns
`Γ`-invariant for `ρ` in the basis `e`, and let `U` over `BPlus` have image `(c.E * tau) ^ a • M` in
`Bmax`. If `U y = E ^ n w` for some `w` over `BPlus`, then `U (c.extendToBPlus f ∘ y) = E ^ n w'`
for some `w'`. Here `c.extendToBPlus f` is the chosen extension to `BPlus` of the `c.S`-linear map
`f` of `A_inf`. -/
lemma IsChartOf.exists_mulVec_extendToBPlus_eq_smul (hc : IsChartOf c 𝒥.toGp) {e : Basis ι ℤ_[p] T}
    {M : GL ι Bmax} {U : Matrix ι ι BPlus}
    (hM : HasInvariantColumns ρ e M.val)
    (hU : matrixIncl U = (c.E * tau) ^ a • M.val) {n : ℕ}
    (f : Ainf →ₗ[c.S] Ainf) {y : ι → BPlus}
    (hy : ∃ w : ι → BPlus, U *ᵥ y = c.E.val ^ n • w) :
    ∃ w : ι → BPlus, U *ᵥ c.extendToBPlus f ∘ y = c.E.val ^ n • w := by
  obtain ⟨Y, W, k, hY, h_hodge, -⟩ := hM.exists_hodge_frame
  -- The rows of `Y⁻¹` lie over the fixed field, so `c.extendToBPlus f` multiplies the `l`-th
  -- coordinate of `Y⁻¹ y` by some `s l` in `BdRPlus`.
  have hY_mem (l i : ι) : Y⁻¹.val l i ∈ localFieldOf Γ := by
    rintro ⟨_, g, rfl⟩
    -- `g` fixes the entries of `Y`, hence also those of its adjugate `Y⁻¹`.
    have h_adj : Y.val.adjugate.map (toGp g) = Y.val.adjugate :=
      ((toGp g).toAlgHom.map_adjugate Y.val).trans (congrArg adjugate (hY g))
    exact congrFun₂ h_adj l i
  choose s hs using fun l ↦ hc.dvd_extendToBPlus (Y⁻¹.val l) (hY_mem l) f y
  -- Divisibility by `E ^ n` in `BPlus` is divisibility by `ξ ^ n` in `BdRPlus`.
  have h_dvd_iff (x : ι → BPlus) : (∃ w : ι → BPlus, x = c.E.val ^ n • w) ↔
      ∀ i : ι, algebraMap Ainf BdRPlus xi ^ n ∣ algebraMap BPlus BdRPlus (x i) := by
    simp [smul_def, ← dvd_def, pi_dvd_iff, ← xi_pow_dvd_iff,
      (c.associated_E_xi.map _).pow_pow.dvd_iff_dvd_left]
  rw [h_dvd_iff] at hy ⊢
  -- As `U = (E τ) ^ a W t ^ k Y⁻¹` over `BdR`, `U (c.extendToBPlus f ∘ y) = W diag(s) W⁻¹ (U y)`.
  have hU_frame : (U.map (algebraMap BPlus BdRPlus)).map (algebraMap BdRPlus BdR) *
        (Y.toGL.map (algebraMap (PadicAlgCl p) BdR)).val = W.val.map (algebraMap BdRPlus BdR) *
        diagonal fun i ↦ algebraMap Ainf BdR ((c.E.val * tau) ^ a) * (tUnit ^ k i).val := by
    rw [Matrix.map_map, show algebraMap BdRPlus BdR ∘ algebraMap BPlus BdRPlus =
      ofId Bmax BdR ∘ algebraMap BPlus Bmax from funext fun _ ↦ by
        simp [← IsScalarTower.algebraMap_apply], ← Matrix.map_map, ← AlgHom.mapMatrix_apply,
      ← matrixIncl_apply, congrArg (ofId Bmax BdR).mapMatrix hU, AlgHom.map_smul_of_tower,
      AlgHom.mapMatrix_apply, Matrix.smul_mul]
    change _ • (M.val.map (algebraMap Bmax BdR) * Y.val.map _) = _
    rw [h_hodge, hodgeMatrix, ← Matrix.mul_smul, ← diagonal_smul]
    congr 2; exact funext fun i ↦ Algebra.smul_def ((c.E.val * tau) ^ a) (tUnit ^ k i).val
  refine fun i ↦ ((algebraMap BPlus BdRPlus).map_mulVec U _ i).symm ▸
    dvd_mulVec_apply_of_mul_eq_mul_diagonal (fun _ _ h ↦ (coe_inj BdRPlus BdR).mp h) hU_frame
      (s := s) (fun l ↦ ?_) (fun l ↦ ((algebraMap BPlus BdRPlus).map_mulVec U y l).symm ▸ hy l) i
  have h := congrArg (algebraMap BdRPlus BdR) (hs l)
  rw [show ((Y.toGL.map _)⁻¹).val = Y⁻¹.val.map _ from by rw [← map_inv, ← map_inv]; rfl]
  simp only [mulVec, dotProduct, map_sum, map_mul, Function.comp_apply, Matrix.map_apply,
    ← IsScalarTower.algebraMap_apply] at h ⊢
  rw [h, mul_comm]

end InvariantColumns

/-- Let `c` be a chart of `𝒥.toGp : Γ → G_p` (`hc`), let `M` over `Bmax` have invariant columns in
the basis `e`, and let `U` over `BPlus` be `(E τ) ^ a M`. Then each `g` that fixes the chart
(`c.FixesThetaZ g`) satisfies `R (g • U) = U` for a matrix `R` over `Ainf` (`r ^ a` times the
matrix of `ρ g`, where `r = E τ / g (E τ)`). -/
private lemma IsChartOf.exists_map_mul_smul_eq (hc : IsChartOf c 𝒥.toGp) {e : Basis ι ℤ_[p] T}
    {M : GL ι Bmax} (hM : HasInvariantColumns ρ e M.val) {U : Matrix ι ι BPlus}
    (hU : matrixIncl U = (c.E * tau) ^ a • M.val) (g : Gp p) (hg : c.FixesThetaZ g) :
    ∃ R : Matrix ι ι Ainf, R.map Chart.ainfToBPlus * g • U = U := by
  have hU_map : U.map (algebraMap BPlus Bmax) =
      algebraMap BPlus Bmax (ainfToBPlus (c.E.val * tau)) ^ a • M.val := by
    rwa [← map_pow, ← map_pow, ← IsScalarTower.algebraMap_apply Ainf BPlus Bmax, algebraMap_smul]
  obtain ⟨g, rfl⟩ := hc g hg
  obtain ⟨r, hr⟩ :=
    (c.associated_smul_E (toGp g)).symm.mul_mul (associated_smul_tau (g := toGp g))
  refine ⟨r.val ^ a • (repMatrix ρ e g).map (algebraMap ℤ_[p] Ainf), ?_⟩
  rw [Matrix.map_smul' _ _ _ (map_mul _), map_pow]
  exact smul_mul_map_eq_of_map_eq_pow_smul injective_BPlus_Bmax
    (gA := toRingHom (Gp p) BPlus (toGp g)) (g := toRingHom (Gp p) Bmax (toGp g))
    (fun _ ↦ by simp) (by
      conv_rhs => rw [← IsScalarTower.algebraMap_apply Ainf BPlus Bmax, ← hr]
      simp [← IsScalarTower.algebraMap_apply Ainf BPlus Bmax])
    hU_map (by rw [Matrix.map_map, Matrix.map_map]; exact hM g)

/-- Let `c` be a chart of `𝒥.toGp : Γ → G_p` (`hc`), let `M` over `Bmax` have invariant columns in
the basis `e`, let `U` over `BPlus` be `(E τ) ^ a M` and let `v = μ / (E τ)`. Then
`φ U = v ^ a • (U * F)` for a matrix `F` with entries in `c.bicommutant` that has a left inverse:
`F` is `(φ E) ^ a` times the transition matrix `M⁻¹ φ M`. -/
private lemma IsChartOf.exists_frob_of_hasInvariantColumns (hc : IsChartOf c 𝒥.toGp)
    {e : Basis ι ℤ_[p] T} {M : GL ι Bmax} (hM : HasInvariantColumns ρ e M.val)
    {U : Matrix ι ι BPlus} (hU : matrixIncl U = (c.E * tau) ^ a • M.val)
    {v : Ainfˣ} (hv : c.E * tau * v = mu) :
    ∃ F F' : Matrix ι ι BPlus, (∀ i j : ι, F i j ∈ c.bicommutant) ∧
      F' * F = 1 ∧ U.map frobEnd = v ^ a • (U * F) := by
  have hU_map : U.map (algebraMap BPlus Bmax) =
      algebraMap BPlus Bmax (ainfToBPlus (c.E.val * tau)) ^ a • M.val := by
    rwa [← map_pow, ← map_pow, ← IsScalarTower.algebraMap_apply Ainf BPlus Bmax, algebraMap_smul]
  obtain ⟨w, hw, hwe⟩ := c.exists_bicommutant_mul_phi_E_eq_one
  obtain ⟨X, X', hXm, hX'm, hX, _, hX'X, _⟩ := exists_transition_matrix_of_mul_map_eq
    injective_BPlus_Bmax (S := c.bicommutant.toSubsemiring)
    (σ := fun g ↦ toRingHom (Gp p) Bmax (toGp g)) hM (hM.frobTwist 1)
    fun _ hb ↦ hc.exists_mem_bicommutant_of_fixed hb
  obtain ⟨F, F', hF, _, hF'F, _, hUφ⟩ := exists_map_eq_pow_smul_mul_of_map_eq_pow_smul
    injective_BPlus_Bmax (φA := frobEnd) (φ := toRingHom FrobGal Bmax (.ofAdd 1, 1))
    (fun _ ↦ by simp [FrobGal.smul_def]) (map_mul ainfToBPlus c.E.val tau ▸ hU_map)
    (by simp [FrobGal.smul_def, ← hv, ← IsScalarTower.algebraMap_apply])
    (c.frobEnd_mem_bicommutant (c.ainfToBPlus_mem_bicommutant c.E)) hw
    (by convert hwe using 2; simp [c.coe_phi_apply]) hXm hX'm hX hX'X (v := ainfToBPlus v.val)
  exact ⟨F, F', hF, hF'F, by
    rw [hUφ, ← map_pow, ← Units.val_pow_eq_pow_val, Units.smul_def, algebraMap_smul]⟩

/-- Let `c` be a chart of `𝒥.toGp : Γ → G_p` (`hc`), let `ρ` be crystalline with Hodge–Tate jumps at
the identity embedding in `[-a, b]`, and let `e` be a `ℤ_p`-basis of `T`. Then there are an
invertible matrix `M` over `Bmax`, whose columns (in the basis `e`) are invariant under
`toGp g ⊗ ρ g` for all `g`, and a unit `v = μ / (E τ)` of `Ainf`. With these, `U = (E τ) ^ a M` is a
period matrix of `ρ` over `BPlus` of height `a + b` with Frobenius factor `v ^ a`
(`IsPeriodMatrixOf`).

This does part of the work usually done by Kisin's theorem on the module attached to a crystalline
lattice: it supplies only a period matrix over `B⁺` for jumps in `[-a, b]`, not the Frobenius-stable
submodule itself. -/
lemma IsChartOf.exists_isPeriodMatrixOf (hc : IsChartOf c 𝒥.toGp) (h : IsCrystalline ρ)
    (e : Basis ι ℤ_[p] T)
    (hab : ∀ k : ℤ, jump ρ (ofId ℤ_[p] ℂ_[p]) k ≠ 0 → -(a : ℤ) ≤ k ∧ k ≤ (b : ℤ)) :
    ∃ (M : GL ι Bmax) (U : Matrix ι ι BPlus) (v : Ainfˣ),
      c.IsPeriodMatrixOf ρ a b e M.val U v := by
  -- Take `M` with invariant columns. Then `U = (E τ) ^ a M` and `U' = (E τ) ^ b M⁻¹` lie over
  -- `BPlus`, and it remains to check the four fields of `IsPeriodMatrix`.
  obtain ⟨v, hv⟩ : ∃ v : Ainfˣ, c.E * tau * v = mu := c.associated_E_mul_tau_mu
  obtain ⟨M, hM⟩ := h.exists_hasInvariantColumns e
  obtain ⟨⟨U, hU⟩, U', hU'⟩ :
      (∃ U : Matrix ι ι BPlus, matrixIncl U = (c.E * tau) ^ a • M.val) ∧
        ∃ U' : Matrix ι ι BPlus, matrixIncl U' = (c.E * tau) ^ b • M.inv :=
    c.exists_map_eq_pow_smul_of_hasInvariantColumns a b hM hab
  -- The four fields of `IsPeriodMatrix`, then those of `IsPeriodMatrixOf`.
  have h_exists_inv : ∃ W : Matrix ι ι BPlus, U * W = (c.E * tau) ^ (a + b) • 1 :=
    ⟨U', matrixIncl_injective <| by
      simp [-matrixIncl_apply, hU, hU', pow_add, mul_comm, smul_smul, AlgHom.map_smul_of_tower]⟩
  exact ⟨M, U, v,
    { hasInvariantColumns := hM
      E_mul_tau_mul := hv
      isPeriodMatrix :=
        { exists_mul_eq_smul_one := h_exists_inv
          exists_frob := IsChartOf.exists_frob_of_hasInvariantColumns a hc hM hU hv
          exists_gal := IsChartOf.exists_map_mul_smul_eq a hc hM hU
          extendToBPlus_stable := fun f y ↦ hc.exists_mulVec_extendToBPlus_eq_smul a hM hU f }
      map_eq_smul := hU }⟩

end New.Lift.Chart
