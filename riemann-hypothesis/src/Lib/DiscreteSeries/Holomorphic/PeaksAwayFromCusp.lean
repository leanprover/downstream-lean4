module

import TauCeti.Algebra.Star.Pi
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Complex.UpperHalfPlane.Schwarz
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.TransvectionFactorization.Basic
public import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular
public import Lib.Weil.DualPair.HolomorphicData
import Lib.Adelic.Unitary.RationalPoints
import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors

/-!
# The peaks of a bounded holomorphic form lie away from the cusps

`(V.move g).firstMinimum` is the length of a shortest vector of the lattice at g, cut off at 1. It
is small deep in a cusp.

* `New.Rows.IsPeak`: a peak of a bounded function F is a point where |F| exceeds half of its
  supremum. At a peak x, |F| is at most 2|F(x)| everywhere and F(x) ≠ 0. A point where |F| is at
  least |F(x)| is again a peak.
* `New.Rows.exists_isPeak`: a bounded nonzero function has a peak.
* `New.Rows.IsPeak.le_firstMinimum`: let the order put the signs +1 first, and let F be a bounded
  form, holomorphic of a weight with gap 1 and entries in [-A, A] where A ≥ 2, and of a level
  p = -p̄ with im (Φ w p) in (0, A'] where A' ≥ 1. At every peak g of F the first minimum is at
  least (A A')^(-1/2).

A short lattice vector v is isotropic, and the transvection 1 - p v v^* J fixes F(g ·).
For im z > -1, the transvection n(z) = 1 - p z v v^* J factors as h b, with h preserving J and
b triangular.
The factorization also bounds b^u and shows that it tends to 0 as im z → ∞
(`New.Rows.exists_unitary_mul_triangular_upperHalfPlane`). So z ↦ F(g n(z))
extends to a bounded holomorphic function of period 1 on im z > -1 that vanishes at i∞, and the
Schwarz lemma makes F(g) too small for a peak (`New.Rows.norm_le_of_transvection_invariant`). The
parameter is shifted by i, so that the half plane im z > -1 becomes the upper half plane and z = 0
becomes i.

Notions from other files:
* `New.IsPosFirstOrder`: The order o has distinct values and puts every index of sign +1 before
  every index of sign −1.
* `New.Rows.IsAdelicHol`: For every adelic g, some φ is analytic at all products h b (h preserving
  diag(s), b invertible and triangular for o, at each infinite place) and φ(h b) = b^u F(g·(h,1))
  (`New.IsHolOfWeight`).
* `New.HasHolGap`: The condition on signs ε, integer vector w and natural number γ that
  w_i + γ ≤ w_j whenever ε_i = +1 and ε_j = −1.
* `New.Space`: A hermitian space with a point: a matrix J over E and x in GL_n(𝔸) with xᴴJx equal to
  diag(s) at the infinite places and 1 at the finite places. `V.vecAtPoint y` is the adelic vector
  x⁻¹y, and `V.move g` is the space (J, xg).
* `New.Rows.rapidOfLevel`: The functions F that are continuous, left invariant under the rational
  points of V and right invariant under the principal level K(a), and that decay rapidly (members of
  `V.rapidFunctions`).

## Relation to the literature

Known result: Siegel's argument that a cusp form is large only away from the cusps. Here it is
proved for unitary groups over a CM field, for scalar functions of vector-valued weight and for
bounded forms, with half the supremum in place of an attained maximum. The distance from the cusp is
measured by the first minimum of the lattice, bounded below explicitly in weight and level. Source:
C. Poor, D. Yuen, Linear dependence among Siegel modular forms, Math. Ann. 318 (2000) 205-234, Thm
1.3; M. Eichler, Math. Ann. 213 (1975) 281-291; for the factorisation, Gill, Golub, Murray,
Saunders, Math. Comp. 28 (1974) 505-535.
-/

@[expose] public section

open NumberField Matrix Real Finset UpperHalfPlane Function Prod ComplexConjugate New Space G
  Norms.L2Operator

namespace New.Rows

/-- The complex unitary transvection with parameter `-t` is the identity minus the rank-one term
`t • v v^* Q`. -/
private lemma unitaryTransvection_neg_eq_sub_rankOne {n : Type} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℂ) (v : n → ℂ) (t : ℂ) :
    Q.unitaryTransvection (starRingEnd ℂ) v (-t) = 1 - t • vecMulVec v (star v) * Q := by
  simp [unitaryTransvection_def, TauCeti.starRingEnd_comp_eq_star, vecMulVec_mul, sub_eq_add_neg]

/-- Let `o` be injective and put the signs `1` of `J = diag s` first, let the weight `u` have gap
`1` (`u i + 1 ≤ u j` whenever `s i = 1` and `s j = -1`) and size at most `B ≥ 2`, and let `v` be
isotropic. If `y - η = 1 - re t |v|²` with `1 < y` and `0 < η ≤ 1 / 2`, then `1 - t v v^* J = h b`
with `h` in `USign s` (preserving `diag s`), `b` invertible and triangular for `o`
(`IsBorelMatrix`), and `|b ^ u| ≤ exp (2 B η) / √y` (here `b ^ u` is `diagChar u b`, the product of
the `b k k ^ u k`). -/
lemma exists_unitary_mul_triangular {n : Type} [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} {o u : n → ℤ} {B η y : ℝ} {v : n → ℂ} {t : ℂ} (ho : IsPosFirstOrder s o)
    (hu : HasHolGap s u 1) (hB : ∀ i : n, |(u i : ℝ)| ≤ B) (hB₂ : 2 ≤ B)
    (hv : star v ⬝ᵥ signMatrix s *ᵥ v = 0) (ht : y - η = 1 - t.re * ∑ i : n, ‖v i‖ ^ 2) (hy : 1 < y)
    (hη : 0 < η) (hη' : η ≤ 2⁻¹) :
    ∃ (h : USign s) (b : Matrix n n ℂ), IsBorelMatrix o b ∧
      1 - t • vecMulVec v (star v) * signMatrix s = h * b ∧
      ‖diagChar u b‖ ≤ Real.exp (2 * B * η) / √y := by
  -- Complete squares; then bound the product of the diagonal entries, raised to the weights.
  -- The leading minors of the Gram matrix, divided by those of `J`, move from `1` to `y - η`, the
  -- value at the last sign `+1`, and back to `1`.
  obtain ⟨h, b, hb_tri, hb_det, h_eq, h_norm⟩ :=
    TauCeti.exists_unitaryTransvection_eq_unitaryGroupOf_mul_blockTriangular_norm_prod_zpow_le
      ho.1 ho.2 (fun i j hi hj ↦ by simpa using hu i j hi hj) hB (by linarith) hv ht hy.le hη.le hη'
  refine ⟨h, b, ⟨hb_tri, hb_det⟩, ?_, h_norm⟩
  simpa only [unitaryTransvection_neg_eq_sub_rankOne, signMatrix] using h_eq

/-- Two transvections `1 - a y y^* J`, `1 - c y y^* J` along one vector `y` isotropic for
`J = diag s` (`signMatrix s`) multiply by adding their parameters. -/
lemma transvection_mul {n : Type} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {y : n → ℂ}
    (a c : ℂ) (iso : star y ⬝ᵥ signMatrix s *ᵥ y = 0) :
    (1 - a • vecMulVec y (star y) * signMatrix s) * (1 - c • vecMulVec y (star y) * signMatrix s) =
      1 - (a + c) • vecMulVec y (star y) * signMatrix s := by
  simpa only [← neg_add, unitaryTransvection_neg_eq_sub_rankOne] using
    unitaryTransvection_mul_unitaryTransvection (σ := starRingEnd ℂ) iso (-a) (-c)

/-- The factorisation `exists_unitary_mul_triangular` along the upper half plane. Let the signs `1`
of `J = diag s` come first in `o`, let the weight `u` have gap `1` and size at most `B ≥ 2` and let
`v` be isotropic. For purely imaginary `a` with `η = im a |v|²` in `(0, 1 / 2]`, the matrix
`1 - a (z - i) v v^* J` is `h b` (`h` preserves `J`, `b` is triangular for `o`) with
`|b ^ u| ≤ exp (2 B η) / √(1 + im z η)`. -/
lemma exists_unitary_mul_triangular_upperHalfPlane {n : Type} [Fintype n] [DecidableEq n]
    {s : n → ℤˣ} {o u : n → ℤ} {B η : ℝ} {v : n → ℂ} {a : ℂ}
    (ho : IsPosFirstOrder s o) (hu : HasHolGap s u 1) (hB : ∀ i : n, |(u i : ℝ)| ≤ B) (hB₂ : 2 ≤ B)
    (hv : star v ⬝ᵥ signMatrix s *ᵥ v = 0) (ha : a.re = 0)
    (hη_eq : η = a.im * ∑ i : n, ‖v i‖ ^ 2) (hη : 0 < η) (hη' : η ≤ 2⁻¹) (z : ℍ) :
    ∃ (h : USign s) (b : Matrix n n ℂ), IsBorelMatrix o b ∧
      1 - (a * (z - .I)) • vecMulVec v (star v) * signMatrix s = h * b ∧
      ‖diagChar u b‖ ≤ Real.exp (2 * B * η) / √(1 + z.im * η) := by
  have h_re : 1 + z.im * η - η = 1 - (a * (z - .I)).re * ∑ i : n, ‖v i‖ ^ 2 := by
    simp [ha, hη_eq, mul_sub]
    ring
  exact exists_unitary_mul_triangular ho hu hB hB₂ hv h_re
    (lt_add_of_pos_right 1 (mul_pos z.im_pos hη)) hη hη'

/-- The Schwarz lemma at the cusp: a holomorphic function on the upper half plane of period `1`
that vanishes at `i∞` and is bounded by `M` is at most `M exp (-2 π)` at `i`. -/
lemma norm_I_le_of_periodic {f : ℍ → ℂ} {M : ℝ} (f_per : Periodic (f ∘ ofComplex) 1)
    (f_hol : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f)
    (f_zero : IsZeroAtImInfty f) (f_bdd : ∀ z : ℍ, ‖f z‖ ≤ M) :
    ‖f UpperHalfPlane.I‖ ≤ M * Real.exp (-(2 * π)) := by
  simpa using TauCeti.UpperHalfPlane.norm_sub_le_mul_exp_of_periodic (c := 0) one_pos f_per f_hol
    f_zero (by simpa using f_bdd) UpperHalfPlane.I

/-- A peak of a bounded complex-valued function is a point where its modulus exceeds half of its
supremum. -/
abbrev IsPeak {X : Type*} (F : X → ℂ) (x : X) : Prop := TauCeti.IsPeak F x

/-- A nonzero bounded function has a peak. -/
lemma exists_isPeak {X : Type} {F : X → ℂ} {C : ℝ} (hF : ∀ x : X, ‖F x‖ ≤ C)
    (hF₀ : F ≠ 0) : ∃ x : X, IsPeak F x :=
  TauCeti.exists_isPeak ⟨C, Set.forall_mem_range.2 hF⟩ hF₀

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n] {s : n → ℤˣ}

/-- A nonzero member of `rapidOfLevel V a` (a rapidly decreasing form on the space `V` of level
`a`) has a peak. -/
lemma exists_isPeak_of_mem_rapidOfLevel {V : Space E n s} {a : 𝓞 E} {F : G E s → ℂ}
    (hF : F ∈ rapidOfLevel V a) (hF₀ : F ≠ 0) : ∃ g : G E s, IsPeak F g := by
  obtain ⟨h_rapid, _⟩ := Submodule.mem_inf.1 hF
  obtain ⟨_, hC⟩ := h_rapid.2.bounded
  exact exists_isPeak hC hF₀

/-- For positive `η i`, the product of `c i / √(1 + im z * η i)` over a nonempty finite type tends
to `0` as `im z → ∞`. -/
lemma tendsto_prod_div_sqrt_atImInfty {ι : Type} [Fintype ι] [Nonempty ι] {η : ι → ℝ}
    (c : ι → ℝ) (hη : ∀ i : ι, 0 < η i) :
    Filter.Tendsto (fun z : ℍ ↦ ∏ i : ι, c i / √(1 + z.im * η i)) atImInfty (nhds 0) := by
  have h_tendsto (i : ι) :
      Filter.Tendsto (fun z : ℍ ↦ c i / √(1 + z.im * η i)) atImInfty (nhds 0) :=
    (tendsto_sqrt_atTop.comp <| tendsto_const_nhds.add_atTop
      (Filter.tendsto_comap.atTop_mul_const (hη i))).const_div_atTop _
  simpa [-prod_div_distrib] using tendsto_finsetProd univ fun i _ ↦ h_tendsto i

/-- Along the complexified transvection `x ζ = 1 - a (ζ - i) y y^* J`, suppose `φ` is analytic
at `x z = h z * b z` and its value is unchanged when `h z` is replaced by `t * h z`.
Then `φ ∘ x` is holomorphic and `1`-periodic on the upper half plane. -/
private lemma periodic_and_mdifferentiable_transvection
    {φ : (InfinitePlace E → Matrix n n ℂ) → ℂ}
    {a : InfinitePlace E → ℂ} {y : InfinitePlace E → n → ℂ} {t : GInf E s}
    (iso : ∀ w : InfinitePlace E, star (y w) ⬝ᵥ signMatrix s *ᵥ y w = 0)
    (t_eq : ∀ w : InfinitePlace E,
      ((t w : USign s) : Matrix n n ℂ) =
        1 - a w • vecMulVec (y w) (star (y w)) * signMatrix s)
    (h : ℍ → InfinitePlace E → USign s) (b : ℍ → InfinitePlace E → Matrix n n ℂ)
    (x_eq : ∀ (z : ℍ) w, 1 - (a w * ((z : ℂ) - .I)) • vecMulVec (y w) (star (y w)) *
      signMatrix s = h z w * b z w)
    (φ_shift_eq : ∀ z : ℍ,
      φ (fun w ↦ ((t * h z) w : USign s) * b z w) =
        φ (fun w ↦ (h z w : Matrix n n ℂ) * b z w))
    (φ_an : ∀ z : ℍ, AnalyticAt ℂ φ (fun w ↦ (h z w : Matrix n n ℂ) * b z w)) :
    let x (ζ : ℂ) (w : InfinitePlace E) : Matrix n n ℂ :=
      1 - (a w * (ζ - .I)) • vecMulVec (y w) (star (y w)) * signMatrix s
    Periodic ((fun z : ℍ ↦ φ (x z)) ∘ ofComplex) 1 ∧
      MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ)
        (fun z : ℍ ↦ φ (x z)) := by
  intro x
  have x_add (ζ : ℂ) (w : InfinitePlace E) : t w * x ζ w = x (ζ + 1) w := by
    simp only [t_eq, x, transvection_mul _ _ (iso w)]
    ring_nf
  refine ⟨UpperHalfPlane.periodic_comp_ofComplex (h := 1) ?_, fun z ↦ ?_⟩
  · -- The factorizations of `x (z + 1) = t * x z` and `x z` give the same value of `φ`.
    intro z
    have x_shift : x ((z : ℂ) + 1) = fun w ↦ ((t * h z) w : USign s) * b z w := funext fun w ↦ by
      rw [← x_add, show x z w = (h z w : Matrix n n ℂ) * b z w from x_eq z w]
      simp [mul_assoc]
    simpa only [UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm (1 : ℂ), x_shift,
      φ_shift_eq] using (congrArg φ (funext (x_eq z))).symm
  · have φ_analytic : AnalyticAt ℂ φ (x z) := by
      rw [show x z = fun w ↦ (h z w : Matrix n n ℂ) * b z w from funext (x_eq z)]
      exact φ_an z
    exact (φ_analytic.differentiableAt.comp _ (by fun_prop)).comp_mdifferentiableAt
      z.mdifferentiable_coe

/-- If `f : ℍ → ℂ` satisfies `‖f z‖ ≤ C * ∏ w, exp (2 A η w) / √(1 + z.im * η w)` with
`0 < C`, `0 < η w` for every infinite place `w`, and `A * ∑ w, η w ≤ 1`, then `‖f z‖ ≤ C * exp 2`
for all `z : ℍ` and `f` vanishes at `i∞` (`IsZeroAtImInfty`). -/
private lemma bounded_and_isZeroAtImInfty_of_prod_div_sqrt_le {f : ℍ → ℂ} {A C : ℝ}
    {η : InfinitePlace E → ℝ} (C_pos : 0 < C) (η_pos : ∀ w : InfinitePlace E, 0 < η w)
    (η_sum : A * ∑ w : InfinitePlace E, η w ≤ 1)
    (f_le : ∀ z : ℍ, ‖f z‖ ≤ C * ∏ w : InfinitePlace E, (2 * A * η w).exp / √(1 + z.im * η w)) :
    (∀ z : ℍ, ‖f z‖ ≤ C * exp 2) ∧ IsZeroAtImInfty f := by
  -- the product is at most `exp (2 A ∑ η) ≤ e ^ 2`, and tends to `0` as `im z → ∞`
  refine ⟨fun z ↦ ?_, ?_⟩
  · grw [f_le, ← mul_pos z.im_pos (η_pos _)]
    simpa [C_pos, mul_assoc, ← exp_sum, ← mul_sum] using η_sum
  · refine squeeze_zero_norm f_le ?_
    simpa using (tendsto_prod_div_sqrt_atImInfty (fun w ↦ (2 * A * η w).exp) η_pos).const_mul C

/-- The analytic part of `IsPeak.le_firstMinimum`. Let the order `o` put the signs `+1` first. Let
`F` on the real group `GInf E s` be holomorphic of a weight `u` for `o` (`IsHolOfWeight`: `F` times
the weight-`u` character of invertible `o`-triangular `b` extends analytically to products `h b`).
Let `u` have gap `1` (`u w i + 1 ≤ u w j` whenever `s i = 1`, `s j = -1`) and entries in `[-A, A]`,
`A ≥ 2`. Let `F` be bounded by `C > 0` and left invariant under `t`, which at each place is the
transvection `1 - a y y^* J` along an isotropic vector `y`, with `a` purely imaginary and
`J = diag s`. If the sizes `η w = im (a w) |y w|²` are positive and `A ∑ η ≤ 1`, then
`|F 1| ≤ C exp (2 - 2 π)`.

The bound is that of Schwarz's lemma for the extension of `F` along the complexified transvections
`1 - a (z - i) y y^* J`, `im z > 0`. As a function of `q = exp (2 π i z)` on the unit disc it is
bounded by `C exp 2`, vanishes at `0` and takes the value `F 1` at `q = exp (-2 π)`.

The proof follows [Poor and Yuen, *Linear dependence among Siegel modular forms*
(Theorem 1.2 (Semihull Theorem))][poor-yuen2000]. -/
lemma norm_le_of_transvection_invariant {o : n → ℤ} {u : InfinitePlace E → n → ℤ}
    {F : GInf E s → ℂ} {A C : ℝ} {a : InfinitePlace E → ℂ} {y : InfinitePlace E → n → ℂ}
    {t : GInf E s} (ho : IsPosFirstOrder s o)
    (h_gap : ∀ w : InfinitePlace E, HasHolGap s (u w) 1)
    (h_wt : ∀ (w : InfinitePlace E) (i : n), |(u w i : ℝ)| ≤ A) (hA : 2 ≤ A)
    (h_hol : IsHolOfWeight s o u F) (le_sup : ∀ h : GInf E s, ‖F h‖ ≤ C) (C_pos : 0 < C)
    (re_eq : ∀ w : InfinitePlace E, (a w).re = 0)
    (iso : ∀ w : InfinitePlace E, star (y w) ⬝ᵥ signMatrix s *ᵥ y w = 0)
    (η_pos : ∀ w : InfinitePlace E, 0 < (a w).im * ∑ i : n, ‖y w i‖ ^ 2)
    (η_sum : A * ∑ w : InfinitePlace E, (a w).im * ∑ i : n, ‖y w i‖ ^ 2 ≤ 1)
    (t_eq : ∀ w : InfinitePlace E,
      ((t w : USign s) : Matrix n n ℂ) =
        1 - a w • vecMulVec (y w) (star (y w)) * signMatrix s)
    (t_fix : ∀ h : GInf E s, F (t * h) = F h) :
    ‖F 1‖ ≤ C * exp (2 + -(2 * π)) := by
  -- Along the one-parameter group of `t`, `F` continues to a periodic holomorphic function `f` on
  -- the upper half plane that vanishes at `i∞`; apply the Schwarz lemma at `i`.
  -- `x ζ` is the point `ζ - i` of the one-parameter group, so `1 = x i` and `t = x (1 + i)`
  let x (ζ : ℂ) (w : InfinitePlace E) : Matrix n n ℂ := 1 -
    (a w * (ζ - .I)) • vecMulVec (y w) (star (y w)) * signMatrix s
  let η (w : InfinitePlace E) : ℝ := (a w).im * ∑ i, ‖y w i‖ ^ 2
  have η_le (w : InfinitePlace E) : η w ≤ 2⁻¹ := by
    nlinarith [single_le_sum (fun w _ ↦ (η_pos w).le) (mem_univ w), η_pos w]
  -- factor `x z` as an element of `USign s` times a triangular matrix
  have factor (z : ℍ) (w : InfinitePlace E) :
      ∃ (h : USign s) (b : Matrix n n ℂ), IsBorelMatrix o b ∧ x z w = h * b ∧
        ‖diagChar (u w) b‖ ≤ (2 * A * η w).exp / √(1 + z.im * η w) :=
    exists_unitary_mul_triangular_upperHalfPlane ho (h_gap w) (h_wt w) hA (iso w) (re_eq w) rfl
      (η_pos w) (η_le w) z
  choose h b b_tri x_eq b_le using factor
  -- `φ` is the holomorphic extension of `F`
  obtain ⟨φ, hφ⟩ := h_hol
  have φ_eq (h : InfinitePlace E → USign s) (b : InfinitePlace E → Matrix n n ℂ)
      (hb : ∀ w, IsBorelMatrix o (b w)) :
      φ (fun w ↦ h w * b w) = (∏ w, diagChar (u w) (b w)) * F h := (hφ h b hb (by simp)).2
  let f (z : ℍ) : ℂ := φ (x z)
  have f_I : f .I = F 1 := by
    simpa [f, x, diagChar, IsBorelMatrix, blockTriangular_one, mk_one_one] using φ_eq 1 1
  have f_eq (z : ℍ) : f z = (∏ w, diagChar (u w) (b z w)) * F (h z) :=
    (congr_arg φ (funext (x_eq z))).trans (φ_eq _ _ (b_tri z))
  have f_le (z : ℍ) : ‖f z‖ ≤ C * ∏ w, (2 * A * η w).exp / √(1 + z.im * η w) := by
    rw [f_eq, norm_mul, norm_prod, mul_comm]
    gcongr with w
    exacts [le_sup _, b_le z w]
  obtain ⟨f_bdd, f_zero⟩ : (∀ z : ℍ, ‖f z‖ ≤ C * exp 2) ∧ IsZeroAtImInfty f :=
    bounded_and_isZeroAtImInfty_of_prod_div_sqrt_le C_pos η_pos η_sum f_le
  -- periodicity and holomorphy along the complexified transvection
  obtain ⟨f_per, f_hol⟩ :=
    periodic_and_mdifferentiable_transvection iso t_eq h b x_eq
      (fun z ↦ by rw [φ_eq _ _ (b_tri z), φ_eq _ _ (b_tri z), t_fix])
      fun z ↦ (hφ _ _ (b_tri z) (by simp)).1
  -- the Schwarz lemma with the bound `C * e ^ 2`
  rw [← f_I, exp_add, ← mul_assoc]
  exact norm_I_le_of_periodic f_per f_hol f_zero f_bdd

/-- Let `m = 1 - p Y Y^* S`, with `Y` the adelic coordinates of a rational vector `y` and
`S = stdForm E s` the diagonal form of signs, preserve `S`. Then the element `ofMatrix m hm` of the
adelic unitary group is a rational point of the space `V` (a member of `V.Γ`). -/
lemma ofMatrix_transvection_mem_Gamma (V : Space E n s) (y : n → E) (p : E)
    {m : Matrix n n (𝔸 E)} (hm : mᴴ * stdForm E s * m = stdForm E s)
    (m_eq : m = 1 - toAdele p • vecMulVec (V.vecAtPoint y) (star (V.vecAtPoint y)) * stdForm E s) :
    ofMatrix m hm ∈ V.Γ := by
  rw [mem_Gamma_iff_range]
  -- the conjugate by the point of `V` is the rational transvection `1 - p y y^* V.J`
  have h_conj : (V.x : Matrix n n (𝔸 E)) * (ofMatrix m hm).adeleMatrix * V.x⁻¹.val =
      (1 - p • vecMulVec y (star y) * V.J).map toAdele := by
    ext1 i j
    simp [m_eq, Space.vecAtPoint, star_mulVec, -coe_units_inv, vecMulVec_mul, mul_sub,
      mul_vecMulVec, sub_mul, ← Space.map_J, vecMul_apply_eq_sum, Matrix.one_apply, vecMulVec_apply,
      apply_ite toAdele]
  exact fun i j ↦ ⟨_, (Matrix.ext_iff.2 h_conj i j).symm⟩

/-- Let `m = 1 - p Y Y^* S`, with `S = stdForm E s`, preserve `S`. If the finite components of `Y`
are integral (in `Ô E`), the finite part of `ofMatrix m hm` lies in the principal level `p`
(integral and congruent to `1` modulo `p`). -/
lemma ofMatrix_transvection_snd_mem_principalLevel {Y : n → 𝔸 E} {p : 𝓞 E}
    (hY : ∀ i : n, (Y i).2 ∈ Ô E) {m : Matrix n n (𝔸 E)} (hm : mᴴ * stdForm E s * m = stdForm E s)
    (m_eq : m = 1 - toAdele p.val • vecMulVec Y (star Y) * stdForm E s) :
    (ofMatrix m hm).2 ∈ principalLevel n p := by
  have h_int (i j : n) : (Y i).2 * star (Y j).2 ∈ Ô E := mul_mem (hY i) (star_mem_Ô (hY j))
  have h_entry (i j : n) : ((ofMatrix m hm).2.val : Matrix n n (𝔸f E)) i j =
      (1 : Matrix n n (𝔸f E)) i j - algebraMap (𝓞 E) (𝔸f E) p * ((Y i).2 * star (Y j).2) := by
    simp [m_eq, stdForm, Matrix.one_apply, apply_ite snd, vecMulVec_mul, ← adeleMatrix_snd,
      vecMulVec_apply,
      vecMul_diagonal, ← coe_algebraMap_Ô]
    rfl
  refine ⟨mem_stdLevel.2 fun i j ↦ ?_, fun i j ↦
    ⟨-((Y i).2 * star (Y j).2), neg_mem (h_int i j), ?_⟩⟩
  · rw [h_entry]
    exact sub_mem (by simp [Matrix.one_apply, ite_mem])
      (mul_mem (algebraMap (𝓞 E) (Ô E) p).property (h_int i j))
  · simp [h_entry]

/-- Let `Y` be the coordinates at `g` of a rational vector `y`, isotropic for `stdForm E s` and with
integral finite components, and let `star p = -p`. Then some `t` in `G E s` has rational conjugate
`g * t * g⁻¹`, finite part of principal level `p`, and at each infinite place `w` the transvection
`1 - Φ w p Y_w Y_w^* signMatrix s`. -/
private lemma exists_transvection_of_isotropic {V : Space E n s} {g : G E s} {y : n → E}
    {Y : n → 𝔸 E} {p : 𝓞 E} (hY : (V.move g).vecAtPoint y = Y) (hp : star p = -p)
    (hy : ∀ i : n, (Y i).2 ∈ Ô E) (iso : star Y ⬝ᵥ stdForm E s *ᵥ Y = 0) :
    ∃ t : G E s, g * t * g⁻¹ ∈ V.Γ ∧ t.2 ∈ principalLevel n p ∧
      ∀ w : InfinitePlace E, ((t.1 w : USign s) : Matrix n n ℂ) =
        1 - Φ w p.val • vecMulVec (fun i ↦ (Y i).1 w) (star fun i ↦ (Y i).1 w) * signMatrix s := by
  let m : Matrix n n (𝔸 E) := 1 - toAdele p.val • vecMulVec Y (star Y) * stdForm E s
  have m_unitary : mᴴ * stdForm E s * m = stdForm E s := by
    simp [m, add_mul, hp, iso, vecMulVec_mul, ← coe_star_ringOfIntegers, star_vecMul, mul_sub,
      mul_vecMulVec, vecMulVec_mulVec, ← dotProduct_mulVec]
  refine ⟨ofMatrix m m_unitary,
    (V.mem_move_Gamma g).1 (ofMatrix_transvection_mem_Gamma _ y p.val m_unitary (by rw [hY])),
    ofMatrix_transvection_snd_mem_principalLevel hy m_unitary rfl, fun w ↦ ?_⟩
  simp [← ext_iff, m, stdForm, signMatrix, Matrix.one_apply, apply_ite, ite_apply,
    ← adeleMatrix_fst, vecMulVec_apply]

/-- For a CM field `E`, finite index type `n`, signs `s : n → ℤˣ`, hermitian space
`V : Space E n s`, and `g : G E s`, a short nonzero vector `y` of `(V.move g).baseLattice` yields
a real transvection fixing `h ↦ F (g * (h, 1))` when `F : G E s → ℂ` is left invariant under the
rational points `V.Γ` and right invariant under `principalLevel n p`. Specifically, if `A` is
positive, `(√(A * A'))⁻¹ ≤ 1`, `p : 𝓞 E` satisfies `star p = -p` and
`(Φ w p.val).im ∈ (0, A']` for the embedding `Φ w` at every infinite place `w` of `E`, and
`‖(V.move g).archCoords y‖ < (√(A * A'))⁻¹`, then there exist `t : GInf E s`, purely imaginary
scalars `a : InfinitePlace E → ℂ`, and vectors `v : InfinitePlace E → n → ℂ` isotropic for
`signMatrix s` such that `0 < (a w).im * ∑ i, ‖v w i‖ ^ 2` at each `w`,
`A * ∑ w, (a w).im * ∑ i, ‖v w i‖ ^ 2 ≤ 1`, each `t w` equals
`1 - a w • vecMulVec (v w) (star (v w)) * signMatrix s`, and `F (g * (t * h, 1)) = F (g * (h, 1))`
for all `h : GInf E s`. -/
private lemma exists_transvection_of_short_baseLattice {V : Space E n s} {F : G E s → ℂ}
    {g : G E s} {A A' : ℝ} {p : 𝓞 E} {y : n → E} (hA : 0 < A)
    (le_one : (√(A * A'))⁻¹ ≤ 1) (hp : star p = -p)
    (hp_im : ∀ w : InfinitePlace E, (Φ w p.val).im ∈ Set.Ioc 0 A')
    (h_rat : ∀ γ ∈ V.Γ, ∀ x : G E s, F (γ * x) = F x)
    (h_level : ∀ k ∈ principalLevel n p, ∀ x : G E s, F (x * (1, k)) = F x)
    (hy : y ∈ (V.move g).baseLattice) (hy₀ : y ≠ 0)
    (short : ‖(V.move g).archCoords y‖ < (√(A * A'))⁻¹) :
    ∃ (t : GInf E s) (a : InfinitePlace E → ℂ) (v : InfinitePlace E → n → ℂ),
      (∀ w : InfinitePlace E, (a w).re = 0) ∧
      (∀ w : InfinitePlace E, star (v w) ⬝ᵥ signMatrix s *ᵥ v w = 0) ∧
      (∀ w : InfinitePlace E, 0 < (a w).im * ∑ i : n, ‖v w i‖ ^ 2) ∧
      A * ∑ w : InfinitePlace E, (a w).im * ∑ i : n, ‖v w i‖ ^ 2 ≤ 1 ∧
      (∀ w : InfinitePlace E,
        ((t w : USign s) : Matrix n n ℂ) =
          1 - a w • vecMulVec (v w) (star (v w)) * signMatrix s) ∧
      ∀ h : GInf E s, F (g * (t * h, 1)) = F (g * (h, 1)) := by
  -- a lattice vector `y` of length less than `1` is isotropic; `Y` are its coordinates at `g`
  set Y : n → 𝔸 E := (V.move g).vecAtPoint y
  have iso : star Y ⬝ᵥ stdForm E s *ᵥ Y = 0 := by
    rw [stdForm_vecAtPoint, form_eq_zero_of_norm_mul_lt_one hy hy
      (by grw [← sq, short, le_one, one_pow]), map_zero]
  replace short : ∑ w, ∑ i, ‖(Y i).1 w‖ ^ 2 < A'⁻¹ * A⁻¹ := by
    simpa [lt_sqrt, Space.archCoords, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      ← sqrt_inv] using short
  replace hy (i : n) : (Y i).2 ∈ Ô E := hy i
  -- the transvection `t`: `g * t * g⁻¹` is rational and the finite part of `t` has level `p`
  obtain ⟨t, t_rat, t_cong, t_eq⟩ := exists_transvection_of_isotropic (Y := Y) rfl hp hy iso
  have t_fix (h : GInf E s) : F (g * (t.1 * h, 1)) = F (g * (h, 1)) := by
    have t_split : t * ((h, 1) * (1, t.2⁻¹)) = (t.1 * h, 1) := by simp [t.mul_def]
    calc F (g * (t.1 * h, 1)) = F (g * t * g⁻¹ * (g * (h, 1) * (1, t.2⁻¹))) := by
          simp [← t_split, mul_assoc]
      _ = F (g * (h, 1) * (1, t.2⁻¹)) := h_rat _ t_rat _
      _ = F (g * (h, 1)) := h_level _ (inv_mem t_cong) _
  have re_eq (w : InfinitePlace E) : (Φ w p.val).re = 0 := self_eq_neg.1 <| by
    simpa [coe_star_ringOfIntegers] using congr_arg (fun q : 𝓞 E ↦ (Φ w q.val).re) hp
  have iso_inf (w : InfinitePlace E) :
      star (fun i ↦ (Y i).1 w) ⬝ᵥ signMatrix s *ᵥ (fun i ↦ (Y i).1 w) = 0 := by
    simp [← stdForm_dotProduct_fst, iso]
  have size_pos (w : InfinitePlace E) : 0 < (Φ w p.val).im * ∑ i, ‖(Y i).1 w‖ ^ 2 := by
    simpa [ne_iff, (hp_im w).1, sq_pos_iff, sum_pos_iff_of_nonneg]
      using eq_zero_of_vecAtPoint_fst_eq_zero.mt hy₀
  have size_sum : A * ∑ w, (Φ w p.val).im * ∑ i, ‖(Y i).1 w‖ ^ 2 ≤ 1 := by
    let w : InfinitePlace E := Classical.choice inferInstance
    have hA' : 0 < A' := (hp_im w).1.trans_le (hp_im w).2
    grw [(hp_im _).2, ← mul_sum, short]
    simp [field]
  exact ⟨t.1, fun w ↦ Φ w p.val, fun w i ↦ (Y i).1 w,
    re_eq, iso_inf, size_pos, size_sum, t_eq, t_fix⟩

end New.Rows

/-- Peaks of a holomorphic form lie away from the cusp. The order `o` puts the signs `+1` first. Let
`F` on the adelic unitary group `G E s` be left invariant under the rational points `V.Γ` of the
space `V`. Let it be holomorphic at every translate (`IsAdelicHol`) of a weight `u` with gap `1`
(`u w i + 1 ≤ u w j` when `s i = 1`, `s j = -1`) and entries in `[-A, A]`, `A ≥ 2`. Let it be right
invariant under the principal level `p`, where `p = -p̄` and `im (Φ w p) ∈ (0, A']` for the
embedding `Φ w` at each infinite place `w`, `A' ≥ 1`. Then at a peak `g` of `F` (where `|F g|`
exceeds half the supremum of `|F|`), the first minimum of the moved space `V.move g` is at least
`(A A')^(-1/2)`. This first minimum is the length, in the norm of `archCoords`, of the shortest
nonzero vector of `baseLattice`, cut off at `1`.

The proof follows [Poor and Yuen, *Linear dependence among Siegel modular forms*
(Theorem 1.3 (Main Result))][poor-yuen2000]. -/
theorem New.Rows.IsPeak.le_firstMinimum {E n : Type} [Field E] [CMType E] [Fintype n]
    [DecidableEq n] {s : n → ℤˣ} {V : Space E n s} {o : n → ℤ}
    {u : InfinitePlace E → n → ℤ} {F : G E s → ℂ} {g : G E s} (hg : IsPeak F g) (A A' : ℝ)
    {p : 𝓞 E} (ho : IsPosFirstOrder s o)
    (h_gap : ∀ w : InfinitePlace E, HasHolGap s (u w) 1)
    (h_wt : ∀ (w : InfinitePlace E) (i : n), |(u w i : ℝ)| ≤ A) (hA : 2 ≤ A) (hA' : 1 ≤ A')
    (hp : star p = -p) (hp_im : ∀ w : InfinitePlace E, (Φ w p.val).im ∈ Set.Ioc 0 A')
    (h_rat : ∀ γ ∈ V.Γ, ∀ x : G E s, F (γ * x) = F x)
    (h_level : ∀ k ∈ principalLevel n p, ∀ x : G E s, F (x * (1, k)) = F x)
    (h_hol : IsAdelicHol o u F) : (√(A * A'))⁻¹ ≤ (V.move g).firstMinimum := by
  -- If the first minimum at `g` is small, `exists_transvection_of_short_baseLattice` gives a
  -- transvection fixing `F (g ·)`. The Schwarz lemma then makes `F g` too small for a peak.
  let C : ℝ := ⨆ x, ‖F x‖
  have le_sup (x : G E s) : ‖F x‖ ≤ C := le_ciSup hg.bddAbove x
  have C_pos : 0 < C := (norm_pos_iff.2 hg.ne_zero).trans_le (le_sup g)
  have le_one : (√(A * A'))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith))
  refine le_firstMinimum_iff.2 ⟨le_one, fun y hy hy₀ ↦ ?_⟩
  by_contra! short
  obtain ⟨_, _, _, re_eq, iso_inf, size_pos, size_sum, t_eq, t_fix⟩ :=
    exists_transvection_of_short_baseLattice (by linarith) le_one hp hp_im h_rat
      h_level hy hy₀ short
  have schwarz : ‖F g‖ ≤ C * exp (2 + -(2 * π)) := by
    simpa [Prod.mk_one_one] using norm_le_of_transvection_invariant ho h_gap h_wt hA (h_hol g)
      (fun _ ↦ le_sup _) C_pos re_eq iso_inf size_pos size_sum t_eq t_fix
  -- so `C / 2 < ‖F g‖ ≤ C * exp (2 - 2 π) ≤ C / e < C / 2`
  nlinarith [hg.half_lt,
    exp_neg_one_lt_half.trans_le' (show exp (2 + -(2 * π)) ≤ exp (-1) by bound [two_le_pi])]
