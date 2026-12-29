module

import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
public import Lib.Shimura.ThetaModuli.PELThetaTori

/-!
# Riemann's theta relation and the reduction of theta functions at a valuation

Theta functions `θ_s = x.thetaCoord s` (`s ∈ D.dualTorsion`) of a theta torus
`x : New.ThetaTori.ThetaTorus` and their reduction at a valuation `v` of `ℂ`.

* `New.ThetaTori.ThetaTorus.isCutOutAt_reduction`: under good reduction, the ideal of the reductions
  of all theta vectors `(θ_s z)_s` has the expected ranks and is cut out by the level points.
* `New.ThetaTori.ThetaTorus.riemann_relation`: Riemann's theta relation of degree `D.paddedNorm` in
  one variable.
* `New.ThetaTori.ThetaTorus.exists_forall_valuation_thetaCoord_zero_le`: each `s` is `u + (s - u)`
  with theta constants of largest valuation.
* `New.ThetaTori.ThetaTorus.IsRiemannTuple`, `New.paddingTuple`: the systems of coefficients
  used in Riemann's relation.

Conventions: `x.torsionLift s` is a chosen lift of the torsion class `s`, `x.latticeOver S` the
lattice over a group `S` of classes, `x.intAction a` multiplication by `a ∈ 𝓞 E`, `x.multiplier` the
multiplier χ of the `θ_s`, and e(t) = exp(2πi t); `IsIntegralCoords w p` says that `p` are integral
homogeneous coordinates of a complex vector `w`, one of them a unit.

Notions from other files:
* `New.ThetaTori.ThetaTorus`: a polarised period map to `V`, with reflection matrix `ℓ`, such that
  multiplication by `star a` is adjoint to multiplication by `a ∈ 𝓞 E` for the form
  `x.automorphyForm`. In suitable coordinates `a` acts on `V` diagonally, through the complex
  embeddings of `E`.
* `New.ThetaTori.PeriodMap.thetaCoord`: The theta coordinate `θ_t`, `t ∈ T`: the normalised
  translate (`New.ThetaTori.normalizedShift`) of
  `New.ThetaTori.PeriodMap.exists_generator_thetaSpace` by the chosen lift `a_t` of `t`.
* `New.RealComplexForm.thetaShift` B a: the twisted translation f ↦ (z ↦ exp(−B(a,z) − B(a,a)/2)
  f(z + a)).
* `New.ThetaTori.LatticeForm.thetaNorm`: the supremum over torsion points x of the sizes
  `New.ThetaTori.LatticeForm.sizeAt` v(exp(−B(x,x)/2) f(x)). `New.ThetaTori.HasGoodReduction` asks,
  for an ample type on the lattice L, that this norm be multiplicative, that r > 1 and v(r) = 1, and
  that some N with v(N) = 1 multiply the dual lattice into L.

## Relation to the literature

Known result: Normal generation of sections on abelian varieties, kept under good reduction. Only
degrees that are powers of one integer r are treated, over a rank-one valuation ring of the complex
numbers, where powers of the sup-norm ball of theta functions are the balls and reduction keeps the
ranks. No cohomology or vanishing theorem is used. Source: S. Koizumi, Theta relations and
projective normality of abelian varieties, Amer. J. Math. 98 (1976); T. Sekiguchi, J. Math. Soc.
Japan 29 (1977) for characteristic p; G. Kempf, Multiplication over abelian varieties, Amer. J.
Math. 110 (1988).

Known result: Riemann's theta relations. Here they are stated in one variable for the theta
coordinates of a PEL torus, with multipliers in the ring of integers of a CM field in place of the
matrix with entries ±1/2. They are proved by Schur orthogonality for the theta group. Source: C.-L.
Chai, Riemann's theta formula (2014), Theorem 1.2; A. Nagano, On Riemann type relations for theta
functions on bounded symmetric domains of type I, arXiv 2301.09243 (2023), Theorem 1.1; D. Mumford,
On the equations defining abelian varieties I, Invent. Math. 1 (1966) §3; G. Kempf, Linear systems
on abelian varieties, Amer. J. Math. 111 (1989) 65–94.
-/

@[expose] public section

noncomputable section

namespace New.ThetaTori.ThetaTorus

open Module Submodule NNReal Variety ThetaNull MvPolynomial Complex Function NumberField Finset
  Fintype thetaSpace Finite LatticeForm PeriodMap

variable {V E k K : Type} [FinComplexSpace V]
  {v : Valuation ℂ ℝ≥0} [Field E] [CMBase E]
  {D : PEL E} {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ}
  (x : ThetaTorus D g ℓ V) [Fintype K]
  (a : K → 𝓞 E) {μ μ' : K → D.dualTorsion} {w : V} {t : D.dualTorsion} (p : K → 𝓞 E × 𝓞 E)

/-- The ring of integers `𝓞 E` acts on the torsion group `D.dualTorsion`: the action of `𝓞 E` on
adelic torsion classes preserves `D.dualTorsion`. -/
instance : Module (𝓞 E) D.dualTorsion :=
  module ⟨_, by
    -- Move `a` across the form: it becomes `star a`, which preserves the kernel of `torsionClass`.
    rintro a ⟨y⟩ hy
    refine (D.mem_dualTorsion _).mpr fun z hz ↦ ?_
    simpa [xiForm, ↓star_smul] using
      (D.mem_dualTorsion y).mp hy (algebraMap E (𝔸f E) (star a) • z)
        (torsionClass.ker.smul_mem (star a) hz)⟩

/-! ### Systems of coefficients -/

/-- The pairs `p l = (a_l, b_l)` in `𝓞 E` satisfy `∑ ā_l a_l = r` and `∑ ā_l b_l = 0`, where
`r = D.paddedNorm` is the degree attached to the PEL datum `D` and `ā` is the complex conjugate
(`star`). -/
def IsRiemannTuple (D : PEL E) : Prop :=
  ∑ l : K, star (p l).1 * (p l).1 = D.paddedNorm ∧ ∑ l : K, star (p l).1 * (p l).2 = 0

/-- The family of coefficient pairs on two copies of the index set `K`: `(0, b_l)` on the first
copy, where `k l = (a_l, b_l)`, and `p l` on the second. -/
def doubledCoeffs (k : K → 𝓞 E × 𝓞 E) : K ⊕ K → 𝓞 E × 𝓞 E := Sum.elim (fun l ↦ (0, (k l).2)) p

/-! ### Products of theta functions and Riemann's relation -/

/-- The function `z ↦ ∏_k θ_{μ_k}(a_k z + b_k w)` on `V`, where `p k = (a_k, b_k)`, `θ_s` is the
theta coordinate `x.thetaCoord s` and `x.intAction a` is multiplication by `a ∈ 𝓞 E` on `V`. -/
def thetaProduct (μ : K → D.dualTorsion) (w z : V) : ℂ :=
  ∏ k : K, x.thetaCoord (μ k) (x.intAction (p k).1 z + x.intAction (p k).2 w)

/-- Moving the coefficients `a l ∈ 𝓞 E` across `x.automorphyForm` by adjunction collapses
`∑ l, x.automorphyForm (x.intAction (a l) u) (x.intAction (b l) z)` to
`x.automorphyForm u (x.intAction (∑ l, star (a l) * b l) z)`. -/
private lemma sum_automorphyForm_intAction (a b : K → 𝓞 E) (u z : V) :
    ∑ l : K, x.automorphyForm (x.intAction (a l) u) (x.intAction (b l) z) =
      x.automorphyForm u (x.intAction (∑ l : K, star (a l) * b l) z) := by
  simp [map_sum, adjoint]

variable {a} in
/-- If `a : K → 𝓞 E` satisfies `∑ l, star (a l) * a l = r` (`ha`), then the product over `l` of
the canonical multipliers `x.multiplier (x.intAction (a l) u)` equals `x.multiplier u ^ r`. -/
private lemma prod_multiplier_intAction {r : ℕ} (ha : ∑ l : K, star (a l) * a l = r) (u : V) :
    ∏ l : K, x.multiplier (x.intAction (a l) u) = x.multiplier u ^ r := by
  have h_comm (l : K) : x.intAction D.rescaledBeta (x.intAction (a l) u) =
      x.intAction (a l) (x.intAction D.rescaledBeta u) := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]
  have h_sum (v w : V) :
      ∑ l : K, x.automorphyForm (x.intAction (a l) v) (x.intAction (a l) w) =
        r * x.automorphyForm v w := by
    simpa [ha] using x.sum_automorphyForm_intAction a a v w
  have h_chi : ∑ l : K, x.automorphyForm.riemannForm
        (x.intAction D.rescaledBeta (x.intAction (a l) u)) (x.intAction (a l) u) =
      r * x.automorphyForm.riemannForm (x.intAction D.rescaledBeta u) u := by
    simp [riemannForm_def, h_comm, ← sum_div, sum_sub_distrib, ← Complex.im_sum, h_sum, ← mul_sub,
      mul_div_assoc]
  -- `exp (π i r c) = exp (π i c) ^ r`.
  have h_pow (c : ℂ) : cexp (Real.pi * I * (r * c)) = cexp (Real.pi * I * c) ^ r := by
    simp [← exp_natCast_mul, mul_left_comm]
  simp only [canonicalMultiplier, ← exp_sum, ← mul_sum, ← ofReal_sum, h_chi, ofReal_mul,
    ofReal_natCast, h_pow]

variable {a} in
/-- If `a : K → 𝓞 E` and `μ : K → D.dualTorsion` satisfy `∑ l, star (a l) • μ l = t` (`ht`) and
`y` lies in `x.latticeOver D.dualTorsion` (`hy_mem`), then the product over `l` of the Riemann
phases `x.automorphyForm.riemannPhase (x.intAction (a l) y) (x.torsionLift (μ l))` equals
`x.automorphyForm.riemannPhase y (x.torsionLift t)`. -/
private lemma prod_riemannPhase_intAction (ht : ∑ l : K, star (a l) • μ l = t) {y : V}
    (hy_mem : y ∈ x.latticeOver D.dualTorsion) :
    ∏ l : K, x.automorphyForm.riemannPhase (x.intAction (a l) y) (x.torsionLift (μ l)) =
      x.automorphyForm.riemannPhase y (x.torsionLift t) := by
  -- `ht` holds for the lifts only modulo `x.periodLattice`, which pairs integrally with `y`.
  have h_class : frameTorsionClass g (∑ l, star (a l) • ratLift g (μ l)) =
      frameTorsionClass g (ratLift g t) := by
    have h_coe_smul (c : 𝓞 E) (m : D.dualTorsion) :
        ((c • m : D.dualTorsion) : AdelicTorsion E D.Index) = c • (m : AdelicTorsion E D.Index) :=
      rfl
    simpa [map_smul, h_coe_smul] using congrArg Subtype.val ht
  have h_mem : ∑ l, x.intAction (star (a l)) (x.torsionLift (μ l)) - x.torsionLift t ∈
      x.periodLattice := by
    simp only [torsionLift, x.intAction_periodPoint, ← map_sum]
    exact x.sub_mem_periodLattice_iff.mpr h_class
  -- The phases agree because the period difference pairs integrally with `y`.
  have h : Real.fourierChar (x.automorphyForm.riemannForm y
      (∑ l, x.intAction (star (a l)) (x.torsionLift (μ l)) - x.torsionLift t)) = 1 :=
    Real.fourierChar_eq_one_iff.mpr (x.dualLattice_periodLattice.ge hy_mem _ h_mem)
  rw [map_sub, AddChar.map_sub_eq_div, div_eq_one] at h
  simpa [riemannForm_def, adjoint, ← exp_sum, ← mul_sum]
    using congrArg (fun z : Circle ↦ (z : ℂ)) h

variable {p}

/-- For a Riemann tuple `p` (`hp`), the twisted translation (`New.RealComplexForm.thetaShift`) by
`u` for `D.paddedNorm • x.automorphyForm` of `x.thetaProduct p μ w` at `z` equals the product over
`l` of the twisted translation by `x.intAction (p l).1 u` for `x.automorphyForm` of
`x.thetaCoord (μ l)` at `x.intAction (p l).1 z + x.intAction (p l).2 w`. -/
private lemma thetaShift_thetaProduct_eq_prod (hp : IsRiemannTuple p D) (u z : V) :
    (D.paddedNorm • x.automorphyForm).thetaShift u (x.thetaProduct p μ w) z =
      ∏ l : K, x.automorphyForm.thetaShift (x.intAction (p l).1 u) (x.thetaCoord (μ l))
        (x.intAction (p l).1 z + x.intAction (p l).2 w) := by
  obtain ⟨hp_norm, hp_orth⟩ := hp
  -- Moving each coefficient across `x.automorphyForm` by adjunction turns `hp` into identities of
  -- sums.
  have h_norm (z' : V) :
      ∑ l, x.automorphyForm (x.intAction (p l).1 u) (x.intAction (p l).1 z') =
        D.paddedNorm * x.automorphyForm u z' := by
    simpa [hp_norm] using x.sum_automorphyForm_intAction (fun l ↦ (p l).1) (fun l ↦ (p l).1) u z'
  have h_orth : ∑ l, x.automorphyForm (x.intAction (p l).1 u) (x.intAction (p l).2 w) = 0 := by
    simpa [hp_orth] using x.sum_automorphyForm_intAction (fun l ↦ (p l).1) (fun l ↦ (p l).2) u w
  -- The twisted translation of the product is the product of the twisted translations: their
  -- exponents add up by `h_norm` and `h_orth`.
  simp [thetaShift_apply, thetaProduct, div_eq_inv_mul, exp_add, exp_neg, prod_mul_distrib,
    prod_inv_distrib, ← exp_sum, ← mul_sum, h_orth, h_norm, mul_left_comm (2⁻¹ : ℂ),
    add_right_comm]

/-- Let `p k = (a_k, b_k)` with `∑ ā_k a_k = r` and `∑ ā_k b_k = 0` (`hp`), let `∑ ā_k μ_k = t`
(`ht`), and let `y` lie in the lattice over `D.dualTorsion`. Write `x.thetaProduct p μ w` for the
function `z ↦ ∏_k θ_{μ_k}(a_k z + b_k w)`, where `θ_s` is `x.thetaCoord s`. If the twisted
translation (`New.RealComplexForm.thetaShift`) by `a_k u` sends `θ_{μ_k}` to
`χ(a_k u) e(⟨a_k y, μ_k⟩) θ_{μ'_k}` for every `k`, then the twisted translation by `u` for `r B`
sends `x.thetaProduct p μ w` to `χ(u)^r e(⟨y, t⟩)` times `x.thetaProduct p μ' w`. Here `χ` is
`x.multiplier`, and `e(⟨y, s⟩)` (`riemannPhase`) is `exp(2πi E(y, ·))` of the chosen lift of `s`,
with `E` the Riemann form of `B = x.automorphyForm`, and `r` is `D.paddedNorm`. -/
lemma thetaShift_thetaProduct (hp : IsRiemannTuple p D)
    (ht : ∑ k : K, star (p k).1 • μ k = t) {u y : V} (hy_mem : y ∈ x.latticeOver D.dualTorsion)
    (h_shift : ∀ k : K, x.automorphyForm.thetaShift (x.intAction (p k).1 u) (x.thetaCoord (μ k)) =
      (x.multiplier (x.intAction (p k).1 u) * x.automorphyForm.riemannPhase (x.intAction (p k).1 y)
        (x.torsionLift (μ k))) • x.thetaCoord (μ' k)) (z : V) :
    (D.paddedNorm • x.automorphyForm).thetaShift u (x.thetaProduct p μ w) z =
      x.multiplier u ^ D.paddedNorm * x.automorphyForm.riemannPhase y (x.torsionLift t) *
        x.thetaProduct p μ' w z := by
  -- Expand the twisted translation of the product, multiply `h_shift k` at `a_k z + b_k w` over
  -- all `k`, and combine the multipliers and phases for `a k = (p k).1` and `r = D.paddedNorm`.
  rw [x.thetaShift_thetaProduct_eq_prod hp u z, prod_congr rfl fun k _ ↦ congrFun (h_shift k) _]
  simp only [Pi.smul_apply, smul_eq_mul, prod_mul_distrib,
    x.prod_multiplier_intAction hp.1 u, x.prod_riemannPhase_intAction ht hy_mem, thetaProduct]

/-- Translation by a rational point shifts the indices of a theta product. Let `y` be a rational
vector whose class `[y]` lies in `D.dualTorsion` (`hy`), let `u = x.periodPoint y` be its image in
`V`, and let `p` be a Riemann tuple (`hp`). Then the twisted translation by `u` for `r B` sends
`x.thetaProduct p μ w` to `χ(u)^r e(⟨β u, ∑ ā_k μ_k⟩)` times the product for `μ + a [y]`, where `χ`
is `x.multiplier`, `β = D.rescaledBeta ∈ 𝓞 E`, for which `β u` lies in
`x.latticeOver D.dualTorsion`, `p k = (a_k, b_k)`, `r = D.paddedNorm` and
`B = x.automorphyForm`. -/
lemma thetaShift_periodPoint_thetaProduct {y : D.Index → E}
    (hy : frameTorsionClass g y ∈ D.dualTorsion) (hp : IsRiemannTuple p D)
    (μ : K → D.dualTorsion) (z : V) :
    (D.paddedNorm • x.automorphyForm).thetaShift (x.periodPoint y) (x.thetaProduct p μ w) z =
      x.multiplier (x.periodPoint y) ^ D.paddedNorm *
        x.automorphyForm.riemannPhase (x.intAction D.rescaledBeta (x.periodPoint y))
          (x.torsionLift ↑(∑ k : K, star (p k).1 • μ k)) *
        x.thetaProduct p (μ + (fun c : 𝓞 E × 𝓞 E ↦ c.1 • ⟨frameTorsionClass g y, hy⟩) ∘ p) w z := by
  -- Apply `thetaShift_thetaProduct` with `t = ∑ ā_k μ_k` itself (so `ht` is `rfl`) and the point
  -- `β u`, which lies in the lattice over `D.dualTorsion`.
  refine x.thetaShift_thetaProduct hp (t := ∑ k, star (p k).1 • μ k) rfl
    (x.intAction_rescaledBeta_mem_latticeOver le_rfl (x.mem_latticeOver.mpr hy)) (fun k ↦ ?_) z
  -- `a_k u` is the image of the rational vector `a_k • y`, whose class is `a_k [y]`; the theta law
  -- (`PeriodMap.thetaShift_thetaCoord`) for it gives the factor for `k`.
  have h_class : frameTorsionClass g ((p k).1 • y) =
      (((p k).1 • ⟨frameTorsionClass g y, hy⟩ : D.dualTorsion) : AdelicTorsion E D.Index) :=
        map_smul ..
  rw [x.intAction_periodPoint]
  simpa [intAction, smul_comm (cmEmbedding (p k).1.val), add_comm, bicharacter] using
    x.thetaShift_thetaCoord h_class (μ k)

/-- For a Riemann tuple `p` (`hp`) with `∑ k, star (p k).1 • μ k = t` (`hμ`), the theta product
`x.thetaProduct p μ w` belongs to the theta space of degree `D.paddedNorm` for the lattice
`x.latticeOver D.rTorsion`, with multiplier `x.multiplier ^ D.paddedNorm` twisted by the Riemann
phase of `x.torsionLift t`. -/
private lemma thetaProduct_mem_thetaSpace (hp : IsRiemannTuple p D)
    (hμ : ∑ k : K, star (p k).1 • μ k = t) :
    x.thetaProduct p μ w ∈
      (D.paddedNorm • x.automorphyForm).thetaSpace (L := x.latticeOver D.rTorsion) fun l ↦
        (x.multiplier ^ D.paddedNorm) l * x.automorphyForm.riemannPhase l (x.torsionLift t) := by
  have hr : D.paddedNorm ≠ 0 := x.hasGoodReduction_one.one_lt.ne_bot
  have h_le : x.latticeOver D.rTorsion ≤ x.latticeOver D.lagrangian :=
    x.latticeOver_mono D.torsion_mem_lagrangian
  have h_diff (s : D.dualTorsion) : Differentiable ℂ (x.thetaCoord s) :=
    (x.thetaCoord_mem_thetaSpace s).1
  refine ⟨by fun_prop [thetaProduct], fun l hl z ↦ ?_⟩
  -- Each factor is a theta function for `x.latticeOver D.lagrangian`, which contains the
  -- multiples of `l`.
  have h_mem (k : K) : x.intAction (p k).1 l ∈ x.latticeOver D.lagrangian :=
    h_le <| (x.nsmul_mem_latticeOver hr).mp <| by
      rw [← map_nsmul]
      exact x.intAction_mem_periodLattice (p k).1 _ ((x.nsmul_mem_latticeOver hr).mpr hl)
  simp only [Pi.pow_apply]
  rw [mul_right_comm,
    ← x.thetaShift_thetaProduct hp hμ (x.latticeOver_mono D.lagrangian_le_dualTorsion (h_le hl))
      fun k ↦
    thetaShift_of_mem (x.thetaCoord_mem_thetaSpace_lagrangian _) (h_mem k)]
  simp [field, thetaShift_apply, exp_add, exp_neg]

/-- Multiplying the `-x.torsionLift s` and `x.torsionLift s` twisted translates of two Riemann
theta products with the same weighted index sum `t` cancels the canonical multiplier and phase
factors, leaving the product with `μ k` shifted by `-(p k).1 • s` and `μ' k` by `(q k).1 • s`. -/
private lemma thetaShift_neg_mul_thetaShift_thetaProduct (hp : IsRiemannTuple p D)
    (ht : ∑ k : K, star (p k).1 • μ k = t) {q : K → 𝓞 E × 𝓞 E}
    (hq : IsRiemannTuple q D) (ht' : ∑ k : K, star (q k).1 • μ' k = t) (s : D.dualTorsion)
    (z₀ z : V) :
    (D.paddedNorm • x.automorphyForm).thetaShift (-x.torsionLift s) (x.thetaProduct p μ w) z₀ *
        (D.paddedNorm • x.automorphyForm).thetaShift (x.torsionLift s) (x.thetaProduct q μ' w) z =
      x.thetaProduct p (μ - (fun c : 𝓞 E × 𝓞 E ↦ c.1 • s) ∘ p) w z₀ *
        x.thetaProduct q (μ' + (fun c : 𝓞 E × 𝓞 E ↦ c.1 • s) ∘ q) w z := by
  -- The factors for `-s` and `s` cancel: the multiplier at the lift of `s`, written as an
  -- exponential, has `2 r`-th power `1` (`PeriodMap.riemannPhase_rescaledBeta_eq`).
  have h_multiplier_sq :
      (cexp (Real.pi * I *
        (x.automorphyForm.riemannForm (x.intAction D.rescaledBeta
          (x.realEquiv (toRealVectors (ratLift g s))))
          (x.realEquiv (toRealVectors (ratLift g s))) : ℂ)) ^ D.paddedNorm) ^ 2 = 1 := by
    simpa [two_mul, add_mul, sq, torsionLift, periodPoint, canonicalMultiplier, exp_add, mul_pow]
      using congrArg (fun c : ℂ ↦ c ^ D.paddedNorm)
        (x.riemannPhase_rescaledBeta_eq (x.torsionLift_mem_latticeOver s)
          (x.torsionLift_mem_latticeOver s) rfl)
  have h_neg : -x.torsionLift s = x.periodPoint (-ratLift g s) := by simp [torsionLift, periodPoint]
  have h_neg_s : (⟨-s.val, neg_mem s.property⟩ : D.dualTorsion) = -s := rfl
  -- Translation by `∓` the lift of `s` shifts the indices (`thetaShift_periodPoint_thetaProduct`).
  rw [h_neg, torsionLift, x.thetaShift_periodPoint_thetaProduct (y := -ratLift g s) (by simp) hp,
    x.thetaShift_periodPoint_thetaProduct (y := ratLift g s) (by simp) hq]
  simp [ht, ht', field, sub_eq_add_neg, ← smul_neg, periodPoint, canonicalMultiplier, exp_neg,
    thetaProduct, h_neg_s, h_multiplier_sq]

/-- Adding any dual-lattice element `u` to the torsion lifts `x.torsionLift s` permutes them
modulo `x.latticeOver D.rTorsion` via `Equiv.addLeft`: `u` is the image of a rational vector
`y`, and the permutation sends `s` to the class of `y` plus `s`. -/
private lemma torsionLift_permutes_mod_latticeOver
    (h_dual :
      (D.paddedNorm • x.automorphyForm).dualLattice (L := x.latticeOver D.rTorsion) =
        x.latticeOver D.dualTorsion)
    (u :
      (D.paddedNorm • x.automorphyForm).dualLattice (L := x.latticeOver D.rTorsion)) :
    ∃ e : D.dualTorsion ≃ D.dualTorsion, ∀ s : D.dualTorsion,
      ↑(u +
        (⟨x.torsionLift s, h_dual.ge (x.torsionLift_mem_latticeOver s)⟩ :
          (D.paddedNorm • x.automorphyForm).dualLattice (L := x.latticeOver D.rTorsion)) -
        (⟨x.torsionLift (e s), h_dual.ge (x.torsionLift_mem_latticeOver (e s))⟩ :
          (D.paddedNorm • x.automorphyForm).dualLattice (L := x.latticeOver D.rTorsion))) ∈
        x.latticeOver D.rTorsion := by
  obtain ⟨y, hy, hyu⟩ := h_dual.le u.property
  use .addLeft ⟨_, hy⟩
  have h_class_zero (a : AdelicTorsion E D.Index) :
      frameTorsionClass g (y + ratLift g a - ratLift g (frameTorsionClass g y + a)) = 0 := by simp
  simp [← hyu, ← map_add, ← map_sub, torsionLift, h_class_zero]

/-- Let `x` be a theta torus on `V` for the PEL datum `D`, and let `t` be a class in
`T = D.dualTorsion` whose Riemann phase twists the multiplier. Here `r` is `D.paddedNorm`, `T[r]`
is `D.rTorsion`, and `B` is `x.automorphyForm`. For any two theta functions `f₁` and `f₂` of degree
`r` for `x.latticeOver T[r]` with multiplier `x.multiplier ^ r` twisted by the Riemann phase of
`x.torsionLift t` (`hf₁`, `hf₂`), and any `z₀ z : V`, `√[T : T[r]]` times the sum over `s ∈ T` of
`(r • B).thetaShift (-x.torsionLift s) f₁ z₀ * (r • B).thetaShift (x.torsionLift s) f₂ z` equals
`|T| * f₂ z₀ * f₁ z`. -/
private lemma sum_thetaShift_neg_mul_thetaShift [Fintype D.dualTorsion] {f₁ f₂ : V → ℂ}
    (hf₁ : f₁ ∈ (D.paddedNorm • x.automorphyForm).thetaSpace (L := x.latticeOver D.rTorsion)
      fun l ↦ (x.multiplier ^ D.paddedNorm) l *
        x.automorphyForm.riemannPhase l (x.torsionLift t))
    (hf₂ : f₂ ∈ (D.paddedNorm • x.automorphyForm).thetaSpace (L := x.latticeOver D.rTorsion)
      fun l ↦ (x.multiplier ^ D.paddedNorm) l *
        x.automorphyForm.riemannPhase l (x.torsionLift t))
    (z₀ z : V) :
    ((D.rTorsion.relIndex D.dualTorsion).sqrt : ℂ) *
        ∑ s : D.dualTorsion,
          (D.paddedNorm • x.automorphyForm).thetaShift (-x.torsionLift s) f₁ z₀ *
          (D.paddedNorm • x.automorphyForm).thetaShift (x.torsionLift s) f₂ z =
      Fintype.card D.dualTorsion * f₂ z₀ * f₁ z := by
  have hr : D.paddedNorm ≠ 0 := x.hasGoodReduction_one.one_lt.ne_bot
  have h_le : x.latticeOver D.rTorsion ≤ x.latticeOver D.lagrangian :=
    x.latticeOver_mono D.torsion_mem_lagrangian
  -- The dual lattice of `x.latticeOver D.rTorsion` for `r • x.automorphyForm` is
  -- `x.latticeOver D.dualTorsion`.
  have h_dual : (D.paddedNorm • x.automorphyForm).dualLattice (L := x.latticeOver D.rTorsion) =
      x.latticeOver D.dualTorsion := by
    rw [← x.dualLattice_periodLattice]
    refine le_antisymm (dualLattice_nsmul_le hr fun _ ↦ (x.nsmul_mem_latticeOver hr).mp) ?_
    intro u hu l hl
    -- `r • l` lies in `x.periodLattice`, which pairs integrally with `u`.
    simpa using hu _ ((x.nsmul_mem_latticeOver hr).mpr hl)
  have h_discrete : DiscreteTopology (x.latticeOver D.rTorsion) :=
    x.discreteTopology_latticeOver_lagrangian.of_subset h_le
  let pt (s : D.dualTorsion) : (D.paddedNorm • x.automorphyForm).dualLattice
      (L := x.latticeOver D.rTorsion) :=
    ⟨x.torsionLift s, h_dual.ge (x.torsionLift_mem_latticeOver s)⟩
  -- Adding `u` permutes the lifts `pt s` modulo `x.latticeOver D.rTorsion`.
  have h_perm (u : (D.paddedNorm • x.automorphyForm).dualLattice (L := x.latticeOver D.rTorsion)) :
      ∃ e : D.dualTorsion ≃ D.dualTorsion, ∀ s : D.dualTorsion,
        ↑(u + pt s - pt (e s)) ∈ x.latticeOver D.rTorsion :=
    x.torsionLift_permutes_mod_latticeOver h_dual u
  -- The Appell–Humbert datum of degree `r` for which `f₁` and `f₂` are theta functions.
  have h_datum : IsAppellHumbert (L := x.latticeOver D.rTorsion) (D.paddedNorm • x.automorphyForm)
      fun l ↦ (x.multiplier ^ D.paddedNorm) l * x.automorphyForm.riemannPhase l (x.torsionLift t) :=
    ((x.isAppellHumbert_of_le h_le).nsmul _).mul_riemannPhase (x.torsionLift t) x.automorphyForm
  -- Schur orthogonality for the translates by the lifts `pt s`.
  rw [← x.relIndex_latticeOver, ← h_dual]
  exact h_datum.sum_shift_mul_shift (hp := x.isPosRiemann.nsmul hr) D.dualTorsion pt h_perm
    ⟨f₂, hf₂⟩ ⟨f₁, hf₁⟩ z₀ z

/-- Riemann's theta relation in one variable. Here x is a theta torus on V for the PEL datum `D`.
T = `D.dualTorsion` is the finite group of classes pairing trivially with all integral vectors, r =
`D.paddedNorm` ≥ 3, and T[r] = `D.rTorsion` is the r-torsion of T. For a tuple p = (a, b) with
values in 𝓞 E, `x.thetaProduct p μ w` is P(μ; z) = ∏_k θ_{μ_k}(a_k z + b_k w), where θ_s =
`x.thetaCoord s`.

Let p = (a, b) satisfy ∑ ā a = r, ∑ ā b = 0 (`hp`) and ∑ ā μ = t. Let q = (a', b') satisfy the same
with μ' in place of μ, and write P' for the product attached to q. Then |T| P'(μ'; 0) P(μ; z) = √[T
: T[r]] ∑_{s ∈ T} P(μ − a s; 0) P'(μ' + a' s; z), with both products taken at the same point w. -/
lemma riemann_relation (hp : IsRiemannTuple p D)
    (ht : ∑ k : K, star (p k).1 • μ k = t) {q : K → 𝓞 E × 𝓞 E} (hq : IsRiemannTuple q D)
    (ht' : ∑ k : K, star (q k).1 • μ' k = t) [Fintype D.dualTorsion] (z : V) :
    Fintype.card D.dualTorsion * x.thetaProduct q μ' w 0 * x.thetaProduct p μ w z =
      (D.rTorsion.relIndex D.dualTorsion).sqrt *
        ∑ s : D.dualTorsion,
          x.thetaProduct p (μ - (fun c : 𝓞 E × 𝓞 E ↦ c.1 • s) ∘ p) w 0 *
            x.thetaProduct q (μ' + (fun c : 𝓞 E × 𝓞 E ↦ c.1 • s) ∘ q) w z := by
  -- Both products `x.thetaProduct p μ w` and `x.thetaProduct q μ' w` are theta functions of
  -- degree `r` for `x.latticeOver D.rTorsion`; apply Schur orthogonality over the lifts of
  -- `D.dualTorsion` at `0` and `z`.
  rw [← x.sum_thetaShift_neg_mul_thetaShift (x.thetaProduct_mem_thetaSpace hp ht)
    (x.thetaProduct_mem_thetaSpace hq ht') 0 z]
  congr with s
  exact x.thetaShift_neg_mul_thetaShift_thetaProduct hp ht hq ht' s 0 z

/-- Let `θ_o(0)` have the largest valuation among the theta constants `θ_t(0)` (`ho`), and let that
valuation be at most those of `θ_{s-u}(0)` and `θ_{-u}(0)` (`h_best`). Then each of `θ_u(0)`,
`θ_{-u}(0)`, `θ_{s-u}(0)` has the largest valuation. -/
private lemma valuation_thetaCoord_le_of_le_inf {s u o : D.dualTorsion}
    (ho : ∀ t : D.dualTorsion, v (x.thetaCoord t 0) ≤ v (x.thetaCoord o 0))
    (h_best : v (x.thetaCoord o 0) ≤ v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0)) :
    ∀ i ∈ [u, -u, s - u], ∀ t : D.dualTorsion, v (x.thetaCoord t 0) ≤ v (x.thetaCoord i 0) := by
  -- The symmetry `PeriodMap.exists_thetaCoord_sign_smul`, used twice at `0`, carries the bound
  -- from `-u` to `u`; for `-u` and `s - u` the bound is `h_best` with `ho`.
  obtain ⟨η, hη⟩ := x.exists_thetaCoord_sign_smul (-1)
  have h_symm (t : D.dualTorsion) : x.thetaCoord t 0 = η * x.thetaCoord (-t) 0 := by
    simpa using hη 0 t
  have h_neg (t) : v (x.thetaCoord t 0) ≤ v (x.thetaCoord (-u) 0) :=
    (ho t).trans (h_best.trans inf_le_right)
  simp only [List.forall_mem_cons]
  refine ⟨fun t ↦ ?_, h_neg, fun t ↦ (ho t).trans (h_best.trans inf_le_left), by simp⟩
  calc v (x.thetaCoord t 0) = v η * v (x.thetaCoord (-t) 0) := by rw [h_symm, map_mul]
    _ ≤ v η * v (x.thetaCoord (-u) 0) := by grw [h_neg (-t)]
    _ = v (x.thetaCoord u 0) := by rw [h_symm u, map_mul]

/-- Let `r = D.paddedNorm = 2 + n + 1` (`hr_eq`), let `θ_o(0)` have the largest valuation among
the theta constants `θ_t(0)` (`ho`), and let `u` maximize `min (v (θ_{s - t}(0))) (v (θ_{-t}(0)))`
over `t` (`hu`). If `v (θ_t(z)) ≤ C` for every `t` (`hz`), then
`v (|T| θ_o(0) ^ r (θ_s(z) θ_{r o - s}(z) θ_0(z) ^ (n + 1)))` is at most
`min (v (θ_{s - u}(0))) (v (θ_{-u}(0))) * v (θ_o(0)) ^ (n + 2) * C ^ r`. Here `T = D.dualTorsion`
and `θ_t = x.thetaCoord t`. -/
private lemma valuation_card_mul_thetaCoord_le [Fintype D.dualTorsion] {s o u : D.dualTorsion}
    {n : ℕ} (hr_eq : D.paddedNorm = 2 + n + 1)
    (ho : ∀ t : D.dualTorsion, v (x.thetaCoord t 0) ≤ v (x.thetaCoord o 0))
    (hu : ∀ t : D.dualTorsion, v (x.thetaCoord (s - t) 0) ⊓ v (x.thetaCoord (-t) 0) ≤
      v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0))
    {z : V} {C : ℝ≥0} (hz : ∀ t : D.dualTorsion, v (x.thetaCoord t z) ≤ C) :
    v ((Fintype.card D.dualTorsion : ℂ) * x.thetaCoord o 0 ^ D.paddedNorm *
        (x.thetaCoord s z * x.thetaCoord (D.paddedNorm • o - s) z * x.thetaCoord 0 z ^ (n + 1))) ≤
      (v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0)) *
        v (x.thetaCoord o 0) ^ (n + 2) * C ^ D.paddedNorm := by
  set top : ℝ≥0 := v (x.thetaCoord o 0)
  set best : ℝ≥0 := v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0)
  let κ : Type := Option (Fin 2 ⊕ Fin n)
  let ν : κ → D.dualTorsion := fun i ↦ i.elim (D.paddedNorm • o - s) (Sum.elim ![s, 0] 0)
  let oneZero : κ → 𝓞 E × 𝓞 E := const κ (1, 0)
  have h_one : IsRiemannTuple oneZero D := by simp [IsRiemannTuple, oneZero, κ, hr_eq]
  -- `|T| θ_o(0) ^ r P(ν; z) = √index ∑ t, P(ν - t; 0) θ_{o + t}(z) ^ r`, where `P(ν; ·)` is the
  -- product of the `θ_{ν i}`.
  have h_sum : ∑ i : κ, star (oneZero i).1 • ν i = ∑ i : κ, star (oneZero i).1 • const κ o i := by
    simp [oneZero, κ, ν, hr_eq]
  have h_lhs :
      (Fintype.card D.dualTorsion : ℂ) * x.thetaCoord o 0 ^ D.paddedNorm *
          (x.thetaCoord s z * x.thetaCoord (D.paddedNorm • o - s) z * x.thetaCoord 0 z ^ (n + 1)) =
        Fintype.card D.dualTorsion * x.thetaProduct oneZero (const κ o) 0 0 *
          x.thetaProduct oneZero ν 0 z := by
    simp [oneZero, κ, ν, hr_eq, thetaProduct, pow_add, sq, mul_comm, mul_left_comm, mul_assoc]
  -- Bound each term on the right of Riemann's relation (ultrametric inequality): one constant is
  -- at most `best`, the others at most `top`. `v.leSubmodule c` is the set of `y` with `v y ≤ c`.
  rw [h_lhs, x.riemann_relation (w := 0) h_one h_sum h_one rfl z]
  change _ ∈ v.leSubmodule _
  refine Submodule.smul_mem _ (Nat.cast (D.rTorsion.relIndex D.dualTorsion).sqrt)
    (sum_mem fun t _ ↦ ?_)
  have h_pair : v (x.thetaCoord (s - t) 0) * v (x.thetaCoord (-t) 0) ≤ best * top := by
    grw [← min_mul_max, hu t, max_le (ho (s - t)) (ho (-t))]
  calc v _ = v (x.thetaCoord (D.paddedNorm • o - s - t) 0) *
        (v (x.thetaCoord (s - t) 0) * v (x.thetaCoord (-t) 0) * v (x.thetaCoord (-t) 0) ^ n) *
        v (x.thetaCoord (o + t) z) ^ D.paddedNorm := by
          simp [oneZero, κ, ν, hr_eq, thetaProduct]
    _ ≤ top * (best * top * top ^ n) * C ^ D.paddedNorm := by
      grw [h_pair, ho (D.paddedNorm • o - s - t), ho (-t), hz]
    _ = _ := by ring

/-- The bound on the values of the size function in the proof of
`exists_forall_valuation_thetaCoord_zero_le`. Let `r = D.paddedNorm = k + 3` and `v |T| = 1` (`hv`),
let `θ_o(0)` have the largest valuation `top` among the theta constants (`ho`), and let `u`
maximise `min (v θ_{s-t}(0)) (v θ_{-t}(0))` over `t`, with maximum `best` (`hu`). If every
`v θ_t(z)` is at most `v (exp (B(z, z) / 2)) ρ` (`h_le`), `ρ` the norm of `θ_0`, then at each
torsion point `z` the product of the sizes (`New.ThetaTori.LatticeForm.sizeAt`) of `θ_s`,
`θ_{r o - s}` and `θ_0 ^ (k + 1)`, times `top`, is at most `best ρ ^ r`. The proof applies Riemann's
relation and the ultrametric inequality. Here `T = D.dualTorsion` and `B = x.automorphyForm`. -/
private lemma mul_sizeAt_le_inf_mul_thetaNorm_pow [Fintype D.dualTorsion] {s o u : D.dualTorsion}
    {k : ℕ} (hr_eq : D.paddedNorm = 2 + k + 1) (hv : v (Fintype.card D.dualTorsion) = 1)
    (ho : ∀ t : D.dualTorsion, v (x.thetaCoord t 0) ≤ v (x.thetaCoord o 0))
    (hu : ∀ t : D.dualTorsion, v (x.thetaCoord (s - t) 0) ⊓ v (x.thetaCoord (-t) 0) ≤
      v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0))
    (h_le : ∀ (t : D.dualTorsion) (z : torsionPoints x.periodLattice),
      v (x.thetaCoord t z) ≤ v (exp (x.automorphyForm z z / 2)) * x.automorphyForm.thetaNorm v
        (x.thetaCoord 0))
    (z : torsionPoints x.periodLattice) :
    v (x.thetaCoord o 0) *
        (x.automorphyForm.sizeAt v (x.thetaCoord s) * x.automorphyForm.sizeAt v
          (x.thetaCoord (D.paddedNorm • o - s)) *
          ((k + 1) • x.automorphyForm).sizeAt v (x.thetaCoord 0 ^ (k + 1))) z ≤
      (v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0)) *
        x.automorphyForm.thetaNorm v (x.thetaCoord 0) ^ D.paddedNorm := by
  rcases eq_or_ne (x.thetaCoord o 0) 0 with h_top | h_top
  · simp [h_top]
  set top : ℝ≥0 := v (x.thetaCoord o 0)
  set best : ℝ≥0 := v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0)
  set ρ : ℝ≥0 := x.automorphyForm.thetaNorm v (x.thetaCoord 0)
  set φ := x.automorphyForm.sizeAt v (x.thetaCoord s) * x.automorphyForm.sizeAt v
    (x.thetaCoord (D.paddedNorm • o - s)) *
    ((k + 1) • x.automorphyForm).sizeAt v (x.thetaCoord 0 ^ (k + 1))
  -- Apply `valuation_card_mul_thetaCoord_le` at `z` with `C = e * ρ` (where
  -- `e = v (exp (B(z, z) / 2))`) and compare with the goal: the product of theta coordinates has
  -- valuation `φ z * e ^ r`, and the constant factor has valuation `top ^ r`.
  have h_φ : φ z * v (exp (x.automorphyForm z z / 2)) ^ D.paddedNorm =
      v (x.thetaCoord s z * x.thetaCoord (D.paddedNorm • o - s) z *
        x.thetaCoord 0 z ^ (k + 1)) := by
    simp only [φ, Pi.mul_apply, sizeAt_pow, Pi.pow_apply]
    simp [sizeAt, hr_eq, thetaShift_apply, exp_neg, field, pow_add, mul_pow]
  have h_const :
      v ((Fintype.card D.dualTorsion : ℂ) * x.thetaCoord o 0 ^ D.paddedNorm) =
        top ^ D.paddedNorm := by
    simp [hv, top]
  have h_e_pos : 0 < v (exp (x.automorphyForm z z / 2)) := by simp [Valuation.pos_iff, exp_ne_zero]
  have h_top_pos : 0 < top := by simpa [top, Valuation.pos_iff] using h_top
  refine le_of_mul_le_mul_left ?_ (mul_pos (pow_pos h_top_pos (k + 2))
    (pow_pos h_e_pos D.paddedNorm))
  calc top ^ (k + 2) * v (exp (x.automorphyForm z z / 2)) ^ D.paddedNorm * (top * φ z)
      = v ((Fintype.card D.dualTorsion : ℂ) * x.thetaCoord o 0 ^ D.paddedNorm *
          (x.thetaCoord s z * x.thetaCoord (D.paddedNorm • o - s) z *
            x.thetaCoord 0 z ^ (k + 1))) := by
        rw [map_mul, h_const, ← h_φ, hr_eq]
        ring
    _ ≤ best * top ^ (k + 2) * (v (exp (x.automorphyForm z z / 2)) * ρ) ^ D.paddedNorm :=
        x.valuation_card_mul_thetaCoord_le hr_eq ho hu fun t ↦ h_le t z
    _ = top ^ (k + 2) * v (exp (x.automorphyForm z z / 2)) ^ D.paddedNorm *
          (best * ρ ^ D.paddedNorm) := by ring

/-- Under good reduction at `v` (`h_good`, see `New.ThetaTori.HasGoodReduction`) and
`v |T| = 1` (`hv`), for every `s` in `T = D.dualTorsion` there is `u` such that each of the theta
constants `θ_u(0)`, `θ_{-u}(0)`, `θ_{s-u}(0)` has the largest valuation among all `θ_t(0)`. So `s`
is both a sum `u + (s - u)` and a difference `(s - u) - (-u)` of such indices. -/
lemma exists_forall_valuation_thetaCoord_zero_le
    (h_good : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
    (hv : v (Nat.card D.dualTorsion) = 1) (s : D.dualTorsion) :
    ∃ u : D.dualTorsion, ∀ i ∈ [u, -u, s - u], ∀ t : D.dualTorsion,
      v (x.thetaCoord t 0) ≤ v (x.thetaCoord i 0) := by
  -- Let `top` be the largest of the `v (θ_t 0)`, taken at `o`, and `best` the largest of the minima
  -- of `v (θ_{s - t} 0)` and `v (θ_{-t} 0)`, taken at `u`. Riemann's relation for
  -- `θ_{r o - s} θ_s θ_0 ^ (r - 2)` and `θ_o ^ r`, with the multiplicative norm, gives
  -- `top ≤ best`. Here `r = D.paddedNorm`.
  cases nonempty_fintype D.dualTorsion
  obtain ⟨k, hr_eq⟩ : ∃ k : ℕ, D.paddedNorm = 2 + k + 1 :=
    Nat.exists_eq_add_of_lt D.three_le_paddedNorm
  obtain ⟨o, ho⟩ := exists_max fun t : D.dualTorsion ↦ v (x.thetaCoord t 0)
  obtain ⟨u, hu⟩ := exists_max fun t : D.dualTorsion ↦
    v (x.thetaCoord (s - t) 0) ⊓ v (x.thetaCoord (-t) 0)
  set top : ℝ≥0 := v (x.thetaCoord o 0)
  set best : ℝ≥0 := v (x.thetaCoord (s - u) 0) ⊓ v (x.thetaCoord (-u) 0)
  suffices h_best : top ≤ best from ⟨u, x.valuation_thetaCoord_le_of_le_inf ho h_best⟩
  -- All `x.thetaCoord t` have the same norm `ρ > 0`.
  set ρ : ℝ≥0 := x.automorphyForm.thetaNorm v (x.thetaCoord 0)
  have hρ : 0 < ρ := h_good.thetaNorm_pos (x.thetaCoord_mem_thetaSpace 0) (x.thetaCoord_ne_zero 0)
  have h_size_mem (t : D.dualTorsion) : x.automorphyForm.sizeAt v (x.thetaCoord t) ∈
      x.automorphyForm.sizes v :=
    .of_mem_thetaSpace h_good.toIsAmpleType (x.thetaCoord_mem_thetaSpace t)
  have h_le (t : D.dualTorsion) (z : torsionPoints x.periodLattice) :
      v (x.thetaCoord t z) ≤ v (exp (x.automorphyForm z z / 2)) * ρ := by
    simpa [sizeAt, field, thetaNorm_thetaCoord, thetaShift_apply, exp_neg, Valuation.pos_iff] using
      le_iSup_of_mem_sizes (h_size_mem t) z
  -- The norm is multiplicative, so the size `φ` of the product has norm `ρ ^ r`.
  set φ := x.automorphyForm.sizeAt v (x.thetaCoord s) * x.automorphyForm.sizeAt v
    (x.thetaCoord (D.paddedNorm • o - s)) *
    ((k + 1) • x.automorphyForm).sizeAt v (x.thetaCoord 0 ^ (k + 1))
  have h_sz_mul : x.automorphyForm.sizeAt v (x.thetaCoord s) * x.automorphyForm.sizeAt v
      (x.thetaCoord (D.paddedNorm • o - s)) ∈ (x.automorphyForm + x.automorphyForm).sizes v := by
    simpa [Pi.mul_def] using mul_shift_mem_sizes (h_size_mem s) (h_size_mem (D.paddedNorm • o - s))
      0
  have h_norm : iSup φ = ρ ^ D.paddedNorm := by
    rw [h_good.hasMultiplicativeNorm h_sz_mul
        (.of_mem_thetaSpace (h_good.nsmul k.succ_ne_zero) (pow (x.thetaCoord_mem_thetaSpace 0) _)),
      h_good.hasMultiplicativeNorm (h_size_mem _) (h_size_mem _)]
    grind [thetaNorm_pow, thetaNorm_thetaCoord]
  -- It suffices to bound the values of `φ`: take the supremum and cancel `ρ ^ r`.
  suffices h_value : ∀ z : torsionPoints x.periodLattice, top * φ z ≤ best * ρ ^ D.paddedNorm by
    exact le_of_mul_le_mul_right (by simpa [h_norm] using mul_iSup_le h_value)
      (pow_pos hρ D.paddedNorm)
  exact x.mul_sizeAt_le_inf_mul_thetaNorm_pow hr_eq (by simpa using hv) ho hu h_le

/-- Along a surjective ring map `φ : A →+* B`, every form of degree `d` over `B` is the image of a
form of degree `d` over `A`: mapping coefficients by `φ` is surjective on homogeneous
polynomials of degree `d`. -/
lemma surjective_map_homogeneous {σ A B : Type} [CommSemiring A] [CommSemiring B] {φ : A →+* B}
    (hφ : Surjective φ) (d : ℕ) :
    Surjective fun f : homogeneousSubmodule σ A d ↦
      (⟨f.val.map φ, f.property.map φ⟩ : homogeneousSubmodule σ B d) := by
  rintro ⟨g, hg⟩
  -- Lift `g` along `φ`, then project to its degree-`d` homogeneous component.
  obtain ⟨f, hf⟩ := MvPolynomial.map_surjective φ hφ g
  refine ⟨⟨homogeneousComponent d f, homogeneousComponent_mem _ _⟩, Subtype.ext ?_⟩
  simpa [map_homogeneousComponent, hf] using homogeneousComponent_eq_self hg

/-- A form `f` of degree `r ^ j` in the theta coordinates is small at the chart `c` if the theta
function `f(θ)` has norm (`New.ThetaTori.LatticeForm.thetaNorm` at `v` for `r ^ j • B`) below
`‖θ_c‖ ^ (r ^ j)`, the norm of `θ_c ^ (r ^ j)`. Here `r = D.paddedNorm` and
`B = x.automorphyForm`. -/
private def IsSmallForm (c : D.dualTorsion) (j : ℕ)
    (f : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)) : Prop :=
  (D.paddedNorm ^ j • x.automorphyForm).thetaNorm v
    (aeval x.thetaCoord (f : MvPolynomial D.dualTorsion v.valuationSubring)) <
    x.automorphyForm.thetaNorm v (x.thetaCoord c) ^ D.paddedNorm ^ j

/-- Under good reduction, the forms of degree `r ^ j` in the theta coordinates with integral
coefficients give exactly the norm ball of `θ_c ^ (r ^ j)`: the theta functions of `r ^ j • B` with
norm at most that of `θ_c ^ (r ^ j)` (`h_good.pow j` is good reduction for `r ^ j • B`). Here
`r = D.paddedNorm` and `B = x.automorphyForm`. -/
private lemma range_aeval_thetaCoord_eq_normBall
    (h_good : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
    (c : D.dualTorsion) (j : ℕ) :
    ((aeval x.thetaCoord).toLinearMap.domRestrict
      (homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j))).range =
      HasGoodReduction.normBall (D.paddedNorm ^ j • x.automorphyForm)
        (x.multiplier ^ D.paddedNorm ^ j) v
        (x.thetaCoord c ^ D.paddedNorm ^ j) := by
  rw [LinearMap.range_domRestrict, TauCeti.map_homogeneousSubmodule_aeval_eq_span_range_pow]
  exact x.formSpan_eq_normBall v h_good c j

/-- Under good reduction, multiplying a degree-`r ^ j` form `f` by `X c ^ e` to reach degree
`r ^ (j + 1)` preserves smallness at chart `c`, because both norm and radius scale by
`‖θ_c‖ ^ e > 0`. -/
private lemma isSmallForm_mul_X_pow_iff
    (h_good : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
    (c : D.dualTorsion) (j : ℕ)
    {f : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)}
    {f' : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ (j + 1))}
    {e : ℕ} (he_pos : 0 < e) (h_deg : D.paddedNorm ^ (j + 1) = D.paddedNorm ^ j + e)
    (hf' : f'.val = f.val * X c ^ e) :
    x.IsSmallForm c (j + 1) f' ↔ x.IsSmallForm c j f := by
  have hρ : 0 < x.automorphyForm.thetaNorm v (x.thetaCoord c) :=
    h_good.thetaNorm_pos (x.thetaCoord_mem_thetaSpace c) (x.thetaCoord_ne_zero c)
  have h_mul : (D.paddedNorm ^ (j + 1) • x.automorphyForm).thetaNorm v
      (aeval x.thetaCoord (f.val * X c ^ e)) =
        (D.paddedNorm ^ j • x.automorphyForm).thetaNorm v (aeval x.thetaCoord f.val) *
          x.automorphyForm.thetaNorm v (x.thetaCoord c) ^ e := by
    have h_mem_ball : aeval x.thetaCoord f.val ∈
        HasGoodReduction.normBall (D.paddedNorm ^ j • x.automorphyForm)
            (x.multiplier ^ D.paddedNorm ^ j) v
        (x.thetaCoord c ^ D.paddedNorm ^ j) :=
      (x.range_aeval_thetaCoord_eq_normBall h_good c j).le ⟨f, rfl⟩
    rw [map_mul, map_pow, aeval_X, h_deg, add_smul, ← thetaNorm_pow, LatticeForm.thetaNorm,
      sizeAt_mul]
    exact h_good.hasMultiplicativeNorm
      (.of_mem_thetaSpace (h_good.pow j).toIsAmpleType (Submodule.mem_inf.mp h_mem_ball).left)
      (.of_mem_thetaSpace (h_good.nsmul he_pos.ne') (pow (x.thetaCoord_mem_thetaSpace c) e))
  simp_rw [IsSmallForm, hf', h_mul, h_deg, pow_add, mul_lt_mul_iff_left₀ (pow_pos hρ e)]

section GoodReduction

variable [Field k] {φ : v.valuationSubring →+* k} (hφ : Surjective φ)
  (h_good : HasGoodReduction x.automorphyForm x.multiplier v D.paddedNorm)
include hφ h_good

/-- Smallness is read off from reductions at points that represent the dual lattice. Let `x` have
good reduction at `v` (`h_good`) and let `φ` map the valuation ring of `v` onto a field `k`. Let the
points `a b` represent the dual lattice of `r ^ j • B` modulo `x.periodLattice` (`ha`), and let
`p b` be integral coordinates of the theta vector at `a b` (`hp`). Then a form `f` of degree
`r ^ j` is small at `c` iff its reduction by `φ` vanishes at every point `φ ∘ p b`. Here
`r = D.paddedNorm` and `B = x.automorphyForm`. -/
private lemma isSmallForm_iff_forall_eval_map_eq_zero (c : D.dualTorsion) (j : ℕ) {I : Type}
    {a : I → V} {p : I → D.dualTorsion → v.valuationSubring}
    (ha : ∀ u : (D.paddedNorm ^ j • x.automorphyForm).dualLattice, ∃ b : I,
      a b - u ∈ x.periodLattice)
    (hp : ∀ b : I, IsIntegralCoords (fun s : D.dualTorsion ↦ x.thetaCoord s (a b)) (p b))
    (f : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)) :
    x.IsSmallForm c j f ↔ ∀ b : I, (f.val.map φ).eval (φ ∘ p b) = 0 := by
  let ev : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)
    →ₗ[v.valuationSubring] V → ℂ :=
    (aeval x.thetaCoord).toLinearMap.domRestrict
      (homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j))
  have h_max (y : v.valuationSubring) : φ y = 0 ↔ v y < 1 := by
    simp [← v.mem_maximalIdeal_iff, ← IsLocalRing.ker_eq_maximalIdeal φ hφ]
  -- By homogeneity the values of the forms at `p b` are integral coordinates of their values at
  -- `a b`; the power of a unit coordinate is a unit.
  have h_aff (b : I) : IsIntegralCoords (fun g ↦ ev g (a b)) fun g ↦ g.val.eval (p b) := by
    obtain ⟨s, hs_eq, i, hi_unit⟩ := hp b
    refine ⟨s ^ D.paddedNorm ^ j, fun g ↦ ?_, ⟨_, isHomogeneous_X_pow i _⟩, by simp [hi_unit]⟩
    simpa [ev, eval_eq, aeval_def, eval₂_eq, hs_eq, div_eq_inv_mul] using
      g.property.eval₂_const_mul (algebraMap ..) _ s⁻¹
  have h_ball : ev.range =
      HasGoodReduction.normBall (D.paddedNorm ^ j • x.automorphyForm)
        (x.multiplier ^ D.paddedNorm ^ j) v
        (x.thetaCoord c ^ D.paddedNorm ^ j) :=
    x.range_aeval_thetaCoord_eq_normBall h_good c j
  change (D.paddedNorm ^ j • x.automorphyForm).thetaNorm v (ev f) < x.automorphyForm.thetaNorm v
    (x.thetaCoord c) ^ D.paddedNorm ^ j ↔ _
  simpa [thetaNorm_pow, ← h_max, map_eval] using
    (h_good.pow j).thetaNorm_lt_iff_coords (pow (x.thetaCoord_mem_thetaSpace c) _)
      (pow_ne_zero _ (x.thetaCoord_ne_zero c)) h_ball ha h_aff f

/-- Smallness is read off at the points of the chart `c`. Under good reduction (`h_good`), with
`φ` onto a field and `q z` integral coordinates of the theta vector at every `z ∈ V` (`hq`), a
form `f` of degree `r ^ j` is small at `c` iff its reduction vanishes at each point `φ ∘ q z`
whose coordinate `c` is nonzero. Here `r = D.paddedNorm`. -/
private lemma isSmallForm_iff_forall_eval_map_eq_zero_of_ne_zero
    {q : V → D.dualTorsion → v.valuationSubring}
    (hq : ∀ z : V, IsIntegralCoords (fun s : D.dualTorsion ↦ x.thetaCoord s z) (q z))
      (c : D.dualTorsion) (j : ℕ)
    (f : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)) :
    x.IsSmallForm c j f ↔ ∀ z : V, φ (q z c) ≠ 0 → (f.val.map φ).eval (φ ∘ q z) = 0 := by
  -- Multiplying `f` by `X c ^ e` to reach degree `r ^ (j + 1)` preserves smallness. In that
  -- degree all points of `V` may be used, and `X c ^ e` vanishes exactly where coordinate `c` does.
  obtain ⟨e, he_pos, h_deg⟩ := lt_iff_exists_add.mp (Nat.pow_lt_pow_succ (n := j) h_good.one_lt)
  let f' : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ (j + 1)) :=
    ⟨f.val * X c ^ e, by simpa [h_deg] using f.property.mul (isHomogeneous_X_pow c e)⟩
  rw [← x.isSmallForm_mul_X_pow_iff h_good c j (f' := f') he_pos h_deg rfl,
    x.isSmallForm_iff_forall_eval_map_eq_zero hφ h_good c (j + 1)
      (fun u ↦ ⟨(u : V), by simp⟩) hq f']
  simp [f', he_pos.ne', or_iff_not_imp_right]

/-- Under good reduction at `v`, the space of degree-`r ^ j` homogeneous forms over `k` modulo an
ideal `J` whose pullback to `v.valuationSubring` consists of the small forms at `c` has the same
dimension over `k` as the degree-`r ^ j` theta space over `ℂ`. -/
private lemma finrank_imageMod_eq_finrank_thetaSpace (c : D.dualTorsion) (j : ℕ)
    (J : Ideal (MvPolynomial D.dualTorsion k))
    (h_ideal : ∀ f : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j),
      f.val.map φ ∈ J ↔ x.IsSmallForm c j f) :
    finrank k (imageMod J (homogeneousSubmodule D.dualTorsion k (D.paddedNorm ^ j))) =
      finrank ℂ ((D.paddedNorm ^ j • x.automorphyForm).thetaSpace
        (x.multiplier ^ D.paddedNorm ^ j)) := by
  let red : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j) →ₛₗ[φ]
    MvPolynomial D.dualTorsion k ⧸ J :=
    { toFun f := Ideal.Quotient.mk J (f.val.map φ)
      map_add' := by simp
      map_smul' c f := by
        have h_alg :
            algebraMap k (MvPolynomial D.dualTorsion k ⧸ J) (φ c) = Ideal.Quotient.mk J
              (C (φ c)) := rfl
        simp [Algebra.smul_def, h_alg] }
  have h_range : imageMod J (homogeneousSubmodule D.dualTorsion k (D.paddedNorm ^ j)) = span k
    (Set.range red) := by
    rw [← (imageMod ..).span_eq, map_coe, Set.image_eq_range,
      ← (surjective_map_homogeneous hφ _).range_comp]
    rfl
  have h_zero (f : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j)) :
      red f = 0 ↔ (D.paddedNorm ^ j • x.automorphyForm).thetaNorm v (aeval x.thetaCoord f.val) <
        (D.paddedNorm ^ j • x.automorphyForm).thetaNorm v
          (x.thetaCoord c ^ D.paddedNorm ^ j) := by
    rw [thetaNorm_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.trans (h_ideal f)
  have h_ball : ((aeval x.thetaCoord).toLinearMap.domRestrict
        (homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j))).range =
      HasGoodReduction.normBall (D.paddedNorm ^ j • x.automorphyForm)
          (x.multiplier ^ D.paddedNorm ^ j) v
      (x.thetaCoord c ^ D.paddedNorm ^ j) :=
    x.range_aeval_thetaCoord_eq_normBall h_good c j
  rw [h_range, (h_good.pow j).finrank_reduction_eq (pow (x.thetaCoord_mem_thetaSpace c) _)
    (pow_ne_zero _ (x.thetaCoord_ne_zero c)) h_ball hφ h_zero]

/-- Under good reduction at `v`, the space of degree-`r ^ j` homogeneous forms over `k` modulo an
ideal `J` whose pullback to `v.valuationSubring` consists of the small forms at `c` has dimension
`thetaRanks D.dualTorsion D.paddedNorm j`. -/
private lemma finrank_imageMod_eq_thetaRanks (c : D.dualTorsion) (j : ℕ)
    (J : Ideal (MvPolynomial D.dualTorsion k))
    (h_dual : (D.paddedNorm ^ j • x.automorphyForm).dualLattice =
      x.latticeOver (D.dualTorsion.comap (nsmulAddMonoidHom (D.paddedNorm ^ j))))
    (h_ideal : ∀ f : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j),
      f.val.map φ ∈ J ↔ x.IsSmallForm c j f) :
    finrank k (imageMod J (homogeneousSubmodule D.dualTorsion k (D.paddedNorm ^ j))) =
      thetaRanks D.dualTorsion D.paddedNorm j := by
  -- The rank is the dimension of the theta space of degree `r ^ j` ...
  rw [x.finrank_imageMod_eq_finrank_thetaSpace hφ h_good c j J h_ideal]
  -- ... whose square is the index of `x.periodLattice` in the dual lattice.
  rw [← Nat.sqrt_eq' (finrank ..),
    (h_good.pow j).finrank_thetaSpace_sq (hp := (h_good.pow j).isPosRiemann), h_dual,
    x.relIndex_latticeOver]
  simp [thetaRanks]

/-- Under good reduction of a theta torus `x` over a PEL datum `D` at a valuation `v` (`h_good`)
with a surjective ring map `φ : v.valuationSubring →+* k` onto a field `k` (`hφ`), a homogeneous
form `f₀` of degree `r ^ j` over `k` (`hf₀`) lies in `J : Ideal (MvPolynomial D.dualTorsion k)`
iff it vanishes at `fun s ↦ (N b).transition (chart b) s (CommRingCat.of k) s₀` for every
`b : D.levelTorsion`, where `r = D.paddedNorm`. Here `j ≤ D.exponentBound` (`hj`), `h_dual`
identifies `(r ^ j • x.automorphyForm).dualLattice` with
`x.latticeOver (D.dualTorsion.comap (nsmulAddMonoidHom (r ^ j)))`, the degree-`r ^ j` forms over
`v.valuationSubring` whose reductions along `φ` lie in `J` are the small forms at chart `c`
(`h_ideal`), each `pₗ l` gives integral coordinates of the theta vector at `x.torsionLift l`
(`hp_coords`), each line bundle `N l` on a scheme `S` has homogeneous coordinates `φ ∘ pₗ l` at
`s₀ : AlgebraicGeometry.Spec (CommRingCat.of k) ⟶ S` (`hN_coords`), and `s₀` lands in
`(N l).opens (chart l)` (`h_chart`). -/
private lemma mem_iff_forall_eval_transition_eq_zero (c : D.dualTorsion) (j : ℕ)
    (hj : j ≤ D.exponentBound) (J : Ideal (MvPolynomial D.dualTorsion k))
    (h_dual : (D.paddedNorm ^ j • x.automorphyForm).dualLattice =
      x.latticeOver (D.dualTorsion.comap (nsmulAddMonoidHom (D.paddedNorm ^ j))))
    (h_ideal : ∀ f : homogeneousSubmodule D.dualTorsion v.valuationSubring (D.paddedNorm ^ j),
      f.val.map φ ∈ J ↔ x.IsSmallForm c j f)
    {pₗ : D.levelTorsion → D.dualTorsion → v.valuationSubring}
    (hp_coords : ∀ l : D.levelTorsion,
      IsIntegralCoords (fun s : D.dualTorsion ↦ x.thetaCoord s (x.torsionLift l)) (pₗ l))
    {S : AlgebraicGeometry.Scheme} {s₀ : AlgebraicGeometry.Spec (CommRingCat.of k) ⟶ S}
    {N : D.levelTorsion → LineBundle S D.dualTorsion}
    (hN_coords : ∀ l : D.levelTorsion, (N l).IsHomogeneousCoords s₀ fun s ↦ φ (pₗ l s))
    {chart : D.levelTorsion → D.dualTorsion}
    (h_chart : ∀ l : D.levelTorsion, LandsIn s₀ ((N l).opens (chart l)))
    (f₀ : MvPolynomial D.dualTorsion k)
    (hf₀ : f₀ ∈ homogeneousSubmodule D.dualTorsion k (D.paddedNorm ^ j)) :
    f₀ ∈ J ↔ ∀ b : D.levelTorsion,
      eval (fun s ↦ (N b).transition (chart b) s (CommRingCat.of k) s₀) f₀ = 0 := by
  -- For `j ≤ D.exponentBound` the level points represent the dual lattice in degree `r ^ j`
  -- modulo `x.periodLattice`: its classes are killed by the level (`D.mem_torsionBy_level`).
  have h_repr : ∀ u : (D.paddedNorm ^ j • x.automorphyForm).dualLattice, ∃ l : D.levelTorsion,
      x.torsionLift l - u ∈ x.periodLattice := by
    rw [h_dual]
    rintro ⟨_, y, hy_class, rfl⟩
    use ⟨_, D.mem_torsionBy_level _ hj _ hy_class⟩
    simp [torsionLift, sub_mem_periodLattice_iff]
  -- `f₀` is the reduction of a form `f` over the valuation ring.
  obtain ⟨f, hf⟩ := surjective_map_homogeneous hφ (D.paddedNorm ^ j) ⟨f₀, hf₀⟩
  obtain rfl : f.val.map φ = f₀ := congrArg Subtype.val hf
  refine (h_ideal f).trans
    ((x.isSmallForm_iff_forall_eval_map_eq_zero hφ h_good c j h_repr hp_coords f).trans ?_)
  -- The coordinates at `s₀` are those of `φ ∘ pₗ b` divided by a nonzero one, the coordinate of
  -- the chart `chart b`.
  have h_unit (b : D.levelTorsion) : φ (pₗ b (chart b)) ≠ 0 :=
    ((hN_coords b (chart b)).left.mp (h_chart b)).ne_zero
  simp [hN_coords _ _, h_unit, f.property.eval₂_const_mul, comp_def, mul_comm (φ _)]

/-- Under good reduction at `v` (`h_good`), with `φ` onto a field `k`, `q z` integral coordinates of
the theta vector `(θ_s(z))_s` at every `z ∈ V` and `p l` those at the lift of each level point `l`:
if each `N l` has the coordinates `φ ∘ p l` at `t`, then `N` cuts out at `t` the reduced vectors
`φ ∘ q z` (`New.Variety.ThetaNull.IsCutOutAt`). That is: in all charts of the `N l` at `t` and each
chart `c`, the ideal of those vectors with `c`-coordinate ≠ 0, scaled to 1, satisfies
`IsCutOut D.paddedNorm D.exponentBound` with ranks `thetaRanks D.dualTorsion D.paddedNorm` (the
dimensions of the theta spaces of `r ^ j • x.automorphyForm`; for `j ≤ D.exponentBound` the level
points `D.levelTorsion` represent its dual lattice mod `x.periodLattice`) for the affine coordinates
of the `N l` at `t`. Here `r = D.paddedNorm`. -/
lemma isCutOutAt_reduction {q : V → D.dualTorsion → v.valuationSubring}
      {p : D.levelTorsion → D.dualTorsion → v.valuationSubring}
    (hq_coords : ∀ z : V, IsIntegralCoords (fun s : D.dualTorsion ↦ x.thetaCoord s z) (q z))
    (hp_coords : ∀ l : D.levelTorsion,
      IsIntegralCoords (fun s : D.dualTorsion ↦ x.thetaCoord s (x.torsionLift l)) (p l))
    {S : AlgebraicGeometry.Scheme} {t : AlgebraicGeometry.Spec (CommRingCat.of k) ⟶ S}
    {N : D.levelTorsion → LineBundle S D.dualTorsion}
    (hN_coords : ∀ l : ↥D.levelTorsion, (N l).IsHomogeneousCoords t fun s : D.dualTorsion ↦
      φ (p l s)) :
    IsCutOutAt D.paddedNorm D.exponentBound (thetaRanks D.dualTorsion D.paddedNorm) N t
      (Set.range fun z : V ↦ φ ∘ q z) := by
  -- In the chart `c` the forms of degree `r ^ j` vanishing at the reduced points are the small
  -- ones, so the ranks are those of the reduced norm balls and may be read at the level points.
  intro chart h_chart c
  have h_dual (j : ℕ) :
      (D.paddedNorm ^ j • x.automorphyForm).dualLattice = x.latticeOver
        (D.dualTorsion.comap (nsmulAddMonoidHom (D.paddedNorm ^ j))) := by
    ext u
    rw [mem_dualLattice_nsmul, x.dualLattice_periodLattice,
      x.nsmul_mem_latticeOver (pow_ne_zero j h_good.one_lt.ne_bot)]
  -- `J` is the ideal of the reduced points in the chart `c`.
  let J : Ideal (MvPolynomial D.dualTorsion k) :=
    ⨅ pt ∈ {pt ∈ Set.range (fun z : V ↦ φ ∘ q z) | pt c ≠ 0},
      RingHom.ker (MvPolynomial.eval fun s : D.dualTorsion ↦ pt s / pt c)
  have h_ideal (j : ℕ) (f : homogeneousSubmodule D.dualTorsion v.valuationSubring
    (D.paddedNorm ^ j)) :
      f.val.map φ ∈ J ↔ x.IsSmallForm c j f := by
    simp +contextual [J, x.isSmallForm_iff_forall_eval_map_eq_zero_of_ne_zero hφ h_good hq_coords,
      f.property.eval₂_const_mul, div_eq_inv_mul]
  refine ⟨by simp +contextual, fun j ↦ ?_, fun j hj ↦ ?_⟩
  · exact x.finrank_imageMod_eq_thetaRanks hφ h_good c j J (h_dual j) (h_ideal j)
  · exact x.mem_iff_forall_eval_transition_eq_zero hφ h_good c j hj J (h_dual j) (h_ideal j)
      hp_coords hN_coords h_chart

end GoodReduction

/-- The family of coefficient pairs in `𝓞 E` consisting of `(1, 0)` twice (on the first copy of
`Bool`), `(c, 1)` and `(1, −c̄)` (at `true` and `false` of the second copy), and `(a l, 0)` for
every `l : K`. -/
def _root_.New.paddingTuple (c : 𝓞 E) : Bool ⊕ Bool ⊕ K → 𝓞 E × 𝓞 E :=
  Sum.elim (fun _ : Bool ↦ (1, 0)) (Sum.elim (fun b ↦ cond b (c, 1) (1, -star c)) fun l ↦ (a l, 0))

end New.ThetaTori.ThetaTorus

end
