module

import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.Data.Finsupp.Prod
public import TauCeti.RingTheory.MvPowerSeries.CopySubst
import TauCeti.RingTheory.MvPowerSeries.Derivative
public import TauCeti.RingTheory.MvPowerSeries.LowestTerm
import TauCeti.RingTheory.MvPowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.NumberTheory.Padics.FourSquares
public import Lib.CM.FormalGroup.PrimeNotation
public import New.Derivatives.FormalGroup.Resolution
import New.Derivatives.FormalGroup.ThetaProducts
import New.Derivatives.Sharpness.OneCurve

/-!
# Least valuations of coefficients of theta products

The file bounds the least valuation `val_n(ν)` of a coefficient of degree `ν` in a product
`∏ (H_c Θ)(z_c)` over `n` copies of the variables.

The imported notions used in the statements are:

* `CMLattice d`: a lattice in `ℂ`, with a marked point `t` of order two and normalized at `t`, that
  is stable under the ring of integers of `ℚ(√-d)` if `d ≠ 0`. The results that need `d` to be a
  prime with `d ≡ 7 (mod 8)` assume `PrimeSevenModEight d`. Its function `C.θ` is the twisted
  translate by `t` of the sigma function with value `1` at `0`, and `C.translatedY` is an affine
  combination of `℘'(z + t)` and `℘(z + t)`.
* `PadicPlace p`: a ring homomorphism `ιₚ : ℂ →+* ℂ_[p]`. By `taylorVia ιₚ f` is meant the Taylor
  series of `f` at `0` with `ιₚ` applied to the coefficients.
* `C.thetaProd μ m`: the series `Θ = ∏ θ(μ_j z) ^ m j`, where `θ` is the Taylor series of `C.θ`
  and the `μ_j` are linear forms over `ℂ_p`.
* `C.multiSeriesRing μ`: the ring of integral power series in the series `y(μ_j z)`, where `y` is
  the Taylor series of `C.translatedY`.
* `varpiValuation d p`: the number `ρ_p`, equal to `1 / (p - 1)`, `1 / (p² - 1)`, `1 / (2 p - 2)`
  when `p` is split, inert, ramified in `ℚ(√-d)`. A scaling of valuation at least `ρ_p` makes the
  series in `y` integral.
* `gammaPrime d p`: the rate `γ_p = 1 / (p - 1) - ρ_p`.

## Main definitions and results

* `New.valFactorial p ν`: the `p`-adic valuation `v(ν!) = ∑_x v((ν x)!)` of `ν! = ∏_x (ν x)!` for a
  multi-index `ν`.
* `New.CMLattice.LeastValLE`: the relation `val_n(ν) ≤ r` for the least valuation of a coefficient
  of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies of the variables.
* `New.CMLattice.LeastValLE.add`, `New.CMLattice.leastValLE_of_copySubst`: the two rules, for
  products and for integral substitutions.
* `New.CMLattice.scaledThetaProd`: the product `∏ Θ(δ_c z)` of scaled copies of `Θ`.
* `New.CMLattice.exists_scaledThetaProd_mem_mul_eq_one`: six scaled copies of `Θ` multiply to a unit
  of the ring of integral series in the `y(μ_j z)`.
* `New.CMLattice.leastValLE_of_unit_coefficients`, `New.CMLattice.leastValLE_zero_of_span`: two
  bounds for `val₆` in all degrees, when one form has unit coefficients and when integral
  combinations of the forms give the coordinates up to a unit.
-/

@[expose] public section

/-!
## Least valuations of coefficients of theta products

For suitable scales in `ℤ_p` whose squares add up to zero, the product of six scaled copies of `Θ`
is a unit of the ring of integral series in the `y(μ_j z)`.
-/

section LeastValuation

open MvPolynomial (jetPairing jetPairing_monomial)
open MvPowerSeries Finset Nat

namespace New

section LowestTerm
variable {X R : Type} [CommSemiring R]

/-- If `c z^m` is the lowest term of `f` for `w`, the coefficient at `m` after right
multiplication by `g` is `c` times the constant coefficient of `g`. -/
lemma IsLowestTerm.coeff_mul_right {w : X → ℕ}
    {f : MvPowerSeries X R} {m : X →₀ ℕ} {c : R} (hf : IsLowestTerm w f m c)
    (g : MvPowerSeries X R) : coeff m (f * g) = c * g.constantCoeff := by
  classical
  calc
    coeff m (f * g) = coeff m (monomial m c * g) := by
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun ⟨a, b⟩ hab ↦ ?_
      -- Only coefficients indexed by `a` with weight at most that of `m` enter this sum.
      have hsum : a + b = m := mem_antidiagonal.1 hab
      have ha : a.weight w ≤ m.weight w := by
        rw [← hsum, map_add]
        exact Nat.le_add_right _ _
      rw [isLowestTerm_iff.mp hf a ha]
    _ = c * g.constantCoeff := by simp [coeff_monomial_mul, coeff_zero_eq_constantCoeff_apply]

end LowestTerm

section valFactorial
variable (p : ℕ) {X : Type*} [Fintype X]

/-- `v_p(ν!) = ∑_x v_p((ν x)!)`, the `p`-adic valuation of `ν! = ∏_x (ν x)!` for a multi-index
`ν`. -/
noncomputable def valFactorial (ν : X →₀ ℕ) : ℝ :=
  ∑ x, (padicValNat p (ν x)! : ℝ)

lemma valFactorial_nonneg (ν : X →₀ ℕ) : 0 ≤ valFactorial p ν := by
  unfold valFactorial
  positivity

/-- Each factor `(ν x)!` has norm `p ^ (-v_p((ν x)!))` in `ℂ_p` and the norm is multiplicative, so
the norm of `ν! = ∏_x (ν x)!` is `p ^ (-v_p(ν!))`. -/
lemma norm_prod_factorial [Fact p.Prime] (ν : X →₀ ℕ) :
    ‖∏ x, ((ν x)! : ℂ_[p])‖ = (p : ℝ) ^ (-valFactorial p ν) :=
  norm_prod_natCast_eq_rpow_neg_sum fun x ↦ (ν x).factorial_ne_zero

end valFactorial

namespace CMLattice

variable {d : ℕ} {p : ℕ} [Fact p.Prime] [PadicPlace p]
  {J X : Type} [Fintype J] [Fintype X]

/-- The relation `val_n(ν) ≤ r`: some coefficient of degree `ν` in some product `∏ (H_c Θ)(z_c)`
over `n` copies `z_c` of the variables has valuation at most `r`. Here `C : CMLattice d` is a
lattice in `ℂ` with a marked point `t` of order two, which is stable under the integers of
`ℚ(√-d)` if `d ≠ 0`. The series `Θ = ∏ θ(μ_j z) ^ m j` is `C.thetaProd μ m`, the
`H_c` are integral series in the `y(μ_j z)`, and `θ`, `y` are the Taylor series of `C.θ` (the
normalized sigma function translated by `t`) and `C.translatedY` (a combination of the Weierstrass
functions at `z + t`), read in `ℂ_p` through the place `ιₚ` of `PadicPlace p`. A coefficient of the
product is the product of one coefficient of each factor. -/
def LeastValLE (C : CMLattice d) (μ : J → X → ℂ_[p]) (m : J → ℕ) (n : ℕ) (ν : X →₀ ℕ) (r : ℝ) :
    Prop :=
  ∃ H : Fin n → MvPowerSeries X ℂ_[p], (∀ c : Fin n, H c ∈ C.multiSeriesRing μ) ∧
    ∃ α : Fin n → X →₀ ℕ, ∑ c : Fin n, α c = ν ∧
      (p : ℝ) ^ (-r) ≤ ∏ c : Fin n, ‖coeff (α c) (H c * C.thetaProd μ m)‖

section LeastVal

variable {C : CMLattice d} {μ : J → X → ℂ_[p]} {m : J → ℕ} {n : ℕ}

/-- The series `Θ = ∏ θ(μ_j z) ^ m j` has constant term `1`, because `θ(0) = 1`. -/
lemma constantCoeff_thetaProd :
    constantCoeff (C.thetaProd μ m) = 1 := by
  simp [thetaProd, PowerSeries.constantCoeff_subst_of_constantCoeff_zero]

/-- If `val_n(ν) ≤ r` and `r ≤ r'`, then `val_n(ν) ≤ r'`, where `val_n(ν)` is the least valuation
of a coefficient of degree `ν` in a product `∏ (H_c Θ)(z_c)` over `n` copies of the variables. -/
lemma LeastValLE.mono {ν : X →₀ ℕ} {r r' : ℝ} (hν : C.LeastValLE μ m n ν r) (hr : r ≤ r') :
    C.LeastValLE μ m n ν r' := by
  obtain ⟨H, hH, α, hα, h_le⟩ := hν
  refine ⟨H, hH, α, hα, le_trans ?_ h_le⟩
  gcongr
  exact mod_cast (Fact.out : p.Prime).one_le

/-- `C.LeastValLE μ m n 0 0`: in degree `0`, some product `∏ (H_c Θ)(z_c)` over `n` copies `z_c` of
the variables, with `Θ = C.thetaProd μ m`, has a coefficient of valuation at most `0`: take all
`H_c = 1`. -/
lemma leastValLE_zero :
    C.LeastValLE μ m n 0 0 :=
  ⟨fun _ ↦ 1, fun _ ↦ one_mem _, fun _ ↦ 0, sum_const_zero, by simp [constantCoeff_thetaProd]⟩

/-- Least valuations are subadditive: if `val_n(ν) ≤ r` and `val_n'(ν') ≤ r'`, then
`val_(n+n')(ν + ν') ≤ r + r'`. -/
lemma LeastValLE.add {n' : ℕ} {ν ν' : X →₀ ℕ} {r r' : ℝ} (hν : C.LeastValLE μ m n ν r)
    (hν' : C.LeastValLE μ m n' ν' r') : C.LeastValLE μ m (n + n') (ν + ν') (r + r') := by
  obtain ⟨H, hH, α, rfl, h_le⟩ := hν
  obtain ⟨H', hH', α', rfl, h_le'⟩ := hν'
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  refine ⟨Fin.append H H', fun c ↦ ?_, Fin.append α α', by simp [Fin.sum_univ_add], ?_⟩
  · induction c using Fin.addCases <;> simp [hH, hH']
  · -- multiply the two bounds
    simp only [neg_add, Real.rpow_add hp, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
    gcongr

/-- Let `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` and `H_c ∈ C.multiSeriesRing μ` for `c < n`.
Substitute `z_c = ∑ A c k z'_k` in `∏ (H_c Θ)(z_c)`, with the `A c k` integers of `ℂ_p`. If the
coefficient of `z' ^ γ` in the result has `p`-adic valuation at most `r`, then
`C.LeastValLE μ m n ν r` holds for the degree `ν` that adds up the copies of each variable in `γ`:
some coefficient of degree `ν` in some product `∏ (H'_c Θ)(z_c)` over `n` copies `z_c` of the
variables, with `H'_c ∈ C.multiSeriesRing μ`, has valuation at most `r`. -/
lemma leastValLE_of_copySubst {r : ℝ} {K : Type} [Fintype K] {A : Fin n → K → ℂ_[p]}
    (hA : ∀ (c : Fin n) (k : K), ‖A c k‖ ≤ 1)
    {H : Fin n → MvPowerSeries X ℂ_[p]} (hH : ∀ c : Fin n, H c ∈ C.multiSeriesRing μ)
    {γ : X × K →₀ ℕ}
    (hγ : (p : ℝ) ^ (-r) ≤ ‖coeff γ (∏ c : Fin n, copySubst (A c) (H c * C.thetaProd μ m))‖) :
    C.LeastValLE μ m n (γ.mapDomain Prod.fst) r := by
  classical
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  let term (β : Fin n → X × K →₀ ℕ) : ℂ_[p] :=
    ∏ c, coeff (β c) (copySubst (A c) (H c * C.thetaProd μ m))
  -- one term of the sum that gives the coefficient of the product is as large as the sum
  obtain ⟨β, hβ, h_term⟩ : ∃ β ∈ finsuppAntidiag univ γ, (p : ℝ) ^ (-r) ≤ ‖term β‖ := by
    rw [coeff_prod] at hγ
    obtain h_empty | h_nonempty := (finsuppAntidiag (univ : Finset (Fin n)) γ).eq_empty_or_nonempty
    · simp [h_empty, (Real.rpow_pos_of_pos hp _).not_ge] at hγ
    obtain ⟨β, hβ, h_max⟩ :=
      IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h_nonempty fun b ↦ term b
    exact ⟨β, hβ, hγ.trans h_max⟩
  refine ⟨H, hH, fun c ↦ (β c).mapDomain Prod.fst, ?_, h_term.trans ?_⟩
  · obtain ⟨rfl, -⟩ := mem_finsuppAntidiag.1 hβ
    exact (Finsupp.mapDomain_finsetSum ..).symm
  · simp only [term, norm_prod]
    exact prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun c _ ↦ norm_coeff_copySubst_le (hA c) _ _

/-- Let `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` and `H_c ∈ C.multiSeriesRing μ` for `c < n`. If,
for integers `δ_c` of `ℂ_p`, the coefficient of `z ^ ν` in `∏ (H_c Θ)(δ_c z)` has `p`-adic valuation
at most `r`, then `C.LeastValLE μ m n ν r` holds: some coefficient of degree `ν` in some product
`∏ (H'_c Θ)(z_c)` over `n` copies `z_c` of the variables, with `H'_c ∈ C.multiSeriesRing μ`, has
valuation at most `r`. -/
lemma leastValLE_of_rescale {ν : X →₀ ℕ} {r : ℝ} {δ : Fin n → ℂ_[p]}
    (hδ : ∀ c : Fin n, ‖δ c‖ ≤ 1) {H : Fin n → MvPowerSeries X ℂ_[p]}
    (hH : ∀ c : Fin n, H c ∈ C.multiSeriesRing μ)
    (hν : (p : ℝ) ^ (-r) ≤
      ‖coeff ν (∏ c : Fin n, (H c * C.thetaProd μ m).rescale fun _ : X ↦ δ c)‖) :
    C.LeastValLE μ m n ν r := by
  have h_deg : (ν.embDomain (Function.Embedding.sectL X ())).mapDomain Prod.fst = ν := by
    ext
    simp [Finsupp.mapDomain_fst_apply, ← Function.Embedding.sectL_apply]
  rw [← h_deg]
  -- substitute `z_c = δ_c z`, with a single new copy `z` of the variables
  refine leastValLE_of_copySubst (A := fun c _ ↦ δ c) (fun c _ ↦ hδ c) hH ?_
  simpa only [← coeff_killCompl, map_prod, killCompl_copySubst] using hν

/-- Let `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j`. Assume `C.LeastValLE μ m n ν r`: some coefficient
of degree `ν` in some product `∏ (H_c Θ)(z_c)` over `n` copies `z_c` of the variables, for some
`H_c ∈ C.multiSeriesRing μ`, has `p`-adic valuation at most `r`. Then the same holds with each `H_c`
a monomial `∏ y(μ_j z) ^ e c j` of degree at most `|ν|`; the coefficient is the product of the
coefficients of `z ^ α c` in `H_c Θ`, and `linearSeries (μ j)` is the form `μ_j z`. -/
lemma LeastValLE.exists_monomial {ν : X →₀ ℕ} {r : ℝ} (hν : C.LeastValLE μ m n ν r) :
    ∃ (α : Fin n → X →₀ ℕ) (e : Fin n → J →₀ ℕ),
      ∑ c : Fin n, α c = ν ∧
      (∀ c : Fin n, (e c).degree ≤ ν.degree) ∧
      (p : ℝ) ^ (-r) ≤ ∏ c : Fin n, ‖coeff (α c)
        ((∏ i : J, (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i)) ^ e c i) *
          C.thetaProd μ m)‖ := by
  obtain ⟨H, hH, α, rfl, h_le⟩ := hν
  -- For each factor c, choose a monomial maximizing the norm of the coefficient
  -- at α c after multiplication by Θ.
  choose e he_deg he_max using fun c ↦
    exists_monomial_max_norm_coeff (C.hasSubst_translatedY_subst μ) (C.thetaProd μ m) (α c)
  refine ⟨α, e, rfl, fun c ↦ (he_deg c).trans ?_, h_le.trans ?_⟩
  · exact Finsupp.degree_mono (single_le_sum (f := α) (fun _ _ ↦ zero_le) (mem_univ c))
  · refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun c _ ↦ ?_
    obtain ⟨G, hG⟩ : ∃ G : MvPowerSeries J (valRingCp p),
        (seriesToCp G).subst (fun i ↦ (taylorVia ιₚ C.translatedY).subst (linearSeries (μ i))) =
          H c := C.mem_multiSeriesRing_iff.1 (hH c)
    rw [← hG]
    exact he_max c G

end LeastVal

/-- Let `θ` and `y` be the Taylor series of `C.θ` and `C.translatedY`, read in `ℂ_p` through the
place `ιₚ`, for a lattice `C` with multiplication by the integers of `ℚ(√-d)`: `C.θ` is its
normalized sigma function translated by the marked point `t` of order two, and `C.translatedY` a
combination of its Weierstrass functions at `z + t`. If `∑ δ_c ^ 2 = 0` in `ℤ_p`, then `∏ θ(δ_c z)`
is an integral series in `y`. -/
lemma prod_rescale_theta_mem [PrimeSevenModEight d] (C : CMLattice d) {n : ℕ} {δ : Fin n → ℤ_[p]}
    (hδ : ∑ c : Fin n, δ c ^ 2 = 0) :
    ∏ c : Fin n, (taylorVia ιₚ C.θ).rescale (algebraMap ℚ_[p] ℂ_[p] (δ c)) ∈
      C.integralSeriesRing := by
  -- With `θ = exp (-g)` the product is `∏ exp (δ_c ^ 2 g(z) - g(δ_c z))`.
  let η : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have hη (x : ℤ_[p]) : η x = algebraMap ℚ_[p] ℂ_[p] x := rfl
  let g : PowerSeries ℂ_[p] := C.negLogTheta
  have hg : PowerSeries.constantCoeff g = 0 := C.constantCoeff_negLogTheta
  have hη_cont : Continuous fun x : ℤ_[p] ↦ η x := by simp only [hη]; fun_prop
  have h_cont : Continuous fun x : ℤ_[p] ↦ (η x, η x ^ 2) := hη_cont.prodMk (hη_cont.pow 2)
  -- `(x, x ^ 2)` is a limit of pairs `(k, k * k)` with `k` natural
  have h_pair (x : ℤ_[p]) : (η x, η x ^ 2) ∈ normPairClosure d :=
    PadicInt.denseRange_natCast.induction_on (p := fun x ↦ (η x, η x ^ 2) ∈ normPairClosure d) x
      (isClosed_closure.preimage h_cont) fun k ↦ subset_closure ⟨k, by simp [sq]⟩
  have h_sum : ∑ c, η (δ c) ^ 2 = 0 := by
    calc ∑ c, η (δ c) ^ 2 = ∑ c, η (δ c ^ 2) := sum_congr rfl fun c _ ↦ (map_pow η _ 2).symm
      _ = η (∑ c, δ c ^ 2) := (map_sum η.toAddMonoidHom _ _).symm
      _ = 0 := by rw [hδ, map_zero]
  have hneg : PowerSeries.constantCoeff (-g) = 0 := by
    rw [RingHom.map_neg, hg, neg_zero]
  have hg' : constantCoeff g = 0 := hg
  have hresc (c : Fin n) : constantCoeff (g.rescale (η (δ c))) = 0 := by
    change PowerSeries.constantCoeff (g.rescale (η (δ c))) = 0
    rw [PowerSeries.constantCoeff_rescale, hg]
  have h_prod : ∏ c, (taylorVia ιₚ C.θ).rescale (η (δ c)) =
      ∏ c, expSubst (η (δ c) ^ 2 • g - g.rescale (η (δ c))) := calc
    _ = ∏ c, expSubst (-g.rescale (η (δ c))) := by
      refine prod_congr rfl fun c _ ↦ ?_
      rw [taylorVia_theta_eq_expSubst, rescale_subst hneg, RingHom.map_neg]
    _ = expSubst (∑ c, -g.rescale (η (δ c))) :=
      (expSubst_sum fun c ↦ by rw [RingHom.map_neg, hresc, neg_zero]).symm
    _ = expSubst (∑ c, (η (δ c) ^ 2 • g - g.rescale (η (δ c)))) := by
      congr 1
      rw [sum_sub_distrib, ← sum_smul, h_sum, zero_smul, zero_sub, sum_neg_distrib]
    _ = ∏ c, expSubst (η (δ c) ^ 2 • g - g.rescale (η (δ c))) :=
      expSubst_sum fun c ↦ by rw [RingHom.map_sub, constantCoeff_smul, hg', smul_zero, hresc,
        sub_zero]
  change ∏ c, (taylorVia ιₚ C.θ).rescale (η (δ c)) ∈ C.integralSeriesRing
  rw [h_prod]
  exact prod_mem fun c _ ↦ C.expSubst_sub_rescale_mem (h_pair (δ c))

variable (C : CMLattice d)

/-- The product `∏ Θ(δ_c z)` of copies of `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` scaled by
`p`-adic integers `δ_c`, where `θ` is the Taylor series of the theta function `C.θ`, read in `ℂ_p`,
and the `μ_j z` are linear forms. -/
noncomputable def scaledThetaProd (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    (δ : Fin n → ℤ_[p]) : MvPowerSeries X ℂ_[p] :=
  ∏ c : Fin n, (C.thetaProd μ m).rescale fun _ : X ↦ algebraMap ℚ_[p] ℂ_[p] (δ c)

/-- The product `∏ Θ(δ_c z)` of the scaled copies of `Θ = ∏ θ(μ_j z) ^ m j` has constant term
`1`. -/
lemma constantCoeff_scaledThetaProd (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    (δ : Fin n → ℤ_[p]) :
    constantCoeff (C.scaledThetaProd μ m δ) = 1 := by
  rw [scaledThetaProd, map_prod]
  refine prod_eq_one fun c _ ↦ ?_
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp [constantCoeff_thetaProd]

/-- With `u(z) = ∏ θ(δ_c z)`, the product `∏ Θ(δ_c z)` of the scaled copies of
`Θ = ∏ θ(μ_j z) ^ m j` is `∏ u(μ_j z) ^ m j`. -/
lemma scaledThetaProd_eq_prod_subst (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    (δ : Fin n → ℤ_[p]) :
    C.scaledThetaProd μ m δ = ∏ i : J, PowerSeries.subst (linearSeries (μ i))
      (∏ c : Fin n, (taylorVia ιₚ C.θ).rescale (algebraMap ℚ_[p] ℂ_[p] (δ c))) ^ m i := by
  simp only [scaledThetaProd, thetaProd, map_prod, map_pow, rescale_subst_linearSeries]
  -- substitution is multiplicative; exchange the products over `c` and `j`
  simp only [← PowerSeries.coe_substAlgHom (hasSubst_linearSeries _), map_prod, ← prod_pow]
  exact prod_comm

variable [PrimeSevenModEight d]

/-- If `∑ δ_c ^ 2 = 0` in `ℤ_p`, then the product `C.scaledThetaProd μ m δ = ∏ Θ(δ_c z)` of the
scaled copies of `Θ = ∏ θ(μ_j z) ^ m j` lies in `C.multiSeriesRing μ`.

Here `C` is a lattice in `ℂ` with multiplication by the integers of `ℚ(√-d)`, for a prime
`d ≡ 7 (mod 8)`, and with a marked point `t` of order two. The series `θ` and `y` are the Taylor
series at `0`, read in `ℂ_p` through the embedding `ιₚ` of `ℂ`, of `C.θ` (the twisted translate by
`t` of the sigma function, with value `1` at `0`) and of `C.translatedY` (the function
`(℘'(z + t) - a₁ (℘(z + t) - ℘(t))) / 2`, where `a₁² = 12 ℘(t)`). The `μ_j z = ∑ μ j x * z_x`, for
`j : J`, are linear forms in the variables `z_x`, for `x : X`, and `C.multiSeriesRing μ` is the ring
of power series in the `y(μ_j z)` with coefficients in the integers of `ℂ_p`. -/
lemma scaledThetaProd_mem (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    {δ : Fin n → ℤ_[p]} (hδ : ∑ c : Fin n, δ c ^ 2 = 0) :
    C.scaledThetaProd μ m δ ∈ C.multiSeriesRing μ := by
  rw [scaledThetaProd_eq_prod_subst]
  exact prod_mem fun i _ ↦ pow_mem (subst_mem_multiSeriesRing μ (C.prod_rescale_theta_mem hδ) i) _

/-- If `∑ δ_c ^ 2 = 0` in `ℤ_p`, then the product `C.scaledThetaProd μ m δ = ∏ Θ(δ_c z)` of the
scaled copies of `Θ = ∏ θ(μ_j z) ^ m j` has an inverse in `C.multiSeriesRing μ`. -/
lemma exists_scaledThetaProd_mul_eq_one (μ : J → X → ℂ_[p]) (m : J → ℕ) {n : ℕ}
    {δ : Fin n → ℤ_[p]} (hδ : ∑ c : Fin n, δ c ^ 2 = 0) :
    ∃ V ∈ C.multiSeriesRing μ, C.scaledThetaProd μ m δ * V = 1 :=
  C.exists_mul_eq_one_of_mem_multiSeriesRing (C.scaledThetaProd_mem μ m hδ)
    (by rw [C.constantCoeff_scaledThetaProd, norm_one])

/-- There are six `p`-adic integers `δ 0 = 1, δ 1, …, δ 5` such that the product
`C.scaledThetaProd μ m δ` of the scaled copies `Θ(δ_c z)` of `Θ = ∏ θ(μ_j z) ^ m j` is a unit of
`C.multiSeriesRing μ` with constant term `1`. -/
lemma exists_scaledThetaProd_mem_mul_eq_one (μ : J → X → ℂ_[p]) (m : J → ℕ) :
    ∃ δ : Fin 6 → ℤ_[p], δ 0 = 1 ∧
    C.scaledThetaProd μ m δ ∈ C.multiSeriesRing μ ∧
    (∃ V ∈ C.multiSeriesRing μ, C.scaledThetaProd μ m δ * V = 1) ∧
    constantCoeff (C.scaledThetaProd μ m δ) = 1 := by
  -- the squares of `1`, four numbers with square sum `-1`, and `0` add up to zero
  obtain ⟨a, b, c, d, h_sum⟩ := PadicInt.sum_four_squares (-1 : ℤ_[p])
  let δ : Fin 6 → ℤ_[p] := ![1, a, b, c, d, 0]
  have hδ : ∑ c : Fin 6, δ c ^ 2 = 0 := by
    simp only [δ, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    linear_combination h_sum
  exact ⟨δ, rfl, C.scaledThetaProd_mem μ m hδ, C.exists_scaledThetaProd_mul_eq_one μ m hδ,
    C.constantCoeff_scaledThetaProd μ m δ⟩

/-- If one of the forms `μ_j` has unit coefficients, then `val₆(ν) ≤ γ_p |ν| - v(ν!)`: some
coefficient of degree `ν` in some product `∏ (H_c Θ)(z_c)` over six copies `z_c` of the variables,
with `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` and `H_c ∈ C.multiSeriesRing μ`, has valuation at most
`γ_p |ν| - v(ν!)`. The letter `v` is the `p`-adic valuation, `ν! = ∏ (ν x)!`, and
`γ_p = gammaPrime d p` is `0`, `p / (p² - 1)`, `1 / (2 p - 2)` when `p` is split, inert, ramified in
`ℚ(√-d)`. -/
lemma leastValLE_of_unit_coefficients {μ : J → X → ℂ_[p]} (m : J → ℕ) {i₀ : J}
    (h_unit : ∀ x : X, ‖μ i₀ x‖ = 1) (ν : X →₀ ℕ) :
    C.LeastValLE μ m 6 ν
      (gammaPrime d p * ν.degree - valFactorial p ν) := by
  have hp : (0 : ℝ) < p := mod_cast (Fact.out : p.Prime).pos
  obtain ⟨g, hg, hg_deriv⟩ := C.katz_divisibility_limit (p := p) ν.degree
  -- `δ 0 = 1`, and `V` is an inverse of `∏ Θ(δ_c z)` in `C.multiSeriesRing μ`
  obtain ⟨δ, hδ₀, -, ⟨V, hV, hV_inv⟩, -⟩ := C.exists_scaledThetaProd_mem_mul_eq_one μ m
  let G : MvPowerSeries X ℂ_[p] := g.subst (linearSeries (μ i₀))
  -- `H 0` is `G = g(μ_(i₀) z)` divided by the unit `∏ Θ(δ_c z)`, and `H c = 1` for `c ≠ 0`
  let H : Fin 6 → MvPowerSeries X ℂ_[p] := Fin.cons (G * V) 1
  have hH (c : Fin 6) : H c ∈ C.multiSeriesRing μ :=
    c.cases (mul_mem (subst_mem_multiSeriesRing μ hg i₀) hV) fun _ ↦ one_mem _
  have h_prod :
      ∏ c, (H c * C.thetaProd μ m).rescale (fun _ ↦ algebraMap ℚ_[p] ℂ_[p] (δ c)) = G := by
    simp only [map_mul, prod_mul_distrib]
    rw [← scaledThetaProd, Fin.prod_univ_succ]
    simp only [H, Fin.cons_zero, Fin.cons_succ, Pi.one_apply, map_one, prod_const_one, mul_one,
      hδ₀]
    rw [PadicInt.coe_one, map_one, ← Pi.one_def, rescale_one, RingHom.id_apply, mul_assoc,
      mul_comm V, hV_inv, mul_one]
  refine leastValLE_of_rescale (δ := fun c ↦ algebraMap ℚ_[p] ℂ_[p] (δ c))
    (fun c ↦ by simpa using (δ c).norm_le_one) hH ?_
  rw [h_prod]
  calc (p : ℝ) ^ (-(gammaPrime d p * ν.degree - valFactorial p ν))
      = ((p : ℝ) ^ (-gammaPrime d p)) ^ ν.degree * p ^ valFactorial p ν := by
        rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
        ring_nf
    _ ≤ ‖(ν.degree ! * g.coeff ν.degree : ℂ_[p])‖ * p ^ valFactorial p ν := by grw [hg_deriv]
    _ = ‖coeff ν G‖ := by
        -- the coefficient is a unit times the `|ν|`-th derivative of `g` at `0`, divided by `ν!`
        symm
        rw [coeff_subst_linearSeries, norm_div, norm_mul, norm_prod,
          prod_eq_one fun x _ ↦ by rw [norm_pow, h_unit, one_pow], one_mul,
          norm_prod_factorial, Real.rpow_neg hp.le, div_inv_eq_mul]

omit [PadicPlace p] in
/-- If a power series `y` over `ℂ_p` has constant coefficient `0` and linear coefficient `1`, and
`∑ i, c i * μ i x'` equals `s` at `x' = x` and `0` elsewhere, then the linear combination
`∑ i, c i • y(μ_i z)` has lowest term `s z_x` for the total degree `fun _ ↦ 1`. -/
private lemma isLowestTerm_sum_smul_subst_linearSeries [DecidableEq X]
    {y : PowerSeries ℂ_[p]} (hy₀ : y.constantCoeff = 0) (hy₁ : y.coeff 1 = 1)
    {μ : J → X → ℂ_[p]} {c : J → ℂ_[p]} {x : X} {s : ℂ_[p]}
    (hc : ∀ x' : X, ∑ i : J, c i * μ i x' = if x = x' then s else 0) :
    IsLowestTerm (fun _ : X ↦ 1) (∑ i, c i • y.subst (linearSeries (μ i))) (.single x 1) s := by
  rw [isLowestTerm_iff]
  intro β hβ
  have hβ_deg : β.degree ≤ 1 := by
    rwa [← Finsupp.degree_eq_weight_one, Finsupp.degree_single] at hβ
  obtain h_zero | h_one := le_one_iff_eq_zero_or_eq_one.1 hβ_deg
  · obtain rfl : β = 0 := β.degree_eq_zero_iff.1 h_zero
    rw [coeff_monomial_ne (Finsupp.single_ne_zero.2 one_ne_zero).symm,
      coeff_zero_eq_constantCoeff, map_sum]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [constantCoeff_smul, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (constantCoeff_linearSeries _), hy₀, RingHom.map_zero, smul_zero]
  · obtain ⟨x', rfl⟩ : ∃ x', β = .single x' 1 := (Finsupp.sum_eq_one_iff β).1 h_one
    -- By `hc`, the linear term is `s z_x`.
    have h_coeff (i : J) : coeff (.single x' 1) (y.subst (linearSeries (μ i))) = μ i x' := by
      simp only [coeff_subst_linearSeries, Finsupp.degree_single, factorial_one, cast_one,
        hy₁, mul_one, Finsupp.single_apply, pow_ite, pow_one, pow_zero, prod_ite_eq',
        mem_univ, ↓reduceIte, apply_ite factorial, factorial_zero, ite_self, prod_const_one,
        div_one]
    simp only [map_sum, coeff_smul, h_coeff, coeff_monomial,
      Finsupp.single_left_inj one_ne_zero, eq_comm (a := x')]
    exact hc x'

omit [PrimeSevenModEight d] in
/-- Given a coordinate `x : X`, linear forms `μ_i z = ∑ x', μ i x' * z_(x')`, and coefficients
`c : J → valRingCp p` in the ring of integers of `ℂ_p` such that
`∑ i, (c i : ℂ_[p]) * μ i x'` equals `s` when `x = x'` and `0` otherwise, there exists a series
`G ∈ C.multiSeriesRing μ` whose lowest term for the total degree `fun _ : X ↦ 1` is `s z_x`
(that is, `IsLowestTerm (fun _ ↦ 1) G (.single x 1) s`). -/
private lemma exists_mem_multiSeriesRing_isLowestTerm_single [DecidableEq X]
    {μ : J → X → ℂ_[p]} {c : J → valRingCp p} {x : X} {s : ℂ_[p]}
    (hc : ∀ x' : X, ∑ i : J, (c i : ℂ_[p]) * μ i x' = if x = x' then s else 0) :
    ∃ G ∈ C.multiSeriesRing μ, IsLowestTerm (fun _ : X ↦ 1) G (.single x 1) s := by
  let y : PowerSeries ℂ_[p] := taylorVia ιₚ C.translatedY
  -- The series `G = ∑ c i • y(μ_i z)` begins with `∑ c i • μ_i z = s z_x`.
  refine ⟨∑ i, (c i : ℂ_[p]) • y.subst (linearSeries (μ i)),
    sum_mem fun i _ ↦ C.smul_mem_multiSeriesRing (c i).property
      (subst_mem_multiSeriesRing μ C.isSeriesGenerator_translatedY.generator_mem i),
    isLowestTerm_sum_smul_subst_linearSeries C.isSeriesGenerator_translatedY.constantCoeff_eq_zero
      C.isSeriesGenerator_translatedY.coeff_one hc⟩

omit [PrimeSevenModEight d] in
/-- If each coordinate `z_x`, up to a unit `s`, is a combination `∑ a x j • μ_j z` with coefficients
in the ring `valRingCp p` of integers of `ℂ_p`, then `val₆(ν) ≤ 0` in every degree `ν`: some
coefficient of degree `ν` in some product `∏ (H_c Θ)(z_c)` over six copies `z_c` of the variables,
with `Θ = C.thetaProd μ m = ∏ θ(μ_j z) ^ m j` and `H_c ∈ C.multiSeriesRing μ`, has `p`-adic
valuation at most `0`. -/
lemma leastValLE_zero_of_span [DecidableEq X] {μ : J → X → ℂ_[p]}
    (m : J → ℕ) {a : X → J → valRingCp p} {s : ℂ_[p]} (hs : ‖s‖ = 1)
    (ha : ∀ x x' : X, ∑ i : J, (a x i : ℂ_[p]) * μ i x' = if x = x' then s else 0) (ν : X →₀ ℕ) :
    C.LeastValLE μ m 6 ν 0 := by
  -- For each coordinate `x`, apply with `c = a x` to obtain `G x ∈ C.multiSeriesRing μ` with
  -- lowest term `s z_x`.
  choose G hG_mem hG_low using fun x : X ↦
    C.exists_mem_multiSeriesRing_isLowestTerm_single (ha x)
  have h_low : IsLowestTerm (fun _ ↦ 1) (∏ x, G x ^ ν x) ν (∏ x, s ^ ν x) := by
    have h := IsLowestTerm.prod (s := univ) fun x _ ↦ (hG_low x).pow (ν x)
    rw [show (∑ x : X, ν x • Finsupp.single x 1) = ν by
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.univ_sum_single]] at h
    exact h
  -- one copy has a unit coefficient at `ν`; the other five are taken in degree `0`
  have h_one_copy : C.LeastValLE μ m 1 ν 0 :=
    ⟨fun _ ↦ ∏ x, G x ^ ν x, fun _ ↦ prod_mem fun x _ ↦ pow_mem (hG_mem x) _, fun _ ↦ ν,
      Fin.sum_univ_one _, by
        rw [neg_zero, Real.rpow_zero, Fin.prod_univ_one, IsLowestTerm.coeff_mul_right h_low _,
          constantCoeff_thetaProd, mul_one, norm_prod,
          prod_eq_one fun x _ ↦ by rw [norm_pow, hs, one_pow]]⟩
  rw [← add_zero ν, ← add_zero (0 : ℝ)]
  exact h_one_copy.add (leastValLE_zero (n := 5))

/-- If the coefficients of the forms `μ_j` are integers of `ℂ_p` and `ϖ` has `p`-adic valuation at
least `ρ_p = varpiValuation d p`, then a series `H ∈ C.multiSeriesRing μ` has integral coefficients
after the scaling `z ↦ ϖ z`: the result is in the range of `seriesToCp`, the inclusion of series
over the integers of `ℂ_p`. -/
lemma rescale_mem_range_seriesToCp_of_mem_multiSeriesRing {μ : J → X → ℂ_[p]}
    (hμ : ∀ (i : J) (x : X), ‖μ i x‖ ≤ 1) {ϖ : ℂ_[p]} (hϖ : ‖ϖ‖ ≤ p ^ (-varpiValuation d p))
    {H : MvPowerSeries X ℂ_[p]} (hH : H ∈ C.multiSeriesRing μ) :
    H.rescale (fun _ : X ↦ ϖ) ∈ seriesToCp.range := by
  exact C.rescale_mem_range_of_mem_multiSeriesRing
    (μ := fun i x ↦ ⟨μ i x, hμ i x⟩) hϖ hH

end CMLattice

end New

end LeastValuation
