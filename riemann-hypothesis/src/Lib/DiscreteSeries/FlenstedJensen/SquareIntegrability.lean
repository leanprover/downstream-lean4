module

public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.Algebra.Group.Units
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import Lib.DiscreteSeries.FlenstedJensen.CoefficientDecay
public import Lib.DiscreteSeries.Haar.GramPolar
import Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Lib.DiscreteSeries.Haar.TotalMass
import Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration
import Lib.General.LinearAlgebra.PolarDecomposition
import Lib.General.Measure.IdempotentKernel
import Lib.General.Measure.IntegralOperators

/-!
# The L² model and tail bounds for the discrete series coefficient c_λ

Let `G = New.USign ε` be the unitary group of `diag ε`, let `l = 2λ` be a parameter, and let
`c_λ = New.HCParam.dsCoeff l` be its discrete series matrix coefficient.
The polynomial decay bound in `Lib.DiscreteSeries.FlenstedJensen.CoefficientDecay` gives the
realisation of the module `U(𝔤)c_λ` in `L²(G)`. The file also gives explicit Lipschitz and tail
estimates for `l` with a big gap (`New.HCParam.HasLargeGap`) and entries bounded by `L`. Their
constants are polynomial in `L`.

## Main definitions and results

* `New.HCParam.DsModule`, `New.HCParam.dsAction`, `New.HCParam.dsGenerator`: the module, its
  `gl n`-action by right derivatives, and its generator, which is `K`-highest by
  `New.isKHighest_dsGenerator`.
* `New.exists_smear_dsCoeffSmooth_eq`: every element of the module is an average
  ∫ α(y⁻¹) c_λ(g y) dy against a bump function α (a smearing of c_λ). This gives the decay bound
  `New.HCParam.HasLargeGap.exists_decay_bound`.
* `New.dsCoeff_schur_orthogonality`: Schur's product formula with the formal degree
  `New.HCParam.formalDegree`.
* `New.HCParam.HasLargeGap.toL2`: the embedding in `L²(G)`. The action is the derivative of right
  translation (`New.HCParam.HasLargeGap.isDerivedAction_toL2`), and each function is its own matrix
  coefficient against the generator
  (`New.HCParam.HasLargeGap.inner_toL2_dsGenerator_rightRegularL2`).
* `New.HCParam.HasLargeGap.isUnitaryCasimirGe`: the induced inner product is invariant, and the
  Casimir operator is at least `New.HCParam.casimirValue l`.

Notions from other files:
* `New.HCParam.IsKHighest`: a vector x of a gl_n-module is K-highest of weight ν if each E_aa acts
  on it by ν_a and the compact raising operators kill it.
* `New.HCParam.dsCoeff`: the function c_λ(g) = Ξ(a, a⁻¹g) of a complex matrix g, with a the block
  diagonal part of g and Ξ the normalised integral `New.HCParam.flenstedJensen`.
* `New.HCParam.HasGap`: the entries of `l = 2λ` are distinct and congruent to `n − 1` mod 2, and
  `|λ_i − λ_j| ≥ h` whenever `ε_i ≠ ε_j`.
* `New.HCParam.formalDegree`: for signs ε and l = 2λ, the reciprocal of the integral of |c_λ|² over
  U(diag ε) for the Haar measure normalised by the compact dual.

## Relation to the literature

Known; see `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`,
`Lib.DiscreteSeries.FlenstedJensen.PsiKTypes` and `Lib.DiscreteSeries.CuspKernel` for sources.
-/

@[expose] public section

noncomputable section

/-! ## Right translation on L²(U(diag ε)) as a unitary representation -/

section RegularRepL2

open MeasureTheory ContinuousLinearMap LinearIsometry

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- The action of U(diag ε) by right translation on the space of complex-valued L² functions on
U(diag ε), as a homomorphism to bounded operators. -/
noncomputable def New.rightRegularL2 :
    USign ε →* (USign ε →₂[volume] ℂ) →L[ℂ] USign ε →₂[volume] ℂ where
  -- Mathlib's action of `(USign ε)ᵐᵒᵖᵈᵐᵃ` on `L²`, as a bounded operator.
  toFun x := (DomMulAct.mk ∘ MulOpposite.op) x • 1
  map_one' := by simp
  map_mul' x y := ContinuousLinearMap.ext fun f ↦
    (inferInstance : MulAction (USign ε)ᵐᵒᵖᵈᵐᵃ _).mul_smul ⟨⟨x⟩⟩ ⟨⟨y⟩⟩ f

/-- Right translation on L²(U(diag ε)) is a unitary representation: it is strongly continuous, the
inner product is a hermitian, positive definite invariant form, and the operator norms are bounded
(growth exponent `A = 0`). -/
theorem New.isUnitaryRep_rightRegularL2 :
    IsUnitaryRep (A := 0) (rightRegularL2 (ε := ε)) (innerSL ℂ) := by
  -- Strong continuity: `g ↦ (· * g)` is continuous into the continuous self-maps of the group.
  let translate : C(USign ε, C(USign ε, USign ε)) :=
    .curry ⟨fun p ↦ p.2 * p.1, continuous_snd.mul continuous_fst⟩
  have h_norm (g : USign ε) (f : USign ε →₂[volume] ℂ) : ‖rightRegularL2 g f‖ = ‖f‖ := by
    simp [rightRegularL2]
  exact
    { continuous f := continuous_const.compMeasurePreservingLp translate.2 _ (by simp)
      invariant g := inner_map_map ⟨(rightRegularL2 g).toLinearMap, h_norm g⟩
      conj_symm := by simp
      pos := by simp [sq]
      growth := ⟨1, by simp [h_norm, opNorm_le_iff]⟩ }

end RegularRepL2

/-!
## The module U(𝔤)c_λ and its L² model

Conventions: `New.HCParam.HasLargeGap l A` is gap `500 n³ + A`; `K = U(diag ε) ∩ U(n)`; `casimirK 1`
(all signs equal) is the Casimir operator `Ω = ∑ E_ab E_ba` of `gl n`.
-/

section SchurOrthogonality

namespace New

open Matrix MeasureTheory ComplexConjugate Complex DiscreteSeries GlModule InnerProductSpace Real
  Norms.L2Operator Submodule Lp simpleFunc MemLp

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {h A : ℕ} {l : HCParam ε}

/-! ### The module generated by `c_λ` -/

/-- The space U(𝔤)c_λ, l = 2λ, generated by c_λ under right derivatives inside the smooth
functions on U(diag ε). -/
abbrev HCParam.DsModule : Submodule ℂ (SmoothU ε ℂ) :=
  (rightDeriv ε ℂ).filtration 1 l.dsCoeffSmooth 0

/-- The gl_n-module structure on U(𝔤)c_λ obtained by restricting the action by right derivatives
on smooth functions. -/
def HCParam.dsAction : GlModule n l.DsModule := (rightDeriv ε ℂ).generatedModule l.dsCoeffSmooth

/-- The function c_λ regarded as an element of the module U(𝔤)c_λ that it generates. -/
@[simps]
def HCParam.dsGenerator : l.DsModule := ⟨l.dsCoeffSmooth, self_mem_filtration⟩

/-- Equivariance on the right of the function `y ↦ (-l).dsCoeff y⁻¹`, for `l` with gap `h`. If
`x` is block diagonal, invertible and upper triangular in the order of decreasing `l`, then passing
from a group element `g` to `g * x` multiplies this function by `∏ i, x i i ^ Λ i`, where `Λ` is
the highest weight `l.lowestKType` of the lowest `K`-type. -/
theorem dsCoeff_neg_mul_borel_inv (hg : l.HasGap h) (g : USign ε) {x : Matrix n n ℂ}
    (hx_mem : x ∈ blockDiagAlg ε) (hx_borel : IsBorelMatrix (-l) x) :
    (-l).dsCoeff ((g : Matrix n n ℂ) * x)⁻¹ =
      diagChar l.lowestKType x * (-l).dsCoeff (g : Matrix n n ℂ)⁻¹ := by
  have hx_det : x.det ≠ 0 := hx_borel.2
  have h_det : (blockDiagPart ε (g : Matrix n n ℂ)⁻¹).det ≠ 0 := by
    simpa using (isAccretive_blockDiagPart_inv_mul g⁻¹).1
  -- `x` cancels in the denominator of the integrand and stays only as a right factor in the
  -- argument of `weightMinors`, which it multiplies by the character; the sides then differ only
  -- in the order of the factors.
  simp [hx_mem, hx_borel, hx_det, h_det, dsCoeff, flenstedJensen, ← mul_assoc, weightMinors_neg,
    hg.isKDominant_lowestKType.weightMinors_mul_borel hg.neg.injective, ← integral_const_mul,
    mul_div, Matrix.mul_inv_rev, GeneralLinearGroup.det_ne_zero, ne_of_gt]
  ac_rfl

/-- Let `l = 2λ` have gap h (entries distinct and congruent to `card n - 1` mod 2, with |λ i - λ
j| ≥ h whenever ε i ≠ ε j). Then the generator c_λ = `l.dsCoeff` of the module U(𝔤)c_λ, with gl_n
acting by right derivatives (`dsAction`), is a highest vector of weight `l.lowestKType` for
K = U(diag ε) ∩ U(n). That is, each `E a a` acts on it by `lowestKType a`, and it is killed by every
`E a b` with ε a = ε b and l b < l a. Here `lowestKType` is Λ = λ + ρ - 2ρ_c, with ρ the half sum of
the roots positive for l and 2ρ_c the sum of the compact ones (ε i = ε j), i.e. the highest weight
of the lowest K-type. -/
theorem isKHighest_dsGenerator (hg : l.HasGap h) :
    l.IsKHighest l.dsAction l.lowestKType l.dsGenerator := by
  -- On the group `dsCoeff` agrees with `F y = (-l).dsCoeff y⁻¹`, which is holomorphic at `g` and
  -- is scaled by `diagChar l.lowestKType x` from `g` to `g * x` for triangular
  -- `x ∈ blockDiagAlg ε`; differentiate in `x`.
  refine .of_E_eq_smul fun a b (h_sign : ε a = ε b) h_le ↦ ?_
  ext g
  change (rightDeriv ε ℂ (single a b 1) l.dsCoeffSmooth).val g =
    (if a = b then (l.lowestKType a : ℂ) else 0) * l.dsCoeff g
  let F (y : Matrix n n ℂ) : ℂ := (-l).dsCoeff y⁻¹
  have h_ext (u : USign ε) : F u = l.dsCoeff u := by simpa [F] using dsCoeff_inv hg.neg u
  have h_diff : DifferentiableAt ℂ F g :=
    (((-l).analyticAt_dsCoeff g⁻¹).comp_of_eq (analyticAt_matrix_inv g.val.det_ne_zero)
      (by simp)).differentiableAt
  have h_equiv : ∀ᶠ y in nhds (g : Matrix n n ℂ), ∀ x ∈ blockDiagAlg ε, IsBorelMatrix (-l) x →
      y = g * x → F y = diagChar l.lowestKType x * F g :=
    .of_forall <| by simp +contextual [F, dsCoeff_neg_mul_borel_inv hg g]
  rw [rightDeriv_apply_eq_of_hasFDerivAt h_diff.hasFDerivAt h_ext, ← h_ext]
  exact fderiv_eq_of_borel_equivariant ε h_diff.hasFDerivAt h_le h_sign (g * ·) h_equiv
    fun t ↦ by simp [mul_add, -smul_single]

/-- Let `l = 2λ` be a parameter of gap `h` for the signs `ε`: its entries are distinct and of the
parity of `card n - 1`, and `|λ i - λ j| ≥ h` when `ε i ≠ ε j`. Then the function `c_λ = l.dsCoeff`
satisfies `‖c_λ(g)‖ ≤ 1` for every `g` in `U(diag ε)`. -/
theorem DiscreteSeries.norm_dsCoeff_le_one (hg : l.HasGap h) (g : USign ε) : ‖l.dsCoeff g‖ ≤ 1 := by
  -- with exponent `0` the determinant factor is `1`
  simpa using norm_dsCoeff_sq_mul_det_pow_le_one hg (Nat.zero_le h) g

/-! ### Smearing -/

/-- Let n ≥ 1, let λ have gap 500n³+A, and let w be integrable on G = U(diag ε) with ∫_K
conj(m_Λ(k)) w(k⁻¹g) dk = ∫_K |m_Λ|² · w(g) for all g (m_Λ = `New.weightMinors` of the lowest K-type
Λ, and dk = `haarK ε` is the Haar measure of mass one on K = U(diag ε) ∩ U(n)).
Then ∫ w(g)c_λ(xga) dg = c_λ(x) ∫ w(g)c_λ(ga) dg. -/
theorem integral_mul_dsCoeff_translate (hg : l.HasLargeGap A) {w : USign ε → ℂ}
    (hw_int : Integrable w)
    (hw_type : ∀ g : USign ε,
      ∫ k : maxCompactU ε, conj (weightMinors l.lowestKType k) * w (k.val⁻¹ * g) ∂haarK ε =
        l.lowestKType.kTypeNormSq * w g)
    (x a : USign ε) :
    ∫ g : USign ε, w g * l.dsCoeff (x * g * a :) =
      l.dsCoeff x * ∫ g : USign ε, w g * l.dsCoeff (g * a :) := by
  -- Average over `K` against `conj (weightMinors l.lowestKType k)`. Putting `k` on `dsCoeff` gives
  -- the right side by `h_proj`, putting it on `w` gives the left side by `hw_type`; both carry
  -- the factor `kTypeNormSq ≠ 0`.
  have h_proj (g : USign ε) : ∫ k : maxCompactU ε,
      conj (weightMinors l.lowestKType k.val) * l.dsCoeff (x * (k.val * (g * a))) ∂haarK ε =
        l.lowestKType.kTypeNormSq * (l.dsCoeff x * l.dsCoeff (g * a)) := by
    simpa [mul_assoc] using integral_conj_weightMinors_lowestKType_mul_dsCoeff hg x (g * a)
  have h_eq : ∫ g : USign ε, (l.lowestKType.kTypeNormSq * w g) * l.dsCoeff (x * g * a :) =
      ∫ g : USign ε, w g * (l.lowestKType.kTypeNormSq * (l.dsCoeff x * l.dsCoeff (g * a :))) := by
    -- both sides are the double integral over `K` and the group
    obtain ⟨h_on_coeff, h_on_w⟩ :=
      integral_conv (k := fun k ↦ conj (weightMinors l.lowestKType k)) (ν := haarK ε) (↑)
        (integrable_of_compactSpace (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero])))
        hw_int (.of_continuous ⟨1, fun g ↦ norm_dsCoeff_le_one hg (x * g * a)⟩)
    simpa [hw_type, h_proj, mul_assoc] using h_on_w.symm.trans h_on_coeff
  -- cancel the constant `kTypeNormSq`
  simpa [mul_left_comm (w _), mul_assoc, integral_const_mul, ne_of_gt] using h_eq

/-- Let `β` be a bump on `U(diag ε)` with `β(g) = b(g g*)² c_λ(g)` for a bump `b` at `0`, where
`c_λ = l.dsCoeff` and `l` has gap 500n³+A. Then the smearing of `c_λ` by `β` is the multiple
`∫ β(g⁻¹) c_λ(g) dg` of `c_λ`. -/
private lemma smear_dsCoeffSmooth_eq_smul (hg : l.HasLargeGap A)
    (b : ContDiffBump (0 : Matrix n n ℂ)) {β : Bumps ε}
    (hβ : ∀ g : USign ε, β.val.val g = ↑(b (g * star g.val.val) ^ 2) * l.dsCoeff g) :
    (smear l.dsCoeffSmooth.val) β =
      ((∫ g : USign ε, β.val.val g⁻¹ * l.dsCoeff g) • l.dsCoeffSmooth).val := by
  -- `g ↦ β g⁻¹` has the left `K`-type of `conj c_λ`, as `b (g⁻¹ g⁻¹*)` is left `K`-invariant in `g`
  have h_type (g : USign ε) :
      ∫ k : maxCompactU ε, conj (weightMinors l.lowestKType k) * β.1.1 (k.1⁻¹ * g)⁻¹ ∂haarK ε =
        l.lowestKType.kTypeNormSq * β.val.val g⁻¹ := by
    set c : ℂ := ↑(b (g⁻¹.val.val * star g⁻¹.val.val) ^ 2) with hc
    have h_translate (k : maxCompactU ε) : β.1.1 (k.1⁻¹ * g)⁻¹ = c * l.dsCoeff ↑(g⁻¹ * k) := by
      simp [hβ, hc, star, ← maxCompactU.coe_inv, mul_assoc]
    have h_proj :
        ∫ k : maxCompactU ε, conj (weightMinors l.lowestKType k) * l.dsCoeff ↑(g⁻¹ * k) ∂haarK ε =
          l.lowestKType.kTypeNormSq * l.dsCoeff ↑g⁻¹ := by
      simpa using integral_conj_weightMinors_lowestKType_mul_dsCoeff hg g⁻¹ 1
    simp_rw [h_translate, mul_left_comm _ c]
    rw [integral_const_mul, h_proj, hβ, mul_left_comm]
  ext x
  have hβ_int : Integrable fun g : USign ε ↦ β.val.val g⁻¹ := by
    simpa using integrable_bump_inv_smul (E := ℂ) 1 β
  simpa [mul_comm (dsCoeff ..)] using integral_mul_dsCoeff_translate hg hβ_int h_type x 1

variable [Nonempty n]

/-- Let the index type n be nonempty, and let l = 2λ have gap 500n³+A, where n is its cardinality.
Every function f in U(𝔤)c_λ, the space generated by c_λ = `l.dsCoeff` under right derivatives, is a
smearing of c_λ. That is, there is a smooth function β of compact support on U(diag ε) (an element
of `New.DiscreteSeries.Bumps`) with f(g) = ∫ β(y⁻¹) c_λ(gy) dy for all g, which is
`New.DiscreteSeries.smear` of c_λ applied to β. -/
theorem exists_smear_dsCoeffSmooth_eq (hg : l.HasLargeGap A) (f : l.DsModule) :
    ∃ β : Bumps ε, (smear l.dsCoeffSmooth.val) β = f.val := by
  -- The range of `smear` is stable under `𝔤` (`rightDeriv_smear`), so it suffices that it
  -- contains `c_λ`. Smear with `β g = b(g g*)² c_λ(g)` for a bump `b` at `0`: this is a nonzero
  -- multiple of `c_λ`.
  let b : ContDiffBump (0 : Matrix n n ℂ) := default
  obtain ⟨P, hP⟩ := l.dsCoeffSmooth.property
  have hP_apply (g : USign ε) : P.val g.val.val = l.dsCoeff g := congrFun hP g
  have h_smooth : ContDiff ℝ (⊤ : ℕ∞) fun x : Matrix n n ℂ ↦ ↑(b (x * star x) ^ 2) * P.val x := by
    have h_self_star : ContDiff ℝ (⊤ : ℕ∞) fun x : Matrix n n ℂ ↦ x * star x :=
      contDiff_id.mul (starL' ℝ).contDiff
    exact (ofRealCLM.contDiff.comp ((b.contDiff.comp h_self_star).pow 2)).mul P.property
  have h_supp : HasCompactSupport fun g : USign ε ↦ ↑(b (g * star g.val.val) ^ 2) * l.dsCoeff g :=
    .intro (isCompact_U_norm_le √b.rOut) (by
      simp +contextual [b.zero_of_le_dist, CStarRing.norm_self_mul_star, sqrt_lt', sq, le_of_lt])
  -- as a smooth function with compact support, this is a bump `β`
  obtain ⟨β, hβ⟩ : ∃ β : Bumps ε, ∀ g : USign ε,
      β.val.val g = ↑(b (g * star g.val.val) ^ 2) * l.dsCoeff g :=
    ⟨⟨⟨_, ⟨_, h_smooth⟩, funext fun g ↦ by simp [← hP_apply]⟩, h_supp⟩, fun _ ↦ rfl⟩
  -- the factor is the integral of `b(…)² |c_λ(g)|² ≥ 0`, which is positive at `g = 1`
  have h_factor : ∫ g, β.val.val g⁻¹ * l.dsCoeff g ≠ 0 := by
    have h_pos : 0 < ∫ g : USign ε, ‖β.val.val g⁻¹ • l.dsCoeff g‖ :=
      integral_pos_of_integrable_nonneg_ne_zero (x := 1) (by fun_prop)
        (integrable_bump_inv_smul _ β).norm (fun _ ↦ norm_nonneg _)
        (by simp [hβ, b, ContDiffBump.one_of_mem_closedBall, default])
    simpa [hβ, ↓dsCoeff_inv hg, ← ofReal_pow, ← ofReal_mul, mul_assoc, conj_mul',
      integral_complex_ofReal] using h_pos.ne'
  let S : Submodule ℂ (SmoothU ε ℂ) := (smear l.dsCoeffSmooth.val).range.submoduleOf (SmoothU ε ℂ)
  have h_generator : l.dsCoeffSmooth ∈ S :=
    (smul_mem_iff _ h_factor).1 ⟨β, smear_dsCoeffSmooth_eq_smul hg b hβ⟩
  refine mem_sInf.1 f.property S ⟨h_generator, ?_⟩
  rintro i j - v ⟨α, hα⟩
  exact ⟨_, rightDeriv_smear _ _ hα _⟩

namespace HCParam.HasLargeGap

variable (hg : l.HasLargeGap A)
include hg

/-! ### Decay, integrability and the product formula -/

/-- For n ≥ 1, `l = 2λ` a parameter for ε of gap 500n³+A, f in U(𝔤)c_λ and a natural number
c ≤ 500n³+A, there is K with |f(g)| ≤ K(2/‖g‖)^c for all g in U(diag ε). Here c_λ is `dsCoeff`,
U(𝔤)c_λ is the space of smooth functions on U(diag ε) generated by c_λ under right derivatives, and
‖g‖ is the norm of g as a complex matrix. -/
theorem exists_decay_bound (f : l.DsModule) (c : ℕ)
    (hc : c ≤ gapThreshold n A) :
    ∃ K : ℝ, ∀ g : USign ε, ‖f.val.val g‖ ≤ K * (2 / ‖(g : Matrix n n ℂ)‖) ^ c := by
  -- `f g = ∫ α(y⁻¹) c_λ(g y) dy`, and `‖g‖ ≤ ‖g y‖ ‖y⁻¹‖` carries the decay of `c_λ` over to `f`
  obtain ⟨α, hα⟩ := exists_smear_dsCoeffSmooth_eq hg f
  have h_int : Integrable fun y : USign ε ↦ ‖α.val.val y⁻¹‖ * ‖y⁻¹.val.val‖ ^ c := by
    simpa [← U.norm_inv] using (integrable_bump_inv_smul (E := ℂ) (fun y ↦ ‖y⁻¹.1.1‖ ^ c) α).norm
  refine ⟨∫ y : USign ε, ‖α.val.val y⁻¹‖ * ‖y⁻¹.val.val‖ ^ c, fun g ↦ ?_⟩
  rw [← hα, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (h_int.mul_const _) (.of_forall fun y ↦ ?_)
  grw [norm_smul, dsCoeffSmooth, norm_dsCoeff_le_pow hg hc, mul_assoc, ← mul_pow]
  gcongr
  simpa [field] using norm_mul_le (g * y).val.val y⁻¹.val.val

omit hg in
/-- For `n ≥ 1` and a natural number `c > 8 n²`, the function `g ↦ (2 / ‖g‖) ^ c` is integrable on
`U(diag ε)`, where `‖g‖` is the operator norm. -/
theorem _root_.New.integrable_two_div_norm_pow {c : ℕ} (hc : 8 * Fintype.card n ^ 2 < c) :
    Integrable fun g : USign ε ↦ (2 / ‖(g : Matrix n n ℂ)‖) ^ c := by
  simpa using (integral_decay_le volume (j := .id (USign ε)) .monoidHom_id hc 1).1

/-- For `λ` of gap `500 n³ + A`, `f` in `U(𝔤) c_λ` and a natural number `C ≤ A + 1`, the function
`g ↦ f g * ‖g‖ ^ C` is integrable on `U(diag ε)`, where `‖g‖` is the operator norm. -/
theorem integrable_mul_norm_pow (f : l.DsModule) (C : ℕ) (hC : C ≤ A + 1) :
    Integrable fun g : USign ε ↦ f.val.val g * (‖(g : Matrix n n ℂ)‖ : ℂ) ^ C := by
  -- Decay of order `C + N` absorbs the weight `‖g‖ ^ C` and leaves order `N`, the least
  -- for which `integrable_two_div_norm_pow` gives integrability.
  let N : ℕ := 8 * Fintype.card n ^ 2 + 1
  have h_order : C + N ≤ gapThreshold n A := by
    unfold gapThreshold N
    nlinarith [Fintype.card_pos (α := n), pow_pos (Fintype.card_pos (α := n)) 2]
  obtain ⟨K, hK⟩ := hg.exists_decay_bound f (C + N) h_order
  refine ((integrable_two_div_norm_pow (c := N) (Nat.lt_succ_self _)).const_mul (K * 2 ^ C)).mono'
    (by fun_prop) (.of_forall fun g ↦ ?_)
  grw [norm_mul, hK, pow_add]
  simp [field, div_pow]

/-- For `λ` of gap `500 n³ + A`, every function in `U(𝔤) c_λ` is integrable. -/
theorem integrable (f : l.DsModule) : Integrable f.val.val := by
  simpa using hg.integrable_mul_norm_pow f 0 (Nat.zero_le _)

/-- For `λ` of gap `500 n³ + A`, every function in `U(𝔤) c_λ` is square integrable. -/
theorem memLp (f : l.DsModule) : MemLp f.val.val 2 := by
  -- `f` is integrable and bounded (decay of order `0`), hence square integrable.
  apply IsBoundedMeasurable.memLp_two _ (hg.integrable f)
  exact .of_continuous (by simpa using hg.exists_decay_bound f 0 (Nat.zero_le _))

/-- For signs `ε` with `n` nonempty and a parameter `l = 2λ` of gap `500 n³ + A`, the formal degree
`deg_λ` is positive; `deg_λ` is the reciprocal of the integral of `|c_λ|²` over `U(diag ε)` for the
Haar measure `haarU`. -/
@[simp]
lemma _root_.New.formalDegree_pos : 0 < l.formalDegree := by
  -- the inverse is the integral of `|c_λ|²`, which is continuous, nonnegative and `1` at `1`
  exact inv_pos.2 (integral_pos_of_integrable_nonneg_ne_zero (x := 1) (by fun_prop)
    (hg.memLp l.dsGenerator).norm.integrable_sq (fun _ ↦ sq_nonneg _) (by simp))

/-- Let `l = 2λ` be a parameter for the signs `ε` with gap `500 n³ + A` (`HasLargeGap`), and let
`C ≤ A + 1` be a natural number. Then `g ↦ e_λ g * ‖g‖ ^ C` is integrable on the unitary group
`U(diag ε)`. Here `e_λ = deg_λ · conj c_λ` is `New.HCParam.dsKernel` and `‖g‖` is the operator
norm. -/
theorem integrable_dsKernel_mul_norm_pow (C : ℕ) (hC : C ≤ A + 1) :
    Integrable fun g : USign ε ↦ l.dsKernel g * (‖(g : Matrix n n ℂ)‖ : ℂ) ^ C := by
  -- `conj (l.dsCoeff g)` is `(-l).dsCoeff g`, the generator of the module for the parameter `-l`
  simpa [dsKernel, mul_assoc] using (integrable_mul_norm_pow hg.neg dsGenerator C hC).const_mul
    l.formalDegree

/-- Schur orthogonality: for n ≥ 1, `l = 2λ` a parameter for ε of gap 500n³+A, and x, a in U(diag
ε), deg_λ ∫ c_λ(xya) conj(c_λ(y)) dy = c_λ(x)c_λ(a). Here c_λ is `dsCoeff`, dy is the Haar measure
`volume` on U(diag ε), and deg_λ is the formal degree, the reciprocal of ∫ |c_λ|² dy. -/
theorem _root_.New.dsCoeff_schur_orthogonality (x a : USign ε) :
    l.formalDegree * ∫ y : USign ε, l.dsCoeff (x * y * a :) * conj (l.dsCoeff y) =
      l.dsCoeff x * l.dsCoeff a := by
  -- `integral_mul_dsCoeff_translate` for the weight `g ↦ c_λ(g⁻¹) = conj (c_λ(g))`
  have h_left (x a : USign ε) : ∫ g : USign ε, l.dsCoeff ↑g⁻¹ * l.dsCoeff (x * g * a :) =
      l.dsCoeff x * ∫ g : USign ε, l.dsCoeff ↑g⁻¹ * l.dsCoeff (g * a :) :=
    integral_mul_dsCoeff_translate hg (hg.integrable l.dsGenerator).comp_inv
      (by simpa using (integral_conj_weightMinors_lowestKType_mul_dsCoeff hg ·⁻¹ 1)) x a
  -- substitute `g ↦ a⁻¹ / g` in `h_left a 1` to move `a` from the left to the right
  have h_right : ∫ g : USign ε, l.dsCoeff ↑g⁻¹ * l.dsCoeff (g * a :) =
      l.dsCoeff a * ∫ g : USign ε, l.dsCoeff ↑g⁻¹ * l.dsCoeff g := by
    simpa [div_eq_mul_inv, mul_comm] using (integral_div_left_eq_self _ _ a⁻¹).trans (h_left a 1)
  have h_norm : l.formalDegree * ∫ g : USign ε, l.dsCoeff ↑g⁻¹ * l.dsCoeff g = 1 := by
    simp_rw [dsCoeff_inv hg, conj_mul', ← ofReal_pow, integral_complex_ofReal]
    simpa [formalDegree] using mul_inv_cancel₀ (ofReal_ne_zero.2 (formalDegree_pos hg).ne')
  simp_rw [mul_comm _ (conj _), ← dsCoeff_inv hg, h_left, h_right]
  linear_combination l.dsCoeff x * l.dsCoeff a * h_norm

/-! ### The model in `L²` -/

/-- The linear map from U(𝔤)c_λ to L²(U(diag ε)) sending a function f to √(deg_λ)·f. -/
def toL2 : l.DsModule →ₗ[ℂ] USign ε →₂[volume] ℂ :=
  √l.formalDegree •
    IsLinearMap.mk' (R := ℂ) (fun f : l.DsModule ↦ (hg.memLp f).toLp) ⟨by tauto, by tauto⟩

-- The measure `volume` of `hw` and `hz` is written out. Left to the default `by volume_tac`, it is
-- filled in only after the whole statement is elaborated, and until then every unification with
-- `MemLp _ 2 ?μ` fails slowly. The instance given for `hw` is the one elaboration chose before, so
-- the statement is the same term.
omit [Nonempty n] hg in
/-- For square integrable functions `w` and `z` on `U(diag ε)`, the inner product in `L²` of `w`
with the right translate of `z` by `x` is `∫ g, z (g * x) * conj (w g)`. -/
theorem _root_.New.inner_toLp_rightRegularL2_toLp {w z : USign ε → ℂ}
    (hw : MemLp (m0 := Subtype.instMeasurableSpace) w 2 volume) (hz : MemLp z 2 volume)
    (x : USign ε) :
    ⟪hw.toLp w, rightRegularL2 x (hz.toLp z)⟫_ℂ = ∫ g : USign ε, z (g * x) * conj (w g) :=
  integral_congr_ae (hw.coeFn_toLp.comp₂ _ (AEEqFun.coeFn_mk ..))

/-- The matrix coefficient of right translation by `x` between the images in `L²` of two functions
`y`, `z` of `U(𝔤) c_λ` is the formal degree times `∫ g, z (g * x) * conj (y g)`. -/
theorem inner_toL2_rightRegularL2 (y z : l.DsModule) (x : USign ε) :
    ⟪hg.toL2 y, rightRegularL2 x (hg.toL2 z)⟫_ℂ =
      l.formalDegree * ∫ g : USign ε, z.val.val (g * x) * conj (y.val.val g) := by
  simp [toL2, inner_smul_left_eq_smul, inner_toLp_rightRegularL2_toLp, smul_smul, ← real_smul,
    inner_smul_right_eq_smul, le_of_lt]

/-- The orbit map `g ↦ R(g) c_λ` of the image of the generator in `L²` is continuous, where `R` is
right translation. -/
theorem continuous_rightRegularL2_toL2_dsGenerator :
    Continuous fun g : USign ε ↦ rightRegularL2 g (hg.toL2 l.dsGenerator) :=
  isUnitaryRep_rightRegularL2.continuous _

/-- The inner product of `w` in `L²` with the smearing of the orbit map `g ↦ R(g) c_λ` by a bump
function `α` may be taken under the integral sign. -/
theorem inner_smear_rightRegularL2_toL2_dsGenerator
    (w : USign ε →₂[volume] ℂ) (α : Bumps ε) (g : USign ε) :
    ⟪w, smear (fun x : USign ε ↦ rightRegularL2 x (hg.toL2 l.dsGenerator))
        hg.continuous_rightRegularL2_toL2_dsGenerator α g⟫_ℂ =
      ∫ u : USign ε, ⟪w, α.val.val u⁻¹ • rightRegularL2 (g * u) (hg.toL2 l.dsGenerator)⟫_ℂ :=
  (integral_inner (integrable_bump_inv_smul _ α
    (hg.continuous_rightRegularL2_toL2_dsGenerator.comp (continuous_const_mul g))) w).symm

/-- If the function `y` of `U(𝔤) c_λ` is the smearing of `c_λ` by a bump function `α`, then its
right translate by `g` in `L²` is `∫ x, α x⁻¹ • R(g x) c_λ`, the smearing by `α` of the orbit map
of `c_λ`. -/
theorem rightRegularL2_toL2_eq_smear {y : l.DsModule} {α : Bumps ε}
    (hα : (smear l.dsCoeffSmooth.val) α = y.val) (g : USign ε) :
    rightRegularL2 g (hg.toL2 y) =
      smear (fun x : USign ε ↦ rightRegularL2 x (hg.toL2 l.dsGenerator))
        hg.continuous_rightRegularL2_toL2_dsGenerator α g := by
  -- Test against simple functions `w`, which are dense, and exchange the two integrals.
  refine (simpleFunc.denseRange (by simp)).eq_of_inner_right ℂ fun w ↦ ?_
  have hw : Integrable (toSimpleFunc w) :=
    (SimpleFunc.memLp_iff_integrable (p := 2) nofun).1 (simpleFunc.memLp w)
  have h_swap : ∫ x : USign ε, conj (toSimpleFunc w x) *
        ∫ u : USign ε, α.val.val u⁻¹ * l.dsCoeff (x * g * u :) =
      ∫ u : USign ε, α.val.val u⁻¹ *
        ∫ x : USign ε, conj (toSimpleFunc w x) * l.dsCoeff (x * g * u :) := by
    simpa using (integral_conv (· * g) (hw.inner_const 1) (integrable_bump_inv_smul (E := ℂ) 1 α)
      (.of_continuous ⟨1, norm_dsCoeff_le_one hg⟩)).1
  rw [hg.inner_smear_rightRegularL2_toL2_dsGenerator, ← toLp_toSimpleFunc w]
  simpa [toL2, inner_toLp_rightRegularL2_toLp, -map_mul, ← hα,
    mul_left_comm (α.val.val _) (↑√l.formalDegree), mul_comm (conj (toSimpleFunc w _)),
    inner_smul_right_eq_smul, mul_assoc, integral_const_mul, ne_of_gt] using h_swap

/-- The action `dsAction` of `gl n` on `U(𝔤) c_λ` is the derivative, along `toL2`, of right
translation on `L²`. -/
theorem isDerivedAction_toL2 :
    IsDerivedAction rightRegularL2 hg.toL2 l.dsAction := by
  -- `v` is a smearing of `c_λ` by some `β`, and `Y v` is the smearing by the derivative of `β`.
  intro Y v
  obtain ⟨β, hβ⟩ := exists_smear_dsCoeffSmooth_eq hg v
  have hYβ : (smear l.dsCoeffSmooth.val) (bumpDeriv Y β) = (l.dsAction Y v).val :=
    rightDeriv_smear _ _ hβ Y
  simpa [hg.rightRegularL2_toL2_eq_smear hβ, ↓← hg.rightRegularL2_toL2_eq_smear hYβ] using
    hasDerivAt_smear _ β hg.continuous_rightRegularL2_toL2_dsGenerator (hasDerivAt_expU Y 1 0)

/-- For signs `ε` with `n` nonempty and a parameter `l = 2λ` of gap `500 n³ + A`, let `y` be any
function in `U(𝔤) c_λ`, the module generated by `c_λ` under right derivatives inside the smooth
functions on `U(diag ε)`. Then `y` is its own matrix coefficient against the generator `c_λ`:
`⟪c_λ, R(g) y⟫ = y g` for every `g ∈ U(diag ε)`. Here both functions are placed in `L²(U(diag ε))`
by `toL2` (multiplication by `√deg_λ`), and `R` is right translation. -/
theorem inner_toL2_dsGenerator_rightRegularL2 (y : l.DsModule)
    (g : USign ε) :
    ⟪hg.toL2 l.dsGenerator, rightRegularL2 g (hg.toL2 y)⟫_ℂ = y.val.val g := by
  -- For `y = c_λ` this is Schur orthogonality; a general `y` is a smearing of `c_λ`.
  obtain ⟨β, hβ⟩ := exists_smear_dsCoeffSmooth_eq hg y
  have h_schur (u : USign ε) : ⟪hg.toL2 l.dsGenerator,
      rightRegularL2 (g * u) (hg.toL2 l.dsGenerator)⟫_ℂ = l.dsCoeff (g * u) := by
    simpa [hg.inner_toL2_rightRegularL2, -map_mul] using dsCoeff_schur_orthogonality hg 1 (g * u)
  rw [hg.rightRegularL2_toL2_eq_smear hβ, hg.inner_smear_rightRegularL2_toL2_dsGenerator]
  simp [← hβ, -map_mul, h_schur, inner_smul_right_eq_smul]

/-- For signs `ε` with `n` nonempty, let `l = 2λ` be a parameter with gap `500 n³ + A`
(`hg : l.HasLargeGap A`). Let `toL2` be the embedding f ↦ √(deg_λ)·f of the module `U(𝔤) c_λ`,
generated by `c_λ` under right derivatives, into `L²(U(diag ε))`. Then: the module action `dsAction`
is the derivative of the right regular representation along `toL2`; every `y` satisfies
`⟪toL2 c_λ, R(g) toL2 y⟫ = y(g)`; and `⟪toL2 y, R(x) toL2 z⟫ = deg_λ · ∫ z(g x) · conj(y(g)) dg`
over `U(diag ε)`, where `deg_λ` is the formal degree `formalDegree`. -/
theorem isDerivedAction_toL2_and_inner_toL2 :
    IsDerivedAction rightRegularL2 hg.toL2 l.dsAction ∧
    (∀ (y : l.DsModule) (g : USign ε),
      ⟪hg.toL2 l.dsGenerator, rightRegularL2 g (hg.toL2 y)⟫_ℂ = y.val.val g) ∧
    ∀ (y z : l.DsModule) (x : USign ε), ⟪hg.toL2 y, rightRegularL2 x (hg.toL2 z)⟫_ℂ =
      l.formalDegree * ∫ g : USign ε, z.val.val (g * x) * conj (y.val.val g) :=
  ⟨hg.isDerivedAction_toL2, hg.inner_toL2_dsGenerator_rightRegularL2, hg.inner_toL2_rightRegularL2⟩

/-- The map `toL2` from `U(𝔤) c_λ` to `L²` is injective. -/
theorem toL2_injective : Function.Injective hg.toL2 := by
  -- a function of `U(𝔤) c_λ` is a matrix coefficient of its image in `L²`
  intro y z h_eq
  ext g
  simp only [← hg.inner_toL2_dsGenerator_rightRegularL2, h_eq]

section Instances

omit hg
variable [hg' : l.HasLargeGap A]

/-- The norm that `U(𝔤) c_λ` inherits from `L²` through `toL2`. -/
instance : NormedAddCommGroup l.DsModule := .induced _ _ hg'.toL2 hg'.toL2_injective

/-- The inner product that `U(𝔤) c_λ` inherits from `L²` through `toL2`. -/
instance : InnerProductSpace ℂ l.DsModule := .induced hg'.toL2

end Instances

/-- The generator `c_λ` has norm `1` for the norm pulled back from `L²` by `toL2`. -/
theorem norm_dsGenerator : ‖l.dsGenerator‖ = 1 := by
  -- the inner product of the generator with itself is its value at `1`, which is `1`
  have h_sq : (‖hg.toL2 l.dsGenerator‖ : ℂ) ^ 2 = 1 := by
    simpa using hg.inner_toL2_dsGenerator_rightRegularL2 l.dsGenerator 1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (mod_cast h_sq)

/-- Each value of a function in `U(𝔤) c_λ` is bounded by the norm of the function pulled back from
`L²` by `toL2`. -/
theorem norm_apply_le_norm (y : l.DsModule) (g : USign ε) :
    ‖y.val.val g‖ ≤ ‖y‖ := by
  -- `y g` is a matrix coefficient against a unit vector, and `rightRegularL2` acts by isometries
  have h_norm : ‖hg.toL2 l.dsGenerator‖ = 1 := hg.norm_dsGenerator
  calc ‖y.val.val g‖
    _ = ‖⟪hg.toL2 l.dsGenerator, rightRegularL2 g (hg.toL2 y)⟫_ℂ‖ := by
      rw [hg.inner_toL2_dsGenerator_rightRegularL2]
    _ ≤ ‖hg.toL2 l.dsGenerator‖ * ‖rightRegularL2 g (hg.toL2 y)‖ := norm_inner_le_norm _ _
    _ = ‖hg.toL2 y‖ := by simp [h_norm, rightRegularL2]

/-- The inner product that `U(𝔤) c_λ` inherits from `L²` is invariant under `𝔲(diag ε)`, and the
Casimir operator Ω = ∑ E_ab E_ba of `gl n` is at least `l.casimirValue`, the scalar by which Ω acts
on `c_λ`, on `U(𝔤) c_λ`. -/
theorem isUnitaryCasimirGe : IsUnitaryCasimirGe l l.dsAction := by
  refine ⟨hg.isDerivedAction_toL2.form_E_eq_sign_mul isUnitaryRep_rightRegularL2, ?_⟩
  -- the Casimir operator is central, so it acts on the whole module by its eigenvalue on `c_λ`
  simp only [dsAction, casimirK_generatedModule casimir_dsCoeffSmooth]
  intro y
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [sq]

end HCParam.HasLargeGap

end New

end SchurOrthogonality

/-!
## Lipschitz and tail bounds for c_λ

* `New.norm_dsCoeff_sub_le`: the Lipschitz bound for `c_λ` under right translation.
* `New.measure_ball_le_integral_dsCoeff`: since `‖c_λ‖ ≥ 1 / 2` on a small ball about `1`
  (`New.half_le_norm_dsCoeff`), a covering argument bounds the measure of a ball of radius `r` in
  terms of `∫ ‖c_λ‖ ^ 2`, on any group with a homomorphism to `New.USign ε`.
* `New.integral_formalDegree_mul_two_div_norm_pow_le`: the resulting bound for the integral of
  `l.formalDegree * (2 / ‖g‖) ^ c`.
-/

namespace New

open Matrix MeasureTheory Fintype Ring Real unitInterval DiscreteSeries Norms.L2Operator U GlModule

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] {ε : n → ℤˣ} {l : HCParam ε} {B L : ℕ}

/-- For `l = 2λ` of gap `500 n³ + B` with all `|l a| ≤ L`, the right derivative of `c_λ` along a
matrix `X` is bounded by `(n + 1)⁴ (n + L + 1) ‖X‖` at every point of `U(diag ε)`. -/
theorem norm_rightDeriv_dsCoeffSmooth_le [hg : l.HasLargeGap B] (hL : ∀ a : n, |l a| ≤ L)
    (y : USign ε) (X : Matrix n n ℂ) :
    ‖(rightDeriv ε ℂ X l.dsCoeffSmooth).val y‖ ≤ (card n + 1) ^ 4 * (card n + L + 1) * ‖X‖ := by
  -- The derivative is the image under `X` of the highest vector `l.dsGenerator`, which has norm
  -- one. Values are bounded by norms, so the bound for the action of `X` applies.
  have action_le : ‖l.dsAction X l.dsGenerator‖ ≤
      (card n + 1) ^ 4 * (↑(L + card n) + 1 + (0 : ℕ)) * ‖X‖ * ‖l.dsGenerator‖ :=
    ((isKHighest_dsGenerator hg).norm_apply_le_of_mem_filtration hg.isUnitaryCasimirGe
      (abs_lowestKType_le hg hL) self_mem_filtration X).2
  refine (hg.norm_apply_le_norm (l.dsAction X l.dsGenerator) y).trans (action_le.trans_eq ?_)
  simp [hg.norm_dsGenerator, add_comm]

omit [Nonempty n] in
/-- For g in U(diag ε), A = g − 1 and real t, the matrix γ = 1 + t A u⁻¹ with u = 1 − ((t − 1)/2) A
satisfies γᴴ J γ = J, where J = diag ε and the inverse of a non-unit is 0. -/
theorem conjTranspose_mul_signMatrix_mul_curve (g : USign ε) (t : ℝ) :
    let A : Matrix n n ℂ := g.val.val - 1
    let u : Matrix n n ℂ := 1 - ((t - 1) * 2⁻¹) • A
    (1 + t • A * u⁻¹ʳ)ᴴ * signMatrix ε * (1 + t • A * u⁻¹ʳ) = signMatrix ε := by
  -- As `γ * u = 1 + ((1 + t) / 2) • A`, one has
  -- `(γ * u)ᴴ J (γ * u) - uᴴ J u = t • (gᴴ J g - J) = 0`.
  intro A u
  by_cases hu : IsUnit u
  · have factor : 1 + t • A * u⁻¹ʳ = (u + t • A) * hu.unit⁻¹ := by
      simp [add_mul, ← inverse_unit, mul_inverse_cancel _ hu]
    rw [factor, gram_mul, gram_inv_of_gram_eq]
    simp [u, A, show g.val.valᴴ * _ * _ = _ from mem_unitaryGroupOf_iff.1 g.property,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add]
    module
  · simp [inverse_non_unit _ hu]

/-- Let `n` be a nonempty finite type and `A` a complex `n × n` matrix with operator norm `‖A‖ < 1`.
For `t ∈ [0, 1]`, the curve `γ s = 1 + s • A * (1 - ((s - 1) / 2) • A)⁻¹` (where the ring inverse of
a non-unit is `0`) is differentiable at `t`, with `‖γ t‖ ≤ 3` and derivative `γ'` satisfying
`‖γ'‖ ≤ 4 * ‖A‖`. -/
private lemma exists_hasDerivAt_curve {A : Matrix n n ℂ} (hA : ‖A‖ < 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let u (s : ℝ) : Matrix n n ℂ := 1 - ((s - 1) * 2⁻¹) • A
    ∃ γ' : Matrix n n ℂ,
      HasDerivAt (fun s ↦ 1 + s • A * (u s)⁻¹ʳ) γ' t ∧
      ‖1 + t • A * (u t)⁻¹ʳ‖ ≤ 3 ∧ ‖γ'‖ ≤ 4 * ‖A‖ := by
  intro u
  rcases ht with ⟨ht₀, ht₁⟩
  have small : ‖((t - 1) * 2⁻¹) • A‖ ≤ 2⁻¹ := by
    grw [norm_smul, hA, norm_eq_abs]
    grind
  -- `u t` is a unit `w` with `‖w⁻¹‖ ≤ 2`, by the geometric series.
  let w : (Matrix n n ℂ)ˣ := Units.oneSub _ (small.trans_lt two_inv_lt_one)
  have hγ : 1 + t • A * (u t)⁻¹ʳ = 1 + t • (A * w⁻¹) := by simp [← inverse_unit, u, w]
  have norm_inv_le : ‖w⁻¹.val‖ ≤ 2 := by
    refine (tsum_geometric_le_of_norm_lt_one _ (small.trans_lt two_inv_lt_one)).trans ?_
    grw [small]
    bound
  -- The derivative of `γ` at `t`, from that of the inverse at the unit `w`.
  let γ' : Matrix n n ℂ := t • (2 : ℝ)⁻¹ • (A * (w⁻¹ * (A * w⁻¹))) + A * w⁻¹
  have hγ' : HasDerivAt (fun s ↦ 1 + s • A * (u s)⁻¹ʳ) γ' t := by
    have hw : u t = w.val := by simp [u, w]
    have h_u : HasDerivAt u (-((2 : ℝ)⁻¹ • A)) t := by
      simpa [u] using ((((hasDerivAt_id t).sub_const 1).mul_const 2⁻¹).smul_const A).const_sub 1
    have h_inv : HasDerivAt (fun s ↦ (u s)⁻¹ʳ) ((2 : ℝ)⁻¹ • (w⁻¹.val * (A * w⁻¹.val))) t := by
      simpa [Function.comp_def, mul_assoc] using
        (hasFDerivAt_ringInverse (𝕜 := ℝ) w).comp_hasDerivAt_of_eq t h_u hw.symm
    -- the product rule, then the derivative is rearranged into `γ'`
    refine ((((hasDerivAt_id t).smul_const A).mul h_inv).const_add 1).congr_deriv ?_
    rw [hw, inverse_unit, one_smul, id, smul_mul_assoc, mul_smul_comm, add_comm]
  have norm_γ : ‖1 + t • A * (u t)⁻¹ʳ‖ ≤ 3 := by
    grw [hγ, norm_add_le, norm_smul, norm_mul_le, norm_inv_le, hA, norm_of_nonneg ht₀, ht₁]
    norm_num
  have norm_γ' : ‖γ'‖ ≤ 4 * ‖A‖ := by
    grw [norm_add_le, norm_smul, norm_smul, norm_mul_le, norm_mul_le, norm_mul_le, norm_inv_le,
      norm_inv_le, norm_of_nonneg ht₀, ht₁]
    norm_num
    nlinarith [norm_nonneg A]
  exact ⟨γ', hγ', norm_γ, norm_γ'⟩

omit [Nonempty n] in
/-- The curve `t ↦ 1 + t A (1 - ((t - 1) / 2) A)⁻¹` in `U(diag ε)` joining `1` to `g`,
where `A = g - 1` and the inverse of a non-unit is `0`. -/
private noncomputable def cayleyCurve (g : USign ε) (t : ℝ) : USign ε :=
  let A : Matrix n n ℂ := g.val.val - 1
  let u : Matrix n n ℂ := 1 - ((t - 1) * 2⁻¹) • A
  of IsHermitianInvolution.isUnit (1 + t • A * u⁻¹ʳ) (conjTranspose_mul_signMatrix_mul_curve g t)

section DsCoeffBounds

variable [hg : l.HasLargeGap B] (hL : ∀ a : n, |l a| ≤ L)
include hg hL

/-- For `g ∈ U(diag ε)` with `‖g - 1‖ < 1` and `t ∈ [0, 1]`, the discrete-series coefficient
`s ↦ l.dsCoeff (x * cayleyCurve g s)` is differentiable at `t` with derivative bounded by
`100 * (card n + L + 1) ^ 5 * ‖g - 1‖`. -/
private lemma exists_hasDerivAt_dsCoeff_cayleyCurve (x g : USign ε) (hA : ‖g.val.val - 1‖ < 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ D : ℂ, HasDerivAt (fun s ↦ l.dsCoeff (x * cayleyCurve g s :)) D t ∧
      ‖D‖ ≤ 100 * (card n + L + 1) ^ 5 * ‖g.val.val - 1‖ := by
  let A : Matrix n n ℂ := g.val.val - 1
  obtain ⟨γ', hγ', norm_γ, norm_γ'⟩ :
      ∃ γ' : Matrix n n ℂ, HasDerivAt (fun s ↦ (cayleyCurve g s).val.val) γ' t ∧
        ‖(cayleyCurve g t).val.val‖ ≤ 3 ∧ ‖γ'‖ ≤ 4 * ‖A‖ :=
    exists_hasDerivAt_curve hA ht
  have hγ' : HasDerivAt (fun s ↦ (x * cayleyCurve g s).val.val) (x * γ') t := hγ'.const_mul x.1.1
  have direction : x * γ' = (x * cayleyCurve g t).val * ((cayleyCurve g t)⁻¹.val.val * γ') := by
    simp [mul_assoc]
  refine ⟨_, hasDerivAt_curve l.dsCoeffSmooth (hγ'.congr_deriv direction), ?_⟩
  calc _ ≤ (card n + 1) ^ 4 * (card n + L + 1) * ‖(cayleyCurve g t)⁻¹.val.val * γ'‖ :=
         norm_rightDeriv_dsCoeffSmooth_le hL ..
    _ ≤ (card n + L + 1) ^ 4 * (card n + L + 1) * (3 * (4 * ‖A‖)) := by
      grw [norm_mul_le, U.norm_inv, norm_γ, norm_γ']
      gcongr
      simp
    _ = 12 * (card n + L + 1) ^ 5 * ‖A‖ := by ring
    _ ≤ 100 * (card n + L + 1) ^ 5 * ‖A‖ := by gcongr; norm_num

/-- For l = 2λ a parameter of gap 500n³+B with all |l_a| ≤ L, and x, g in U(diag ε):
|c_λ(xg) − c_λ(x)| ≤ 100(n+L+1)⁵‖g−1‖, in the operator norm. -/
theorem norm_dsCoeff_sub_le (x g : USign ε) :
    ‖l.dsCoeff (x * g :) - l.dsCoeff x‖ ≤ 100 * (card n + L + 1) ^ 5 * ‖g.val.val - 1‖ := by
  -- Join `1` to `g` by `cayleyCurve g` and apply the mean value inequality on `[0, 1]`.
  by_cases! hA : 1 ≤ ‖g.val.val - 1‖
  · -- Far from `1` the trivial bound `2` suffices.
    grw [norm_sub_le, norm_dsCoeff_le_one hg, norm_dsCoeff_le_one hg, ← hA]
    exact mod_cast by lia
  choose! D hD D_le using exists_hasDerivAt_dsCoeff_cayleyCurve hL x g hA
  simpa [cayleyCurve] using (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hD t ht).hasDerivWithinAt) D_le zero_mem one_mem

/-- Let `l` have gap 500n³+B, all |l_a| ≤ L, and β ≥ n + L + 1, where n = card n. If g in
`New.USign ε` satisfies ‖g − 1‖ ≤ (200 β⁵)⁻¹ in the operator norm, then ‖c_λ(g)‖ ≥ 1/2. -/
theorem half_le_norm_dsCoeff {β : ℝ} (hβ : card n + L + 1 ≤ β) {g : USign ε}
    (hg_near : ‖g.val.val - 1‖ ≤ (200 * β ^ 5)⁻¹) :
    2⁻¹ ≤ ‖l.dsCoeff g‖ := by
  have β_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ
  -- `l.dsCoeff g` is within `1 / 2` of `l.dsCoeff 1 = 1`.
  have close : ‖l.dsCoeff g - 1‖ ≤ 2⁻¹ :=
    calc _ ≤ 100 * (card n + L + 1) ^ 5 * ‖g.1.1 - 1‖ := by simpa using norm_dsCoeff_sub_le hL 1 g
      _ ≤ 100 * β ^ 5 * (200 * β ^ 5)⁻¹ := by grw [hg_near, hβ]
      _ = 2⁻¹ := by field
  grind [abs_norm_sub_norm_le (l.dsCoeff g) 1, norm_one]

/-- Let `l` have gap `500 n³ + B` and all `|l a| ≤ L`. Let `j` be a homomorphism from a group `S`
to `USign ε` and `ν` a right invariant measure on `S` for which `l.dsCoeff ∘ j` is square
integrable. For `r ≥ 1` the set of `s` with `‖j s‖ ≤ r` has measure at most
`(2000 * ℓ ^ 6 * r ^ 2) ^ (2 * card n ^ 2)` times `∫ 4 * ‖l.dsCoeff (j s)‖ ^ 2`, where
`ℓ = card n + L + 1`. -/
theorem measure_ball_le_integral_dsCoeff {S : Type} [Group S] [MeasurableSpace S]
    [MeasurableMul S] (ν : Measure S) [ν.IsMulRightInvariant] (j : S →* USign ε)
    (h_int : Integrable (fun s : S ↦ ‖l.dsCoeff (j s)‖ ^ 2) ν) (r : ℝ) (hr : r ≥ 1) :
    ν {s : S | ‖(j s).val.val‖ ≤ r} ≤
      ENNReal.ofReal ((2000 * (card n + L + 1) ^ 6 * r ^ 2) ^ (2 * card n ^ 2)) *
        ENNReal.ofReal (∫ s : S, 4 * ‖l.dsCoeff (j s)‖ ^ 2 ∂ν) := by
  let δ : ℝ := (200 * (card n + L + 1) ^ 5)⁻¹
  -- On the ball of radius `δ` around `1` we have `1 ≤ 4 * ‖l.dsCoeff (j s)‖ ^ 2`.
  have small_ball : ν {s | ‖(j s).1.1 - 1‖ ≤ δ} ≤ .ofReal (∫ s, 4 * ‖l.dsCoeff (j s)‖ ^ 2 ∂ν) := by
    refine (h_int.const_mul 4).measure_le_integral (.of_forall (by simp)) fun s hs ↦ ?_
    grw [← half_le_norm_dsCoeff hL le_rfl hs]
    norm_num
  -- The covering bound `measure_ball_le_covering` compares the two balls, with the factor
  -- `K ^ (2 * card n ^ 2)` for any `K ≥ 3 * δ⁻¹ * r ^ 2`.
  have const_le :
      3 * (200 * (card n + L + 1) ^ 5) * r ^ 2 ≤ 2000 * (card n + L + 1) ^ 6 * r ^ 2 := by
    rw [← mul_assoc]
    gcongr <;> norm_num [add_nonneg, le_add_iff_nonneg_left]
  grw [← small_ball]
  simpa [δ] using measure_ball_le_covering ν j 1 (by bound) hr const_le

end DsCoeffBounds

/-- For a parameter of large gap with entries bounded by L, the volume of the operator-norm ball
of radius R ≥ 1 is at most (2000 (n + L + 1)⁶ R²)^(2n²) times 4 divided by the formal degree. -/
theorem volume_norm_ball_le_of_formalDegree [hg : l.HasLargeGap B] (hL : ∀ a : n, |l a| ≤ L)
    (R : ℝ) (hR : 1 ≤ R) :
    volume {g : USign ε | ‖(g : Matrix n n ℂ)‖ ≤ R} ≤
      ENNReal.ofReal ((2000 * (card n + L + 1) ^ 6 * R ^ 2) ^ (2 * card n ^ 2)) *
        ENNReal.ofReal (4 / l.formalDegree) := by
  have h_mass : ∫ g : USign ε, 4 * ‖l.dsCoeff g‖ ^ 2 = 4 / l.formalDegree := by
    simp [integral_const_mul, formalDegree, div_eq_mul_inv]
  simpa only [MonoidHom.id_apply, h_mass] using measure_ball_le_integral_dsCoeff hL volume
    (.id (USign ε)) (hg.memLp l.dsGenerator).norm.integrable_sq R hR

/-- For a parameter `l` and a natural number `c > 8 n²`, the function
`g ↦ deg_λ * (2 / ‖g‖) ^ c` is integrable on `U(diag ε)`, where `deg_λ = l.formalDegree`. -/
theorem integrable_formalDegree_mul_two_div_norm_pow (l : HCParam ε) {c : ℕ}
    (hc : 8 * card n ^ 2 < c) :
    Integrable fun g : USign ε ↦ l.formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ c :=
  (integrable_two_div_norm_pow hc).const_mul l.formalDegree

/-- Let n = `card n` ≥ 1, and let `l = 2λ` be a parameter of gap `500 n³ + B`: its entries are
distinct and congruent to n - 1 mod 2, and |λ i - λ j| ≥ 500 n³ + B whenever ε i ≠ ε j. Suppose all
`|l a| ≤ L` and `c > 8 n²` is a natural number. Then the integral of `deg_λ * (2 / ‖g‖) ^ c` over
`U(diag ε)`, for its `volume` `New.haarU`, is at most `8 (2000 (n + L + 1)⁶) ^ (2 n²) 2 ^ c`, where
`deg_λ = l.formalDegree` is the reciprocal of the integral of |c_λ|² = |`l.dsCoeff`|² for that same
measure. -/
theorem integral_formalDegree_mul_two_div_norm_pow_le [hg : l.HasLargeGap B]
    (hL : ∀ a : n, |l a| ≤ L) {c : ℕ} (hc : 8 * card n ^ 2 < c) :
    ∫ g : USign ε, l.formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ c ≤
      8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ c := by
  -- Balls have measure at most `(K * R ^ 2) ^ (2 * card n ^ 2) * (4 / l.formalDegree)`;
  -- integrating by layers costs a factor `2`, because `c ≤ 2 * (c - 4 * card n ^ 2)`.
  have h_deg_pos : 0 < l.formalDegree := formalDegree_pos hg
  let K : ℝ := 2000 * (card n + L + 1) ^ 6
  have h_factor : (c : ℝ) ≤ 2 * (c - (2 : ℕ) * (2 * card n ^ 2 : ℕ)) := by
    push_cast
    linarith [show 8 * (card n : ℝ) ^ 2 ≤ c from mod_cast hc.le]
  have h_layers : ∫ g : USign ε, ‖(g : Matrix n n ℂ)‖ ^ (-c : ℝ) ≤
      K ^ (2 * card n ^ 2) * 2 * (ENNReal.ofReal (4 / l.formalDegree)).toReal :=
    integral_rpow_neg_le_of_measure_sublevel_le (by fun_prop) (one_le_norm ·) (by positivity)
      ENNReal.ofReal_ne_top (volume_norm_ball_le_of_formalDegree hL) (mod_cast by omega) h_factor
  calc ∫ g : USign ε, l.formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ c
      = l.formalDegree * 2 ^ c * ∫ g : USign ε, ‖(g : Matrix n n ℂ)‖ ^ (-c : ℝ) := by
        simp [div_eq_mul_inv, mul_pow, mul_assoc, integral_const_mul]
    _ ≤ l.formalDegree * 2 ^ c * (K ^ (2 * card n ^ 2) * 2 * (4 / l.formalDegree)) := by
        grw [h_layers, ENNReal.toReal_ofReal (by positivity)]
    _ = 8 * K ^ (2 * card n ^ 2) * 2 ^ c := by field

/-- For `l = 2λ` of gap `500 n³ + B` with all `|l a| ≤ L` and a natural number `c > 8 n²`, the
function `g ↦ deg_λ * (2 / ‖g‖) ^ c` is integrable on `U(diag ε)`, with integral at most
`8 (2000 (n + L + 1)⁶) ^ (2 n²) 2 ^ c`, where `deg_λ = l.formalDegree`. -/
theorem integral_tail_le [hg : l.HasLargeGap B] (hL : ∀ a : n, |l a| ≤ L) (c : ℕ)
    (hc : 8 * card n ^ 2 < c) :
    Integrable (fun g : USign ε ↦ l.formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ c) ∧
    ∫ g : USign ε, l.formalDegree * (2 / ‖(g : Matrix n n ℂ)‖) ^ c ≤
      8 * (2000 * (card n + L + 1) ^ 6) ^ (2 * card n ^ 2) * 2 ^ c :=
  ⟨integrable_formalDegree_mul_two_div_norm_pow l hc,
    integral_formalDegree_mul_two_div_norm_pow_le hL hc⟩

end New

end
