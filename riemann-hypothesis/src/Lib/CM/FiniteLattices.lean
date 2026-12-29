module

import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Theta.Bound
public import Lib.CM.Sigma.Basic
import Lib.General.NumberTheory.SUnitsAndClassNumber

/-!
# Uniform bound for theta functions of CM lattices

* `New.CMLattice.exists_norm_twistedTranslate_theta_le`: for a prime `d ≡ 7 mod 8`, the values
  `(T_u θ)(0)` are bounded uniformly in the CM lattice `C` and in `u : ℂ`.

This identifies the local sigma function `PeriodPair.σ` and theta function `New.CMLattice.θ` with
Tau Ceti's `PeriodPair.reducedSigma` and `PeriodPair.translatedTheta`, and delegates the uniform
bound to `PeriodPair.exists_norm_twistedTranslate_translatedTheta_le`.

Notions from other files:
* `C : CMLattice d`: a lattice `C.Λ` in `ℂ` stable under `𝓞_K`, with a point `C.t` of order two
  modulo `C.Λ` such that neither `ω t` nor `ω̄ t` lies in `C.Λ` (`ω = quadGen d = (1 + √-d) / 2`),
  scaled so that `℘''(C.t) = 2`.
* `C.twistedTranslate 1 u f`: the function `(T_u f)(z) = exp(-π (z ū + |u|² / 2) / C.area)
  f(z + u)`.
* `C.θ`: the translate `T_t σ` of the sigma function, normalised to `1` at `0`.

## Relation to the literature

Known result: lattices with complex multiplication by `𝓞_K` up to homothety correspond to the ideal
classes. Source: Silverman, Advanced topics in the arithmetic of elliptic curves, Chapter II.
-/

@[expose] public section

open PeriodPair

namespace New

namespace CMLattice

variable {d : ℕ}

/-- The Hermitian form of Tau Ceti's `ZLattice.sigmaSignData` agrees with `L.hermitianForm`. -/
private lemma form_sigmaSignData_eq_hermitianForm (L : PeriodPair) (u z : ℂ) :
    (ZLattice.sigmaSignData L.lattice).form u z = L.hermitianForm u z := by
  rw [ZLattice.form_sigmaSignData_apply, L.covolume_lattice, hermitianForm_apply, mul_comm z]
  rfl

/-- The local sigma function `L.σ` agrees with Tau Ceti's `L.reducedSigma`. -/
private lemma sigma_eq_reducedSigma (L : PeriodPair) : L.σ = L.reducedSigma := by
  refine L.eq_reducedSigma_of_mem_thetaSpace_sigmaSignData ?_ deriv_sigma_zero
  refine (TauCeti.AppellHumbertData.mem_thetaSpace_iff _).mpr ⟨differentiable_sigma, fun l z ↦ ?_⟩
  rw [sigma_add_of_mem_lattice l.property, ZLattice.factor_sigmaSignData, ZLattice.coe_sigmaSign,
    L.covolume_lattice, hermitianForm_apply, hermitianForm_apply, Complex.mul_conj']
  congr 3
  unfold PeriodPair.area
  ring

/-- Degree-one twisted translation for `C` agrees with Tau Ceti's `sigmaSignData.twistedTranslate`.
-/
private lemma twistedTranslate_eq_sigmaSignData_twistedTranslate (C : CMLattice d) (u : ℂ)
    (f : ℂ → ℂ) (z : ℂ) :
    C.twistedTranslate 1 u f z = (ZLattice.sigmaSignData C.lattice).twistedTranslate u f z := by
  simp only [CMLattice.twistedTranslate, one_smul, RealComplexForm.thetaShift_apply,
    TauCeti.AppellHumbertData.twistedTranslate_apply, form_sigmaSignData_eq_hermitianForm,
    neg_add, add_comm]

/-- The theta function `C.θ` agrees with Tau Ceti's `C.periodPair.translatedTheta C.t`. -/
private lemma theta_eq_translatedTheta (C : CMLattice d) :
    C.θ = C.periodPair.translatedTheta C.t := by
  ext z
  rw [CMLattice.θ, twistedTranslate_eq_sigmaSignData_twistedTranslate,
    twistedTranslate_eq_sigmaSignData_twistedTranslate, sigma_eq_reducedSigma,
    PeriodPair.translatedTheta_def]
  simp only [TauCeti.AppellHumbertData.twistedTranslate_apply, map_zero, zero_add, neg_add,
    Complex.exp_add]
  rw [mul_assoc, mul_div_assoc, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

variable (d) [PrimeSevenModEight d] in
/-- For a prime `d ≡ 7 mod 8`, the values `(T_u θ)(0) = exp(-π |u|² / (2 A)) θ(u)` are bounded
uniformly in the CM lattice `C` and in `u : ℂ`. Here `θ = C.θ` is the theta function of `C`,
`A = C.area`, and `T_u = C.twistedTranslate 1 u` is the twisted translation of degree one. -/
lemma exists_norm_twistedTranslate_theta_le :
    ∃ M : ℝ, ∀ (C : CMLattice d) (u : ℂ), ‖C.twistedTranslate 1 u C.θ 0‖ ≤ M := by
  have hω : TauCeti.cmOmega d = quadGen d := by rw [TauCeti.cmOmega_def, quadGen, mul_comm]
  obtain ⟨M, hM⟩ := PeriodPair.exists_norm_twistedTranslate_translatedTheta_le
    (Fact.out : d.Prime).squarefree two_ne_zero
  refine ⟨M, fun C u ↦ ?_⟩
  rw [twistedTranslate_eq_sigmaSignData_twistedTranslate, theta_eq_translatedTheta]
  exact hM C.periodPair C.t
    (fun _ hl ↦ hω ▸ C.mul_mem_of_quadInt quadGen_mem_quadInt hl)
    (by simpa [two_mul] using C.two_t_mem) u

end CMLattice

end New
