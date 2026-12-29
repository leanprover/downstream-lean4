module

import TauCeti.NumberTheory.ModularForms.DedekindEta.LogPeriod.Lattice
public import TauCeti.NumberTheory.ModularForms.DedekindEta.LimitFormula
public import Lib.CM.Sigma.Basic

/-!
# Kronecker's first limit formula

Tau Ceti's Kronecker limit formula `UpperHalfPlane.tendsto_epsteinZeta_sub` expresses the
constant term using `UpperHalfPlane.logPeriod τ = log (4 π Im τ |η(τ)|⁴)`. For a period lattice
`a (ℤ τ + ℤ)`, `New.logPeriod_eq_of_eq_mul_tau` wraps `UpperHalfPlane.logPeriod_eq_of_lattice_eq`
to identify this logarithmic period with `log (area / π) + log |g₂³ - 27 g₃²| / 6`. This is the
form used for the CM class average.

Notions from other files:
* `PeriodPair.area`: The area |Im(ω̄₁ω₂)| of the fundamental parallelogram spanned by the periods
  ω₁, ω₂ of a period pair.

## Relation to the literature

Known result: Kronecker's first limit formula. Tau Ceti takes the real limit from the right and
compares rows with integrals by the mean value theorem. See C. L. Siegel, On Advanced Analytic
Number Theory, TIFR reprint, Chapter I, §1, Theorem 1, p. 13. For a proof of this shape, see
F. Chamizo, A simple evaluation of a theta value, the Kronecker limit formula and a formula of
Ramanujan, Ramanujan J. 59 (2022),
[§3, Proposition 1, p. 949](https://doi.org/10.1007/s11139-022-00586-0).
For the area-normalized sum, take `Q(u,v) = |u − vτ|² / Im τ`. Then Chamizo's
`D = 4` and `z_Q = τ`, and reindexing by `(m,n) = (−v,u)` gives `UpperHalfPlane.epsteinZeta`.
-/

@[expose] public section

open Complex Real

namespace New

section LatticeScaling

variable {L : PeriodPair} {a : ℂ} {τ : UpperHalfPlane} {e : ℤ × ℤ ≃ L.lattice}
  (hL : ∀ p : ℤ × ℤ, (e p : ℂ) = a * (p.1 * τ + p.2))
  (h_area : L.area = ‖a‖ ^ 2 * τ.im)

include hL h_area

/-- If the lattice of `L` is `a (ℤ τ + ℤ)`, enumerated by `e`, then the logarithmic period of `τ` is
`log A - log π + log |g₂³ - 27 g₃²| / 6`, `A` being the area of `L`. -/
lemma logPeriod_eq_of_eq_mul_tau :
    UpperHalfPlane.logPeriod τ =
      Real.log L.area - Real.log π + Real.log ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ / 6 := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact (area_pos L).ne' (by simpa using h_area)
  have h_lat : L.lattice = (Units.mk0 a ha • τ.periodPair).lattice := by
    ext z
    constructor
    · intro hz
      obtain ⟨p, hp⟩ := e.surjective ⟨z, hz⟩
      have hz' : z = (e p : ℂ) := (congrArg Subtype.val hp).symm
      rw [hz', hL, PeriodPair.mem_lattice]
      exact ⟨p.1, p.2, by
        simp only [Units.val_mk0, PeriodPair.smul_ω₁, PeriodPair.smul_ω₂,
          UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂]
        ring⟩
    · intro hz
      rw [PeriodPair.mem_lattice] at hz
      obtain ⟨m, n, rfl⟩ := hz
      have h_eq : (m : ℂ) * (a * (τ : ℂ)) + (n : ℂ) * a = (e (m, n) : ℂ) := by
        rw [hL]; ring
      simpa only [Units.val_mk0, PeriodPair.smul_ω₁, PeriodPair.smul_ω₂,
        UpperHalfPlane.periodPair_ω₁, UpperHalfPlane.periodPair_ω₂, mul_one, h_eq] using
        (e (m, n)).property
  rw [UpperHalfPlane.logPeriod_eq_of_lattice_eq h_lat, PeriodPair.covolume_lattice,
    L.weierstrassCurve_Δ, show |(starRingEnd ℂ L.ω₁ * L.ω₂).im| = L.area from rfl,
    Real.log_div (area_pos L).ne' pi_ne_zero]

end LatticeScaling

end New
