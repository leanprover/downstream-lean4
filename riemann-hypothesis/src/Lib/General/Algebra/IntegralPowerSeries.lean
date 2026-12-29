module

import TauCeti.NumberTheory.Padics.Factorial
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution
import TauCeti.RingTheory.MvPolynomial.JetPairing.Rename
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.RingTheory.MvPowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Exp.Subst
public import Lib.GLn.SchurModule.Basic
public import Lib.General.Algebra.AdicCompletion

/-!
# Integral power series over ℂ_p: jets, the chain rule and the exponential

A power series over `ℂ_[p]` is called integral if it comes, through `New.seriesToCp`, from a series
with coefficients in the ring of integers of `ℂ_[p]`.

## Main definitions and results

* `New.mem_range_seriesToCp`: a series in one variable is integral iff all its coefficients have
  norm at most one.
* `New.jet_subst_linearSeries`: for a linear substitution `M`, the jet `P(∂) (F ∘ M) (0)` is the jet
  of `F` along the polynomial `New.linSubst M P` obtained from `P` by the transposed substitution.
* `New.expSubst`: the exponential `exp a` of a power series `a` in several variables without
  constant term; it turns finite sums into products (`New.expSubst_add`, `New.expSubst_sum`).
* `New.padicValNat_factorial_mem_Icc`: `n / (p - 1) - v_p(n!)` lies in `[0, K]` for `n < p ^ K`.

Notions from other files:
* `MvPolynomial.jetPairing`: the pairing `P(∂)F(0)` of a polynomial `P` with a power series `F`,
  the sum over exponents `d` of `d!` times the product of the `d`-th coefficients of `P` and `F`.
* `New.linearSeries`: the linear form `∑ c_i z_i`, as a power series in the variables `z_i`.
* `New.linSubst`: for a matrix `M` over `R`, the `R`-algebra map of polynomial rings that sends
  `X_b` to `∑_t M_(t b) X_t`.

## Relation to the literature

Known results: the chain rule and the functional equation of the exponential for formal power
series, and Legendre's formula for the valuation of a factorial.
-/

@[expose] public section

/-! ## The inclusion of integral power series -/

section PadicSeriesDefs

variable {p : ℕ} [Fact p.Prime] {σ : Type}

/-- The inclusion of power series over the integers `valRingCp p` into power series over `ℂ_[p]`, as
a ring homomorphism. -/
noncomputable abbrev New.seriesToCp : MvPowerSeries σ (valRingCp p) →+* MvPowerSeries σ ℂ_[p] :=
  MvPowerSeries.map (σ := σ) (valRingCp p).subtype

@[simp]
lemma New.seriesToCp_smul (k : valRingCp p) (f : MvPowerSeries σ (valRingCp p)) :
    seriesToCp (p := p) (σ := σ) (k • f) = (k : ℂ_[p]) • seriesToCp f :=
  rfl

end PadicSeriesDefs

/-! ## Integral series, units and linear forms -/

section IntegralSeries

open MvPowerSeries PowerSeries

namespace New

section LinearSeries

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- The linear form ∑ c_i z_i, as a power series in the variables z_i. -/
noncomputable def linearSeries (c : ι → R) : MvPowerSeries ι R :=
  ∑ i : ι, c i • MvPowerSeries.X i

/-- Scaling the coefficients of a linear form scales its power series by the same scalar. -/
lemma linearSeries_smul (a : R) (c : ι → R) :
    linearSeries (a • c) = a • linearSeries c := by
  simp [linearSeries, Finset.smul_sum, mul_smul]

end LinearSeries

/-- Summing the coefficients of finitely many linear forms sums their power series. -/
lemma linearSeries_sum {ι J R : Type*} [Fintype ι] [CommSemiring R] (s : Finset J) (c : J → ι → R) :
    linearSeries (∑ j ∈ s, c j) = ∑ j ∈ s, linearSeries (c j) := by
  simp only [linearSeries, Finset.sum_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

variable {σ : Type*} {R S : Type*} [CommRing R] [CommRing S] {p : ℕ} [Fact p.Prime]

/-- A power series `f` in one variable over `ℂ_[p]` comes from a series over the ring of integers
`valRingCp p` if and only if all its coefficients have norm at most one. -/
lemma mem_range_seriesToCp {f : ℂ_[p]⟦X⟧} :
    f ∈ seriesToCp.range ↔ ∀ n : ℕ, ‖f.coeff n‖ ≤ 1 := by
  constructor
  · rintro ⟨g, rfl⟩ n
    exact (g.coeff (Finsupp.single () n)).property
  · intro hf
    have h_mem (d : Unit →₀ ℕ) : f d ∈ valRingCp p := by
      rw [d.unique_single]
      exact hf (d ())
    exact ⟨fun d ↦ ⟨f d, h_mem d⟩, rfl⟩

/-- The constant coefficient of the linear power series `linearSeries c = ∑ i, c i • X i` is `0`. -/
@[simp]
lemma constantCoeff_linearSeries [Fintype σ] (c : σ → R) :
    MvPowerSeries.constantCoeff (linearSeries c) = 0 := by
  simp [linearSeries]

/-- The linear form `linearSeries c = ∑ x, c x • X x` has constant term zero, so it can be
substituted into a power series. -/
lemma hasSubst_linearSeries {R : Type*} {X : Type*} [CommRing R] [Fintype X] (c : X → R) :
    PowerSeries.HasSubst (linearSeries c) :=
  .of_constantCoeff_zero (constantCoeff_linearSeries c)

/-- Mapping a substitution into a linear form agrees with first mapping the power series and
then renaming its substitution into the corresponding linear form. -/
lemma map_subst_linearSeries_eq_rename {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : PowerSeries R) (f : R →+* S) {e : ι → κ} {c : κ → R} {d : ι → S}
    (h : (linearSeries c).map f = rename e (linearSeries d)) :
    (g.subst (linearSeries c)).map f = rename e ((g.map f).subst (linearSeries d)) := by
  rw [PowerSeries.map_subst (hasSubst_linearSeries _), h]
  simp only [rename_eq_subst, PowerSeries.subst]
  rw [subst_comp_subst_apply (hasSubst_linearSeries _).const (.X_comp _)]

end New

end IntegralSeries

/-! ## Rescaling after substitution -/

open PowerSeries in
/-- Substituting `a X` in `f(T)` gives `f(T(a X))`, if `T(0) = 0`. -/
lemma New.rescale_subst {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {a : S} {T : S⟦X⟧} (hT₀ : T.constantCoeff = 0) {f : R⟦X⟧} :
    rescale a (f.subst T) = f.subst (rescale a T) := by
  have hT : PowerSeries.HasSubst T := .of_constantCoeff_zero' hT₀
  simpa only [PowerSeries.rescale_eq] using
    MvPowerSeries.rescale_powerSeriesSubst f (fun _ : Unit ↦ a) hT

/-! ## The chain rule and jets of linear substitutions -/

section JetChainRule

open MvPolynomial (jetPairing)

open MvPowerSeries

/-- Jets of a linear substitution. Let `M` be a matrix and substitute the linear forms
`(M z)_i = ∑_k M_(i k) z_k` into the series `F`. The jet `P(∂) F(M z) (0)` equals the jet of `F`
along `linSubst M P`, the polynomial `P(Mᵀ x)`. -/
lemma New.jet_subst_linearSeries {ι κ R : Type} [CommRing R] [Fintype ι] [Fintype κ]
    (M : Matrix ι κ R) (P : MvPolynomial κ R) :
    ∀ F : MvPowerSeries ι R,
      jetPairing P (subst (fun i : ι ↦ linearSeries (M i)) F) = jetPairing (linSubst M P) F := by
  have h_row : (fun i : ι ↦ (M.toMvPolynomial i : MvPowerSeries κ R)) =
      fun i ↦ linearSeries (M i) := funext fun i ↦ by
    rw [Matrix.toMvPolynomial_eq_sum_smul_X, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      map_sum]
    simp [linearSeries]
  have h_lin : MvPolynomial.aeval M.transpose.toMvPolynomial = linSubst M :=
    congrArg MvPolynomial.aeval (funext fun s ↦ M.transpose.toMvPolynomial_eq_sum_smul_X s)
  intro F
  simpa only [h_row, h_lin] using MvPolynomial.jetPairing_subst_toMvPolynomial P M F

end JetChainRule

/-! ## The exponential of a series and p-adic norms of factorials -/

section PadicExp

open PowerSeries Nat List

namespace New

variable {p : ℕ} [hp : Fact p.Prime] {σ : Type*}

/-- The series `exp a`, obtained by substituting `a` into the exponential series over a
`ℚ`-algebra `R`. It is meaningful when `a` has no constant term. -/
noncomputable abbrev expSubst {R : Type*} [CommRing R] [Algebra ℚ R] (a : MvPowerSeries σ R) :
    MvPowerSeries σ R :=
  (exp R).subst a

/-- The functional equation `exp (a + b) = exp a * exp b` for series `a`, `b` without constant
term over a characteristic-zero field. -/
lemma expSubst_add {R : Type*} [Field R] [CharZero R] (a : MvPowerSeries σ R)
    {b : MvPowerSeries σ R} (ha : a.constantCoeff = 0) (hb : b.constantCoeff = 0) :
    expSubst (a + b) = expSubst a * expSubst b :=
  subst_exp_add (.of_constantCoeff_zero ha) (.of_constantCoeff_zero hb)

/-- The exponential of a finite sum of series without constant term is the product of their
exponentials. -/
lemma expSubst_sum {R I : Type*} [Field R] [CharZero R] {t : Finset I}
    {a : I → MvPowerSeries σ R} (h_const : ∀ i : I, (a i).constantCoeff = 0) :
    expSubst (t.sum a) = ∏ i ∈ t, expSubst (a i) :=
  TauCeti.subst_exp_sum fun i _ ↦ .of_constantCoeff_zero (h_const i)

/-- The norm of a nonzero natural number `n` in `ℂ_[p]` is `p ^ (-v_p(n))`. -/
lemma norm_natCast_eq_inv_pow_padicValNat {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℂ_[p])‖ = (p : ℝ)⁻¹ ^ padicValNat p n := by
  simpa [Padic.norm_eq_zpow_neg_valuation, hn, Nat.padicValNat_def] using
    PadicComplex.norm_extends' p n

/-- The `p`-adic norm of a finite product of nonzero natural numbers. -/
lemma norm_prod_natCast_eq_rpow_neg_sum {X : Type*} [Fintype X] {n : X → ℕ}
    (hn : ∀ x, n x ≠ 0) :
    ‖∏ x, (n x : ℂ_[p])‖ = (p : ℝ) ^ (-∑ x, (padicValNat p (n x) : ℝ)) := by
  simp [norm_natCast_eq_inv_pow_padicValNat, hn, Real.rpow_neg p.cast_nonneg,
    ← Nat.cast_sum, Finset.prod_pow_eq_pow_sum]

/-- For `p` prime and `n < p ^ K` one has `n / (p - 1) - K ≤ v_p(n!) ≤ n / (p - 1)`, a consequence
of Legendre's formula. -/
lemma padicValNat_factorial_mem_Icc {n K : ℕ} (hn : n < p ^ K) :
    (padicValNat p n ! : ℝ) ∈ Set.Icc ((n : ℝ) / (p - 1) - K) (n / (p - 1)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Nat.padicValNat_def]
  rw [Set.mem_Icc, Nat.padicValNat_def]
  refine ⟨?_, TauCeti.multiplicity_factorial_le_div p n⟩
  have hlog : Nat.log p n + 1 ≤ K := Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hn0 hn)
  exact (sub_le_sub_left (by exact_mod_cast hlog) _).trans
    (TauCeti.div_sub_log_le_multiplicity_factorial p n)

/-- Substituting `a` into the rescaled series `f(c X)` is substituting `c • a` into `f`. -/
lemma subst_rescale_eq_subst_smul {R : Type*} [CommRing R] {c : R} (a : MvPowerSeries σ R)
    (ha : HasSubst a) (f : R⟦X⟧) :
    (rescale c f).subst a = f.subst (c • a) := by
  rw [rescale_eq_subst, subst_comp_subst_apply (.smul_X' c) ha, subst_smul ha, subst_X ha]

end New

end PadicExp

/-! ## Renaming the variables of a jet -/

section JetRename

open MvPolynomial

/-- The jet pairing `P(∂)F(0)` of a polynomial `P` with a power series `F` is unchanged when both
are renamed along an injective map `e` of variables; `Q` is the renamed polynomial. -/
lemma New.jet_rename {σ τ R : Type*} (e : σ ↪ τ) [CommSemiring R] {P : MvPolynomial σ R}
    {Q : MvPolynomial τ R} (h : rename e P = Q) (F : MvPowerSeries σ R) :
    jetPairing Q (F.rename e) = jetPairing P F :=
  h ▸ P.jetPairing_rename_rename e F

end JetRename
