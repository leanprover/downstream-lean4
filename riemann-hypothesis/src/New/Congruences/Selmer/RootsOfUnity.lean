module

public import Lib.General.NumberTheory.GaussValuation
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.AlgebraicClosure.PolynomialApproximation
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Roots of unity ζ with polynomials hardly more divisible at ζ - 1 than at given points

For ρ > 0, ε > 0, finitely many integral polynomials P_i in at most s₀ variables and points
x_i whose coordinates have valuation at least ρ, with a bound on ∑ v(P_i(x_i)), we find roots
of unity ζ_j of ℓ-power order with v(ζ_j - 1) ≤ ρ such that v(P_i((ζ_j - 1)_j)) exceeds
v(P_i(x_i)) by at most ε. The orders of the ζ_j are bounded before the polynomials are given.

* New.Selmer.exists_rootsOfUnity_ellVal_eval_le_add: simultaneous specialization to ℓ-power
  roots of unity, deduced from TauCeti.exists_rootsOfUnity_ofNorm_eval_le_add.

Notions from other files:
* New.ThePrime ℓ: the class saying that ℓ is prime and is the prime in scope.
* New.ellVal: the valuation v(x) = max (-log_ℓ |x|) 0 on ℚ̄_ℓ, with v ℓ = 1 and v 0 = ∞;
  New.intQpBar ℓ is the ring ℤ̄_ℓ of integral elements.

## Relation to the literature

Finitely many integral polynomials of any degree that are little divisible at given points of
positive valuation remain so at a single tuple of ζ - 1, with ζ roots of unity of ℓ-power
order. A degree-free bound at some ℓ-power root of unity for one element is known in the
literature. Related work: Kriz–Nordentoft, Horizontal p-adic L-functions, 2023; Serban, An
infinitesimal p-adic multiplicative Manin–Mumford conjecture, 2018; Kurihara, The structure of
Selmer groups of elliptic curves and modular symbols, 2014.
-/

@[expose] public section

noncomputable section

namespace New.Selmer

open scoped NNReal ENNReal NNRat

variable {ℓ : ℕ} [ThePrime ℓ]

/-- The additive valuation on `PadicAlgCl ℓ` induced by the norm with base `ℓ`. -/
private abbrev normAddVal (ℓ : ℕ) [ThePrime ℓ] : AddValuation (PadicAlgCl ℓ) (WithTop ℝ) :=
  AddValuation.ofNorm (R := PadicAlgCl ℓ) (ℓ : ℝ) TauCeti.one_lt_natCast_p

/-- `intQpBar ℓ` agrees with the valuation subring of `normAddVal ℓ`. -/
private def intQpBarEquivValuationSubring (ℓ : ℕ) [ThePrime ℓ] :
    intQpBar ℓ ≃+* (normAddVal ℓ).toValuation.valuationSubring :=
  RingEquiv.subringCongr (s := (intQpBar ℓ).toSubring)
    (t := (normAddVal ℓ).toValuation.valuationSubring.toSubring) (Subring.ext fun z ↦ by
      change ‖z‖ ≤ 1 ↔ z ∈ (normAddVal ℓ).toValuation.valuationSubring
      rw [(normAddVal ℓ).mem_toValuation_valuationSubring_iff, ← WithTop.coe_zero,
        AddValuation.coe_le_ofNorm_iff TauCeti.one_lt_natCast_p, neg_zero, Real.rpow_zero])

/-- The order-preserving additive map `ℝ≥0∞ →+ WithTop ℝ` sending `⊤` to `⊤` and finite values to
their real coercions. -/
private abbrev ennrealToWithTop : ℝ≥0∞ →+ WithTop ℝ :=
  NNReal.toRealHom.toAddMonoidHom.withTopMap

/-- `ennrealToWithTop` preserves and reflects the order: `ennrealToWithTop a ≤ ennrealToWithTop b`
if and only if `a ≤ b`. -/
private lemma ennrealToWithTop_le_iff {a b : ℝ≥0∞} :
    ennrealToWithTop a ≤ ennrealToWithTop b ↔ a ≤ b :=
  WithTop.map_le_map_iff _ NNReal.coe_le_coe

/-- On elements of `PadicAlgCl ℓ` with `‖z‖ ≤ 1`, `normAddVal ℓ z` agrees with
`ennrealToWithTop (ellVal z)`. -/
private lemma normAddVal_eq_ennrealToWithTop_ellVal {z : PadicAlgCl ℓ} (hz : ‖z‖ ≤ 1) :
    normAddVal ℓ z = ennrealToWithTop (ellVal z) := by
  by_cases h0 : ‖z‖ = 0
  · rw [(AddValuation.ofNorm_eq_top_iff TauCeti.one_lt_natCast_p).2 h0, ellVal, ite_eq_left h0]
    rfl
  · have hnn : 0 ≤ -Real.logb ℓ ‖z‖ :=
      neg_nonneg.2 (Real.logb_nonpos TauCeti.one_lt_natCast_p (norm_nonneg z) hz)
    rw [AddValuation.ofNorm_of_norm_ne_zero TauCeti.one_lt_natCast_p h0, ellVal, ite_eq_right h0,
      ENNReal.ofReal]
    exact congrArg WithTop.some (Real.coe_toNNReal _ hnn).symm

/-- Let a natural number s₀, a rational ρ > 0, β ≥ 0 and ε > 0 be given. There is an h₀
with the following property. Let P i be finitely many polynomials over ℤ̄_ℓ = intQpBar ℓ in one
set of at most s₀ variables, and x i points whose coordinates have valuation at least ρ, with
∑ i, v(P i (x i)) ≤ β. Then there are roots of unity ζ j of orders dividing ℓ ^ h₀ with
v(ζ j - 1) ≤ ρ for all j and v(P i ((ζ j - 1)_j)) ≤ v(P i (x i)) + ε for all i. -/
theorem exists_rootsOfUnity_ellVal_eval_le_add (s₀ : ℕ) {ρ : ℚ≥0} (hρ : 0 < ρ) (β : ℝ≥0) {ε : ℝ≥0}
    (hε : 0 < ε) :
    ∃ h₀ : ℕ, ∀ (σ ι : Type) [Fintype σ] [Fintype ι] (P : ι → MvPolynomial σ (intQpBar ℓ))
      (x : ι → σ → intQpBar ℓ),
      Fintype.card σ ≤ s₀ →
      (∀ (i : ι) (j : σ), (ρ : ℝ≥0) ≤ ellVal (x i j).val) →
      ∑ i : ι, ellVal (MvPolynomial.eval (x i) (P i)).val ≤ β →
      ∃ ζ : σ → intQpBar ℓ,
        (∀ j : σ, ζ j ^ ℓ ^ h₀ = 1) ∧
        (∀ j : σ, ellVal (ζ j - 1).val ≤ (ρ : ℝ≥0)) ∧
        ∀ i : ι, ellVal (MvPolynomial.eval (fun j : σ ↦ ζ j - 1) (P i)).val ≤
          ellVal (MvPolynomial.eval (x i) (P i)).val + ε := by
  let e : intQpBar ℓ ≃+* (normAddVal ℓ).toValuation.valuationSubring :=
    intQpBarEquivValuationSubring ℓ
  have htoW_coe (r : ℝ≥0) : ennrealToWithTop (r : ℝ≥0∞) = (r : ℝ) := rfl
  have htoW_rat : ennrealToWithTop ((ρ : ℝ≥0) : ℝ≥0∞) = (ρ : ℝ) := by
    rw [htoW_coe]; norm_cast
  obtain ⟨h₀, hmain⟩ := TauCeti.exists_rootsOfUnity_ofNorm_eval_le_add (p := ℓ) s₀ hρ β hε
  refine ⟨h₀, fun σ ι _ _ P x hσ hx hP ↦ ?_⟩
  have heval (i : ι) (y : σ → intQpBar ℓ) :
      (MvPolynomial.eval (fun j ↦ e (y j)) (MvPolynomial.map e.toRingHom (P i)) : PadicAlgCl ℓ) =
        (MvPolynomial.eval y (P i) : PadicAlgCl ℓ) := by
    exact congrArg Subtype.val (MvPolynomial.map_eval e.toRingHom y (P i)).symm
  obtain ⟨ζ', hpow', hval', heach'⟩ := hmain σ ι
    (fun i ↦ MvPolynomial.map e.toRingHom (P i)) (fun i j ↦ e (x i j)) hσ
    (fun i j ↦ by
      change ((ρ : ℝ) : WithTop ℝ) ≤ normAddVal ℓ (x i j).val
      rw [normAddVal_eq_ennrealToWithTop_ellVal (x i j).prop, ← htoW_rat]
      exact ennrealToWithTop_le_iff.2 (hx i j))
    (by
      calc ∑ i, normAddVal ℓ (MvPolynomial.eval (fun j ↦ e (x i j))
              (MvPolynomial.map e.toRingHom (P i)) : PadicAlgCl ℓ)
          = ∑ i, ennrealToWithTop (ellVal (MvPolynomial.eval (x i) (P i)).val) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [heval, normAddVal_eq_ennrealToWithTop_ellVal (MvPolynomial.eval (x i) (P i)).prop]
        _ = ennrealToWithTop (∑ i, ellVal (MvPolynomial.eval (x i) (P i)).val) :=
            (map_sum ennrealToWithTop _ _).symm
        _ ≤ ennrealToWithTop (β : ℝ≥0∞) := ennrealToWithTop_le_iff.2 hP
        _ = (β : ℝ) := htoW_coe β)
  refine ⟨fun j ↦ e.symm (ζ' j), fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · exact e.injective (by simp [hpow' j])
  · have hval : normAddVal ℓ (e.symm (ζ' j) - 1).val ≤ (ρ : ℝ) := hval' j
    rw [normAddVal_eq_ennrealToWithTop_ellVal (e.symm (ζ' j) - 1).prop, ← htoW_rat] at hval
    exact ennrealToWithTop_le_iff.1 hval
  · have hstep := heach' i
    have h1 : (fun j ↦ ζ' j - 1) = fun j ↦ e (e.symm (ζ' j) - 1) := by
      ext j; simp
    rw [h1, heval, heval,
      normAddVal_eq_ennrealToWithTop_ellVal (MvPolynomial.eval (fun j ↦ e.symm (ζ' j) - 1)
        (P i)).prop,
      normAddVal_eq_ennrealToWithTop_ellVal (MvPolynomial.eval (x i) (P i)).prop,
      ← htoW_coe ε, ← map_add ennrealToWithTop] at hstep
    exact ennrealToWithTop_le_iff.1 hstep

end New.Selmer

end
