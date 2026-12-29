module

import Mathlib.Data.Rat.Cast.OfScientific
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.Spreading
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.GainFactor
import TauCeti.NumberTheory.Padics.Complex.Basic
public import New.Reduction.IntegralTargetForms
public import New.Spanning.SecondMoment.SpanningTheorem
public import New.Reduction.PrimeSums
public import New.UpperBound.Divisibility.MarkedPrimes
public import New.UpperBound.Size.Estimates
import New.UpperBound.Divisibility.LocalDivisibility
public import New.UpperBound.Seesaw.SeesawIdentity -- shake: keep (needed public by an exposed definition)
import New.UpperBound.Size.ArchimedeanSize
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Spanning.Basic

/-!
# Theorem A (short forms) and Theorem B (enough forms)

The source is the space `ramifiedSourceForms` of ramified source forms. It lies in the space
`SourceForm` of all source forms, whose dimension is written `D_X`. The target is the space
`targetForms`, whose dimension `D.targetDim` is written `d_T`. We define the translates `s 𝔭` of the
map `𝔭` from the source to the target and prove Theorems A and B: the source is spanned by integral
forms `φ` whose images `s 𝔭 φ` have short lifts `Θ₁ s 𝔭 φ`, these images have small index, and the
images of few translates span almost all of the target.

For A, `New.UpperBound.Seesaw.SeesawIdentity` identifies the lift of a Poincaré image with the
composite lift on the source; `New.UpperBound.Divisibility.LocalDivisibility` and
`New.UpperBound.Size.ArchimedeanSize` supply its finite and infinite place bounds. The rational
factor `invGainFactor` trades divisibility for archimedean size. For B, the near-isometry and
second moment in `New.Spanning.SecondMoment.SpanningTheorem` give the translates; here we pass
from all source forms to ramified source forms.

Notions from other files:
* `D.poincare` is the Poincaré map `𝒫` from source forms to the forms on `Y₀`, without the factor
  `poincareScale`, which the number `c_ss` (`D.seesawConst`, entering as its inverse in
  `D.scaledInclusion`) absorbs. `D.chosenGL` is the finite group `Ḡ` acting on the forms on `Y₀`,
  with the central projection `e₀` to the good part.
* `D.Θ ϑ` is the chain of lifts `Θ_ϑ` of target forms for the twist `ϑ`.
* `D.targetLattice` records which target forms are integral at each `ι`, and its `IndexLe y δ` says
  that at every `ι ∣ l` the family `y` becomes integral with loss `δ_l`, where `∑ δ_l log l ≤ δ`.
* `D.gain l` is the divisibility asked of the chain at `l`; `D.errorUnit` is `f a log³ b`, with
  `D.logB` standing for `log b`.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Submodule Module Real Finset LevelPlaces.LevelForm Parameters

variable {P : Parameters} (D : Data P)

/-! ### The map from source forms to target forms -/

/-- The integer `g_l = ⌊gain_l - err_l⌋`. For a prime `l` it vanishes unless `l` is non-split and
below `x₁` or `l = N`. -/
def gainExponent (l : ℕ) : ℤ := ⌊D.gain l - D.allowedLoss l⌋

/-- The small non-split primes below `x₁`, indexed as primes for the normalization product. -/
abbrev smallGainPrimes : Finset Nat.Primes := D.smallNonsplitPrimes.subtype Nat.Prime

/-- The positive rational number `c_B = ∏ l ^ (-g_l)`, over the small non-split primes and the
level prime `N`, with `g_l = ⌊gain_l - err_l⌋`. -/
def invGainFactor : ℚ :=
  (insert (⟨D.N, D.N_prime⟩ : Nat.Primes) D.smallGainPrimes).inverseGainFactor (fun p ↦ D.gain p)
    (fun p ↦ D.allowedLoss p)

/-- The inverse gain factor `D.invGainFactor` is strictly positive. -/
lemma invGainFactor_pos : 0 < D.invGainFactor := inverseGainFactor_pos ..

/-- The level prime `D.N` packaged as an element of `Nat.Primes`. -/
private abbrev levelPrimeNat : Nat.Primes := ⟨D.N, D.N_prime⟩

/-- The primes entering `D.invGainFactor`: `D.N` together with `D.smallGainPrimes`. -/
private abbrev gainPrimes : Finset Nat.Primes := insert D.levelPrimeNat D.smallGainPrimes

/-- The number `c_B = D.invGainFactor` satisfies `log c_B ≤ -∑ gain_l log l + errorUnit + b`, the
sum taken over the non-split primes `l` below the cut-off `x₁ = D.x₁`. -/
lemma log_invGainFactor_le :
    log D.invGainFactor ≤ -∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.errorUnit + D.b := by
  have h_small (p : Nat.Primes) (hp : p ∈ D.smallGainPrimes) : (p.val : ℝ) ≤ D.x₁ :=
    ((mem_smallNonsplitPrimes_iff_isSmallNonsplit.mp (mem_subtype.mp hp)).1).le
  -- The level `N` is at least `x₁`, so it has no gain.
  have h_level : 0 ≤ D.gain D.levelPrimeNat.val := (D.gain_eq_zero (.inr D.le_of_hasLogBound)).ge
  let e : Nat.Primes ↪ ℕ := ⟨(↑), Nat.Primes.coe_nat_injective⟩
  have h_budget : ∑ p ∈ D.gainPrimes, D.allowedLoss p.val * log p.val ≤ D.errorUnit :=
    (sum_map D.gainPrimes e (fun l ↦ D.allowedLoss l * log l)).symm.trans_le
      (D.sum_allowedLoss_mul_log_le _)
  have h_log := log_inverseGainFactor_insert_le D.smallGainPrimes D.levelPrimeNat
    (fun p ↦ D.gain p.val) (fun p ↦ D.allowedLoss p.val) h_small h_level h_budget
  -- Rounding costs at most one log per prime, including the level.
  have h_cost : Chebyshev.theta D.x₁ + log D.N ≤ D.b := by
    grw [Chebyshev.theta_le_log4_mul_x (by positivity), log_le_self (by norm_num : 0 ≤ (4 : ℝ))]
    exact D.le_of_hasLogBound
  have h_sum : ∑ p ∈ D.smallGainPrimes, D.gain p.val * log p.val =
      ∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l :=
    sum_subtype_of_mem (fun l ↦ D.gain l * log l) fun _ hp ↦ (mem_filter.mp hp).2.1
  change log D.invGainFactor ≤ _ at h_log
  rw [h_sum] at h_log
  linarith only [h_log, h_cost]

/-- For a prime `l`, the absolute value in `ℂ_l` of `c_B = D.invGainFactor` is that of
`l ^ (-g_l)`. -/
lemma norm_invGainFactor (l : ℕ) [hl : Fact l.Prime] :
    ‖(D.invGainFactor : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ (-D.gainExponent l) := by
  let p : Nat.Primes := ⟨l, hl.out⟩
  have h_norm := p.padicNorm_inverseGainFactor D.gainPrimes (fun p ↦ D.gain p.val)
    (fun p ↦ D.allowedLoss p.val)
  change padicNorm l D.invGainFactor =
    if p ∈ D.gainPrimes then (l : ℚ) ^ D.gainExponent l else 1 at h_norm
  rw [← map_ratCast (algebraMap ℚ_[l] ℂ_[l]), norm_algebraMap', Padic.eq_padicNorm, h_norm,
    norm_p_eq_inv, inv_zpow, zpow_neg, inv_inv]
  by_cases hS : p ∈ D.gainPrimes
  · simp [hS]
  · -- Outside this support, both the gain and the allowed loss vanish.
    obtain ⟨hN, hsmall⟩ := not_or.mp (mt mem_insert.mpr hS)
    obtain ⟨hg, hloss⟩ := D.gain_allowedLoss_eq_zero (p := l)
      (fun hm ↦ hsmall (mem_subtype.mpr hm)) (fun heq ↦ hN (Nat.Primes.coe_nat_injective heq))
    simp [hS, gainExponent, hg, hloss]

/-- A non-zero constant `c_ss` for which the seesaw identity `New.Data.seesaw_identity` holds with
the linear form `D.besselForm` and the archimedean point `D.besselPoint`. -/
def seesawConst : ℂˣ := (D.seesaw_identity D.besselForm D.besselPoint).choose

/-- The inclusion of the ramified source forms, times the number `c_ss⁻¹` of the seesaw
identity. -/
def scaledInclusion : D.ramifiedSourceForms →ₗ[ℂ] D.SourceForm :=
  (D.seesawConst⁻¹ : ℂˣ).val • D.ramifiedSourceForms.subtype

/-- The map `φ ↦ y = #Ḡ · e₀ s z`, with `z = c_ss⁻¹ 𝒫 φ`, from the source to the target. Here
`𝒫` is the Poincaré map, `Ḡ` the finite group `D.chosenGL` and `e₀` the projection to the good
part. -/
abbrev projectedPoincare (s : D.chosenGL) : D.ramifiedSourceForms →ₗ[ℂ] D.targetForms :=
  D.goodPoincare s ∘ₗ D.scaledInclusion

/-- The map `φ ↦ c_B y`, with `y = #Ḡ · e₀ s c_ss⁻¹ 𝒫 φ`. It is the translate `s 𝔭` of
`𝔭 = c_B c_ss⁻¹ #Ḡ · e₀ 𝒫`. -/
def normalizedPoincare (s : D.chosenGL) : D.ramifiedSourceForms →ₗ[ℂ] D.targetForms :=
  (D.invGainFactor : ℂ) • D.projectedPoincare s

/-- The ramified source forms that are integral at every `ι`, where `ι` runs over the pairs of a
prime `l` and an `l`-adic place of `ℂ` (`TauCeti.PrimePadicIso`). -/
def integralRamified : Set D.ramifiedSourceForms :=
  {φ : D.ramifiedSourceForms |
    ∀ ι : PrimePadicIso, letI := ι.place; (φ : D.SourceForm) ∈ D.integralSourceForms}

/-- The seesaw identity for `z = c_ss⁻¹ 𝒫 φ = D.poincare (D.scaledInclusion φ)`. Each twist `ϑ` has
a chain datum `Ψ` (the data of the upper chain of lifts `B_ϑ = compositeLift ϑ Ψ`) with
`ι_ϑ z = B_ϑ φ` for all ramified `φ`. Here `ι_ϑ = D.lowerChain ϑ.toTameChar` is the lower chain of
lifts, from forms on `Y₀` to forms on `Y_m`, taken for the tame character `ϑ.toTameChar` underlying
the twist. -/
lemma exists_lowerChain_poincare_eq (ϑ : D.Twist) :
    ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧ ∀ φ : D.ramifiedSourceForms,
      D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ)) =
        compositeLift ϑ.toTameChar Ψ φ := by
  obtain ⟨Ψ, hΨ, h_eq⟩ : ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ Ψ ∧ ∀ φ : D.ramifiedSourceForms,
      D.lowerChain ϑ.toTameChar (D.poincare φ) =
        (D.seesawConst : ℂ) • compositeLift ϑ.toTameChar Ψ φ :=
    (D.seesaw_identity D.besselForm D.besselPoint).choose_spec ϑ
  exact ⟨Ψ, hΨ, fun φ ↦ by simp [scaledInclusion, h_eq]⟩

/-- The map `D.normalizedPoincare s` is `c_B = D.invGainFactor` times `D.projectedPoincare s`, the
map `#Ḡ · e₀ s c_ss⁻¹ 𝒫` from ramified source forms to target forms. The positive rational factor
`c_B` multiplies the squared norm `‖Θ₁ ·‖_σ²` by `exp (2 log c_B)`, for every automorphism `σ` of
`ℂ`. -/
lemma normSqAt_normalizedPoincare (s : D.chosenGL) (φ : D.ramifiedSourceForms) (σ : ℂ ≃+* ℂ) :
    (D.Θ 1 (D.normalizedPoincare s φ)).normSqAt σ =
      exp (2 * log D.invGainFactor) * (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ := by
  have h_norm : ‖σ D.invGainFactor‖ ^ 2 = exp (2 * log D.invGainFactor) := by
    rw [two_mul, exp_add, exp_log (mod_cast D.invGainFactor_pos), ← sq]
    simp
  rw [normalizedPoincare, LinearMap.smul_apply, map_smul, normSqAt_smul, h_norm]

/-! ### Theorem A -/

/-- **Theorem A (a).** The source is spanned by the forms `φ` that are integral at every prime `l`
and `l`-adic place of `ℂ` and satisfy `‖Θ₁ s 𝔭 φ‖_σ² ≤ exp (main - m rem + f a log⁴ b)` for all `s`
in the finite group `D.chosenGL` and all automorphisms `σ` of `ℂ`. Here
`s 𝔭 = D.normalizedPoincare s` maps the source to the target, `Θ₁ = D.Θ 1` is the chain of `m = D.m`
lifts for the trivial twist, and `‖·‖_σ²` is the squared norm of the conjugate form. In the bound:
* `main = D.mainAmount` is `m k ∑_τ (s_∞(κ(τ)) - s_fin(κ(τ), τ))`, summed over all infinite places
  `τ`, where `k = D.k` is the rank of the source, `κ` the weight, `s_∞ = D.jetSize` the size of a
  derivative of given order and `s_fin = D.primeSum` the prime sum for its divisibility;
* `rem = D.totalRemainder` is `∑ (s_fin(a, τ) - s_main)`, summed over the `a`-places `τ`, with the
  main part `s_main = D.mainPrimeSum`;
* `f = D.f` is the number of infinite places, `a = D.a` is the long order `x b`, and
  `log b = D.logB` is the logarithm of the weight `b`. -/
theorem span_short_integralRamified_eq_top :
    span ℂ {φ ∈ D.integralRamified | ∀ (s : D.chosenGL) (σ : ℂ ≃+* ℂ),
      (D.Θ 1 (D.normalizedPoincare s φ)).normSqAt σ ≤
        exp (D.mainAmount - D.m * D.totalRemainder + D.f * D.a * D.logB ^ 4)} = ⊤ := by
  -- The short forms span the source, so it suffices to bound the lifts for a short form `φ`.
  refine eq_top_mono (span_mono ?_) D.span_isShort_ramifiedSourceForms_eq_top
  rintro φ ⟨h_integral, h_size⟩
  refine ⟨fun ι ↦ ?_, fun s σ ↦ ?_⟩
  · -- A short form is integral at every `ι`.
    let : PadicPlace ι.prime := ι.place
    exact ⟨φ.val.prop, h_integral ι.prime⟩
  obtain ⟨Ψ, hΨ, h_seesaw⟩ : ∃ Ψ : D.Translations →₀ ℂ,
      IsChainDatum (1 : D.MFoldTwist).toTwist Ψ ∧ ∀ φ : D.ramifiedSourceForms,
        D.lowerChain .one (D.poincare (D.scaledInclusion φ)) = compositeLift .one Ψ φ :=
    D.exists_lowerChain_poincare_eq 1
  set chainLogBound : ℝ := D.mainAmount - D.m * D.totalRemainder +
    2 * ∑ l ∈ D.smallNonsplitPrimes, D.gain l * log l + D.errorUnit with chainLogBound_def
  -- The values of `ι₁ z = B₁ φ`, for `z = c_ss⁻¹ 𝒫 φ`, are bounded by the sizes of `φ` and the
  -- chain.
  have h_composite_size (g : Gf D.E (D.Y D.m)) :
      weylNormSq (σ ∘ (D.lowerChain .one (D.poincare (D.scaledInclusion φ))).val g) ≤
        exp (D.errorUnit + chainLogBound) := by
    rw [h_seesaw φ]
    exact weylNormSq_compositeLift_le hΨ (h_size σ) g
  -- The passage from `z` to the target form `y = #Ḡ · e₀ s z` adds `x ^ 99`.
  have h_projected_size :
      (D.Θ 1 (D.projectedPoincare s φ)).normSqAt σ ≤
        exp (D.x ^ 99 + (D.errorUnit + chainLogBound)) :=
    normSqAt_goodProjTranslate_le h_composite_size
  have h_error_budget : D.x ^ 99 + 4 * D.errorUnit + 2 * D.b ≤ D.f * D.a * D.logB ^ 4 :=
    D.le_of_hasLogBound
  -- The rational normalization adds `2 log c_B` to the log squared norm, cancelling the
  -- finite-place gains. The rounding and allowed local losses enter the error budget.
  grw [D.normSqAt_normalizedPoincare, h_projected_size, ← exp_add, exp_le_exp, chainLogBound_def]
  linarith [D.log_invGainFactor_le]

/-- The ramified source forms `D.ramifiedSourceForms` have at least half the dimension over `ℂ` of
all source forms `D.SourceForm`: `finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.ramifiedSourceForms`. -/
lemma finrank_sourceForm_le_two_mul :
    finrank ℂ D.SourceForm ≤ 2 * finrank ℂ D.ramifiedSourceForms := by
  have h_small : D.f / (D.N - 1 : ℝ) ≤ 2⁻¹ := D.f_div_N_sub_one_le.trans D.le_of_hasLogBound
  have h_half : (1 - 2⁻¹ : ℝ) * finrank ℂ D.SourceForm ≤ finrank ℂ D.ramifiedSourceForms := by
    grw [← h_small, D.le_finrank_ramifiedSourceForms]
  rify
  linarith

/-- Let `l = ι.1` be the prime below `ι`, let `gain_l = D.gain l` be the divisibility asked of the
chain of lifts at `l` and `err_l = D.allowedLoss l` the error allowed in it. Suppose that
`B_ϑ φ = compositeLift ϑ Ψ φ` has valuation at least `gain_l - err_l` at `ι`, for every twist `ϑ`
whose level `ϑ.normQ` is prime to `l` and every chain datum `Ψ` of `ϑ`. Then the target form
`y = s 𝔭 φ = D.normalizedPoincare s φ` is integral at `ι`: its lift `Θ_ϑ y` is integral at `ι` for
every `m`-fold twist `ϑ` of level prime to `l`. -/
lemma normalizedPoincare_mem_integralVectors {ι : PrimePadicIso} (s : D.chosenGL)
    {φ : D.ramifiedSourceForms}
    (hφ : ∀ (ϑ : D.Twist) (Ψ : D.Translations →₀ ℂ), IsChainDatum ϑ Ψ →
      Nat.Coprime ι.prime ϑ.normQ → letI := ι.place
      GaugeLe 1 (((ι.1 : ℕ) : ℝ) ^ (D.allowedLoss ι.1 - D.gain ι.1)) (compositeLift ϑ Ψ φ)) :
    D.normalizedPoincare s φ ∈ D.targetLattice.integralVectors ι := by
  let : PadicPlace ι.prime := ι.place
  refine mem_integralVectors_targetLattice.2 fun ϑ hϑ ↦ ?_
  obtain ⟨Ψ, hΨ, h_seesaw⟩ : ∃ Ψ : D.Translations →₀ ℂ, IsChainDatum ϑ.toTwist Ψ ∧
      ∀ φ : D.ramifiedSourceForms, D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ)) =
        compositeLift ϑ.toTameChar Ψ φ :=
    D.exists_lowerChain_poincare_eq ϑ
  -- As `g_l ≤ gain_l - err_l`, the form `B_ϑ φ` is `l ^ g_l` times an integral form.
  have h_gauge : GaugeLe 1 1
      (((ι.prime : ℕ) : ℂ) ^ (-D.gainExponent ι.prime) • compositeLift ϑ.toTameChar Ψ φ) :=
    (hφ ϑ Ψ hΨ hϑ).zpow_neg_smul ((Int.floor_le _).trans_eq (neg_sub _ _).symm)
  have h_norm : ‖ιₚ (D.invGainFactor : ℂ)‖ = ‖ιₚ (((ι.1 : ℕ) : ℂ) ^ (-D.gainExponent ι.1))‖ := by
    simp [norm_invGainFactor]
  -- With `z = c_ss⁻¹ 𝒫 φ`, the form `c_B ι_ϑ z = c_B B_ϑ φ` is integral at `ι`, as
  -- `v_ι(c_B) = -g_l`.
  have h_lift_mem :
      (D.invGainFactor : ℂ) • D.lowerChainAtLevel ϑ (D.poincare (D.scaledInclusion φ)) ∈
        integralForms ι.place := fun g ↦ by
    change weylGauge D.columnsY (D.lastEntry D.m) g ((D.invGainFactor : ℂ) •
      (D.lowerChain ϑ.toTameChar (D.poincare (D.scaledInclusion φ))).val g) ≤ 1
    rw [h_seesaw φ, weylGauge_smul, h_norm, ← weylGauge_smul]
    simpa using h_gauge g
  -- So is `Θ_ϑ s 𝔭 φ`, which is `c_B Θ_ϑ` of `#Ḡ` times the good part of a translate of `z`.
  have h_smul : D.Θ ϑ (D.normalizedPoincare s φ) =
      (D.invGainFactor : ℂ) • D.Θ ϑ (D.projectedPoincare s φ) :=
    (D.Θ ϑ).map_smul _ _
  rw [h_smul]
  exact goodProjTranslate_mem_integralForms ι.place h_lift_mem s

/-- Fix `s` in the finite group `D.chosenGL`. A finite family `y` of target forms
`s 𝔭 φ = D.normalizedPoincare s φ`, with each `φ` a ramified source form integral at every `ι`, has
logarithmic index at most `δ = dim src · 2 · D.errorUnit` in `D.targetLattice`. Here `src` is the
space `D.ramifiedSourceForms`, and `D.errorUnit` is the unit of loss `D.f * D.a * D.logB ^ 3`. -/
lemma indexLe_of_mem_image_normalizedPoincare (s : D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, y i ∈ D.normalizedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit)) := by
  -- At `ι ∣ l` the map `s 𝔭` takes a submodule of colength `j ≤ err_l D_X` to integral target
  -- forms, `D_X` being the dimension of the space of all source forms. So `e l = D_X err_l` serves,
  -- and `D_X ≤ 2 dim src`.
  refine TwistedLattice.indexLe_of_colengthDvd
    (e := fun l ↦ finrank ℂ D.SourceForm * D.allowedLoss l)
    (fun l ↦ mul_nonneg (by positivity) (D.allowedLoss_nonneg l)) (fun U _ ↦ ?_) fun ι ↦ ?_
  · have h_errorUnit_nonneg : 0 ≤ D.errorUnit := (HasLogBound.pos D).le
    simp only [mul_assoc _ (D.allowedLoss _), ← mul_sum]
    grw [sum_allowedLoss_mul_log_le, finrank_sourceForm_le_two_mul]
    push_cast
    exact le_of_eq (by ring)
  let : PadicPlace ι.prime := ι.place
  -- On `S` the chain has valuation at least `gain_l - err_l`, for all twists prime to `l`.
  obtain ⟨j, S, hj, h_index, h_gauge⟩ :=
    exists_colengthDvd_gaugeLe_compositeLift (D := D) (p := ι.prime)
  let A : D.ramifiedSourceForms →ₗ[ι.valuationSubring] D.targetForms :=
    (D.normalizedPoincare s).restrictScalars _
  let f : D.ramifiedSourceForms →ₗ[ι.valuationSubring] D.SourceForm :=
    D.ramifiedSourceForms.subtype.restrictScalars _
  let M : Submodule ι.valuationSubring D.ramifiedSourceForms := D.integralSourceForms.comap f
  have h_source :
      Submodule.ColengthDvd M ((D.targetLattice.integralVectors ι).comap A) (ι.prime ^ j) := by
    refine h_index.comap f (map_comap_le f _) ?_
    rintro φ ⟨_, hφ⟩
    exact D.normalizedPoincare_mem_integralVectors s
      fun ϑ Ψ hΨ hϑ ↦ h_gauge ϑ Ψ hΨ hϑ φ hφ φ.prop
  have h_subset : D.integralRamified ⊆ M := fun φ hφ ↦ hφ ι
  exact ⟨j, M.map A, hj.trans_eq (mul_comm _ _), fun i ↦ Set.image_mono h_subset (hy i),
    h_source.map A le_sup_left (map_comap_le A _)⟩

/-- **Theorem A (b).** A finite family `y` of target forms `s 𝔭 φ = D.normalizedPoincare s φ`, with
`s` in a set `t` of translates and `φ` in the source `src = D.ramifiedSourceForms` integral at every
`ι`, has logarithmic index at most `δ = #t · dim src · 2 f a log³ b` in the target lattice. -/
theorem indexLe_normalizedPoincare (t : Finset D.chosenGL) {n : ℕ} {y : Fin n → D.targetForms}
    (hy : ∀ i : Fin n, ∃ s ∈ t, y i ∈ D.normalizedPoincare s '' D.integralRamified) :
    D.targetLattice.IndexLe y (#t * finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit)) := by
  -- Sort the family by translates; indices add over a union of families.
  rw [mul_assoc]
  exact TwistedLattice.indexLe_card_mul t
    (fun s _ _ _ ↦ D.indexLe_of_mem_image_normalizedPoincare s) hy

/-! ### Theorem B -/

/-- The range of `D.normalizedPoincare s` (the map `s 𝔭`) is the image of the ramified source forms
`D.ramifiedSourceForms` under `D.goodPoincare s = #Ḡ · e₀ s 𝒫`, as the scalars `c_B` and `c_ss⁻¹` in
`𝔭` do not vanish. -/
lemma range_normalizedPoincare (s : D.chosenGL) :
    (D.normalizedPoincare s).range = D.ramifiedSourceForms.map (D.goodPoincare s) := by
  simp [normalizedPoincare, scaledInclusion, LinearMap.range_smul, LinearMap.range_comp,
    D.invGainFactor_pos.ne']

lemma targetDim_pos : 0 < D.targetDim := D.finrank_targetForms_ne_zero.pos

/-- There is a set `t` of elements of the finite group `D.chosenGL = ∏ GL_r(𝔽_w)` (product over the
chosen places `w` above the two level primes) with `#t · dim src ≤ 5 d_T log (1 + 2 b²)` such that
the spaces `s 𝔭 src`, `s ∈ t`, span at least `(1 - 4 / b²) d_T` dimensions. Here
`d_T = D.targetDim` is the dimension of the target, `b = D.b = exp D.logB` is the weight at the
`b`-places, `src` is the space of ramified source forms and `s 𝔭` is `D.normalizedPoincare s`. -/
theorem exists_le_finrank_iSup_range_normalizedPoincare :
    ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤ finrank ℂ ↥(⨆ s ∈ t, (D.normalizedPoincare s).range) := by
  have : Nontrivial D.SourceForm := D.sourceFormCoords.nontrivial
  have h_spread : TauCeti.IsSpread D.goodPoincare (3 / (16 * D.b ^ 2)) := by
    convert D.isSpread_goodPoincare using 1
    ring
  have h_codim : (finrank ℂ D.SourceForm : ℝ) - finrank ℂ D.ramifiedSourceForms ≤
      (D.b ^ 8)⁻¹ * finrank ℂ D.SourceForm := by
    calc (finrank ℂ D.SourceForm : ℝ) - finrank ℂ D.ramifiedSourceForms
        ≤ D.f / (D.N - 1) * finrank ℂ D.SourceForm := by linarith [D.le_finrank_ramifiedSourceForms]
      _ ≤ (D.b ^ 8)⁻¹ * finrank ℂ D.SourceForm := by grw [D.f_div_N_sub_one_le]
  obtain ⟨t, h_count, _⟩ := h_spread.exists_card_mul_finrank_le_and_le_finrank_biSup_map
    (HasLogBound.pos D).ne' finrank_pos D.ramifiedSourceForms h_codim
  refine ⟨t, by rw [mul_right_comm]; exact h_count, ?_⟩
  rwa [iSup_congr fun s ↦ iSup_congr fun _ ↦ D.range_normalizedPoincare s]

/-- **Theorem B**, the bound on the dimension spanned by few translates. The target has dimension
`d_T = D.targetDim ≥ 1`, and there is a set `t` of elements of the finite group `D.chosenGL` with
`#t · dim src ≤ 5 d_T log (1 + 2 b²)` such that the spaces `s 𝔭 src`, `s ∈ t`, span at least
`(1 - 4 / b²) d_T` dimensions. Here `b = D.b = exp D.logB` is the weight at the `b`-places, `src`
is the space of ramified source forms and `s 𝔭` is `D.normalizedPoincare s`. -/
theorem enough_forms :
    0 < D.targetDim ∧
    ∃ t : Finset D.chosenGL,
      #t * finrank ℂ D.ramifiedSourceForms ≤ 5 * D.targetDim * log (1 + 2 * D.b ^ 2) ∧
      (1 - 4 / D.b ^ 2) * D.targetDim ≤ finrank ℂ ↥(⨆ s ∈ t, (D.normalizedPoincare s).range) :=
  ⟨D.targetDim_pos, D.exists_le_finrank_iSup_range_normalizedPoincare⟩

end New.Data

end
