module

public import New.Determinant.Exchange.ExplicitMatching
public import New.OneLift.ComparisonOperator.LineCoordinates
import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Lib.SiegelWeil.RallisInner.SharpData
import Lib.SiegelWeil.Reproduction

/-!
# The carrier form and the first two exchanges

Helper lemmas for `New.OneLift.ComparisonOperator.ThreeExchanges`:
* The three exchange pairs `New.Data.exchangePair` and their Hecke-value product
  `New.Data.heckeValueProd`.
* Equal-rank theta class sums and the first two exchanges
  (`New.Rows.exists_mul_stdClassSum_eq_carrierForm`) for the carrier form `New.Rows.carrierForm`
  (defined in `New.OneLift.ComparisonOperator.ExchangeData`).
* Rapid decay, level, adelic holomorphy, and nonvanishing of `New.Rows.carrierForm`
  (`New.Rows.carrierForm_mem_rapidOfLevel_and_isAdelicHol`, `New.Rows.carrierForm_ne_zero`).
-/

@[expose] public section

noncomputable section

/-!
## Pairs (ν, z) of the three exchanges and the products Γ_j of Hecke values

A pair (`New.Data.CriticalPair`) consists of a character `ν` of `U(1)(𝔸)` of weight `-c` whose tame
part `ψ` is trivial off the chosen places, and an integer `1 ≤ z ≤ t`, with `z ≤ c v ≤ 4 b` at every
infinite place `v`.
-/

namespace New.Data

open WeilData

variable {P : Parameters} (D : Data P)

/-- The point `z_±` of the pair of sign `s`: it is `m` for `s = 1` and `m / 2` for `s = -1`. -/
def signPoint (s : ℤˣ) : ℕ := if s = 1 then D.m else D.m / 2

/-- The number `z_* = 7 (m / 2) + k / 2`, the point of the pair of the third exchange. Here
`k = r + 1 - m` is the rank of the source. -/
def mainPairPoint : ℕ := 7 * (D.m / 2) + D.k / 2

/-- The rank `k` of the source satisfies `k + 6 ≤ t`, for `t = 5 r`. -/
lemma k_add_six_le_t : D.k + 6 ≤ D.t :=
  (Nat.add_le_add_right D.k_le_r 6).trans D.r_add_six_le_t

/-- For any sign `s : ℤˣ`, `D.signPoint s` lies in the closed interval from `1`
to `D.t`. -/
lemma signPoint_mem_Icc (s : ℤˣ) : D.signPoint s ∈ Set.Icc 1 D.t := by
  grind [signPoint, D.ten_thousand_le_m, D.hundred_mul_m_le_k, D.k_add_six_le_t]

/-- The point `z_* = D.mainPairPoint`, the point of the pair of the third exchange, lies in the
closed interval from `1` to `t = 5 r`. -/
lemma mainPairPoint_mem_Icc : D.mainPairPoint ∈ Set.Icc 1 D.t := by
  grind [mainPairPoint, D.ten_thousand_le_m, D.hundred_mul_m_le_k, D.k_add_six_le_t]

/-- The weight `w j v = D.liftWeight j v` of the character of the `j`-th lift at an infinite
place `v` is at least `k + t + 1`, with `k` the rank of the source and `t = 5 r`. This holds for
every natural number `j`. -/
lemma k_add_t_add_one_le_liftWeight (j : ℕ) (v : D.Φ) : D.k + D.t + 1 ≤ D.liftWeight j v := by
  grind [D.liftWeight_eq, D.k_add_t_add_one_le_halfGap]

variable {D} (j : D.LiftIndex)

/-- For a lift index `j`, that is `1 ≤ j ≤ m`, the weight `D.liftWeight j v` of the character of
the `j`-th lift at an infinite place `v` is at most `4 b`, where `b = D.b` is the real number
`exp D.logB` of the data. -/
lemma liftWeight_le_four_mul_b (v : D.Φ) : D.liftWeight j v ≤ 4 * D.b := by
  linarith only [D.liftWeight_le_two_mul_b (j := j) (by grind) v]

/-- For a lift index `j`, let `n = j + (t - 11 m - 1) / 2`; this is the exponent of the splitting
character `υ` in the character `ν_j = μ_j⁰ υ ^ n` of `exchangePair`. At every infinite place `v`,
the weight `D.liftWeight j v` of the `j`-th lift is at least `n + D.mainPairPoint`. -/
lemma exponent_add_mainPairPoint_le_liftWeight (v : D.Φ) :
    j + (D.t - 11 * D.m - 1) / 2 + D.mainPairPoint ≤ D.liftWeight j v := by
  obtain ⟨j, -, _⟩ := j
  grind [mainPairPoint]

/-- If `w` is not a chosen place, raising `D.chiMLocal` to any integer power `n`
evaluates to `1` at `w`. -/
lemma chiMLocal_zpow_eq_one_of_not_isChosen (n : ℤ) (w : New.FinPlace D.E) (hw : ¬D.IsChosen w) :
    (D.chiMLocal ^ n) w = 1 := by
  rw [Pi.pow_apply, D.chiMLocal_eq_one_of_not_isChosen hw, one_zpow]

/-- The pairs of the three exchanges, indexed by `Option ℤˣ`: the sign `-1` belongs to the first,
the sign `1` to the second and `none` to the third exchange. Here `j` is a lift index
(`1 ≤ j ≤ m`), `w j v = D.liftWeight j v` is the weight and `μ_j⁰ = D.untwistedLiftChar j` the
untwisted part of the character of the `j`-th lift, `υ = upsilonU1`, `t = 5 r`, and `ω` is the tame
part of `χ`. For `none`: `ν_j = μ_j⁰ υ ^ n` with `n = j + (t - 11 m - 1) / 2`, of weight
`-(w j v - n)` at `v` and tame part `ω ^ j`, at the point `z_* = D.mainPairPoint`.
For a sign `s = ±1`: `ν_± = υ ^ (-z_±) χ ^ (± j)`, of weight `-z_±` at every place and tame part
`ω ^ (± j)`, at the point `z_± = D.signPoint s`. -/
noncomputable def exchangePair : Option ℤˣ → D.CriticalPair
  | none =>
    let n : ℕ := j + (D.t - 11 * D.m - 1) / 2
    have h_le (v : D.Φ) : n + D.mainPairPoint ≤ D.liftWeight j v :=
      exponent_add_mainPairPoint_le_liftWeight j v
    { character := D.untwistedLiftChar j * upsilonU1 ^ n
      negWeight v := D.liftWeight j v - n
      tamePart := D.chiMLocal ^ (j : ℤ)
      z := D.mainPairPoint
      -- `n ≤ w j v`, so the subtraction in `negWeight` is not truncated
      hasWeight := ((D.untwistedLiftChar_hasWeight j).mul_upsilonU1_pow n).of_weight_eq <|
        funext fun v ↦ by
        have hn_le : n ≤ D.liftWeight j v := le_self_add.trans (h_le v)
        omega
      tamePart_eq_one := chiMLocal_zpow_eq_one_of_not_isChosen j
      z_mem := D.mainPairPoint_mem_Icc
      le_negWeight v := Nat.le_sub_of_add_le' (h_le v)
      negWeight_le v := (Nat.mono_cast (Nat.sub_le _ n)).trans (liftWeight_le_four_mul_b j v) }
  | some s =>
    { character := (upsilonU1 ^ D.signPoint s)⁻¹ * D.chiM ^ ((s : ℤ) * j)
      negWeight _ := D.signPoint s
      tamePart := D.chiMLocal ^ ((s : ℤ) * j)
      z := D.signPoint s
      hasWeight := by simpa using!
        (hasWeight_upsilonU1_pow (D.signPoint s)).inv.mul (D.chiM_hasWeight.zpow (s * j))
      tamePart_eq_one := chiMLocal_zpow_eq_one_of_not_isChosen ((s : ℤ) * j)
      z_mem := D.signPoint_mem_Icc s
      le_negWeight _ := le_rfl
      negWeight_le v := by
                have h_le : D.signPoint s ≤ D.liftWeight j v := by
                  grind [D.signPoint_mem_Icc s, D.k_add_t_add_one_le_liftWeight j v]
                exact (Nat.mono_cast h_le).trans (liftWeight_le_four_mul_b j v) }

/-- The product of the Hecke values for the three pairs `(ν, z)` of `exchangePair j`,
twisted by `ϑ`. A twist consists of a character `ϑ.toAutChar` of U(1)(𝔸) with a tame part that is
non-trivial at every place of its finite set of places `ϑ.Q`. The factor of a pair is the real
number `Exchange.lValueProd` for the set of the chosen places and the places of `ϑ.Q`, the
character `(ν χ')⁻¹` and the integer `z`. Here `χ'` is `ϑ.toAutChar` for the pair `none` and
`ϑ.toAutChar ^ s` for the pair of sign `s`. -/
noncomputable def heckeValueProd (ϑ : D.Twist) : ℂ :=
  ∏ i : Option ℤˣ, (Exchange.lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q)
    ((exchangePair j i).character * ϑ.toAutChar ^ ((i.getD 1 : ℤˣ) : ℤ))⁻¹ (exchangePair j i).z : ℝ)

end New.Data

namespace New.Rows

/-!
## Equal-rank theta class sums and the twisted carrier identity

The first two exchanges, for characters that are tame for a modulus 𝔪 (`New.Exchange.IsTameFor`).
Here m is positive. The two exchange lemmas also assume that m is even; the lemma on conjugating a
constant class sum does not.

Notation: θ_{a,b}[Ψ,P] is the theta kernel with characters a, b, a function Ψ on matrices mod 𝔪 and
a polynomial P. I_m is the standard definite space, `New.stdClassSum` is the class sum on it, and
`stdLevel` is the integral level. υ is the splitting character restricted to U(1).
-/

section Carrier

open Matrix MeasureTheory WeilData Exchange Space Pi
open NumberField (InfinitePlace)

variable (E : Type) [Field E] [CMType E] [WeilData E]

/-- The first exchange. Let `E` be a CM field, `m = 2e > 0`, and fix exponents `k τ` at the infinite
places `τ`. There is a constant `C` such that each character `α` of `U(1)(𝔸)` of weight `-k` that is
tame for `(𝔪, χ)` has a `γ` with (a) `‖γ‖ ^ 2 = C / lValueProd 𝔪.places (α⁻¹ υ ^ e) e`, and (b) `γ
Σ_h θ_{α,α}[χ ∘ det, ∏_τ det (y_τ) ^ k τ](g, h) = 1` for all `g` in `G E 1`, the adelic unitary
group of the standard definite space `I_m = stdSpace E (Fin m)`. The kernel `θ = modKernelStdSpace`
is the theta kernel of `I_m` with itself, `y_τ` is the `m × m` matrix of variables at `τ`, and
`Σ_h = stdClassSum` is the sum, with weights `1 / #Aut`, over the double cosets of the rational
points and `stdLevel`, the stabilizer of the standard lattice. -/
lemma exists_mul_stdClassSum_modKernelStdSpace_eq_one {m : ℕ} [NeZero m] (hm_even : Even m)
    (k : InfinitePlace E → ℕ) :
    ∃ C : ℝ, ∀ {𝔪 : Modulus E} {α : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 α (fun τ : InfinitePlace E ↦ -k τ) χ → ∃ γ : ℂ,
        -- (a)
        ‖γ‖ ^ 2 = C / lValueProd 𝔪.places (α⁻¹ * upsilonU1 ^ (m / 2)) (m / 2) ∧
        -- (b)
        ∀ g : G E 1, γ * stdClassSum (stdLevel E (Fin m))
          (modKernelStdSpace (stdSpace E (Fin m)) α α 𝔪
            (fun x : Matrix (Fin m) (Fin m) 𝔪.ResidueRing ↦ χ x.det)
            (∏ τ : InfinitePlace E, variableMinor τ id id ^ k τ) g) = 1 := by
  -- `exists_mul_stdClassSum_eq_integral_modKernel` equates a multiple of the class sum of the
  -- kernel of `(W, I_m)` with an integral of the kernel of `(V', W)`. For `W = I_m` and `V' = 0`
  -- the data `χ ∘ det` and `1` are matched functions, and the integral is `1`.
  obtain ⟨C, h_match⟩ :=
    exists_mul_stdClassSum_eq_integral_modKernel (stdSpace E (Fin m)) (.sumEmpty Empty Empty)
      (stdSpace E Empty)
      (.emptySum Empty (Fin m)) (.emptySum Empty (Fin m)) (.sumEmpty (Fin m) Empty) rfl (d := m / 2)
      (by grind [Fintype.card_fin, Fintype.card_empty])
      (by grind [Fintype.card_fin, Fintype.card_empty, NeZero]) fun τ : InfinitePlace E ↦ Fin (k τ)
  refine ⟨C, fun {𝔪 α χ} h_tame ↦ ?_⟩
  obtain ⟨γ, h_norm, h_sum⟩ := h_match (by simpa using h_tame)
  refine ⟨γ, by simpa using h_norm, fun g ↦ ?_⟩
  convert! h_sum 0 (areMatched_det_one _ χ) α g
  -- With no rows to add, the polynomial `stackedDet` is the product of powers of determinants.
  · simp [stackedDet, ← det_reindex_self (.emptySum Empty (Fin m)), det_apply, variableMinor,
      stackedDetProd]
  -- Up to the factor `α (det x)⁻¹` the kernel with the zero space has the standard characters.
  · rw [← integral_modKernel_matchedPoly_of_isEmpty (stdSpace E (Fin m)) (.sumEmpty Empty Empty)
      (stdSpace E Empty) (.sumEmpty (Fin m) Empty) (𝔪 := 𝔪) (ι := fun τ ↦ Fin (k τ)) α 0 g]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simpa using (modKernel_twist _ _ 1 1 𝔪 1 α 1 _ x g).symm

/-- Let `E` be a CM field, `m > 0`, `I_m` the standard definite space of rank `m` and
`I_m⁻ = (stdSpace E (Fin m)).neg` the same space with its form negated. There is a number `n` of
norm 1 such that the following holds for every modulus `𝔪`, character `c` of `U(1)(𝔸)`, character
`χ` of the residue ring of `𝔪` and number `γ`. If `γ` times the class sum on `I_m`, at the integral
level `stdLevel`, of the theta kernel of `(I_m, I_m)` with characters `c⁻¹, c⁻¹` and function
`χ⁻¹ ∘ det` is the constant 1, then so is the conjugate of `γ` times `n / χ(η) ^ m` times the class
sum of the kernel of `(I_m⁻, I_m)` with characters `c υ ^ m, c υ ^ m` and function `χ ∘ det`. Here
`υ = upsilonU1` is the splitting character of `WeilData E` on the norm-one ideles, and
`η = 𝔪.normNegOne` is the unit mod 𝔪 that is the reduction of a chosen element of norm -1. -/
lemma exists_stdClassSum_modKernelStdSpace_neg_eq_one {m : ℕ} :
    ∃ n : ℂ, ‖n‖ = 1 ∧ ∀ (𝔪 : Modulus E) (c : AutChar E) (χ : MulChar 𝔪.ResidueRing ℂ) (γ : ℂ),
      (∀ g : G E (1 : Fin m → ℤˣ), γ * stdClassSum (stdLevel E (Fin m))
        (modKernelStdSpace (stdSpace E (Fin m)) c⁻¹ c⁻¹ 𝔪
          (fun z : Matrix (Fin m) (Fin m) 𝔪.ResidueRing ↦ χ⁻¹ z.det) 1 g) = 1) →
      ∀ y : G E (-1 : Fin m → ℤˣ), star γ * stdClassSum (stdLevel E (Fin m))
        (fun h : Gf E (Fin m) ↦ n * (χ 𝔪.normNegOne ^ m)⁻¹ *
          modKernelStdSpace (stdSpace E (Fin m)).neg (c * upsilonU1 ^ m) (c * upsilonU1 ^ m) 𝔪
            (fun z : Matrix (Fin m) (Fin m) 𝔪.ResidueRing ↦ χ z.det) 1 y h) = 1 := by
  obtain ⟨n, hn, h_conj⟩ := exists_conj_modKernel_eq_mul_modKernel_neg (stdSpace E (Fin m))
    (stdSpace E (Fin m))
  refine ⟨n, hn, fun 𝔪 c χ γ h_sum y ↦ ?_⟩
  -- Conjugation scales `χ ∘ det` by `(χ η ^ m)⁻¹`, and kernels are linear in the function.
  have h_star : star γ * stdClassSum (stdLevel E (Fin m)) (fun h ↦
      n * modKernelStdSpace (stdSpace E (Fin m)).neg (c * upsilonU1 ^ m) (c * upsilonU1 ^ m) 𝔪
        (fun z ↦ (χ 𝔪.normNegOne ^ m)⁻¹ * χ z.det) 1 y h) = 1 := by
    simpa [map_classSum, h_conj, Units.smul_def, ← χ.star_apply'] using
      star_inj.2 (h_sum (G.neg.symm y))
  simpa [← smul_eq_mul, ← smul_def, ← modKernelBilin_apply, ← smul_assoc] using h_star

/-- Let `E` be a CM field and `m = 2e > 0`. There is a constant `C` such that each character `c` of
`U(1)(𝔸)` of weight 0 that is tame for `(𝔪, χ)` has a `γ` with (a) `‖γ‖ ^ 2 = C / (lValueProd (c⁻¹ υ
^ m, m) * lValueProd (c υ ^ e, e))`, and (b) `γ Σ_h carrierCoeff m c h · θ_{υ^m,c}[χ ∘ det, 1](x,
h) = φ°(x)` for all `x` in `G E (1 ⊕ᵥ -1)`, the adelic unitary group of the space `S` of signature
`(2m, m)`. The sum is the class sum on the finite adelic group `Gf` of the standard definite space
of rank `3m`, at the level `stdLevel`, and θ is the theta kernel of `S` and that space. -/
lemma exists_mul_stdClassSum_eq_carrierForm {m : ℕ} [NeZero m] (hm_even : Even m) :
    ∃ C : ℝ, ∀ {𝔪 : Modulus E} {c : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ},
      IsTameFor 𝔪 c 0 χ → ∃ γ : ℂ,
        -- (a) the size of the constant
        ‖γ‖ ^ 2 = C / (lValueProd 𝔪.places (c⁻¹ * upsilonU1 ^ m) m *
          lValueProd 𝔪.places (c * upsilonU1 ^ (m / 2)) (m / 2)) ∧
        -- (b) the carrier as a class sum
        ∀ x : G E (1 ⊕ᵥ -1), γ * stdClassSum (stdLevel E (Fin (2 * m) ⊕ Fin m))
          (fun h : Gf E (Fin (2 * m) ⊕ Fin m) ↦ carrierCoeff m c h *
            modKernelStdSpace (signedSpace E (1 ⊕ᵥ -1)) (upsilonU1 ^ m) c 𝔪
              (fun y : Matrix (Fin (2 * m) ⊕ Fin m) (Fin (2 * m) ⊕ Fin m) 𝔪.ResidueRing ↦ χ y.det)
              1 x h) = carrierForm E m x := by
  -- Two exchanges are chained by `mul_stdClassSum_eq_integral_mul_modKernel`. The first is
  -- `exists_mul_stdClassSum_modKernelStdSpace_eq_one` for `c⁻¹`, conjugated so that it lives on
  -- `I_m⁻`; the second is `exists_mul_stdClassSum_eq_integral_modKernel` with `W = I_m ⊕ S`,
  -- `V' = I_m⁻` and `V = I_{3m}`. The kernel on `W` then splits into the summand of `carrierCoeff`
  -- and the kernel on `S`. Below, `J` is `I_m` and `H` is `S`.
  let J : Space E (Fin m) 1 := stdSpace E (Fin m)
  let H := signedSpace E (1 ⊕ᵥ -1 : Fin (2 * m) ⊕ Fin m → ℤˣ)
  obtain ⟨C₁, h_full⟩ := exists_mul_stdClassSum_modKernelStdSpace_eq_one (m := m) E hm_even 0
  obtain ⟨C₂, h_match⟩ :=
    exists_mul_stdClassSum_eq_integral_modKernel (J.sum H) (.emptySum Empty _) J.neg 1
      (.trans (.emptySum ..) (.sumComm ..))
      (.sumAssoc ..) (by ext1 (_ | (_ | _)) <;> rfl) (d := m) (by simp +arith)
      (by simp [Fintype.card_sum, Fintype.card_fin]; have := NeZero.pos m; omega)
      fun _ : InfinitePlace E ↦ Empty
  obtain ⟨n, hn_norm, h_conj⟩ := exists_stdClassSum_modKernelStdSpace_neg_eq_one E (m := m)
  refine ⟨C₁ * C₂, fun {𝔪 c χ} h_tame ↦ ?_⟩
  obtain ⟨γ₁, h_norm₁, h_sum₁⟩ := h_full h_tame.inv
  obtain ⟨γ₂, h_norm₂, h_sum₂⟩ := h_match (α := c * upsilonU1 ^ m) (χ := χ)
    (by simpa using h_tame.mul (hasWeight_upsilonU1_pow m))
  have h_eta_norm : ‖χ 𝔪.normNegOne‖ = 1 :=
    (χ.isOfFinOrder 𝔪.normNegOne.isUnit.isOfFinOrder).norm_eq_one
  refine ⟨γ₂ * star γ₁ * n / χ 𝔪.normNegOne ^ m, ?_, fun x ↦ ?_⟩
  · rw [inv_inv] at h_norm₁
    -- the character of the second exchange is `(c υ ^ m)⁻¹ υ ^ (2m) = c⁻¹ υ ^ m`
    rw [Fintype.card_fin, pow_add, mul_inv, mul_assoc, inv_mul_cancel_left] at h_norm₂
    -- `n` and `χ η` have norm 1, so the square norms of `γ₁` and `γ₂` multiply.
    simp [mul_pow, hn_norm, h_eta_norm, h_norm₁, h_norm₂, field]
  -- The conjugate of the first exchange: the class sum on `I_m` of kernels of `(I_m⁻, I_m)` is
  -- constant on `U(I_m⁻)`.
  have h_neg := h_conj 𝔪 c χ γ₁ (by simpa using h_sum₁)
  -- The kernel on `I_m ⊕ H` is a product of two kernels.
  have h_seesaw (b : AutChar E) (g : G E (1 : Fin m → ℤˣ)) (h : G E 1) :
      modKernel (J.sum H) (stdSpace E _) (c * b) 1 𝔪 (χ ·.toCols₂.det) 1 (.sum (g, x)) h =
        modKernel J (stdSpace E _) c 1 𝔪 1 1 g h *
          modKernel H (stdSpace E (Fin (2 * m) ⊕ Fin m)) b 1 𝔪 (χ ·.det) 1 x h := by
    simpa using modKernel_sum_left J (stdSpace E _) c 1 𝔪 H b 1 (χ ·.det) 1 1 g x h
  -- The second exchange, with the datum `Ψ' = 1`, is summed over the classes of `I_m` by `h_neg`:
  -- a multiple of a double class sum of kernels of `(W, I_{3m})` is the integral of the kernel of
  -- `(I_m⁻, H)` with datum 1.
  have h_move := mul_stdClassSum_eq_integral_mul_modKernel J.neg H (β' := 1) h_tame.1
    (P := ∏ τ, variableMinor τ Sum.inr id ^ (2 * m)) (g := x) h_neg
    (Ψ' := 1) (fun _ _ ↦ rfl) fun Φ Ψ h_partner h ↦ by
      simpa [det_apply, two_mul, ← tsub_tsub, variableMinor, stackedDetProd, matchedPoly,
        pairedDetProd] using! h_sum₂ 0 h_partner 1 (.sum ((1, h), x))
  simp_rw [mul_classSum, classSum_comm (G := Gf E (Fin m))] at h_move
  -- Split the kernel on `W`; the result is the claim times `c (det x)` on both sides.
  have h_split :
      stdClassSum (stdLevel E (Fin (2 * m) ⊕ Fin m)) (fun h ↦
        stdClassSum (stdLevel E (Fin m)) fun g ↦ γ₂ * star γ₁ * (n * (χ 𝔪.normNegOne ^ m)⁻¹ *
          (modKernelStdSpace J c 1 𝔪 1 1 (1, g) h *
            modKernelStdSpace H (upsilonU1 ^ m) 1 𝔪 (χ ·.det) 1 x h))) =
        ∫ y : G E (-1), modKernel J.neg H (c * upsilonU1 ^ m) 1 𝔪 1
          (∏ τ, variableMinor τ Sum.inr id ^ (2 * m)) y x ∂J.neg.quotMeasure := by
    simpa [h_seesaw] using h_move
  let cx : ℂ := ((c.val x.det : Circle) : ℂ)
  have hcx_ne : cx ≠ 0 := Circle.coe_ne_zero _
  have h_mod1 (g : Gf E (Fin m)) (h : Gf E (Fin (2 * m) ⊕ Fin m)) :
      modKernelStdSpace J c 1 𝔪 1 1 (1, g) h =
        modKernelStdSpace J c 1 (unitModulus E) 1 1 (1, g) h :=
    modKernel_factor (𝔪 := unitModulus E) le_top 1 _ _ _
  have h_mod2 (h : Gf E (Fin (2 * m) ⊕ Fin m)) :
      modKernelStdSpace H (upsilonU1 ^ m) 1 𝔪 (χ ·.det) 1 x h =
        cx * modKernelStdSpace H (upsilonU1 ^ m) c 𝔪 (χ ·.det) 1 x h := by
    have ht := modKernel_twist H (stdSpace E (Fin (2 * m) ⊕ Fin m)) (upsilonU1 ^ m) 1 𝔪 1 c
      (χ ·.det) 1 x (1, h)
    rw [mul_one, one_mul] at ht
    change modKernel H (stdSpace E (Fin (2 * m) ⊕ Fin m)) (upsilonU1 ^ m) 1 𝔪 (χ ·.det) 1 x (1, h) =
      cx * modKernel H (stdSpace E (Fin (2 * m) ⊕ Fin m)) (upsilonU1 ^ m) c 𝔪 (χ ·.det) 1 x (1, h)
    rw [ht]
    have h1 : (((1 : AutChar E).val (G.det (s := 1) (1, h)) : Circle) : ℂ) = 1 := rfl
    rw [h1, one_div, mul_inv_cancel_left₀ hcx_ne]
  have h_mod3 (y : G E (-1)) :
      modKernel J.neg H (c * upsilonU1 ^ m) 1 𝔪 1
          (∏ τ, variableMinor τ Sum.inr id ^ (2 * m)) y x =
        cx * modKernel J.neg H (upsilonU1 ^ m) 1 (unitModulus E) 1
          (∏ τ, variableMinor τ Sum.inr id ^ (2 * m)) y x := by
    have ht := modKernel_twist J.neg H (upsilonU1 ^ m) 1 𝔪 c 1 1
      (∏ τ, variableMinor τ Sum.inr id ^ (2 * m)) y x
    rw [mul_one] at ht
    rw [mul_comm c, ht]
    have h1 : (((1 : AutChar E).val y.det : Circle) : ℂ) = 1 := rfl
    rw [h1, div_one]
    congr 1
    exact modKernel_factor (𝔪 := unitModulus E) le_top 1 _ _ _
  have h_factor : cx * (γ₂ * star γ₁ * n / χ 𝔪.normNegOne ^ m *
      stdClassSum (stdLevel E (Fin (2 * m) ⊕ Fin m)) (fun h ↦ carrierCoeff m c h *
        modKernelStdSpace H (upsilonU1 ^ m) c 𝔪 (fun y ↦ χ y.det) 1 x h)) =
      cx * carrierForm E m x := by
    rw [carrierForm, lift, ← integral_const_mul]
    refine Eq.trans ?_ (h_split.trans ?_)
    · simp_rw [h_mod1, h_mod2, carrierCoeff, div_eq_mul_inv, mul_classSum, classSum_mul]
      congr 1; funext h
      rw [mul_classSum, mul_classSum]
      congr 1; funext g; ring
    · exact MeasureTheory.integral_congr_ae (.of_forall fun y ↦ by
        simp only [h_mod3, mul_one]
        rfl)
  exact mul_left_cancel₀ hcx_ne h_factor

end Carrier

/-! ## The carrier as a nonzero holomorphic rapidly decreasing form -/

section CarrierProperties

open Exchange Matrix Function MeasureTheory SiegelWeil Finset Sum Heisenberg.IsVacuum Space
open NumberField (InfinitePlace RingOfIntegers)

variable {E : Type} [Field.{0} E] [CMType E] [WeilData E]

/-- The hermitian space of signature `(2m, m)` carrying the carrier form `carrierForm E m`. -/
private noncomputable abbrev carrierSpace (E : Type) [Field.{0} E] [CMType E] [WeilData E]
    (m : ℕ) : Space E (Fin (2 * m) ⊕ Fin m) (1 ⊕ᵥ -1) :=
  signedSpace E (1 ⊕ᵥ -1)

/-- The polynomial-`1` theta kernel on `carrierSpace E m` at a finite adelic point `h`. -/
private noncomputable abbrev carrierTheta {m : ℕ} {𝔪 : Modulus E} (c : AutChar E)
    (χ : MulChar 𝔪.ResidueRing ℂ) (h : Gf E (Fin (2 * m) ⊕ Fin m))
    (x : G E (1 ⊕ᵥ -1 : Fin (2 * m) ⊕ Fin m → ℤˣ)) : ℂ :=
  modKernelStdSpace (carrierSpace E m) (WeilData.upsilonU1 ^ m) c 𝔪 (fun y ↦ χ y.det) 1 x h

/-- Let `c` be tame for `(𝔪, χ)`, and let `V = carrierSpace E m`. For every point `g` of `Gf E`
and every integer `N` of `E`, the theta kernel `carrierTheta c χ g` with polynomial `1` lies in
`rapidOfLevel V N`: it has level `stdLevel`, is rapidly decreasing, continuous and invariant under
the rational points of `U(V)`. -/
private lemma modKernelStdSpace_mem_rapidOfLevel {m : ℕ} {𝔪 : Modulus E} {c : AutChar E}
    {χ : MulChar 𝔪.ResidueRing ℂ} (h_tame : IsTameFor 𝔪 c 0 χ) (N : RingOfIntegers E)
    (g : Gf E (Fin (2 * m) ⊕ Fin m)) :
    carrierTheta c χ g ∈ rapidOfLevel (carrierSpace E m) N := by
  -- Destructure a copy, so that `h_tame` is still available for `apply_det` below.
  obtain ⟨h𝔪, _⟩ := id h_tame
  -- Level one: on `stdLevel` the factor `c (det k)⁻¹` cancels against `χ (det k)`.
  have h_level :
      HasLevel (carrierTheta c χ g) (⟨stdLevel E _, isOpen_stdLevel⟩ : OpenSubgroup _) := by
    intro k hk x
    change modKernel (carrierSpace E m) (stdSpace E _) (WeilData.upsilonU1 ^ m) c 𝔪
        (fun y ↦ χ y.det) 1 (x * (1, k)) (1, g) =
      modKernel (carrierSpace E m) (stdSpace E _) (WeilData.upsilonU1 ^ m) c 𝔪
        (fun y ↦ χ y.det) 1 x (1, g)
    rw [modKernel_mul_stdLevel_left (k := ⟨k, hk⟩)]
    congr 1
    ext y
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.det_mul, map_mul,
      ← h_tame.apply_det (s := 1 ⊕ᵥ -1) ⟨k, hk⟩]
    rw [mul_left_comm, inv_mul_cancel₀ (Circle.coe_ne_zero _), mul_one]
  -- Rapid decay: `χ (det y) ≠ 0` makes `y` invertible.
  have h_rapid : (carrierSpace E m).IsRapid (carrierTheta c χ g) := isRapid_modKernel _ _ _ _ h𝔪
    (fun y hy ↦ ⟨y⁻¹, y.nonsing_inv_mul (χ.apply_ne_zero_iff.1 hy)⟩) _ _
  -- A theta kernel is continuous and invariant under the rational points.
  have h_aut : (carrierSpace E m).IsAutomorphic (carrierTheta c χ g) :=
    ⟨by fun_prop [modKernel], (pairThetaKer ..).theta_rat_mul, _, h_level⟩
  exact ⟨⟨h_aut, h_rapid⟩, fun ⟨k, hk⟩ ↦ funext (h_level k hk.1)⟩

/-- Let `E` be a CM field and `m` a nonzero even natural number, and let `E` have a character `c` of
`U(1)(𝔸)` of weight 0 that is tame for some `(𝔪, χ)`: its tame part is non-trivial exactly at the
places of `𝔪 ≠ 1` and induces `χ`. The carrier `carrierForm E m` is the theta lift of the constant 1
from `U(0, m)` to `U(S)`, with `S = signedSpace E (1 ⊕ᵥ -1)` of signature `(2m, m)`. (a) For every
integer `N` of `E` the carrier lies in `rapidOfLevel S N`: it is continuous, invariant under the
rational points of `U(S)` on the left and under the principal congruence subgroup `K(N)` on the
right, and rapidly decreasing. (b) There is an order `o`, an injective integer numbering of the
basis of `S` with the positive vectors before the negative ones (`IsPosFirstOrder`), for which the
carrier is holomorphic (`IsAdelicHol`): each left translate, restricted to the real group, extends
analytically to the products `h b` with `b` invertible and `o`-triangular. -/
lemma carrierForm_mem_rapidOfLevel_and_isAdelicHol {m : ℕ} [NeZero m] (hm_even : Even m)
    {𝔪 : Modulus E} {c : AutChar E} {χ : MulChar 𝔪.ResidueRing ℂ} (h_tame : IsTameFor 𝔪 c 0 χ) :
    -- (a)
    (∀ N : RingOfIntegers E, carrierForm E m ∈ rapidOfLevel (signedSpace E (1 ⊕ᵥ -1)) N) ∧
    -- (b)
    ∃ o : Fin (2 * m) ⊕ Fin m → ℤ, IsPosFirstOrder (1 ⊕ᵥ -1) o ∧
      IsAdelicHol o (fun _ : InfinitePlace E ↦ 0 ⊕ᵥ 3 * m) (carrierForm E m) := by
  -- By `exists_mul_stdClassSum_eq_carrierForm`, the carrier is a finite combination of theta
  -- kernels `carrierTheta c χ h` with polynomial 1; level, rapid decay and holomorphy are read
  -- off from these kernels.
  obtain ⟨ι, _, coef, h, h_comb⟩ : ∃ (ι : Type) (_ : Fintype ι) (coef : ι → ℂ) (h : ι → Gf E _),
      (fun x ↦ ∑ i, coef i * carrierTheta c χ (h i) x) = carrierForm E m := by
    obtain ⟨C, h_carrier⟩ := exists_mul_stdClassSum_eq_carrierForm (m := m) E hm_even
    obtain ⟨γ, -, h_class_sum⟩ := h_carrier h_tame
    simp only [classSum, finsum_eq_sum_of_fintype, Rat.smul_def, mul_sum, ← mul_assoc,
      ← funext_iff] at h_class_sum
    -- the class sum is now a finite sum: read off the index type, the coefficients and the points
    exact ⟨_, _, _, _, h_class_sum⟩
  -- `hψ` is the weight instance that `isAdelicHol_pairTheta` needs.
  let ⟨_, ψ, hψ, _⟩ := h_tame
  have h_mem (N : RingOfIntegers E) (g : Gf E (Fin (2 * m) ⊕ Fin m)) :
      carrierTheta c χ g ∈ rapidOfLevel (carrierSpace E m) N :=
    modKernelStdSpace_mem_rapidOfLevel h_tame N g
  let o : Fin (2 * m) ⊕ Fin m → ℤ := (fun i ↦ -1 - (i : ℤ)) ⊕ᵥ fun i ↦ (i : ℤ)
  have h_first : IsPosFirstOrder (1 ⊕ᵥ -1) o := by
    simp [o, IsPosFirstOrder, Injective]
    -- the positive indices get negative values, the negative ones values at least 0
    grind
  -- The polynomial 1 is a product of zeroth powers of minors, so its Fock vector is holomorphic.
  have h_vacuum : Fock.polyVector _ 1 ∈ holomorphicData (E := E) (1 ⊕ᵥ -1)
      (1 : Fin (2 * m) ⊕ Fin m → ℤˣ) o (fun _ ↦ 0 ⊕ᵥ 3 * m) (fun _ ↦ m) 0 := by
    simpa +arith using
      (prod_variableMinor_mem_holomorphicData h_first (Embedding.inl (β := Fin m)) 0 _).2
  rw [← h_comb]
  refine ⟨fun N ↦ ?_, o, h_first, fun g ↦ .sum _ fun i ↦ isAdelicHol_pairTheta h_vacuum g⟩
  have h_one_mul (i : ι) : 1 * carrierTheta c χ (h i) ∈ rapidOfLevel (carrierSpace E m) N := by
    simpa using h_mem N (h i)
  simpa using mul_sum_mem_rapidOfLevel (c := coef) h_one_mul

omit [WeilData E] in
/-- Let `E` be a CM field and `m > 0`. In the Fock space `PairFock` of the pair
`(U(0, m), U(2m, m))`, let `v` be the vector of the polynomial `∏_τ det (y⁻_τ) ^ (2m)`, where `τ`
runs over the infinite places and `y⁻_τ` is the `m × m` block of variables in the negative rows of
`U(2m, m)`. Then `⟨v, Ω(u, 1) v⟩ = ⟨v, v⟩` for every `u` in `GInf E (-1)`, the product over `τ` of
copies of the compact group `U(0, m)`.
Here `Ω = realPairWeil 0 0` is the real Weil representation of the pair with both weights `0`, and
`⟨·, ·⟩ = Fock.fockInner` is the sesquilinear form of the Fock space. -/
lemma fockInner_realPairWeil_variableMinor_pow_eq_self {m : ℕ}
    (u : GInf E (-1 : Fin m → ℤˣ)) :
    let v : PairFock E (-1 : Fin m → ℤˣ) (1 ⊕ᵥ -1 : Fin (2 * m) ⊕ Fin m → ℤˣ) :=
      Fock.polyVector (realSigns E (homSigns (-1) (1 ⊕ᵥ -1)))
        (∏ τ : InfinitePlace E, variableMinor τ inr id ^ (2 * m))
    Fock.fockInner v (realPairWeil 0 0 (u, 1) v) = Fock.fockInner v v := by
  intro v
  let negMinorPoly : MvPolynomial (InfinitePlace E × (Fin (2 * m) ⊕ Fin m) × Fin m) ℂ :=
    ∏ τ, variableMinor τ inr id ^ (2 * m)
  -- every variable of a minor in the rows `inr` has sign 1
  have h_supp : negMinorPoly ∈
      MvPolynomial.supported ℂ {p | realSigns E (homSigns (-1) (1 ⊕ᵥ -1)) p = 1} := by
    refine prod_mem fun τ _ ↦ pow_mem ?_ (2 * m)
    rw [variableMinor, det_apply']
    refine sum_mem fun σ _ ↦ mul_mem (intCast_mem _ _) (prod_mem fun k _ ↦ ?_)
    simp [pairSign]
  -- each `g` scales `negMinorPoly` by the `2m`-th powers of its determinants
  have h_scale (g : GInf E (-1 : Fin m → ℤˣ)) :
      linSubst (Fock.complexLinearPart (pairHomInf (s' := 1 ⊕ᵥ -1) (g⁻¹, 1))) negMinorPoly =
        (∏ τ, principalMinor (g τ) (fun k ↦ (-1 : Fin m → ℤˣ) k = -1) ^ (2 * m)) •
          negMinorPoly := by
    simp [negMinorPoly, linSubst_variableMinor (κ := -1) (elim_inr _ _) injective_id, smul_pow,
      prod_smul]
  let μ : ℂ := holMinorsPi (-1) (fun _ _ ↦ 3 * m) u
  have h_coeff : polyMatrixCoeff (-1) (1 ⊕ᵥ -1) 0 0 negMinorPoly u 1 =
      polyMatrixCoeff (-1) (1 ⊕ᵥ -1) 0 0 negMinorPoly 1 1 * μ * starRingEnd ℂ μ := by
    have h_three : (2 * m + m : ℤ) = 3 * m := by ring
    simpa [h_three] using polyMatrixCoeff_eq_holMinorsPi_mul_conj (-1) (1 ⊕ᵥ -1) negMinorPoly h_supp
      (ν := 0) (c := fun _ ↦ 2 * m) 0 0 (by simpa using h_scale) u
  -- `μ` is a product of powers of determinants of unitary matrices
  have h_unit : μ * starRingEnd ℂ μ = 1 := by
    simp [μ, holMinorsPi, holMinors, ← prod_mul_distrib, ← mul_zpow, Complex.mul_conj',
      GeneralLinearGroup.det_ne_zero]
  simpa [v, negMinorPoly, polyMatrixCoeff, mul_assoc, h_unit, Prod.mk_one_one] using h_coeff

/-- Let `E` be a CM field. For every positive `m`, even or odd, the carrier `φ° = carrierForm E m`
is not zero. It is the theta lift of the constant 1 from the definite group U(0, m) to U(S), S of
signature (2m, m). -/
lemma carrierForm_ne_zero {m : ℕ} [NeZero m] : carrierForm E m ≠ 0 := by
  -- If the lift vanished, `realConv_eq_zero_of_lift_eq_zero` would give `∫ ⟨v, Ω(u, 1) v⟩ du = 0`
  -- over the compact real group. But `⟨v, Ω(u, 1) v⟩ = ⟨v, v⟩` for all `u`, so the integrand is a
  -- nonzero constant.
  let v : PairFock E (-1 : Fin m → ℤˣ) (1 ⊕ᵥ -1 : Fin (2 * m) ⊕ Fin m → ℤˣ) :=
    Fock.polyVector _ (∏ τ : InfinitePlace E, variableMinor τ inr id ^ (2 * m))
  have hv_ne : v ≠ 0 := by simp [v, prod_eq_zero_iff, inr_injective, injective_id]
  have h_fockInner_const (u : GInf E (-1)) :
      Fock.fockInner v (realPairWeil 0 0 (u, 1) v) = Fock.fockInner v v :=
    fockInner_realPairWeil_variableMinor_pow_eq_self u
  have : CompactSpace (USign (-1 : Fin m → ℤˣ)) := by
    rw [show USign (-1 : Fin m → ℤˣ) = U 1 by ext; simp [mem_unitaryGroupOf_iff]]
    infer_instance
  intro h_lift_zero
  -- The modulus is trivial, so the finite part of the datum is the vacuum, which is sharp.
  have h_sharp := isSharp_vacuumDatum_of_mul_eq_one (𝔪 := unitModulus E)
    (S := (stdSpace E (Fin m)).neg) (F := 1)
    (signedSpace E (1 ⊕ᵥ -1 : Fin (2 * m) ⊕ Fin m → ℤˣ)) 1 (by simp) 0 (by subsingleton) (by simp)
    (by simp)
  have h_conv : realConv (fun u ↦ Fock.fockInner v (realPairWeil 0 0 (u, 1) v)) (fun _ ↦ 1) = 0 :=
    realConv_eq_zero_of_lift_eq_zero h_sharp v (by simp)
      (by simp [IsAutomorphic.mem_rapidFunctions, isAutomorphic_const]) (by simp [NeZero.pos])
      h_lift_zero 0 (by simp [h_fockInner_const])
  -- The integrand is the constant `⟨v, v⟩`, which is not zero.
  have h := congrFun h_conv 1
  simp [realConv, h_fockInner_const, eq_zero_of_modelInner_self.mt hv_ne] at h
  have : Measure.IsOpenPosMeasure (volume : Measure (GInf E (-1 : Fin m → ℤˣ))) := inferInstance
  exact measureReal_univ_ne_zero h

end CarrierProperties

end New.Rows
