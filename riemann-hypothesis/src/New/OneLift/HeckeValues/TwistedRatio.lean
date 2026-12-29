module

public import Lib.SiegelWeil.Tower.FiniteTateIntegral
public import New.Determinant.Twist.FitTwists
import Lib.PadicComparison.Descent.TestCategory

/-!
# The algebraic part as a Hecke L-value, and products of L-values of twists

Let `p = (ν, z)` be a critical pair and `ϑ` a tame character of modulus `Q`. For the statements on
`algPart` and `integralAlgebraicPart` assume `z ≥ 2` and fix an index set with `2 z` elements
(`New.Data.CriticalPair.HasLiftRank`). The number `New.Data.CriticalPair.algPart` is the normalised
squared norm of the lift `New.Data.CriticalPair.trivialLift` of `ν ϑ`. It is positive and equals a
constant independent of `ϑ` times an `L`-value of `(ν ϑ)⁻¹`, so the ratio of the absolute values of
the twisted and untwisted `L`-values, which is nonzero, is a ratio of values of `algPart`.

## Main definitions and results

* `New.Data.CriticalPair.algPart_pos`, `New.Data.CriticalPair.exists_ne_zero_algPart_eq_mul_L`: the
  number `New.Data.CriticalPair.algPart` is positive, and it is a nonzero constant independent of
  `ϑ` times an `L`-value of `(ν ϑ)⁻¹`.
* `New.Data.CriticalPair.ratio_eq_algPart_div`: the ratio `New.Data.CriticalPair.ratio` of the
  absolute values of twisted and untwisted `L`-values is a ratio of values of `algPart`.
* `New.Data.CriticalPair.exists_integralAlgebraicPart_eq_mul_L`,
  `New.Data.CriticalPair.ratio_eq_integralAlgebraicPart_div`: the same value and ratio for the
  multiple `New.Data.CriticalPair.integralAlgebraicPart`.
* `New.LValueData.formAction_trivialLift`: the finite group of rank one at the chosen places fixes
  the lift `New.LValueData.trivialLift`, a multiple of the theta lift of the constant function `1`.
* `New.Data.CriticalPair.lValueProd_eq_mul_prod_ratio_sq`: the product `New.Exchange.lValueProd` of
  squared L-values for the twist is the untwisted one times a power of the norm of `Q` and the
  squared ratios at `1, …, p.z`.

Notions from other files:
* `New.Data.CriticalPair`: a critical pair `p = (ν, z)`, of an integer `1 ≤ z ≤ D.t` and a character
  `ν` of U(1)(𝔸) of weight `-c` with `z ≤ c ≤ 4 D.b`, whose tame part is supported on the chosen
  places (`New.Data.IsChosen`).
* `New.Data.TameChar`: a character `ϑ` of U(1)(𝔸) of weight 0 with tame part supported on a finite
  set `Q` of places; `ϑ.normQ` is the product `N(Q)` of the norms of the places of `Q`.
* `New.AutChar.L`: `ν.L S` is the `L`-function of `x ↦ ν (x / x̄)` without the Euler factors at `S`
  and at the conjugates of the places of `S`, as an Euler product at real points `s > 1` and as
  its limit from the right at `s = 1`.
* `New.Data.CriticalPair.lValueData`: the data (`New.LValueData`) of the theta lift from U(1) to the
  definite `U(2 z)` for the character `ν ϑ`.
* `New.Data.CriticalPair.trivialLift`: the lift of `ν ϑ`, a nonzero multiple of the unscaled lift
  `New.LValueData.trivialLift`, which is the sum of the theta kernels over the classes of U(1).
* `New.Data.CriticalPair.algPart`: the number `‖φ‖ ^ 2 / N(Q) ^ (2 z - 1)`, where `φ` is the lift of
  `ν ϑ`; `integralAlgebraicPart` is a multiple of it by a natural number that does not depend on
  `ϑ`.

## Relation to the literature

Known; see `Lib.SiegelWeil.RallisInner.SharpData` for sources.
-/

@[expose] public section

/-!
## The algebraic part as a multiple of a Hecke L-value

Fix an index set `n` with `2 z` elements, where `z ≥ 2` (`New.Data.CriticalPair.HasLiftRank`).
`TameChar.one` is the trivial character, with `Q = ∅`.
-/

namespace New.Data.CriticalPair

open Fintype

variable {P : Parameters} {D : Data P} {p : D.CriticalPair} {n : Type} [Fintype n] [DecidableEq n]
  (H : p.HasLiftRank n) (ϑ : D.TameChar)

/-- The unscaled lift `(lValueData H ϑ).trivialLift` of a tame character `ϑ` is the algebraic form
on the definite unitary group `U(n)` obtained from `ν ϑ` on U(1) as the sum of the theta kernels
over the classes of U(1). There is a constant `C ≠ 0` such that, for every `ϑ` of modulus `Q`, the
square of the norm of this lift is `C` times the `L`-value of `(ν ϑ)⁻¹` at `z`, away from the chosen
places, `Q` and their conjugates, times `N(Q) ^ (card n - 1)`. -/
lemma exists_norm_sq_trivialLift_eq_mul_L :
    ∃ C ≠ (0 : ℂ), ∀ ϑ : D.TameChar,
      (‖(lValueData H ϑ).trivialLift‖ : ℂ) ^ 2 =
        C * (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z *
          ϑ.normQ ^ (card n - 1) := by
  -- In `LValueData.inner_trivialLift_self_eq_L` the masses, the chosen places and the weight `κ`
  -- do not depend on `ϑ`.
  have h_card : 2 * p.z = card n := H.left.symm
  have hz : 1 < p.z := H.right
  let κ : NumberField.InfinitePlace D.E → ℕ → ℕ := (lValueData H .one).descentPair.columnCount
  let mass : ℂ := (stdSpace D.E n).quotMeasure.real ⊤ * (stdSpace D.E Unit).quotMeasure.real ⊤ /
    eulerProd (K := D.E) placeSign (card n / 2 : ℕ)
  let C : ℂ := mass * (∏ i : (j : Fin 2) × D.ChosenPlace j, ((D.chosenPlace i).q - 1) : ℕ) *
    hookNumber κ (rankAt fun _ ↦ n) * card (WeylIndex n κ)
  have h_mass : mass ≠ 0 := ((lValueData H .one).inner_trivialLift_self_eq_L h_card hz).left
  have hC : C ≠ 0 := by
    -- `card_pi` would split the positive number `card (WeylIndex n κ)` into a product.
    simp [C, h_mass, ne_of_gt, -card_pi, Finset.prod_eq_zero_iff, sub_eq_zero]
  refine ⟨C, hC, fun ϑ ↦ ?_⟩
  have h_inner : inner ℂ (lValueData H ϑ).trivialLift (lValueData H ϑ).trivialLift =
      C * (p.character * ϑ.toAutChar)⁻¹.L (lValueData H ϑ).places p.z *
        (∏ w : ϑ.Q, FinPlace.q w.val : ℕ) ^ (card n - 1) :=
    ((lValueData H ϑ).inner_trivialLift_self_eq_L h_card hz).right
  have h_places : (lValueData H ϑ).places = {w | D.IsChosen w} ∪ ϑ.Q := by
    simp [levelPlaces, range_chosenPlace]
  rw [← h_places, TameChar.normQ, ← ϑ.Q.prod_coe_sort]
  exact (inner_self_eq_norm_sq_to_K _).symm.trans h_inner

variable (p) in
/-- The factor `D.chosenGroupOrder * p.denomBound ^ 2` by which `integralAlgebraicPart` is a
multiple of `algPart` is nonzero in `ℂ`. Here `D.chosenGroupOrder` is the product of the orders of
the groups `GL (r t)` over the residue fields at the chosen places, and `p.denomBound` is a
denominator for the values of the lift. -/
lemma cast_chosenGroupOrder_mul_denomBound_sq_ne_zero :
    ((D.chosenGroupOrder * p.denomBound ^ 2 : ℕ) : ℂ) ≠ 0 := by
  simp [denomBound, NeZero.ne]

variable (p) in
/-- The scalar `P.vacuumScale D.towerExp ^ k * (star D.piMBar * P.jetScale D.towerExp) ^
p.rowLengthSum` is nonzero. It is the scalar by which `trivialLift` is a multiple of the unscaled
lift, for an index set with `k` elements. -/
lemma vacuumScale_pow_mul_pow_rowLengthSum_ne_zero (k : ℕ) :
    P.vacuumScale D.towerExp ^ k * (star (D.piMBar : ℂ) * P.jetScale D.towerExp) ^ p.rowLengthSum ≠
      0 := by
  simp

/-- The norm `ϑ.normQ = ∏ w ∈ ϑ.Q, w.q` of the modulus of a tame character `ϑ` is positive. -/
private lemma normQ_pos : 0 < ϑ.normQ :=
  Nat.pos_of_ne_zero (by simp [Finset.prod_eq_zero_iff, IsDedekindDomain.HeightOneSpectrum.ne_bot])

/-- Let `p = (ν, z)` be a critical pair and `H : p.HasLiftRank n` the hypothesis that the index set
`n` has `2 z` elements, with `z ≥ 2`. For a tame character `ϑ` of modulus `Q`, `algPart H ϑ` is the
algebraic part of the `L`-value of `(ν ϑ)⁻¹` at `z`, defined as `‖φ‖ ^ 2 / N(Q) ^ (card n - 1)`.
Here `φ = trivialLift H ϑ` is the scaled lift of `ν ϑ` to `U(n)`, and `N(Q)` is the product of the
norms of the places of `Q`. There is a constant `A ≠ 0` such that, for every `ϑ`, this number is `A`
times the `L`-value of `(ν ϑ)⁻¹` at `z`, without the Euler factors at the chosen places, the modulus
`Q` and their conjugates. -/
theorem exists_ne_zero_algPart_eq_mul_L :
    ∃ A ≠ (0 : ℂ), ∀ ϑ : D.TameChar,
      algPart H ϑ = A * (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q)
        p.z := by
  -- The constant is that of the unscaled lift times the squared absolute value of the scale.
  obtain ⟨C, hC, h_norm_sq⟩ := exists_norm_sq_trivialLift_eq_mul_L H
  let scale : ℂ := P.vacuumScale D.towerExp ^ card n * (star (D.piMBar : ℂ) * P.jetScale D.towerExp)
    ^ p.rowLengthSum
  have h_scale : scale ≠ 0 := p.vacuumScale_pow_mul_pow_rowLengthSum_ne_zero (card n)
  refine ⟨‖scale‖ ^ 2 * C, mul_ne_zero (by simpa using h_scale) hC, fun ϑ ↦ ?_⟩
  have h_level : (ϑ.normQ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (normQ_pos ϑ).ne'
  calc algPart H ϑ
      = ‖scale‖ ^ 2 * (‖(lValueData H ϑ).trivialLift‖ ^ 2 / ϑ.normQ ^ (card n - 1)) := by
        rw [algPart, trivialLift, norm_smul, Complex.ofReal_mul]
        ring
    _ = ‖scale‖ ^ 2 * C * (p.character * ϑ.toAutChar)⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) p.z := by
        rw [h_norm_sq, mul_div_cancel_right₀ _ (pow_ne_zero _ h_level), ← mul_assoc]

/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2` and `ϑ` a tame character. The lift
`trivialLift H ϑ` of the character `ν ϑ`, from U(1) to the definite `U(2 z)`, is nonzero. -/
@[simp]
lemma trivialLift_ne_zero : trivialLift H ϑ ≠ 0 := by
  obtain ⟨A, hA, h_value⟩ := exists_ne_zero_algPart_eq_mul_L H
  -- The normalized squared norm is a nonzero multiple of a nonzero L-value.
  have h_ne : algPart H ϑ ≠ 0 := by
    rw [h_value]
    exact mul_ne_zero hA (by simpa [-mul_inv_rev] using p.L_mul_zpow_inv_ne_zero ϑ 1)
  intro h_zero
  exact h_ne (by simp [algPart, h_zero])

open scoped ComplexOrder in
/-- Let `p = (ν, z)` be a critical pair and `H` the hypothesis that the index set `n` has `2 z`
elements, with `z ≥ 2`, and let `ϑ` be a tame character. The algebraic part `algPart H
ϑ = ‖trivialLift H ϑ‖ ^ 2 / N(Q) ^ (card n - 1)` is a positive real number. -/
lemma algPart_pos : 0 < algPart H ϑ := by
  have h_norm : 0 < ‖trivialLift H ϑ‖ := norm_pos_iff.2 (trivialLift_ne_zero H ϑ)
  have h_level : 0 < ϑ.normQ := normQ_pos ϑ
  rw [algPart]
  exact_mod_cast (show (0 : ℝ) < ‖trivialLift H ϑ‖ ^ 2 / ϑ.normQ ^ (card n - 1) by positivity)

open scoped ComplexOrder in
/-- The sign in `p.ratio ϑ` is the default `1`, so this is the ratio of the absolute values of the
`L`-values at `z` of `(ν ϑ)⁻¹` and of `ν⁻¹`. It is equal to the algebraic part `algPart H
ϑ = ‖trivialLift H ϑ‖ ^ 2 / N(Q) ^ (card n - 1)`, the normalised squared norm of the lift of `ν ϑ`,
divided by the same number for the trivial character. -/
theorem ratio_eq_algPart_div :
    p.ratio ϑ = algPart H ϑ / algPart H TameChar.one := by
  obtain ⟨A, hA_ne, h_value⟩ := exists_ne_zero_algPart_eq_mul_L H
  have h_div : algPart H ϑ / algPart H TameChar.one =
      (p.character * ϑ.toAutChar)⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) p.z / p.character⁻¹.L
        {w | D.IsChosen w} p.z := by
    rw [h_value ϑ, h_value TameChar.one, mul_div_mul_left _ _ hA_ne]
    simp [toAutChar_one_and_toTwist_one_and_Q_one]
  -- The quotient is a positive real number, so it is equal to its norm.
  calc p.ratio ϑ = ‖algPart H ϑ / algPart H TameChar.one‖ := by
        rw [h_div]
        simp [ratio]
    _ = algPart H ϑ / algPart H TameChar.one :=
        Complex.norm_of_nonneg' (div_pos (algPart_pos H ϑ) (algPart_pos H TameChar.one)).le

open scoped ComplexOrder in
/-- Let `p = (ν, z)` be a critical pair with `z ≥ 2` and `ϑ` a tame character. The number
`integralAlgebraicPart H ϑ`, a natural multiple of the normalised squared norm of the lift of `ν ϑ`,
is nonzero. -/
@[simp]
lemma integralAlgebraicPart_ne_zero :
    integralAlgebraicPart H ϑ ≠ 0 := by
  rw [integralAlgebraicPart]
  exact mul_ne_zero p.cast_chosenGroupOrder_mul_denomBound_sq_ne_zero (algPart_pos H ϑ).ne'

/-- There is a constant `A ≠ 0` such that, for every tame character `ϑ`, `integralAlgebraicPart H ϑ`
is `A` times the `L`-function of `(ν ϑ)⁻¹` at `z`, without the Euler factors at the chosen places
(`New.Data.IsChosen`), the places of the modulus `ϑ.Q` and their conjugates. -/
lemma exists_integralAlgebraicPart_eq_mul_L :
    ∃ A ≠ (0 : ℂ), ∀ ϑ : D.TameChar,
      integralAlgebraicPart H ϑ =
        A * (p.character * ϑ.toAutChar)⁻¹.L ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) p.z := by
  obtain ⟨A, hA, h_value⟩ := exists_ne_zero_algPart_eq_mul_L H
  let N : ℂ := (D.chosenGroupOrder * p.denomBound ^ 2 : ℕ)
  refine ⟨N * A, mul_ne_zero p.cast_chosenGroupOrder_mul_denomBound_sq_ne_zero hA, fun ϑ ↦ ?_⟩
  rw [integralAlgebraicPart, h_value ϑ, mul_assoc]

/-- Let `p = (ν, z)` be a critical pair, `H : p.HasLiftRank n` and `ϑ` a tame character. The ratio
`p.ratio ϑ` of the absolute values of the `L`-values at `z` of `(ν ϑ)⁻¹` and of `ν⁻¹` equals
`integralAlgebraicPart H ϑ / integralAlgebraicPart H TameChar.one`. -/
lemma ratio_eq_integralAlgebraicPart_div :
    p.ratio ϑ = integralAlgebraicPart H ϑ / integralAlgebraicPart H TameChar.one := by
  rw [ratio_eq_algPart_div H, integralAlgebraicPart, integralAlgebraicPart,
    mul_div_mul_left _ _ p.cast_chosenGroupOrder_mul_denomBound_sq_ne_zero]

end New.Data.CriticalPair

namespace New

section

variable {E m : Type} [Field E] [CMType E] [WeilData E] [Fintype m] [DecidableEq m]
  (X : LValueData E m)

/-- Let `X` be data for the lift from U(1) to the definite unitary group on `m`, with descent pair
`X.descentPair` (the line, the group on `m` and the character of `X`). The product `ChosenGL Unit`
of the groups `GL₁` over the residue fields at the chosen places, which acts on algebraic forms by
`formAction`, fixes `X.trivialLift`, a multiple of the theta lift of the constant function `1`. -/
lemma LValueData.formAction_trivialLift (s : X.descentPair.ChosenGL Unit) :
    X.descentPair.formAction s X.trivialLift = X.trivialLift := by
  -- The group fixes the constant `1` and commutes with the theta lift.
  have h_fix : X.descentPair.W.formRep (typeKernel 0 X.descentPair.signs)
    (liftResidue s : stdLevel E Unit)
      X.constForm = X.constForm := rfl
  rw [X.trivialLift_eq_smul_thetaLift, map_smul,
    ← X.descentPair.thetaLift_formRep X.fitsParams_descentPair _ (reduceFamily_liftResidue s),
      h_fix]

end

end New

/-! ## Products of squared L-values of a twist -/

namespace New.Data

open Finset Exchange

variable {P : Parameters} {D : Data P}

/-- No place of the modulus `Q` of a tame character `ϑ` is a chosen place. -/
lemma TameChar.disjoint_isChosen_Q (ϑ : D.TameChar) :
    Disjoint {w : FinPlace D.E | D.IsChosen w} (ϑ.Q : Set (FinPlace D.E)) := by
  refine Set.disjoint_right.2 fun w hw ↦ ?_
  exact (D.normQ_mem_and_notMem_of_mem_Q ϑ (Or.inl hw)).right.left

namespace CriticalPair

variable (p : D.CriticalPair) (s : ℤˣ) (ϑ : D.TameChar)

/-- For `1 ≤ z ≤ p.z`, the squared absolute value of the twisted `L`-value at `z` equals the
squared absolute value of the untwisted `L`-value times the square of
`(p.lowerPoint z).ratio ϑ s`. -/
private lemma norm_sq_L_eq_mul_ratio_lowerPoint_sq {z : ℕ} (hz : z ∈ Icc 1 p.z) :
    (‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) z‖ : ℂ) ^ 2 =
      ‖p.character⁻¹.L {w | D.IsChosen w} z‖ ^ 2 * (p.lowerPoint z).ratio ϑ s ^ 2 := by
  -- As the ratio is not zero, neither is its denominator.
  have h_ratio : (p.lowerPoint z).ratio ϑ s ≠ 0 := (p.lowerPoint z).ratio_ne_zero ϑ s
  rw [p.ratio_lowerPoint s ϑ hz] at h_ratio ⊢
  rw [← mul_pow, mul_div_cancel₀ _ (div_ne_zero_iff.1 h_ratio).right]

/-- Let `p` be a pair with character `ν`, let `ϑ` be a tame character of modulus `Q` and `s` a sign.
Recall `lValueProd S χ e = ∏_{w ∈ S} q_w ^ e ^ 2 * ∏_{1 ≤ z ≤ e} |L^S(z, χ)| ^ 2`. This product up
to `p.z` for `(ν ϑ ^ s)⁻¹`, away from the chosen places and `Q`, equals a product of three factors.
The first is `ϑ.normQ ^ p.z ^ 2`. The second is the product for `ν⁻¹`, away from the chosen places.
The third is the product of the squares of the ratios `|L(z, (ν ϑ ^ s)⁻¹)| / |L(z, ν⁻¹)|` of the
pairs `p.lowerPoint z = (ν, z)` for `1 ≤ z ≤ p.z`. -/
lemma lValueProd_eq_mul_prod_ratio_sq :
    lValueProd ({w : FinPlace D.E | D.IsChosen w} ∪ ϑ.Q) (p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹ p.z
      =
      ϑ.normQ ^ p.z ^ 2 *
        (lValueProd {w : FinPlace D.E | D.IsChosen w} p.character⁻¹ p.z *
          ∏ z ∈ Icc 1 p.z, (p.lowerPoint z).ratio ϑ s ^ 2) := by
  have h_norm : ∏ᶠ w ∈ {w | D.IsChosen w} ∪ (ϑ.Q : Set (FinPlace D.E)), FinPlace.q w =
      (∏ᶠ w ∈ {w | D.IsChosen w}, FinPlace.q w) * ϑ.normQ := by
    rw [finprod_mem_union ϑ.disjoint_isChosen_Q D.finite_isChosen ϑ.Q.finite_toSet,
      finprod_mem_coe_finset]
  have h_factor (z : ℕ) (hz : z ∈ Icc 1 p.z) :
      (‖(p.character * ϑ.toAutChar ^ (s : ℤ))⁻¹.L ({w | D.IsChosen w} ∪ ϑ.Q) z‖ : ℂ) ^ 2 =
        ‖p.character⁻¹.L {w | D.IsChosen w} z‖ ^ 2 * (p.lowerPoint z).ratio ϑ s ^ 2 :=
    p.norm_sq_L_eq_mul_ratio_lowerPoint_sq s ϑ hz
  rw [lValueProd, lValueProd, h_norm]
  push_cast [prod_congr rfl h_factor, prod_mul_distrib]
  ring

end CriticalPair

end New.Data
