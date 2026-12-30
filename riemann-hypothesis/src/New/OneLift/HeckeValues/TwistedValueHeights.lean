module

public import New.OneLift.HeckeValues.TwistedSeesaw
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
public import New.OneLift.HeckeValues.TwistedRatio
public import New.UpperBound.Size.PrimeMeasures
import New.Congruences.GaloisRepresentations.SelmerHypotheses
import New.Derivatives.Sharpness.BoundAttained
import New.UpperBound.Size.Estimates

/-!
# Heights of ratios of twisted to untwisted Hecke values via rank-one theta lifts

This file bounds the heights of inverse ratios of twisted to untwisted Hecke values along a family
`θ` with `New.Data.IsRegularFamily`, combining the seesaw test-form pairing with the denominator
bound for projections to the line of a rank-one lift. Here `TauCeti.PrimePadicIso.HeightLe y c`
says that the family `y ι`, one number for each `ι : ℂ ≃ ℚ̄_ℓ`, has height at most `c`.

The twisted class sums, integrality bounds, seesaw pairing, and test-form construction
(`New.exists_norm_le_norm_twisted_classSum`, `New.Data.pointForm_mem_integralForms`,
`New.Data.CriticalPair.trivialLiftClassSum`, `New.Data.inner_pointForm_kernelForm`,
`New.Data.isTestForm_trivialLiftClassSum_pointForm`, and
`New.Data.exists_isTestForm_inner_kernelForm_eq`) live in `New.OneLift.HeckeValues.TwistedSeesaw`
and are re-exported here.

## Main definitions and results

* `New.Data.exists_isTestForm_le_norm_inner_trivialLift`: at every prime `l` coprime to `ϑ.normQ` of
  a twist `ϑ`, some test form has a pairing of small valuation with the lift
  `New.Data.CriticalPair.trivialLift` of a main pair.
* `New.Data.heightLe_inv_ratio_mainPairHeightBound`: the inverse ratios of a main pair have height
  at most `mainPairHeightBound`.
* `New.Data.exists_heckeValueProd_eq_mul_prod_ratio`: the quotient of the Hecke values
  `New.Data.heckeValueProd j` at a twist and at `1` as a product of ratios of L-values.
* `New.Data.heightLe_inv_heckeValueProd_div_of_mainPair`: a common height bound for the main
  pairs gives a height bound for the inverse quotient.

Notions from other files:
* `New.Data.CriticalPair`: An integer 1 ≤ z ≤ t and a character ν of U(1)(𝔸) of weight −c,
  z ≤ c(v) ≤ 4b, with tame part supported on the chosen places.
* `New.Data.CriticalPair.integralAlgebraicPart`: The product of
  `n_L = chosenGroupOrder * denomBound ^ 2` and the algebraic part `‖φ‖² / N(Q) ^ (2 z - 1)`
  (`New.Data.CriticalPair.algPart`); the first factor of `n_L` clears the orders of automorphism
  groups, the second the denominators of `φ`.
* `New.Data.CriticalPair.ratio`: The ratio |L(z, (νϑ^s)⁻¹)| / |L(z, ν⁻¹)| for a sign s (by default
  1), without the Euler factors at the level.

The data `D` over the parameters `P` supply the CM field `D.E`, with `f` infinite places and
`D.towerExp` its index in the tower over `K = ℚ(i√d)`, the natural numbers `m`, `k`, `r`, `t`, `M`
and `a`, and the reals `b`, `x`, `x₁` of the bounds. Here `M ^ f` is the norm of the product of the
chosen places, `x` the length of the prime sum, `denominatorBudget = f a log³ b / (m k)` and
`directionAmount` the sum over the infinite places `σ` of `jetSize (κ σ) - primeSum (κ σ) σ`, where
`κ = D.weight`, `jetSize` is the size of a derivative and `primeSum` measures its guaranteed
divisibility.

`P.vacuumScale D.towerExp` scales the vacuum of rank one to integral values, `P.jetScale D.towerExp`
scales Taylor series of theta functions, `modKernel` is the theta kernel given by a function on
matrices modulo an ideal and a polynomial, and `p.rowLengthSum` is `∑ τ, (p.negWeight τ - p.z)`.

## Relation to the literature

Norms of lifts of Hecke characters as L-values, their divisibility via congruences, and divisibility
at inert primes are known from the literature. Related work: Prasanna, Integrality of a ratio of
Petersson norms, 2006; Coates–Liang–Sujatha, Tate–Shafarevich group for elliptic curves with CM II,
2010 (after Katz, 1977); Y.-S. Lee, Hida family of theta lift from U(1) to definite U(2), 2024.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Matrix Fintype Real Finset IsUltrametricDist Rows LValueData Submodule CriticalPair Exchange
  AutChar

variable {P : Parameters} {D : Data P}

/-- The theta kernel `modKernel` of the datum given by a function `Ψ` modulo `𝔪` and a polynomial
`Q`, with the characters `a` and `b` that twist the action, is multiplied at `(g, h)` by
`ψ (det g)` when `b`, the character of the first group, is divided by `ψ`. -/
lemma modKernel_div_apply {E r n : Type} [Field E] [CMType E] [WeilData E] [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] {s : r → ℤˣ} {s' : n → ℤˣ} (S : Space E r s)
    (T : Space E n s') (a b ψ : AutChar E) (𝔪 : Modulus E) (Ψ : Matrix n r 𝔪.ResidueRing → ℂ)
    (Q : MvPolynomial (NumberField.InfinitePlace E × n × r) ℂ) (g : G E s) (h : G E s') :
    modKernel S T a (b / ψ) 𝔪 Ψ Q g h = ψ.val g.det * modKernel S T a b 𝔪 Ψ Q g h := by
  conv_lhs => rw [div_eq_mul_inv, ← mul_one a, modKernel_twist]
  congr 1
  simp

/-- For a ring homomorphism `ι : E →+* F` from a division ring into a normed division ring and
`ρ ≠ 0`, the bound `‖ι (V * ρ)‖ * a ≤ ‖ι y‖` is equivalent to `‖ι V‖ * a ≤ ‖ι (y / ρ)‖`. -/
lemma norm_map_mul_le_iff_le_div {E F : Type*} [DivisionRing E] [NormedDivisionRing F]
    (ι : E →+* F) {V y ρ : E} {a : ℝ} (hρ : ρ ≠ 0) :
    ‖ι (V * ρ)‖ * a ≤ ‖ι y‖ ↔ ‖ι V‖ * a ≤ ‖ι (y / ρ)‖ := by
  have h_pos : 0 < ‖ι ρ‖ := norm_pos_iff.2 ((map_ne_zero ι).2 hρ)
  rw [map_mul, map_div₀, norm_mul, norm_div, le_div_iff₀ h_pos, mul_right_comm]

/-- Let `χ` run over the finite group `tameChars` of characters of `U(1)(𝔸)` of weight zero whose
tame part is trivial off the chosen places. Let the critical pairs `q₁ χ` and `q₃ χ` have empty row
(`HasEmptyRow`) on `n` and on `Fin 4`. Some geometric mean `L` over `χ` of the products of their
untwisted values `integralAlgebraicPart` is not zero, and its conjugates have size at most
`exp (x ^ 34) ^ 2`. -/
lemma exists_root_prod_integralAlgebraicPart {n : Type} [Fintype n] [DecidableEq n]
    [Fintype (tameChars D.finite_isChosen.toFinset)]
    {q₁ q₃ : tameChars D.finite_isChosen.toFinset → D.CriticalPair}
    (hq₁ : ∀ χ : tameChars D.finite_isChosen.toFinset, (q₁ χ).HasEmptyRow n)
    (hq₃ : ∀ χ : tameChars D.finite_isChosen.toFinset, (q₃ χ).HasEmptyRow (Fin 4)) :
    ∃ L : ℂ, L ≠ 0 ∧
      L ^ card (tameChars D.finite_isChosen.toFinset) =
        ∏ χ : tameChars D.finite_isChosen.toFinset,
          (q₃ χ).integralAlgebraicPart (hq₃ χ).hasLiftRank .one *
            (q₁ χ).integralAlgebraicPart (hq₁ χ).hasLiftRank .one ∧
      ∀ σ : ℂ ≃+* ℂ, ‖σ L‖ ≤ exp (D.x ^ 34) ^ 2 := by
  obtain ⟨L, hL_pow⟩ : ∃ L : ℂ, L ^ card (tameChars D.finite_isChosen.toFinset) =
      ∏ χ, (q₃ χ).integralAlgebraicPart (hq₃ χ).hasLiftRank .one *
        (q₁ χ).integralAlgebraicPart (hq₁ χ).hasLiftRank .one :=
    IsAlgClosed.exists_pow_nat_eq _ card_pos
  have h_pow_ne : L ^ card (tameChars D.finite_isChosen.toFinset) ≠ 0 := by
    simp [hL_pow, prod_eq_zero_iff]
  refine ⟨L, ne_zero_pow card_ne_zero h_pow_ne, hL_pow, fun σ ↦ ?_⟩
  -- By the pigeonhole principle `‖σ L‖` is bounded by a product of values at two characters.
  obtain ⟨φ, χ, -, h_le : ‖σ L‖ ≤
      ‖σ ((q₃ φ).integralAlgebraicPart (hq₃ φ).hasLiftRank .one *
        (q₁ χ).integralAlgebraicPart (hq₁ χ).hasLiftRank .one)‖⟩ :=
    exists_mul_eq_norm_map_le_norm_map_mul (RingHom.ofClass σ : ℂ →+* ℂ) (congrArg (fun z : ℂ ↦ ‖σ z‖) hL_pow).le 1
  grw [h_le, map_mul, norm_mul, norm_map_integralAlgebraicPart_le (hq₃ φ),
    norm_map_integralAlgebraicPart_le (hq₁ χ), sq]

/-- A form with small pairing. Let `1 ≤ j ≤ m`, let `p` be a main pair for `j` (`IsMainPair`) and
`q₂ = (ν₂, 2)` a pair with empty row on `Fin 4`. There is a number `c₀ ≠ 0` whose conjugates have
size at most `exp (f m b / k + 3 x ^ 34)` such that, for every prime `l`, every embedding
`ιₚ : ℂ → ℂ_l` (`PadicPlace l`) and every twist `ϑ` with modulus prime to `l`, some test form `Ξ` on
`U(2 p.z)` has `v ⟪Ξ, φ⟫ ≤ v(c₀ · q₂.ratio ϑ) + localPrimeSumTotal l`. Here `φ` is the normalised
lift of the character of `p` times `ϑ`, `q₂.ratio ϑ = |L(2, (ν₂ ϑ)⁻¹)| / |L(2, ν₂⁻¹)|` without the
Euler factors at the level, `localPrimeSumTotal l` is the exponent of `l` that is forced on
derivatives of order `D.weight`, summed over the infinite places, and the valuation `v` of `ιₚ` is
written with norms. -/
theorem exists_isTestForm_le_norm_inner_trivialLift {j : D.LiftIndex} {p q₂ : D.CriticalPair}
    (hp : p.IsMainPair j) (hq₂ : q₂.HasEmptyRow (Fin 4)) :
    ∃ c₀ : ℂ, c₀ ≠ 0 ∧
      (∀ σ : ℂ ≃+* ℂ, ‖σ c₀‖ ≤ exp (D.f * D.m / D.k * D.b + 3 * D.x ^ 34)) ∧
      ∀ (l : ℕ) [Fact l.Prime] [PadicPlace l] (ϑ : D.Twist), l.Coprime ϑ.normQ →
        ∃ Ξ : (lValueData hp.hasLiftRank ϑ).descentPair.FormV,
          (lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm l Ξ ∧
          ‖ιₚ (c₀ * q₂.ratio ϑ)‖ * (l : ℝ) ^ (-D.localPrimeSumTotal l) ≤
            ‖ιₚ (inner ℂ Ξ (CriticalPair.trivialLift hp.hasLiftRank ϑ))‖ := by
  -- Split the `2 z` indices of `p` into blocks of sizes 12 (the derivative), 4 (the twist), 4 and
  -- `2 z - 20` (the two factors of a character `ψ` of the classes of `U(1)`). A test form built on
  -- these blocks pairs with `trivialLift` to a sum of derivatives on the first block, weighted by
  -- `ψ`, times values of pairs with empty row on the other three. `c₀` is the product of the
  -- number `t` of `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff`, the untwisted value `L_twist`
  -- of the second block and the geometric mean `L` of the values of the last two blocks.
  let fin : Fintype (tameChars D.finite_isChosen.toFinset) := ofFinite _
  have h_large : 10000 ≤ D.m := D.ten_thousand_le_m
  have h_free : ∀ g : Gf D.E Unit, classAut stdRatPoints D.chosenLevel g = ⊥ :=
    D.classAut_eq_bot_of_le_chosenLevel le_rfl (card_unit.trans_le D.nat_le_of_hasLogBound)
  obtain ⟨hz_gt : D.m < p.z, hz_le : p.z ≤ D.r⟩ := hp.z_mem
  -- Pairs with empty row for the last two blocks, one over every tame character.
  have h_card : card (Fin (2 * p.z - 20)) = 2 * (p.z - 10) := by
    rw [Fintype.card_fin]
    lia
  have h_card_le : card (Fin (2 * p.z - 20)) ≤ D.t := by
    rw [h_card, Data.t]
    lia
  have h_four_le : card (Fin 4) ≤ D.t := (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound
  have exists_last (χ : tameChars D.finite_isChosen.toFinset) : ∃ q : D.CriticalPair,
      (rankTwist q.character (Fin (2 * p.z - 20)) = χ.val.1 ∧ q.tamePart = χ.val.2) ∧
        q.HasEmptyRow (Fin (2 * p.z - 20)) :=
    D.exists_hasEmptyRow (Fin (2 * p.z - 20)) (by lia)
      (h_card_le.trans (Nat.le_mul_of_pos_left _ (by decide))) ⟨p.z - 10, h_card⟩ χ
  have exists_third (χ : tameChars D.finite_isChosen.toFinset) : ∃ q : D.CriticalPair,
      (rankTwist q.character (Fin 4) = χ.val.1 ∧ q.tamePart = χ.val.2) ∧ q.HasEmptyRow (Fin 4) :=
    D.exists_hasEmptyRow (Fin 4) (by simp)
      (h_four_le.trans (Nat.le_mul_of_pos_left _ (by decide))) (by simp) χ
  choose q₁ hχ₁ hq₁ using exists_last
  choose q₃ hχ₃ hq₃ using exists_third
  -- The jet degrees `p.negWeight τ - p.z` of `p` lie in the range where
  -- `exists_rpow_neg_localPrimeSumTotal_le_norm_coeff` applies.
  obtain ⟨t, ht_ne, ht, h_depth⟩ := D.exists_rpow_neg_localPrimeSumTotal_le_norm_coeff
    (fun τ ↦ p.negWeight τ - p.z)
    fun τ ↦ Set.mem_Icc.1 (hp.negWeight_sub_z_mem_Icc τ)
  obtain ⟨L, hL_ne, hL_pow, hL_le⟩ := exists_root_prod_integralAlgebraicPart hq₁ hq₃
  let L_twist : ℂ := q₂.integralAlgebraicPart hq₂.2 .one
  refine ⟨t * L_twist * L, by simp [L_twist, ht_ne, hL_ne], fun σ ↦ ?_, ?_⟩
  · calc ‖σ (t * L_twist * L)‖ = ‖σ t‖ * ‖σ L_twist‖ * ‖σ L‖ := by
          simp only [map_mul, norm_mul]
      _ ≤ exp (D.f * D.m / D.k * D.b) * exp (D.x ^ 34) * exp (D.x ^ 34) ^ 2 := by
          gcongr
          exacts [ht σ, norm_map_integralAlgebraicPart_le hq₂ σ, hL_le σ]
      _ = exp (D.f * D.m / D.k * D.b + 3 * D.x ^ 34) := by
          simp only [sq, ← exp_add]
          ring_nf
  intro l _ _ ϑ hl
  let N : ℕ := Nat.card (StdClasses (n := Unit) D.chosenLevel)
  -- On the first block `h_depth` gives a point `x₀` and a monomial `α`; `s` is their kernel.
  let χ₀ : AutChar D.E :=
    (lValueData hp.hasLiftRank ϑ).descentPair.charV / (lValueData hq₂.2 ϑ).descentPair.charV
  obtain ⟨α, x₀, hα, h_coeff⟩ :=
    h_depth (D.twistModulus ϑ 1 false)
      (pow_one D.piM ▸ D.ideal_untwistedModulus_eq_span (c := 1)) l
  let s (g : Gf D.E Unit) : ℂ :=
    modKernel (stdSpace ..) (stdSpace ..) 1 χ₀ _ (Pi.single x₀ 1) (.monomial α 1) (1, g) 1
  -- Averaging: a character `ψ` whose twisted mean of `s` is as large as `s 1`, and a
  -- factorisation `ψ = ψ₃ ψ₁` whose product of values is as large as `L`.
  have h_chosen (i : (D.levelPlaces ϑ).ChosenIndex) :
      (D.levelPlaces ϑ).chosenPlace i ∈ D.finite_isChosen.toFinset :=
    D.finite_isChosen.mem_toFinset.2 (D.isChosen_levelPlaces_chosenPlace ϑ i)
  obtain ⟨z, ψ, h_avg⟩ := exists_norm_le_norm_twisted_classSum (D.levelPlaces ϑ).chosenPlace _
    h_chosen ιₚ s le_rfl le_rfl h_free
  obtain ⟨ψ₃, ψ₁, hψ, hL_l⟩ :=
    exists_mul_eq_norm_map_le_norm_map_mul ιₚ (congrArg (fun z : ℂ ↦ ‖ιₚ z‖) hL_pow).le ψ
  -- The characters of the four blocks multiply to that of the lift data of `p`, as `ψ = ψ₃ ψ₁`.
  obtain ⟨Ξ, h_pair, h_test⟩ := exists_isTestForm_inner_kernelForm_eq (hq₁ ψ₁) hq₂ (hq₃ ψ₃)
    (χ := χ₀ / ψ.val.1) hp ϑ hl x₀ hα
    (by simp [χ₀, DescentPair.charV, ← hψ, hχ₁, hχ₃, toAutChar_one_and_toTwist_one_and_Q_one,
      div_div, mul_assoc])
  refine ⟨Ξ, h_test, ?_⟩
  have hN : stdClassSum (lValueData hp.hasLiftRank ϑ).chosenLevel 1 = (N : ℂ) := by
    rw [show (lValueData hp.hasLiftRank ϑ).chosenLevel = D.chosenLevel from rfl]
    simp [classSum, h_free, N, ↓ finsum_eq_sum_of_fintype]
    rfl
  -- The scaled Taylor coefficient bounded below in `h_coeff` is `s 1` times the scalar `c`.
  let c : ℂ := P.vacuumScale D.towerExp ^ 12 / t * (∏ τ, (p.negWeight τ - p.z).factorial :) *
    ((starRingEnd ℂ D.piMBar.1.1 * P.jetScale D.towerExp) ^ α.degree / α.prod fun _ k ↦
      (k.factorial : ℂ))
  have h_lower : (l : ℝ) ^ (-D.localPrimeSumTotal l) ≤ ‖ιₚ c‖ * ‖ιₚ (s 1)‖ := by
    rw [← norm_mul, ← map_mul]
    refine h_coeff.trans_eq (congrArg (‖ιₚ ·‖) ?_)
    have h_vac0 :
        (Fock.vacVector (ε := realSigns D.E (homSigns (1 : Unit → ℤˣ) (1 : Fin 12 → ℤˣ))) :
          _ → ℂ) 0 = 1 := by
      simp [Fock.realVac]
    simp only [c, s, MvPowerSeries.coeff_apply, Space.jetSeries_apply, modKernel, pairTheta,
      modDatum, Prod.mk_one_one, map_one, one_apply_eq_self, Space.integrated_integrated,
      h_vac0, one_smul, mul_assoc]
    rfl
  set W : ℂ := (q₃ ψ₃).integralAlgebraicPart (hq₃ ψ₃).2 .one * (q₁ ψ₁).integralAlgebraicPart
    (hq₁ ψ₁).2 .one
  set A : ℂ :=
    stdClassSum (lValueData hp.hasLiftRank ϑ).chosenLevel
        (fun g ↦ ψ.val.1.val (detFin 1 (g * z)) * s (g * z)) /
      stdClassSum (lValueData hp.hasLiftRank ϑ).chosenLevel 1
  -- By adjointness the pairing with `trivialLift` is the class sum of the pairings of `h_pair`,
  -- whose kernels are `ψ` times `s`. The factor `t` cancels the `/ t` of `c`, and dividing by
  -- `q₂.ratio` turns the twisted value `q₂.integralAlgebraicPart hq₂.2 ϑ` into the untwisted value
  -- `L_twist`.
  have h_inner : t * L_twist * W * (c * A) =
      N ^ 2 * inner ℂ Ξ (CriticalPair.trivialLift hp.hasLiftRank ϑ) / q₂.ratio ϑ := by
    let V : ℂ := P.vacuumScale D.towerExp
    let J : ℂ := (starRingEnd ℂ D.piMBar.1.1 * P.jetScale D.towerExp) ^ p.rowLengthSum
    let T : ℂ := (∏ τ, (p.negWeight τ - p.z).factorial :) / α.prod fun _ k ↦ (k.factorial : ℂ)
    let I : ℂ := inner ℂ Ξ (lValueData hp.hasLiftRank ϑ).trivialLift
    have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
    -- Each pairing with the kernel is a constant times `ψ (det g) * s g`; sum over the classes.
    have h_term (g : Gf D.E Unit) :
        inner ℂ Ξ ((lValueData hp.hasLiftRank ϑ).kernelForm g) * (N ^ 3 * V ^ (2 * p.z - 20 + 8)) =
          T * W * q₂.integralAlgebraicPart hq₂.2 ϑ * (ψ.val.1.val (detFin 1 g) * s g) := by
      rw [← hN, h_pair, modKernel_div_apply, mul_assoc (_ / _),
        mul_comm (integralAlgebraicPart (hq₁ ψ₁).2 _)]
      rfl
    have h_sum : I * (N ^ 3 * V ^ (2 * p.z - 20 + 8)) =
        T * W * q₂.integralAlgebraicPart hq₂.2 ϑ * (A * N) := by
      have h_adjoint : I = stdClassSum (lValueData hp.hasLiftRank ϑ).chosenLevel fun g ↦
          inner ℂ Ξ ((lValueData hp.hasLiftRank ϑ).kernelForm (g * z)) := by
        unfold I
        rw [trivialLift_eq_stdClassSum_translate _ z]
        exact map_classSum (innerSL ℂ Ξ) _
      rw [← hN, div_mul_cancel₀ _ (hN.trans_ne hN_ne), hN, h_adjoint, classSum_mul, mul_classSum]
      simp only [h_term]
    -- The scalars of `c` and of `trivialLift` agree up to `T / t` and a power of `V`.
    have h_c : c = V ^ 12 / t * T * J := by
      have h_degree : α.degree = p.rowLengthSum := by
        simp [α.degree_eq_sum, sum_prod_type, hα]
      simp only [c, V, T, J, h_degree]
      ring
    have h_lift : inner ℂ Ξ (CriticalPair.trivialLift hp.hasLiftRank ϑ) =
        V ^ 12 * V ^ (2 * p.z - 20 + 8) * J * I := by
      have h_card : card (RankOneIndex p.z) = 12 + (2 * p.z - 20 + 8) := by
        simp only [card_sum, Fintype.card_fin]
        ring
      rw [CriticalPair.trivialLift, inner_smul_right, h_card, pow_add]
      rfl
    have h_twist_ne : q₂.integralAlgebraicPart hq₂.2 ϑ ≠ 0 := by simp
    rw [ratio_eq_integralAlgebraicPart_div hq₂.2, h_lift, h_c, div_div_eq_mul_div,
      eq_div_iff h_twist_ne]
    apply mul_left_cancel₀ hN_ne
    linear_combination -(L_twist * V ^ 12 * J) * h_sum +
      N * L_twist * W * V ^ 12 * T * J * A * q₂.integralAlgebraicPart hq₂.2 ϑ *
        mul_inv_cancel₀ ht_ne
  rw [norm_map_mul_le_iff_le_div ιₚ (q₂.ratio_ne_zero ϑ 1)]
  calc ‖ιₚ (t * L_twist * L)‖ * (l : ℝ) ^ (-D.localPrimeSumTotal l)
      ≤ ‖ιₚ (t * L_twist)‖ * ‖ιₚ W‖ * (‖ιₚ c‖ * ‖ιₚ A‖) := by
        grw [map_mul, norm_mul, h_lower, hL_l, h_avg]
    _ = ‖ιₚ (N ^ 2 * inner ℂ Ξ (CriticalPair.trivialLift hp.hasLiftRank ϑ) / q₂.ratio ϑ)‖ := by
        simp only [← h_inner, map_mul, norm_mul]
    _ ≤ ‖ιₚ (inner ℂ Ξ (CriticalPair.trivialLift hp.hasLiftRank ϑ) / q₂.ratio ϑ)‖ := by
        -- the class number `N` is an integer
        rw [mul_div_assoc, ← Nat.cast_pow, map_mul, norm_mul, map_natCast]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one ..)

variable (D) in
/-- The main-pair height bound before absorbing the test multiplier and the ramified ratio
into the denominator budget. Each occurs twice, from conjugation and squaring respectively. -/
def mainPairHeightBound : ℝ :=
  2 * D.denominatorBudget + 2 * (D.f * D.m / D.k * D.b + 3 * D.x ^ 34) +
    2 * D.x₁ - D.directionAmount

/-- For a twist `ϑ`, test forms `Ξ`, `Ξ'` whose inner products with `φ = trivialLift h_rank ϑ`
have nonzero product, and any nonzero `ρ : ℂ`, the `ι`-adic norm of `(p.ratio ϑ)⁻¹` is at most
that of the four-factor product
`‖φ₁‖² * ⟪pr Ξ, pr Ξ'⟫ * ρ⁻¹ ^ 2 * (ρ² / (⟪Ξ, φ⟫ ⟪φ, Ξ'⟫))`, since the ratio differs from this
product by an integer power of `ϑ.normQ`. -/
private lemma norm_inv_ratio_le_four_factor {p : D.CriticalPair}
    (h_rank : p.HasLiftRank (RankOneIndex p.z)) (ϑ : D.Twist) (ι : PrimePadicIso)
    (Ξ Ξ' : (lValueData h_rank ϑ).descentPair.FormV)
    (h_ne : inner ℂ Ξ (CriticalPair.trivialLift h_rank ϑ) *
      inner ℂ (CriticalPair.trivialLift h_rank ϑ) Ξ' ≠ 0)
    {ρ : ℂ} (hρ : ρ ≠ 0) :
    ‖ι.iso (p.ratio ϑ)⁻¹‖ ≤
      ‖ι.iso ((‖CriticalPair.trivialLift h_rank .one‖ : ℂ) ^ 2 *
        inner ℂ ((ℂ ∙ CriticalPair.trivialLift h_rank ϑ).starProjection Ξ)
          ((ℂ ∙ CriticalPair.trivialLift h_rank ϑ).starProjection Ξ') *
        ρ⁻¹ ^ 2 * (ρ ^ 2 / (inner ℂ Ξ (CriticalPair.trivialLift h_rank ϑ) *
          inner ℂ (CriticalPair.trivialLift h_rank ϑ) Ξ')))‖ := by
  let φ := CriticalPair.trivialLift h_rank ϑ
  -- `‖φ‖²` is the product of the two pairings over the pairing of the projections.
  have h_norm : inner ℂ ((ℂ ∙ φ).starProjection Ξ) ((ℂ ∙ φ).starProjection Ξ') =
      inner ℂ Ξ φ * inner ℂ φ Ξ' / (‖φ‖ : ℂ) ^ 2 := by
    rw [inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.2 (starProjection_apply_mem ..), starProjection_singleton,
      inner_smul_right]
    simp [field]
  have h_four : (p.ratio ϑ)⁻¹ =
      (ϑ.normQ ^ (card (RankOneIndex p.z) - 1) : ℕ) *
        ((‖CriticalPair.trivialLift h_rank .one‖ : ℂ) ^ 2 *
          inner ℂ ((ℂ ∙ φ).starProjection Ξ) ((ℂ ∙ φ).starProjection Ξ') *
          ρ⁻¹ ^ 2 * (ρ ^ 2 / (inner ℂ Ξ φ * inner ℂ φ Ξ'))) := by
    have h_value : (p.ratio ϑ)⁻¹ =
        (ϑ.normQ ^ (card (RankOneIndex p.z) - 1) : ℕ) *
          ((‖CriticalPair.trivialLift h_rank .one‖ : ℂ) ^ 2 / (‖φ‖ : ℂ) ^ 2) := by
      have h_one : (TameChar.one : D.TameChar).normQ = 1 := by
        simp [TameChar.normQ, toAutChar_one_and_toTwist_one_and_Q_one]
      rw [ratio_eq_algPart_div h_rank, inv_div, algPart, algPart, h_one, Nat.cast_one, one_pow,
        div_one, div_div_eq_mul_div, Nat.cast_pow, mul_comm, mul_div_assoc]
    set pairings := inner ℂ Ξ φ * inner ℂ φ Ξ'
    have h_cancel (a b : ℂ) : a * (pairings / b) * ρ⁻¹ ^ 2 * (ρ ^ 2 / pairings) = a / b := by
      rw [inv_pow, div_eq_mul_inv (ρ ^ 2), mul_assoc _ (ρ ^ 2)⁻¹,
        inv_mul_cancel_left₀ (pow_ne_zero 2 hρ),
        ← mul_div_assoc, div_mul_eq_mul_div, mul_inv_cancel_right₀ h_ne]
    rw [h_value, h_norm, h_cancel]
  -- The power of `N(Q)` is an integer, so it has norm at most one.
  refine (congrArg (‖ι.iso ·‖) h_four).trans_le ?_
  rw [map_mul, norm_mul, map_natCast]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one ..)

/-- The twisted trivial lift `CriticalPair.trivialLift h_rank ((θ ι).powTwist j)` at `ι`. -/
private noncomputable abbrev twistedTrivialLift {p : D.CriticalPair}
    (h_rank : p.HasLiftRank (RankOneIndex p.z)) (θ : PrimePadicIso → D.MFoldTwist)
    (j : D.LiftIndex) (ι : PrimePadicIso) :
    (lValueData h_rank ((θ ι).powTwist j)).descentPair.FormV :=
  CriticalPair.trivialLift h_rank ((θ ι).powTwist j)

/-- For a regular family of twists `θ`, a main pair `p` for `j`, and test forms `Ξ`, `Ξ'` at each
`ι : PrimePadicIso`, the inner product of their orthogonal projections onto the line of
`twistedTrivialLift h_rank θ j ι` has height at most `D.denominatorBudget`. -/
private lemma heightLe_inner_starProjection_trivialLift {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.IsRegularFamily θ) {j : D.LiftIndex} {p : D.CriticalPair} (hp : p.IsMainPair j)
    (h_rank : p.HasLiftRank (RankOneIndex p.z))
    {Ξ Ξ' : ∀ ι : PrimePadicIso, (lValueData h_rank ((θ ι).powTwist j)).descentPair.FormV}
    (hΞ : ∀ ι, (lValueData h_rank ((θ ι).powTwist j)).descentPair.IsTestForm ι.prime (Ξ ι))
    (hΞ' : ∀ ι, (lValueData h_rank ((θ ι).powTwist j)).descentPair.IsTestForm ι.prime (Ξ' ι)) :
    HeightLe (fun ι ↦
        inner ℂ ((ℂ ∙ twistedTrivialLift h_rank θ j ι).starProjection (Ξ ι))
          ((ℂ ∙ twistedTrivialLift h_rank θ j ι).starProjection (Ξ' ι)))
      D.denominatorBudget := by
  obtain ⟨γ, hγ⟩ := hθ.exists_denominator_bound j
  refine .of_le hγ.sum_le fun ι ↦ ?_
  have h_line : (ℂ ∙ (lValueData h_rank ((θ ι).powTwist j)).trivialLift) =
      ℂ ∙ twistedTrivialLift h_rank θ j ι :=
    (span_singleton_smul_eq
      (left_ne_zero_of_smul (trivialLift_ne_zero h_rank .one)).isUnit _).symm
  simp only [← Submodule.starProjection_congr h_line]
  exact (hγ.hasDenominatorsLe ι).mainPair p hp (hΞ ι) (hΞ' ι)

/-- Let `θ` be a regular family of twists and `p = (ν, z)` a main pair for `j`. The inverse ratio
of the twisted to the untwisted absolute `L`-value, with the Euler factors at the level omitted,
has height at most `D.mainPairHeightBound`. The two test embeddings contribute the cost of the
multiplier twice, and squaring the ramified ratio contributes `2 * D.x₁`. -/
theorem heightLe_inv_ratio_mainPairHeightBound {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.IsRegularFamily θ) (j : D.LiftIndex) (p : D.CriticalPair) (hp : p.IsMainPair j) :
    HeightLe (fun ι : PrimePadicIso ↦ (p.ratio ((θ ι).powTwist j))⁻¹)
      D.mainPairHeightBound := by
  -- Up to a power of `N(Q)`, the inverse ratio is `‖φ₁‖² / ‖φ‖²` for the untwisted lift `φ₁` and
  -- the twisted lift `φ`. With test forms `Ξ`, `Ξ'` at `ι` and at its conjugate it is the product
  -- of four factors: `‖φ₁‖²`, `⟪pr Ξ, pr Ξ'⟫`, `1 / ρ²` and `ρ² / (⟪Ξ, φ⟫ ⟪φ, Ξ'⟫)`, where `pr`
  -- projects to the line of `φ` and `ρ = q₂.ratio`. Their heights add.
  have h_large : 10000 ≤ D.m := D.ten_thousand_le_m
  have h_rank : p.HasLiftRank (RankOneIndex p.z) := hp.hasLiftRank
  -- The pair `q₂` with empty row over `D.chiM` is ramified and gives the ratio `ρ`.
  have h_tame (w : FinPlace D.E) (hw : w ∉ D.finite_isChosen.toFinset) : D.chiMLocal w = 1 :=
    D.chiMLocal_eq_one_of_not_isChosen (by simpa using hw)
  have h_four_le : card (Fin 4) ≤ D.t := (Fintype.card_fin 4).trans_le D.nat_le_of_hasLogBound
  obtain ⟨q₂, hχ₂, hq₂⟩ := D.exists_hasEmptyRow (Fin 4) (by simp)
    (h_four_le.trans (Nat.le_mul_of_pos_left _ (by decide))) (by simp)
    ⟨(D.chiM, D.chiMLocal), D.chiM_hasWeight, h_tame⟩
  have h_ram : q₂.IsRamified := by
    simpa [CriticalPair.IsRamified, hχ₂] using
      D.chiMLocal_zpow_ne_one_iff_isChosen 1 one_ne_zero (by omega)
  obtain ⟨c₀, hc₀_ne, hc₀_small, h_test⟩ := exists_isTestForm_le_norm_inner_trivialLift hp hq₂
  let C : ℝ := D.f * D.m / D.k * D.b + 3 * D.x ^ 34
  let φ := twistedTrivialLift h_rank θ j
  let ρ (ι : PrimePadicIso) : ℂ := q₂.ratio ((θ ι).powTwist j)
  -- Multiply the bounds at `ι` and at its conjugate; `ρ` is real.
  have exists_tests (ι : PrimePadicIso) :
      ∃ Ξ Ξ', (lValueData h_rank ((θ ι).powTwist j)).descentPair.IsTestForm ι.prime Ξ ∧
        (lValueData h_rank ((θ ι).powTwist j)).descentPair.IsTestForm ι.prime Ξ' ∧
        ‖ι.iso (c₀ * star c₀ * ρ ι ^ 2)‖ * ((ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ^ 2 ≤
          ‖ι.iso (inner ℂ Ξ (φ ι) * inner ℂ (φ ι) Ξ')‖ := by
    obtain ⟨Ξ, hΞ, h_le⟩ := @h_test ι.prime _ ⟨complexToCp ι.iso⟩ ((θ ι).powTwist j) (hθ.coprime ι)
    obtain ⟨Ξ', hΞ', h_le'⟩ := @h_test ι.prime _ ⟨(complexToCp ι.iso).comp starRingAut.toRingHom⟩
      ((θ ι).powTwist j) (hθ.coprime ι)
    refine ⟨Ξ, Ξ', hΞ, hΞ', ?_⟩
    have h_mul : ‖ι.iso (c₀ * ρ ι)‖ * ι.prime ^ (-D.localPrimeSumTotal ι.prime) *
        (‖ι.iso (star c₀ * ρ ι)‖ * ι.prime ^ (-D.localPrimeSumTotal ι.prime)) ≤
        ‖ι.iso (inner ℂ Ξ (φ ι))‖ * ‖ι.iso (inner ℂ (φ ι) Ξ')‖ := by
      have h_star (ϑ' : D.TameChar) (s : ℤˣ) : starRingEnd ℂ (q₂.ratio ϑ' s) = q₂.ratio ϑ' s :=
        star_ratio q₂ ϑ' s
      simpa [φ, ρ, star_ratio, h_star] using
        mul_le_mul h_le h_le' (by positivity) (norm_nonneg _)
    simp only [map_mul, map_pow, norm_mul, norm_pow] at h_mul ⊢
    exact le_trans (le_of_eq (by ring)) h_mul
  choose Ξ Ξ' hΞ hΞ' h_both using exists_tests
  have hρ (ι : PrimePadicIso) : ρ ι ≠ 0 := q₂.ratio_ne_zero ((θ ι).powTwist j) 1
  have h_pos (ι : PrimePadicIso) : 0 < ‖ι.iso (inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι))‖ := by
    have h_ne : ι.iso (c₀ * star c₀ * ρ ι ^ 2) ≠ 0 := by simp [hc₀_ne, hρ]
    exact lt_of_lt_of_le (by have := ι.fact_prime.out.pos; positivity) (h_both ι)
  -- The second factor: few congruences.
  have h_proj : HeightLe (fun ι ↦
      inner ℂ ((ℂ ∙ φ ι).starProjection (Ξ ι)) ((ℂ ∙ φ ι).starProjection (Ξ' ι)))
      D.denominatorBudget :=
    heightLe_inner_starProjection_trivialLift hθ hp h_rank hΞ hΞ'
  -- The fourth factor: small pairings, with the multiplier `c₀ * star c₀`.
  have h_pair : HeightLe (fun ι ↦ ρ ι ^ 2 / (inner ℂ (Ξ ι) (φ ι) * inner ℂ (φ ι) (Ξ' ι)))
      (2 * C + ∑ τ, D.primeSum (D.weight τ) τ) := by
    refine .of_mul_le (H := c₀ * star c₀) (α := C + C)
      (e := fun l ↦ 2 • (D.localPrimeSumTotal l * log l))
        (mul_ne_zero hc₀_ne (star_ne_zero.2 hc₀_ne))
      (fun σ ↦ ?_) (fun ι ↦ ?_) fun T hT ↦ ?_
    · rw [exp_add, map_mul]
      exact norm_mul_le_of_le (hc₀_small σ) (hc₀_small (.trans starRingAut σ))
    · have h_exp : ((ι.prime : ℝ) ^ (-D.localPrimeSumTotal ι.prime)) ^ 2 =
          (exp (2 • (D.localPrimeSumTotal ι.prime * log ι.prime)))⁻¹ := by
        rw [rpow_def_of_pos (mod_cast ι.fact_prime.out.pos), Real.exp_nsmul, ← inv_pow,
          ← Real.exp_neg, mul_neg, mul_comm]
      rw [← mul_div_assoc, map_div₀, norm_div, div_le_iff₀' (h_pos ι), ← div_le_iff₀ (exp_pos _),
        div_eq_mul_inv, ← h_exp]
      exact h_both ι
    · linarith only [D.sum_localPrimeSumTotal_mul_log_le T hT]
  refine ((((heightLe_norm_trivialLift_sq hp).mul h_proj).mul
    ((hθ.height_le j q₂ 1 h_ram).pow 2)).mul h_pair).mono ?_ fun ι ↦ ?_
  · rw [mainPairHeightBound, directionAmount, sum_sub_distrib, Nat.cast_ofNat]
    dsimp only [C]
    linarith only
  exact norm_inv_ratio_le_four_factor h_rank ((θ ι).powTwist j) ι (Ξ ι) (Ξ' ι)
    (fun h ↦ by simpa [φ, h] using h_pos ι) (hρ ι)

/-- Let `1 ≤ j ≤ m`, and let `exchangePair j none = (ν_j, z_*)` be the pair made from the character
of the `j`-th lift, of tame part `D.chiMLocal ^ j`, at the point
`z_* = mainPairPoint = 7 (m / 2) + k / 2`, where `m = D.m` and `k = D.r + 1 - m`. For
`7 (m / 2) < z ≤ z_*` the pair `lowerPoint z = (ν_j, z)` is a main pair for `j`. -/
lemma isMainPair_lowerPoint_exchangePair_none (j : D.LiftIndex) {z : ℕ}
    (hz : z ∈ Ioc (7 * (D.m / 2)) D.mainPairPoint) :
      ((exchangePair j none).lowerPoint z).IsMainPair j := by
  set p : D.CriticalPair := (exchangePair j none).lowerPoint z
  have hz_mem : z ∈ Set.Ioc D.m D.r := by grind [mainPairPoint, ten_thousand_le_m]
  have h_point : p.z = z := by
    change 1 ⊔ z ⊓ D.mainPairPoint = z
    grind
  have h_card : card (RankOneIndex p.z) = 20 + (2 * p.z - 20) := by simp
  have h_weight (v : D.Φ) : p.negWeight v = D.liftWeight j v - (j + (D.t - 11 * D.m - 1) / 2) := rfl
  exact
    { hasLiftRank := by grind [ten_thousand_le_m]
      z_mem := by rwa [h_point]
      j_mem := j.property
      tamePart_eq := rfl
      negWeight_le v := by grind [ten_thousand_le_m]
      le_negWeight v := by grind [ten_thousand_le_m] }

/-- For every `z`, the pair `(exchangePair j i).lowerPoint z`, which has the same character as
`exchangePair j i`, is ramified: its tame part is non-trivial exactly at the chosen places. -/
lemma isRamified_lowerPoint_exchangePair (j : D.LiftIndex) (i : Option ℤˣ) (z : ℕ) :
    ((exchangePair j i).lowerPoint z).IsRamified := by
  obtain ⟨_ : 1 ≤ j.val, hj_le : j.val ≤ D.m⟩ := j.property
  cases i with
  | none => exact chiMLocal_zpow_ne_one_iff_isChosen j (by omega) (by omega)
  | some s =>
    have h_abs : ((s : ℤ) * j).natAbs = j := by simp [Int.natAbs_mul]
    exact chiMLocal_zpow_ne_one_iff_isChosen (s * j) (by omega) (by omega)

/-- The Hecke value `heckeValueProd j ϑ` is the product, over the three pairs
`(ν_i, z_i) = exchangePair j i` for `i = none, 1, -1`, of `∏_{w ∈ S} q_w ^ (z_i ^ 2) ∏_{1 ≤ z ≤ z_i}
|L^S(z, (ν_i ϑ ^ s_i)⁻¹)|²`. Here `s_i = i.getD 1` is a sign, and `S` consists of the chosen places
and the places `ϑ.Q` of the twist `ϑ`. It equals the untwisted value `heckeValueProd j 1`, times
`ϑ.normQ ^ ∑ z_i ^ 2` (the product of the norms of the places of `ϑ.Q`), times the square of the
product of the ratios `ratio ϑ s_i = |L(z, (ν_i ϑ ^ s_i)⁻¹)| / |L(z, ν_i⁻¹)|`. These ratios are
taken for the pairs `lowerPoint z = (ν_i, z)` with `1 ≤ z ≤ z_i`. -/
lemma heckeValueProd_eq_mul_prod_ratio_sq (j : D.LiftIndex) (ϑ : D.Twist) :
    heckeValueProd j ϑ = ϑ.normQ ^ (∑ i : Option ℤˣ, (exchangePair j i).z ^ 2) *
      (∏ i : Option ℤˣ, ∏ z ∈ Icc 1 (exchangePair j i).z,
        ((exchangePair j i).lowerPoint z).ratio ϑ (i.getD 1)) ^ 2 * heckeValueProd j 1 := by
  have h_one : heckeValueProd j 1 = ∏ i : Option ℤˣ,
      (lValueProd {w : FinPlace D.E | D.IsChosen w} (exchangePair j i).character⁻¹
        (exchangePair j i).z : ℂ) := by
    simp [heckeValueProd, toAutChar_one_and_toTwist_one_and_Q_one]
  rw [h_one, heckeValueProd]
  simp only [lValueProd_eq_mul_prod_ratio_sq, prod_mul_distrib, prod_pow_eq_pow_sum, ← prod_pow]
  ring

/-- Let `heckeValueProd j ϑ` be the product of the squared `L`-values at `1 ≤ z ≤ z_i` of the three
pairs `(ν_i, z_i) = exchangePair j i`, twisted by `ϑ` or its inverse, with powers of the norms of
the omitted places. It is the untwisted value times a power `e` of the norm `ϑ.normQ` of the modulus
of `ϑ` and the square of a product of ratios `(ν, z).ratio ϑ s = |L(z, (ν ϑ ^ s)⁻¹)| / |L(z, ν⁻¹)|`.
Of these `k / 2` belong to main pairs `p a` for `j` (`IsMainPair`), with `s = 1`, and `5 m` to
ramified pairs `q b`, with signs `s b`. Here `m = D.m` is the number of lifts and `k = D.r + 1 - m`.
The exponent, the pairs and the signs do not depend on `ϑ`. -/
lemma exists_heckeValueProd_eq_mul_prod_ratio (j : D.LiftIndex) :
    ∃ (e : ℕ) (A : Finset ℕ) (B : Finset (Σ _ : Option ℤˣ, ℕ)) (p : ℕ → D.CriticalPair)
      (q : (Σ _ : Option ℤˣ, ℕ) → D.CriticalPair) (s : (Σ _ : Option ℤˣ, ℕ) → ℤˣ),
      2 * #A = D.k ∧
      #B = 5 * D.m ∧
      (∀ a ∈ A, (p a).IsMainPair j) ∧
      (∀ b : Σ _ : Option ℤˣ, ℕ, (q b).IsRamified) ∧
      ∀ ϑ : D.Twist, heckeValueProd j ϑ = ϑ.normQ ^ e *
        ((∏ a ∈ A, (p a).ratio ϑ) * ∏ b ∈ B, (q b).ratio ϑ (s b)) ^ 2 * heckeValueProd j 1 := by
  -- The factors of `exchangePair j none` with `7 (m / 2) < z ≤ mainPairPoint` are main pairs; `B`
  -- indexes the remaining factors.
  let B : Finset (Σ _ : Option ℤˣ, ℕ) :=
    univ.sigma fun i ↦ Ioc 0 (i.elim (7 * (D.m / 2)) D.signPoint)
  refine ⟨∑ i, (exchangePair j i).z ^ 2, Ioc (7 * (D.m / 2)) D.mainPairPoint, B,
    (exchangePair j none).lowerPoint, fun ⟨i, z⟩ ↦ (exchangePair j i).lowerPoint z, fun ⟨i, _⟩ ↦
      i.getD 1,
    ?_, ?_, fun z ↦ isMainPair_lowerPoint_exchangePair_none j,
    fun ⟨i, z⟩ ↦ isRamified_lowerPoint_exchangePair j i z, fun ϑ ↦ ?_⟩
  · simp [mainPairPoint, Nat.mul_div_cancel' D.k_even.two_dvd]
  · have h_card : #B = 7 * (D.m / 2) + (D.m + D.m / 2) := by simp [B, signPoint]
    obtain ⟨m', _ : D.m = m' + m'⟩ := D.m_even
    omega
  · -- The two products together run over `1 ≤ z ≤ (exchangePair j i).z` for the three `i`.
    have range_eq (i : Option ℤˣ) :
        Icc 1 (exchangePair j i).z = Ioc 0 (i.elim D.mainPairPoint D.signPoint) := by
      cases i <;> rfl
    rw [heckeValueProd_eq_mul_prod_ratio_sq]
    congr 3
    simp only [B, Finset.prod_sigma, range_eq, mainPairPoint, Fintype.prod_option, Option.elim,
      Option.getD, ← prod_Ioc_consecutive _ zero_le le_self_add]
    ring

/-- A uniform height bound `H` for the inverse ratios of the main pairs gives the bound
`10 m x₁ + k H` for the inverse Hecke product. The square in the factorization doubles the costs
of `k / 2` main pairs and `5 m` ramified pairs, each ramified pair having height at most `x₁`. -/
theorem heightLe_inv_heckeValueProd_div_of_mainPair {θ : PrimePadicIso → D.MFoldTwist}
    (hθ : D.IsRegularFamily θ) (j : D.LiftIndex) {H : ℝ}
    (h_mainPair : ∀ p : D.CriticalPair, p.IsMainPair j →
      HeightLe (fun ι : PrimePadicIso ↦ (p.ratio ((θ ι).powTwist j))⁻¹) H) :
    HeightLe (fun ι : PrimePadicIso ↦ (heckeValueProd j ((θ ι).powTwist j) / heckeValueProd j 1)⁻¹)
      (10 * D.m * D.x₁ + D.k * H) := by
  obtain ⟨e, A, B, p, q, s, hA : 2 * #A = D.k, hB : #B = 5 * D.m,
      h_main : ∀ a ∈ A, (p a).IsMainPair j, h_ram : ∀ b, (q b).IsRamified, h_eq⟩ :=
    exists_heckeValueProd_eq_mul_prod_ratio j
  have h_height_main : HeightLe (∏ a ∈ A, fun ι ↦ ((p a).ratio ((θ ι).powTwist j))⁻¹)
      (∑ _a ∈ A, H) :=
    .prod fun a ha ↦ h_mainPair _ (h_main a ha)
  have h_height_ram : HeightLe (∏ b ∈ B, fun ι ↦ ((q b).ratio ((θ ι).powTwist j) (s b))⁻¹)
      (∑ _b ∈ B, D.x₁) :=
    .prod fun b _ ↦ hθ.height_le j _ _ (h_ram b)
  refine hθ.heightLe_of_eq_zpow_mul ((h_height_main.mul h_height_ram).pow 2) (le_of_eq ?_)
    fun ι h_ne ↦ ⟨-e, ?_⟩
  · simp only [sum_const, nsmul_eq_mul, ← hA, hB, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · have h_one : heckeValueProd j 1 ≠ 0 := fun h ↦ h_ne (by simp [h])
    rw [h_eq, mul_div_cancel_right₀ _ h_one,
      show ((θ ι).powTwist j).normQ = (θ ι).normQ from rfl]
    simp [mul_pow, mul_comm, mul_left_comm]

end New.Data

end
