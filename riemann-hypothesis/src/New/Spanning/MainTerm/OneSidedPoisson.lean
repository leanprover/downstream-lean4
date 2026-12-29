module

import Mathlib.Analysis.Complex.ExponentialBounds
public import TauCeti.NumberTheory.NumberField.FrequencySum
public import New.Spanning.Unfolding.BesselLevelStructure
public import Lib.Adelic.Adeles.SemilocalProducts

/-!
# One-sided Poisson summation and sums over frequencies

Helper lemmas for `New.Spanning.MainTerm.GlobalSieve` over the infinite places of a CM field `E`
and a finite set `T` of finite places:
* `New.Filling.charOnPlaces`, `New.Filling.globalChar`: the character on `LocProd T` and its
  product with the characters at the infinite places.
* `New.Filling.sum_frequencies_le`: upper bound for finite sums of `frequencyDecay` over
  nonzero elements integral off `T`.
* `New.Filling.extendToAdeles`, `New.Filling.integral_stdAddChar_mul_extendToAdeles`: extending a
  function on `(InfinitePlace E → ℂ) × LocProd T` to the full adeles and computing its transform.
* `New.Filling.sum_ratPoint_le_mul_add_integral_of_fourier_le`: one-sided Poisson summation at
  rational points integral off `T`.
-/

@[expose] public section

namespace New.Filling

open NumberField ENNReal Finset Fintype MeasureTheory Measure Real AddSubgroup Matrix ComplexOrder
  SemilocalField Complex
open Units (unitOrOne)

/-- The character `S.selfDualChar` is `x ↦ ψ_f(-x / ϖ)`, where `ψ_f = ψf E` is the standard
character of the finite adeles and `ϖ = S.deltaE` generates the different of `E`. -/
lemma selfDualChar_apply {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
    (x : 𝔸f E) : S.selfDualChar x = ψf E (algebraMap E (𝔸f E) (-(S.deltaE : E)⁻¹) * x) := rfl

variable {E : Type} [Field E] [CMType E] {𝔰 : Shape} (S : Filling E 𝔰)
  (T : Finset (FinPlace E))

/-- The character `S.selfDualChar` of the finite adeles, `x ↦ ψ_f(-x / ϖ)`, read on the product of
the completions at `T` through extension by zero (`adeleOfLocal`). Here `ψ_f = ψf E` is the standard
character of the finite adeles, and `ϖ = S.deltaE` generates the different of `E`. -/
noncomputable def charOnPlaces : AddChar (LocProd T) ℂ :=
  S.selfDualChar.compAddMonoidHom (adeleOfLocal T)

/-- At a finite adele that is integral off `T`, the character `S.selfDualChar` depends only on the
components at `T`: it equals `S.charOnPlaces T` there. -/
lemma charOnPlaces_evalPlaces {x : 𝔸f E} (hx : x ∈ integralOff T) :
    S.charOnPlaces T (evalPlaces T x) = S.selfDualChar x := by
  refine (eq_of_div_eq_one ?_).symm
  rw [charOnPlaces, AddChar.compAddMonoidHom_apply, ← S.selfDualChar.map_sub_eq_div]
  exact S.selfDualChar_eq_one_of_mem _ ((sub_adeleOfLocal_mem_iff T).2 hx)

/-- The sieve character evaluated over the designated places is continuous. -/
lemma continuous_charOnPlaces : Continuous (S.charOnPlaces T) :=
  continuous_ψf.subtypeVal.comp ((continuous_adeleOfLocal T).const_mul _)

/-- The character of the product of the infinite places and the completions at `T`: the product of
the characters `wave c = exp (c - conj c)` at the infinite places and of `S.charOnPlaces T`. -/
noncomputable def globalChar (x : (InfinitePlace E → ℂ) × LocProd T) : ℂ :=
  (∏ v : InfinitePlace E, wave (x.1 v)) * S.charOnPlaces T x.2

/-- The character `S.globalChar T` of the product of the infinite places
and the completions at `T` is continuous. -/
lemma continuous_globalChar : Continuous (S.globalChar T) :=
  .mul (by fun_prop [wave]) ((S.continuous_charOnPlaces T).comp continuous_snd)

/-- The decay factor at the places of `T` for a transform at the frequency `ξ`: the number
`[O : ξ O] ^ ((k - n⁷) / 2) / [O : O ∩ ξ⁻¹ O] ^ 3 * b ^ (n⁹ f)`, with `f` the number of infinite
places of `E`. -/
noncomputable def frequencyDecay (ξ : LocProd T) : ℝ :=
  √(genIndex ξ) ^ (𝔰.k - 𝔰.n ^ 7) / denomIndex O ξ ^ 3 * S.b ^ (𝔰.n ^ 9 * numInfPlaces E)

/-- The number `t`, read at the infinite places with the scales `l v` and at `T`: the point with
components `l v * Φ v t` and the image of `t` in the product of the completions at `T`. -/
noncomputable def ratPoint (l : InfinitePlace E → ℂ) (t : E) : (InfinitePlace E → ℂ) × LocProd T :=
  (fun v : InfinitePlace E ↦ l v * Φ v t, ratToPlaces T t)

/-- For `y` integral off `T`, the norm of the denominator ideal `{a ∈ 𝓞 E | a y ∈ 𝓞 E}` is at most
the index `[O : O ∩ y⁻¹ O]`, where `O` is the ring of integers of the completions at `T`. -/
lemma absNorm_denIdeal_le {E : Type} [Field E] [NumberField E] (T : Finset (FinPlace E))
    {y : E} (hy : y ∈ ratIntegralOff T) :
    Ideal.absNorm (Algebra.denIdeal (R := 𝓞 E) E y) ≤ denomIndex O (ratToPlaces T y) := by
  -- The denominator of `y` is the preimage of the local one under `𝓞 E → O`.
  let f : 𝓞 E →+ LocProd T := ((ratToPlaces T).comp (algebraMap (𝓞 E) E)).toAddMonoidHom
  let D : AddSubgroup (LocProd T) := O.toAddSubgroup.comap (.mulLeft (ratToPlaces T y))
  have h_integral (a : 𝓞 E) : algebraMap E (𝔸f E) (algebraMap (𝓞 E) E a) ∈ Ô E := coe_mem_Ô a
  have h_comap : (Algebra.denIdeal (R := 𝓞 E) E y).toAddSubgroup = D.comap f := by
    ext a
    have h_off : algebraMap E (𝔸f E) (algebraMap (𝓞 E) E a * y) ∈ integralOff T := by
      simpa only [map_mul] using mul_mem ((mem_Ô_iff T).1 (h_integral a)).right hy
    have h_mem : a ∈ Algebra.denIdeal (R := 𝓞 E) E y ↔
        IsIntegral ℤ (algebraMap (𝓞 E) E a * y) := by
      simp [IsIntegralClosure.isIntegral_iff (A := 𝓞 E), eq_comm]
    rw [Submodule.mem_toAddSubgroup, h_mem, ← algebraMap_mem_Ô, mem_Ô_iff T,
      and_iff_left h_off]
    simp [D, f, mul_comm]
  have h_range : f.range ≤ O.toAddSubgroup := by
    rintro _ ⟨a, rfl⟩
    exact ((mem_Ô_iff T).1 (h_integral a)).left
  calc
    _ = (Algebra.denIdeal (R := 𝓞 E) E y).toAddSubgroup.index := Ideal.absNorm_eq_natCard _
    _ = D.relIndex f.range := by rw [h_comap, index_comap]
    _ ≤ _ := relIndex_le_of_le_right h_range (denomIndex_ne_zero T _)

/-- Let `y ≠ 0` be integral off `T`, and let `‖c v‖⁻¹ ≤ |x v| ≤ B` with `1 ≤ B`. Take the product of
the decay factors of `y` at the infinite places (`dampedPower k r = r ^ k * min 1 r ^ 6` at
`r = ‖c v * Φ v y‖⁻¹`, `Φ v` the embedding at `v`) and at `T`. It is at most
`∏ v, |x v| ^ k * B ^ 6` times the inverse cube of the height of `y`, whose finite part is the norm
of the denominator ideal. -/
lemma frequency_term_le {B : ℝ} (k : ℕ) {c : InfinitePlace E → ℂ} {x : InfinitePlace E → ℝ}
    (hB : 1 ≤ B) (h_lower : ∀ v : InfinitePlace E, ‖c v‖⁻¹ ≤ |x v|)
    (h_upper : ∀ v : InfinitePlace E, |x v| ≤ B) {y : E} (hy₀ : y ≠ 0)
    (hyT : y ∈ ratIntegralOff T) :
    (∏ v : InfinitePlace E, dampedPower k ‖c v * Φ v y‖⁻¹) *
        (√(genIndex (ratToPlaces T y)) ^ k / denomIndex O (ratToPlaces T y) ^ 3) ≤
      (∏ v : InfinitePlace E, |x v| ^ k * B ^ 6) *
        ((∏ v : InfinitePlace E, (max 1 ‖Φ v y‖)⁻¹ ^ 6) *
          (Ideal.absNorm (Algebra.denIdeal (R := 𝓞 E) E y) : ℝ)⁻¹ ^ 3) := by
  have h_inf (v : InfinitePlace E) : dampedPower k ‖c v * Φ v y‖⁻¹ * ‖Φ v y‖ ^ k ≤
      |x v| ^ k * B ^ 6 * (max 1 ‖Φ v y‖)⁻¹ ^ 6 := by
    have h_min : min 1 (‖c v‖⁻¹ * ‖Φ v y‖⁻¹) ≤ B * (max 1 ‖Φ v y‖)⁻¹ := by
      rcases le_total 1 ‖Φ v y‖ with h_ge | h_le
      · grw [min_le_right, h_lower v, h_upper v, max_eq_right h_ge]
      · grw [min_le_left, max_eq_left h_le, inv_one, mul_one, hB]
    have h_cancel : (‖c v‖⁻¹ * ‖Φ v y‖⁻¹) ^ k * ‖Φ v y‖ ^ k = ‖c v‖⁻¹ ^ k := by
      rw [← mul_pow, inv_mul_cancel_right₀ (by simpa using hy₀)]
    rw [dampedPower, norm_mul, mul_inv, mul_right_comm, h_cancel, mul_assoc, ← mul_pow]
    gcongr
    exact h_lower v
  set d : ℝ := (Ideal.absNorm (Algebra.denIdeal (R := 𝓞 E) E y) : ℝ)
  have h_one_le : 1 ≤ d := by
    simpa [d, Nat.one_le_iff_ne_zero, Ideal.absNorm_eq_zero_iff] using
      Algebra.denIdeal_ne_bot E (nonZeroDivisors (𝓞 E)) y
  have h_finite : ((denomIndex O (ratToPlaces T y) : ℝ) ^ 3)⁻¹ ≤ d⁻¹ ^ 3 := by
    grw [← absNorm_denIdeal_le T hyT, inv_pow]
  unfold dampedPower at h_inf ⊢
  calc
    _ ≤ (∏ v, ‖c v * Φ v y‖⁻¹ ^ k * min 1 ‖c v * Φ v y‖⁻¹ ^ 6) *
        ((∏ v, ‖Φ v y‖) ^ k * d⁻¹ ^ 3) := by
      grw [div_eq_mul_inv, h_finite, sqrt_genIndex_le_prod_norm T hy₀ hyT]
    _ = (∏ v, ‖c v * Φ v y‖⁻¹ ^ k * min 1 ‖c v * Φ v y‖⁻¹ ^ 6 * ‖Φ v y‖ ^ k) * d⁻¹ ^ 3 := by
      rw [← mul_assoc, ← prod_pow, ← prod_mul_distrib]
    _ ≤ _ := by grw [h_inf, prod_mul_distrib, mul_assoc]

/-- Let `X` be a finite set of nonzero elements of `E` that are integral off `T`, and let
`‖c v‖⁻¹ ≤ |x v| ≤ B` with `1 ≤ B`. The sum over `y ∈ X` of the product of the decay factors at the
infinite places and at `T` is at most `∏ v, (|x v| ^ k * (b B²)³)`. -/
theorem sum_frequencies_le (B : ℝ) (k : ℕ) (X : Finset E) (c : InfinitePlace E → ℂ)
    (x : InfinitePlace E → ℝ) (hB : 1 ≤ B) (h_lower : ∀ v : InfinitePlace E, ‖c v‖⁻¹ ≤ |x v|)
    (h_upper : ∀ v : InfinitePlace E, |x v| ≤ B) (hX₀ : ∀ y ∈ X, y ≠ 0)
    (hXT : ∀ y ∈ X, y ∈ ratIntegralOff T) :
    ∑ y ∈ X, (∏ v : InfinitePlace E, dampedPower k ‖c v * Φ v y‖⁻¹) *
        (√(genIndex (ratToPlaces T y)) ^ k / denomIndex O (ratToPlaces T y) ^ 3) ≤
      ∏ v : InfinitePlace E, |x v| ^ k * (S.b * B ^ 2) ^ 3 := by
  -- The inverse cubes of the heights have sum at most `64 * 38 * exp 4` per infinite place.
  have h_const : 64 * 38 * Real.exp 4 ≤ S.b ^ 3 := by
    have h_exp : Real.exp 4 = Real.exp 1 ^ 4 := by simp [← Real.exp_natCast_mul]
    grw [h_exp, Real.exp_one_lt_three.le, ← S.thousand_le_b]
    norm_num
  calc
    _ ≤ ∑ y ∈ X, (∏ v, |x v| ^ k * B ^ 6) *
        ((∏ v, (max 1 ‖Φ v y‖)⁻¹ ^ 6) *
          (Ideal.absNorm (Algebra.denIdeal (R := 𝓞 E) E y) : ℝ)⁻¹ ^ 3) :=
      sum_le_sum fun y hy ↦ frequency_term_le T k hB h_lower h_upper (hX₀ y hy) (hXT y hy)
    _ ≤ (∏ v, |x v| ^ k * B ^ 6) * (64 * 38 * Real.exp 4) ^ numInfPlaces E := by
      simp_rw [PlaceEmbedding.norm_apply]
      grw [← mul_sum, sum_prod_inv_max_one_pow_six_mul_inv_absNorm_denIdeal_pow_three_le]
    _ ≤ ∏ v, |x v| ^ k * B ^ 6 * S.b ^ 3 := by
      grw [h_const, prod_mul_distrib (g := fun _ ↦ S.b ^ 3), prod_const, card_univ]
    _ = _ := prod_congr rfl fun v _ ↦ by ring

/-- Scale by nonzero real factors `r v` at the infinite places and project to `T` at the finite
places. This maps the measure on adeles integral off `T` to `volÔ E / ∏ v, r v ^ 2` times the
product measure, where `volÔ E` is the volume of the integral finite adeles. -/
lemma measurePreserving_scale_evalPlaces {r : InfinitePlace E → ℝ}
    (hr : ∀ v : InfinitePlace E, r v ≠ 0) :
    MeasurePreserving (fun z : 𝔸 E ↦ (fun v : InfinitePlace E ↦ r v * z.1 v, evalPlaces T z.2))
      (volume.restrict (Set.univ ×ˢ (integralOff T : Set (𝔸f E))))
      (ENNReal.ofReal (volÔ E / ∏ v : InfinitePlace E, r v ^ 2) • volume) := by
  -- Scaling by `r` has determinant `∏ v, r v ^ 2`.
  let L : (InfinitePlace E → ℂ) →ₗ[ℝ] InfinitePlace E → ℂ :=
    .pi fun v ↦ (r v • (1 : ℂ →ₗ[ℝ] ℂ)).comp (.proj v)
  have h_det : LinearMap.det L = ∏ v, r v ^ 2 := by simp [L, LinearMap.det_pi]
  have h_pos : 0 < ∏ v, r v ^ 2 := prod_pos fun v _ ↦ sq_pos_of_ne_zero (hr v)
  have h_inf : MeasurePreserving L volume (ENNReal.ofReal (∏ v, r v ^ 2)⁻¹ • volume) :=
    ⟨by fun_prop, by rw [map_linearMap_addHaar_eq_smul_addHaar _ (h_det.trans_ne h_pos.ne'), h_det,
      abs_of_pos (inv_pos.2 h_pos)]⟩
  have h_fin : MeasurePreserving (evalPlaces T) (volume.restrict (integralOff T))
      (volÔ E • volume) := ⟨by fun_prop, map_evalPlaces_restrict_volume T⟩
  have h_map : (fun z : 𝔸 E ↦ (fun v ↦ r v * z.1 v, evalPlaces T z.2)) =
      Prod.map L (evalPlaces T) := by ext <;> simp [L]
  rw [h_map]
  simpa [volume_eq_prod, ← prod_restrict, prod_smul_left, prod_smul_right, div_eq_mul_inv,
    mul_smul] using h_inf.prod h_fin

/-- On `New.𝔸 E`, `stdAddChar E x` is `exp (-2πi ∑ v, 2 Re x_v)` times `ψf E x.2`, where
`x_v = x.1 v` is the complex coordinate at the infinite place `v`. For totally complex `E`, this is
the standard additive character of the adeles. -/
lemma coe_stdAddChar_apply {E : Type*} [Field E] [NumberField E] (x : 𝔸 E) :
    (New.stdAddChar E x : ℂ) = fourierChar (-∑ v : InfinitePlace E, 2 * (x.1 v).re) * ψf E x.2 :=
  Circle.coe_mul _ _

/-- The character `wave c = exp (c - conj c)` at `c = 2πi w` is `exp (2πi * 2 Re w)`. -/
lemma wave_two_pi_I_mul (w : ℂ) : wave (2 * π * .I * w) = fourierChar (2 * w.re) := by
  have h_im : (2 * π * .I * w : ℂ).im = 2 * π * w.re := by simp
  rw [wave, sub_conj, h_im, fourierChar_apply, mul_left_comm (2 * π)]

/-- Let `ϖ = S.deltaE` be the generator of the different of `E` in the filling data `S`. For `y ∈ E`
and an adele `z`, both integral off `T`, the standard adelic character at `-y z / ϖ` is the product
of the characters `wave c = exp (c - conj c)` at the infinite places and of `S.charOnPlaces T`, the
character `x ↦ ψ_f(-x / ϖ)` on the product of the completions at `T`. -/
lemma stdAddChar_div_deltaE {y : E} (hy : y ∈ ratIntegralOff T) {z : 𝔸 E}
    (hz : z.2 ∈ integralOff T) :
    (New.stdAddChar E (toAdele (y / S.deltaE) * -z) : ℂ) =
      (∏ v : InfinitePlace E, wave (2 * π * .I / Φ v S.deltaE * Φ v y * z.1 v)) *
        S.charOnPlaces T (ratToPlaces T y * evalPlaces T z.2) := by
  let w (v : InfinitePlace E) : ℂ := Φ v y / Φ v S.deltaE * z.1 v
  have h_inf : (fourierChar (-∑ v, 2 * ((toAdele (y / S.deltaE) * -z).1 v).re) : ℂ) =
      ∏ v : InfinitePlace E, wave (2 * π * .I / Φ v S.deltaE * Φ v y * z.1 v) := by
    have h_arg (v : InfinitePlace E) : (toAdele (y / S.deltaE) * -z).1 v = -w v := by simp [w]
    have h_wave (v : InfinitePlace E) :
        2 * π * .I / Φ v S.deltaE * Φ v y * z.1 v = 2 * π * .I * w v := by ring
    calc
      _ = (fourierChar (∑ v, 2 * (w v).re) : ℂ) := by
        simp_rw [h_arg, neg_re, mul_neg, sum_neg_distrib, neg_neg]
      _ = ∏ v, (fourierChar (2 * (w v).re) : ℂ) := by
        simp only [fourierChar_apply, mul_sum, ofReal_sum, sum_mul, Complex.exp_sum]
      _ = _ := by simp only [h_wave, wave_two_pi_I_mul]
  have h_fin : (ψf E (toAdele (y / S.deltaE) * -z).2 : ℂ) =
      S.charOnPlaces T (evalPlaces T (algebraMap E (𝔸f E) y * z.2)) := by
    rw [S.charOnPlaces_evalPlaces T (mul_mem hy hz), selfDualChar_apply]
    simp [div_eq_mul_inv, mul_assoc, mul_left_comm]
  rw [coe_stdAddChar_apply, h_inf, h_fin, map_mul (evalPlaces T), ratToPlaces, RingHom.comp_apply]

/-- Let `G` be a function on the adeles that is invariant under the integral finite adeles that
vanish at `T`, written `a - adeleOfLocal T (evalPlaces T a)` (`a ∈ Ô E` integral, with its
components at `T` removed). If the Fourier transform of `G` at `y / ϖ` is not zero, then `y` is
integral off `T`. -/
lemma mem_ratIntegralOff_of_transform_ne_zero {G : 𝔸 E → ℂ}
    (hG : ∀ a ∈ Ô E, ∀ z : 𝔸 E, G ((0, a - adeleOfLocal T (evalPlaces T a)) + z) = G z) {y : E}
    (hy : ∫ z : 𝔸 E, New.stdAddChar E (toAdele (y / S.deltaE) * -z) * G z ≠ 0) :
    y ∈ ratIntegralOff T := by
  rw [ratIntegralOff, Subring.mem_comap, ← sub_adeleOfLocal_mem_iff,
    ← S.forall_selfDualChar_mul_eq_one_iff]
  rintro ⟨a, ha⟩
  let a' : 𝔸 E := (0, a - adeleOfLocal T (evalPlaces T a))
  -- Translation by `a'` multiplies the transform by a character value, which must be `1`.
  suffices (New.stdAddChar E (toAdele (y / S.deltaE) * -a') : ℂ) = 1 by
    rw [← this, selfDualChar_apply]
    simp [New.stdAddChar, a', adeleOfLocal_evalPlaces, div_eq_mul_inv]
    exact congrArg _ (by ring_nf)
  refine (mul_eq_right₀ hy).1 (Eq.symm ?_)
  rw [← integral_const_mul, ← integral_add_left_eq_self _ a']
  congr with z
  rw [hG a ha, neg_add, mul_add, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]

/-- The function on the adeles that reads `F` after scaling by `r` at the infinite places and
projecting to `T`, on the adeles that are integral off `T`, and is zero elsewhere. -/
noncomputable def extendToAdeles (r : InfinitePlace E → ℝ)
    (F : (InfinitePlace E → ℂ) × LocProd T → ℝ) : 𝔸 E → ℝ :=
  (Set.univ ×ˢ (integralOff T : Set (𝔸f E))).indicator fun z : 𝔸 E ↦
    F (fun v : InfinitePlace E ↦ r v * z.1 v, evalPlaces T z.2)

section ExtendToAdeles

variable {r : InfinitePlace E → ℝ} {F : (InfinitePlace E → ℂ) × LocProd T → ℝ}

/-- On an adele `z` whose finite part is integral off `T`,
`extendToAdeles T r F` is `F` at `(r · z_∞, evalPlaces T z_f)`. -/
lemma extendToAdeles_of_mem {z : 𝔸 E} (hz : z.2 ∈ integralOff T) :
    extendToAdeles T r F z = F (fun v : InfinitePlace E ↦ r v * z.1 v, evalPlaces T z.2) := by
  simp [extendToAdeles, hz]

lemma extendToAdeles_of_notMem {z : 𝔸 E} (hz : z.2 ∉ integralOff T) :
    extendToAdeles T r F z = 0 := by simp [extendToAdeles, hz]

/-- At the diagonal image `toAdele y` of a number `y` that is integral off `T`, the extension of `F`
is the value of `F` at the point with components `r v * Φ v y` and the image of `y` at `T`. -/
lemma extendToAdeles_toAdele {y : E} (hy : y ∈ ratIntegralOff T) :
    extendToAdeles T r F (toAdele y) = F (ratPoint T (fun v : InfinitePlace E ↦ (r v : ℂ)) y) :=
  extendToAdeles_of_mem T hy

/-- Let `F` be a real function on the product of the infinite places and the completions at `T`, and
let `r v` be real scales. The extension `extendToAdeles T r F` reads `F` after scaling by `r` at
infinity and projecting to `T`, and is zero at adeles that are not integral off `T`. It is invariant
under the integral finite adeles that vanish at `T`, written `a - adeleOfLocal T (evalPlaces T a)`
with `a ∈ Ô E` integral. -/
lemma extendToAdeles_sub_adeleOfLocal_add {a : 𝔸f E} (ha : a ∈ Ô E) (z : 𝔸 E) :
    extendToAdeles T r F ((0, a - adeleOfLocal T (evalPlaces T a)) + z) =
      extendToAdeles T r F z := by
  have h_off : a - adeleOfLocal T (evalPlaces T a) ∈ integralOff T :=
    sub_mem ((mem_Ô_iff T).1 ha).right (adeleOfLocal_mem_integralOff T _)
  by_cases hz : z.2 ∈ integralOff T
  · rw [extendToAdeles_of_mem T hz, extendToAdeles_of_mem T (add_mem h_off hz)]
    simp
  · rw [extendToAdeles_of_notMem T hz,
      extendToAdeles_of_notMem T (mt (add_mem_cancel_left h_off).1 hz)]

/-- For nonzero scales `r`, the extension of an integrable function to the adeles is integrable. -/
lemma integrable_extendToAdeles (hr : ∀ v : InfinitePlace E, r v ≠ 0) (hF : Integrable F) :
    Integrable (extendToAdeles T r F) :=
  (integrable_indicator_iff (isOpen_univ.prod (isOpen_integralOff T)).measurableSet).2
    ((measurePreserving_scale_evalPlaces T hr).integrable_comp_of_integrable
      (hF.smul_measure ofReal_ne_top))

/-- Let `F` be a real function on the product of the infinite places and the completions at `T`, let
`r v` be real scales, and let `y ∈ E` be integral off `T`. Suppose `F` is lower semicontinuous at
the point (`ratPoint`) with components `r v * Φ v y` and the image of `y` at `T`. Then the extension
of `F` to the adeles is lower semicontinuous at the diagonal image `toAdele y`. -/
lemma lowerSemicontinuousAt_extendToAdeles {y : E} (hy : y ∈ ratIntegralOff T)
    (hF : LowerSemicontinuousAt F (ratPoint T (fun v : InfinitePlace E ↦ (r v : ℂ)) y)) :
    LowerSemicontinuousAt (extendToAdeles T r F) (toAdele y) := by
  have h_comp : LowerSemicontinuousAt
      (F ∘ fun z : 𝔸 E ↦ (fun v ↦ r v * z.1 v, evalPlaces T z.2)) (toAdele y) :=
    .comp hF (by fun_prop)
  intro s hs
  filter_upwards [((isOpen_integralOff T).preimage continuous_snd).mem_nhds hy,
    h_comp s (hs.trans_eq (extendToAdeles_toAdele T hy))] with z hz_mem hz_lt
  rwa [extendToAdeles_of_mem T hz_mem]

/-- Let `T` be a finite set of finite places of `E`, let `∀ v, r v ≠ 0`, let `F` be integrable and
let `y` be integral off `T`. Extend `F` to the adeles. The Fourier transform of the extension at
`y / ϖ`, with `ϖ = S.deltaE` the generator of the different, is `volÔ E / ∏ v, r v ^ 2` times the
transform of `F` at the point `ξ` given by `y` and the scales `2πi / (Φ v ϖ * r v)`. -/
lemma integral_stdAddChar_mul_extendToAdeles (hr : ∀ v : InfinitePlace E, r v ≠ 0)
    (hF : Integrable F) {y : E} (hy : y ∈ ratIntegralOff T) {ξ : (InfinitePlace E → ℂ) × LocProd T}
    (hξ : ξ = ratPoint T (fun v : InfinitePlace E ↦ 2 * π * .I / Φ v S.deltaE / r v) y) :
    ∫ z : 𝔸 E, New.stdAddChar E (toAdele (y / S.deltaE) * -z) * (extendToAdeles T r F z : ℂ) =
      (volÔ E / ∏ v : InfinitePlace E, r v ^ 2 : ℝ) •
        ∫ x : (InfinitePlace E → ℂ) × LocProd T, S.globalChar T (ξ * x) * F x := by
  -- Pull the right side back along `m` to an integral over `U`, and compare the integrands.
  let U : Set (𝔸 E) := Set.univ ×ˢ (integralOff T : Set (𝔸f E))
  let m (z : 𝔸 E) : (InfinitePlace E → ℂ) × LocProd T := (fun v ↦ r v * z.1 v, evalPlaces T z.2)
  let ψ (x : (InfinitePlace E → ℂ) × LocProd T) : ℂ := S.globalChar T (ξ * x)
  set c : ℝ := volÔ E / ∏ v, r v ^ 2
  have hU : MeasurableSet U := (isOpen_univ.prod (isOpen_integralOff T)).measurableSet
  have hm : MeasurePreserving m (volume.restrict U) (ENNReal.ofReal c • volume) :=
    measurePreserving_scale_evalPlaces T hr
  have hψ_cont : Continuous ψ := (S.continuous_globalChar T).comp (continuous_const_mul ξ)
  have h_char {z : 𝔸 E} (hz : z.2 ∈ integralOff T) :
      New.stdAddChar E (toAdele (y / S.deltaE) * -z) = ψ (m z) := by
    have h_arg (v : InfinitePlace E) :
        (ξ * m z).1 v = 2 * π * .I / Φ v S.deltaE * Φ v y * z.1 v := by
      have h_ne : (r v : ℂ) ≠ 0 := ofReal_ne_zero.2 (hr v)
      simp [hξ, ratPoint, field]
    have h_snd : (ξ * m z).2 = ratToPlaces T y * evalPlaces T z.2 := by simp [hξ, m, ratPoint]
    simp only [ψ, globalChar, h_arg, h_snd, S.stdAddChar_div_deltaE T hy hz]
  calc
    _ = ∫ z in U, ψ (m z) * F (m z) := by
      rw [← integral_indicator hU]
      congr with z
      by_cases hz : z.2 ∈ integralOff T
      · rw [h_char hz, extendToAdeles_of_mem T hz]
        simp [U, m, hz]
      · simp [extendToAdeles_of_notMem T hz, U, hz]
    _ = ∫ x, ψ x * F x ∂(ENNReal.ofReal c • volume) := hm.hasLaw.integral_comp
      ((hψ_cont.aestronglyMeasurable.mul hF.ofReal.aestronglyMeasurable).smul_measure _)
    _ = c • ∫ x, ψ x * F x := by rw [integral_smul_measure, toReal_ofReal (by positivity)]

end ExtendToAdeles

/-- If `g` is supported on `P`, equals `c * h` on `P` with `0 ≤ c` and `0 ≤ h`, and satisfies
`h y ≤ b y * M` for `y ≠ 0` with `0 ≤ M`, where finite sums of `b` over nonzero elements of `P`
are at most `ε`, then `∑ y ∈ Y, g y ≤ c * (ε * M + h 0)` for every finite set `Y`. -/
private lemma sum_le_mul_add_of_support {α : Type*} [Zero α]
    {P : α → Prop} [DecidablePred P] {g h b : α → ℝ} {c ε M : ℝ}
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hh : ∀ y : α, 0 ≤ h y)
    (h_supp : ∀ y : α, g y ≠ 0 → P y) (h_eq : ∀ y : α, P y → g y = c * h y)
    (h_le : ∀ y : α, y ≠ 0 → h y ≤ b y * M)
    (h_sum : ∀ X : Finset α, (∀ y ∈ X, y ≠ 0) → (∀ y ∈ X, P y) → ∑ y ∈ X, b y ≤ ε)
    (Y : Finset α) :
    ∑ y ∈ Y, g y ≤ c * (ε * M + h 0) := by
  classical
  let X : Finset α := {y ∈ Y | P y}.erase 0
  have h_freq : ∑ y ∈ X, b y ≤ ε := h_sum X (fun y hy ↦ ne_of_mem_erase hy)
    fun y hy ↦ (mem_filter.1 (mem_of_mem_erase hy)).2
  calc ∑ y ∈ Y, g y
    _ = ∑ y ∈ Y with P y, c * h y := by
      rw [← sum_filter_of_ne fun y _ ↦ h_supp y]
      exact sum_congr rfl fun y hy ↦ h_eq y (mem_filter.1 hy).2
    _ ≤ ∑ y ∈ insert 0 X, c * h y := by
      gcongr
      · intro y _ _
        exact mul_nonneg hc (hh y)
      · exact insert_erase_subset 0 _
    _ = c * h 0 + ∑ y ∈ X, c * h y := sum_insert (notMem_erase 0 _)
    _ ≤ c * h 0 + ∑ y ∈ X, c * (b y * M) := by
      gcongr with y hy
      exact h_le y (ne_of_mem_erase hy)
    _ ≤ _ := by grw [← mul_sum, ← sum_mul, h_freq, mul_add, add_comm]

/-- Let `T` be a finite set of finite places of the CM field `E`, let `S : Filling E 𝔰` for a
shape `𝔰`, and let `r v ≠ 0` at every infinite place `v` of `E`. Let `ε` bound the sums of `β`
over finite sets of nonzero `T`-integers `y` at the points
`ratPoint T (fun v ↦ 2 * π * .I / Φ v S.deltaE / r v) y`. Let `F` be integrable with nonnegative
integral. Suppose its Fourier transform against `S.globalChar T` at each unit `ξ` has modulus at
most `β ξ * M`, where `0 ≤ M`.
Then for every finite set `Y ⊆ E`, the sum over `y ∈ Y` of the norms of the adelic Fourier
transform of `extendToAdeles T r F` at `y` is at most `volÔ E / (∏ v, r v ^ 2)` times
`ε * M + ∫ F`, with `volÔ E` the volume of the integral finite adeles. -/
private lemma sum_norm_integral_stdAddChar_mul_extendToAdeles_le {r : InfinitePlace E → ℝ}
    (hr : ∀ v : InfinitePlace E, r v ≠ 0) {β : (InfinitePlace E → ℂ) × LocProd T → ℝ} {ε M : ℝ}
    (hβ : ∀ X : Finset E, (∀ y ∈ X, y ≠ 0) → (∀ y ∈ X, y ∈ ratIntegralOff T) →
      ∑ y ∈ X, β (ratPoint T (fun v : InfinitePlace E ↦ 2 * π * .I / Φ v S.deltaE / r v) y) ≤ ε)
    {F : (InfinitePlace E → ℂ) × LocProd T → ℝ} (hF : Integrable F)
    (h_integral : 0 ≤ ∫ x, F x)
    (hM_nonneg : 0 ≤ M)
    (hF_hat : ∀ ξ : (InfinitePlace E → ℂ) × LocProd T, IsUnit ξ →
      ‖∫ x : (InfinitePlace E → ℂ) × LocProd T, S.globalChar T (ξ * x) * F x‖ ≤ β ξ * M)
    (Y : Finset E) :
    ∑ y ∈ Y, ‖∫ z : 𝔸 E, New.stdAddChar E (toAdele y * -z) * (extendToAdeles T r F z : ℂ)‖ ≤
      volÔ E / (∏ v : InfinitePlace E, r v ^ 2) *
        (ε * M + ∫ x : (InfinitePlace E → ℂ) × LocProd T, F x) := by
  classical
  -- The transform `FG y` of `G = extendToAdeles T r F` at `y / ϖ` is zero unless `y` is a
  -- `T`-integer, and then it is `c` times the transform `FF y` of `F` at the matching frequency
  -- `f y`.
  set c : ℝ := volÔ E / ∏ v, r v ^ 2
  let G : 𝔸 E → ℝ := extendToAdeles T r F
  let f : E → (InfinitePlace E → ℂ) × LocProd T := ratPoint T fun v ↦
    2 * π * .I / Φ v S.deltaE / r v
  let FG (y : E) : ℂ := ∫ z, New.stdAddChar E (toAdele (y / S.deltaE) * -z) * (G z : ℂ)
  let FF (y : E) : ℂ := ∫ x, S.globalChar T (f y * x) * F x
  have h_supp (y : E) (hy : ‖FG y‖ ≠ 0) : y ∈ ratIntegralOff T :=
    S.mem_ratIntegralOff_of_transform_ne_zero T
      (fun a ha z ↦ congrArg Complex.ofReal (extendToAdeles_sub_adeleOfLocal_add T ha z))
        (norm_ne_zero_iff.1 hy)
  have h_norm (y : E) (hy : y ∈ ratIntegralOff T) : ‖FG y‖ = c * ‖FF y‖ := by
    rw [show FG y = c • FF y from S.integral_stdAddChar_mul_extendToAdeles T hr hF hy rfl,
      norm_smul,
      Real.norm_of_nonneg (by positivity)]
  have h_zero : ‖FF 0‖ = ∫ x, F x := by
    simp [FF, f, ratPoint, globalChar, wave, integral_complex_ofReal, h_integral]
  have h_unit {y : E} (hy : y ≠ 0) : IsUnit (f y) := by
    simp [f, ratPoint, Prod.isUnit_iff, Pi.isUnit_iff, IsUnit.map, hr, hy]
  have h_bound (Y : Finset E) : ∑ y ∈ Y, ‖FG y‖ ≤ c * (ε * M + ∫ x, F x) := by
    rw [← h_zero]
    exact sum_le_mul_add_of_support (by positivity) hM_nonneg (fun _ ↦ norm_nonneg _)
      h_supp h_norm (fun y hy ↦ hF_hat (f y) (h_unit hy)) hβ Y
  -- The frequencies are reindexed by `y ↦ y / ϖ`.
  simpa [FG, S.deltaE_ne_zero] using
    h_bound (Y.map (Equiv.mulRight₀ _ S.deltaE_ne_zero).toEmbedding)

/-- One-sided Poisson summation over the infinite places and a finite set `T` of finite places.
Let the elements of `V` be integral off `T`, read as points (`ratPoint`) scaled by `r v ≠ 0` at
infinity. Let `F ≥ 0` be integrable and lower semicontinuous at these points. Let its Fourier
transform at each unit `ξ` have modulus at most `β ξ * M` with `0 ≤ M`. Let `ε` bound the finite
sums of `β` over nonzero `T`-integers, scaled by `2πi / (Φ v ϖ * r v)`. Then the sum of `F` over
the points is at most `volÔ E / ∏ v, r v ^ 2` times `ε * M + ∫ F`, with `volÔ E` the volume of the
integral finite adeles. -/
lemma sum_ratPoint_le_mul_add_integral_of_fourier_le {r : InfinitePlace E → ℝ}
  (hr : ∀ v : InfinitePlace E, r v ≠ 0)
    {V : Finset Eˣ} (hV : ∀ t ∈ V, (t : E) ∈ ratIntegralOff T)
    {β : (InfinitePlace E → ℂ) × LocProd T → ℝ} {ε M : ℝ}
    (hβ : ∀ X : Finset E, (∀ y ∈ X, y ≠ 0) → (∀ y ∈ X, y ∈ ratIntegralOff T) →
      ∑ y ∈ X, β (ratPoint T (fun v : InfinitePlace E ↦ 2 * π * .I / Φ v S.deltaE / r v) y) ≤ ε)
    {F : (InfinitePlace E → ℂ) × LocProd T → ℝ} (hF : Integrable F) (hF_nonneg : 0 ≤ F)
    (hM_nonneg : 0 ≤ M) (hF_lsc : ∀ t ∈ V,
      LowerSemicontinuousAt F (ratPoint T (fun v : InfinitePlace E ↦ (r v : ℂ)) (t : E)))
    (hF_hat : ∀ ξ : (InfinitePlace E → ℂ) × LocProd T, IsUnit ξ →
      ‖∫ x : (InfinitePlace E → ℂ) × LocProd T, S.globalChar T (ξ * x) * F x‖ ≤ β ξ * M) :
    ∑ t ∈ V, F (ratPoint T (fun v : InfinitePlace E ↦ (r v : ℂ)) (t : E)) ≤
      volÔ E / (∏ v : InfinitePlace E, r v ^ 2) *
        (ε * M + ∫ x : (InfinitePlace E → ℂ) × LocProd T, F x) := by
  -- Apply Poisson summation on the adeles to the extension `G` of `F`.
  let G : 𝔸 E → ℝ := extendToAdeles T r F
  let ι : Eˣ ↪ ratAdeles E :=
    ⟨fun t ↦ ⟨toAdele (t : E), t, rfl⟩, fun t ↦ by simp [toAdele, Units.val_inj]⟩
  calc
    _ = ∑ t ∈ V.map ι, G t := by
      rw [sum_map]
      exact sum_congr rfl fun t ht ↦ (extendToAdeles_toAdele T (hV t ht)).symm
    _ ≤ _ := IsDualFamily.sum_le_of_fourier (integrable_extendToAdeles T hr hF)
      (Set.indicator_nonneg fun z _ ↦ hF_nonneg _) (V.map ι) (forall_mem_map.2 fun t ht ↦
        lowerSemicontinuousAt_extendToAdeles T (hV t ht) (hF_lsc t ht))
      (S.sum_norm_integral_stdAddChar_mul_extendToAdeles_le T hr hβ hF
        (integral_nonneg hF_nonneg) hM_nonneg hF_hat)

end New.Filling
