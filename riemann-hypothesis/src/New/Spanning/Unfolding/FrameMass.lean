module

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Rat.Cast.OfScientific
import TauCeti.RepresentationTheory.Automorphic.Bessel.OpenCellMass
public import New.Spanning.Bessel.FillingData
import Lib.SiegelWeil.OneVector.SiegelClassSum

/-!
# Masses of spheres and of frames

For the data `D` and an infinite place `v`, the file defines the mass `sph_l` of the unit sphere of
`ℂ ^ l` and the product `fr_v = N ^ k sph_{k+1} ⋯ sph_r`. By the approximate formula for the ratio
of masses in consecutive ranks, the product of the `fr_v` over the infinite places is at most
`N ^ (k f) mass_k / mass_r` up to a factor close to one, where `f` is the number of infinite places
and `mass_l` is the mass `New.mass` in rank `l`.

## Main definitions and results

* `New.Data.unitSphereMass`, `New.Data.frameMass`: the numbers `sph_l` and `fr_v`.
* `New.Data.prod_frameMass_mul_le`: the upper bound for the product of the `fr_v`.
* `New.Data.prod_frameMass_mul_openCellConst_eq`: the product of the `fr_v` in terms of the
  constants `New.Filling.siegelConst` and `New.Shape.openCellConst`.

Notions from other files:
* `New.Data`: the data: a CM field `E` with `f` infinite places (the type `D.Φ`) and root
  discriminant `rd = D.rootDisc`, a generator `P.deltaE D.towerExp` of its different, a prime level
  `N`, a weight `b`, the length `x` of the prime sum, and ranks `r = k + 2 ϱ + 1`.
* `New.Data.shape`: the shape of the hermitian space `Y₀` of rank `r`, which is the sum of `ϱ`
  hyperbolic planes, a space `X₀` of rank `k` and a line.
* `New.mass E l`: the mass of the genus of the standard hermitian lattice `O_E ^ l`.
* `New.Filling.siegelConst`: `c_S = (π ^ k / ((k - 1)! N ^ k)) ^ f |disc E| ^ (1/4) vol(Ô) ^ k`.
* `New.Shape.openCellConst`: `c_G = vol U(k) (2 π ^ k / (k - 1)!) / vol U(r)`.
* `New.volÔ E`: the volume `vol(Ô) = (2 / rd) ^ f` of the integral finite adeles.
-/

@[expose] public section

noncomputable section

namespace New.Data

open Finset Real Filling Shape NumberField

variable {P : Parameters} (D : Data P)

/-- Since the prime level `N` is at least `2`, the number `N ^ k - 1` is positive. -/
lemma pow_sub_one_pos : (0 : ℝ) < D.N ^ D.k - 1 :=
  sub_pos.mpr (one_lt_pow₀ (mod_cast D.N_prime.one_lt) D.k_pos.ne')

/-- For the prime level `N` and the rank `k ≥ 1` of the data, the logarithm of `N ^ k / (N ^ k - 1)`
is at most `2 / N`. -/
lemma log_pow_div_pow_sub_one_le : log (D.N ^ D.k / (D.N ^ D.k - 1)) ≤ (2 / D.N : ℝ) := by
  have two_le_N : 2 ≤ D.N := D.N_prime.two_le
  have N_le_pow : D.N ≤ D.N ^ D.k := Nat.le_self_pow D.k_pos.ne' D.N
  have pred_pos : (0 : ℝ) < D.N ^ D.k - 1 := D.pow_sub_one_pos
  calc _ ≤ (D.N ^ D.k : ℝ) / (D.N ^ D.k - 1) - 1 := log_le_sub_one_of_pos (by positivity)
    _ = 1 / (D.N ^ D.k - 1) := by field
    _ ≤ 2 / D.N := by
      field_simp
      norm_cast
      lia

/-- The `r - k` errors `2 / 2 ^ ϱ` of the mass formula in the ranks between `k` and `r` add up to at
most `log (1 + b⁻⁹) - 2 f · 2/N`. -/
lemma sum_two_div_two_pow_le_log_sub :
    ∑ _i ∈ Ico D.k D.r, (2 / 2 ^ D.ϱ : ℝ) ≤ log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := by
  have h_error_budget : (D.r - D.k) * (2 / 2 ^ D.ϱ) + 2 * (D.f * (2 / D.N)) ≤
      2 * D.b⁻¹ ^ 9 / (D.b⁻¹ ^ 9 + 2) := D.le_of_hasLogBound
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub D.k_le_r]
  linarith [le_log_one_add_of_nonneg (x := D.b⁻¹ ^ 9) (by positivity)]

/-- The main term of `log (mass_{i+1} / mass_i)`, with `mass_l` the mass of the genus of `O_E ^ l`,
is `f ((i + 1/2) log rd + log i! - (i + 1) log 2π)`, with `rd` the root discriminant and `f` the
number of infinite places of `E`. The sum over `k ≤ i < r` of the differences between logarithm and
main term has absolute value at most `log (1 + b⁻⁹) - 2 f · 2/N`. -/
lemma abs_sum_log_mass_ratio_sub_le :
    |∑ i ∈ Ico D.k D.r, (log (mass D.E (i + 1)) - log (mass D.E i) -
      D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π)))| ≤
      log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := by
  refine (abs_sum_le_sum_abs _ _).trans <|
    (sum_le_sum fun i hi ↦ abs_log_mass_ratio_sub_le D.E i D.ϱ D.nat_le_of_hasLogBound
      (le_trans D.nat_le_of_hasLogBound (mem_Ico.mp hi).1)).trans
      D.sum_two_div_two_pow_le_log_sub

/-- At every infinite place `v`, the generator `ϖ` of the different of `E` has `2 ≤ |ϖ|_v ≤ b`,
where `b` is the weight of the data. -/
lemma apply_deltaE_mem_Icc (v : D.Φ) : v (P.deltaE D.towerExp).val ∈ Set.Icc 2 D.b :=
  ⟨D.le_of_hasLogBound, D.le_of_hasLogBound⟩

/-- The number `sph_l = (2π) ^ l / (|ϖ|_v ^ (l - 1 / 2) (l - 1)!)` at the infinite place `v`, where
`ϖ` generates the different of `E`. For `l ≥ 1` it is the mass of the unit sphere of `ℂ ^ l` for
the fibre measure `dy / d⟨y, y⟩`, when `ℂ` carries `2 / |ϖ|_v` and `ℝ` carries `|ϖ|_v ^ (-1 / 2)`
times Lebesgue measure. -/
def unitSphereMass (l : ℕ) (v : D.Φ) : ℝ :=
  (2 * π) ^ l / (v (P.deltaE D.towerExp).val ^ (l - 1 / 2 : ℝ) * (l - 1).factorial)

/-- The number `fr_v = N ^ k sph_{k+1} ⋯ sph_r` at the infinite place `v`, where `N` is the level,
`k ≤ r` are the ranks of the data and `sph_l` is `New.Data.unitSphereMass`. -/
def frameMass (v : D.Φ) : ℝ :=
  D.N ^ D.k * ∏ i ∈ Ico D.k D.r, D.unitSphereMass (i + 1) v

/-- The sphere mass `sph_l = D.unitSphereMass l v` is positive for every `l` and infinite place
`v`. -/
lemma unitSphereMass_pos (l : ℕ) (v : D.Φ) : 0 < D.unitSphereMass l v := by
  have hϖ : 0 < v (P.deltaE D.towerExp).val := InfinitePlace.pos_iff.mpr D.filling.deltaE_ne_zero
  unfold unitSphereMass
  positivity

/-- The frame mass `fr_v = D.frameMass v` is positive at every infinite place `v`. -/
lemma frameMass_pos (v : D.Φ) : 0 < D.frameMass v :=
  mul_pos (pow_pos (mod_cast D.N_prime.pos) _) (prod_pos fun _ _ ↦ D.unitSphereMass_pos _ v)

/-- The rank `r` of the data equals `k + (2 ϱ + 1)`, where `k` is the smaller rank of the data and
`ϱ` the number of hyperbolic planes. -/
lemma r_eq_k_add_two_mul_varrho_add_one : D.r = D.k + (2 * D.ϱ + 1) := by
  linarith only [D.r_add_one, D.m_eq_two_mul_varrho_add_two]

/-- The logarithm of the product of the sphere masses `sph_{i+1}` over the `f` infinite places is
`-f ((i + 1/2) log rd + log i! - (i + 1) log 2π)`, with `rd` the root discriminant of `E`. -/
lemma log_prod_unitSphereMass (i : ℕ) :
    log (∏ v : D.Φ, D.unitSphereMass (i + 1) v) =
      -(D.f * ((i + 1 / 2) * log D.rootDisc + log i.factorial - (i + 1) * log (2 * π))) := by
  have rd_pos : 0 < D.rootDisc := rootDiscr_pos D.E
  simp only [unitSphereMass, prod_div_distrib, prod_mul_distrib, prod_const, card_univ,
    Nat.add_sub_cancel]
  rw [Real.finsetProd_rpow _ _ fun v _ ↦ apply_nonneg v _, P.prod_deltaE_eq_rootDiscr_pow]
  simp (disch := positivity) only [log_div, log_mul, log_rpow, log_pow, Nat.cast_add, Nat.cast_one]
  ring

/-- The product of the sphere masses `sph_l = D.unitSphereMass l v` over all infinite places `v`
is positive. -/
lemma prod_unitSphereMass_pos (l : ℕ) : 0 < ∏ v : D.Φ, D.unitSphereMass l v :=
  prod_pos fun v _ ↦ D.unitSphereMass_pos l v

/-- The product of the sphere masses `sph_{k+1}, …, sph_r` over all infinite places is positive. -/
lemma prod_prod_unitSphereMass_pos :
    0 < ∏ i ∈ Ico D.k D.r, ∏ v : D.Φ, D.unitSphereMass (i + 1) v :=
  prod_pos fun i _ ↦ D.prod_unitSphereMass_pos (i + 1)

/-- The product of `fr_v = D.frameMass v = N ^ k sph_{k+1} ⋯ sph_r` over the `f = D.f` infinite
places `v` in `D.Φ` equals `(N ^ k) ^ f` times the product, over `k ≤ i < r`, of the products of
`sph_{i+1}` over the infinite places. -/
lemma prod_frameMass_eq_mul_prod :
    ∏ v : D.Φ, D.frameMass v =
      (D.N ^ D.k) ^ D.f * ∏ i ∈ Ico D.k D.r, ∏ v : D.Φ, D.unitSphereMass (i + 1) v := by
  simp only [frameMass, prod_mul_distrib, prod_const, card_univ]
  rw [prod_comm]

/-- Taking logarithms telescopes the mass ratios `mass_i / mass_{i+1}` against the sphere masses
`sph_{i+1}` over `k ≤ i < r`, bounding `log mass_r - log mass_k + log (∏_i ∏_v sph_{i+1,v})` above
by `log (1 + b⁻⁹) - 2 f (2 / N)`. -/
private lemma log_mass_sub_add_log_prod_unitSphereMass_le :
    log (mass D.E D.r) - log (mass D.E D.k) +
        log (∏ i ∈ Ico D.k D.r, ∏ v : D.Φ, D.unitSphereMass (i + 1) v) ≤
      log (1 + D.b⁻¹ ^ 9) - 2 * (D.f * (2 / D.N)) := by
  rw [log_prod fun i _ ↦ (D.prod_unitSphereMass_pos (i + 1)).ne',
    ← sum_Ico_sub (fun i : ℕ ↦ log (mass D.E i)) D.k_le_r, ← sum_add_distrib]
  simpa [log_prod_unitSphereMass, sub_eq_add_neg] using
    le_of_abs_le D.abs_sum_log_mass_ratio_sub_le

/-- The product of the sphere masses `sph_{k+1}, …, sph_r` over all infinite places satisfies
`(∏_{k ≤ i < r} ∏_v sph_{i+1,v}) · mass_r · (N^k / (N^k - 1))^(2f) ≤ (1 + b⁻⁹) · mass_k`. -/
private lemma prod_unitSphereMass_mul_mass_le :
    (∏ i ∈ Ico D.k D.r, ∏ v : D.Φ, D.unitSphereMass (i + 1) v) * mass D.E D.r *
        (D.N ^ D.k / (D.N ^ D.k - 1)) ^ (2 * D.f) ≤
      (1 + D.b⁻¹ ^ 9) * mass D.E D.k := by
  -- Take logarithms and combine the telescoping mass-ratio bound with the `N^k / (N^k - 1)` bound.
  have sphereProd_pos : 0 < ∏ i ∈ Ico D.k D.r, ∏ v : D.Φ, D.unitSphereMass (i + 1) v :=
    D.prod_prod_unitSphereMass_pos
  have mass_k_pos : 0 < mass D.E D.k := mass_pos D.E D.k
  have mass_r_pos : 0 < mass D.E D.r := mass_pos D.E D.r
  have ratio_pos : (0 : ℝ) < D.N ^ D.k / (D.N ^ D.k - 1) := div_pos
    (mod_cast pow_pos D.N_prime.pos _) D.pow_sub_one_pos
  have h_ratio : D.f * log (D.N ^ D.k / (D.N ^ D.k - 1)) ≤ D.f * (2 / D.N) :=
    mul_le_mul_of_nonneg_left D.log_pow_div_pow_sub_one_le D.f.cast_nonneg
  rw [← log_le_log_iff (by positivity) (by positivity)]
  simp (disch := positivity) only [log_mul, log_pow, Nat.cast_mul, Nat.cast_ofNat]
  linarith [D.log_mass_sub_add_log_prod_unitSphereMass_le, h_ratio]

/-- The product of the `fr_v = N ^ k sph_{k+1} ⋯ sph_r` over the `f` infinite places is at most
`(1 + b⁻⁹) (1 - N ^ (-k)) ^ (2 f) N ^ (k f) mass_k / mass_r`. The statement has `mass_r` and the
factor `(1 - N ^ (-k)) ^ (2 f)` moved to the left side. -/
lemma prod_frameMass_mul_le :
    (∏ v : D.Φ, D.frameMass v) * mass D.E D.r * (D.N ^ D.k / (D.N ^ D.k - 1)) ^ (2 * D.f) ≤
      (1 + D.b⁻¹ ^ 9) * ((D.N ^ D.k) ^ D.f * mass D.E D.k) := by
  rw [D.prod_frameMass_eq_mul_prod]
  linear_combination ((D.N : ℝ) ^ D.k) ^ D.f * D.prod_unitSphereMass_mul_mass_le

/-- The product of the `fr_v = N ^ k sph_{k+1} ⋯ sph_r` over the `f` infinite places `v` of `E`
satisfies `(∏ fr_v) c_G ^ f |disc E| ^ (ϱ / 2) = c_S N ^ (2 k f) vol(Ô) ^ (ϱ + 1 + 2 ϱ (ϱ + k))`. -/
lemma prod_frameMass_mul_openCellConst_eq :
    (∏ v : D.Φ, D.frameMass v) *
        (D.shape.openCellConst ^ D.f * (√√|NumberField.discr D.E| ^ D.ϱ) ^ 2) =
      D.filling.siegelConst * ((D.N ^ D.k) ^ D.f) ^ 2 *
        volÔ D.E ^ (D.ϱ + 1 + 2 * (D.ϱ * (D.ϱ + D.k))) := by
  have htc := TauCeti.prod_frameMass_mul_openCellConstant
    (P.differentIdeal_eq_span_deltaE (s := D.towerExp)) D.k D.ϱ (D.N : ℝ)
  have hvolU (n : ℕ) : TauCeti.unitaryGroupVolume n = volU n := by
    induction n with
    | zero => simp [volU]
    | succ n ih =>
      rw [TauCeti.unitaryGroupVolume_succ, ih, volU, volU, prod_range_succ, sphereDensity]
      simp
  have hframe (v : D.Φ) : D.frameMass v = (D.N : ℝ) ^ D.k * ∏ j ∈ range (2 * D.ϱ + 1),
      (2 * π) ^ (D.k + j + 1) / (D.k + j).factorial /
        v (P.deltaE D.towerExp).val ^ ((↑(D.k + j) : ℝ) + 1 / 2) := by
    rw [frameMass, D.r_eq_k_add_two_mul_varrho_add_one, prod_Ico_eq_prod_range,
      add_tsub_cancel_left]
    refine congrArg _ (prod_congr rfl fun j _ ↦ ?_)
    rw [unitSphereMass, Nat.add_sub_cancel, ← div_div, div_right_comm]
    congr 2
    push_cast
    ring
  have hcell : D.shape.openCellConst =
      TauCeti.unitaryGroupVolume D.k / TauCeti.unitaryGroupVolume (D.k + (2 * D.ϱ + 1)) *
        (2 * (π ^ D.k / (D.k - 1).factorial)) := by
    rw [hvolU, hvolU, ← D.r_eq_k_add_two_mul_varrho_add_one, openCellConst, Shape.k, Shape.r,
      card_X₀, card_rowIndex, sphereDensity, one_pow, mul_one, mul_div_assoc]
  have hdisc_nonneg : (0 : ℝ) ≤ |(NumberField.discr D.E : ℝ)| := abs_nonneg _
  have hdisc_ϱ : (√√|(NumberField.discr D.E : ℝ)| ^ D.ϱ) ^ 2 =
      |(NumberField.discr D.E : ℝ)| ^ ((D.ϱ : ℝ) / 2) := by
    rw [← pow_mul, mul_comm, pow_mul, sq_sqrt (sqrt_nonneg _), sqrt_eq_rpow,
      ← rpow_natCast, ← rpow_mul hdisc_nonneg]
    ring_nf
  have hdisc_quarter : √√|(NumberField.discr D.E : ℝ)| =
      |(NumberField.discr D.E : ℝ)| ^ (1 / 4 : ℝ) := by
    rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hdisc_nonneg]
    norm_num
  have hvolÔ : (volÔ D.E : ℝ) = (2 / rootDiscr D.E) ^ D.f := by
    rw [volÔ_eq, ← inv_pow, inv_div]
  have hN : ((D.N : ℝ) ^ D.k) ^ D.f ≠ 0 := by
    have : (0 : ℝ) < D.N := mod_cast D.N_prime.pos
    positivity
  have hpow : D.k + (D.ϱ + 1 + 2 * (D.ϱ * (D.ϱ + D.k))) = (2 * D.ϱ + 1) * (D.k + D.ϱ) + 1 := by
    ring
  rw [show (∏ v : D.Φ, D.frameMass v) *
        (D.shape.openCellConst ^ D.f * (√√|NumberField.discr D.E| ^ D.ϱ) ^ 2) =
      (∏ v : D.Φ, D.frameMass v) * D.shape.openCellConst ^ D.f *
        (√√|NumberField.discr D.E| ^ D.ϱ) ^ 2 by ring]
  simp_rw [hframe, hcell, hdisc_ϱ]
  rw [htc, siegelConst, Shape.k, card_X₀, show D.filling.N = D.N from rfl, hdisc_quarter,
    show Fintype.card (InfinitePlace (P.E D.towerExp)) = D.f from rfl,
    show Core.numInfPlaces D.E = D.f from rfl, ← hvolÔ, ← hpow, pow_add, pow_mul, div_pow, div_pow,
    div_pow]
  field_simp [hN]

end New.Data

end
