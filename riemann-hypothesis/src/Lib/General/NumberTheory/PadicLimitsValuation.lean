module

import TauCeti.Analysis.Normed.Ring.IteratedPower
import TauCeti.RingTheory.Valuation.ValuationSubring

import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Ring.Compact -- shake: keep (needed public by an exposed definition)
import TauCeti.RingTheory.Huber.Normed
public import Lib.ClassField.Places.ValuationSubrings
public import Lib.General.NumberTheory.CoefficientRings
public import Lib.PadicHodge.PeriodRings.AxTheorem
public import Lib.Cohomology.Etale.Basic
public import Lib.General.NumberTheory.ImaginaryQuadraticField

/-!
# Roots of unity as limits and the ℓ-adic valuation

The first section approximates the roots of unity ζ in ℂ_p with ζ^{q_p} = ζ by images of
integers of K = ℚ(√−d). The second collects properties of the ℓ-adic valuation and of coefficient
rings.

* `quadInt d` is the ring of integers of K inside ℂ, and a `PadicPlace p` fixes a map ιₚ : ℂ → ℂ_p.
* `primeNorm d p` is the number q_p, equal to p² if the Legendre symbol `chiK d p` = (p/d) is −1 and
  to p otherwise.
* v = `New.ellVal` is the normalised valuation on ℚ̄_ℓ = `PadicAlgCl ℓ`, truncated to 0 on elements
  of norm at least 1, so that its values lie in [0, ∞].
* O denotes a ring in `New.CoeffRing ℓ`: the ring of integers of a finite Galois extension of ℚ_ℓ
  inside ℚ̄_ℓ. `ThePrime ℓ` says that ℓ is prime.

## Main definitions and results

* `New.mem_normPairClosure_of_pow_eq`: an element `ζ` of `ℂ_p` with `ζ ^ q_p = ζ` is a
  limit of images of integers `α` of `K`, in such a way that the image of `α ᾱ` tends to
  `ζ ^ (p + 1)`.
* `New.CoeffRing.normLength`, `New.CoeffRing.normLength_addVal`: the rescaling of lengths of
  O-modules that sends the additive valuation of x to v(x), so that they become comparable for
  different O.

## Relation to the literature

Known result: Teichmüller representatives as limits of powers. Source: Serre, Local Fields, Chapter
II.
-/

@[expose] public section

namespace New

/-!
## Roots of unity as limits of integers of `K`

Proof idea: lift the residue of `ζ` to an integer `a` of `K` and take the powers `a ^ q_p ^ n`.
-/

section TeichmullerLimits

open NumberField Complex IsLocalRing QuadField ComplexConjugate
variable {p : ℕ} [hp : Fact p.Prime]

/-- A nonzero fixed point of the `q`-th power map has norm one when `q ≠ 1`. -/
private lemma norm_eq_one_of_pow_eq_self {q : ℕ} (hq_one : q ≠ 1) {y : ℂ_[p]}
    (hy_ne : y ≠ 0) (hy : y ^ q = y) : ‖y‖ = 1 := by
  by_contra h_norm
  apply hq_one
  apply pow_right_injective₀ (norm_pos_iff.mpr hy_ne) h_norm
  simpa only [norm_pow, pow_one] using congrArg norm hy

/-- If `x` and `y` have the same residue in the valuation ring of `ℂ_p`, `p ∣ q`, and `y ^ q = y`,
then the powers `x ^ (q ^ n)` tend to `y`. -/
lemma tendsto_pow_pow_of_residue_eq {q : ℕ} (hq : p ∣ q) {x y : valRingCp p}
    (hxy : residue (valRingCp p) x = residue (valRingCp p) y) (hy : y.val ^ q = y.val) :
    Filter.Tendsto (fun n : ℕ ↦ x.val ^ q ^ n) Filter.atTop (nhds y.val) := by
  have h_sub : ‖x.val - y.val‖ < 1 := (Valuation.residue_eq_residue_iff_sub_lt_one _).1 hxy
  have hq_norm : ‖(q : ℂ_[p])‖ < 1 := by
    calc
      ‖(q : ℂ_[p])‖ = ‖(q : ℚ_[p])‖ := by simpa using norm_algebraMap' ℂ_[p] (q : ℚ_[p])
      _ < 1 := Padic.norm_natCast_lt_one_iff.mpr hq
  exact TauCeti.tendsto_pow_pow_of_norm_sub_lt_one (Commute.all _ _)
    (mem_valRingCp.mp y.property) h_sub hq_norm hy

/-- A fixed point of Frobenius in a field of characteristic `p` lies in the prime field, so it is
the image of an integer. -/
private lemma exists_intCast_eq_of_frobenius_eq {k : Type*} [Field k] [CharP k p]
    {x : k} (hx : frobenius k p x = x) : ∃ n : ℤ, n = x :=
  (mem_bot_iff_intCast p k).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2 hx)

/-- In a field of characteristic `p`, let `e` satisfy `frobenius k p e = 1 - e` with
`2 * e - 1 ≠ 0`. Then every element `z` fixed by the square of Frobenius is of the form
`m + n * e` for integers `m, n`, with `frobenius k p z = m + n * (1 - e)`. -/
private lemma exists_intCast_add_mul_eq_of_frobenius_sq {k : Type*} [Field k] [CharP k p]
    {e z : k} (he : frobenius k p e = 1 - e) (hδ_ne : 2 * e - 1 ≠ 0)
    (hz : frobenius k p (frobenius k p z) = z) :
    ∃ m n : ℤ, (m : k) + n * e = z ∧ (m : k) + n * (1 - e) = frobenius k p z := by
  -- Frobenius negates both `z - z ^ p` and `2 e - 1`, so it fixes their quotient `n`.
  have hδ_frob : frobenius k p (2 * e - 1) = -(2 * e - 1) := by
    rw [map_sub, map_mul, map_one, he, map_ofNat]
    ring
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = (z - frobenius k p z) / (2 * e - 1) :=
    exists_intCast_eq_of_frobenius_eq
      (by rw [map_div₀, map_sub, hz, hδ_frob, div_neg, ← neg_div, neg_sub])
  rw [eq_div_iff hδ_ne] at hn
  -- Frobenius sends `z - n e` to `z ^ p - n (1 - e)`, and `z - z ^ p = n (2 e - 1)`.
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = z - n * e := exists_intCast_eq_of_frobenius_eq <| by
    rw [map_sub, map_mul, map_intCast, he]
    linear_combination hn
  rw [eq_sub_iff_add_eq] at hm
  exact ⟨m, n, hm, by simpa [he] using congrArg (frobenius k p) hm⟩

variable (d : ℕ) [PrimeSevenModEight d]

/-- The element `I * √d` lies in `quadInt d`. -/
lemma I_mul_sqrt_mem_quadInt : I * √d ∈ quadInt d := ⟨sqrtNegDInt d, by simp [two_mul]⟩

/-- Inert case of `QuadField.exists_map_eq_and_map_star_eq_pow`: when `chiK d p = -1`, an element
`z` fixed by the square of Frobenius is the image of an integer of `ℚ(√-d)` whose conjugate maps
to `frobenius k p z`. -/
private lemma QuadField.exists_map_eq_and_map_star_eq_pow_of_inert {k : Type*} [Field k] [CharP k p]
    (φ : 𝓞 (QuadField d) →+* k) {z : k} (h_inert : chiK d p = -1)
    (hz : frobenius k p (frobenius k p z) = z) :
    ∃ a : 𝓞 (QuadField d), φ a = z ∧ φ (star a) = frobenius k p z := by
  -- Frobenius acts as conjugation on `e = φ betaK`, where `betaK = (1 + √-d) / 2`. We write
  -- `z = m + n e` with `m`, `n` fixed by Frobenius and take `a = m + n betaK`.
  have hp_ne_two : p ≠ 2 := fun h_two ↦ by simp [h_two, chiK_two] at h_inert
  have he : frobenius k p (φ (betaK d)) = 1 - φ (betaK d) := by
    rw [frobenius_def, ← pow_one p, eq_comm, eq_map_betaK_pow_iff hp_ne_two, h_inert,
      show φ (sqrtNegDInt d) = 2 * φ (betaK d) - 1 by simp [map_ofNat]]
    ring
  -- `2 e - 1`, a square root of `-d`, has the `(p - 1)`-st power `-1`, so it is not `0`.
  have hδ_ne : 2 * φ (betaK d) - 1 ≠ 0 := fun h_zero ↦ by
    simpa [h_inert, h_zero, map_ofNat, Nat.sub_ne_zero_of_lt hp.out.one_lt]
      using chiK_eq_pow_of_sq_eq_neg hp_ne_two (map_sqrtNegDInt_sq φ)
  obtain ⟨m, n, hm, h_frob_z⟩ := exists_intCast_add_mul_eq_of_frobenius_sq he hδ_ne hz
  exact ⟨m + n * betaK d, by simp [hm], by simp [← h_frob_z, star_add, star_mul']⟩

/-- Let `p` be a prime, `d` a prime congruent to 7 modulo 8, and let `φ` map the integers of
`K = ℚ(√-d)` to a field of characteristic `p`. An element `z` with `z ^ q_p = z`, where
`q_p = primeNorm d p` is `p ^ 2` if the Legendre symbol `chiK d p = (p/d)` is `-1` and `p`
otherwise, is the image of an integer whose conjugate has the image `z ^ p`. -/
lemma QuadField.exists_map_eq_and_map_star_eq_pow {k : Type*} [Field k] [CharP k p]
    (φ : 𝓞 (QuadField d) →+* k) (z : k) (hz_pow : z ^ primeNorm d p = z) :
    ∃ a : 𝓞 (QuadField d), φ a = z ∧ φ (star a) = z ^ p := by
  rw [← frobenius_def]
  obtain h_not_inert | h_inert := em' (chiK d p = -1)
  · -- `q_p = p`: Frobenius fixes `z`, so a rational integer will do.
    have hz : frobenius k p z = z := by simpa [h_not_inert, frobenius_def] using hz_pow
    obtain ⟨n, rfl⟩ := exists_intCast_eq_of_frobenius_eq hz
    exact ⟨n, by simp⟩
  · -- `q_p = p²`: Frobenius applied twice fixes `z`.
    have hz : frobenius k p (frobenius k p z) = z := by
      simpa [h_inert, frobenius_def, sq, pow_mul] using hz_pow
    exact QuadField.exists_map_eq_and_map_star_eq_pow_of_inert d φ h_inert hz

variable [PadicPlace p]

omit [PrimeSevenModEight d] in
/-- The image of `I * √d` under `ιₚ` squares to `-d`. -/
lemma map_I_mul_sqrt_sq : ιₚ (I * √d) ^ 2 = -d := by
  simpa using congrArg (fun w : QuadField d ↦ ιₚ (w : ℂ)) (sqrtNegD_sq d)

/-- The closure in `ℂ_p²` of the set of images under `ιₚ` of the pairs `(α, α ᾱ)`, with `α` an
integer of `K = ℚ(√-d)`. -/
noncomputable def normPairClosure : Set (ℂ_[p] × ℂ_[p]) :=
  closure {(ιₚ a, ιₚ (a * conj a)) | a ∈ quadInt d}

/-- If `ζ` is an element of `ℂ_p` with `ζ ^ q_p = ζ`, where `q_p = primeNorm d p`
(`p ^ 2` if `chiK d p = -1`, else `p`), then `(ζ, ζ ^ (p + 1))` lies in `normPairClosure d`: it is a
limit of images under `ιₚ` of pairs `(α, α ᾱ)` with `α` an integer of `K = ℚ(√-d)`. -/
lemma mem_normPairClosure_of_pow_eq {ζ : ℂ_[p]} (hζ_pow : ζ ^ primeNorm d p = ζ) :
    (ζ, ζ ^ (p + 1)) ∈ normPairClosure d := by
  obtain rfl | hζ_ne := eq_or_ne ζ 0
  · exact subset_closure ⟨0, (quadInt d).zero_mem, by simp⟩
  set q := primeNorm d p
  have hq : p ∣ q := by simp [q, apply_ite]
  have hζ_norm := norm_eq_one_of_pow_eq_self (fun h ↦ hp.out.not_dvd_one (h ▸ hq)) hζ_ne hζ_pow
  -- Lift the residue of `ζ` to an integer `a` of `K` whose conjugate lifts that of `ζ ^ p`.
  let φ : 𝓞 (QuadField d) →+* valRingCp p :=
    ((ιₚ.domRestrict (QuadField d)).comp (algebraMap _ _)).codRestrict (valRingCp p)
      (norm_ringOfIntegers_le (ιₚ.domRestrict (QuadField d)))
  let z : valRingCp p := ⟨ζ, hζ_norm.le⟩
  obtain ⟨a, ha, ha_star⟩ := exists_map_eq_and_map_star_eq_pow d
    ((residue (valRingCp p)).comp φ) (residue _ z)
    ((map_pow (residue _) z _).symm.trans (congrArg _ (Subtype.ext hζ_pow)))
  have lim_a := tendsto_pow_pow_of_residue_eq hq ha hζ_pow
  have hz_p_pow : (z ^ p).val ^ q = (z ^ p).val := by
    change (ζ ^ p) ^ q = ζ ^ p
    rw [pow_right_comm, hζ_pow]
  have lim_star := tendsto_pow_pow_of_residue_eq hq ha_star hz_p_pow
  refine mem_closure_iff_seq_limit.2 ⟨_, fun n ↦ ⟨_, ⟨a ^ q ^ n, rfl⟩, rfl⟩, ?_⟩
  simpa [φ, RingHom.codRestrict, pow_succ'] using lim_a.prodMk_nhds (lim_a.mul lim_star)

end TeichmullerLimits

/-!
## The normalised ℓ-adic valuation and normalised lengths

We have v(x) = −log_ℓ |x| for |x| ≤ 1, with v(ℓ) = 1 and v(0) = ∞, and v(x) = 0 for |x| ≥ 1.
By this truncation, v is in general only subadditive on products (`New.ellVal_mul_le`). Each O is an
instance of `New.PadicIntegerRing`; in particular O/x is finite for x ≠ 0.
-/

section Valuation

open IsDiscreteValuationRing Real ENNReal NeZero

variable {ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ} {x y : PadicAlgCl ℓ} {c : NNReal}

/-! ### The valuation on ℚ̄_ℓ -/

/-- For `x`, `y` in ℚ̄_ℓ with `‖y‖ ≤ 1` and a real `c ≥ 0`, the inequality v(x) ≤ c + v(y) means
`ℓ ^ (-c) * ‖y‖ ≤ ‖x‖`, where v = `ellVal` is the normalised valuation. -/
lemma ellVal_le_add_iff (hy : ‖y‖ ≤ 1) :
    ellVal x ≤ c + ellVal y ↔ ℓ ^ (-c.toReal) * ‖y‖ ≤ ‖x‖ := by
  have hℓ : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  -- the cases `y = 0` and `x = 0` are immediate
  obtain rfl | hy_ne := eq_or_ne y 0
  · simp [ellVal]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy_ne
  obtain rfl | hx_ne := eq_or_ne x 0
  · simpa [ellVal, hy_ne] using (by positivity : 0 < (ℓ : ℝ) ^ (-c.toReal) * ‖y‖)
  -- away from `0`, take logarithms in base `ℓ`
  have hy_log : 0 ≤ -logb ℓ ‖y‖ := neg_nonneg.2 (logb_nonpos hℓ hy_pos.le hy)
  have h_val : ellVal x ≤ c + ellVal y ↔ -logb ℓ ‖x‖ ≤ c.toReal + -logb ℓ ‖y‖ := by
    simp [ellVal, hx_ne, hy_ne, ofReal_le_iff_le_toReal, toReal_add, toReal_ofReal hy_log]
  rw [h_val, ← le_div_iff₀ hy_pos, ← le_logb_iff_rpow_le hℓ (by positivity),
    logb_div (by simpa) hy_pos.ne']
  grind

/-- For `c ≥ 0`, the inequality v(x) ≤ c means `ℓ ^ (-c) ≤ ‖x‖`, where v = `ellVal`. -/
lemma ellVal_le_iff : ellVal x ≤ c ↔ ℓ ^ (-c.toReal) ≤ ‖x‖ := by
  simpa [ellVal] using ellVal_le_add_iff norm_one.le

/-- The truncated valuation of `x` vanishes exactly when its norm is at least one. -/
lemma ellVal_eq_zero_iff : ellVal x = 0 ↔ 1 ≤ ‖x‖ := by
  simpa using (ellVal_le_iff (x := x) (c := 0))

/-- An upper bound `c` for the normalised valuation of `x` gives the lower bound
`exp (-(c * log ℓ))` for its norm. -/
lemma exp_neg_mul_log_le_norm_of_ellVal_le (h : ellVal x ≤ c) :
    exp (-(c * log ℓ)) ≤ ‖x‖ := by
  calc exp (-(c * log ℓ)) = (ℓ : ℝ) ^ (-(c : ℝ)) := by
        simp [rpow_def_of_pos, NeZero.pos, mul_comm]
    _ ≤ ‖x‖ := ellVal_le_iff.1 h

/-- For `x`, `y` in ℚ̄_ℓ, `ellVal x ≤ ellVal y` holds if and only if `min ‖y‖ 1 ≤ ‖x‖`: the
truncated valuation compares norms in reverse order after capping `‖y‖` at one (so when `‖y‖ ≥ 1`
its valuation is zero and the comparison asks whether `1 ≤ ‖x‖`). -/
lemma ellVal_le_ellVal_iff : ellVal x ≤ ellVal y ↔ min ‖y‖ 1 ≤ ‖x‖ := by
  obtain hy | hy := le_total ‖y‖ 1
  · simpa [min_eq_left hy] using (ellVal_le_add_iff (x := x) (c := 0) hy)
  simp [min_eq_right hy, ellVal_eq_zero_iff.2 hy, ellVal_eq_zero_iff]

/-- For `x`, `y` in `intQpBar ℓ`, the valuation ring of ℚ̄_ℓ, `x` divides `y` exactly if
v(x) ≤ v(y), where v = `ellVal` is the normalised valuation. -/
lemma Selmer.dvd_iff_ellVal_le {x y : intQpBar ℓ} : x ∣ y ↔ ellVal x.val ≤ ellVal y.val := by
  rw [ellVal_le_ellVal_iff, min_eq_left (show ‖y.val‖ ≤ 1 from y.prop)]
  exact (Valuation.integer.isIntegers _).dvd_iff_le

/-- The valuation v = `ellVal` is antitone in the norm: if `‖y‖ ≤ ‖x‖`, then v(x) ≤ v(y). -/
lemma ellVal_le_ellVal (h_le : ‖y‖ ≤ ‖x‖) : ellVal x ≤ ellVal y :=
  ellVal_le_ellVal_iff.2 ((min_le_left _ _).trans h_le)

/-- For nonzero `x` and `y` in ℚ̄_ℓ, `ellVal (x * y)` equals
`ENNReal.ofReal (-logb ℓ ‖x‖ + -logb ℓ ‖y‖)`, truncating the sum of their signed valuations at
zero. -/
private lemma ellVal_mul_of_ne_zero (hx : x ≠ 0) (hy : y ≠ 0) :
    ellVal (x * y) = ENNReal.ofReal (-logb ℓ ‖x‖ + -logb ℓ ‖y‖) := by
  have hx_norm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hy_norm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  rw [ellVal, norm_mul, ite_eq_right (mul_ne_zero hx_norm hy_norm),
    logb_mul hx_norm hy_norm, neg_add]

/-- The normalised valuation v = `ellVal` on ℚ̄_ℓ (v(x) is the positive part of −log_ℓ ‖x‖, and v(0)
= ∞) is subadditive on products: v(xy) ≤ v(x) + v(y). -/
lemma ellVal_mul_le : ellVal (x * y) ≤ ellVal x + ellVal y := by
  -- if a factor is `0`, the right side is `∞`
  obtain rfl | hx := eq_or_ne x 0
  · simp [ellVal]
  obtain rfl | hy := eq_or_ne y 0
  · simp [ellVal]
  rw [ellVal_mul_of_ne_zero hx hy]
  -- for nonzero arguments this is subadditivity of the positive part, applied to logarithms
  simpa [ellVal, hx, hy] using (ofReal_add_le (p := -logb ℓ ‖x‖) (q := -logb ℓ ‖y‖))

/-- The truncated valuation is additive on products when both factors have norm at most one. -/
lemma Selmer.ellVal_mul_eq_add_of_norm_le_one (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ellVal (x * y) = ellVal x + ellVal y := by
  obtain rfl | hx_ne := eq_or_ne x 0
  · simp [ellVal]
  obtain rfl | hy_ne := eq_or_ne y 0
  · simp [ellVal]
  have hℓ : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  have h_nonneg (z : PadicAlgCl ℓ) (hz : ‖z‖ ≤ 1) : 0 ≤ -logb ℓ ‖z‖ :=
    neg_nonneg.2 (logb_nonpos hℓ (norm_nonneg z) hz)
  rw [ellVal_mul_of_ne_zero hx_ne hy_ne]
  simpa [ellVal, hx_ne, hy_ne] using ofReal_add (h_nonneg x hx) (h_nonneg y hy)

/-- The normalised valuation `ellVal` of `x ^ k` is `k` times that of `x`. -/
@[simp]
lemma ellVal_pow (k : ℕ) : ellVal (x ^ k) = k * ellVal x := by
  obtain rfl | hk := eq_or_ne k 0
  · simp [ellVal]
  obtain rfl | hx_ne := eq_or_ne x 0
  · simp [ellVal, hk]
  · simp [← mul_neg, ellVal, logb_pow, hx_ne]

/-- The normalised valuation of a nonzero natural number `n` in ℚ̄_ℓ is its ℓ-adic valuation. -/
lemma ellVal_natCast {n : ℕ} (hn : n ≠ 0) : ellVal (ℓ := ℓ) n = padicValNat ℓ n := by
  have h_norm : ‖(n : PadicAlgCl ℓ)‖ = ‖(n : ℚ_[ℓ])‖ := mod_cast PadicAlgCl.norm_extends ℓ n
  simp [hn, h_norm, Padic.norm_eq_zpow_neg_valuation, ellVal, logb_pow, Fact.out, NeZero.ne,
    Nat.padicValNat_def]

/-- The normalised valuation `ellVal` of `ℓ` is `1`. -/
@[simp]
lemma ellVal_ell : ellVal (ℓ : PadicAlgCl ℓ) = 1 := by
  simp [norm_p_eq_inv, ellVal, NeZero.ne, Fact.out]

/-- For each nonzero order, `ℚ̄_ℓ` has a primitive root of unity of norm `1`. -/
lemma exists_isPrimitiveRoot_norm_eq_one (n : ℕ) [NeZero n] :
    ∃ ζ : PadicAlgCl ℓ, IsPrimitiveRoot ζ n ∧ ‖ζ‖ = 1 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl ℓ) n
  exact ⟨ζ, hζ, (hζ.isOfFinOrder (NeZero.ne n)).norm_eq_one⟩

namespace CoeffRing

/-! ### Coefficient rings: units, lengths and finite quotients -/

variable (O) in
/-- A chosen uniformiser of the discrete valuation ring `O`. -/
protected noncomputable def uniformizer : ↑O := (exists_irreducible O).choose

variable (O) in
/-- The chosen uniformiser of `O` is irreducible. -/
lemma irreducible_uniformizer : Irreducible O.uniformizer := (exists_irreducible O).choose_spec

/-- Normalised length: the additive map sending n to n·v(ϖ) and ∞ to ∞, where ϖ is the chosen
uniformiser `O.uniformizer` and v(ℓ) = 1. -/
noncomputable def normLength : ℕ∞ →+ ℝ≥0∞ :=
  AddMonoidHom.ENatMap
    { toFun n := n * (-logb ℓ ‖O.uniformizer.val‖).toNNReal
      map_zero' := by simp
      map_add' := by simp [add_mul] }

/-- The normalised length of `∞` is `∞`. -/
lemma normLength_top : O.normLength ⊤ = ∞ := rfl

/-- The normalised length of `n` is `-n log_ℓ ‖ϖ‖`, with `ϖ` the chosen uniformiser of `O`. -/
lemma normLength_natCast (n : ℕ) :
    O.normLength n = n * ENNReal.ofReal (-logb ℓ ‖O.uniformizer.val‖) := rfl

/-- A length `k` over `O` has finite normalised length `O.normLength k` if and only if `k` is
finite. -/
lemma normLength_ne_top_iff {k : ℕ∞} : O.normLength k ≠ ⊤ ↔ k ≠ ⊤ := by
  cases k with
  | top => simp [normLength_top]
  | coe n => exact iff_of_true ENNReal.coe_ne_top (ENat.natCast_ne_top n)

/-- A length `k` over `O` whose normalisation `O.normLength k` has a finite bound is finite. -/
lemma ne_top_of_normLength_le {k : ℕ∞} {b : ℝ≥0∞}
    (hk : O.normLength k ≤ b) (hb : b ≠ ⊤) : k ≠ ⊤ :=
  O.normLength_ne_top_iff.1 (ne_top_of_le_ne_top hb hk)

/-- Let `O` be a coefficient ring, the ring of integers of a finite Galois extension of ℚ_ℓ inside
ℚ̄_ℓ, with chosen uniformiser ϖ. For x ∈ O, let `addVal O x` be the number of factors of ϖ in x, and
let the normalised length `normLength` send n to n·v(ϖ) (and ∞ to ∞). Then the normalised length of
`addVal O x` equals v(x), where v = `ellVal` equals −log_ℓ|·| on elements of ℚ̄_ℓ of norm ≤ 1,
normalised by v(ℓ) = 1. -/
@[simp]
lemma normLength_addVal (x : ↑O) : O.normLength (addVal O x) = ellVal x.val := by
  have hϖ : Irreducible O.uniformizer := O.irreducible_uniformizer
  obtain rfl | hx := eq_or_ne x 0
  · simp [ellVal, normLength_top]
  -- `x = u * ϖ ^ n` with `‖u‖ = 1`, and both sides are `n` times the valuation of `ϖ`
  obtain ⟨n, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hϖ
  have hu_norm : ‖(u : ↑O).val‖ = 1 := (isUnit_iff_norm_eq_one _).1 u.isUnit
  have h_pow_norm : ‖O.uniformizer.val ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_le_one O.uniformizer)
  have h_ellVal : ellVal ((u : ↑O).val * O.uniformizer.val ^ n) =
      n * ellVal O.uniformizer.val := by
    rw [Selmer.ellVal_mul_eq_add_of_norm_le_one hu_norm.le h_pow_norm,
      ellVal_eq_zero_iff.2 hu_norm.ge, zero_add, ellVal_pow]
  rw [addVal_def' u hϖ n, normLength_natCast]
  change _ = ellVal ((u : ↑O).val * O.uniformizer.val ^ n)
  rw [h_ellVal]
  simp [ellVal, hϖ.ne_zero]

/-- The normalised length of `k * g` is `k` times that of `g`, for `k` a natural number. -/
@[simp]
lemma normLength_natCast_mul (k : ℕ) (g : ℕ∞) : O.normLength (k * g) = k * O.normLength g := by
  simp [← nsmul_eq_mul]

/-- The normalised length is monotone. -/
@[gcongr]
lemma normLength_mono : Monotone O.normLength := fun a b hab ↦ by
  obtain ⟨c, rfl⟩ := le_iff_exists_add.1 hab
  simp

/-- A coefficient ring is an ℓ-adic integer ring; its quotients by nonzero ideals are finite, as
these ideals are open and the ring is compact. -/
noncomputable instance : PadicIntegerRing O ℓ where
  finiteQuotient hI := AddSubgroup.quotient_finite_of_isOpen _ (isOpen_iff.mpr hI)

end CoeffRing

end Valuation

end New
