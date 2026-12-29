module

import Mathlib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.SumTwoSquares
import TauCeti.Data.ZMod.IntUnitsPower
import TauCeti.FieldTheory.Galois.SquareRoot.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
public import Lib.ClassField.Grunwald
import Lib.Adelic.Reduction.FirstMinimumShortBases
import Lib.ClassField.Global.CMSplittingCharacters
import Lib.ClassField.Places.TameInertia
import Lib.General.NumberTheory.FrobeniusOrbits

/-!
# Split places over ℚ(√−d) and quadratic steps with prescribed splitting

Let `K = ℚ(√-d)` (`New.QuadField` d, d ≡ 3 mod 4). For a CM field `E` containing `K`, we study the
places of `E` above split places of `K` prime to `d` (`New.GaloisRep.IsSplitPrimeToDisc`). For
stably unramified `E`, above each such place of `K` one can be chosen so that neither it nor its
conjugate equals one of two given places. We also construct a quadratic step `E'` over any stably
unramified CM field `E` (`HasEnoughRootsOfUnity E 5040`: `E` contains a primitive 5040th root of
unity). The field `E'` contains `ℚ(√-D)` and has prescribed behaviour at the places over a given
integer `n`.

## Main definitions and results

* `New.GaloisRep.IsSplitPrimeToDisc.isSplit_of_below`: such a place differs from its complex
  conjugate.
* `New.GaloisRep.IsSplitPrimeToDisc.exists_place_above_ne`: if `E` satisfies
  `HasEnoughRootsOfUnity E 5040`, each such place of `K` has a place of `E` above it such that
  neither it nor its conjugate equals one of two given places.
* `New.GaloisRep.IsQuadraticStep`, `New.GaloisRep.exists_isQuadraticStep`: the step
  `E' = stepField χ`, for a character `χ` of `Gal(Ω/E)`, with the idele character of `χ`.

## Relation to the literature

Known; see `Lib.GaloisRep.Main.OddRank` for sources.
-/

@[expose] public section

namespace New.GaloisRep

section SplitPlaceCount

open NumberField Filter Ideal IsCyclotomicExtension.Rat Set Finset

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {d : ℕ} [HasQuadSubfield d E]
  {w : FinPlace E}

/-- A place `w` of `E` above a split place of `ℚ(√−d)` prime to `d`
(`New.GaloisRep.IsSplitPrimeToDisc`) is split: it differs from its complex conjugate. -/
lemma IsSplitPrimeToDisc.isSplit_of_below (hw : IsSplitPrimeToDisc (w.below (QuadField d))) :
    w.IsSplit :=
  fun h ↦ hw.isSplit_and_prime_q.1 (by rw [← below_star, h])

/-- For a finite set `S` of finite places of the CM field `E` and a nonzero natural number `ℓ`,
almost all finite places `w` satisfy three conditions: neither `w` nor its complex conjugate lies in
`S`, and `ℓ` does not lie in the prime ideal of `w`. -/
lemma eventually_notMem_star_notMem (ℓ : ℕ) [NeZero ℓ] (S : Finset (FinPlace E)) :
    ∀ᶠ w : FinPlace E in cofinite, w ∉ S ∧ star w ∉ S ∧ ↑ℓ ∉ w.asIdeal := by
  filter_upwards [S.eventually_cofinite_notMem, S.finite_toSet.star.eventually_cofinite_notMem,
    (finite_natCast_mem (K := E) ℓ).eventually_cofinite_notMem] with w h h_star h_ℓ
  exact ⟨h, by simpa using h_star, h_ℓ⟩

omit [IsCMField E] [HasQuadSubfield d E] in
/-- Let `E` be a number field containing a primitive `m`-th root of unity `ζ`,
let `p` be a prime, and let `S` be a finite set of finite places of `E` containing every place
whose prime ideal contains `p`. If `#S * λ(m) < φ(m)`, where `λ = ArithmeticFunction.carmichael`
and `φ = Nat.totient`, then `p ∣ m`. -/
private lemma dvd_of_card_mul_carmichael_lt_totient {m p : ℕ} [Fact p.Prime] {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) {S : Finset (FinPlace E)}
    (hS : ∀ v : FinPlace E, (p : 𝓞 E) ∈ v.asIdeal → v ∈ S)
    (hk : #S * ArithmeticFunction.carmichael m < m.totient) : p ∣ m := by
  have : NeZero m := ⟨by rintro rfl; simp at hk⟩
  classical
  -- If `p` does not divide `m`, each prime of `ℚ(ζ_m)` above `p` has residue degree at most the
  -- Carmichael exponent `λ(m)`, giving `φ(m) ≤ #S * λ(m)`.
  by_contra h_not
  have hp : p.Prime := Fact.out
  obtain ⟨K, _⟩ : ∃ K : IntermediateField ℚ E, IsCyclotomicExtension {m} ℚ K :=
    ⟨_, hζ.intermediateField_adjoin_isCyclotomicExtension _⟩
  obtain ⟨x, hx⟩ := ZMod.isUnit_prime_of_not_dvd hp h_not
  have h_order : orderOf (p : ZMod m) ≤ ArithmeticFunction.carmichael m := by
    rw [← hx, orderOf_units, ArithmeticFunction.carmichael_eq_exponent']
    exact Monoid.orderOf_le_exponent Monoid.ExponentExists.of_finite x
  have h_sum : m.totient =
      ((span {(p : ℤ)}).primesOver (𝓞 K)).ncard * orderOf (p : ZMod m) :=
    (TauCeti.NumberField.ncard_primesOver_mul_orderOf_eq_totient (K := K) p h_not).symm
  grw [h_sum, h_order,
    ncard_le_ncard (t := ↑(S.image fun v ↦ (v.below K).asIdeal)) ?_,
    ncard_coe_finset, card_image_le] at hk
  · exact hk.false
  · rintro P hP
    obtain ⟨v, ⟨⟩⟩ := FinPlace.comap_surjective (algebraMap K E)
      ⟨P, hP.1, ne_bot_of_mem_primesOver (by simpa using hp.ne_zero) hP⟩
    exact mem_image_of_mem _ (hS v (by simpa using hP.2.over.le))

/-- Let `E` contain a primitive 5040th root of unity and contain `K = ℚ(√−d)`, let `u` be a split
place of `K` prime to `d` (`New.GaloisRep.IsSplitPrimeToDisc`), and let `a`, `b` be places of `E`.
Then some place `v` of `E` lies above `u` such that neither `v` nor its conjugate equals `a` or
`b`. -/
lemma IsSplitPrimeToDisc.exists_place_above_ne [HasEnoughRootsOfUnity E 5040]
    {u : FinPlace (QuadField d)} (hu : IsSplitPrimeToDisc u) (a b : FinPlace E) :
    ∃ v : FinPlace E, v.below (QuadField d) = u ∧ v ≠ a ∧ star v ≠ a ∧ v ≠ b ∧ star v ≠ b := by
  classical
  -- At most four primes of `E` lie above `u.q`, so `u.q` divides any divisor `m` of `5040` with
  -- `4 λ(m) < φ(m)`. Both `80` and `63` violate `φ(m) ≤ 4 λ(m)` and they are coprime.
  by_contra
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E 5040
  obtain ⟨-, hp, h_over⟩ := hu.isSplit_and_prime_q
  have : Fact u.q.Prime := ⟨hp⟩
  have hS : ∀ v : FinPlace E, (u.q : 𝓞 E) ∈ v.asIdeal →
      v ∈ ({a, b, star a, star b} : Finset (FinPlace E)) := fun v hv ↦ by
    grind [=_ below_star, star_star, (h_over (v.below _)).mpr (by simpa using hv)]
  have h_dvd (m e : ℕ) (hm : 5040 = e * m)
      (hk : 4 * ArithmeticFunction.carmichael m < m.totient) : u.q ∣ m :=
    dvd_of_card_mul_carmichael_lt_totient (hζ.pow (by lia) hm) hS
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ card_le_four) hk)
  have h80 : 4 * ArithmeticFunction.carmichael 80 < Nat.totient 80 := by
    rw [show 80 = 2 ^ 4 * 5 by decide, ArithmeticFunction.carmichael_mul (by decide),
      ArithmeticFunction.carmichael_two_pow_of_ne_two (by decide),
      ArithmeticFunction.carmichael_of_prime (by decide : Nat.Prime 5)]
    decide
  have h63 : 4 * ArithmeticFunction.carmichael 63 < Nat.totient 63 := by
    rw [show 63 = 3 ^ 2 * 7 by decide, ArithmeticFunction.carmichael_mul (by decide),
      ArithmeticFunction.carmichael_pow_of_prime_ne_two 2 (by decide : Nat.Prime 3) (by decide),
      ArithmeticFunction.carmichael_of_prime (by decide : Nat.Prime 7)]
    decide
  exact hp.not_dvd_one (Nat.dvd_gcd (h_dvd 80 63 rfl h80) (h_dvd 63 80 rfl h63))

end SplitPlaceCount

section QuadraticStep

open NumberField IsDedekindDomain HeightOneSpectrum Ideal Nat ZMod decompGroup QZChar
  Cohomology QuadField algebraMap

/-- For `R ≠ 0` divisible by `4` and `n ≠ 0` there is `D ≡ -1 (mod R)` that is a norm `α * star α`
from `𝓞 E` and such that `-D` is a uniformiser at some place `P` prime to `n`. -/
lemma exists_norm_uniformiser (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [HasEnoughRootsOfUnity E 5040] {R n : ℕ} (hR : R ≠ 0) (h4 : 4 ∣ R) (hn : n ≠ 0) :
    ∃ (D : ℕ) (α : 𝓞 E) (P : FinPlace E),
      R ∣ D + 1 ∧ α * star α = D ∧ ↑n ∉ P.asIdeal ∧
      P.valuation E ↑(-D : 𝓞 E) = WithZero.exp (-1) := by
  obtain ⟨i, ω, hi_sq, hi_star, hω_trace, hω_norm⟩ :=
    HasEnoughRootsOfUnity.exists_mul_self_eq_neg_one_and_mul_star_eq_two (E := E)
  obtain ⟨j, b, _, hRb⟩ := exists_eq_two_pow_mul_odd hR
  let C : ℕ := 1 + b * (2 + 8 * b)
  have hC : C.Coprime R := by cases j <;> simp [hRb, C, coprime_mul_iff_right, parity_simps]
  have : NeZero R := ⟨hR⟩
  obtain ⟨q, hq_large, hq, hq_mod⟩ : ∃ q > C * n * absNorm (differentIdeal ℤ (𝓞 E)),
      q.Prime ∧ (q : ZMod R) = (-unitOfCoprime C hC)⁻¹ :=
    forall_exists_prime_gt_and_eq_mod (-unitOfCoprime C hC)⁻¹.isUnit _
  have hD : R ∣ C * q + 1 :=
    (natCast_eq_zero_iff ..).mp (by simp [hq_mod, neg_add_eq_zero])
  have : Fact q.Prime := ⟨hq⟩
  have hq_mod_four : q % 4 ≠ 3 := by grind [h4.trans hD, Nat.mul_mod C q 4]
  obtain ⟨s, t, hst⟩ : ∃ s t : ℕ, s ^ 2 + t ^ 2 = q := Prime.sq_add_sq hq_mod_four
  obtain ⟨P, hP⟩ := FinPlace.exists_natCast_mem E q
  obtain ⟨⟨hCP, hnP⟩, h_different⟩ :
      (↑C ∉ P.asIdeal ∧ ↑n ∉ P.asIdeal) ∧ ↑(absNorm (differentIdeal ℤ (𝓞 E))) ∉ P.asIdeal := by
    simpa [hq.dvd_mul, ← P.natCast_mem_iff_dvd hP, hn, C, NeZero.ne] using
      fun h ↦ eq_zero_of_dvd_of_lt h hq_large
  refine ⟨C * q, (1 + 2 * b * ω) * (s + t * i), P, hD, ?_, hnP, ?_⟩
  · have h_star : star ((1 + 2 * (b : 𝓞 E) * ω) * (s + t * i)) =
        (1 + 2 * (b : 𝓞 E) * star ω) * (s - t * i) := by simp [hi_star, sub_eq_add_neg]
    rw [h_star]; push_cast [C, ← hst]
    linear_combination ((s : 𝓞 E) ^ 2 - (t : 𝓞 E) ^ 2 * i * i) *
        (2 * (b : 𝓞 E) * hω_trace + 4 * (b : 𝓞 E) ^ 2 * hω_norm) -
      (1 + 2 * (b : 𝓞 E) + 8 * (b : 𝓞 E) ^ 2) * (t : 𝓞 E) ^ 2 * hi_sq
  · have h_unram : ↑q ∉ P.asIdeal ^ 2 :=
      fun hq2 ↦ h_different (le_of_dvd (dvd_differentIdeal_of_mem_sq hq2) (absNorm_mem _))
    have hq_val : P.intValuation q = WithZero.exp (-1) := by
      simp [hP, h_unram, intValuation_eq_exp_neg_multiplicity,
        multiplicity_eq_of_dvd_of_not_dvd (k := 1), NeZero.ne]
    exact (valuation_of_algebraMap ..).trans (by simp [hCP, hq_val])

/-! ### Kummer sign homomorphism and quadratic character -/

section KummerSign

open scoped Classical

variable {E : Type} [Field E] [EmbeddedNumberField E] {b c : Ω} {x : E}

private lemma sqrtSign_spec (hc : c ^ 2 = algebraMap E Ω x) (g : Gal(Ω/E)) :
    (((if g c = c then 1 else -1 : ℤˣ) : ℤ) : Ω) * c = g c := by
  split_ifs with h
  · simp [h]
  · simp [(g.apply_eq_or_eq_neg_of_sq_eq hc).resolve_left h]

/-- The Kummer sign homomorphism `Gal(Ω/E) →* ℤˣ` (`{±1}`) sending `g` to `g c / c`. -/
private noncomputable def sqrtSign (hc : c ^ 2 = algebraMap E Ω x) (hc_ne : c ≠ 0) :
    Gal(Ω/E) →* ℤˣ :=
  let ε (g : Gal(Ω/E)) : ℤˣ := if g c = c then 1 else -1
  have hε (g : Gal(Ω/E)) : ((ε g : ℤ) : Ω) * c = g c := sqrtSign_spec hc g
  MonoidHom.mk' ε fun g h ↦
      Units.ext <| Int.cast_injective (α := Ω) <| mul_right_cancel₀ hc_ne <| by
    calc ((ε (g * h) : ℤ) : Ω) * c = g (h c) := hε (g * h)
      _ = g (((ε h : ℤ) : Ω) * c) := by rw [hε h]
      _ = ((ε h : ℤ) : Ω) * (((ε g : ℤ) : Ω) * c) := by simp [hε g]
      _ = ((↑(ε g * ε h) : ℤ) : Ω) * c := by push_cast; ring

private lemma sqrtSign_mul_self (hc : c ^ 2 = algebraMap E Ω x) (hc_ne : c ≠ 0) (g : Gal(Ω/E)) :
    ((sqrtSign hc hc_ne g : ℤ) : Ω) * c = g c := sqrtSign_spec hc g

/-- Let `b ≠ 0` be a square root of `x` such that `cmConj b` is a square root of `star x`. Since
`conjGal g` is `g` conjugated by `cmConj`, it sends `b` to `cmConj (g (cmConj b))`, so the Kummer
sign of `conjGal g` on `b` is the sign of `g` on `cmConj b`. -/
private lemma sqrtSign_conjGal [IsCMField E] (hb : b ^ 2 = algebraMap E Ω x)
    (hb_conj : cmConj b ^ 2 = algebraMap E Ω (star x)) (hb_ne : b ≠ 0) (g : Gal(Ω/E)) :
    sqrtSign hb hb_ne (conjGal g) = sqrtSign hb_conj (by simpa using hb_ne) g :=
  Units.ext <| Int.cast_injective (α := Ω) <| mul_right_cancel₀ hb_ne <| by
    rw [sqrtSign_mul_self]
    calc (conjGal g) b = cmConj (g (cmConj b)) := rfl
      _ = cmConj (((sqrtSign hb_conj (by simpa using hb_ne) g : ℤ) : Ω) * cmConj b) := by
        rw [sqrtSign_mul_self]
      _ = _ := by simp

private noncomputable def signToQZ : ℤˣ →* Multiplicative QZ :=
  (QZ.ofZMod 2).toMultiplicative.comp
    (AddEquiv.toMultiplicativeRight TauCeti.additiveIntUnitsAddEquiv).toMonoidHom

private lemma signToQZ_eq_one_iff (u : ℤˣ) : signToQZ u = 1 ↔ u = 1 := by
  apply map_eq_one_iff signToQZ
  exact QZ.ofZMod_injective.comp TauCeti.additiveIntUnitsAddEquiv.injective

/-- The quadratic character `Gal(Ω/E) → ℚ/ℤ` of `E(b)`, composing `sqrtSign` with `ℤˣ ↪ ℚ/ℤ`. -/
private noncomputable def sqrtChar (hb : b ^ 2 = algebraMap E Ω x) (hb_ne : b ≠ 0) :
    QZChar Gal(Ω/E) :=
  ⟨fun g ↦ Multiplicative.toAdd (signToQZ (sqrtSign hb hb_ne g)),
    ((isLocallyConstant_smul b).comp fun c ↦
      Multiplicative.toAdd (signToQZ (if c = b then 1 else -1))).continuous,
    fun g h ↦ by simp⟩

private lemma two_nsmul_sqrtChar (hb : b ^ 2 = algebraMap E Ω x) (hb_ne : b ≠ 0) :
    2 • sqrtChar hb hb_ne = 0 := by
  ext g; change 2 • Multiplicative.toAdd (signToQZ (sqrtSign hb hb_ne g)) = 0
  rw [← ofAdd_eq_one, ofAdd_nsmul, ofAdd_toAdd, ← map_pow, Int.units_sq, map_one]

private lemma mem_ker_sqrtChar_iff (hb : b ^ 2 = algebraMap E Ω x) (hb_ne : b ≠ 0) (g : Gal(Ω/E)) :
    g ∈ ker (sqrtChar hb hb_ne) ↔ g b = b := by
  change signToQZ (sqrtSign hb hb_ne g) = 1 ↔ _
  rw [signToQZ_eq_one_iff]; simp [sqrtSign]

/-- `symmetrize` adds the values of the character at `g` and at `conjGal g`. Both are images
of Kummer signs `±1` under the injective map `signToQZ` into `ℚ/ℤ`, so their sum is `0`
exactly when the two signs multiply to `1`. -/
private lemma symmetrise_sqrtChar_eq_zero_iff [IsCMField E] (hb : b ^ 2 = algebraMap E Ω x)
    (hb_ne : b ≠ 0) (g : Gal(Ω/E)) :
    (symmetrize (sqrtChar hb hb_ne)).val g = 0 ↔
      sqrtSign hb hb_ne g * sqrtSign hb hb_ne (conjGal g) = 1 := by
  rw [← ofAdd_eq_one]
  change Multiplicative.ofAdd (Multiplicative.toAdd (signToQZ (sqrtSign hb hb_ne g)) +
    Multiplicative.toAdd (signToQZ (sqrtSign hb hb_ne (conjGal g)))) = 1 ↔ _
  rw [ofAdd_add, ofAdd_toAdd, ofAdd_toAdd, ← map_mul, signToQZ_eq_one_iff]

/-- `symmetrize (sqrtChar hb hb_ne)` vanishes at `g` iff `g` fixes `c * b * cmConj b`. -/
private lemma symmetrise_sqrtChar_apply_eq_zero_iff [IsCMField E] (hb : b ^ 2 = algebraMap E Ω x)
    (hb_conj : cmConj b ^ 2 = algebraMap E Ω (star x)) (hb_ne : b ≠ 0) {a : E} (ha : a ≠ 0)
    (g : Gal(Ω/E)) :
    (symmetrize (sqrtChar hb hb_ne)).val g = 0 ↔
      g (algebraMap E Ω a * b * cmConj b) = algebraMap E Ω a * b * cmConj b := by
  rw [symmetrise_sqrtChar_eq_zero_iff, sqrtSign_conjGal hb hb_conj hb_ne]
  have h_act : g (algebraMap E Ω a * b * cmConj b) =
      ((↑(sqrtSign hb hb_ne g * sqrtSign hb_conj (by simpa using hb_ne) g) : ℤ) : Ω) *
        (algebraMap E Ω a * b * cmConj b) := by
    rw [_root_.map_mul, _root_.map_mul, AlgEquiv.commutes, ← sqrtSign_mul_self hb hb_ne g,
      ← sqrtSign_mul_self hb_conj (by simpa using hb_ne) g]; push_cast; ring
  rw [h_act]
  exact ⟨fun h ↦ by simp [h], fun h ↦ Units.ext <| Int.cast_injective (α := Ω) <|
    mul_right_cancel₀ (b := algebraMap E Ω a * b * cmConj b) (by simp [ha, hb_ne])
      (by simpa using h)⟩

/-- Inertia at `P` and `star P` surjects onto `{±1}²` under `g ↦ (sqrtSign g, sqrtSign gᶜ)`. -/
private lemma exists_mul_mem_ker_symmetrise_inf_ker [IsCMField E] (hb : b ^ 2 = algebraMap E Ω x)
    (hb_ne : b ≠ 0) {n : ℕ} {P : FinPlace E} (hnP : ↑n ∉ P.asIdeal)
    {σ : decompGroup Gal(Ω/E) (placeOver P)}
    (hσ_inertia : σ ∈ inertiaGroup (decompGroup Gal(Ω/E) (placeOver P)) (placeOver P))
    (hσ_sym : (symmetrize (sqrtChar hb hb_ne)).val σ ≠ 0) {H : Subgroup Gal(Ω/E)}
    (hH : inertiaAbove {v : FinPlace E | ↑n ∉ v.asIdeal ∧ v.q ≤ P.q} ⊆ H) (g : Gal(Ω/E)) :
    ∃ h ∈ H, g * h ∈ ker (symmetrize (sqrtChar hb hb_ne)) ⊓ ker (sqrtChar hb hb_ne) := by
  let s := sqrtSign hb hb_ne
  let Ψ : Gal(Ω/E) →* ℤˣ × ℤˣ := s.prod (s.comp conjGal)
  have hσH : (σ : Gal(Ω/E)) ∈ H := hH ⟨P, ⟨hnP, le_rfl⟩, _, P.isPlaceOver_placeOver, hσ_inertia⟩
  have hσH' : conjGal (σ : Gal(Ω/E)) ∈ H :=
    hH ⟨star P, by simp [hnP], _, P.isPlaceOver_placeOver.conjPlace_star,
      hσ_inertia.conjPlace_conjGal⟩
  have hσ_ne : s σ ≠ s (conjGal σ) := fun h_eq ↦
    hσ_sym ((symmetrise_sqrtChar_eq_zero_iff hb hb_ne σ).mpr (by rw [h_eq, Int.units_mul_self]))
  have ⟨he₁, he₂⟩ : ((-1, 1) : ℤˣ × ℤˣ) ∈ H.map Ψ ∧ ((1, -1) : ℤˣ × ℤˣ) ∈ H.map Ψ := by
    have h_neg := Int.units_ne_iff_eq_neg.mp hσ_ne.symm
    have h_pair : (s σ, -s σ) ∈ H.map Ψ ∧ (-s σ, s σ) ∈ H.map Ψ :=
      ⟨⟨σ, hσH, Prod.ext rfl h_neg⟩, ⟨conjGal σ, hσH', by simp [Ψ, h_neg]⟩⟩
    rcases Int.units_eq_one_or (s σ) with h | h
    · simpa only [h] using h_pair.symm
    · simpa only [h, neg_neg] using h_pair
  have h_surj : H.map Ψ = ⊤ := eq_top_iff.mpr fun ⟨u, v⟩ _ ↦ by
    have hu : (u, (1 : ℤˣ)) ∈ H.map Ψ := by
      rcases Int.units_eq_one_or u with rfl | rfl <;> [exact one_mem _; exact he₁]
    have hv : ((1 : ℤˣ), v) ∈ H.map Ψ := by
      rcases Int.units_eq_one_or v with rfl | rfl <;> [exact one_mem _; exact he₂]
    simpa using mul_mem hu hv
  obtain ⟨h, hh, hΨ⟩ := Subgroup.mem_map.mp (h_surj.symm ▸ Subgroup.mem_top (Ψ g)⁻¹)
  have hΨ_mul : Ψ (g * h) = 1 := by rw [_root_.map_mul, hΨ, mul_inv_cancel]
  have hs₁ : s (g * h) = 1 := congrArg Prod.fst hΨ_mul
  have hs₂ : s (conjGal (g * h)) = 1 := congrArg Prod.snd hΨ_mul
  exact ⟨h, hh, (symmetrise_sqrtChar_eq_zero_iff hb hb_ne _).mpr (by rw [hs₁, hs₂, one_mul]),
    by change signToQZ (s (g * h)) = 1; rw [hs₁, map_one]⟩

end KummerSign

/-- Local test: if `c ^ 2 = x` and `1 - x * u ^ 2 ∈ w ^ k` with `4 ∉ w ^ k`, then the decomposition
group at `A` over `w` fixes `c`. -/
lemma apply_sqrt_eq_self_of_mem_pow {E : Type*} [Field E] [EmbeddedNumberField E] {A : ClosurePlace}
    {w : FinPlace E} (hA : IsPlaceOver A w) {k : ℕ} (hk : 4 ∉ w.asIdeal ^ k) {g : Gal(Ω/E)}
    (hg : g ∈ decompGroup Gal(Ω/E) A) {c : Ω} {x u : 𝓞 E} (hc : c ^ 2 = algebraMap E Ω x)
    (hu : 1 - x * u ^ 2 ∈ w.asIdeal ^ k) : g c = c := by
  refine (g.apply_eq_or_eq_neg_of_sq_eq hc).resolve_right fun h_neg ↦ ?_
  let a : Ω := 1 + c * algebraMap E Ω u
  let a' : Ω := 1 - c * algebraMap E Ω u
  have h_val : A.valuation a' = A.valuation a := by
    rw [← show g • a = a' by simp [a, a', h_neg, sub_eq_add_neg]]; exact val_smul hg a
  have h_two : A.valuation (a' + a) ≤ A.valuation a := A.valuation.map_add_le h_val.le le_rfl
  have h_sum : algebraMap E Ω (4 : 𝓞 E) = (a' + a) * (a' + a) := by norm_num [a, a', map_ofNat]
  have h_prod : algebraMap E Ω (1 - x * u ^ 2 : 𝓞 E) = a * a' := by simp [a, a', ← hc]; ring
  have h_four : A.valuation (algebraMap E Ω (4 : 𝓞 E)) ≤
      A.valuation (algebraMap E Ω (1 - x * u ^ 2 : 𝓞 E)) := by
    simpa only [h_sum, h_prod, _root_.map_mul, h_val] using mul_le_mul' h_two h_two
  rw [← intValuation_le_pow_iff_mem, ← valuation_of_algebraMap (K := E)] at hk hu
  exact hk (((hA.isEquiv ..).mp h_four).trans hu)

/-- Chinese remainder step for `exists_real_twist`: given a linear order on `FinPlace E`, `n ≠ 0`,
`k ≠ 0`, and `α : 𝓞 E`, there is a nonzero `s : 𝓞 E` such that for every `w ∣ n`, `s` is congruent
to `α` (when `star w < w`) or `1` modulo `w ^ k`, and `star s` is congruent to `star α` (when
`w < star w`) or `1` modulo `w ^ k`. -/
private lemma exists_ne_zero_sub_ite_mem_pow {E : Type*} [Field E] [NumberField E] [IsCMField E]
    [LinearOrder (FinPlace E)] {n k : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) (α : 𝓞 E) :
    ∃ s : 𝓞 E, s ≠ 0 ∧
      (∀ w : FinPlace E, ↑n ∈ w.asIdeal → s - (if star w < w then α else 1) ∈ w.asIdeal ^ k) ∧
      ∀ w : FinPlace E, ↑n ∈ w.asIdeal →
        star s - (if w < star w then star α else 1) ∈ w.asIdeal ^ k := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨s, h_mod⟩ : ∃ s : 𝓞 E, ∀ w : FinPlace E, ↑n ∈ w.asIdeal →
      s - (if star w < w then α else 1) ∈ w.asIdeal ^ k := by
    simpa using exists_forall_sub_mem_ideal (s := (finite_natCast_mem n).toFinset) asIdeal
      (fun _ ↦ k) (by simp [prime]) (fun _ _ _ _ hne h ↦ hne (HeightOneSpectrum.ext h))
      fun w ↦ if star w.val < w then α else 1
  have h_mod_star (w : FinPlace E) (hw : ↑n ∈ w.asIdeal) :
      star s - (if w < star w then star α else 1) ∈ w.asIdeal ^ k := by
    simpa [starRingEnd_apply, apply_ite star] using le_comap_pow _ k (h_mod (star w) (by simpa))
  by_cases hs_zero : s = 0
  · have h_empty (w : FinPlace E) (hw : ↑n ∈ w.asIdeal) : False := by
      refine one_notMem w.asIdeal ?_
      by_cases hlt : star w < w
      · exact pow_le_self hk (neg_mem_iff.mp (by simpa [hs_zero, hlt.not_gt] using h_mod_star w hw))
      · exact pow_le_self hk (neg_mem_iff.mp (by simpa [hs_zero, hlt] using h_mod w hw))
    exact ⟨1, one_ne_zero, fun w hw ↦ (h_empty w hw).elim, fun w hw ↦ (h_empty w hw).elim⟩
  exact ⟨s, hs_zero, h_mod, h_mod_star⟩

/-- Gluing at the places over `n`: let `α * star α = D` with `D ≡ -1 (mod w ^ k)` for all `w ∣ n`.
Then there is a nonzero real `t` such that at every `w ∣ n` either `α * t` is the inverse of a
square modulo `w ^ k`, or `star w = w` and `w` is prime to `2 * α * t`. -/
lemma exists_real_twist {E : Type*} [Field E] [NumberField E] [IsCMField E]
    [HasEnoughRootsOfUnity E 5040]
    {n k D : ℕ} (hn : n ≠ 0) (hk : k ≠ 0) {α : 𝓞 E} (hα : α * star α = D)
    (hD : ∀ w : FinPlace E, ↑n ∈ w.asIdeal → ↑(D + 1) ∈ w.asIdeal ^ k) :
    ∃ t : 𝓞 E, t ≠ 0 ∧ star t = t ∧ ∀ w : FinPlace E, ↑n ∈ w.asIdeal →
      (∃ u : 𝓞 E, 1 - α * t * u ^ 2 ∈ w.asIdeal ^ k) ∨
      star w = w ∧ α * t ∉ w.asIdeal ∧ 2 ∉ w.asIdeal := by
  obtain ⟨i, hi, -⟩ : ∃ i : 𝓞 E, i * i = -1 ∧ star i = -i :=
    HasEnoughRootsOfUnity.exists_mul_self_eq_neg_one
  obtain ⟨_, -⟩ := exists_wellFoundedLT (FinPlace E)
  -- Choose a nonzero `s` congruent to `α` (when `star w < w`) or `1` modulo `w ^ k` for `w ∣ n`.
  obtain ⟨s, hs_ne, h_mod, h_mod_star⟩ := exists_ne_zero_sub_ite_mem_pow hn hk α
  refine ⟨s * star s, by simpa using hs_ne, by simp [mul_comm], fun w hw ↦ ?_⟩
  let π := Ideal.Quotient.mk (w.asIdeal ^ k)
  have hπα : π α * π (star α) = -1 := by
    rw [← _root_.map_mul, hα]
    exact eq_neg_of_add_eq_zero_left
      (by simpa [π] using Ideal.Quotient.eq_zero_iff_mem.mpr (hD w hw))
  have hπs : π s = π (if star w < w then α else 1) := Ideal.Quotient.eq.mpr (h_mod w hw)
  have hπs' : π (star s) = π (if w < star w then star α else 1) :=
    Ideal.Quotient.eq.mpr (h_mod_star w hw)
  rcases lt_trichotomy w (star w) with hlt | heq | hgt
  · refine .inl ⟨i, Ideal.Quotient.eq_zero_iff_mem.mp <| show π _ = 0 from ?_⟩
    have hπi : π i ^ 2 = -1 := by rw [sq, ← _root_.map_mul, hi, map_neg, map_one]
    simp only [map_sub, map_one, _root_.map_mul, map_pow, hπs, hπs', hlt, hlt.not_gt, ↓reduceIte,
      hπi]
    linear_combination hπα
  · refine .inr ⟨heq.symm, fun h ↦ one_notMem w.asIdeal ?_,
      fun h_two ↦ HasEnoughRootsOfUnity.isSplit_of_two_mem h_two heq.symm⟩
    have h_add : α * (s * star s) * star α + 1 ∈ w.asIdeal ^ k :=
      Ideal.Quotient.eq_zero_iff_mem.mp <| show π _ = 0 from by
        simp only [map_add, _root_.map_mul, map_one, hπs, hπs', ← heq, lt_irrefl, ↓reduceIte]
        linear_combination hπα
    simpa using sub_mem (pow_le_self hk h_add) (w.asIdeal.mul_mem_right (star α) h)
  · refine .inl ⟨star α, Ideal.Quotient.eq_zero_iff_mem.mp <| show π _ = 0 from ?_⟩
    simp only [map_sub, map_one, _root_.map_mul, map_pow, hπs, hπs', hgt, hgt.not_gt, ↓reduceIte]
    linear_combination -(π α * π (star α) - 1) * hπα

/-- A place of `ℚ(√-D)` that contains `(D + 1) / 4` is split and prime to `D`. -/
lemma IsSplitPrimeToDisc.of_mem {D : ℕ} [Fact (D % 4 = 3)] {v : FinPlace (QuadField D)}
    (hv_mem : ↑((D + 1) / 4) ∈ v.asIdeal) : IsSplitPrimeToDisc v := by
  have h_prod : betaK D * (1 - betaK D) ∈ v.asIdeal := by rwa [betaK_mul_one_sub D]
  obtain hc | hc := v.isPrime.mem_or_mem h_prod
  · exact ⟨0, by simpa using hc, 1, 1, by simp⟩
  · exact ⟨1, by simpa using neg_mem hc, -1, -1, by simp⟩

/-- A `ℚ/ℤ`-valued character `χ` of `Gal(Ω/E)` and a natural number `D` form a quadratic step over
`E` for the integer `n`. Here `symmetrize χ` is `g ↦ χ g + χ gᶜ`, with `gᶜ` the conjugate of `g` by
complex conjugation, and `stepField χ`, the fixed field of its kernel, contains `ℚ(√-D)`. -/
structure IsQuadraticStep (E : Type) [Field E] [EmbeddedNumberField E] [IsCMField E]
    [HasEnoughRootsOfUnity E 5040] (n : ℕ) (χ : QZChar Gal(Ω/E)) (D : ℕ)
    [HasQuadSubfield D (stepField χ)] : Prop where
  /-- `stepField χ`, with the idele character of `χ`, is a step over `E`. -/
  isStep : IsStep (stepField χ) (ideleChar χ)
  /-- For some `m`, every subgroup that contains the inertia groups at the places prime to `n` of
  norm at most `m` generates `Gal(Ω/E)` together with `ker (symmetrize χ) ⊓ ker χ`. -/
  exists_mul_mem_of_inertiaAbove_subset : ∃ m : ℕ, ∀ H : Subgroup Gal(Ω/E),
    inertiaAbove {x : FinPlace E | ↑n ∉ x.asIdeal ∧ x.q ≤ m} ⊆ H →
    ∀ g : Gal(Ω/E), ∃ h ∈ H, g * h ∈ ker (symmetrize χ) ⊓ ker χ
  /-- The places of `stepField χ` over `n` lie over split places of `QuadField D` prime to `D`. -/
  isSplitPrimeToDisc_below : ∀ u : FinPlace (stepField χ), ↑n ∈ u.asIdeal →
    IsSplitPrimeToDisc (u.below (QuadField D))
  /-- At a place over `n`, the decomposition group fixes `stepField χ`. -/
  decompGroup_le_ker_symmetrise : ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w →
    ↑n ∈ w.asIdeal → decompGroup Gal(Ω/E) A ≤ ker (symmetrize χ)
  /-- At a place over `n`, the inertia group fixes `stepField χ`, and `χ` vanishes on it. -/
  inertiaGroup_le_ker_inf : ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w →
    ↑n ∈ w.asIdeal → inertiaGroup Gal(Ω/E) A ≤ ker (symmetrize χ) ⊓ ker χ
  /-- At a split place over `n`, the same holds for the whole decomposition group. -/
  decompGroup_le_ker_inf_of_isSplit : ∀ {A : ClosurePlace} {w : FinPlace E}, IsPlaceOver A w →
    ↑n ∈ w.asIdeal → w.IsSplit → decompGroup Gal(Ω/E) A ≤ ker (symmetrize χ) ⊓ ker χ

/-- For `E` a CM field containing a primitive 5040th root of unity (`HasEnoughRootsOfUnity E 5040`)
and `n ≠ 0`, there are a `ℚ/ℤ`-valued character `χ` of `Gal(Ω/E)` and `D ≡ 3 (mod 4)` forming a
quadratic step over `E` for `n` (`New.GaloisRep.IsQuadraticStep`). -/
lemma exists_isQuadraticStep (E : Type) [Field E] [EmbeddedNumberField E] [IsCMField E]
    [HasEnoughRootsOfUnity E 5040] (n : ℕ) (hn : n ≠ 0) :
    ∃ (χ : QZChar Gal(Ω/E)) (D : ℕ) (_ : HasQuadSubfield D (stepField χ)),
      IsQuadraticStep E n χ D := by
  -- `χ` is the quadratic character of `E(b)`, `b ^ 2 = α * t`, where `α * star α = D` and `t` is
  -- real; then `stepField χ = E(√-D)`.
  obtain ⟨i, hi_sq, -⟩ := HasEnoughRootsOfUnity.exists_mul_self_eq_neg_one (E := E)
  have hi : i ≠ 0 := fun h ↦ by simp [h] at hi_sq
  let k : ℕ := (span {(4 : 𝓞 E)}).absNorm
  have hk (w : FinPlace E) : 4 ∉ w.asIdeal ^ k := fun h_mem ↦
    not_le.mpr (Nat.lt_pow_self w.one_lt_q) <| by
      simpa [k] using Int.natAbs_le_of_dvd_ne_zero (absNorm_dvd_norm_of_mem h_mem) (by simp)
  obtain ⟨D, α, P, ⟨M, hM⟩, hα, hnP, hP⟩ := exists_norm_uniformiser E (R := 4 * n * (2 * n) ^ k)
    (by positivity) ((dvd_mul_right 4 n).mul_right _) hn
  have hD_mod_four : Fact (D % 4 = 3) := ⟨by rw [mul_assoc, mul_assoc] at hM; omega⟩
  have hD (w : FinPlace E) (hw : 2 ∈ w.asIdeal ∨ ↑n ∈ w.asIdeal) : ↑(D + 1) ∈ w.asIdeal ^ k := by
    simp [hM, pow_mem_pow (w.isPrime.mul_mem_iff_mem_or_mem.mpr hw), mul_mem_left, mul_mem_right]
  obtain ⟨t, ht, ht_real, ht_local⟩ :=
    exists_real_twist hn (by simp [k]) hα fun w hw ↦ hD w (.inr hw)
  obtain ⟨b, hb⟩ := Variety.IsAbsIntegrallyClosed.exists_pow_eq 2 (algebraMap E Ω ↑(α * t))
  have hb_conj : cmConj b ^ 2 = algebraMap E Ω (star ↑(α * t)) := by
    rw [← map_pow, hb, cmConj_algebraMap]
  let y : Ω := algebraMap E Ω (i / t) * b * cmConj b
  have hy : y ^ 2 = algebraMap E Ω (-D : 𝓞 E) := by
    simp_rw [y, mul_pow, hb, hb_conj, ← map_pow, ← _root_.map_mul]
    congr; field_simp (disch := simp [ht]); norm_cast
    rw [sq, hi_sq, star_mul, ht_real]; linear_combination -(t ^ 2) * hα
  have hy_ne : y ≠ 0 := by
    simpa using hy.trans_ne (show algebraMap E Ω (-D : 𝓞 E) ≠ 0 by simp [NeZero.ne])
  have hb_ne : b ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hy_ne)
  let χ : QZChar Gal(Ω/E) := sqrtChar hb hb_ne
  have h_sym (g : Gal(Ω/E)) : (symmetrize χ).val g = 0 ↔ g y = y :=
    symmetrise_sqrtChar_apply_eq_zero_iff hb hb_conj hb_ne (by simp [hi, ht]) g
  have h_dec {A : ClosurePlace} {w : FinPlace E} (hA : IsPlaceOver A w)
      (hw : 2 ∈ w.asIdeal ∨ ↑n ∈ w.asIdeal) : decompGroup Gal(Ω/E) A ≤ ker (symmetrize χ) :=
    fun g hg ↦ (h_sym g).mpr <|
      apply_sqrt_eq_self_of_mem_pow hA (hk w) hg hy (u := 1) (by simpa [add_comm] using hD w hw)
  obtain ⟨h_local, -, h_unif⟩ :=
    P.isPlaceOver_placeOver.isLocalGalois_and_residueCard_eq_and_isUniformizer Gal(Ω/E)
  obtain ⟨σ, hσ_inertia, hσ⟩ := h_local.exists_inertia_smul_eq_of_pow_eq
    (h_unif (π := .mk0 ((-D : 𝓞 E) : E) (by simp [NeZero.ne]))
      (P.isPlaceOver_placeOver.isUniformizer_iff.mpr hP))
    hy (neg_sq y)
  have hσ_sym : (symmetrize χ).val σ ≠ 0 :=
    mt (h_sym σ).mp (hσ.trans_ne (by simpa [neg_eq_self] using hy_ne))
  have h_sym_ne : symmetrize χ ≠ 0 := fun h_zero ↦ hσ_sym (by simp [h_zero])
  obtain ⟨h_step, -⟩ := isStep_stepField χ prime_two (two_nsmul_sqrtChar hb hb_ne) h_sym_ne
    fun hA hw g hg ↦ h_dec hA (.inl hw) hg.1
  let y' : stepField χ := ⟨y, fun g ↦ (h_sym _).mp g.prop⟩
  let : Algebra (QuadField D) (stepField χ) :=
    (embOfSqrt D (y := y') (Subtype.ext (by simp [y', hy]))).toAlgebra
  let h_quad : HasQuadSubfield D (stepField χ) := {}
  refine ⟨χ, D, h_quad,
    { isStep := h_step
      exists_mul_mem_of_inertiaAbove_subset := ⟨P.q, fun _ hH g ↦
        exists_mul_mem_ker_symmetrise_inf_ker hb hb_ne hnP hσ_inertia hσ_sym hH g⟩
      isSplitPrimeToDisc_below := by
        simp +contextual [IsSplitPrimeToDisc.of_mem, hM, mul_assoc, mul_mem_right]
      decompGroup_le_ker_symmetrise := fun hA hw ↦ h_dec hA (.inr hw)
      inertiaGroup_le_ker_inf := fun {A w} hA hw g hg ↦
        ⟨h_dec hA (.inr hw) hg.1, (mem_ker_sqrtChar_iff hb hb_ne g).mpr ?_⟩
      decompGroup_le_ker_inf_of_isSplit := fun {A w} hA hw h_split g hg ↦
        ⟨h_dec hA (.inr hw) hg, (mem_ker_sqrtChar_iff hb hb_ne g).mpr ?_⟩ }⟩
  · rcases ht_local w hw with ⟨u, hu⟩ | ⟨-, hαt, h2⟩
    · exact apply_sqrt_eq_self_of_mem_pow hA (hk w) hg.1 hb hu
    · exact inertia_fixes_root_of_unit hg (hA.valuation_natCast_eq_one_iff.mpr h2) hb
        (hA.valuationVia_eq_one_iff.mpr ((valuation_eq_one_iff_notMem ..).mpr hαt)) (by simp)
  · obtain ⟨u, hu⟩ := (ht_local w hw).resolve_right fun ⟨h_star_eq, _⟩ ↦ h_split h_star_eq
    exact apply_sqrt_eq_self_of_mem_pow hA (hk w) hg hb hu

end QuadraticStep

end New.GaloisRep
