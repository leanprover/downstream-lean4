module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.NumberTheory.NumberField.Cyclotomic.Different
import TauCeti.NumberTheory.NumberField.Cyclotomic.RealDerivative
import TauCeti.NumberTheory.NumberField.Discriminant.Archimedean
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
import TauCeti.RingTheory.DedekindDomain.Different.Monogenic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Derivative
public import New.Reduction.Data.FieldsAndPlaces
import Lib.ClassField.Places.ProfiniteGalois
import Lib.ClassField.Places.ValuationSubrings
public import Mathlib.Algebra.CharP.Quotient

/-!
# Different and prime decomposition of the CM field E = K(ζ)

Let `K = ℚ(√-d) ⊆ ℂ` and `E = P.E s = K(ζ)`, with `ζ` a primitive root of unity of order `q₁`.
`star` is complex conjugation on `E`. This file computes the different of `E`, gives it a purely
imaginary generator, and describes how the primes `p ∤ q₁ d` decompose in `E`. The infinite
places `v` of `E` form a group isomorphic to `Gal(E/K)` and to `(ℤ/q₁)ˣ`, and `v • w` is the
pullback of a finite place `w` along the automorphism `P.galOfPlace s v`. In the comments P'(ζ)
stands for `New.Parameters.relDifferentGen`, the value at `ζ` of the derivative of the cyclotomic
polynomial of order `q₁`; this letter P is not the parameters.

## Main definitions and results

* `New.Parameters.deltaE`, `New.Parameters.star_deltaE`,
  `New.Parameters.differentIdeal_eq_span_deltaE`: the imaginary generator of the different of `E`.
* `New.Parameters.smul_eq_iff_exists_frobElem_pow`: for a prime `p ∤ q₁ d` and `w` above `p`, the
  place `v` sends `w` to `w` exactly when `(v, 1)` is a power of the Frobenius element
  `New.Parameters.frobElem` in the monoid `P.Φ s × ℤ`, and to `w̄` exactly when `(v, -1)` is. For
  such `p`, `New.Parameters.q_eq_pow_orderOf_frobElem` gives the norm of `w`.

Notions from other files:
* `New.Parameters`: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a prime `d` with
  `d ≡ q₀/2 - 1 mod q₀`.
* `New.Parameters.q₁`: the number `q₁ = 3 ^ c * 2 ^ s * q₀`, with `c = ⌊log₃ s⌋ + 5`.
* `New.Parameters.Φ`: `P.Φ s` is the group of infinite places of `E`. It is distinct from the bare
  `Φ` of the CM type of `E` (`New.CMType`): `Φ v : E →+* ℂ` is the embedding over `K` inducing `v`.
-/

@[expose] public section

noncomputable section

open TauCeti.OneSidedBound (towerDeg)

namespace New.Parameters

/-!
## Action of automorphisms of ℂ over K on the infinite places of E

An automorphism `σ` of `ℂ` over `K` permutes the embeddings `Φ v` of `E = P.E s` over `K`, which are
indexed by the infinite places `v`.
-/

/-- For an automorphism `σ` of `ℂ` over `K`, the permutation of the infinite places of `E = P.E s`
given by multiplication by the place of the embedding `σ ∘ Φ 1`. Here `Φ v : E →+* ℂ` is the
embedding over `K` chosen at the place `v`, and the places carry the group structure of
`Gal(E/K)` (that of `P.Φ s`). -/
noncomputable def placePerm {P : Parameters} (s : ℕ) (σ : Gal(ℂ/K P)) :
    Equiv.Perm (NumberField.InfinitePlace (P.E s)) :=
  Equiv.mulLeft (NumberField.InfinitePlace.mk (RingHom.comp σ (Φ 1)) : P.Φ s)

/-- The place `placePerm s σ v` is the product, in the group of infinite places, of the place of
`σ ∘ Φ 1` with `v`. -/
lemma placePerm_apply {P : Parameters} {s : ℕ} (σ : Gal(ℂ/P.K)) (v : P.Φ s) :
    placePerm s σ v = (NumberField.InfinitePlace.mk (RingHom.comp σ (Φ 1)) : P.Φ s) * v := rfl

/-- An automorphism `σ` of `ℂ` over `K` carries the embedding `Φ v : E →+* ℂ` chosen at the infinite
place `v` of `E = P.E s` to the embedding chosen at the place `placePerm s σ v`. -/
lemma apply_Phi_eq_Phi_placePerm {P : Parameters} {s : ℕ} {σ : Gal(ℂ/P.K)}
    (v : NumberField.InfinitePlace (P.E s)) (x : P.E s) :
    σ (Φ v x) = Φ (placePerm (P := P) s σ v) x := by
  -- `σ ∘ Φ 1` is an embedding over `K`, so it is `Φ` of the place `v₀` that it induces.
  let φ : P.E s →ₐ[P.K] ℂ := .comp σ { toRingHom := Φ 1, commutes' := by simp }
  let v₀ : P.Φ s := .mk (RingHom.comp σ (Φ 1))
  have h_emb : ({ toRingHom := Φ v₀, commutes' := by simp } : P.E s →ₐ[P.K] ℂ) = φ :=
    P.algHom_eq_of_mk_eq s (mk_Φ v₀)
  have h_apply (y : P.E s) : Φ v₀ y = σ (Φ 1 y) := DFunLike.congr_fun h_emb y
  rw [placePerm_apply, phi_mul, h_apply, ← phi_mul, one_mul]

/-!
## The different of E and an imaginary generator

A primitive `q₁`-th root of unity generates `𝓞 E` over `𝓞 K`, and P'(ζ) generates the different of
`E/K`.
-/

section Different

open Ideal Finset IntermediateField IsCyclotomicExtension NumberField Polynomial Algebra
  InfinitePlace RingOfIntegers NeZero QuadField algebraMap

variable {P : Parameters} {s : ℕ} {z : 𝓞 (E P s)}

/-! ### The integers `ζ`, `(1 + √-d) / 2` and `√-d` of `E`, and a root of unity of order `5040` -/

/-- The chosen primitive `q₁`-th root of unity as an element of `𝓞 E`. -/
abbrev zetaInt (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  (isPrimitiveRoot_zeta (P := P) (s := s)).toInteger

/-- The integer primitive root `zetaInt` coerces to `ζ`. -/
@[simp]
lemma coe_zetaInt : P.zetaInt s = P.ζ s := rfl

/-- The element `zetaInt` is a primitive root of unity of order `q₁`. -/
lemma isPrimitiveRoot_zetaInt : IsPrimitiveRoot (P.zetaInt s) (P.q₁ s) :=
  isPrimitiveRoot_zeta.toInteger_isPrimitiveRoot

/-- The number `β_K = (1 + √-d) / 2` as an integer of `E`. -/
abbrev betaKInE (P : Parameters) (s : ℕ) : 𝓞 (E P s) := betaK P.d

/-- The integer `√-d = 2 β_K - 1` of `K`, as an element of `𝓞 E`. -/
def sqrtNegDInE (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  algebraMap (𝓞 (K P)) (𝓞 (E P s)) (sqrtNegDInt P.d)

/-- The element `√-d` of `𝓞 E` is the image in `E` of `sqrtNegD P.d`, the square root `√-d` in the
quadratic field `QuadField P.d = ℚ(√-d)`, which is `P.K`. -/
@[simp]
lemma coe_sqrtNegDInE :
    (P.sqrtNegDInE s).val = algebraMap (QuadField P.d) (P.E s) (sqrtNegD P.d) := by
  change algebraMap P.K (P.E s) (sqrtNegDInt P.d).val = algebraMap P.K (P.E s) (sqrtNegD P.d)
  simp [two_mul]

/-- The complex conjugate of `√-d` in `𝓞 E` is `-√-d`. -/
lemma star_sqrtNegDInE : star (P.sqrtNegDInE s) = -P.sqrtNegDInE s :=
  ext (by simp [← map_star_CM])

/-- The square of `√-d` in `𝓞 E` is `-d`. -/
lemma sqrtNegDInE_sq : P.sqrtNegDInE s ^ 2 = -P.d := by
  rw [sqrtNegDInE, ← map_pow, sqrtNegDInt_sq, map_neg, map_natCast]

/-- The element `√-d` of `𝓞 E` divides `d`. -/
lemma sqrtNegDInE_dvd_d : P.sqrtNegDInE s ∣ P.d :=
  ⟨-P.sqrtNegDInE s, by rw [mul_neg, ← sq, sqrtNegDInE_sq, neg_neg]⟩

/-- The different of `K`, extended to `𝓞 E`, is generated by `√-d`. -/
lemma map_differentIdeal_eq_span_sqrtNegDInE :
    (differentIdeal ℤ (𝓞 P.K)).map (algebraMap (𝓞 P.K) (𝓞 (P.E s))) = span {P.sqrtNegDInE s} := by
  rw [(different_eq_span_and_adjoin_betaK P.d).1, map_span, Set.image_singleton, sqrtNegDInE]

/-- `β_K β̄_K = (d + 1) / 4` in `𝓞 E`, with `β̄_K = 1 - β_K`. -/
lemma betaKInE_mul_one_sub (P : Parameters) (s : ℕ) :
    betaKInE P s * (1 - P.betaKInE s) = (((P.d + 1) / 4 : ℕ) : 𝓞 (P.E s)) := by
  simpa using congrArg (algebraMap (𝓞 P.K) (𝓞 (P.E s))) (betaK_mul_one_sub P.d)

/-- `β_K + β̄_K = 1`: the complex conjugate of `β_K` in `𝓞 E` is `1 - β_K`. -/
lemma star_betaKInE (P : Parameters) (s : ℕ) : star (betaKInE P s) = 1 - P.betaKInE s := by
  apply RingOfIntegers.ext
  change star (algebraMap P.K (P.E s) (betaK P.d)) = 1 - algebraMap P.K (P.E s) (betaK P.d)
  rw [← map_star_CM, ← coe_star_ringOfIntegers, star_betaK]
  simp

/-- The field `E` contains a primitive root of unity of order `5040`. -/
instance : HasEnoughRootsOfUnity (P.E s) 5040 where
  prim := by
    -- `5040` divides `18480 * 3`, hence `q₁`; take the power `q₁ / 5040` of `ζ`
    have h_three : 3 ∣ towerDeg s :=
      TauCeti.OneSidedBound.towerDeg_eq s ▸ (dvd_pow_self 3 (Nat.succ_ne_zero _)).mul_right _
    have h_dvd : 5040 ∣ P.q₁ s := .trans (by norm_num) (mul_dvd_mul P.dvd_q₀ h_three)
    exact ⟨P.ζ s ^ (P.q₁ s / 5040), isPrimitiveRoot_zeta.pow one_le (Nat.div_mul_cancel h_dvd).symm⟩
  cyc := inferInstance

/-! ### The different of `E/K` at a primitive `q₁`-th root of unity -/

/-- Differentiate `X ^ N - 1 = f * Q` at a root of `f` and multiply by that root. -/
lemma natCast_eq_eval_derivative_mul {R : Type*} [CommRing R] {N : ℕ} {ζ : R} {f Q : R[X]}
    (hN : N ≠ 0) (hζ : ζ ^ N = 1) (hf : f.eval ζ = 0) (hQ : X ^ N - 1 = f * Q) :
    (N : R) = f.derivative.eval ζ * (Q.eval ζ * ζ) := by
  calc (N : R) = (X ^ N - 1 : R[X]).derivative.eval ζ * ζ := by
        simp [derivative_pow, mul_assoc, pow_sub_one_mul, hζ, hN]
    _ = _ := by simp [hQ, hf, mul_assoc]

/-- The derivative of the cyclotomic polynomial of level `q₁`, evaluated at a primitive `q₁`-th
root of unity `z ∈ 𝓞 E`, divides `q₁` in `𝓞 E`. -/
lemma eval_derivative_cyclotomic_dvd_q₁ (hz : IsPrimitiveRoot z (P.q₁ s)) :
    (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z ∣ P.q₁ s :=
  (hz.isRoot_cyclotomic one_le).eval_derivative_cyclotomic_dvd

/-- Let `z ∈ 𝓞 E` be a primitive `q₁`-th root of unity. The value at `z` of the derivative of the
cyclotomic polynomial of level `q₁` generates the different of `E/K`, and `𝓞 E = 𝓞 K[z]`. -/
lemma differentIdeal_eq_span_and_adjoin_eq_top (hz : IsPrimitiveRoot z (P.q₁ s)) :
    differentIdeal (𝓞 P.K) (𝓞 (P.E s)) =
      span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} ∧
    (𝓞 P.K)[z] = ⊤ := by
  have hz_val : IsPrimitiveRoot z.val (P.q₁ s) := hz.map_of_injective coe_injective
  have h_different := hz_val.differentIdeal_eq_span_derivative_cyclotomic_of_coprime_discr
    (P.coprime_discr_q₁ s)
  rw [IsPrimitiveRoot.toInteger_coe, ← eval_map_algebraMap, ← derivative_map, map_cyclotomic]
    at h_different
  exact ⟨h_different, by
    simpa only [IsPrimitiveRoot.toInteger_coe] using
      hz_val.adjoin_toInteger_eq_top_of_coprime_discr (P.coprime_discr_q₁ s)⟩

/-- The different of `E/K` is generated by the derivative of the cyclotomic polynomial of level
`q₁` evaluated at a primitive `q₁`-th root of unity `z ∈ 𝓞 E`. -/
lemma differentIdeal_eq_span_derivative_cyclotomic (hz : IsPrimitiveRoot z (P.q₁ s)) :
    differentIdeal (𝓞 P.K) (𝓞 (P.E s)) =
      span {(cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval z} :=
  (differentIdeal_eq_span_and_adjoin_eq_top hz).1

/-- A primitive `q₁`-th root of unity `z` in `𝓞 E` generates `𝓞 E` over `𝓞 K`. -/
lemma adjoin_eq_top_of_isPrimitiveRoot (hz : IsPrimitiveRoot z (P.q₁ s)) : (𝓞 P.K)[z] = ⊤ :=
  (differentIdeal_eq_span_and_adjoin_eq_top hz).2

/-- The ring of integers of `E` is `ℤ[β_K, ζ]`, where `β_K = (1 + √-d) / 2` and `ζ` is the primitive
root of unity of order `q₁`. -/
lemma adjoin_betaKInE_zetaInt_eq_top : adjoin ℤ {P.betaKInE s, P.zetaInt s} = ⊤ := by
  -- `𝓞 K = ℤ[β_K]` and `𝓞 E = 𝓞 K[ζ]`
  have h_quad : adjoin ℤ {betaK P.d} = ⊤ := (different_eq_span_and_adjoin_betaK P.d).2
  simpa [adjoin_eq_top_of_isPrimitiveRoot isPrimitiveRoot_zetaInt, Set.pair_comm] using
    (adjoin_eq_adjoin_union ℤ {betaK P.d} {P.zetaInt s} h_quad).symm

/-! ### The generator P'(ζ) and the different of `E` -/

/-- The value at `ζ` of the derivative of the `q₁`-th cyclotomic polynomial, as an element of `𝓞 E`.
It generates the different of `E/K`. -/
abbrev relDifferentGen (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative.eval (P.zetaInt s)

/-- The generator `relDifferentGen` of the different of `E/K` divides `q₁`. -/
lemma relDifferentGen_dvd_q₁ : P.relDifferentGen s ∣ P.q₁ s :=
  eval_derivative_cyclotomic_dvd_q₁ isPrimitiveRoot_zetaInt

/-- The different of `E/K` is generated by `relDifferentGen`. -/
lemma differentIdeal_eq_span_relDifferentGen :
    differentIdeal (𝓞 P.K) (𝓞 (P.E s)) = span {P.relDifferentGen s} :=
  differentIdeal_eq_span_derivative_cyclotomic isPrimitiveRoot_zetaInt

/-- The generator `relDifferentGen` is nonzero. -/
@[simp↓]
lemma relDifferentGen_ne_zero (P : Parameters) (s : ℕ) : (relDifferentGen P s).val ≠ 0 :=
  coe_ne_zero_iff.2 (ne_zero_of_dvd_ne_zero (Nat.cast_ne_zero.2 (ne _)) relDifferentGen_dvd_q₁)

/-- The different of `E` over `ℚ` is generated by the product of the generator `relDifferentGen` of
the different of `E/K` and `√-d`. -/
lemma differentIdeal_eq_span_relDifferentGen_mul :
    differentIdeal ℤ (𝓞 (P.E s)) = span {P.relDifferentGen s * P.sqrtNegDInE s} := by
  -- transitivity of the different in `ℚ ⊆ K ⊆ E`
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 P.K),
    differentIdeal_eq_span_relDifferentGen, map_differentIdeal_eq_span_sqrtNegDInE,
    span_singleton_mul_span_singleton]

/-- The number `q₁ * d` lies in the different of `E` over `ℤ`. -/
lemma conductor_mem_differentIdeal :
    ((P.q₁ s * P.d : ℕ) : 𝓞 (P.E s)) ∈ differentIdeal ℤ (𝓞 (P.E s)) := by
  rw [Nat.cast_mul, differentIdeal_eq_span_relDifferentGen_mul, mem_span_singleton]
  exact mul_dvd_mul relDifferentGen_dvd_q₁ sqrtNegDInE_dvd_d

/-! ### The imaginary generator -/

/-- Some `c` in `𝓞 E` with `star c * c = 1` makes `c * relDifferentGen` fixed by complex
conjugation `star`; here `relDifferentGen` is the generator of the different of `E/K`. -/
lemma exists_unit_mul_relDifferentGen_real :
    ∃ c : 𝓞 (P.E s), star c * c = 1 ∧ star (c * P.relDifferentGen s) = c * P.relDifferentGen s := by
  have h4 : 4 ∣ P.q₁ s :=
    dvd_trans (by decide : 4 ∣ 18480) (P.dvd_q₀.trans (P.q₀_dvd_q₁ s))
  obtain ⟨c, hc_pow, hc_real⟩ :=
    isPrimitiveRoot_zetaInt.exists_unit_mul_cyclotomic_derivative_real h4
  have h_eval :
      aeval (P.zetaInt s : P.E s) (cyclotomic (P.q₁ s) ℤ).derivative =
        (P.relDifferentGen s : P.E s) := by
    rw [relDifferentGen, ← eval_map_algebraMap, ← derivative_map, map_cyclotomic]
    symm
    simpa [← derivative_map] using
      (eval_map_apply (f := algebraMap (𝓞 (P.E s)) (P.E s)) (x := P.zetaInt s)
        (p := (cyclotomic (P.q₁ s) (𝓞 (P.E s))).derivative)).symm
  refine ⟨c.val, ?_, ?_⟩
  · apply RingOfIntegers.ext
    have hc_fin : IsOfFinOrder (c.val : P.E s) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨P.q₁ s, Nat.pos_of_ne_zero (NeZero.ne _), by
        simpa using congrArg (fun u : (𝓞 (P.E s))ˣ ↦ ((u : 𝓞 (P.E s)) : P.E s)) hc_pow⟩
    obtain ⟨k, -, hk⟩ := P.exists_zeta_pow_eq hc_fin
    simp [← hk, P.star_zeta, P.isPrimitiveRoot_zeta.ne_zero (NeZero.ne _)]
  · apply RingOfIntegers.ext
    rw [h_eval] at hc_real
    exact hc_real

/-- A chosen `c` in `𝓞 E` with `star c * c = 1` such that `c * relDifferentGen` is fixed by
`star`; see `star_differentGenPhase_mul_self` and `star_differentGenPhase_mul_relDifferentGen`. -/
def differentGenPhase (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  (exists_unit_mul_relDifferentGen_real (P := P) (s := s)).choose

/-- The element `differentGenPhase` has complex conjugate times itself equal to `1`. -/
lemma star_differentGenPhase_mul_self : star (P.differentGenPhase s) * P.differentGenPhase s = 1 :=
  exists_unit_mul_relDifferentGen_real.choose_spec.1

/-- The product of `differentGenPhase` and the generator `relDifferentGen` of the different of `E/K`
is fixed by complex conjugation. -/
lemma star_differentGenPhase_mul_relDifferentGen :
    star (P.differentGenPhase s * P.relDifferentGen s) = P.differentGenPhase s * P.relDifferentGen
      s :=
  exists_unit_mul_relDifferentGen_real.choose_spec.2

/-- The element `differentGenPhase` is a unit of `𝓞 E`. -/
lemma isUnit_differentGenPhase : IsUnit (P.differentGenPhase s) :=
  .of_mul_eq_one_right _ star_differentGenPhase_mul_self

/-- The element `c * relDifferentGen * √-d` of `𝓞 E`, where `c = differentGenPhase`; the comments
write `ϖ` for it. It is a purely imaginary generator of the different of `E`: see `star_deltaE` and
`differentIdeal_eq_span_deltaE`. -/
def deltaE (P : Parameters) (s : ℕ) : 𝓞 (P.E s) :=
  P.differentGenPhase s * (P.relDifferentGen s * P.sqrtNegDInE s)

/-- By definition, `deltaE` is the product of `differentGenPhase`, `relDifferentGen` and `√-d`. -/
lemma deltaE_def : P.deltaE s = P.differentGenPhase s * (P.relDifferentGen s * P.sqrtNegDInE s) :=
  rfl

/-- The generator `deltaE` of the different of `E` is purely imaginary: it is the product of a real
element and `√-d`. -/
lemma star_deltaE : star (P.deltaE s) = -P.deltaE s := by
  rw [deltaE_def, ← mul_assoc, star_mul', star_differentGenPhase_mul_relDifferentGen,
    star_sqrtNegDInE, mul_neg]

/-- The different ideal `differentIdeal ℤ (𝓞 (P.E s))` is generated by `P.deltaE s`. -/
lemma differentIdeal_eq_span_deltaE : differentIdeal ℤ (𝓞 (P.E s)) = span {P.deltaE s} := by
  rw [deltaE_def, span_singleton_mul_left_unit isUnit_differentGenPhase,
    differentIdeal_eq_span_relDifferentGen_mul]

/-- The product of `v (P.deltaE s)` over all infinite places `v` of `E` (the type `P.Φ s`) is the
root discriminant of `E` raised to the number of infinite places. -/
lemma prod_deltaE_eq_rootDiscr_pow :
    ∏ v : P.Φ s, v (P.deltaE s).val = rootDiscr (P.E s) ^ Core.numInfPlaces (P.E s) :=
  TauCeti.NumberField.prod_different_generator_eq_rootDiscr_pow
    (P.differentIdeal_eq_span_deltaE (s := s))

/-- The element `c = differentGenPhase`, which satisfies `star c * c = 1`, has absolute value `1`
under the chosen embedding `Φ v : E →+* ℂ` at every infinite place `v`. -/
lemma norm_Φ_differentGenPhase (v : P.Φ s) : ‖Φ v (P.differentGenPhase s).val‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 <| by
    simpa [sq] using congrArg (fun x : 𝓞 (P.E s) ↦ ‖Φ v x.val‖) star_differentGenPhase_mul_self

/-- At every infinite place `v` of `E = P.E s`, `|deltaE|_v = |relDifferentGen|_v * √d`. Here
`deltaE` generates the different of `E/ℚ` and `relDifferentGen` the different of `E/K`. -/
lemma infinitePlace_apply_deltaE (v : P.Φ s) :
    v (P.deltaE s).val = v (P.relDifferentGen s).val * √P.d := by
  -- `deltaE = differentGenPhase * relDifferentGen * √-d`; read `v` through `Φ v : E →+* ℂ`
  have apply_eq_norm (x : P.E s) : v x = ‖Φ v x‖ := (PlaceEmbedding.norm_apply v x).symm
  simp [apply_eq_norm, deltaE_def, norm_Φ_differentGenPhase]

end Different

/-!
## Decomposition of rational primes in E

* `New.Parameters.intValuation_natCast_eq_exp_neg_one`: a prime not dividing `q₁ d` is unramified.
* `New.Parameters.smul_eq_self_iff_of_inert`, `New.Parameters.smul_eq_star_iff_of_inert`,
  `New.Parameters.q_eq_pow_lcm_of_inert`: the case `(p/d) = -1`, where `(p/d)` is `New.chiK d p`.
* `New.Parameters.natCast_dvd_pow_sub_galOfPlaceInt_star`: in that case, for odd `n`, the `pⁿ`-th
  power is modulo `p` complex conjugation followed by the Galois element named by `-pⁿ`.
-/

section Decomposition

open NumberField IsDedekindDomain HeightOneSpectrum Ideal Quotient FiniteField Algebra CharP ZMod
  NeZero QuadField Polynomial

attribute [local instance] Quotient.field ZMod.algebra

variable {P : Parameters} {s p : ℕ}

/-! ### The action on finite places and the Frobenius element -/

/-- The ring endomorphism of `𝓞 E` given by the element `σ_v = galOfPlace s v` of `Gal(E/K)`
attached to the infinite place `v`. -/
def galOfPlaceInt (v : P.Φ s) : 𝓞 (P.E s) →+* 𝓞 (P.E s) :=
  MulSemiringAction.toRingHom Gal(P.E s/P.K) (𝓞 (P.E s)) (P.galOfPlace s v)

/-- For `x` in `𝓞 E`, the image `galOfPlaceInt v x`, viewed in `E`, is `galOfPlace s v x`:
`galOfPlaceInt v` is the action of `galOfPlace s v` on `𝓞 E`. -/
@[simp]
theorem coe_galOfPlaceInt {v : P.Φ s} (x : 𝓞 (P.E s)) :
    (galOfPlaceInt v x : P.E s) = P.galOfPlace s v x := rfl

/-- An infinite place `v` acts on the finite places of `E` by pullback along the element
`galOfPlace s v` of `Gal(E/K)`. -/
instance : SMul (P.Φ s) (FinPlace (P.E s)) := ⟨(FinPlace.comap <| P.galOfPlace s ·)⟩

/-- An integer `x` of `E` lies in the prime `v • w` if and only if `σ_v x` lies in `w`, where `σ_v`
is the element of `Gal(E/K)` attached to `v`. -/
@[simp]
lemma mem_asIdeal_smul_iff {v : P.Φ s} {w : FinPlace (P.E s)} {x : 𝓞 (P.E s)} :
    x ∈ (v • w).asIdeal ↔ galOfPlaceInt v x ∈ w.asIdeal := .rfl

/-- The Frobenius element at the prime `p`: the pair of the place named by the integer `(p/d) p`
and the sign `(p/d) = chiK P.d p`. Let `p ∤ q₁ d` be prime and `e = ±1`. Then `(v, e)` is its
`n`-th power exactly when, modulo a prime above `p`, `galOfPlaceInt v` acts as the `n`-th power of
Frobenius, composed with complex conjugation if `e = -1`
(`New.Parameters.map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow`). -/
@[simp]
def frobElem (s p : ℕ) : P.Φ s × ℤ := (P.placeOfInt s (chiK P.d p * p), chiK P.d p)

/-- The pair `(c, e)` is the identity of `𝓞 E` with the sign `1`, or complex conjugation with the
sign `-1`. -/
def IsIdOrConjWithSign (c : 𝓞 (P.E s) ≃+* 𝓞 (P.E s)) (e : ℤ) : Prop :=
  c = RingEquiv.refl (𝓞 (P.E s)) ∧ e = 1 ∨ c = starRingAut ∧ e = -1

/-- The identity of `𝓞 E` with the sign `1` is of the form `IsIdOrConjWithSign`. -/
lemma isIdOrConjWithSign_refl : IsIdOrConjWithSign (RingEquiv.refl (𝓞 (P.E s))) 1 := .inl ⟨rfl, rfl⟩

/-- Complex conjugation of `𝓞 E` with the sign `-1` is of the form `IsIdOrConjWithSign`. -/
lemma isIdOrConjWithSign_star : IsIdOrConjWithSign (starRingAut : 𝓞 (P.E s) ≃+* 𝓞 (P.E s)) (-1) :=
  .inr ⟨rfl, rfl⟩

/-- In `IsIdOrConjWithSign c e`, the sign `e` is `1` or `-1`. -/
lemma IsIdOrConjWithSign.sign_eq_one_or_neg_one {c : 𝓞 (P.E s) ≃+* 𝓞 (P.E s)} {e : ℤ}
    (h_sign : IsIdOrConjWithSign c e) : e = 1 ∨ e = -1 :=
  h_sign.imp And.right And.right

/-- Two ring maps `f g` from `𝓞 E` to a ring `R` are equal if they agree at `zetaInt`
(the chosen primitive `q₁`-th root of unity `ζ`) and at `betaKInE = (1 + √-d) / 2`. -/
lemma ringHom_ext_zetaInt_betaKInE {R : Type*} [Ring R] {f g : 𝓞 (P.E s) →+* R}
    (h_zeta : f (P.zetaInt s) = g (P.zetaInt s)) (h_beta : f (P.betaKInE s) = g (P.betaKInE s)) :
    f = g := by
  -- `𝓞 E = ℤ[betaKInE, zetaInt]`
  refine RingHom.toIntAlgHom_injective (AlgHom.ext_of_adjoin_eq_top adjoin_betaKInE_zetaInt_eq_top
    ?_)
  rintro x (rfl | rfl)
  exacts [h_beta, h_zeta]

/-- A number `p` that does not divide `q₁` is not `2`. -/
lemma ne_two_of_not_dvd_q₁ (hp_not_dvd : ¬p ∣ P.q₁ s) : p ≠ 2 := by
  rintro rfl
  exact hp_not_dvd ((dvd_pow_self 2 s.succ_ne_zero).trans two_pow_dvd_q₁)

variable [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]
  {v : P.Φ s} {w w' : FinPlace (P.E s)} {c : 𝓞 (P.E s) ≃+* 𝓞 (P.E s)} {e : ℤ}

/-- A prime `p` that does not divide `q₁` is coprime to `q₀`. -/
lemma isCoprime_q₀_of_not_dvd (hp_not_dvd : ¬p ∣ P.q₁ s) : IsCoprime (p : ℤ) P.q₀ :=
  Nat.isCoprime_iff_coprime.2 <| hp.out.coprime_iff_not_dvd.2 fun h_dvd ↦
    hp_not_dvd (h_dvd.mul_right (towerDeg s))

omit [Fact p.Prime] in
/-- If `(c, e)` is the identity with sign `1` or complex conjugation with sign `-1` and
`p ^ n` is coprime to `q₀`, then `c (P.zetaInt s) ^ p ^ n` is the image of `P.zetaInt s`
under `galOfPlaceInt (P.placeOfInt s (e * p ^ n))`. -/
private lemma apply_zetaInt_pow_eq_galOfPlaceInt (n : ℕ) (h_coprime : IsCoprime ((p : ℤ) ^ n) P.q₀)
    (h_sign : IsIdOrConjWithSign c e) :
    c (P.zetaInt s) ^ p ^ n = galOfPlaceInt (P.placeOfInt s (e * p ^ n)) (P.zetaInt s) := by
  -- At `zetaInt`: conjugation inverts it, so both sides are `ζ ^ (e * p ^ n)`.
  rcases h_sign with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [RingOfIntegers.ext_iff, ← zpow_natCast,
    galOfPlace_placeOfInt_zeta h_coprime, galOfPlace_placeOfInt_zeta h_coprime.neg_left]

/-- Let `E = P.E s`, `p ∤ q₁ = P.q₁ s` be prime, and `φ : 𝓞 E → R` a ring map to characteristic `p`.
Let `(c, e)` be the identity with sign `1` or complex conjugation with sign `-1`. Write
`σ v = galOfPlaceInt v` for the Galois element of the infinite place `v`. Then
`φ (σ v x) = φ (c x) ^ pⁿ` for all `x` exactly when two conditions on the generators hold. First,
`φ (σ v ζ) = φ (σ u ζ)` for `ζ = zetaInt`, with `u = placeOfInt (e pⁿ)` the place of the class of
`e pⁿ` in `(ℤ/q₁)ˣ`. Second, `(p/d)ⁿ e φ(√-d) = φ(√-d)`, with `√-d = P.sqrtNegDInE s`, `d = P.d` and
`(p/d) = chiK P.d p` the Legendre symbol. -/
lemma forall_map_galOfPlaceInt_eq_pow_iff (hp_not_dvd : ¬p ∣ P.q₁ s) (φ : 𝓞 (P.E s) →+* R) (n : ℕ)
    (h_sign : IsIdOrConjWithSign c e) :
    (∀ x : 𝓞 (P.E s), φ (galOfPlaceInt v x) = φ (c x) ^ p ^ n) ↔
      φ (galOfPlaceInt v (P.zetaInt s)) =
          φ (galOfPlaceInt (P.placeOfInt s (e * p ^ n)) (P.zetaInt s)) ∧
        chiK P.d p ^ n * e * φ (P.sqrtNegDInE s) = φ (P.sqrtNegDInE s) := by
  -- Both sides of the equation are ring maps in `x`, and `𝓞 E = ℤ[betaKInE, zetaInt]`; so compare
  -- them at the two generators.
  have on_generators : (∀ x : 𝓞 (P.E s), φ (galOfPlaceInt v x) = φ (c x) ^ p ^ n) ↔
      φ (galOfPlaceInt v (P.zetaInt s)) = φ (c (P.zetaInt s)) ^ p ^ n ∧
        φ (galOfPlaceInt v (P.betaKInE s)) = φ (c (P.betaKInE s)) ^ p ^ n := by
    refine ⟨fun h_all ↦ ⟨h_all _, h_all _⟩, fun ⟨h_zeta, h_beta⟩ ↦ ?_⟩
    exact DFunLike.congr_fun (ringHom_ext_zetaInt_betaKInE (f := φ.comp (galOfPlaceInt v))
      (g := (iterateFrobenius R p n).comp (φ.comp c.toRingHom)) h_zeta h_beta)
  have at_zeta : c (P.zetaInt s) ^ p ^ n =
      galOfPlaceInt (P.placeOfInt s (e * p ^ n)) (P.zetaInt s) :=
    apply_zetaInt_pow_eq_galOfPlaceInt n
      (isCoprime_q₀_of_not_dvd hp_not_dvd).pow_left h_sign
  -- At `betaKInE`: Frobenius multiplies `√-d = 2 * betaKInE - 1` by `chiK P.d p`.
  have at_beta : φ (galOfPlaceInt v (P.betaKInE s)) = φ (c (P.betaKInE s)) ^ p ^ n ↔
      2 * φ (galOfPlaceInt v (P.betaKInE s)) - 1 = chiK P.d p ^ n * φ (c (P.sqrtNegDInE s)) :=
    eq_map_betaK_pow_iff (ne_two_of_not_dvd_q₁ hp_not_dvd)
      (φ.comp (c.toRingHom.comp (algebraMap (𝓞 P.K) (𝓞 (P.E s))))) n _
  -- `galOfPlaceInt v` fixes `betaKInE`, and `c` multiplies `√-d` by `e`.
  have gal_beta : 2 * φ (galOfPlaceInt v (P.betaKInE s)) - 1 = φ (P.sqrtNegDInE s) := by
    simp [galOfPlaceInt, sqrtNegDInE, map_ofNat]
  have c_sqrt : c (P.sqrtNegDInE s) = e * P.sqrtNegDInE s := by
    rcases h_sign with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [star_sqrtNegDInE]
  rw [on_generators, ← map_pow, at_zeta, at_beta, gal_beta, c_sqrt, map_mul, map_intCast, mul_assoc,
    eq_comm (a := φ (P.sqrtNegDInE s))]

/-- For a prime `p ∤ d`, every power of the Legendre symbol `(p/d)` is `1` or `-1`. -/
lemma chiK_pow_eq_one_or_neg_one (hp_not_dvd : ¬p ∣ P.d) (n : ℕ) :
    chiK P.d p ^ n = 1 ∨ chiK P.d p ^ n = -1 := by
  rcases chiK_cases P.d p with ⟨h_eq, -⟩ | ⟨-, h_chi | h_chi⟩
  · exact absurd h_eq.dvd hp_not_dvd
  · simp [h_chi]
  · simpa [h_chi] using neg_one_pow_eq_or ℤ n

omit [Fact p.Prime] [CharP R p] in
/-- Let `φ : 𝓞 E → R` be a ring map to a ring in which `q₁` is nonzero.
For infinite places `u v : P.Φ s`, write `σ v = galOfPlaceInt v` for the Galois element of `E/K`
attached to `v`, a ring endomorphism of `𝓞 E`. Let `ζ = zetaInt` be the chosen primitive `q₁`-th
root of unity in `𝓞 E`. Then `φ (σ v ζ) = φ (σ u ζ)` if and only if `v = u`. -/
lemma map_galOfPlaceInt_zetaInt_inj [NeZero (P.q₁ s : R)] (φ : 𝓞 (P.E s) →+* R)
    (u : P.Φ s) :
    φ (galOfPlaceInt v (P.zetaInt s)) = φ (galOfPlaceInt u (P.zetaInt s)) ↔ v = u := by
  -- `φ zetaInt` is still a primitive `q₁`-th root of unity
  have primitive : IsPrimitiveRoot (φ (P.zetaInt s)) (P.q₁ s) :=
    isPrimitiveRoot_zetaInt.map_of_neZero_natCast φ
  -- `σ_t` raises `ζ` to the residue modulo `q₁` that names `t`
  let residue (t : P.Φ s) : ZMod (P.q₁ s) := P.placeMulEquiv s t
  have gal_zeta (t : P.Φ s) : galOfPlaceInt t (P.zetaInt s) = P.zetaInt s ^ (residue t).val :=
    RingOfIntegers.ext (galOfPlace_zeta t)
  rw [gal_zeta, gal_zeta, map_pow, map_pow]
  refine ⟨fun h_eq ↦ ?_, fun h_eq ↦ by rw [h_eq]⟩
  simpa [residue, Units.val_inj] using
    val_injective _ (primitive.pow_inj (val_lt _) (val_lt _) h_eq)

/-- Let `p ∤ q₁ d` be prime, `φ : 𝓞 E → R` a ring map to a domain of characteristic `p`, and `c`
the identity or complex conjugation, with sign `e`. Write `σ v = galOfPlaceInt v` for the Galois
element of the infinite place `v`. Then `φ (σ v x) = φ (c x) ^ pⁿ` for all `x` exactly when
`(v, e)` is the `n`-th power of the Frobenius element at `p`, the pair of the place of the class of
`(p/d) p` in `(ℤ/q₁)ˣ` and the Legendre symbol `(p/d)`. -/
lemma map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow [IsDomain R] (φ : 𝓞 (P.E s) →+* R) (n : ℕ)
    (h_sign : IsIdOrConjWithSign c e) (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    (∀ x : 𝓞 (P.E s), φ (galOfPlaceInt v x) = φ (c x) ^ p ^ n) ↔
      (v, e) = P.frobElem s p ^ n := by
  -- The first condition of `forall_map_galOfPlaceInt_eq_pow_iff` determines `v`; as
  -- `φ sqrtNegDInE ≠ 0`, the second one determines `e`.
  obtain ⟨hq₁, hd⟩ : ¬p ∣ P.q₁ s ∧ ¬p ∣ P.d := by rwa [hp.out.dvd_mul, not_or] at hp_not_dvd
  have hsq : φ (P.sqrtNegDInE s) ^ 2 = -P.d := map_sqrtNegDInt_sq (φ.comp (algebraMap _ _))
  have hsqrt : φ (P.sqrtNegDInE s) ≠ 0 := fun h ↦ by
    simp [h, CharP.cast_eq_zero_iff R p, hd] at hsq
  have h2 : (-1 : R) ≠ 1 := by
    simpa [_root_.neg_one_eq_one_iff, ringChar.eq R p] using ne_two_of_not_dvd_q₁ hq₁
  have : NeZero (P.q₁ s : R) := of_not_dvd R hq₁
  rw [forall_map_galOfPlaceInt_eq_pow_iff hq₁ φ n h_sign,
    map_galOfPlaceInt_zetaInt_inj φ, mul_left_eq_self₀, or_iff_left hsqrt, ← Int.cast_pow]
  rcases h_sign.sign_eq_one_or_neg_one with rfl | rfl
  · rcases chiK_pow_eq_one_or_neg_one hd n with h | h <;> simp [h, h2, placeOfInt_pow, mul_pow]
  · rcases chiK_pow_eq_one_or_neg_one hd n with h | h <;> simp [h, h2, placeOfInt_pow, mul_pow]

/-! ### Decomposition groups, norms and ramification -/

/-- Let `v : P.Φ s` be an infinite place of `E`, and write `σ v = galOfPlaceInt v` for its Galois
element of `E/K`, a ring endomorphism of `𝓞 E`. Let `w` be a place above the prime `p`, and let `c`
be any ring automorphism of `𝓞 E`. If `v • w` is also the pullback of `w` along `c`, then for some
`n : ℕ`, `σ v x ≡ (c x) ^ (p ^ n)` modulo `w` for all `x ∈ 𝓞 E`. -/
lemma exists_mk_galOfPlaceInt_eq_pow_of_smul_eq (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (h_smul : v • w = HeightOneSpectrum.comap (RingHom.ofClass c) c.surjective w) :
    ∃ n : ℕ, ∀ x : 𝓞 (P.E s), Ideal.Quotient.mk w.asIdeal (galOfPlaceInt v x) =
      Ideal.Quotient.mk w.asIdeal (c x) ^ p ^ n := by
  -- `galOfPlaceInt v ∘ c⁻¹` induces an endomorphism of the residue field, a power of Frobenius.
  have : CharP (𝓞 (P.E s) ⧸ w.asIdeal) p := w.charP_quotient hp_mem
  have h_mem (x : 𝓞 (P.E s)) : galOfPlaceInt v x ∈ w.asIdeal ↔ c x ∈ w.asIdeal := by
    rw [← mem_asIdeal_smul_iff, h_smul]
    rfl
  have le_comap : w.asIdeal ≤ w.asIdeal.comap ((galOfPlaceInt v).comp (RingHom.ofClass c.symm)) :=
    fun x hx ↦ (h_mem (c.symm x)).2 (by simpa using hx)
  let induced : (𝓞 (P.E s) ⧸ w.asIdeal) →ₐ[ZMod p] 𝓞 (P.E s) ⧸ w.asIdeal :=
    .mk' (quotientMap _ _ le_comap) (ZMod.map_smul _)
  obtain ⟨⟨n, -⟩, hn : frobeniusAlgHom (ZMod p) (𝓞 (P.E s) ⧸ w.asIdeal) ^ n = induced⟩ :=
    (bijective_frobeniusAlgHom_pow (ZMod p) _).surjective induced
  exact ⟨n, fun x ↦ by simpa [induced, coe_frobeniusAlgHom] using
    (DFunLike.congr_fun hn (Ideal.Quotient.mk w.asIdeal (c x))).symm⟩

/-- The decomposition group is generated by the Frobenius element. Let `p ∤ q₁ d` be prime, `w` a
finite place of `E = K(ζ)` above `p`, and `c` the identity (sign `e = 1`) or complex conjugation
(sign `e = -1`). The Frobenius element `P.frobElem s p` is the pair of the place of the class of
`(p/d) p` in `(ℤ/q₁)ˣ` and the Legendre symbol `(p/d) = chiK P.d p`. Then `v • w`, the pullback of
`w` along the Galois element of the infinite place `v`, is the pullback of `w` along `c` exactly
when `(v, e)` is a power of this pair. -/
lemma smul_eq_iff_exists_frobElem_pow (h_sign : IsIdOrConjWithSign c e)
    (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (hp_not_dvd : ¬p ∣ P.q₁ s * P.d) :
    v • w = HeightOneSpectrum.comap (RingHom.ofClass c) c.surjective w ↔ ∃ n : ℕ, (v, e) = P.frobElem s p ^ n := by
  have : CharP (𝓞 (P.E s) ⧸ w.asIdeal) p := w.charP_quotient hp_mem
  let π : 𝓞 (P.E s) →+* 𝓞 (P.E s) ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal
  have frob_iff (n : ℕ) : (v, e) = P.frobElem s p ^ n ↔
      ∀ x : 𝓞 (P.E s), π (galOfPlaceInt v x) = π (c x) ^ p ^ n :=
    (map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow π n h_sign hp_not_dvd).symm
  simp only [frob_iff]
  refine ⟨exists_mk_galOfPlaceInt_eq_pow_of_smul_eq hp_mem, fun ⟨n, h_frob⟩ ↦ ?_⟩
  -- modulo `w`, `galOfPlaceInt v x` is a power of `c x`, so the two vanish together
  ext x
  change galOfPlaceInt v x ∈ w.asIdeal ↔ c x ∈ w.asIdeal
  rw [← eq_zero_iff_mem, ← eq_zero_iff_mem, h_frob, pow_eq_zero_iff (pow_ne_zero n hp.out.ne_zero)]

section Unramified

variable (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (hp_not_dvd : ¬p ∣ P.q₁ s * P.d)
include hp_mem hp_not_dvd

/-- Let `p ∤ q₁ d` be prime and `w` a place above `p`. Then `v`, read in `Gal(E/K) = (ℤ/q₁)ˣ`, fixes
`w` exactly when `(v, 1)` is a power of the Frobenius element `((p/d) p, (p/d))` at `p`. -/
lemma smul_eq_self_iff_exists_frobElem_pow :
    v • w = w ↔ ∃ n : ℕ, (v, (1 : ℤ)) = P.frobElem s p ^ n :=
  smul_eq_iff_exists_frobElem_pow isIdOrConjWithSign_refl hp_mem hp_not_dvd

/-- Let `p ∤ q₁ d` be prime and `w` a place above `p`. Then `v`, read in `Gal(E/K) = (ℤ/q₁)ˣ`, sends
`w` to `w̄` exactly when `(v, -1)` is a power of the Frobenius element `((p/d) p, (p/d))` at `p`. -/
lemma smul_eq_star_iff_exists_frobElem_pow :
    v • w = star w ↔ ∃ n : ℕ, (v, (-1 : ℤ)) = P.frobElem s p ^ n :=
  smul_eq_iff_exists_frobElem_pow isIdOrConjWithSign_star hp_mem hp_not_dvd

/-- Let `p ∤ q₁ d` be prime and `w` a place of `E` above `p`. Then the norm `w.q` of `w` is `p ^ m`,
where `m` is the order of the Frobenius element `frobElem s p` at `p`. -/
lemma q_eq_pow_orderOf_frobElem : w.q = p ^ orderOf (P.frobElem s p) := by
  -- The order and the residue degree `f` have the same multiples `n`: those with
  -- `x ^ p ^ n ≡ x` modulo `w` for all `x`.
  have : CharP (𝓞 (P.E s) ⧸ w.asIdeal) p := w.charP_quotient hp_mem
  let π : 𝓞 (P.E s) →+* 𝓞 (P.E s) ⧸ w.asIdeal := Ideal.Quotient.mk w.asIdeal
  obtain ⟨f, hq, hf⟩ : ∃ f, w.q = p ^ f ∧ ∀ n : ℕ, f ∣ n ↔ ∀ x : 𝓞 (P.E s), π x ^ p ^ n = π x :=
    w.exists_q_eq_pow hp_mem
  have frob_iff (n : ℕ) : (∀ x : 𝓞 (P.E s), π x ^ p ^ n = π x) ↔ P.frobElem s p ^ n = 1 := by
    simpa [galOfPlaceInt, eq_comm, Prod.ext_iff] using
      map_galOfPlaceInt_eq_pow_iff_eq_frobElem_pow (v := 1) π n isIdOrConjWithSign_refl hp_not_dvd
  have order_eq : orderOf (P.frobElem s p) = f :=
    Nat.dvd_right_iff_eq.1 fun n ↦ by rw [orderOf_dvd_iff_pow_eq_one, hf, frob_iff]
  rw [hq, order_eq]

/-- Let `p ∤ q₁ d` be prime and `w` a place above `p`. Then `p` does not lie in the square of the
prime ideal `w`. -/
lemma natCast_notMem_sq : (p : 𝓞 (P.E s)) ∉ w.asIdeal ^ 2 := by
  -- otherwise `w ^ 2 ∋ p` makes `w` divide the different, which contains `q₁ * d`
  refine fun h_sq ↦ hp_not_dvd ((w.natCast_mem_iff_dvd hp_mem).1 ?_)
  exact le_of_dvd (dvd_differentIdeal_of_mem_sq h_sq) conductor_mem_differentIdeal

/-- Let `p ∤ q₁ d` be prime and `w` a finite place of `E` above `p`. Then `p` has order exactly `1`
at `w` (multiplicative valuation `exp (-1)`); so `p` is unramified at `w`. -/
lemma intValuation_natCast_eq_exp_neg_one : w.intValuation p = WithZero.exp (-1) :=
  w.intValuation_eq_exp_neg_one_of_mem_of_notMem_sq hp_mem (natCast_notMem_sq hp_mem hp_not_dvd)

end Unramified

open scoped Pointwise in
/-- The group `Gal(E/ℚ)` acts transitively on the finite places of `E` above a prime `p`. -/
lemma exists_gal_smul_mem_iff (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hw' : (p : 𝓞 (P.E s)) ∈ w'.asIdeal) :
    ∃ σ : Gal(P.E s/ℚ), ∀ x : 𝓞 (P.E s), σ • x ∈ w.asIdeal ↔ x ∈ w'.asIdeal := by
  have under_eq : w'.asIdeal.under ℤ = w.asIdeal.under ℤ := by
    ext n
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg <;>
      simp [w.natCast_mem_iff_dvd hw, w'.natCast_mem_iff_dvd hw']
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(P.E s/ℚ), w.asIdeal = σ • w'.asIdeal :=
    IsInvariant.exists_smul_of_under_eq ℤ _ Gal(P.E s/ℚ) w'.asIdeal w.asIdeal under_eq
  exact ⟨σ, fun x ↦ by simp [hσ]⟩

/-- Let `w` and `w'` be finite places of `E` above the prime `p`. Then `w'` is `v • w` or its
conjugate for some infinite place `v`, read as an element of `Gal(E/K)`. -/
lemma exists_smul_eq_or_star (hw : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (hw' : (p : 𝓞 (P.E s)) ∈ w'.asIdeal) :
    ∃ v : P.Φ s, v • w = w' ∨ star (v • w) = w' := by
  -- Some `σ` in `Gal(E/ℚ)` moves `w'` to `w`. The chosen embedding `Φ u : E →+* ℂ` at a place `u`
  -- is `Φ 1 ∘ galOfPlace u` (`phi_mul`). For the place `v` of `φ = Φ 1 ∘ σ`, `Φ v` is `φ` or its
  -- conjugate (`Φ_mk_eq_or_star_eq`), so `galOfPlace v` is `σ` or `σ` composed with conjugation.
  obtain ⟨σ, hσ⟩ := exists_gal_smul_mem_iff hw hw'
  let φ : P.E s →+* ℂ := (Φ 1).comp σ.toRingHom
  let v : P.Φ s := .mk φ
  have φ_apply (x : 𝓞 (P.E s)) : φ x = Φ 1 ((σ • x : 𝓞 (P.E s)) : P.E s) := rfl
  have Φ_apply (x : 𝓞 (P.E s)) : Φ v (x : P.E s) = Φ 1 (galOfPlaceInt v x : P.E s) := by
    rw [coe_galOfPlaceInt, ← phi_mul, one_mul]
  refine ⟨v, (Φ_mk_eq_or_star_eq φ).imp (fun hφ : Φ v = φ ↦ ?_) (fun hφ : star (Φ v) = φ ↦ ?_)⟩
  · have gal_eq (x : 𝓞 (P.E s)) : galOfPlaceInt v x = σ • x :=
      RingOfIntegers.ext ((Φ 1).injective (by rw [← Φ_apply, ← φ_apply, hφ]))
    ext x
    rw [mem_asIdeal_smul_iff, gal_eq, hσ]
  · have gal_eq (x : 𝓞 (P.E s)) : galOfPlaceInt v (star x) = σ • x :=
      RingOfIntegers.ext <| (Φ 1).injective <| by
        rw [← Φ_apply, ← φ_apply, ← hφ]
        simp
    ext x
    rw [mem_star_place, mem_asIdeal_smul_iff, gal_eq, hσ]

/-! ### Inert primes and self-conjugate places -/

/-- A prime `p` with Legendre symbol `(p/d) = -1` does not divide `q₁ d`. -/
@[local simp]
lemma not_dvd_q₁_mul_d_of_inert (h_inert : chiK P.d p = -1) : ¬p ∣ P.q₁ s * P.d := by
  -- primes that divide `q₁` have character `1`, and `d` has character `0`
  refine hp.out.not_dvd_mul (fun hp_dvd_q₁ ↦ ?_) (fun hp_dvd_d ↦ ?_)
  · simp [P.chiK_eq_one_of_dvd hp_dvd_q₁] at h_inert
  · obtain rfl : p = P.d := (Nat.prime_dvd_prime_iff_eq hp.out P.d_prime).1 hp_dvd_d
    simp [natCast_self, MulChar.map_zero] at h_inert

/-- Let `p` be a prime with Legendre symbol `(p/d) = -1` and `w` a place of `E` above `p`. An
infinite place `v`, read as an element of `Gal(E/K)`, fixes `w` if and only if `v` is an even power
of the place named by `-p`. -/
lemma smul_eq_self_iff_of_inert (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_inert : chiK P.d p = -1) :
    v • w = w ↔ ∃ n : ℕ, v = P.placeOfInt s (-p) ^ n ∧ Even n := by
  -- the Frobenius element is `(-p, -1)`, and `(-1) ^ n = 1` says that `n` is even
  rw [smul_eq_self_iff_exists_frobElem_pow hp_mem (not_dvd_q₁_mul_d_of_inert h_inert)]
  simp [h_inert, neg_one_pow_eq_ite]

/-- Let `p` be a prime with Legendre symbol `(p/d) = -1` and `w` a place of `E` above `p`. An
infinite place `v`, read as an element of `Gal(E/K)`, sends `w` to its conjugate `star w` if and
only if `v` is an odd power of the place named by `-p`. -/
lemma smul_eq_star_iff_of_inert (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_inert : chiK P.d p = -1) :
    v • w = star w ↔ ∃ n : ℕ, v = P.placeOfInt s (-p) ^ n ∧ Odd n := by
  -- the Frobenius element is `(-p, -1)`, and `(-1) ^ n = -1` says that `n` is odd
  rw [smul_eq_star_iff_exists_frobElem_pow hp_mem (not_dvd_q₁_mul_d_of_inert h_inert)]
  simp [h_inert, neg_one_pow_eq_ite]

/-- Let `p` be a prime inert in `K`, that is `(p/d) = chiK P.d p = -1`, let `n` be odd, and let `τ`
be the element of `Gal(E/K)` at the place `P.placeOfInt s (-p ^ n)` of the class of `-pⁿ` in
`(ℤ/q₁)ˣ`. Then `y ^ pⁿ ≡ τ ȳ` modulo `p` for every integer `y` of `E`. -/
lemma natCast_dvd_pow_sub_galOfPlaceInt_star (hp_inert : chiK P.d p = -1) {n : ℕ} (hn : Odd n)
    (y : 𝓞 (P.E s)) :
    (p : 𝓞 (P.E s)) ∣ y ^ p ^ n - galOfPlaceInt (P.placeOfInt s (-p ^ n)) (star y) := by
  -- Modulo `p`, the `n`-th power of Frobenius is `τ` composed with conjugation
  -- (`forall_map_galOfPlaceInt_eq_pow_iff`).
  obtain ⟨w, hp_mem⟩ := FinPlace.exists_natCast_mem (P.E s) p
  let Q : Type := 𝓞 (P.E s) ⧸ Ideal.span {(p : 𝓞 (P.E s))}
  have : CharP Q p := CharP.quotient _ p (coe_subset_nonunits w.isPrime.ne_top hp_mem)
  let π : 𝓞 (P.E s) →+* Q := Ideal.Quotient.mk _
  have hp_not_dvd_q₁ : ¬p ∣ P.q₁ s :=
    fun h_dvd ↦ not_dvd_q₁_mul_d_of_inert hp_inert (h_dvd.mul_right P.d)
  have h_frob : π (galOfPlaceInt (P.placeOfInt s (-p ^ n)) (star y)) =
      π (starRingAut (star y)) ^ p ^ n :=
    (forall_map_galOfPlaceInt_eq_pow_iff hp_not_dvd_q₁ π n isIdOrConjWithSign_star).2
      ⟨by rw [neg_one_mul], by simp [hp_inert, hn.neg_one_pow]⟩ (star y)
  rw [starRingAut_apply, star_star, ← map_pow] at h_frob
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h_frob.symm)

/-- Let `p` be a prime with Legendre symbol `(p/d) = -1` and `w` a place of `E` above `p`. Then the
norm `w.q` of `w` is `p ^ lcm o 2`, where `o` is the order of the infinite place named by `-p`, that
is of the class of `-p` in `(ℤ/q₁)ˣ`. -/
lemma q_eq_pow_lcm_of_inert (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) (h_inert : chiK P.d p = -1) :
    w.q = p ^ (orderOf (P.placeOfInt s (-p))).lcm 2 := by
  rw [q_eq_pow_orderOf_frobElem hp_mem (not_dvd_q₁_mul_d_of_inert h_inert), Prod.orderOf]
  simp [h_inert]

/-! ### Primes congruent to `1` modulo `q₁ d` -/

variable (hp_modEq : p ≡ 1 [MOD P.q₁ s * P.d])
include hp_modEq

omit [Fact p.Prime] in
/-- For `p ≡ 1` modulo `q₁ d`, the character value `chiK d p` is `1`. -/
lemma chiK_eq_one_of_modEq_one : chiK P.d p = 1 := by
  simp [(natCast_eq_natCast_iff p 1 P.d).2 hp_modEq.of_mul_left]

/-- A prime `p ≡ 1` modulo `q₁ d` does not divide `q₁ d`. -/
@[local simp]
lemma not_dvd_q₁_mul_d_of_modEq_one :
    ¬p ∣ P.q₁ s * P.d := fun h_dvd ↦ hp.out.not_dvd_one ((hp_modEq.dvd_iff h_dvd).1 dvd_rfl)

omit [Fact p.Prime] in
/-- For `p ≡ 1` modulo `q₁ d`, the Frobenius pair `frobElem s p` is the identity `1`. -/
lemma frobElem_eq_one : P.frobElem s p = 1 := by
  simp [placeOfInt, chiK_eq_one_of_modEq_one hp_modEq,
    (natCast_eq_natCast_iff p 1 (P.q₁ s)).2 hp_modEq.of_mul_right]

/-- If `w` is a finite place of `E` above a prime `p ≡ 1` modulo `q₁ d`, then no infinite place `v`
of `E`, read as an element of `Gal(E/K)`, sends `w` to its complex conjugate `star w`. -/
lemma smul_ne_star (hp_mem : (p : 𝓞 (P.E s)) ∈ w.asIdeal) :
    v • w ≠ star w := by
  -- the Frobenius element is trivial, so `(v, -1)` is not a power of it
  rw [Ne, smul_eq_star_iff_exists_frobElem_pow hp_mem (not_dvd_q₁_mul_d_of_modEq_one hp_modEq),
    frobElem_eq_one hp_modEq]
  simp

end Decomposition

end New.Parameters

end
