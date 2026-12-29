module

public import TauCeti.Algebra.Group.Units.UnitOrOne
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.Cyclotomic.RootsOfUnity
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cardinality
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Parameters
import TauCeti.NumberTheory.NumberField.Cyclotomic.Finrank
public import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Lib.ClassField.Places.DecompositionCyclotomic
public import Lib.General.NumberTheory.ImaginaryQuadraticField
public import Lib.General.NumberTheory.EmbeddingsAndDifferent

/-!
# The parameters q₀ and d, the field E = K(ζ), its infinite places and its roots of unity

Fix a multiple `q₀` of `18480` and a prime `d ≡ q₀/2 - 1 mod q₀`. Let `K = ℚ(√-d)`, and let
`E = K(ζ)` with `ζ` of order `q₁ = q₀ * towerDeg s`. The file counts the places, describes how they
act on `ζ`, shows that every root of unity of `E` is a power of `ζ`, and writes norms from `E` to
`K` as products over the embeddings `Φ v`. In the comments `c = ⌊log₃ s⌋ + 5`, so that
`towerDeg s = 3^c 2^s`, `φ` is Euler's totient function, and `P.Φ s` is the type of infinite places
of `E`.

## Main definitions and results

* `New.Parameters`: a multiple `q₀` of `18480` and a prime `d ≡ q₀/2 - 1 mod q₀`. Then `d ≡ 7 mod 8`
  and `(p / d) = 1` for each prime `p ∣ q₁` (`New.Parameters.chiK_eq_one_of_dvd`).
* `New.Parameters.irreducible_cyclotomic`: the cyclotomic polynomial of order `q₁` is irreducible
  over `K`, so `Gal(E/K) = (ℤ/q₁)ˣ`. `E` embeds in `ℚ(ζ_{q₁ d})`, hence is abelian over `ℚ`.
* `New.Parameters.galOfPlace`, `New.Parameters.placeMulEquiv`: the infinite places of `E` form a
  group, identified with `Gal(E/K)` and `(ℤ/q₁)ˣ`. Composing a fixed embedding of `E` in `ℂ` over
  `K` with these automorphisms gives one embedding for each infinite place, the CM type of `E`.
* `New.Parameters.numInfPlaces_E`, `New.Parameters.card_placeClass_eq_one_eq_towerDeg`: there are
  `towerDeg s * φ(q₀)` places, `towerDeg s` of them of class `1` modulo `q₀`.
* `New.Parameters.exists_zeta_pow_eq`: every root of unity of `E` is a power of `ζ`.
* `New.Parameters.prod_phi_eq_norm`: the product of the images of `y` under the `K`-embeddings `Φ v`
  of `E` in `ℂ` is the norm of `y` from `E` to `K`.

The basic facts on the field `E` are proved in `Lib` or in
`New.Derivatives.Field.PrimeDecomposition`:
* the ring of integers: `New.Parameters.adjoin_betaKInE_zetaInt_eq_top`, in the latter file;
* the different of `E` over its real subfield and the places fixed by conjugation:
  `New.differentIdeal_eq_top_of_add_star_eq_one`, `New.two_notMem_of_star_eq` and
  `New.exists_sq_eq_q_of_star_eq` in `Lib`.

Notions from other files:
* `New.chiK d` is the Legendre symbol `(· / d)`, the character of `ℚ(√-d)` for `d ≡ 3 mod 4`.
* `New.CMType E` is a choice, for each infinite place of the CM field `E`, of an embedding in `ℂ`
  that induces it; `Φ v` is the embedding chosen at `v`.
-/

@[expose] public section

noncomputable section

/-!
## The parameters q₀, d, the field E and its group Φ of infinite places

* `New.Parameters.q₂` and `New.Parameters.bigOmega`: the number `(q₀ d) ^ (s + 6)`, and a real
  constant built from `L'/L(1, χ_K)` and the root discriminant of `E`.
-/

open TauCeti.OneSidedBound (towerDeg)

section Parameters

open NumberField Polynomial IsCyclotomicExtension InfinitePlace IsAlgClosed cyclotomic
  NeZero IsMulCommutative

/-- The fixed parameters: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a prime `d` with
`d ≡ q₀/2 - 1 mod q₀`. The congruence is stated as: `q₀` divides `2 (d + 1)` but not `d + 1`.
The first part forces `q₀ ≠ 0`; as `q₀` is even, it says that `q₀/2` divides `d + 1`, and the
second part says that the quotient is odd. The exponent `ε` of the scales is not a field: it enters
only the existence of admissible data (`New.eventually_exists_data`). -/
@[local grind]
structure New.Parameters where
  /-- The modulus `q₀`. -/
  q₀ : ℕ
  /-- The prime `d` with `K = ℚ(√-d)`. -/
  d : ℕ
  /-- `q₀` is a multiple of `18480 = 16 · 3 · 5 · 7 · 11`. -/
  dvd_q₀ : 18480 ∣ q₀
  /-- `d` is prime. -/
  d_prime : d.Prime
  /-- `d ≡ q₀/2 - 1 mod q₀`, stated as: `q₀` divides `2 (d + 1)` but not `d + 1`. -/
  q₀_dvd_and_not_dvd : q₀ ∣ 2 * (d + 1) ∧ ¬q₀ ∣ d + 1

namespace New.Parameters

variable (P : Parameters) (s : ℕ)

/-- The arithmetic parameters of the tower, in Tau Ceti's representation. -/
def toTauCeti : TauCeti.OneSidedBound.Parameters :=
  ⟨P.q₀, P.d, (by norm_num : 1680 ∣ 18480).trans P.dvd_q₀, P.d_prime, P.q₀_dvd_and_not_dvd.1,
    P.q₀_dvd_and_not_dvd.2⟩

instance : NeZero P.q₀ := ⟨P.toTauCeti.q₀_ne_zero⟩

/-- The prime `d` is congruent to 7 modulo 8: `d + 1` is an odd multiple of `q₀/2`, and `16` divides
`q₀`. -/
@[local grind! .]
instance instPrimeSevenModEight : PrimeSevenModEight P.d where
  out := P.d_prime
  mod_eight := P.toTauCeti.d_mod_eight

/-- The ratio `q₁ / q₀ = towerDeg s = 3 l₀ 2 ^ s` is not zero. -/
instance _root_.New.neZero_towerDeg : NeZero (towerDeg s) :=
  ⟨(TauCeti.OneSidedBound.towerDeg_pos s).ne'⟩

/-- The order `q₁ = q₀ * towerDeg s` of the root of unity `ζ` that generates `E` over `K`. -/
abbrev q₁ : ℕ := P.q₀ * towerDeg s

/-- The order of the root of unity generating the tower is a multiple of the base modulus. -/
lemma q₀_dvd_q₁ : P.q₀ ∣ P.q₁ s := P.q₀.dvd_mul_right (towerDeg s)

/-- Both parameter records give the same modulus at each level of the tower. -/
lemma toTauCeti_q₁ : P.toTauCeti.q₁ s = P.q₁ s := by
  rw [TauCeti.OneSidedBound.Parameters.q₁_def]; rfl

/-- The modulus `P.q₀` is even. -/
lemma two_dvd_q₀ : 2 ∣ P.q₀ := P.toTauCeti.two_dvd_q₀

/-- The modulus `P.q₀` is divisible by `3`. -/
lemma three_dvd_q₀ : 3 ∣ P.q₀ := P.toTauCeti.three_dvd_q₀

variable {s} in
/-- Let `P : Parameters` consist of the modulus `q₀` and the prime `d ≡ q₀/2 - 1 mod q₀`. Every
prime `p` dividing `P.q₁ s = q₀ * towerDeg s`, where `towerDeg s` is a power of `3` times `2 ^ s`,
divides `(d + 1) / 4`, the norm of `(1 + √-d) / 2`. -/
lemma dvd_d_add_one_div_four_of_dvd_q₁ {p : ℕ} (hp : p.Prime) (hp_dvd : p ∣ P.q₁ s) :
    p ∣ (P.d + 1) / 4 :=
  P.toTauCeti.dvd_d_add_one_div_four hp (by rwa [P.toTauCeti_q₁])

/-- The prime `d` exceeds `64`, as `2 (d + 1)` is a positive multiple of `q₀ ≥ 18480`. -/
lemma sixty_four_lt_d : 64 < P.d := P.toTauCeti.sixty_four_lt_d

/-- Every prime factor of `q₁ = P.q₁ s` divides `n = (d + 1) / 4`, so `q₁ ∣ n ^ q₁`. -/
lemma q₁_dvd_pow_q₁ : P.q₁ s ∣ ((P.d + 1) / 4) ^ P.q₁ s := by
  rw [← P.toTauCeti_q₁]
  exact P.toTauCeti.q₁_dvd_norm_pow s

variable {s} in
/-- For every natural divisor `p` of `P.q₁ s = q₀ * towerDeg s`, the Legendre symbol
`chiK d p = (p / d)` is `1`. For prime `p`, this is the criterion for splitting in
`K = ℚ(√-d)`. -/
lemma chiK_eq_one_of_dvd {p : ℕ} (hp_dvd : p ∣ P.q₁ s) : chiK P.d p = 1 :=
  (chiK_eq_legendreSym P.d p).trans <|
    P.toTauCeti.legendreSym_eq_one_of_dvd_q₁ (P.toTauCeti_q₁ s ▸ hp_dvd)

/-- A prime that does not split in `K = ℚ(√-d)`, that is `χ_K(p) ≠ 1`, is at least `13`. -/
lemma thirteen_le_of_chiK_ne_one {p : ℕ} (hp : p.Prime) (h_ne : chiK P.d p ≠ 1) : 13 ≤ p :=
  -- `11` divides `q₀`, so it splits.
  P.toTauCeti.thirteen_le_of_legendreSym_ne_one
    (P.toTauCeti.legendreSym_eq_one_of_dvd_q₀ ((by norm_num : 11 ∣ 18480).trans P.dvd_q₀))
    hp.ne_zero (by rwa [← chiK_eq_legendreSym])

/-! ### The fields `K` and `E` -/

/-- The imaginary quadratic field K = ℚ(i√d), as a subfield of ℂ. -/
abbrev K : IntermediateField ℚ ℂ := QuadField P.d

/-- The number `q₂ = (q₀ d) ^ (s + 6)`, a multiple of `q₁ d`; the three primes of the data are `≡ 1`
modulo its square. -/
def q₂ : ℕ := (P.q₀ * P.d) ^ (s + 6)
  deriving NeZero

variable {P s} in
/-- Let `P` consist of the modulus `q₀` and the prime `d`. The product `q₁ d`, where
`q₁ = q₀ * towerDeg s = q₀ * 3 ^ (⌊log₃ s⌋ + 5) * 2 ^ s` is the order of `ζ`, divides
`q₂ = (q₀ d) ^ (s + 6)`. -/
lemma q₁_mul_d_dvd_q₂ : q₁ P s * P.d ∣ P.q₂ s := by
  have h := P.toTauCeti.q₁_mul_d_dvd_q₂ s
  rwa [P.toTauCeti_q₁, TauCeti.OneSidedBound.Parameters.q₂_def] at h

/-- The order `P.q₁ s` and the prime `P.d` are coprime. -/
lemma coprime_q₁_d : (P.q₁ s).Coprime P.d :=
  P.toTauCeti_q₁ s ▸ P.toTauCeti.coprime_q₁_d s

/-- The absolute discriminant of the quadratic base field `ℚ(√-d)` is `d`. -/
lemma natAbs_discr_K : (discr P.K).natAbs = P.d := by
  rw [QuadField.discr_eq_oddPrimeDiscriminant P.d,
    TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs]

/-- The order `q₁` is coprime to the absolute discriminant of `K`. -/
lemma coprime_discr_q₁ : (discr P.K).natAbs.Coprime (P.q₁ s) := by
  rw [P.natAbs_discr_K]
  exact (P.coprime_q₁_d s).symm

/-- The field E = K(ζ) obtained from K by adjoining a primitive root of unity ζ of order q₁ = 3^c
2^s q₀. -/
def E : Type := CyclotomicField (P.q₁ s) P.K
  deriving Field, Algebra P.K, NumberField

/-- The infinite places of the field E = K(ζ) at level s; they carry the group structure of
Gal(E/K) (`New.Parameters.galOfPlace`). -/
protected abbrev Φ : Type := InfinitePlace (P.E s)

/-- The real number exp(γ − Re L′/L(1, χ_K))·2π/rd_E, with γ Euler's constant and rd_E the
root discriminant of E. -/
def bigOmega : ℝ := Real.exp (chowlaSelbergConst P.d) * (2 * Real.pi / rootDiscr (P.E s))

instance : IsCyclotomicExtension {P.q₁ s} P.K (P.E s) := CyclotomicField.isCyclotomicExtension ..

/-- The cyclotomic polynomial of order `q₁` is irreducible over `K` because `q₁` is
coprime to the discriminant of `K`. -/
lemma irreducible_cyclotomic : Irreducible (cyclotomic (P.q₁ s) P.K) := by
  exact (IsCyclotomicExtension.irreducible_cyclotomic_iff_finrank_eq_totient P.K (P.E s)).2
    (IsCyclotomicExtension.finrank_eq_totient P.K (P.E s) (P.q₁ s) (P.coprime_discr_q₁ s))

variable {P s} in
/-- A chosen ℚ-algebra embedding of E = K(ζ), ζ of order q₁, into the cyclotomic field
ℚ(ζ_{q₁d}). -/
def toCycloField : E P s →ₐ[ℚ] cycloField (P.q₁ s * P.d) :=
  have hζ := zeta_spec (P.q₁ s * P.d) ℚ (cycloField (P.q₁ s * P.d))
  -- `ζ ^ q₁` is a primitive `d`-th root of unity, so the Gauss sum embeds `K`.
  let := (QuadField.embOfPrimitiveRoot P.d (hζ.pow NeZero.one_le rfl)).toAlgebra
  -- `ζ ^ d` is a primitive `q₁`-th root of unity: the cyclotomic polynomial of order `q₁` splits.
  (SplittingField.lift _ (by
    simp [cyclotomic_eq_prod_X_sub_primitiveRoots (hζ.pow one_le (mul_comm ..))])).toRatAlgHom

instance : IsAbelianGalois ℚ (P.E s) := (isAbelianGalois {P.q₁ s * P.d} ..).of_algHom toCycloField

instance : IsAbelianGalois P.K (P.E s) := .tower_top ℚ ..

instance : IsTotallyComplex (P.E s) := isTotallyComplex_of_algebra P.K _

/-! ### The infinite places of `E` as a group -/

/-- Two `K`-embeddings of `E` in `ℂ` that induce the same infinite place are equal. -/
lemma algHom_eq_of_mk_eq {φ ψ : P.E s →ₐ[P.K] ℂ}
    (h_mk : InfinitePlace.mk φ.toRingHom = InfinitePlace.mk ψ.toRingHom) : φ = ψ := by
  obtain h_eq | h_conj := mk_eq_iff.1 h_mk
  · exact AlgHom.toRingHom_injective h_eq
  · -- Restricted to `K`, this says that the embedding of the imaginary field `K` is real.
    have h_real : ComplexEmbedding.IsReal (algebraMap P.K ℂ) := RingHom.ext fun x ↦ by
      simpa using RingHom.congr_fun h_conj (algebraMap P.K (P.E s) x)
    exact absurd h_real (IsTotallyComplex.complexEmbedding_not_isReal _)

/-- The infinite places of E form a commutative group. The law is transported from Gal(E/K) along
the bijection that sends g to the place of a fixed embedding of E over K composed with g. -/
instance : CommGroup (P.Φ s) :=
  -- Bind locally to avoid slow fallback searches for `Module.IsTorsionFree`.
  have : Module.IsTorsionFree P.K (P.E s) := DivisionSemiring.to_moduleIsTorsionFree
  have : Module.IsTorsionFree P.K ℂ := DivisionSemiring.to_moduleIsTorsionFree
  (Equiv.ofBijective (fun g : Gal(P.E s/P.K) ↦ InfinitePlace.mk (lift.comp g.toAlgHom).toRingHom)
    (by
      refine ⟨fun g g' h ↦ AlgEquiv.ext fun x ↦ ?_, fun w ↦ ?_⟩
      · exact lift.injective (AlgHom.congr_fun (P.algHom_eq_of_mk_eq s h) x)
      · -- All infinite places of `E` lie above the one infinite place of `K`, so they are
        -- conjugate, and `g` sends the place of an embedding `φ` to that of `φ ∘ g⁻¹`.
        obtain ⟨g, hg⟩ : ∃ g : Gal(P.E s/P.K),
            g • InfinitePlace.mk (lift : P.E s →ₐ[P.K] ℂ).toRingHom = w :=
          exists_smul_eq_of_comap_eq (k := P.K) (by subsingleton)
        exact ⟨g⁻¹, hg⟩)).symm.commGroup

/-- The isomorphism v ↦ σ_v from the group of infinite places of E to Gal(E/K). The place that
corresponds to a in (ℤ/q₁)^× goes to the automorphism ζ ↦ ζ^a. -/
def galOfPlace : P.Φ s ≃* Gal(P.E s/P.K) := Equiv.mulEquiv _

/-- The group isomorphism from the group of infinite places of E to (ℤ/q₁)^×. It is the composite of
`New.Parameters.galOfPlace` with the isomorphism Gal(E/K) ≅ (ℤ/q₁)^× given by the action on ζ. -/
def placeMulEquiv : P.Φ s ≃* (ZMod (P.q₁ s))ˣ :=
  (P.galOfPlace s).trans (autEquivPow (P.E s) (P.irreducible_cyclotomic s))

/-- The infinite place of E named by the class of the integer ν modulo q₁ if ν is prime to q₁, and
the identity place otherwise. -/
def placeOfInt (ν : ℤ) : P.Φ s :=
  (P.placeMulEquiv s).symm (Units.unitOrOne (ν : ZMod (P.q₁ s)))

variable {s} in
/-- For a divisor m of q₁, the homomorphism from the group of infinite places of E, identified with
(ℤ/q₁)^×, to (ℤ/m)^× given by reduction modulo m. -/
def placeClass {m : ℕ} (d : m ∣ P.q₁ s) : P.Φ s →* (ZMod m)ˣ :=
  (ZMod.unitsMap d).comp (P.placeMulEquiv s).toMonoidHom

/-- A chosen primitive q₁-th root of unity ζ in E. -/
def ζ : P.E s := zeta (P.q₁ s) P.K (P.E s)

/-- The CM type of E: the embedding at the place v is a fixed embedding of E over K composed with
the automorphism `New.Parameters.galOfPlace` s v. -/
instance : CMType (P.E s) :=
  -- Bind locally to avoid slow fallback searches for `Module.IsTorsionFree`.
  have : Module.IsTorsionFree P.K (P.E s) := DivisionSemiring.to_moduleIsTorsionFree
  have : Module.IsTorsionFree P.K ℂ := DivisionSemiring.to_moduleIsTorsionFree
  { Φ v := (lift.comp (P.galOfPlace s v).toAlgHom).toRingHom
    mk_Φ := (P.galOfPlace s).left_inv }

/-- For each infinite place `v` of `E`, the embedding `Φ v` of `E` into `ℂ` chosen at `v` restricts
on `K` to the inclusion of `K` in `ℂ`: `Φ v (algebraMap K E x) = x`. -/
@[simp]
lemma phi_algebraMap (v : InfinitePlace (P.E s)) (x : P.K) :
    Φ v (algebraMap P.K (P.E s) x) = x := by simp [Φ]

end New.Parameters

end Parameters

/-!
## The order of Φ, classes of places and the action on roots of unity

`New.Parameters.placeClass` is the class of a place modulo a divisor of `q₁`, and
`New.Parameters.placeOfInt` is the place named by an integer prime to `q₁` (the identity for other
integers).

* `New.Parameters.galOfPlace_zeta`, `New.Parameters.galOfPlace_placeOfInt_zeta`: a place acts on `ζ`
  by raising it to the power that names it.
-/

section InfinitePlaces

open IsCyclotomicExtension Finset Polynomial Complex Fintype ZMod NeZero

namespace New.Parameters

variable {P : Parameters} {s : ℕ}

variable (s) in
/-- The number of infinite places `Core.numInfPlaces` of E = K(ζ), ζ of order q₁ = 3^c 2^s q₀, is
3^c 2^s φ(q₀), where 3^c 2^s = `TauCeti.OneSidedBound.towerDeg` s and φ is Euler's totient
function. -/
lemma numInfPlaces_E : Core.numInfPlaces (P.E s) = towerDeg s * P.q₀.totient := by
  simp [card_congr (P.placeMulEquiv s).toEquiv, ← P.toTauCeti_q₁ s, toTauCeti]

/-- Given that `P.q₀` divides `P.q₁ s` (`h_dvd`), exactly `towerDeg s = P.q₁ s / P.q₀` elements `v`
of `P.Φ s`, the infinite places of `P.E s`, have class `1` modulo `P.q₀`
(`New.Parameters.placeClass`). -/
lemma card_placeClass_eq_one_eq_towerDeg (h_dvd : P.q₀ ∣ P.q₁ s) :
    #{v : P.Φ s | P.placeClass h_dvd v = 1} = towerDeg s := by
  -- The homomorphism `P.placeClass h_dvd` is onto `(ZMod q₀)ˣ`, so its kernel has index `φ(q₀)` in
  -- the group of the `towerDeg s * φ(q₀)` infinite places.
  have h_index : (P.placeClass h_dvd).ker.index = P.q₀.totient := by
    simp [placeClass, Subgroup.index_ker, unitsMap_surjective]
  simpa [h_index, numInfPlaces_E, ne, Fintype.card_subtype] using
    (P.placeClass h_dvd).ker.card_mul_index

lemma isPrimitiveRoot_zeta : IsPrimitiveRoot (P.ζ s) (P.q₁ s) := zeta_spec ..

/-! ### The action on the root of unity, and places named by integers -/

/-- The embedding `Φ (v * v')` at the place `v * v'` is `Φ v` composed with the automorphism
`P.galOfPlace s v'` of `P.E s` attached to `v'`: `Φ (v * v') x = Φ v (P.galOfPlace s v' x)`. -/
lemma phi_mul (v v' : P.Φ s) (x : P.E s) : Φ (v * v') x = Φ v (P.galOfPlace s v' x) := by simp [Φ]

/-- The involution `star` of the CM field `E` inverts `ζ`. -/
@[simp]
lemma star_zeta : star (P.ζ s) = (P.ζ s)⁻¹ := by
  -- Under an embedding in `ℂ` a root of unity has norm `1`, so its inverse is its conjugate.
  have h_norm : ‖Φ 1 (P.ζ s)‖ = 1 :=
    (isPrimitiveRoot_zeta.map_of_injective (Φ 1).injective).norm'_eq_one out
  exact (Φ 1).injective (by simp [inv_eq_conj h_norm])

/-- The automorphism attached to the place `v` raises `ζ` to the residue modulo `q₁` that names
`v`, that is, the image of `v` in `(ℤ/q₁)ˣ` under `New.Parameters.placeMulEquiv`. -/
lemma galOfPlace_zeta (v : P.Φ s) :
    P.galOfPlace s v (P.ζ s) = P.ζ s ^ (P.placeMulEquiv s v : ZMod (P.q₁ s)).val := by
  exact autEquivPow_spec _ (P.irreducible_cyclotomic s) _

lemma two_pow_dvd_q₁ : 2 ^ (s + 1) ∣ P.q₁ s :=
  P.toTauCeti_q₁ s ▸ P.toTauCeti.two_pow_succ_dvd_q₁ s

/-- The `i`-th power of the place named by `ν` is the place named by `ν ^ i`. This holds also for
`ν` not prime to `q₁`, when both sides are the identity place. -/
lemma placeOfInt_pow {ν : ℤ} (i : ℕ) : P.placeOfInt s ν ^ i = P.placeOfInt s (ν ^ i) := by
  simp [placeOfInt]

/-- For `ν` prime to `q₀`, the place named by `ν` (`New.Parameters.placeOfInt`) corresponds to the
residue of `ν` under the isomorphism of the group of places with `(ℤ/q₁)ˣ`. -/
lemma placeMulEquiv_placeOfInt {ν : ℤ} (h_cop : IsCoprime ν P.q₀) :
    (P.placeMulEquiv s (P.placeOfInt s ν) : ZMod (P.q₁ s)) = ν := by
  have h_unit : IsUnit (ν : ZMod (P.q₁ s)) := by
    rw [← P.toTauCeti_q₁ s, P.toTauCeti.isUnit_intCast_q₁_iff]
    exact (isUnit_intCast_iff_isCoprime ν P.q₀).2 h_cop.symm
  simp [placeOfInt, h_unit]

/-- For `ν` prime to `q₀`, the place named by `ν` (`New.Parameters.placeOfInt`) has class `ν` modulo
each divisor `m` of `q₁`, `placeClass` being the reduction to `(ℤ/m)ˣ` of `(ℤ/q₁)ˣ`. -/
lemma placeClass_placeOfInt {ν : ℤ} (h_cop : IsCoprime ν P.q₀) {m : ℕ} {h_dvd : m ∣ P.q₁ s} :
    (P.placeClass h_dvd (P.placeOfInt s ν) : ZMod m) = ν := by
  simp [placeClass, unitsMap_val, placeMulEquiv_placeOfInt h_cop, h_dvd]

/-- For an integer ν prime to q₀, the element of Gal(E/K) attached to the infinite place named by ν
(`New.Parameters.placeOfInt`) sends the chosen primitive q₁-th root of unity ζ to ζ^ν. -/
lemma galOfPlace_placeOfInt_zeta {ν : ℤ} (h_cop : IsCoprime ν P.q₀) :
    P.galOfPlace s (P.placeOfInt s ν) (P.ζ s) = P.ζ s ^ ν := by
  -- The exponent in `galOfPlace_zeta` is `ν % q₁`, and `ζ ^ q₁ = 1`.
  rw [galOfPlace_zeta, placeMulEquiv_placeOfInt h_cop, ← zpow_natCast, val_intCast]
  exact TauCeti.zpow_eq_zpow_of_modEq isPrimitiveRoot_zeta.pow_eq_one (Int.mod_modEq _ _)

/-- For parameters `P`, no power of the prime `d` is congruent to `-1` modulo `q₀`. As `d` is odd
and `q₀` divides `2 (d + 1)` but not `d + 1`, we have `d ^ 2 = 1` in `ZMod q₀`, and the powers `1`
and `d` of `d` both differ from `-1`. -/
lemma d_pow_ne_neg_one (n : ℕ) : (P.d : ZMod P.q₀) ^ n ≠ -1 :=
  P.toTauCeti.d_pow_ne_neg_one n

/-- Let `ν` be an integer and suppose `q₀ ∣ q₁`. The place `P.placeOfInt s ν` of `E` is the one that
corresponds to `ν mod q₁` under the isomorphism of the group of places with `(ℤ/q₁)ˣ` if `ν` is a
unit modulo `q₁`, and the identity place otherwise; `P.placeClass h_dvd` reduces the element of
`(ℤ/q₁)ˣ` of a place modulo `q₀`. This class is `-1` if and only if `ν ≡ -1` modulo `q₀`. -/
@[simp]
lemma placeClass_placeOfInt_eq_neg_one_iff {ν : ℤ} (h_dvd : P.q₀ ∣ P.q₁ s) :
    P.placeClass h_dvd (P.placeOfInt s ν) = -1 ↔ (ν : ZMod P.q₀) = -1 := by
  simp only [placeClass, placeOfInt, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  revert h_dvd
  rw [← P.toTauCeti_q₁ s]
  intro h_dvd
  simpa only [TauCeti.OneSidedBound.Parameters.placeOfInt_def,
    ← ZMod.intCast_eq_intCast_iff, Int.cast_neg, Int.cast_one] using!
    P.toTauCeti.unitsMap_placeOfInt_eq_neg_one_iff s ν

end New.Parameters

end InfinitePlaces

/-! ## Roots of unity of E and norms to K -/

namespace New.Parameters

variable {P : Parameters} {s : ℕ}

/-- For parameters `P : Parameters` and a level `s` (both implicit), every root of unity `y`
(element of finite order) of the field `P.E s` is a power `ζ P s ^ k` with `k < P.q₁ s`. -/
lemma exists_zeta_pow_eq {y : P.E s} (hy : IsOfFinOrder y) : ∃ k < P.q₁ s, ζ P s ^ k = y := by
  refine isPrimitiveRoot_zeta.eq_pow_of_pow_eq_one (orderOf_dvd_iff_pow_eq_one.1 ?_)
  have : NeZero (orderOf y) := ⟨hy.orderOf_pos.ne'⟩
  have h_finrank : Module.finrank ℚ (P.E s) = 2 * (P.q₁ s).totient := by
    simp [finrank_eq_two_mul_card_infinitePlace, Fintype.card_congr (P.placeMulEquiv s).toEquiv]
  refine (IsPrimitiveRoot.orderOf y).dvd_of_finrank_lt_totient_mul_prime hy.orderOf_pos.ne'
    isPrimitiveRoot_zeta toCycloField
    (((even_iff_two_dvd.2 P.two_dvd_q₀).mul_right _).mul_right _) P.d_prime ?_
  rw [h_finrank, Nat.totient_mul (P.coprime_q₁_d s), Nat.totient_prime P.d_prime, mul_comm]
  exact Nat.mul_lt_mul_of_pos_left (by have := P.sixty_four_lt_d; omega)
    (Nat.totient_pos.2 (NeZero.pos _))

/-- The norm of `ζ` from `E` to `K` is `1`, as `q₁ ≠ 2`. -/
lemma norm_zeta_eq_one : Algebra.norm P.K (ζ P s) = 1 := by
  have h_le : 18480 ≤ P.q₁ s := Nat.le_of_dvd (NeZero.pos _) (P.dvd_q₀.mul_right _)
  exact isPrimitiveRoot_zeta.norm_eq_one (by omega) (P.irreducible_cyclotomic s)

/-- Let `Φ v` be the embedding of `E` in `ℂ` chosen at the infinite place `v`: it induces `v` and
fixes `K = ℚ(√-d)`, and each `K`-embedding of `E` is `Φ v` for exactly one place `v`. The product
over all `v` of the images `Φ v y` is the norm of `y` from `E` to `K`, seen in `ℂ`. -/
lemma prod_phi_eq_norm {y : P.E s} :
    ∏ v : NumberField.InfinitePlace (P.E s), Φ v y = Algebra.norm P.K y := by
  -- The norm is the product of the Galois conjugates `galOfPlace v y`; apply the embedding `Φ 1`,
  -- which fixes `K` and carries `galOfPlace v y` to `Φ v y`.
  rw [← phi_algebraMap P s 1 (Algebra.norm P.K y), Algebra.norm_eq_prod_automorphisms,
    map_prod]
  refine Fintype.prod_equiv (P.galOfPlace s).toEquiv _ _ fun v ↦ ?_
  simpa using phi_mul 1 v y

end New.Parameters

end
