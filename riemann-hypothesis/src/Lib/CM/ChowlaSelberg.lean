module

import Mathlib.Algebra.Order.Monoid.Unbundled.Units
import Mathlib.Algebra.Ring.IsFormallyReal
import TauCeti.NumberTheory.Multiquadratic.Quadratic.SquareIdealRepresentative
import TauCeti.NumberTheory.NumberField.Quadratic.ChowlaSelberg
public import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
public import Lib.CM.ConjugateCurve
public import Lib.General.Algebra.AdicCompletion
import Lib.CM.Integrality.IsogenyIntegrality
import Lib.ClassField.Places.ValuationSubrings
public import Mathlib.Algebra.Algebra.Subalgebra.Pointwise

/-!
# Odd class number, ζ_K = ζ·L(s, χ), theta functions with CM and Chowla–Selberg

Throughout, `K = ℚ(√-d)` (`New.QuadField d`) for a prime `d ≡ 7 mod 8` (`New.PrimeSevenModEight d`),
and `χ` is the Legendre symbol modulo `d`. For such `K` the class number is odd, and the Dedekind
zeta function factors as `ζ_K(s) = ζ(s) L(s, χ)`. The second part treats curves with complex
multiplication by `K`, given by CM lattices `C : New.CMLattice d`. For these curves the file proves
a complex multiplication law for the translates of the theta function when the lattice is `Ω₀ 𝓞_K`,
and the formula of Chowla and Selberg for the areas of the conjugate lattices.

## Main definitions and results

* `New.QuadField.classGroup_sq_bijective`: squaring permutes the class group, that is, the class
  number is odd.
* `New.QuadField.dedekindZeta_eq_zeta_mul_legendreTwist`: `ζ_K(s) = ζ(s) L(s, χ)` for
  `Re(s) > 1`, with `χ` the Legendre symbol modulo `d`.
* `New.CMLattice.IsComplexMultiplicationData`, `New.CMLattice.complex_multiplication_theta`: the
  action of `σ` on the translates of `θ` by torsion points is given by one finite adele of `K`, if
  the lattice is `Ω₀ 𝓞_K`.
* `New.CMLattice.sum_kronecker_terms`: Kronecker's limit formula summed over the class group.
* `New.CMLattice.chowla_selberg`: after scaling by the conjugates of one unit, all conjugate
  lattices have the area that this sum gives.

Notions from other files:
* `New.CMLattice`: A lattice `Λ` stable under the integers of `ℚ(√-d)`, with a point `t` of order
  two modulo `Λ` such that `ω t`, `ω̄ t ∉ Λ` for `ω = (1 + √-d) / 2`, scaled so that `℘''(t) = 2`,
  and a square root `a₁` of `12 ℘(t)`; the discriminant of `Λ` is `a₁⁴ - 64`.
* `New.CMLattice.θ`: The twisted translate of the sigma function by `t`, normalised to `1` at `0`.
* `PeriodPair.area`: The area |Im(ω̄₁ω₂)| of the fundamental parallelogram spanned by the periods
  ω₁, ω₂ of a period pair.
* `New.chowlaSelbergConst`: The real number `γ - Re L'/L(1, χ_K)`, with `γ` Euler's constant.

## Relation to the literature

Known result: The class number of an imaginary quadratic field of prime discriminant is odd. Here it
is stated as bijectivity of squaring on the class group, for primes congruent to 7 modulo 8. Source:
C. F. Gauss, Disquisitiones; D. Cox, Primes of the form x²+ny² (1989), §3 and §6.

Known result: The Dedekind zeta function of a quadratic field is the product of the Riemann zeta
function and the L-function of its character, and the sum of the zeta functions of its ideal
classes. Source: J. Neukirch, Algebraic Number Theory (1999), VII.5 and VII.10.

Known result: The formula of Lerch and of Chowla and Selberg for the geometric mean of
area · |disc|^(1/6) over the ideal classes (`New.CMLattice.sum_kronecker_terms`). Here the
discriminant is prime with 2 split, and the mean is left in terms of the logarithmic derivative of
the L-function at 1, with no Gamma values. The integrality of isogenies then gives one number, a
unit at every p-adic place, whose conjugates scale all conjugate lattices to this area. Source: A.
Selberg, S. Chowla, On Epstein's zeta-function, J. reine angew. Math. 227 (1967) 86-110; B. Gross,
On the periods of abelian varieties, arXiv 2005.04194.

Known result: The main theorem of complex multiplication for elliptic curves, without the
reciprocity law. It is shown that the conjugate lattice is `Ω 𝔠² / N(𝔠)` and that one finite adele
describes the Galois action on the translates of the theta function by torsion points. The adele is
not identified with the Artin map and is not shown here to be a unit. Source: G. Shimura,
Introduction to the Arithmetic Theory of Automorphic Functions (1971), Thm 5.4; J. Milne, Complex
Multiplication (2020), 9.17.
-/

@[expose] public section

/-!
## The odd class number and the factorisation of ζ_K

Only `d` ramifies in `K`, so the class number is odd. The factorisation of the Dedekind zeta
function uses the identification of the field character with the Legendre symbol modulo `d`.
-/

section QuadraticZeta

open NumberField Ideal ClassGroup Nat Equiv Complex CharP DirichletCharacter

namespace New.QuadField

variable {d : ℕ} [PrimeSevenModEight d]

/-- The class number of `K = ℚ(√-d)` is odd for a prime `d ≡ 7 mod 8`: squaring permutes the class
group.

This is Gauss's genus theory in this case, deduced from Tau Ceti's genus bound on the class group
and the fact that the discriminant has just one prime factor, `d`. -/
lemma classGroup_sq_bijective :
    Function.Bijective fun c : ClassGroup (𝓞 (QuadField d)) ↦ c ^ 2 := by
  refine TauCeti.Multiquadratic.bijective_sq_classGroup_of_card_primeFactors_discr_eq_one
    (finrank_eq_two d) ?_
  rw [discr_eq_oddPrimeDiscriminant, TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs,
    (Fact.out : d.Prime).primeFactors, Finset.card_singleton]

/-- The Dedekind zeta function of `ℚ(√−d)` factors as `ζ(s) L(s, χ)` for `Re(s) > 1`, where `χ`
is the twist of the trivial character modulo one by the Legendre symbol modulo `d`.

This is a special case of [Gross, *On the periods of abelian varieties*
(§3, The Chowla-Selberg formula, p. 5)][gross2020]. -/
lemma dedekindZeta_eq_zeta_mul_legendreTwist {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta (QuadField d) s = riemannZeta s * (legendreTwist (N := 1) 1 d).LFunction s := by
  rw [TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction (finrank_eq_two d) hs,
    LFunction_eq_LSeries _ hs, LFunction_eq_LSeries _ hs]
  congr 2
  funext n
  change (↑(TauCeti.Multiquadratic.fundamentalDiscriminantChar _ _ n) : ℂ) = _
  rw [fundamentalDiscriminantChar_eq_chiK, chiK_eq_legendreSym]
  simp [Subsingleton.elim (n : ZMod 1) 1]

end New.QuadField

end QuadraticZeta

/-!
## Complex multiplication for theta functions and the Chowla–Selberg formula

A CM lattice `C : New.CMLattice d` is a lattice `Λ ⊂ ℂ` stable under `𝓞_K`, with a point of order
two and a number `a₁`. For `σ` an automorphism of `ℂ` over `K`, `New.CMLattice.galConjugate C σ` is
a CM lattice with the number `σ a₁`. `New.taylorVia σ f` is the Taylor series at `0` of `f` with `σ`
applied to its coefficients, and `C.twistedTranslate 1 y f` is
`z ↦ exp(-π (z ȳ + |y|²/2) / A) f(z + y)`, with `A` the area of `Λ`.
-/

namespace New

open Complex NumberField Real FractionalIdeal Finset Prod QuadField ClassGroup IsAlgClosed Nat

variable {d : ℕ} [PrimeSevenModEight d]

namespace CMLattice

/-- The lattice of a CM lattice `D` is `w 𝔠²` for a nonzero number `w` and a nonzero integral ideal
`𝔠` of `K = ℚ(√-d)`, because every ideal class of `K` is a square. -/
lemma exists_latticeModule_eq_scaledIdeal_sq (D : CMLattice d) :
    ∃ (w : ℂˣ) (𝔠 : nonZeroDivisors (Ideal (𝓞 (QuadField d)))),
      D.latticeModule = scaledIdeal d (w, FractionalIdeal.mk0 (QuadField d) 𝔠 ^ 2) := by
  -- The lattice is `v 𝔞`; take `𝔠` with `𝔠²` in the class of `𝔞`, so that `u 𝔠² / 𝔞` fixes `v 𝔞`.
  obtain ⟨⟨v, 𝔞⟩, hD⟩ := D.exists_latticeModule_eq_scaledIdeal
  obtain ⟨𝔠, h𝔠 : ClassGroup.mk0 𝔠 ^ 2 = .mk _ 𝔞⟩ :=
    classGroup_sq_bijective.surjective.comp mk0_surjective (.mk _ 𝔞)
  have h_class : ClassGroup.mk (QuadField d) (FractionalIdeal.mk0 (QuadField d) 𝔠 ^ 2 / 𝔞) = 1 := by
    rw [map_div, map_pow, ClassGroup.mk_mk0, h𝔠, div_self']
  obtain ⟨u, hu⟩ := exists_eq_scaledIdeal_mul_of_mk_eq_one h_class (scaledIdeal d (v, 𝔞))
  refine ⟨u * v, 𝔠, ?_⟩
  rw [hD, hu, ← map_mul, Prod.mk_mul_mk, div_mul_cancel]

/-- Let `d` be a prime congruent to 7 mod 8 and `K = ℚ(√-d)`. Let the lattice of the CM lattice `C`
be `Ω₀ 𝓞_K`, let `σ` be an automorphism of `ℂ` over `K`, and let the lattice of the conjugate curve
`C.galConjugate σ` contain `Ω e` and lie in `Ω e⁻¹ 𝓞_K`, with `e ≠ 0` natural. There is a finite
adele `β` of `K` such that, for each `x ∈ K` and each `x' ∈ K` close enough to `β x` in the finite
adeles, applying `σ` to the coefficients of the Taylor series at 0 of the degree-1 twisted translate
`z ↦ exp(−π(z·ȳ + |y|²/2)/A)·θ(z + y)` of `C.θ` by `y = x Ω₀` (with `A` the area of the lattice)
gives the Taylor series at 0 of the degree-1 twisted translate of the conjugate curve's `θ` by
`x' Ω`. -/
lemma exists_finAdele_taylorVia_twistedTranslate_theta (C : CMLattice d)
    (σ : Gal(ℂ/QuadField d)) {Ω₀ : ℂˣ} (h₀ : C.latticeModule = scaledIdeal d (Ω₀, 1)) {Ω : ℂ}
    {e : ℕ} (he : e ≠ 0) (hΩ : Ω * e ∈ (C.galConjugate σ).Λ)
    (h_le : ∀ v ∈ (C.galConjugate σ).Λ,
      ∃ a : 𝓞 (QuadField d), Ω * ((a : QuadField d) / e : QuadField d) = v) :
    ∃ β : 𝔸f (QuadField d), ∀ x : QuadField d,
      ∃ U ∈ nhds (β * algebraMap (QuadField d) (𝔸f (QuadField d)) x),
        ∀ x' : QuadField d, algebraMap (QuadField d) (𝔸f (QuadField d)) x' ∈ U →
          taylorVia σ (C.twistedTranslate 1 (x * Ω₀) C.θ) =
            taylorAtZero ((C.galConjugate σ).twistedTranslate 1 (x' * Ω) (C.galConjugate σ).θ) := by
  -- For finite `S ⊂ K` there is a period `Ω * b S` of the conjugate curve such that `σ` takes the
  -- translate by `x Ω₀` to that by `x Ω b S` for `x ∈ S`. The numbers `b S` lie in the compact set
  -- `e⁻¹ Ô` and cluster at some `β`. For `x ∈ K` and `x'` near `β x`, take `S ∋ x` with `b S * x`
  -- as near to `β x`.
  set D : CMLattice d := C.galConjugate σ
  let ι := algebraMap (QuadField d) (𝔸f (QuadField d))
  have h_period (S : Finset (QuadField d)) :
      ∃ b : QuadField d, ι b ∈ (fun z ↦ (e : QuadField d)⁻¹ • z) '' Ô (QuadField d) ∧
        Ω * b ∈ D.Λ ∧ ∀ x ∈ S, taylorVia σ (C.twistedTranslate 1 (x * Ω₀) C.θ) =
          taylorAtZero (D.twistedTranslate 1 (x * (Ω * b)) D.θ) := by
    obtain ⟨v, hv, h_translate⟩ := C.exists_taylorVia_twistedTranslate_theta D σ
      (C.galConjugate_a₁ σ) Ω₀ (by simp [h₀, mem_scaledIdeal, quadInt]) S
    obtain ⟨a, rfl⟩ := h_le v hv
    exact ⟨a / e, ⟨ι a, coe_mem_Ô a, by simp [ι, Algebra.smul_def, div_eq_inv_mul]⟩, hv,
      h_translate⟩
  choose b hb_compact hb_period hb using h_period
  obtain ⟨β, -, hβ⟩ : ∃ β ∈ (fun z ↦ (e : QuadField d)⁻¹ • z) '' Ô (QuadField d),
      MapClusterPt β .atTop (ι ∘ b) :=
    (isCompact_Ô.smul _).exists_mapClusterPt_of_frequently (.of_forall hb_compact)
  refine ⟨β, fun x ↦ ?_⟩
  -- Some `m ≠ 0` makes `m x` integral; take `U` so small that its points in `K` are congruent
  -- modulo `2 m e`.
  obtain ⟨m, hm_ne, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ IsIntegral ℤ ((m : QuadField d) * x) := by
    simpa [← algebraMap_mem_Ô] using exists_forall_mul_mem_Ô ![ι x]
  obtain ⟨U, hU, hU_int⟩ := exists_mem_nhds_isIntegral_sub_div (β * ι x) (c := 2 * m * e)
  refine ⟨U, hU, fun x' hx' ↦ ?_⟩
  have h_freq : ∃ᶠ S in .atTop, ι (b S) * ι x ∈ U :=
    hβ.frequently ((continuous_mul_const (ι x)).continuousAt.preimage_mem_nhds hU)
  obtain ⟨S, hS, _⟩ := h_freq.forall_exists_of_atTop {x}
  have h_point : ((b S * x : QuadField d) : ℂ) * Ω = x * (Ω * b S) := by
    simp [mul_comm, mul_left_comm]
  have h_mem : ((m * x : QuadField d) : ℂ) * (Ω * b S) ∈ D.Λ :=
    D.mul_mem_of_quadInt ⟨⟨m * x, hm⟩, rfl⟩ (hb_period S)
  have h_torsion : (m : ℂ) * ((b S * x : QuadField d) * Ω) ∈ D.Λ := by
    rw [h_point]
    simpa [mul_assoc] using h_mem
  rw [D.twistedTranslate_theta_eq_of_isIntegral he hm_ne hΩ h_torsion
    (hU_int x' (b S * x) hx' (by rwa [map_mul])), h_point]
  exact hb S x (hS (mem_singleton_self x))

/-- Data for complex multiplication of theta functions of a CM lattice `C` of `K = ℚ(√-d)`, under
an automorphism `σ` of `ℂ` over `K`. The number `Ω` scales the lattice of the conjugate curve
`C.galConjugate σ`, and the finite adele `β` of `K` describes the action of `σ` on the translates
of `θ` by the points `x Ω₀` with `x ∈ K`. -/
structure IsComplexMultiplicationData (C : CMLattice d) (σ : Gal(ℂ/QuadField d))
    (Ω₀ Ω : ℂˣ) (β : 𝔸f (QuadField d)) : Prop where
  /-- The lattice of the conjugate curve has the area `|Ω|² √d / 2`. -/
  area_eq : (C.galConjugate σ).area = ‖Ω.val‖ ^ 2 * √d / 2
  /-- A positive integral multiple of `Ω` is a period of the conjugate curve. -/
  exists_mul_mem_latticeModule : ∃ e : ℕ+, Ω.val * e ∈ (C.galConjugate σ).latticeModule
  /-- For `x' ∈ K` close enough to `β x` in the finite adeles, `σ` takes the Taylor series of the
  translate of `θ` by `x Ω₀` to that of the translate by `x' Ω` of the theta function of the
  conjugate curve. -/
  taylorVia_twistedTranslate_theta (x : QuadField d) :
    ∃ U ∈ nhds (β * algebraMap (QuadField d) (𝔸f (QuadField d)) x),
      ∀ x' : QuadField d, algebraMap (QuadField d) (𝔸f (QuadField d)) x' ∈ U →
        taylorVia σ (C.twistedTranslate 1 (x * Ω₀) C.θ) =
          taylorAtZero ((C.galConjugate σ).twistedTranslate 1 (x' * Ω) (C.galConjugate σ).θ)

/-- Complex multiplication for theta functions, for `d` a prime `≡ 7 (mod 8)` and `K = ℚ(√-d)`. Let
the lattice of `C` be `Ω₀ 𝓞_K` and let `σ` be an automorphism of `ℂ` over `K`. There are a number
`Ω` and a finite adele `β` of `K` such that `C.IsComplexMultiplicationData σ Ω₀ Ω β` holds. This
means that the lattice of the conjugate curve `C.galConjugate σ` has the area `|Ω|² √d / 2` and
contains a multiple `Ω e`; and that for each `x ∈ K` and each `x' ∈ K` close enough to `β x` in
the finite adeles, `σ` takes the Taylor series of the translate of `θ` by `x Ω₀` to that of the
translate by `x' Ω` of the theta function of the conjugate curve. A case of the main theorem of
complex multiplication (Shimura, Introduction to the arithmetic theory of automorphic functions,
1971, Theorem 5.4), without the reciprocity law.

This is a special case of [Milne, *Complex Multiplication*
(Chapter II, Theorem 9.17, p. 80)][milne2020]. -/
lemma complex_multiplication_theta (C : CMLattice d) (σ : Gal(ℂ/QuadField d)) {Ω₀ : ℂˣ}
    (h₀ : C.latticeModule = scaledIdeal d (Ω₀, 1)) :
    ∃ (Ω : ℂˣ) (β : 𝔸f (QuadField d)),
      C.IsComplexMultiplicationData σ Ω₀ Ω β := by
  -- The lattice of the conjugate curve `D` is `w 𝔠²`; with `n = N(𝔠)` take `Ω = w n` and `e = n`.
  let D : CMLattice d := C.galConjugate σ
  obtain ⟨w, ⟨𝔠, h𝔠⟩, hw : D.latticeModule =
      scaledIdeal d (w, FractionalIdeal.mk0 (QuadField d) ⟨𝔠, h𝔠⟩ ^ 2)⟩ :=
    D.exists_latticeModule_eq_scaledIdeal_sq
  have hn : 𝔠.absNorm ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨𝔠, h𝔠⟩
  let Ω : ℂˣ := w * Units.mk0 (𝔠.absNorm : ℂ) (mod_cast hn)
  have h_lattice (z : ℂ) :
      z ∈ D.Λ ↔ ∃ a ∈ 𝔠 ^ 2, Ω.val * ((a : QuadField d) / 𝔠.absNorm : QuadField d) = z := by
    have h_mem : z ∈ D.Λ ↔ ∃ a ∈ 𝔠 ^ 2, (w : ℂ) * (a : QuadField d) = z := by
      change z ∈ D.latticeModule ↔ _
      simp [hw, mem_scaledIdeal, ← coeIdeal_pow]
    simpa [Ω, mul_assoc, mul_div_cancel₀, hn] using h_mem
  have h_multiple : Ω.val * 𝔠.absNorm ∈ D.Λ :=
    (h_lattice _).2 ⟨_, Ideal.pow_mem_pow 𝔠.absNorm_mem 2, by simp [sq, hn]⟩
  have h_le (v : ℂ) (hv : v ∈ D.Λ) :
      ∃ a : 𝓞 (QuadField d), Ω.val * ((a : QuadField d) / 𝔠.absNorm : QuadField d) = v :=
    ((h_lattice v).1 hv).imp fun a ↦ And.right
  obtain ⟨β, hβ⟩ := C.exists_finAdele_taylorVia_twistedTranslate_theta σ h₀ hn h_multiple h_le
  -- The area of `w 𝔠²` is `|w|² N(𝔠)² √d / 2`.
  have h_area : D.area = ‖Ω.val‖ ^ 2 * √d / 2 := by
    simp [area_eq_of_eq_scaledIdeal hw, Ω, field, coeIdeal_absNorm]
  exact ⟨Ω, β,
    { area_eq := h_area
      exists_mul_mem_latticeModule := ⟨⟨𝔠.absNorm, Nat.pos_of_ne_zero hn⟩, h_multiple⟩
      taylorVia_twistedTranslate_theta := hβ }⟩

end CMLattice

/-- Let `f` be a family of pairs (number, ideal) over the class group such that each
`scaledIdeal d (f c)`, the module `u 𝔞` for `f c = (u, 𝔞)`, multiplies the lattice of `A c` into
that of `B c`, and the product of the ideals contains `1`. Then the product of the numbers is
`p`-adically integral, for the place `ιₚ : ℂ → ℂ_p`. -/
lemma CMLattice.norm_prod_le_one {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {f : ClassGroup (𝓞 (QuadField d)) →
      ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    {A B : ClassGroup (𝓞 (QuadField d)) → CMLattice d}
    (hf : ∀ c : ClassGroup (𝓞 (QuadField d)),
      scaledIdeal d (f c) * (A c).latticeModule ≤ (B c).latticeModule)
    (h_one : 1 ∈ (∏ c : ClassGroup (𝓞 (QuadField d)), f c).2.val) :
    ‖ιₚ (∏ c : ClassGroup (𝓞 (QuadField d)), f c).1‖ ≤ 1 := by
  -- the integral elements form an `𝓞_K`-algebra `O`; it contains each factor because a number
  -- that maps one CM lattice into another is integral (`norm_le_one_of_mapsTo_lattice`)
  let O : Subalgebra (𝓞 (QuadField d)) ℂ :=
    ⟨(valRingCp p).toSubsemiring.comap ιₚ, norm_ringOfIntegers_le (ιₚ.domRestrict (QuadField d))⟩
  have h_factor (c : ClassGroup (𝓞 (QuadField d))) : scaledIdeal d (f c) ≤ O.toSubmodule :=
    fun a ha ↦ norm_le_one_of_mapsTo_lattice (A c) (Submodule.mul_le.mp (hf c) a ha)
  have h_prod : scaledIdeal d (∏ c, f c) ≤ O.toSubmodule :=
    calc _ = ∏ c, scaledIdeal d (f c) := map_prod ..
      _ ≤ O.toSubmodule ^ classNumber (QuadField d) :=
          prod_le_pow_card univ _ _ fun c _ ↦ h_factor c
      _ = O.toSubmodule := O.isIdempotentElem_toSubmodule.pow_eq (classNumber_ne_zero _)
  exact h_prod (mem_scaledIdeal.mpr ⟨1, h_one, by simp⟩)

omit [PrimeSevenModEight d] in
/-- `u⁻¹ 𝔞⁻¹ M' ⊆ M` if and only if `M' ⊆ u 𝔞 M`, for `𝓞_K`-submodules `M`, `M'` of `ℂ` and a pair
`x = (u, 𝔞)`, with `scaledIdeal d x = u 𝔞`. -/
lemma QuadField.scaledIdeal_inv_mul_le_iff
    (x : ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ)
    {M M' : Submodule (𝓞 (QuadField d)) ℂ} :
    scaledIdeal d x⁻¹ * M' ≤ M ↔ M' ≤ scaledIdeal d x * M :=
  Units.inv_mul_le_iff ((scaledIdeal d).toHomUnits x)

/-- Let `f c = (u c, 𝔞 c)` be a family over the class group such that the module
`scaledIdeal d (f c) = u c 𝔞 c` times the lattice of `A c` is the lattice of `B c`, and the product
of the ideals `𝔞 c` is `1`. Then the product of the absolute values of the `u c` at the `p`-adic
place `ιₚ : ℂ → ℂ_p` is `1`. -/
lemma CMLattice.prod_norm_eq_one {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {f : ClassGroup (𝓞 (QuadField d)) →
      ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    {A B : ClassGroup (𝓞 (QuadField d)) → CMLattice d}
    (hf : ∀ c : ClassGroup (𝓞 (QuadField d)),
      (B c).latticeModule = scaledIdeal d (f c) * (A c).latticeModule)
    (h_prod : ∏ c : ClassGroup (𝓞 (QuadField d)), (f c).2 = 1) :
    ∏ c : ClassGroup (𝓞 (QuadField d)), ‖ιₚ (f c).1‖ = 1 := by
  -- both the product and its inverse are integral (`norm_prod_le_one`)
  have h_le : ∏ c, ‖ιₚ (f c).1‖ ≤ 1 := by
    simpa [fst_prod] using norm_prod_le_one (fun c ↦ (hf c).ge) (by simp [snd_prod, h_prod])
  have h_inv : (∏ c, ‖ιₚ (f c).1‖)⁻¹ ≤ 1 := by
    simpa [fst_prod] using
      norm_prod_le_one (fun c ↦ (scaledIdeal_inv_mul_le_iff (f c)).2 (hf c).le)
        (by simp [snd_prod, h_prod])
  exact h_le.antisymm ((inv_le_one₀ (prod_pos (by simp))).1 h_inv)

/-- Let `d` be a prime `≡ 7 (mod 8)`. An automorphism `σ` of `ℂ` over `K = ℚ(√-d)` respects
isogenies: if `scaledIdeal d x = u 𝔞`, for `x = (u, 𝔞)`, multiplies the lattice of `C` into that of
`D`, then `σ(u) 𝔞` multiplies the lattice of `C.galConjugate σ` into that of `D.galConjugate σ`.
Here `C.galConjugate σ` is a chosen CM lattice whose number `a₁` is `σ a₁`, where `a₁` is the chosen
square root of `12 ℘(t)` at the point `t` of order two, with the lattice scaled so that
`℘''(t) = 2`. -/
lemma CMLattice.scaledIdeal_map_mul_galConjugate_le (σ : Gal(ℂ/QuadField d)) {C D : CMLattice d}
    {x : ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    (h_le : scaledIdeal d x * C.latticeModule ≤ D.latticeModule) :
    scaledIdeal d (x.1.map σ, x.2) * (C.galConjugate σ).latticeModule ≤
      (D.galConjugate σ).latticeModule := by
  simp_rw [Submodule.mul_le, mem_scaledIdeal] at h_le ⊢
  rintro _ ⟨y, hy, rfl⟩ l hl
  obtain ⟨N, hN⟩ := exists_isIsogeny_of_mul_mem_lattice (h_le _ ⟨y, hy, rfl⟩)
  -- `using!` reads the membership in `latticeModule` as one in the lattice
  simpa [show σ (y : ℂ) = y from σ.commutes y] using!
    conj_isogeny_mul_mem_lattice σ (C.galConjugate_a₁ σ) (D.galConjugate_a₁ σ) hN hl

/-- If the lattice of `D` is `u 𝔞` times that of `C`, for `x = (u, 𝔞)`, then for `σ` an automorphism
of `ℂ` over `K` the lattice of `D.galConjugate σ` is `σ(u) 𝔞` times that of `C.galConjugate σ`. -/
lemma CMLattice.latticeModule_galConjugate_eq_mul (σ : Gal(ℂ/QuadField d)) {C D : CMLattice d}
    {x : ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    (h_lattice : D.latticeModule = scaledIdeal d x * C.latticeModule) :
    (D.galConjugate σ).latticeModule =
      scaledIdeal d (x.1.map σ, x.2) * (C.galConjugate σ).latticeModule := by
  refine le_antisymm ?_ (scaledIdeal_map_mul_galConjugate_le σ h_lattice.ge)
  have h_inv : scaledIdeal d (x.1.map σ, x.2)⁻¹ * (D.galConjugate σ).latticeModule ≤
      (C.galConjugate σ).latticeModule :=
    (scaledIdeal_map_mul_galConjugate_le σ ((scaledIdeal_inv_mul_le_iff x).2 h_lattice.le) :)
  exact (scaledIdeal_inv_mul_le_iff _).1 h_inv

/-- Kronecker's limit formula summed over CM lattices `E c`, where the lattice of `E c` is `u 𝔞` for
`v c = (u, 𝔞)` and the ideals represent each class once: the sum of the constant terms
`2 γ - log (area / (k π²)) - log |disc| / 6`, `k = 2/√d`, is the class number times
`γ + Re L'/L(1, χ) = 2 γ - chowlaSelbergConst d`, with `χ` the Legendre symbol modulo `d`.

Reference: [Selberg and Chowla, *On Epstein's zeta-function*
(§12, formula (1) and the comparison of constant terms, p. 109)][selberg-chowla1967]. The proof
uses [Siegel, *On Advanced Analytic Number Theory*
(Chapter I, §1, Theorem 1, p. 13)][siegel1961]; [Chamizo, *A simple evaluation of a theta value
and the Kronecker limit formula* (Proposition 3.1)][chamizo2021]. -/
lemma CMLattice.sum_kronecker_terms {E : ClassGroup (𝓞 (QuadField d)) → CMLattice d}
    {v : ClassGroup (𝓞 (QuadField d)) →
      ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    (hE : ∀ c : ClassGroup (𝓞 (QuadField d)), (E c).latticeModule = scaledIdeal d (v c))
    (hv : ∀ g : ClassGroup (𝓞 (QuadField d)),
      ∃! c : ClassGroup (𝓞 (QuadField d)), ClassGroup.mk (QuadField d) (v c).2 = g) :
    ∑ c : ClassGroup (𝓞 (QuadField d)),
        (2 * eulerMascheroniConstant - Real.log ((E c).area / (2 / √d) / π ^ 2) -
          Real.log ‖(E c).a₁ ^ 4 - 64‖ / 6) =
      classNumber (QuadField d) * (2 * eulerMascheroniConstant - chowlaSelbergConst d) := by
  classical
  have hd : 0 < d := NeZero.pos d
  -- Index the CM lattices by the ideal classes of the given representatives.
  let e : ClassGroup (𝓞 (QuadField d)) ≃ ClassGroup (𝓞 (QuadField d)) :=
    Equiv.ofBijective (fun c ↦ ClassGroup.mk (QuadField d) (v c).2)
      ((Function.bijective_iff_existsUnique _).2 hv)
  have hD : discr (QuadField d) = -((1 * d : ℕ) : ℤ) := by
    rw [discr_eq_oddPrimeDiscriminant,
      TauCeti.Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three Fact.out, one_mul]
  have hmean := congrArg Complex.re <| TauCeti.NumberField.chowlaSelberg_classMean_covolume
    (algebraMap (QuadField d) ℂ) (1 * d) hD (DirichletCharacter.legendreTwist (N := 1) 1 d)
    (fun _ hs ↦ dedekindZeta_eq_zeta_mul_legendreTwist hs) (fun g ↦ (E (e.symm g)).periodPair)
    fun g ↦ ⟨(v (e.symm g)).2, e.apply_symm_apply g, _, inv_ne_zero (v (e.symm g)).1.ne_zero, by
      ext z
      have hmem (w : ℂ) : w ∈ (E (e.symm g)).periodPair.lattice ↔
          w ∈ scaledIdeal d (v (e.symm g)) := SetLike.ext_iff.mp (hE (e.symm g)) w
      simp [Set.mem_image, hmem, mem_scaledIdeal]⟩
  rw [Fintype.sum_equiv e.symm _ (fun c ↦ Real.log ((E c).area / π) +
      Real.log ‖(E c).a₁ ^ 4 - 64‖ / 6) fun _ ↦ by
    rw [PeriodPair.covolume_lattice, PeriodPair.weierstrassCurve_Δ, disc_eq]; rfl] at hmean
  have hχ := DirichletCharacter.legendreTwist_ne_one (N := 1) 1 d
    (by grind [PrimeSevenModEight]) (by simp)
  have hlog (c) : Real.log ((E c).area / (2 / √d) / π ^ 2) =
      Real.log ((E c).area / π) - Real.log (2 * π / √d) := by
    rw [← Real.log_div (div_ne_zero (area_pos _).ne' pi_ne_zero) (by positivity)]
    congr 1; field_simp
  simp only [ofReal_re, sub_re, one_mul, hlog, sum_sub_distrib, sum_add_distrib, sum_const,
    Finset.card_univ, nsmul_eq_mul, classNumber, chowlaSelbergConst, entireL, ite_eq_right hχ,
    logDeriv_apply] at hmean ⊢
  rw [div_eq_iff (Nat.cast_ne_zero.2 Fintype.card_ne_zero)] at hmean
  linarith

/-- There are fractional ideals of `K`, one in each ideal class, whose product is `(1)`. -/
lemma QuadField.exists_mk_eq_and_prod_eq_one :
    ∃ 𝔠 : ClassGroup (𝓞 (QuadField d)) →
        (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ,
      (∀ 𝒞 : ClassGroup (𝓞 (QuadField d)), ClassGroup.mk (QuadField d) (𝔠 𝒞) = 𝒞) ∧
      ∏ 𝒞 : ClassGroup (𝓞 (QuadField d)), 𝔠 𝒞 = 1 := by
  -- Choose `𝔟 𝒞` in each class and put `𝔠 𝒞 = 𝔟 (𝒞²) / 𝔟 𝒞`; squaring permutes the classes.
  have h_rep : ∀ 𝒞 : ClassGroup (𝓞 (QuadField d)), ∃ 𝔟, ClassGroup.mk (QuadField d) 𝔟 = 𝒞 :=
    induction (QuadField d) fun 𝔟 ↦ ⟨𝔟, rfl⟩
  choose 𝔟 h𝔟 using h_rep
  refine ⟨fun 𝒞 ↦ 𝔟 (𝒞 ^ 2) / 𝔟 𝒞, fun 𝒞 ↦ by simp [h𝔟, sq], ?_⟩
  rw [prod_div_distrib, classGroup_sq_bijective.prod_comp 𝔟, div_self']

/-- The mean of `log (area · |disc|^(1/6))` over the lattices `E 𝒞` is `log (C.area * ‖v‖ ^ 2)`:
given `C.latticeModule = scaledIdeal d x`, fractional ideals `𝔠 𝒞` with `∏ 𝒞, 𝔠 𝒞 = 1`, lattices
`E 𝒞` with `(E 𝒞).latticeModule = scaledIdeal d ((μ 𝒞, 𝔠 𝒞) * x)`, and `v` satisfying
`v ^ (12 h) = ∏ 𝒞, (μ 𝒞)¹² ((E 𝒞).a₁ ^ 4 - 64)`, the sum of
`log (E 𝒞).area + log ‖(E 𝒞).a₁ ^ 4 - 64‖ / 6` over the class group equals
`h * (log C.area + 2 * log ‖v‖)`. -/
private lemma CMLattice.sum_log_area_add_log_disc_eq (C : CMLattice d)
    {x : ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    (hx : C.latticeModule = scaledIdeal d x)
    {𝔠 : ClassGroup (𝓞 (QuadField d)) →
      (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    (h_prod : ∏ 𝒞 : ClassGroup (𝓞 (QuadField d)), 𝔠 𝒞 = 1)
    {E : ClassGroup (𝓞 (QuadField d)) → CMLattice d}
    {μ : ClassGroup (𝓞 (QuadField d)) → ℂˣ}
    (hE : ∀ 𝒞 : ClassGroup (𝓞 (QuadField d)),
      (E 𝒞).latticeModule = scaledIdeal d ((μ 𝒞, 𝔠 𝒞) * x))
    {v : ℂ} (hv : v ^ (12 * classNumber (QuadField d)) =
      ∏ 𝒞 : ClassGroup (𝓞 (QuadField d)), (μ 𝒞 : ℂ) ^ 12 * ((E 𝒞).a₁ ^ 4 - 64)) :
    ∑ 𝒞, (Real.log (E 𝒞).area + Real.log ‖(E 𝒞).a₁ ^ 4 - 64‖ / 6) =
      classNumber (QuadField d) * (Real.log C.area + 2 * Real.log ‖v‖) := by
  have h_norm : ∏ 𝒞, (absNorm (𝔠 𝒞).val : ℝ) = 1 := by
    simp [← Rat.cast_prod, ← map_prod, ← Units.coe_prod, h_prod]
  have h_norm_ne (𝒞 : ClassGroup (𝓞 (QuadField d))) : (absNorm (𝔠 𝒞).val : ℝ) ≠ 0 :=
    prod_ne_zero_iff.1 (h_norm.trans_ne one_ne_zero) 𝒞 (mem_univ 𝒞)
  have h_log_norm : ∑ 𝒞, Real.log (absNorm (𝔠 𝒞).val : ℝ) = 0 := by
    rw [← Real.log_prod fun 𝒞 _ ↦ h_norm_ne 𝒞, h_norm, Real.log_one]
  have h_log_area (𝒞 : ClassGroup (𝓞 (QuadField d))) :
      Real.log (E 𝒞).area = 2 * Real.log ‖(μ 𝒞 : ℂ)‖ + Real.log (absNorm (𝔠 𝒞).val : ℝ) +
        Real.log C.area := by
    have h_area : (E 𝒞).area = ‖(μ 𝒞 : ℂ)‖ ^ 2 * absNorm (𝔠 𝒞).val * C.area := by
      simp [area_eq_of_eq_scaledIdeal (hE 𝒞), area_eq_of_eq_scaledIdeal hx, field]
    rw [h_area, Real.log_mul (mul_ne_zero (by simp) (h_norm_ne 𝒞)) (area_pos _).ne',
      Real.log_mul (by simp) (h_norm_ne 𝒞), Real.log_pow, Nat.cast_ofNat]
  have h_log_v : 12 * (classNumber (QuadField d) : ℝ) * Real.log ‖v‖ =
      ∑ 𝒞, (12 * Real.log ‖(μ 𝒞 : ℂ)‖ + Real.log ‖(E 𝒞).a₁ ^ 4 - 64‖) := by
    have h_disc (𝒞 : ClassGroup (𝓞 (QuadField d))) : ‖(E 𝒞).a₁ ^ 4 - 64‖ ≠ 0 :=
      norm_ne_zero_iff.2 (by simpa [← disc_eq] using weierstrass_disc_ne_zero _)
    have h_root : ‖v‖ ^ (12 * classNumber (QuadField d)) =
        ∏ 𝒞, ‖(μ 𝒞 : ℂ)‖ ^ 12 * ‖(E 𝒞).a₁ ^ 4 - 64‖ := by
      rw [← norm_pow, hv]
      simp
    have h_log_root := congrArg Real.log h_root
    rw [Real.log_prod fun 𝒞 _ ↦ mul_ne_zero (by simp) (h_disc 𝒞)] at h_log_root
    simpa [Real.log_pow, Real.log_mul, h_disc, mul_assoc] using h_log_root
  simp only [h_log_area, sum_add_distrib, ← mul_sum, ← sum_div, sum_const, nsmul_eq_mul,
    Finset.card_univ, classNumber, h_log_norm] at h_log_v ⊢
  linear_combination -h_log_v / 6

/-- Given a CM lattice `C` for `K = ℚ(√-d)` with `C.latticeModule = scaledIdeal d x`, fractional
ideals `𝔠 𝒞` representing every ideal class with `∏ 𝒞, 𝔠 𝒞 = 1`, CM lattices `E 𝒞` with
`(E 𝒞).latticeModule = scaledIdeal d ((μ 𝒞, 𝔠 𝒞) * x)`, and a complex number `v` with
`v ^ (12 h) = ∏ 𝒞, (μ 𝒞)¹² ((E 𝒞).a₁ ^ 4 - 64)`, the scaled area `C.area * ‖v‖ ^ 2` equals
`π * rexp (chowlaSelbergConst d) * (2 * π / √d)`. -/
private lemma CMLattice.area_mul_norm_sq_eq_of_pow_eq (C : CMLattice d)
    {x : ℂˣ × (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    (hx : C.latticeModule = scaledIdeal d x)
    {𝔠 : ClassGroup (𝓞 (QuadField d)) →
      (FractionalIdeal (nonZeroDivisors (𝓞 (QuadField d))) (QuadField d))ˣ}
    (h_class : ∀ 𝒞 : ClassGroup (𝓞 (QuadField d)), ClassGroup.mk (QuadField d) (𝔠 𝒞) = 𝒞)
    (h_prod : ∏ 𝒞 : ClassGroup (𝓞 (QuadField d)), 𝔠 𝒞 = 1)
    {E : ClassGroup (𝓞 (QuadField d)) → CMLattice d}
    {μ : ClassGroup (𝓞 (QuadField d)) → ℂˣ}
    (hE : ∀ 𝒞 : ClassGroup (𝓞 (QuadField d)),
      (E 𝒞).latticeModule = scaledIdeal d ((μ 𝒞, 𝔠 𝒞) * x))
    {v : ℂ} (hv : v ^ (12 * classNumber (QuadField d)) =
      ∏ 𝒞 : ClassGroup (𝓞 (QuadField d)), (μ 𝒞 : ℂ) ^ 12 * ((E 𝒞).a₁ ^ 4 - 64)) :
    C.area * ‖v‖ ^ 2 = π * rexp (chowlaSelbergConst d) * (2 * π / √d) := by
  have h_kronecker : ∑ 𝒞, (2 * eulerMascheroniConstant -
      Real.log ((E 𝒞).area / (2 / √d) / π ^ 2) - Real.log ‖(E 𝒞).a₁ ^ 4 - 64‖ / 6) =
        classNumber (QuadField d) * (2 * eulerMascheroniConstant - chowlaSelbergConst d) :=
    sum_kronecker_terms hE (by simp [h_class, ← eq_mul_inv_iff_mul_eq])
  -- the mean of `log (area · |disc|^(1/6))` over the `E 𝒞` is `log (area C * ‖v‖ ^ 2)`
  have h_mean := C.sum_log_area_add_log_disc_eq hx h_prod hE hv
  have hd_pos : 0 < d := NeZero.pos d
  have h_log : Real.log C.area + 2 * Real.log ‖v‖ =
      chowlaSelbergConst d + Real.log (2 / √d) + 2 * Real.log π := by
    have h_term (𝒞 : ClassGroup (𝓞 (QuadField d))) : Real.log ((E 𝒞).area / (2 / √d) / π ^ 2) =
        Real.log (E 𝒞).area - Real.log (2 / √d) - 2 * Real.log π := by
      simp [log_div, (area_pos _).ne', hd_pos.ne', pi_ne_zero]
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (classNumber_ne_zero (QuadField d))) ?_
    rw [← h_mean]
    simp only [h_term, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
      Finset.card_univ, classNumber] at h_kronecker ⊢
    linear_combination -h_kronecker
  have hv_pos : 0 < ‖v‖ := by
    refine norm_pos_iff.2 ?_
    rintro rfl
    simpa [classNumber_ne_zero, prod_eq_zero_iff, ← disc_eq, ↓weierstrass_disc_ne_zero] using
      hv.symm
  rw [← Real.exp_log (area_pos _), ← Real.exp_log (pow_pos hv_pos 2), ← Real.exp_add,
    Real.log_pow, Nat.cast_ofNat, h_log]
  simp [field, Real.exp_add, two_mul, Real.exp_log, hd_pos, pi_pos, one_add_one_eq_two]

/-- The formula of Chowla and Selberg, with a unit: for a CM lattice `C` for `K = ℚ(√-d)` there is
a number `u`, a unit at every `p`-adic place `ιₚ : ℂ → ℂ_p`, such that for the automorphisms `σ` of
`ℂ` over `K` the lattices `σ(u) Λ^σ`, `Λ^σ` the lattice of `C.galConjugate σ`, all have the area
`π exp (γ - Re L'/L(1, χ_K)) 2π / √d`, where the exponent is `chowlaSelbergConst d`.

The proof follows [Selberg and Chowla, *On Epstein's zeta-function*
(§12, formula before (2), p. 110)][selberg-chowla1967]; [Gross, *On the periods of abelian
varieties* (§3, The Chowla-Selberg formula, p. 4)][gross2020]. -/
lemma CMLattice.chowla_selberg (C : CMLattice d) :
    ∃ u : ℂ,
      -- `u` has norm one at every `p`-adic place
      (∀ (p : ℕ) [Fact p.Prime] [PadicPlace p], ‖ιₚ u‖ = 1) ∧
      -- the area of every conjugate lattice
      ∀ σ : Gal(ℂ/QuadField d),
        (C.galConjugate σ).area * ‖σ u‖ ^ 2 = π * rexp (chowlaSelbergConst d) * (2 * π / √d) := by
  -- Take ideals `𝔠 𝒞`, one in each class, with product `(1)`, CM lattices `D 𝒞 = μ 𝒞 • 𝔠 𝒞 • Λ`,
  -- and a `12 h`-th root `u` of `∏ (μ 𝒞)¹² disc (D 𝒞)`, `h` the class number. Kronecker's limit
  -- formula, summed over the conjugates of the `D 𝒞`, gives the area.
  obtain ⟨𝔠, h_class : ∀ 𝒞, ClassGroup.mk (QuadField d) (𝔠 𝒞) = 𝒞, h_prod : ∏ 𝒞, 𝔠 𝒞 = 1⟩ :=
    exists_mk_eq_and_prod_eq_one (d := d)
  choose D μ hD using fun 𝒞 ↦ C.exists_latticeModule_eq_scaledIdeal_mul (𝔠 𝒞)
  have h_pos : 0 < 12 * classNumber (QuadField d) := by simp [classNumber_pos]
  obtain ⟨u, hu⟩ := exists_pow_nat_eq (∏ 𝒞, μ 𝒞 ^ 12 * ((D 𝒞).a₁ ^ 4 - 64) : ℂ) h_pos
  refine ⟨u, fun p _ _ ↦ ?_, fun σ ↦ ?_⟩
  · -- `∏ μ 𝒞` is a unit, and so are the discriminants (`norm_disc_eq_one`)
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one h_pos.ne', ← norm_pow, ← map_pow, hu]
    simp [prod_mul_distrib, prod_pow, map_ofNat, norm_disc_eq_one,
      prod_norm_eq_one (A := fun _ ↦ C) hD h_prod]
  -- the conjugates `E 𝒞` of the `D 𝒞` lie one in each class
  let E (𝒞 : ClassGroup (𝓞 (QuadField d))) : CMLattice d := (D 𝒞).galConjugate σ
  obtain ⟨x, hx⟩ := (C.galConjugate σ).exists_latticeModule_eq_scaledIdeal
  have hE (𝒞 : ClassGroup (𝓞 (QuadField d))) :
      (E 𝒞).latticeModule = scaledIdeal d (((μ 𝒞).map σ, 𝔠 𝒞) * x) := by
    rw [latticeModule_galConjugate_eq_mul σ (hD 𝒞), hx, map_mul]
  have hv : σ u ^ (12 * classNumber (QuadField d)) =
      ∏ 𝒞, (((μ 𝒞).map σ : ℂˣ) : ℂ) ^ 12 * ((E 𝒞).a₁ ^ 4 - 64) := by
    rw [← map_pow, hu]
    simp [E, galConjugate_a₁, map_ofNat]
  exact (C.galConjugate σ).area_mul_norm_sq_eq_of_pow_eq hx h_class h_prod hE hv

end New
