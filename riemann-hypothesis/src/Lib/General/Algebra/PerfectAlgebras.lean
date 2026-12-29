module

import TauCeti.AlgebraicGeometry.Frobenius.Perfect
import TauCeti.RingTheory.Perfect.Colimit
import TauCeti.RingTheory.Perfect.MonoidAlgebra
import TauCeti.RingTheory.Perfect.TensorProduct
import Mathlib.CategoryTheory.Limits.Shapes.Connected
import Mathlib.RingTheory.PiTensorProduct
public import Lib.PadicComparison.Descent.TestCategory
public import Lib.PadicComparison.Descent.TestCovers -- shake: keep (needed public by an exposed definition)

/-!
# Perfect algebras, étale algebras over perfect rings, and constant Laurent polynomials

Fix a prime p (the class `ThePrime p`). An algebra is perfect when x ↦ x^p is bijective; for hp :
p = 0, `frobPow hp 1` is this map x ↦ x^p as a ring endomorphism, and O♭ denotes the tilt of the
ring of integers of ℂ_p. The file constructs perfections of quotients and of the affine charts of
`f V = g U` in the projective line with coordinates `[U : V]`. It shows that étale algebras lift
along surjections and are perfect over a perfect base in which p = 0. It also proves that a Laurent
polynomial that is a polynomial both in T and in T⁻¹ is constant.

## Main definitions and results

* `New.Variety.perfectRing_monoidAlgebra`: O♭[G] is perfect when G is a module over the non-negative
  rationals.
* `New.Variety.PerfectAlg.isClosedUnderColimitsOfShape_widePushoutShape`,
  `New.Variety.perfectRing_tensor`: if p = 0 in S, perfect S-algebras are closed under wide
  pushouts, so, for perfect S, under tensor products.
* `New.Variety.exists_perfection_quotient`: the perfection of B/t, for p = 0 in the base.
* `New.Variety.exists_perfect_blowup_charts`: for f, g in a perfect algebra B over a perfect ring
  with p = 0, perfected charts B₁ (where g ∣ f) and B₂ (where f ∣ g) form an exact sequence
  B → B₁ × B₂ → B₀ → 0; the proof splits Laurent polynomials by
  `New.Variety.surjective_toLaurent_add_invert`.
* `New.Variety.perfectRing_of_etale`: an étale algebra over a perfect ring in which p = 0 is
  perfect.

Notions from other files:
* `New.Variety.PadicTest.tilt`: The functor from p-adic tests to commutative O^♭-algebras sending a
  test S to its tilt S^♭.

## Relation to the literature

Known; see `Lib.PadicComparison.Descent.AlmostDescent` for sources.
-/

@[expose] public section

noncomputable section

/-! ## Constant Laurent polynomials -/
section LaurentConstant

open Polynomial LaurentPolynomial

/-- `H⁰(ℙ¹, 𝒪) = k`: if `P(T) = Q(T⁻¹)` as Laurent polynomials over the commutative semiring `k`,
then `P` and `Q` are the same constant. -/
lemma New.Variety.eq_C_of_toLaurent_eq {k : Type} [CommSemiring k] (P Q : k[X])
    (hPQ : P.toLaurent = invert Q.toLaurent) :
    ∃ c : k, P = Polynomial.C c ∧ Q = Polynomial.C c := by
  -- `trunc` cuts off the negative powers of `T`: it returns `P` on the left side, and of the right
  -- side, with `Q` written as a sum of monomials, only the constant term of `Q` remains.
  have hP : P = .C (Q.coeff 0) := by
    rw [Q.as_sum_range] at hPQ
    simpa using congrArg trunc hPQ
  -- So `Q(T⁻¹) = P(T)` is that constant, and `Q ↦ Q(T⁻¹)` is injective.
  have hQ : Q = .C (Q.coeff 0) := by
    rw [← toLaurent_inj, ← invert.injective.eq_iff, ← hPQ, hP]
    simp
  exact ⟨Q.coeff 0, hP, hQ⟩

end LaurentConstant

namespace New.Variety

variable {p : ℕ}
/-!
## Perfect algebras, tensor products and divisibility

The category `New.Variety.PerfectAlg p S` of perfect S-algebras, mostly for a ring S with p = 0. The
tilt of a p-adic test (`New.Variety.PadicTest`) is a perfect O♭-algebra.
-/

section PerfectAlgebras

open CategoryTheory Limits TauCeti TensorProduct AlgHom Polynomial Fact Ideal Quotient Period
  Function NeZero Algebra.TensorProduct ObjectProperty CharP

/-! ### Perfect algebras and Frobenius -/

/-- The full subcategory of commutative S-algebras on which x ↦ x^p is bijective. -/
abbrev PerfectAlg (p : ℕ) (S : Type) [CommRing S] : Type 1 :=
  FullSubcategory fun A : CommAlg S ↦ PerfectRing A p

variable {S : Type} [CommRing S] [ThePrime p]

/-- The underlying ring of a perfect S-algebra is perfect. -/
instance (b : PerfectAlg p S) : PerfectRing b.obj p := b.property

/-- The maximal ideal 𝔪 of the local ring O^♭. -/
abbrev MaxIdealFlat : Type := ↥(IsLocalRing.maximalIdeal OFlat)

/-- The functor from p-adic tests to perfect O^♭-algebras sending S to its tilt S^♭. -/
def PadicTest.perfectTilt : PadicTest ⥤ PerfectAlg p OFlat :=
  ObjectProperty.lift _ tilt fun c ↦ c.isPerfectTorsionFree_tilt.1

/-- The prime p is zero in every O^♭-algebra, as O^♭ has characteristic p. -/
lemma natCast_eq_zero_of_algebra_oFlat [Algebra OFlat S] : (p : S) = 0 := by
  simp [← map_natCast (algebraMap OFlat S), cast_eq_zero]

/-- The ring endomorphism `frobPow hp 1` is the map `x ↦ x ^ p`. -/
lemma coe_frobPow_one (hp : (p : S) = 0) : ⇑(frobPow hp 1) = fun x : S ↦ x ^ p := by ext; simp

/-- If `S` is perfect and `p = 0` in `S`, then `frobPow hp 1` is bijective. -/
lemma bijective_frobPow_one (hp : (p : S) = 0) [PerfectRing S p] : Bijective (frobPow hp 1) := by
  simpa only [coe_frobPow_one] using PerfectRing.bijective_frobenius

/-- If `p = 0` in `S` and `frobPow hp 1` is bijective, then `S` is a perfect ring. -/
lemma perfectRing_of_bijective_frobPow (hp : (p : S) = 0) (h_bij : Bijective (frobPow hp 1)) :
    PerfectRing S p := ⟨by rwa [coe_frobPow_one] at h_bij⟩

open AddMonoidAlgebra in
/-- For a commutative additive monoid G that is a module over the non-negative rationals, the
monoid algebra O♭[G] is perfect: x ↦ x^p is bijective on it. Here p is the fixed prime and
O♭ = `OFlat` is the tilt of the ring of integers of ℂ_p, a perfect ring of characteristic p. -/
lemma perfectRing_monoidAlgebra (G : Type) [AddCommMonoid G] [Module ℚ≥0 G] :
    PerfectRing OFlat[G] p :=
  TauCeti.AddMonoidAlgebra.perfectRing_of_isUnit_natCast ℚ≥0 p (NeZero.ne (p : ℚ≥0)).isUnit

/-- A perfect ring `S` is reduced, since `x ↦ x ^ p` is injective on it. -/
lemma isReduced_of_perfectRing (h_perf : PerfectRing S p) : IsReduced S := by
  refine (isReduced_iff_pow_one_lt p out).2 fun x hx ↦ ?_
  exact h_perf.bijective_frobenius.injective (by simpa [ne] using hx)

open LaurentPolynomial hiding C

/-- Every Laurent polynomial over S is a polynomial in T plus a polynomial in T⁻¹ without
constant term: the map (P, Q) ↦ P(T) + T⁻¹ Q(T⁻¹) from S[X] × S[X] to S[T, T⁻¹] is surjective,
that is, H¹(ℙ¹, 𝒪) = 0. -/
lemma surjective_toLaurent_add_invert :
    Surjective fun ((P, Q) : S[X] × S[X]) ↦ P.toLaurent + invert (X * Q).toLaurent := by
  intro f
  induction f using LaurentPolynomial.induction_on' with
  | add u v hu hv =>
    obtain ⟨⟨P₁, Q₁⟩, rfl⟩ := hu
    obtain ⟨⟨P₂, Q₂⟩, rfl⟩ := hv
    exact ⟨(P₁ + P₂, Q₁ + Q₂), by simp [mul_add, add_add_add_comm]⟩
  | C_mul_T n a =>
    -- it remains to treat the monomials `a Tⁿ` and `a T⁻⁽ⁿ⁺¹⁾`
    obtain n | n := n
    · exact ⟨(monomial n a, 0), by simp⟩
    · exact ⟨(0, monomial n a), by simp [Int.negSucc_eq]⟩

/-! ### Algebras over a ring with p = 0: colimits and perfection -/

section CharPBase

variable (hp : (p : S) = 0)
include hp

omit [ThePrime p] in
/-- If `p = 0` in `S`, then `p = 0` in every `S`-algebra `B`. -/
lemma natCast_eq_zero_of_algebra (B : Type) [Semiring B] [Algebra S B] :
    (p : B) = 0 := by
  rw [← map_natCast (algebraMap S B), hp, map_zero]

/-- If p = 0 in S, a wide pushout (indexed by any type J) of perfect S-algebras is perfect. -/
lemma PerfectAlg.isClosedUnderColimitsOfShape_widePushoutShape (J : Type*) :
    IsClosedUnderColimitsOfShape (fun A : CommAlg S ↦ PerfectRing A p) (WidePushoutShape J) := by
  -- Frobenius is a natural endomorphism `τ` of the forgetful functor to rings, invertible on the
  -- diagram. The functor preserves connected colimits, so `τ` is invertible at the colimit too.
  refine ⟨fun A ⟨c⟩ ↦ ?_⟩
  have hp_alg (B : CommAlg S) : (p : B) = 0 := natCast_eq_zero_of_algebra hp B
  let F : CommAlg S ⥤ CommRingCat := (commAlgCatEquivUnder (.of S)).functor ⋙ Under.forget _
  let τ : F ⟶ F :=
    { app B := CommRingCat.ofHom (frobPow (hp_alg B) 1)
      naturality := by aesop_cat (add simp [F, commAlgCatEquivUnder]) }
  have (j : WidePushoutShape J) : PerfectRing (c.diag.obj j) p := c.prop_diag_obj j
  have : IsIso (c.diag.whiskerLeft τ) :=
    (isoOfAppBijective _ fun j ↦ bijective_frobPow_one (hp_alg (c.diag.obj j))).isIso_hom
  have : IsIso (τ.app A) := isIso_app_coconePt_of_preservesColimit _ τ _ c.isColimit
  exact perfectRing_of_bijective_frobPow (hp_alg A) (ConcreteCategory.bijective_of_isIso (τ.app A))

/-- For a prime `p` with `p = 0` in the commutative ring `S` and any `S`-algebra `Q`, there is a
perfection of `Q`: a perfect `S`-algebra `c` with an `S`-algebra map `ι : Q →ₐ[S] c.obj` such
that (a) every `S`-algebra map from `Q` to a perfect `S`-algebra factors through `ι`;
(b) `ι q₁ = ι q₂` implies `q₁ ^ p ^ n = q₂ ^ p ^ n` for some `n`; and (c) every `y` in `c` has
some power `y ^ p ^ n` in the image of `ι`. -/
private lemma exists_perfection (Q : Type) [CommRing Q] [Algebra S Q] :
    ∃ (c : PerfectAlg p S) (ι : Q →ₐ[S] c.obj),
      (∀ {d : PerfectAlg p S} (φ : Q →ₐ[S] d.obj),
        ∃ ψ : c.obj →ₐ[S] d.obj, ψ.comp ι = φ) ∧
      (∀ q₁ q₂ : Q, ι q₁ = ι q₂ → ∃ n : ℕ, q₁ ^ p ^ n = q₂ ^ p ^ n) ∧
      ∀ y : c.obj, ∃ (n : ℕ) (q : Q), ι q = y ^ p ^ n := by
  have hQ : (p : Q) = 0 := natCast_eq_zero_of_algebra hp Q
  algebraize [(ColimitPerfection.of Q p hQ).comp (algebraMap S Q)]
  let ι : Q →ₐ[S] ColimitPerfection Q p hQ := { toRingHom := ColimitPerfection.of Q p hQ
                                                commutes' := fun _ ↦ rfl }
  refine ⟨⟨.of S (ColimitPerfection Q p hQ), inferInstance⟩, ι, ?_, ?_, fun y ↦ ?_⟩
  · -- (a) Every map from `Q` to a perfect ring lifts along `ColimitPerfection.of`.
    intro d φ
    refine ⟨{ toRingHom := ColimitPerfection.lift hQ φ.toRingHom, commutes' := fun s ↦ ?_ },
      AlgHom.ext fun q ↦ ColimitPerfection.lift_of _ q⟩
    exact (ColimitPerfection.lift_of _ (algebraMap S Q s)).trans (φ.commutes s)
  · -- (b) Two elements of `Q` have the same image iff an iterate of Frobenius identifies them.
    intro q₁ q₂ (hq : ColimitPerfection.of Q p hQ q₁ = ColimitPerfection.of Q p hQ q₂)
    rw [← ColimitPerfection.mk_zero_eq_of] at hq
    exact ColimitPerfection.mk_eq_mk_iff.1 hq
  · -- (c) Every element of the colimit perfection has a `p ^ n`-th power in the image of `Q`.
    obtain ⟨n, q, rfl⟩ := ColimitPerfection.exists_eq_mk y
    exact ⟨n, q, (ColimitPerfection.mk_pow_pow n _).symm⟩

/-- For a prime `p` (fixed by the class `ThePrime p`) with `p = 0` in the commutative ring `S`, an
`S`-algebra `B` and an element `t ∈ B`, there is a perfection of `B/t`: a perfect `S`-algebra `c`
(one on which x ↦ x^p is bijective) with an `S`-algebra map `e : B → c` such that (a) every
`S`-algebra map `φ` from `B` to a perfect `S`-algebra with `φ t = 0` factors as `ψ ∘ e`; (b)
`e r = e s` implies `t ∣ r^{p^n} − s^{p^n}` for some `n`; (c) `e t = 0`; (d) every `y` in `c` has
some power `y^{p^n}` in the image of `e`. -/
lemma exists_perfection_quotient (B : Type) [CommRing B] [Algebra S B] (t : B) :
    ∃ (c : PerfectAlg p S) (e : B →ₐ[S] c.obj),
      (∀ {d : PerfectAlg p S} (φ : B →ₐ[S] d.obj), φ t = 0 →
        ∃ ψ : c.obj →ₐ[S] d.obj, ψ.comp e = φ) ∧
      (∀ r s : B, e r = e s → ∃ n : ℕ, t ∣ r ^ p ^ n - s ^ p ^ n) ∧
      e t = 0 ∧
      ∀ y : c.obj, ∃ (n : ℕ) (r : B), e r = y ^ p ^ n := by
  let Q : Type := B ⧸ span ({t} : Set B)
  let π : B →ₐ[S] Q := Ideal.Quotient.mkₐ S (span {t})
  have h_ker (r : B) : π r = 0 ↔ t ∣ r := Ideal.Quotient.eq_zero_iff_dvd t r
  obtain ⟨c, ι, h_lift, h_eq, h_pow⟩ := exists_perfection hp Q
  refine ⟨c, ι.comp π, fun φ hφ ↦ ?_, fun r s hrs ↦ ?_, ?_, fun y ↦ ?_⟩
  · -- (a) A map killing `t` descends to `Q` and then lifts along `ι`.
    let φ' : Q →ₐ[S] _ := liftₐ (span {t}) φ fun a ha ↦ by
      obtain ⟨b, rfl⟩ := mem_span_singleton.1 ha
      simp [hφ]
    obtain ⟨ψ, hψ⟩ := h_lift φ'
    exact ⟨ψ, by rw [← AlgHom.comp_assoc, hψ]; exact AlgHom.ext fun _ ↦ rfl⟩
  · -- (b) Apply `h_eq` in `Q = B / (t)`.
    obtain ⟨n, hn⟩ := h_eq (π r) (π s) hrs
    exact ⟨n, (h_ker _).1 (by simp [hn])⟩
  · simp [(h_ker t).2 dvd_rfl]
  · obtain ⟨n, q, hq⟩ := h_pow y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨n, r, hq⟩

/-- If p = 0 in the reduced ring S and every element is a p-th power, then S is perfect. -/
lemma perfectRing_of_pow_surjective [IsReduced S]
    (h_surj : Surjective fun x : S ↦ x ^ p) : PerfectRing S p := by
  -- Frobenius is a ring homomorphism, and its kernel consists of nilpotent elements.
  have h_inj : Injective (frobPow hp 1) := (injective_iff_map_eq_zero _).2 (by simp [ne])
  exact ⟨by rwa [coe_frobPow_one] at h_inj, h_surj⟩

/-! ### Tensor products and divisibility -/

/-- If `p = 0` in the perfect ring `S`, the tensor product of two perfect `S`-algebras is
perfect. -/
lemma perfectRing_tensor [PerfectRing S p] (B D : PerfectAlg p S) :
    PerfectRing (B.obj ⊗[S] D.obj) p := by
  rcases subsingleton_or_nontrivial (B.obj ⊗[S] D.obj) with _ | _
  · exact ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun x ↦ ⟨x, Subsingleton.elim _ _⟩⟩⟩
  have : Nontrivial S := (algebraMap S (B.obj ⊗[S] D.obj)).domain_nontrivial
  have : Nontrivial B.obj :=
    (includeLeft : B.obj →ₐ[S] B.obj ⊗[S] D.obj).toRingHom.domain_nontrivial
  have : Nontrivial D.obj :=
    (includeRight : D.obj →ₐ[S] B.obj ⊗[S] D.obj).toRingHom.domain_nontrivial
  have : CharP S p := (charP_iff_prime_eq_zero Fact.out).2 hp
  have : CharP B.obj p := (charP_iff_prime_eq_zero Fact.out).2 (natCast_eq_zero_of_algebra hp _)
  have : CharP D.obj p := (charP_iff_prime_eq_zero Fact.out).2 (natCast_eq_zero_of_algebra hp _)
  exact Algebra.TensorProduct.perfectRing p

omit [ThePrime p] hp in
/-- If `η ∘ φ ∘ includeLeft = ψ ∘ i` for `S`-algebra homomorphisms `i : B →ₐ[S] A`,
`φ : B ⊗[S] D →ₐ[S] L`, `η : L →ₐ[S] K`, and `ψ : A →ₐ[S] K`, then `η ∘ φ` factors through
`i.toLinearMap.rTensor D` via `productMap ψ (η.comp (φ.comp includeRight))`. -/
private lemma comp_eq_productMap_rTensor {B A D L K : Type*} [CommRing B] [Algebra S B]
    [CommRing A] [Algebra S A] [CommRing D] [Algebra S D] [CommRing L] [Algebra S L]
    [CommRing K] [Algebra S K] {i : B →ₐ[S] A} {φ : B ⊗[S] D →ₐ[S] L} {η : L →ₐ[S] K}
    {ψ : A →ₐ[S] K} (hψ : ψ.comp i = η.comp (φ.comp includeLeft)) (u : B ⊗[S] D) :
    η (φ u) = productMap ψ (η.comp (φ.comp includeRight)) (i.toLinearMap.rTensor D u) := by
  induction u with
  | tmul b d =>
    have hb : ψ (i b) = η (φ (b ⊗ₜ 1)) := AlgHom.congr_fun hψ b
    simp [hb, ← map_mul]
  | add u v hu hv => simp [hu, hv]

/-- Let S be perfect with p = 0 and i a map from a perfect S-algebra B to an S-algebra A. Suppose
that for every field k and every map a : B → k some injective map η from k to a perfect S-algebra
makes η ∘ a factor through i. Then i is injective after tensoring with any perfect S-algebra. -/
lemma injective_rTensor_of_field_maps_factor [PerfectRing S p]
    (B : PerfectAlg p S) {A : Type} [CommRing A] [Algebra S A] (i : B.obj →ₐ[S] A)
    (h_factor : ∀ (k : Type) [Field k] [Algebra S k] (a : B.obj →ₐ[S] k),
      ∃ (K : PerfectAlg p S) (η : k →ₐ[S] K.obj) (ψ : A →ₐ[S] K.obj),
        Injective η ∧ ψ.comp i = η.comp a)
    (D : PerfectAlg p S) : Injective (i.toLinearMap.rTensor D.obj) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  -- `B ⊗ D` is perfect, so reduced; it suffices that `x` lies in every prime `J`.
  have : IsReduced (B.obj ⊗[S] D.obj) := isReduced_of_perfectRing (perfectRing_tensor hp B D)
  refine IsNilpotent.eq_zero (nilpotent_iff_mem_prime.2 fun J _ ↦ ?_)
  let φ := IsScalarTower.toAlgHom S (B.obj ⊗[S] D.obj) J.ResidueField
  obtain ⟨K, η, ψ, h_inj, hψ⟩ := h_factor _ (φ.comp includeLeft)
  -- `η ∘ φ` factors through `A ⊗ D`, so it kills `x`.
  have factor (u : B.obj ⊗[S] D.obj) : η (φ u) =
      productMap ψ (η.comp (φ.comp includeRight)) (i.toLinearMap.rTensor D.obj u) :=
    comp_eq_productMap_rTensor hψ u
  simpa [φ] using show φ x = 0 from h_inj (by simp [factor, hx])

end CharPBase

/-- The relation f = g T in terms of T⁻¹: (g - f T⁻¹) = -(f - g T) T⁻¹. -/
lemma invert_toLaurent_C_sub_C_mul_X {R : Type*} [CommRing R] (f g : R) :
    invert (C g - C f * X).toLaurent = -(C f - C g * X).toLaurent * T (-1) := by
  have h_inv : (T 1 * T (-1) : R[T;T⁻¹]) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  simp only [map_sub, map_mul, toLaurent_C, toLaurent_X, invert_C, invert_T]
  linear_combination -LaurentPolynomial.C g * h_inv

/-- If P(T) - Q(T⁻¹) = (f - g T)(U(T) + T⁻¹ V(T⁻¹)), then P - (f - g X) U and Q - (g - f X) V are
the same constant. -/
lemma exists_C_of_toLaurent_sub_invert_eq {R : Type} [CommRing R] (f g : R) (P Q U V : R[X])
    (h_eq : P.toLaurent - invert Q.toLaurent =
      (C f - C g * X).toLaurent * (U.toLaurent + invert V.toLaurent * T (-1))) :
    ∃ c : R, P - (C f - C g * X) * U = C c ∧ Q - (C g - C f * X) * V = C c := by
  refine eq_C_of_toLaurent_eq _ _ ?_
  calc (P - (C f - C g * X) * U).toLaurent
      = P.toLaurent - (C f - C g * X).toLaurent * U.toLaurent := by rw [map_sub, map_mul]
    _ = invert Q.toLaurent - invert (C g - C f * X).toLaurent * invert V.toLaurent := by
        rw [invert_toLaurent_C_sub_C_mul_X]
        linear_combination h_eq
    _ = invert (Q - (C g - C f * X) * V).toLaurent := by simp only [map_sub, map_mul]

/-- If p = 0 in S, every S-algebra k that is a field maps injectively to a perfect S-algebra. -/
lemma exists_injective_algHom_perfect (hp : (p : S) = 0) (k : Type) [Field k] [Algebra S k] :
    ∃ (K : PerfectAlg p S) (η : k →ₐ[S] K.obj), Injective η := by
  have : CharP k p := (charP_iff_prime_eq_zero Fact.out).2 (natCast_eq_zero_of_algebra hp k)
  algebraize [(PerfectClosure.of k p).comp (algebraMap S k)]
  exact ⟨⟨.of S (PerfectClosure k p), inferInstance⟩,
    { toRingHom := PerfectClosure.of k p
      commutes' := fun _ ↦ rfl }, (PerfectClosure.of k p).injective⟩

omit [ThePrime p] in
/-- On a perfect algebra `A`, the map `x ↦ x ^ p ^ n` is bijective for every `n`. -/
lemma bijective_pow_prime_pow (A : PerfectAlg p S) (n : ℕ) : Bijective fun x : A.obj ↦ x ^ p ^ n :=
  (A.property.pow _ p n).bijective_frobenius

/-- Let p = 0 in S and B, B₁, B₂, B₀ be perfect S-algebras. Let E₁, E₂ map B[X] to B₁, B₂, let E₀
map B[T, T⁻¹] to B₀, and let j₁, j₂ map B₁, B₂ to B₀ with j₁ (E₁ P) = E₀ (P(T)) and
j₂ (E₂ P) = E₀ (P(T⁻¹)). If every element of B₀ has a p^n-th power in the image of E₀, then
(y, z) ↦ j₁ y - j₂ z maps onto B₀. -/
lemma surjective_blowup_difference (hp : (p : S) = 0) {B B₁ B₂ B₀ : PerfectAlg p S}
    (E₁ : B.obj[X] →ₐ[S] B₁.obj) (E₂ : B.obj[X] →ₐ[S] B₂.obj)
    (E₀ : B.obj[T;T⁻¹] →ₐ[S] B₀.obj) (j₁ : B₁.obj →ₐ[S] B₀.obj) (j₂ : B₂.obj →ₐ[S] B₀.obj)
    (hj₁ : ∀ P : B.obj[X], j₁ (E₁ P) = E₀ P.toLaurent)
    (hj₂ : ∀ P : B.obj[X], j₂ (E₂ P) = E₀ (invert P.toLaurent))
    (h_root : ∀ w : B₀.obj, ∃ (n : ℕ) (r : B.obj[T;T⁻¹]), E₀ r = w ^ p ^ n) :
    Surjective (j₁.toLinearMap.coprod (-j₂.toLinearMap)) := by
  intro w
  -- `w ^ p ^ n` is the image of `P(T) + T⁻¹ Q(T⁻¹)`; take roots of both terms.
  obtain ⟨n, r, hw⟩ := h_root w
  obtain ⟨⟨P, Q⟩, rfl⟩ := surjective_toLaurent_add_invert r
  obtain ⟨y, hy⟩ : ∃ y, y ^ p ^ n = E₁ P := (bijective_pow_prime_pow B₁ n).surjective _
  obtain ⟨z, hz⟩ : ∃ z, z ^ p ^ n = E₂ (X * Q) := (bijective_pow_prime_pow B₂ n).surjective _
  refine ⟨(y, -z), (bijective_pow_prime_pow B₀ n).injective ?_⟩
  calc j₁.toLinearMap.coprod (-j₂.toLinearMap) (y, -z) ^ p ^ n
      = j₁ y ^ p ^ n + j₂ z ^ p ^ n := by
        simp [add_pow_prime_pow_eq out, natCast_eq_zero_of_algebra hp]
    _ = j₁ (E₁ P) + j₂ (E₂ (X * Q)) := by rw [← map_pow, ← map_pow, hy, hz]
    _ = w ^ p ^ n := by rw [hj₁, hj₂, ← hw, map_add]

omit [ThePrime p] in
/-- Let B, B₁, B₂, B₀ be perfect S-algebras (x ↦ x^p is bijective on them). Let E₁, E₂ map B[X] to
B₁, B₂, let E₀ map B[T, T⁻¹] to B₀, and let j₁, j₂ satisfy j₁ (E₁ P) = E₀ (P(T)) and j₂ (E₂ P) = E₀
(P(T⁻¹)). Suppose E₁, E₂ kill f - g X, respectively g - f X, every element of B₁, B₂ has a p^n-th
power in the image of E₁, E₂, and elements with the same image under E₀ have p^n-th powers congruent
modulo f - g T. Then y in B₁ and z in B₂ with j₁ y = j₂ z are E₁ r and E₂ r for one constant r in
B. -/
lemma exists_eq_of_blowup_glue_eq {B B₁ B₂ B₀ : PerfectAlg p S} (f g : B.obj)
    (E₁ : B.obj[X] →ₐ[S] B₁.obj) (E₂ : B.obj[X] →ₐ[S] B₂.obj)
    (E₀ : B.obj[T;T⁻¹] →ₐ[S] B₀.obj) (j₁ : B₁.obj →ₐ[S] B₀.obj) (j₂ : B₂.obj →ₐ[S] B₀.obj)
    (hj₁ : ∀ P : B.obj[X], j₁ (E₁ P) = E₀ P.toLaurent)
    (hj₂ : ∀ P : B.obj[X], j₂ (E₂ P) = E₀ (invert P.toLaurent))
    (h_rel₁ : E₁ (C f - C g * X) = 0) (h_rel₂ : E₂ (C g - C f * X) = 0)
    (h_root₁ : ∀ y : B₁.obj, ∃ (n : ℕ) (P : B.obj[X]), E₁ P = y ^ p ^ n)
    (h_root₂ : ∀ z : B₂.obj, ∃ (n : ℕ) (Q : B.obj[X]), E₂ Q = z ^ p ^ n)
    (h_ker₀ : ∀ r s : B.obj[T;T⁻¹], E₀ r = E₀ s →
      ∃ n : ℕ, (C f - C g * X).toLaurent ∣ r ^ p ^ n - s ^ p ^ n)
    {y : B₁.obj} {z : B₂.obj} (hyz : j₁ y = j₂ z) :
    ∃ r : B.obj, E₁ (C r) = y ∧ E₂ (C r) = z := by
  -- Powers of `y` and `z` are images of polynomials, and some powers of these differ in
  -- `B[T, T⁻¹]` by a multiple of `f - g T`.
  obtain ⟨n, P, hP⟩ := h_root₁ y
  obtain ⟨m, Q, hQ⟩ := h_root₂ (z ^ p ^ n)
  have h_same : E₀ (P.toLaurent ^ p ^ m) = E₀ (invert Q.toLaurent) := by
    simp [← hj₁, ← hj₂, hP, hQ, hyz]
  obtain ⟨N, W, hW⟩ := h_ker₀ _ _ h_same
  obtain ⟨⟨U, V⟩, rfl⟩ := surjective_toLaurent_add_invert W
  -- As `(f - g T) T⁻¹ = -(g - f T⁻¹)`, the polynomials corrected by multiples of the relations
  -- agree as Laurent polynomials, so both are one constant `c`. Its root maps to `(y, z)`.
  have h_diff : ((P ^ p ^ m) ^ p ^ N).toLaurent - invert (Q ^ p ^ N).toLaurent =
      (C f - C g * X).toLaurent * (U.toLaurent + invert V.toLaurent * T (-1)) := by
    simpa using hW
  obtain ⟨c, hPc, hQc⟩ := exists_C_of_toLaurent_sub_invert_eq f g _ _ U V h_diff
  obtain ⟨r, rfl⟩ : ∃ r, r ^ p ^ (n + m + N) = c := (bijective_pow_prime_pow B _).surjective c
  have hy : E₁ (C r) ^ p ^ (n + m + N) = y ^ p ^ (n + m + N) := by
    simpa [hP, h_rel₁, pow_add, pow_mul] using (congrArg E₁ hPc).symm
  have hz : E₂ (C r) ^ p ^ (n + m + N) = z ^ p ^ (n + m + N) := by
    simpa [hQ, h_rel₂, pow_add, pow_mul] using (congrArg E₂ hQc).symm
  exact ⟨r, (bijective_pow_prime_pow B₁ _).injective hy,
    (bijective_pow_prime_pow B₂ _).injective hz⟩

/-- Let p = 0 in S. Suppose maps from B[X] to perfect S-algebras that kill f - g X factor through
E₁ : B[X] → B₁, and those that kill g - f X factor through E₂ : B[X] → B₂. Then every point
a : B → k of B in a field becomes, after some injective map η from k to a perfect S-algebra, a
point that factors through B → B₁ × B₂. -/
lemma exists_factor_through_blowup_charts (hp : (p : S) = 0) {B B₁ B₂ : PerfectAlg p S}
    (f g : B.obj)
    (E₁ : B.obj[X] →ₐ[S] B₁.obj) (E₂ : B.obj[X] →ₐ[S] B₂.obj)
    (h_lift₁ : ∀ {K : PerfectAlg p S} (φ : B.obj[X] →ₐ[S] K.obj), φ (C f - C g * X) = 0 →
      ∃ ψ : B₁.obj →ₐ[S] K.obj, ψ.comp E₁ = φ)
    (h_lift₂ : ∀ {K : PerfectAlg p S} (φ : B.obj[X] →ₐ[S] K.obj), φ (C g - C f * X) = 0 →
      ∃ ψ : B₂.obj →ₐ[S] K.obj, ψ.comp E₂ = φ)
    (k : Type) [Field k] [Algebra S k] (a : B.obj →ₐ[S] k) :
    ∃ (K : PerfectAlg p S) (η : k →ₐ[S] K.obj) (ψ : (B₁.obj × B₂.obj) →ₐ[S] K.obj),
      Injective η ∧ ψ.comp ((E₁.comp CAlgHom).prod (E₂.comp CAlgHom)) = η.comp a := by
  obtain ⟨K, η, hη⟩ := exists_injective_algHom_perfect hp k
  -- In `k` either `g ∣ f` or `f ∣ g`, so the point `η ∘ a` of `B` lifts to a chart.
  obtain ⟨w, hw | hw⟩ := ValuationRing.cond (a g) (a f)
  · obtain ⟨ψ, hψ⟩ := h_lift₁ (η.comp (aevalTower a w)) (by simp [← hw])
    exact ⟨K, η, ψ.comp (.fst S _ _), hη,
      AlgHom.ext fun b ↦ by simpa using AlgHom.congr_fun hψ (C b)⟩
  · obtain ⟨ψ, hψ⟩ := h_lift₂ (η.comp (aevalTower a w)) (by simp [← hw])
    exact ⟨K, η, ψ.comp (.snd S _ _), hη,
      AlgHom.ext fun b ↦ by simpa using AlgHom.congr_fun hψ (C b)⟩

/-- The two affine charts of `f V = g U` in the projective line over `B`, perfected.
For `S` perfect with `p = 0` and `f, g` in a perfect `S`-algebra `B`, there are perfect
`S`-algebras B₁ and B₂ under B, and B₀, such that (a) g ∣ f in B₁ and f ∣ g in B₂,
(b) B → B₁ × B₂ → B₀ → 0 is an exact sequence of S-modules, and (c) the first map is injective
after tensoring over S with any perfect S-algebra. -/
lemma exists_perfect_blowup_charts (hp : (p : S) = 0) [PerfectRing S p] (B : PerfectAlg p S)
    (f g : B.obj) :
    ∃ (B₁ B₂ B₀ : PerfectAlg p S) (i₁ : B.obj →ₐ[S] B₁.obj) (i₂ : B.obj →ₐ[S] B₂.obj)
        (j : (B₁.obj × B₂.obj) →ₗ[S] B₀.obj),
      i₁ g ∣ i₁ f ∧ i₂ f ∣ i₂ g ∧
      Surjective j ∧ Exact (i₁.prod i₂) j ∧
      ∀ D : PerfectAlg p S, Injective ((i₁.prod i₂).toLinearMap.rTensor D.obj) := by
  -- The charts are the perfections `B₁` of `B[X] / (f - g X)`, `B₂` of `B[X] / (g - f X)` and `B₀`
  -- of `B[T, T⁻¹] / (f - g T)`, with `j₁ : X ↦ T`, `j₂ : X ↦ T⁻¹` and `j (y, z) = j₁ y - j₂ z`.
  obtain ⟨B₁, E₁, lift₁, -, rel₁, root₁⟩ := exists_perfection_quotient hp _ (C f - C g * X)
  obtain ⟨B₂, E₂, lift₂, -, rel₂, root₂⟩ := exists_perfection_quotient hp _ (C g - C f * X)
  obtain ⟨B₀, E₀, -, ker₀, rel₀, root₀⟩ := exists_perfection_quotient hp _ (C f - C g * X).toLaurent
  obtain ⟨j₁, hj₁'⟩ := lift₁ (E₀.comp { toRingHom := toLaurent, commutes' := by simp }) rel₀
  obtain ⟨j₂, hj₂'⟩ := lift₂ (E₀.comp { toRingHom := .comp invert.toRingHom toLaurent
                                        commutes' := by simp })
    (show E₀ (invert (C g - C f * X).toLaurent) = 0 by
      simp [invert_toLaurent_C_sub_C_mul_X, rel₀, -map_sub])
  have hj₁ : ∀ P : B.obj[X], j₁ (E₁ P) = E₀ P.toLaurent := AlgHom.congr_fun hj₁'
  have hj₂ : ∀ P : B.obj[X], j₂ (E₂ P) = E₀ (invert P.toLaurent) := AlgHom.congr_fun hj₂'
  let i₁ : B.obj →ₐ[S] B₁.obj := E₁.comp CAlgHom
  let i₂ : B.obj →ₐ[S] B₂.obj := E₂.comp CAlgHom
  let j : (B₁.obj × B₂.obj) →ₗ[S] B₀.obj := j₁.toLinearMap.coprod (-j₂.toLinearMap)
  refine ⟨B₁, B₂, B₀, i₁, i₂, j, ?_, ?_,
    surjective_blowup_difference hp E₁ E₂ E₀ j₁ j₂ hj₁ hj₂ root₀,
    fun ⟨y, z⟩ ↦ ⟨fun hyz ↦ ?_, fun ⟨r, hr⟩ ↦ by simp [← hr, j, i₁, i₂, hj₁, hj₂]⟩,
    injective_rTensor_of_field_maps_factor hp B (i₁.prod i₂)
      (exists_factor_through_blowup_charts hp f g E₁ E₂ lift₁ lift₂)⟩
  · exact ⟨E₁ X, by simpa [i₁, sub_eq_zero] using rel₁⟩
  · exact ⟨E₂ X, by simpa [i₂, sub_eq_zero] using rel₂⟩
  · have h_glue : j₁ y = j₂ z := by simpa [j, add_neg_eq_zero] using hyz
    obtain ⟨r, hy, hz⟩ :=
      exists_eq_of_blowup_glue_eq f g E₁ E₂ E₀ j₁ j₂ hj₁ hj₂ rel₁ rel₂ root₁ root₂ ker₀ h_glue
    exact ⟨r, Prod.ext hy hz⟩

end PerfectAlgebras

/-! ## Étale algebras over quotients and over perfect rings -/

section EtalePerfect

open Function Algebra RingHom NeZero TensorProduct FormallyUnramified Etale IsLocalization Away

variable [ThePrime p] (C D : Type) [CommRing C] [CommRing D] [Algebra C D]

open AlgebraicGeometry in
/-- An étale algebra over a perfect ring in which p = 0 is perfect. -/
lemma perfectRing_of_etale [Etale C D] [k : PerfectRing C p] (hp : (p : C) = 0) :
    PerfectRing D p := by
  -- Perfect schemes are stable under étale morphisms; apply this to `Spec D → Spec C`.
  have : Scheme.IsPerfect (Spec (.of C)) p := (Scheme.isPerfect_Spec_iff C).2 ⟨hp, k⟩
  let f := Spec.map (CommRingCat.ofHom (algebraMap C D))
  have : AlgebraicGeometry.Etale f :=
    (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).2
      (RingHom.etale_algebraMap.2 inferInstance)
  exact ((Scheme.isPerfect_Spec_iff D).1 (Scheme.IsPerfect.of_etale f)).2

end EtalePerfect

end New.Variety

end
