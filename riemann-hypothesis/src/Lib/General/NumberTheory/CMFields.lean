module

public import Aesop.BuiltinRules
public import TauCeti.NumberTheory.NumberField.AdjoinRoot
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.TotallySplit
import TauCeti.NumberTheory.NumberField.CMField.SimpleExtension
import TauCeti.NumberTheory.NumberField.Global.Adeles.AdjoinRoot
public import Lib.Adelic.Adeles.Basic
import Lib.Adelic.Adeles.IdeleModulus
import Lib.Adelic.Adeles.StrongApproximation

/-!
# Criteria for CM fields

A number field is CM if it contains a totally complex field and a map of the field to itself induces
conjugation under every complex embedding. This criterion applies to adjoining a root of a
suitable polynomial to a CM field. The file also describes the finite adeles of the resulting field.

We write `𝔸f K` for the ring of finite adeles of a number field `K`. For an extension `L / K` of
number fields, `𝔸f L` is an algebra over `𝔸f K`, and complex conjugation `star` of a CM field
extends to its finite adeles.

## Main definitions and results

* `New.isCMField_of_forall_exists_conj`: a number field is CM if it contains a totally complex field
  and complex conjugation is induced, in all embeddings at once, by a map of the field to itself.
* `New.isCMField_adjoinRoot_of_forall_root_mul_star_eq`: let `E` be a CM field and `P` an
  irreducible polynomial over `E`. If all complex roots of `P` have the same rational square
  absolute value `ν`, then `L = E[X]/(P)` is again CM.
* `New.aeval_root_finAdele_surjective`, `New.aeval_root_finAdele_eq_zero_iff`: for irreducible `P`,
  the finite adeles `𝔸f L` are obtained from `𝔸f E` by adjoining a root of `P`.
* `New.IsFinAdelePresentation`: a map from polynomials over `𝔸f E` presents `𝔸f L` as the quotient
  by `P`, compatibly with `E[X] → L` and with complex conjugation.
* `New.adjoinRoot_cm_presentation`: these facts about `L` and `𝔸f L` in one statement.
-/

@[expose] public section

open NumberField

/-! ## A CM criterion via a conjugation on the field -/

/-- Let L be a number field extending a totally complex field E. If every x ∈ L has a y ∈ L with
φ(y) equal to the complex conjugate of φ(x) for all embeddings φ : L → ℂ, then L is a CM
field. -/
lemma New.isCMField_of_forall_exists_conj (E : Type*) {L : Type*} [Field E] [IsTotallyComplex E]
    [Field L] [Algebra E L] [NumberField L]
    (h_conj : ∀ x : L, ∃ y : L, ∀ φ : L →+* ℂ, φ y = star (φ x)) :
    IsCMField L := by
  have : IsTotallyComplex L := isTotallyComplex_of_algebra E L
  exact TauCeti.NumberField.isCMField_of_forall_exists_conj h_conj

/-! ## CM fields obtained by adjoining a root, and their finite adeles -/

section CMAdjoinRoot

open Polynomial AdjoinRoot Algebra ComplexConjugate

namespace New

variable {E : Type*} [Field E] [NumberField E] {P : E[X]} [Fact (Irreducible P)]

section RootMulStar

variable {ν : ℚ} (hν : ∀ σ : E →+* ℂ, ∀ r ∈ (P.map σ).roots, r * star r = (ν : ℂ))
include hν

omit [NumberField E] in
/-- If all complex roots of the irreducible polynomial `P`, under all embeddings of `E`, satisfy
`r * star r = ν`, then so does the image of the root of `P` under every embedding of
`E[X]/(P)`. -/
lemma adjoinRoot_embedding_root_mul_star (φ : AdjoinRoot P →+* ℂ) :
    φ (root P) * star (φ (root P)) = ν :=
  hν (φ.comp (of P)) (φ (root P))
    (by simp [← map_map, (Fact.out : Irreducible P).ne_zero, eval_map])

/-- If all complex roots of the irreducible polynomial `P` over the CM field `E` have the same
 rational square absolute value `ν`, then `E[X]/(P)` is a CM field. -/
lemma isCMField_adjoinRoot_of_forall_root_mul_star_eq [IsCMField E] :
    IsCMField (AdjoinRoot P) :=
  IsCMField.of_aeval_eq_zero_of_forall_star_mul_self_eq (a := (ν : E))
    (Fact.out : Irreducible P).ne_zero (by rw [aeval_eq, mk_self]) adjoinRoot_eq_top
    fun σ r hr ↦ by rw [mul_comm, map_ratCast]; exact hν σ r hr

/-- If all complex roots of the irreducible polynomial `P` have the rational square absolute value
`ν`, then the root of `P` in the CM field `E[X]/(P)` times its conjugate is `ν`. -/
lemma adjoinRoot_root_mul_star [IsCMField (AdjoinRoot P)] :
    root P * star (root P) = ν := by
  refine canonicalEmbedding_injective (AdjoinRoot P) (funext fun φ ↦ ?_)
  simpa [map_star_complex] using adjoinRoot_embedding_root_mul_star hν φ

end RootMulStar

/-- At the root of `P`, a polynomial over `E` takes the same value whether it is evaluated in
`E[X]/(P)` or in the finite adeles of this field. -/
lemma aeval_root_finAdele_map (q : E[X]) :
    aeval (root P : 𝔸f (AdjoinRoot P)) (q.map (algebraMap E (𝔸f E))) =
      (AdjoinRoot.mk P q : 𝔸f (AdjoinRoot P)) := by
  simp [← aeval_eq, aeval_eq_sum_range, smul_def, algebraMap_eq_finAdeleIncl]

/-- Because `finiteAdeleExtension` is the unique continuous extension of `algebraMap` from `E` to
`AdjoinRoot P` on finite adeles, evaluating `q : (𝔸f E)[X]` at `root P` via `aeval` agrees with
`eval₂` along `finiteAdeleExtension`. -/
private lemma aeval_root_finAdele_eq_eval₂ (q : (𝔸f E)[X]) :
    aeval (root P : 𝔸f (AdjoinRoot P)) q =
      q.eval₂ (IsDedekindDomain.finiteAdeleExtension (𝓞 E) E (𝓞 (AdjoinRoot P)) (AdjoinRoot P))
        (root P : 𝔸f (AdjoinRoot P)) := by
  rw [Polynomial.aeval_def, algebraMap_eq_finAdeleIncl]
  exact congrArg (fun f ↦ q.eval₂ f (root P : 𝔸f (AdjoinRoot P)))
    (IsDedekindDomain.eq_finiteAdeleExtension_of_continuous
      (𝓞 E) E (𝓞 (AdjoinRoot P)) (AdjoinRoot P)
      (continuous_adeleMap _) (adeleMap_algebraMap _))

/-- Every finite adele of `E[X]/(P)` is the value at the root of `P` of a polynomial over the
finite adeles of `E`. -/
lemma aeval_root_finAdele_surjective :
    Function.Surjective (aeval (R := 𝔸f E) (root P : 𝔸f (AdjoinRoot P))) := by
  simpa only [Function.Surjective, Polynomial.aeval_def,
    IsDedekindDomain.algebraMap_finiteAdeleExtensionAlgebra, ← aeval_root_finAdele_eq_eval₂] using
    (AdjoinRoot.aeval_finiteAdele_surjective (P := P))

/-- A polynomial over the finite adeles of `E` vanishes at the root of an irreducible `P` in
the finite adeles of `E[X]/(P)` exactly when `P` divides it. -/
lemma aeval_root_finAdele_eq_zero_iff (q : (𝔸f E)[X]) :
    aeval (root P : 𝔸f (AdjoinRoot P)) q = 0 ↔ P.map (algebraMap E (𝔸f E)) ∣ q := by
  simpa only [Polynomial.aeval_def, IsDedekindDomain.algebraMap_finiteAdeleExtensionAlgebra,
    ← aeval_root_finAdele_eq_eval₂] using (AdjoinRoot.aeval_finiteAdele_eq_zero_iff (P := P) q)


variable [IsCMField E]

/-- Let `star` and `conj` be complex conjugation, extended to finite adeles. If `c` represents the
conjugate of the root of `P` in the CM field `E[X]/(P)`, then conjugating the coefficients of a
polynomial over `𝔸f E` and substituting `c` for `X` conjugates its value at the root, seen as a
finite adele of `E[X]/(P)`. -/
lemma aeval_root_finAdele_map_conj_comp [IsCMField (AdjoinRoot P)] {c : E[X]}
    (hc : AdjoinRoot.mk P c = star (root P)) (q : (𝔸f E)[X]) :
    aeval (root P : 𝔸f (AdjoinRoot P)) ((q.map conj).comp (c.map (algebraMap E (𝔸f E)))) =
      star (aeval (root P : 𝔸f (AdjoinRoot P)) q) := by
  have h_star : aeval (root P : 𝔸f (AdjoinRoot P)) (c.map (algebraMap E (𝔸f E))) =
      star (root P : 𝔸f (AdjoinRoot P)) := by
    rw [aeval_root_finAdele_map, hc, star_algebraMap_finAdele]
  rw [aeval_comp, h_star]
  exact (map_aeval_eq_aeval_map (ψ := starRingEnd _) (φ := conj)
    (RingHom.ext fun a ↦ adeleMap_star (of P) a) q _).symm

/-- Let `L = E[X]/(P)` be a CM field. An algebra map `ε` from the polynomials over the finite adeles
`𝔸f E` to `𝔸f L` presents `𝔸f L` as `(𝔸f E)[X]/(P)`, compatibly with `E[X] → L` and with complex
conjugation. -/
structure IsFinAdelePresentation (P : E[X]) [Fact (Irreducible P)] [IsCMField (AdjoinRoot P)]
    (ε : (𝔸f E)[X] →ₐ[𝔸f E] 𝔸f (AdjoinRoot P)) : Prop where
  /-- Every finite adele of `L` is a value of `ε`. -/
  surjective : Function.Surjective ε
  /-- The kernel of `ε` consists of the multiples of `P`. -/
  eq_zero_iff (q : (𝔸f E)[X]) : ε q = 0 ↔ P.map (algebraMap E (𝔸f E)) ∣ q
  /-- On polynomials over `E`, the map `ε` agrees with `E[X] → L`. -/
  apply_map (q : E[X]) : ε (q.map (algebraMap E (𝔸f E))) = AdjoinRoot.mk P q
  /-- If `c` represents the conjugate of the root of `P`, then conjugating the coefficients of `q`
  and substituting `c` for `X` conjugates `ε q`. -/
  apply_map_conj_comp {c : E[X]} (hc : AdjoinRoot.mk P c = star (root P)) (q : (𝔸f E)[X]) :
    ε ((q.map conj).comp (c.map (algebraMap E (𝔸f E)))) = star (ε q)

/-- Let `P` be an irreducible polynomial over the CM field `E` such that every complex root `r`
of `P`, under every embedding of `E`, satisfies `r * star r = ν` for a fixed rational `ν`. Then
`L = E[X]/(P)` is a CM field, the root of `P` in `L` times its conjugate is `ν`, and evaluation at
the root presents the finite adeles of `L` as the polynomials over `𝔸f E` modulo `P`, compatibly
with `E[X] → L` and with complex conjugation. -/
lemma adjoinRoot_cm_presentation {ν : ℚ}
    (hν : ∀ σ : E →+* ℂ, ∀ r ∈ (P.map σ).roots, r * star r = (ν : ℂ)) :
    ∃ _ : IsCMField (AdjoinRoot P),
      root P * star (root P) = ν ∧
      IsFinAdelePresentation P (aeval (root P : 𝔸f (AdjoinRoot P))) := by
  have cm : IsCMField (AdjoinRoot P) := isCMField_adjoinRoot_of_forall_root_mul_star_eq hν
  exact ⟨cm, adjoinRoot_root_mul_star hν,
    { surjective := aeval_root_finAdele_surjective
      eq_zero_iff := aeval_root_finAdele_eq_zero_iff
      apply_map := aeval_root_finAdele_map
      apply_map_conj_comp := aeval_root_finAdele_map_conj_comp }⟩

end New

end CMAdjoinRoot
