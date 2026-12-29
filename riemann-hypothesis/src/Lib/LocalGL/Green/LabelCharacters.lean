module

import TauCeti.Algebra.Polynomial.Splits
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Hyperplane
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Irreducible
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Orthogonality
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Twist
import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.RingTheory.RootsOfUnity.MinimalPeriod
public import Lib.LocalGL.Green.TauFunctions
public import Lib.LocalGL.Shintani.CosetDescent
import Lib.LocalGL.Green.CuspidalFunctions
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Algebra.Module.LinearMap.DivisionRing

/-!
# Label characters Ξ_c: orthonormality, central idempotents and twisting by χ∘det

Let k be a finite field, and let T be an injective multiplicative character of an algebraically
closed extension K of k. A label of degree r (`New.IsLabel`) is a monic squarefree polynomial c of
degree r with c(0) ≠ 0. The character Ξ_c = `New.labelChar` T c is the product in `New.Hall`
(parabolic induction) of Green's functions τ_P = `New.greenTau` T P over the irreducible factors P
of c. The file shows that the Ξ_c are orthonormal irreducible characters of GL_r(k). It then studies
the elements e_c = `New.labelIdem` n c of ℂ[GL_n(k)] formed from Ξ_c (0 if c is not a label of
degree |n|), and computes the twist of Ξ_c by χ∘det.

## Main definitions and results

* `New.rankPart_labelChar`, `New.rankInner_labelChar`: Ξ_c lives in dimension r, and the Ξ_c are
  orthonormal.
* `New.IsLabel.isIrreducibleChar_labelChar`: Ξ_c is an irreducible character of GL_r(k).
  `New.lift_labelChar_self` says in the form `New.Lift` that Ξ_c is a genuine character, an
  ℕ-combination of characters. It does not record irreducibility.
* `New.labelIdem_orthogonal`: the e_c are orthogonal idempotents.
* `New.hyperplaneSum_mul_labelIdem`: let l be a nonzero vector. Then e_c kills the sum of χ(det h)⁻¹
  h over the invertible h = 1 + u lᵀ, when the element of kˣ naming χ (`New.charName`) is not a root
  of c.
* `New.tupleIdem`, `New.isCentralProj_tupleIdem`, `New.tupleIdem_orthogonal`: the tensor products
  ⊗_w e_{c_w} over a finite family of fields k_w are orthogonal central idempotents.
* `New.evalGL_labelChar_mul_det`: multiplying the character Ξ_c by `χ ∘ det` scales the roots of `c`
  by the unit x_χ of `k` that corresponds to `χ` under `T`.

Notions from other files:
* `New.charName`: For T injective, the group isomorphism χ ↦ x_χ from the multiplicative characters
  of k to k^×, inverse to a ↦ θ_a restricted to k, with θ_a taken for Q = |k|.
* `New.Hall.rankInner`: For complex functions F, H on similarity classes, the average over GL_n(k)
  of the conjugate of F times H.
* `New.IsIrreducibleChar`: `f` is the character of a simple finite-dimensional complex
  representation.
* `New.IsFaithfulMulChar`: K is algebraically closed and the character T of Kˣ is injective.
* `New.thetaChar`: The character θ_x = T^a of K, where a is a chosen natural number with
  T(x) = exp(2πi/(Q−1))^a.

## Relation to the literature

Known; see `Lib.LocalGL.Green.TauFunctions` for sources.
-/

@[expose] public section

namespace New

/-!
## Orthonormality and irreducibility of Green's characters

The proofs transport the corresponding results for Tau Ceti's Hall algebra along `hallEquiv`.
-/

section LabelCharacters

open Polynomial Hall

/-- The Hall equivalence commutes with rank projection. -/
private lemma hallEquiv_rankPart {k : Type*} [Field k] (m : ℕ) (F : Hall k) :
    hallEquiv (F.rankPart m) = TauCeti.HallAlgebra.rankPart m (hallEquiv F) :=
  funext fun x ↦ by
    obtain ⟨x, rfl⟩ := simClassEquiv.surjective x
    simp [TauCeti.HallAlgebra.rankPart_apply]

variable {k K n : Type*} {r : ℕ} [Field k] [Finite k] [Field K] [Algebra k K] (T : MulChar K ℂ)
  [IsFaithfulMulChar K T] [Fintype n] [DecidableEq n] {c P : k[X]}

/-- The Hall equivalence identifies Green's cuspidal functions `greenTau`. -/
private lemma hallEquiv_greenTau (hP : Irreducible P) (hP0 : P.coeff 0 ≠ 0) :
    hallEquiv (greenTau T P) = TauCeti.HallAlgebra.greenTau T P := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero K P hP.degree_pos.ne'
  rw [greenTau_eq hP hP0 hx, hallEquiv_smul, hallEquiv_rankPart_greenCuspidal,
    TauCeti.HallAlgebra.greenTau_eq T hP hx]
  rfl

/-- The Hall equivalence identifies Green's label characters `labelChar`. -/
private lemma hallEquiv_labelChar (hc : IsLabel r c) :
    hallEquiv (labelChar T c) = TauCeti.HallAlgebra.labelChar T c :=
  hc.induction_irreducible_mul K (by simp) fun P _ _ _ hPm hPi hP0 _ ih ↦ by
    rw [map_mul, hallEquiv_mul, map_mul, ih, labelChar_eq_greenTau T hPi hPm,
      TauCeti.HallAlgebra.labelChar_eq_greenTau T hPi, hallEquiv_greenTau T hPi hP0]

/-- Evaluating `labelChar` on `GL n k` matches Tau Ceti's `toClassFunction`. -/
private lemma evalGL_labelChar_eq (hc : IsLabel r c) :
    (labelChar T c).evalGL (n := n) =
      ((TauCeti.HallAlgebra.labelChar T c).toClassFunction n).val :=
  funext fun g ↦ by
    rw [← hallEquiv_labelChar T hc, TauCeti.HallAlgebra.toClassFunction_apply, hallEquiv_apply,
      simClassEquiv_symm_ofEnd, Hall.evalGL]

/-- Let K be an algebraically closed field over the finite field k, with an injective multiplicative
character T : K → ℂ. For a multiplicative character χ of k, let a ∈ kˣ be its name under T, the
inverse of the isomorphism a ↦ θ_a restricted to k, with θ_a formed with Q = |k|. Then Green's class
function Ξ_{X − a} equals χ∘det on similarity classes of dimension 1 and is zero on all other
classes.

A case of Green's identification of his rank-one characters with the multiplicative characters of
`k`. -/
lemma labelChar_X_sub_C (χ : MulChar k ℂ) :
    labelChar T (X - C (charName T χ).val : k[X]) = (detChar χ).rankPart 1 := by
  refine hallEquiv.injective ?_
  have hdet : hallEquiv (detChar χ) = χ.detChar :=
    TauCeti.HallAlgebra.ext_ofEnd fun _ g ↦ by simp [detChar, LinearMap.det_eq_sign_charpoly_coeff]
  rw [labelChar_eq_greenTau T (irreducible_X_sub_C _) (monic_X_sub_C _),
    hallEquiv_greenTau T (irreducible_X_sub_C _) (by simp), hallEquiv_rankPart, hdet]
  exact T.greenTau_X_sub_C _ χ fun x ↦ (thetaChar_charName T χ x).symm

/-- A polynomial over the finite field `k` splits over `k` if each of its roots in the
algebraically closed field `K` is fixed by `x ↦ x ^ q`, where `q` is the order of `k`. -/
lemma splits_of_forall_root_pow_card_eq [IsAlgClosed K]
    (h_roots_fixed : ∀ x : K, aeval x c = 0 → x ^ Nat.card k = x) : c.Splits := by
  refine .of_splits_map_of_injective (algebraMap k K).injective (IsAlgClosed.splits _) fun x hx ↦ ?_
  exact (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (K := k) x).mp
    (h_roots_fixed x (mem_aroots.mp hx).2)

section Label

attribute [local instance low] Fintype.ofFinite
open scoped Classical

variable (hc : IsLabel r c)

include hc

/-- A label `c` of degree `r` that splits over `k` is the product of the `X - charName T (χ i)`
for some `r` multiplicative characters `χ i` of `k`. -/
lemma IsLabel.exists_eq_prod_charName_of_splits (h_splits : c.Splits) :
    ∃ χ : Fin r → MulChar k ℂ, c = ∏ i : Fin r, (X - C (charName T (χ i) : k)) := by
  obtain ⟨h_monic, -, rfl, h_coeff⟩ := hc
  obtain ⟨a, ha⟩ := h_splits.exists_eq_prod_X_sub_C_units h_monic h_coeff.isUnit
  exact ⟨fun i ↦ (charName T).symm (a i), by simp only [MulEquiv.apply_symm_apply]; exact ha⟩

/-- `IsLabel.exists_eq_prod_charName_of_splits` with the splitting of `c` tested on its roots in
`K`: each is fixed by `x ↦ x ^ q`, where `q` is the order of `k`. -/
lemma IsLabel.exists_eq_prod_charName_of_root_pow_card_eq
    (h_roots_fixed : ∀ x : K, aeval x c = 0 → x ^ Nat.card k = x) :
    ∃ χ : Fin r → MulChar k ℂ, c = ∏ i : Fin r, (X - C (charName T (χ i) : k)) :=
  hc.exists_eq_prod_charName_of_splits T (splits_of_forall_root_pow_card_eq h_roots_fixed)

/-- For a label `c` of degree `r`, the character `New.labelChar T c` lives in dimension `r`: its
part of rank `r` is the whole of it. -/
lemma rankPart_labelChar : (labelChar T c).rankPart r = labelChar T c := by
  refine hallEquiv.injective ?_
  rw [hallEquiv_rankPart, hallEquiv_labelChar T hc, ← hc.2.2.1]
  exact TauCeti.HallAlgebra.rankPart_labelChar T c

/-- Let K be an algebraically closed field over the finite field k, with an injective multiplicative
character T : K → ℂ. A label of degree d is a monic squarefree polynomial of degree d with nonzero
constant term. Let c be a label of degree r, and P an irreducible label of degree d that does not
divide c. Then skewing Ξ_c by τ_P in dimension d gives zero: for every class a, the average over
b ∈ GL_d(k) of conj τ_P(b) times the block average of Ξ_c at (a, b) is 0, where the block average is
the mean, over the corner block x, of Ξ_c at the block triangular matrix with diagonal blocks a, b
and corner x. Here τ_P is Green's class function, (−1)^d times the dimension-d part of Green's
cuspidal function, and Ξ_c is the parabolic-induction product of the τ_Q over the irreducible
factors Q of c. -/
lemma skew_greenTau_labelChar_eq_zero {d : ℕ} (hP : Irreducible P)
    (hP_label : IsLabel d P) (h_not_dvd : ¬P ∣ c) :
    skew d (greenTau T P) (labelChar T c) = 0 := by
  obtain ⟨-, -, rfl, hP0⟩ := hP_label
  refine hallEquiv.injective (funext fun a ↦ ?_)
  simp only [hallEquiv_apply, skew, rankInner_eq_tauCeti, hallEquiv_blockAverage,
    Equiv.apply_symm_apply, ← TauCeti.HallAlgebra.mulAdjoint_apply,
    hallEquiv_greenTau T hP hP0, hallEquiv_labelChar T hc]
  exact congrFun (TauCeti.HallAlgebra.mulAdjoint_greenTau_labelChar_eq_zero T
    IsFaithfulMulChar.injective.injOn hP hP0
    (IsAlgClosed.exists_aeval_eq_zero K P hP.degree_pos.ne') hc.2.2.2 h_not_dvd) a

/-- Let T be faithful (`New.IsFaithfulMulChar`) and c a label of degree r with c(1) ≠ 0. Then
⟨Ξ_c, A * 1⟩ = ⟨Ξ_c, A⟩ on GL_r(k) for every class function A, where * is parabolic induction and 1
the constant function. -/
lemma rankInner_labelChar_mul_constOne (h_eval_one : c.eval 1 ≠ 0) (A : Hall k) :
    rankInner r (labelChar T c) (A * constOne) = rankInner r (labelChar T c) A := by
  rw [rankInner_eq_tauCeti, rankInner_eq_tauCeti, hallEquiv_mul, hallEquiv_constOne,
    hallEquiv_labelChar T hc]
  exact TauCeti.HallAlgebra.rankInner_labelChar_mul_constOne T
    (fun _ _ _ ↦ IsFaithfulMulChar.injective.injOn) hc.2.2.2 h_eval_one
    (fun P hP _ ↦ IsAlgClosed.exists_aeval_eq_zero K P hP.degree_pos.ne') r (hallEquiv A)

open scoped Classical in
/-- Orthonormality: let T : K → ℂ be an injective multiplicative character of an algebraically
closed field K over the finite field k, and let c, c' be labels of degree r, i.e. monic squarefree
polynomials over k of degree r with nonzero constant term. Ξ_c is the product, by parabolic
induction, of Green's class functions τ_P over the monic irreducible factors P of c. Then the
average over GL_r(k) of conj Ξ_c · Ξ_{c'} (`rankInner r`) is 1 if c = c' and 0 otherwise.

A case of Green's theorem that his characters of general linear groups over a finite field are
irreducible and distinct: the class functions Ξ_c attached to labels of one degree are orthonormal.

This corresponds to the Deligne–Lusztig orthogonality formula, restricted to GL_r and to the class
functions Ξ_c of labels of degree r, which are defined by Green's formula rather than by
Deligne–Lusztig induction.

This is a special case of [Green, *The characters of the finite general linear groups*
(Theorem 14, p. 443)][green1955]. -/
lemma rankInner_labelChar (c' : k[X]) (hc' : IsLabel r c') :
    rankInner r (labelChar T c) (labelChar T c') = if c = c' then 1 else 0 := by
  rw [rankInner_eq_tauCeti, hallEquiv_labelChar T hc, hallEquiv_labelChar T hc', ← hc.2.2.1]
  exact TauCeti.HallAlgebra.rankInner_labelChar T
    (fun _ _ _ ↦ IsFaithfulMulChar.injective.injOn) hc.1 hc.2.1 hc.2.2.2
    (fun P hP _ ↦ IsAlgClosed.exists_aeval_eq_zero K P hP.degree_pos.ne') hc'.1 hc'.2.2.2

end Label

/-- This is a case of Green's theorem: let K be an algebraically closed field over the finite field
k, with an injective multiplicative character T : K → ℂ. Let c be a label of degree |n|, i.e. a
monic squarefree polynomial of degree |n| with nonzero constant term. Then Green's class function
Ξ_c, evaluated on GL_n(k), is an irreducible character. Ξ_c is the parabolic-induction product of
τ_P over the monic irreducible factors P of c.

This is a special case of [Green, *The characters of the finite general linear groups*
(Theorem 13, p. 439)][green1955]. -/
lemma IsLabel.isIrreducibleChar_labelChar (hc : IsLabel (Fintype.card n) c) :
    IsIrreducibleChar ((labelChar T c).evalGL (n := n)) := by
  obtain ⟨_, ρ, hρ, hchar⟩ := TauCeti.mem_irreducibleCharacters_iff.mp <|
    TauCeti.HallAlgebra.toClassFunction_labelChar_mem_irreducibleCharacters T
      (fun _ _ _ ↦ IsFaithfulMulChar.injective.injOn) hc.2.1 hc.2.2.2 hc.2.2.1.symm
  exact ⟨FDRep.of ρ, (FDRep.simple_iff_isIrreducible (FDRep.of ρ)).mpr hρ,
    hchar.trans (evalGL_labelChar_eq T hc).symm⟩

variable (hc : IsLabel r c)

include hc

/-- Green's function with label `c` is a character of `GL n k` for every `n`. -/
lemma IsLabel.isChar_labelChar : IsChar ((labelChar T c).evalGL (n := n)) := by
  -- `labelChar T c` is an irreducible character in dimension `r` and vanishes in the others.
  obtain rfl | h_card_ne := eq_or_ne (Fintype.card n) r
  · exact (hc.isIrreducibleChar_labelChar (n := n) T).isChar
  · have h_zero : (labelChar T c).evalGL (n := n) = 0 := by
      rw [← rankPart_labelChar T hc]
      funext g
      simp [Hall.evalGL, h_card_ne]
    simpa [h_zero] using isChar_of_mem_virtualChars (zero_mem _)

/-- Green's function with label `c` lifts to itself over `ℕ` along the trivial extension `k/k`. This
is `IsLabel.isChar_labelChar` in terms of `Lift`: for each m, Ξ_c on GL_m(k) is an ℕ-combination of
characters. -/
lemma lift_labelChar_self : Lift ℕ (labelChar T c) (labelChar T c) := by
  intro m
  exact hasCommonLift_of_gal_trivial Subsingleton.eq_one
    (hc.isChar_labelChar (n := Fin m) T).mem_virtualChars fun g ↦ by simp

/-- If x_χ = `New.charName` T χ is not a root of the label c, then the skewing operator of the
character χ of GL_1(k) kills Ξ_c. -/
lemma skew_detChar_labelChar_eq_zero {χ : MulChar k ℂ}
    (h_not_root : c.eval (charName T χ : k) ≠ 0) :
    skew 1 ((detChar χ).rankPart 1) (labelChar T c) = 0 := by
  -- `(detChar χ).rankPart 1` is `greenTau T P` for the linear `P = X - charName T χ`.
  let a : k := charName T χ
  have h_irred : Irreducible (X - C a) := irreducible_X_sub_C a
  have h_label : IsLabel 1 (X - C a) :=
    ⟨monic_X_sub_C a, h_irred.squarefree, natDegree_X_sub_C a, by simp [a]⟩
  rw [← labelChar_X_sub_C T, labelChar_eq_greenTau T h_irred (monic_X_sub_C a)]
  exact skew_greenTau_labelChar_eq_zero T hc h_irred h_label (mt dvd_iff_isRoot.mp h_not_root)

end LabelCharacters

/-!
## Label idempotents and hyperplane sums

For a polynomial `c` over `k`, `New.labelIdem n c` is the element
`e_c = ∑ (Ξ_c(1) / |G|) · conj Ξ_c(g) · g` of `ℂ[G]`, `G = GL_n(k)`, where `Ξ_c` is Green's
character with label `c` (`New.labelChar`); it is `0` unless `c` is a label of degree `|n|`.
-/

section LabelIdempotents

open Matrix Finset Hall LinearMap Function Submodule MonoidAlgebra Representation

attribute [local instance low] Fintype.ofFinite

variable {n ι : Type _} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] {k : Type _}
  [Field k] [Finite k]

/-- `labelIdem n c` agrees with Tau Ceti's `labelIdempotent`. -/
private lemma labelIdem_eq_tauCeti (c : Polynomial k) :
    labelIdem n c = TauCeti.HallAlgebra.labelIdempotent (faithfulChar k) n c := by
  classical
  by_cases hc : IsLabel (Fintype.card n) c
  · ext g
    rw [labelIdem, ite_eq_left hc, coeff_groupAlgElem, Finsupp.equivFunOnFinite_symm_apply_apply,
      TauCeti.HallAlgebra.labelIdempotent_coeff_of_isLabel (faithfulChar k)
        (TauCeti.SecondMoment.isLabel_iff.mpr ⟨hc.1, hc.2.1, hc.2.2.2⟩) hc.2.2.1,
      ← evalGL_labelChar_eq (faithfulChar k) hc]
  · rw [labelIdem, ite_eq_right hc]
    by_cases hlab : TauCeti.SecondMoment.IsLabel c
    · have ⟨hm, hsq, h0⟩ := TauCeti.SecondMoment.isLabel_iff.mp hlab
      exact (TauCeti.HallAlgebra.labelIdempotent_eq_zero_of_natDegree_ne _ fun hn ↦
        hc ⟨hm, hsq, hn, h0⟩).symm
    · exact (TauCeti.HallAlgebra.labelIdempotent_eq_zero_of_not_isLabel _ hlab).symm

/-- Each polynomial c over k gives an element e_c of ℂ[G], where G = GL_n(k). If c is a label of
degree |n| (monic, squarefree, nonzero constant term), e_c = ∑_g (Ξ_c(1)/|G|)·conj Ξ_c(g)·g, with
Green's class function Ξ_c formed with a fixed faithful character. If c is not such a label,
e_c = 0. The family (e_c), indexed by all polynomials c, consists of idempotents, and those of
distinct polynomials have product zero. -/
lemma labelIdem_orthogonal : OrthogonalIdempotents (labelIdem (k := k) n) := by
  rw [show labelIdem (k := k) n = _ from funext labelIdem_eq_tauCeti]
  exact TauCeti.HallAlgebra.orthogonalIdempotents_labelIdempotent (faithfulChar k)
    fun _ _ _ ↦ IsFaithfulMulChar.injective.injOn

/-- The coefficients of `e_c = New.labelIdem n c` form a class function on `GL_n(k)`: they are
constant on conjugacy classes. -/
lemma isClassFunction_labelIdem_coeff (c : Polynomial k) :
    IsClassFunction (labelIdem n c).coeff := by
  aesop (add simp [labelIdem, isClassFunction_evalGL])

/-- Let χ be a multiplicative character of k whose name x_χ ∈ kˣ (`New.charName`) is not a root of
the polynomial c, and let l be a nonzero vector. Here e_c = `labelIdem n c` is ∑ (Ξ_c(1)/|G|)·conj
Ξ_c(g)·g in ℂ[G], G = GL_n(k), with Ξ_c formed with `New.faithfulChar` k, a fixed injective
multiplicative character of an algebraically closed field over k (`New.IsFaithfulMulChar`), when c
is a label of degree
|n|, and is 0 otherwise. Then the sum of χ(det h)⁻¹ h over the invertible h = 1 + u lᵀ (the matrices
that fix the hyperplane l ⬝ᵥ x = 0 pointwise), multiplied on the right by e_c, is zero. -/
lemma hyperplaneSum_mul_labelIdem {c : Polynomial k} {χ : MulChar k ℂ}
    (hχ : ¬c.IsRoot (charName (faithfulChar k) χ)) {l : n → k} (hl : l ≠ 0) :
    hyperplaneSum χ l * labelIdem n c = 0 := by
  classical
  have hsum : hyperplaneSum χ l =
      TauCeti.subgroupCharSum ((χ⁻¹ : MulChar k ℂ).toMonoidHom.comp
          ((Units.coeHom k).comp Matrix.GeneralLinearGroup.det))
        (TauCeti.Matrix.GeneralLinearGroup.hyperplaneFixingSubgroup l) := by
    ext g
    simp [hyperplaneSum, coeff_groupAlgElem]
  rw [hsum, labelIdem_eq_tauCeti]
  exact TauCeti.HallAlgebra.subgroupCharSum_hyperplaneFixingSubgroup_mul_labelIdempotent_eq_zero
    (faithfulChar k) (fun _ _ _ ↦ IsFaithfulMulChar.injective.injOn)
    (charName (faithfulChar k) χ).ne_zero χ
    (fun x ↦ (thetaChar_charName (faithfulChar k) χ x).symm) hχ hl

variable {k : ι → Type _} [∀ w : ι, Field (k w)] [∀ w : ι, Finite (k w)]
  (c : ∀ w : ι, Polynomial (k w))

variable (n) in
/-- For a tuple (c_w) of polynomials over the fields k_w, the tensor product of the label
idempotents e_{c_w} in the group algebra of ∏ GL_n(k_w). -/
noncomputable def tupleIdem : MonoidAlgebra ℂ ((i : ι) → GL n (k i)) :=
  piTensorElem fun w ↦ labelIdem n (c w)

/-- Let `c = (c_w)` be a tuple of polynomials over the finite fields `k w`, and let `tupleIdem n c`
be the tensor product of the label idempotents `e_{c_w}`, an element of the complex group algebra of
`∏_w GL_n(k w)`. This element is a central idempotent (`New.IsCentralProj`): it is idempotent and
its coefficients form a class function on `∏_w GL_n(k w)`. -/
lemma isCentralProj_tupleIdem : IsCentralProj (tupleIdem n c) :=
  .piTensorElem fun w ↦ ⟨labelIdem_orthogonal.idem (c w), isClassFunction_labelIdem_coeff (c w)⟩

/-- For each tuple (c_w) of polynomials over the finite fields k_w, `tupleIdem` is the tensor
product ⊗_w e_{c_w} of the label idempotents of the group algebras of GL_n(k_w). It lies in the
group algebra of ∏_w GL_n(k_w). These elements are idempotents, and those of distinct tuples have
product zero. -/
lemma tupleIdem_orthogonal : OrthogonalIdempotents (tupleIdem (k := k) n) := by
  refine ⟨fun c ↦ (isCentralProj_tupleIdem c).left, fun c d hcd ↦ ?_⟩
  -- Distinct tuples differ at some `w`, where the label idempotents are orthogonal.
  obtain ⟨w, hw⟩ : ∃ w : ι, c w ≠ d w := ne_iff.mp hcd
  exact piTensorElem_mul_eq_zero w (labelIdem_orthogonal.ortho hw)

/-- Let `tupleIdem n c` be the tensor product of the label idempotents `e_{c_w}` for a tuple
`c = (c_w)` of polynomials over the finite fields `k w`, an element of the complex group algebra of
`∏_w GL_n(k w)`. For any finite set `s` of such tuples, the sum of `tupleIdem n c` over `c ∈ s` is a
central idempotent of this algebra (`New.IsCentralProj`): it is idempotent and its coefficients form
a class function. -/
lemma isCentralProj_sum_tupleIdem {s : Finset ((w : ι) → Polynomial (k w))} :
    IsCentralProj (∑ c ∈ s, tupleIdem (k := k) n c) :=
  -- A sum of class functions is a class function.
  ⟨tupleIdem_orthogonal.isIdempotentElem_sum, by simp [(isCentralProj_tupleIdem _).right]⟩

end LabelIdempotents

/-!
## Twisting by χ∘det and distinct conjugates of powers of a generator

* `New.scaleRootsEquiv`, `New.IsLabel.scaleRoots`: scaling the roots of a label by a unit `a` of `k`
  is multiplicative and preserves labels.
* `New.injOn_Iio_pow_card_pow_of_isPrimitiveRoot`: for `9 ∣ |k| - 1`, a power `ξ ^ l ^ a`, with `l`
  prime, of a primitive `(|k| ^ 3 ^ (e + 1) - 1)`-th root of unity has `3 ^ (e + 1)` distinct
  conjugates over `k`.
* `New.evalGL_labelChar_mul_det`: twisting `Ξ_c` by `χ ∘ det` scales the roots of `c` by the name of
  `χ`.
-/

section LabelTwist

open Polynomial Hall Matrix Finset Finite Nat Function

variable {k K n : Type*} {r : ℕ} [Field k] [Field K] [Fintype n]
  {T : MulChar K ℂ} [IsFaithfulMulChar K T] {c : k[X]} (a : kˣ)

/-- For nonzero a in k, the multiplicative bijection of k[X] to itself scaling the roots of a
polynomial by a, with inverse scaling by a⁻¹. -/
noncomputable def scaleRootsEquiv : k[X] ≃* k[X] where
  toFun P := P.scaleRoots a
  invFun P := P.scaleRoots a⁻¹
  left_inv P := by simp [← scaleRoots_mul]
  right_inv P := by simp [← scaleRoots_mul]
  map_mul' P Q := mul_scaleRoots_of_noZeroDivisors P Q a

/-- Scaling the roots of a label `c` of degree `r` (`New.IsLabel`: monic, squarefree, of degree `r`,
with nonzero constant term) by a unit `a` of `k` gives a label of degree `r`. -/
lemma IsLabel.scaleRoots (hc : IsLabel r c) : IsLabel r (c.scaleRoots a) := by
  obtain ⟨h_monic, h_sqfree, h_deg, h_coeff⟩ := hc
  refine ⟨(monic_scaleRoots_iff _).mpr h_monic, ?_, by simpa using h_deg, by simpa using h_coeff⟩
  -- `scaleRootsEquiv a` is a multiplicative isomorphism, so it preserves squarefreeness.
  refine (scaleRootsEquiv a).surjective.forall.mpr fun x hx ↦ (h_sqfree x ?_).map _
  rw [← map_dvd_iff (scaleRootsEquiv a), map_mul]
  exact hx

variable [Finite k]

/-- Let `q = Nat.card k ≡ 1 mod 9` (`h_nine`), `r = 3 ^ (e + 1)`, `ξ` a primitive `(q ^ r - 1)`-th
root of unity in `K` and `l` a prime. Then `ξ ^ l ^ a` has `r` distinct conjugates: its `q ^ i`-th
powers, `0 ≤ i < r`, are distinct. -/
lemma injOn_Iio_pow_card_pow_of_isPrimitiveRoot {ξ : K} {e l : ℕ} (a : ℕ)
    (h_nine : 9 ∣ Nat.card k - 1)
    (hξ : IsPrimitiveRoot ξ (Nat.card k ^ 3 ^ (e + 1) - 1)) (hl : Nat.Prime l) :
    (Set.Iio (3 ^ (e + 1))).InjOn fun i : ℕ ↦ (ξ ^ l ^ a) ^ Nat.card k ^ i := by
  exact hξ.injOn_Iio_pow_pow_prime_pow a one_lt_card
    (fun _ hr hdr ↦ ((Nat.prime_dvd_prime_iff_eq hr prime_three).mp (hr.dvd_of_dvd_pow hdr)) ▸
      dvd_trans (by decide) h_nine)
    (fun h2 ↦ absurd (prime_two.dvd_of_dvd_pow h2) (by decide)) hl

/-- Let T be faithful, let c be a label of degree r (monic squarefree, with nonzero constant term)
and let χ be a multiplicative character of k. Then Ξ_c(g)·χ(det g) = Ξ_{c'}(g) for g in GL_n(k), for
any n, where c' = `c.scaleRoots x_χ` has roots x_χ times those of c. Here Ξ_c = `labelChar T c` is
the parabolic-induction product of the τ_P over the irreducible factors P of c, and
x_χ = `charName T χ` ∈ kˣ. A case of the compatibility of Green's characters with twisting by
χ∘det. -/
lemma evalGL_labelChar_mul_det [Algebra k K]
    [DecidableEq n] (hc : IsLabel r c) (χ : MulChar k ℂ) (g : GL n k) :
    (labelChar T c).evalGL g * χ g.val.det =
      (labelChar T (c.scaleRoots (charName T χ))).evalGL g := by
  rw [evalGL_labelChar_eq T hc, evalGL_labelChar_eq T (hc.scaleRoots (charName T χ)), mul_comm]
  exact (T.toClassFunction_labelChar_scaleRoots (charName T χ) χ
    (fun x ↦ (thetaChar_charName T χ x).symm) hc.2.2.2 (IsAlgClosed.splits _) g).symm

end LabelTwist

end New
