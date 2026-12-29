module

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.Linter.Style
import TauCeti.FieldTheory.Finite.CharpolyMulLeft
import TauCeti.FieldTheory.Finite.Irreducible
public import TauCeti.NumberTheory.MulChar.ThetaChar.Basic
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
public import Lib.LocalGL.Green.FaithfulCharacter
public import Lib.LocalGL.Green.HallAlgebra
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.GreenTau.Basic
import Lib.General.NumberTheory.FrobeniusOrbits
import Lib.LocalGL.Green.CuspidalFunctions
import TauCeti.FieldTheory.Finite.Minpoly.Orbit

/-!
# Green's characters of GL_n over a finite field: θ_x, τ_P, labels and their degrees

This file studies Green's characters of `GL n k` over a finite field `k` that are attached to
squarefree polynomials. These characters live in `New.Hall k`, the complex-valued functions on
similarity classes of square matrices of all sizes, with parabolic induction as product. A faithful
character `T` of the algebraic closure `K` gives characters `θ_x = New.thetaChar T Q x`. For a label
`c`, they also give the product `Ξ_c = New.labelChar T c` of the `τ_P` over the irreducible factors
`P` of `c`. The file proves the symmetries of `θ_x`. It shows that the `τ_P` are cuspidal and
orthonormal and do not depend on the chosen root.

## Main definitions and results

* `New.thetaChar` raises a faithful character `T` of the algebraic closure to the power attached
  to an element `x` of the subfield with `Q` elements.
* `New.greenTau`, `New.labelChar`: the function `τ_P` of an irreducible `P`, and the product `Ξ_c`
  of the `τ_P` over the irreducible factors of `c`.
* `New.IsLabel`: labels of degree `r`, which are monic squarefree polynomials with nonzero constant
  term.
* `New.charName`: for `T` faithful, the isomorphism χ ↦ x_χ from the multiplicative characters of
  the finite field k onto k^×; its inverse sends a unit a to the restriction of θ_a to k.
* `New.rankInner_greenTau`: the `τ_P` are orthonormal.
* `New.labelChar_degree_bounds`: let `q = |k|`. Let `c` be a label of degree `r`
  (`New.IsLabel r c`), with `r = card n`. Let `Ξ = New.labelChar T c` on `GL n k`. Then the real
  part of `Ξ(1)` is non-negative. Also `Ξ(1) conj Ξ(1) / |GL n k|` is at least
  `(1 - r / q) / q ^ r`.

Notions from other files:
* `New.Hall.greenCuspidal`: The class function C_η = (β_η·μ) ∗ 𝟙: the pointwise product of the
  eigenvalue sum β_η with the inverse μ (`moebius`) of 𝟙 (for any F, `F.mulMoebius` is the pointwise
  product F·μ), multiplied in the induction product by the constant function 𝟙.
* `New.Hall.brauerLift`: The class function β_η sending an endomorphism to the sum of η over the
  roots in K of its characteristic polynomial, counted with multiplicity.
* `New.Hall.evalGL`: For a complex function F on similarity classes and an invertible matrix g in
  `GL n k`, indexed by a finite type n, the value of F at the class of the endomorphism of `n → k`
  given by g.
* `New.Hall.rankInner`: For n and complex functions F, H on similarity classes, the average over
  GL_n(k) of the conjugate of F times H.

## Relation to the literature

Known result: Green's characters of GL_n(F_q) and the parabolic-induction ring. Only cuspidal
characters and their products over squarefree polynomials are treated, named through a fixed
character of the algebraic closure, with cuspidality, orthonormality, independence of the chosen
root and a degree bound. Hall polynomials are not covered. Source: J. A. Green, The characters of
the finite general linear groups, Trans. AMS 80 (1955), Thms 2, 9, 12-14; for the ring on all
matrices, Z. Chen, arXiv 2408.06191, Prop. 3.2.

## References

* [Chen, *Hopf algebra and the duality operation for 𝔤𝔩_n(𝔽_q)* (Proposition 3.2)][chen2024]
* [Green, *The characters of the finite general linear groups* (Theorem 12, p. 439)][green1955]
* [Green, *The characters of the finite general linear groups* (Theorem 13, p. 439)][green1955]
* [Green, *The characters of the finite general linear groups* (Theorem 14, p. 443)][green1955]
-/

@[expose] public section

noncomputable section

namespace New

/-!
## Green's characters of squarefree polynomials and their idempotents

Choices are made with `Classical.epsilon`.
-/

section LabelDefs

open Polynomial UniqueFactorizationMonoid Hall Real Function

attribute [local instance low] Fintype.ofFinite

section

variable (k : Type*) [Field k] [Finite k]
  {K : Type*} [Field K] [Algebra k K] (T : MulChar K ℂ)
  {n : Type _} [Fintype n] [DecidableEq n]
  (Q r : ℕ) (P c : k[X]) (χ : MulChar k ℂ)

/-- The finite set of monic polynomials of degree r over the finite field k. -/
def monicsOfDegree : Finset k[X] := TauCeti.Polynomial.monicsOfDegree k r

variable {k}

/-- The character `θ_x = T ^ j` of `K`, where `j = T.thetaExponent (Q - 1) x`. -/
def thetaChar (x : K) : MulChar K ℂ := T.thetaChar (Q - 1) x

variable (K) in
/-- A chosen root of `P` in `K` (arbitrary if there is none). -/
def chosenRoot : K := Classical.epsilon fun x : K ↦ P.aeval x = 0

omit [Finite k] in
theorem aeval_chosenRoot {P : k[X]} {x : K} (hx : P.aeval x = 0) :
    P.aeval (chosenRoot K P) = 0 :=
  Classical.epsilon_spec (p := fun x : K ↦ P.aeval x = 0) ⟨x, hx⟩

omit [Finite k] in
theorem chosenRoot_X_sub_C (a : k) : chosenRoot K (X - C a) = algebraMap k K a := by
  have h_root : (X - C a).aeval (chosenRoot K (X - C a)) = 0 :=
    aeval_chosenRoot (x := algebraMap k K a) (by simp)
  simpa [sub_eq_zero] using h_root

/-- Green's class function `τ_P`: `(-1) ^ d` times the rank `d` part of `greenCuspidal k θ_x`,
where `d = deg P`, `x = chosenRoot K P` and `θ_x` is formed with `Q = |k| ^ d`. -/
def greenTau : Hall k :=
  (-1 : ℂ) ^ P.natDegree •
    (greenCuspidal k (thetaChar T (Nat.card k ^ P.natDegree) (chosenRoot K P))).rankPart
      P.natDegree

open scoped Classical in
/-- The multiplicative map c ↦ Ξ_c: the product, by parabolic induction, of τ_P over the monic
irreducible factors P of c with multiplicity; Ξ_0 = 0. -/
def labelChar : k[X] →* Hall k where
  toFun c := if c = 0 then 0 else ((normalizedFactors c).map (greenTau T)).prod
  map_one' := by simp
  map_mul' c d := by
    by_cases hc : c = 0
    · simp [hc]
    by_cases hd : d = 0
    · simp [hd]
    simp [hc, hd, normalizedFactors_mul hc hd]

/-- `c` is a label of degree `r`: a monic squarefree polynomial over `k` of degree `r` with nonzero
constant term. -/
def IsLabel : Prop := c.Monic ∧ Squarefree c ∧ c.natDegree = r ∧ c.coeff 0 ≠ 0

/-- The class function χ∘det on endomorphisms of every dimension, written through the constant
term of the characteristic polynomial. -/
def detChar : Hall k := fun c : SimClass k ↦ χ ((-1) ^ c.dim * c.charpoly.coeff 0)

open Matrix in
/-- The group of the invertible matrices `1 + v λ`, for a given row `λ = l` and all columns `v`. -/
def hyperplaneGroup {k r : Type*} [Field k] [Fintype r] [DecidableEq r]
    (l : r → k) : Subgroup (GL r k) where
  carrier := {s : GL r k | ∃ v : r → k, s.val = 1 + vecMulVec v l}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro s t ⟨v, hv⟩ ⟨v', hv'⟩
    refine ⟨v + s.val *ᵥ v', ?_⟩
    rw [Units.val_mul, hv', mul_add, mul_one, mul_vecMulVec, add_vecMulVec, ← add_assoc, ← hv]
  inv_mem' := by
    rintro s ⟨v, hv⟩
    refine ⟨-(s⁻¹.val *ᵥ v), ?_⟩
    rw [neg_vecMulVec, ← mul_vecMulVec, eq_add_neg_iff_add_eq, ← s.inv_mul, hv, mul_add, mul_one]

open scoped Classical in
/-- For a vector `l : n → k`, the element ∑ χ(det h)⁻¹ h of ℂ[GL_n(k)], summed over the invertible
h of the form 1 + u lᵀ with u a column vector. -/
def hyperplaneSum (l : n → k) : MonoidAlgebra ℂ (GL n k) :=
  groupAlgElem fun h : GL n k ↦
    if ∃ u : n → k, h.val = 1 + Matrix.vecMulVec u l then χ⁻¹ h.val.det else 0

variable (n)

open scoped Classical in
/-- The element e_c = ∑ (Ξ_c(1)/|G|)·conj Ξ_c(g)·g of ℂ[G], G = GL_n(k), Ξ_c formed with
`New.faithfulChar`, if c is a label of degree |n|; zero otherwise. -/
def labelIdem : MonoidAlgebra ℂ (GL n k) :=
  let Ξ := (labelChar (faithfulChar k) c).evalGL (n := n)
  if IsLabel (Fintype.card n) c then
    groupAlgElem fun g ↦ Ξ 1 / Nat.card (GL n k) * starRingEnd ℂ (Ξ g)
  else
    0

end

end LabelDefs

/-!
## The characters θ_x and the name x_χ of a character of k^×

Fix a multiplicative character `T : K → ℂ`. For x with x^(Q−1) = 1, `thetaChar T Q x` is the
character θ_x = T^e, where T(x) = exp(2πi/(Q−1))^e.

* `New.thetaChar_apply_pow`: the key symmetry, θ_x(z^m) = (T^a)(x) when T(z) = exp(2πi/N)^a and
  N = (Q − 1)m ≠ 0. It gives `New.thetaChar_mul` (θ_{xy} = θ_x θ_y on (Q−1)-th roots of unity) and
  `New.thetaChar_eq_apply_norm_pow` (the change from Q to Q^r is composition with a norm).
-/

section ThetaCharacters

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K] (T : MulChar K ℂ)
  {Q Q' m : ℕ} {x y z : K}

open Complex MulChar Finite Nat Units

/-- Let `T` be a multiplicative character of the field `K`, and let `θ_x = thetaChar T Q x` be the
character `T ^ j` of `K`, where `j = T.thetaExponent (Q - 1) x`.
Suppose `N ≠ 0`, `N = (Q − 1)m` and `x^{Q−1} = 1`. If `z ∈ K`
satisfies `T(z) = exp(2πi/N)^a`, then `θ_x(z^m) = T(x)^a`. -/
lemma thetaChar_apply_pow (hx : x ^ (Q - 1) = 1) {a N : ℕ} (hN : N ≠ 0)
    (hN_eq : N = (Q - 1) * m) (hTz : T z = exp (2 * Real.pi * I / N) ^ a) :
    thetaChar T Q x (z ^ m) = (T ^ a) x :=
  T.thetaChar_apply_pow hx hN hN_eq hTz

/-- Let Q ≥ 2 and let x, y, z in K satisfy x^(Q−1) = y^(Q−1) = z^(Q−1) = 1. Then
θ_{xy}(z) = θ_x(z)·θ_y(z), where all three characters are formed with Q. -/
lemma thetaChar_mul (hQ : 2 ≤ Q) (hx : x ^ (Q - 1) = 1) (hy : y ^ (Q - 1) = 1)
    (hz : z ^ (Q - 1) = 1) :
    thetaChar T Q (x * y) z = thetaChar T Q x z * thetaChar T Q y z :=
  T.thetaChar_mul (sub_ne_zero_of_lt hQ) hx hy hz

/-- Change of Q. Let `T` be a multiplicative character of the field `K`, and let θ_x, formed with
Q, be the character T^j of `K` with j = `T.thetaExponent (Q - 1) x`.
Let Q ≥ 2, Q' = Q^r ≥ 2, x^(Q−1) = 1, y = x^a and z^(Q'−1) = 1. Then θ_y(z), formed with Q', equals
θ_x(z^(1 + Q + … + Q^(r−1)))^a, formed with Q; the power of z is its norm from the field with Q'
elements to the field with Q elements. -/
lemma thetaChar_eq_apply_norm_pow (hQ : 2 ≤ Q) (hx : x ^ (Q - 1) = 1) {r a : ℕ} (hQ' : 2 ≤ Q')
    (hr : Q' = Q ^ r) (hxy : x ^ a = y) (hz : z ^ (Q' - 1) = 1) :
    thetaChar T Q' y z = thetaChar T Q x (z ^ ∑ i ∈ Finset.range r, Q ^ i) ^ a := by
  subst hr hxy
  exact T.thetaChar_eq_apply_norm_pow hQ (by rintro rfl; lia) a hx hz

variable [IsFaithfulMulChar K T]

/-- Let `T` be faithful (`New.IsFaithfulMulChar`) and `a` a unit of the finite field `k`. If θ_a,
formed with Q = |k|, is trivial on the units of `k`, then `a = 1`. -/
lemma eq_one_of_thetaChar_algebraMap_eq_one {a : kˣ}
    (h_theta_one :
      ∀ y : kˣ, thetaChar T (Nat.card k) (algebraMap k K a) (algebraMap k K y) = 1) :
    a = 1 := by
  set e := T.thetaExponent (Nat.card k - 1) (algebraMap k K a)
  have hTa := T.apply_eq_exp_pow_thetaExponent (sub_ne_zero_of_lt one_lt_card)
    (algebraMap_pow_card_pred_eq_one a)
  have h_one {x : k} (hx : T (algebraMap k K x) = 1) : x = 1 := by
    simpa [map_eq_one_iff T IsFaithfulMulChar.injective] using hx
  -- `T y ^ e = 1` gives `y ^ e = 1` for all units `y`, so the order of the cyclic group `kˣ`
  -- divides `e`.
  have h_pow (y : kˣ) : y ^ e = 1 := by
    have hy : T ((Units.map (algebraMap k K : k →* K) y : Kˣ) : K) ^ e = 1 := by
      rw [← pow_apply_coe, ← T.thetaChar_def]
      exact h_theta_one y
    have hy_pow : T (algebraMap k K ↑(y ^ e)) = 1 := by simpa using hy
    exact val_eq_one.mp (h_one hy_pow)
  have h_dvd : Nat.card k - 1 ∣ e := by
    rw [← card_units, ← IsCyclic.exponent_eq_card]
    exact Monoid.exponent_dvd_of_forall_pow_eq_one h_pow
  -- Hence `T a`, the `e`-th power of a root of unity of that order, is `1`.
  have h_prim :
      IsPrimitiveRoot (exp (2 * Real.pi * I / (Nat.card k - 1 : ℕ))) (Nat.card k - 1) :=
    isPrimitiveRoot_exp _ (sub_ne_zero_of_lt one_lt_card)
  rw [(h_prim.pow_eq_one_iff_dvd e).mpr h_dvd] at hTa
  exact val_eq_one.mp (h_one hTa)

/-- For `T` faithful (`New.IsFaithfulMulChar`), the group isomorphism χ ↦ x_χ from the
multiplicative characters of `k` to `kˣ`, inverse to a ↦ θ_a restricted to `k`, with θ_a formed
with Q = |k|. -/
noncomputable def charName : MulChar k ℂ ≃* kˣ :=
  -- `R a` is the restriction of θ_a to `k`.
  let R : kˣ →* MulChar k ℂ :=
    MonoidHom.mk'
      (fun a ↦ ⟨(thetaChar T (Nat.card k) (algebraMap k K a)).toMonoidHom.comp (algebraMap k K),
        by simp⟩)
      (fun a b ↦ MulChar.ext fun y ↦ by
        -- At `y`, this is θ_{ab} = θ_a θ_b on the (|k| - 1)-th roots of unity.
        change thetaChar T (Nat.card k) (algebraMap k K ↑(a * b)) (algebraMap k K y) =
          thetaChar T (Nat.card k) (algebraMap k K a) (algebraMap k K y) *
            thetaChar T (Nat.card k) (algebraMap k K b) (algebraMap k K y)
        simp [thetaChar_mul T one_lt_card, algebraMap_pow_card_pred_eq_one])
  MulEquiv.symm
    (MulEquiv.ofBijective R (by
      -- `R` is injective, and `kˣ` has as many elements as its character group.
      have h_inj : Function.Injective R :=
        (injective_iff_map_eq_one R).mpr fun a ha ↦
          eq_one_of_thetaChar_algebraMap_eq_one T fun y ↦
            -- `R a y` is by definition the value of θ_a at `y`.
            (DFunLike.congr_fun ha (y : k)).trans (MulChar.one_apply_coe y)
      exact h_inj.bijective_of_nat_card_le (card_eq_card_units_of_hasEnoughRootsOfUnity k ℂ).le))

/-- Let `T` be faithful (`K` algebraically closed, `T : K → ℂ` injective), and let θ_a = T^j
(j = `MulChar.thetaExponent`) be formed with Q = |k|. Let x_χ = `charName T χ` ∈ kˣ be the element
attached to a multiplicative character χ of `k` by inverting the isomorphism a ↦ θ_a restricted to
`k`. Then θ_{x_χ}(y) = χ(y) for all y ∈ k, so every χ is the restriction of θ_{x_χ} to `k`. -/
lemma thetaChar_charName (χ : MulChar k ℂ) (y : k) :
    thetaChar T (Nat.card k) (algebraMap k K (charName T χ)) (algebraMap k K y) = χ y := by
  exact DFunLike.congr_fun ((charName T).symm_apply_apply χ) y

variable {T}

lemma charName_pow_eq_one {χ : MulChar k ℂ} {M : ℕ} (hχ : χ ^ M = 1) :
    (charName T χ).val ^ M = (1 : k) := by
  simp [← val_pow_eq_pow_val, ← map_pow, hχ]

end ThetaCharacters

/-!
## Green's functions τ_P: cuspidality, orthonormality, independence of the root

Up to the sign `(-1)^d`, `τ_P` is the part of rank `d = deg P` of `New.Hall.greenCuspidal k θ_x`.
Here `x` is a chosen root of `P` in `K` and `Q = |k|^d`. `rankPart d` keeps rank `d`, and
`rankInner d` is the inner product on `GL_d(k)`.
-/

section GreenTau

open Polynomial Hall IsAlgClosed FiniteField LinearMap Finset minpoly Multiset Module
  UniqueFactorizationMonoid ComplexConjugate AdjoinRoot

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K] {T : MulChar K ℂ} {P : k[X]}

/-- Let `T : K → ℂ` be any multiplicative character of a field `K` over the finite field `k`. For
`P` monic and irreducible over `k`, the label character `labelChar T P` (the parabolic-induction
product of Green's class functions over the monic irreducible factors) is the single function
`τ_P = greenTau T P`. -/
@[simp]
lemma labelChar_eq_greenTau (T : MulChar K ℂ) (hP : Irreducible P) (hP_monic : P.Monic) :
    labelChar T P = greenTau T P := by
  classical
  simp [labelChar, normalizedFactors_irreducible hP, hP_monic.normalize_eq_self, hP.ne_zero]

/-- Let `T` be any multiplicative character of the field `K` over `k`, and let P be any polynomial
over `k`, of degree d. Green's class function τ_P is (−1)^d times the rank d part of
`greenCuspidal k θ_x`, where x = `chosenRoot K P` and θ_x = T^j (j = `MulChar.thetaExponent`) is
formed with Q = |k|^d. Then τ_P is cuspidal: its mean over block triangular matrices with given
diagonal blocks vanishes whenever both blocks have nonzero dimension.

This is the cuspidality assertion in the theorem of Green and Deligne–Lusztig on characters of GL_n
over a finite field attached to the Coxeter torus, for τ_P defined by Green's formula.
Irreducibility is not stated here. -/
lemma isCuspidal_greenTau : (greenTau T P).IsCuspidal := by
  -- In rank `P.natDegree` it is a multiple of the cuspidal `greenCuspidal`, in other ranks zero.
  intro a
  simp_intro b ha hb [blockAverage, greenTau]
  split
  · simpa [blockAverage] using isCuspidal_greenCuspidal _ a b ha hb
  · simp

lemma greenTau_eq_zero_of_dim_ne (c : SimClass k) (hc : c.dim ≠ P.natDegree) :
    greenTau T P c = 0 := by
  simp [hc, greenTau]

/-- If the endomorphism σ of L is y ↦ y^(q^i) with q = |k|, then the roots of σP in the
algebraically closed field K are the q^i-th powers of the roots of P, with multiplicity. -/
lemma aroots_map_frobenius_pow [IsAlgClosed K] {L : Type*} [Field L] [Algebra L K] {i : ℕ}
    (σ : L →+* L) (hσ : ∀ y : L, σ y = y ^ Nat.card k ^ i) (P : L[X]) :
    (P.map σ).aroots K = (P.aroots K).map fun z : K ↦ z ^ Nat.card k ^ i := by
  -- Apply `Splits.roots_map` to the `i`-th power of the Frobenius map of `K`, which extends `σ`.
  let h_fintype : Fintype k := Fintype.ofFinite k
  have h_map : (P.map σ).map (algebraMap L K) =
      (P.map (algebraMap L K)).map (frobeniusAlgHom k K ^ i).toRingHom := by
    aesop (add simp coe_frobeniusAlgHom)
  rw [aroots_def, aroots_def, h_map, (splits _).roots_map]
  exact Multiset.map_congr rfl fun y _ ↦ by simp [coe_frobeniusAlgHom]

/-- A root `x` of an irreducible `P` with `P(0) ≠ 0` is a `(Q - 1)`-th root of unity, where
`Q = |k| ^ deg P ≥ 2`. -/
lemma root_pow_card_pow_pred_eq_one (hP : Irreducible P) (hP_coeff : P.coeff 0 ≠ 0) {x : K}
    (hx : P.aeval x = 0) :
    x ^ (Nat.card k ^ P.natDegree - 1) = 1 ∧ 2 ≤ Nat.card k ^ P.natDegree := by
  have hQ : 2 ≤ Nat.card k ^ P.natDegree := Nat.one_lt_pow hP.natDegree_pos.ne' Finite.one_lt_card
  exact ⟨hP.pow_card_pow_natDegree_sub_one_eq_one hx hP_coeff, hQ⟩

/-- For `a ≠ 0`, in rank `deg P` (`rankPart` keeps the values on classes of dimension `deg P` and is
zero elsewhere), replacing the root `x` by `x ^ a` in `θ_x` has the same effect on
`New.Hall.greenCuspidal` as composing `θ_x` with the `a`-th power map. -/
lemma rankPart_greenCuspidal_pow (hP : Irreducible P) (hP_coeff : P.coeff 0 ≠ 0) {x : K}
    (hx : P.aeval x = 0) {a : ℕ} [NeZero a] :
    let d := P.natDegree
    (greenCuspidal k (thetaChar T (Nat.card k ^ d) (x ^ a))).rankPart d =
      (greenCuspidal k fun z : K ↦ thetaChar T (Nat.card k ^ d) x (z ^ a)).rankPart d := by
  obtain ⟨hx_pow, _⟩ := root_pow_card_pow_pred_eq_one hP hP_coeff hx
  apply hallEquiv.injective
  rw [hallEquiv_rankPart_greenCuspidal, hallEquiv_rankPart_greenCuspidal]
  exact TauCeti.HallAlgebra.rankPart_greenCuspidal_thetaChar_pow T
    hP.natDegree_pos.ne' hx_pow (NeZero.ne a)

variable [IsFaithfulMulChar K T]

/-- For irreducible `P` with `P.coeff 0 ≠ 0`, any root `x` of `P` may replace the chosen one in the
definition of `greenTau T P`.

This is a case of Green's independence of the cuspidal character from the chosen root, with the
class function defined by Green's formula rather than by Deligne–Lusztig induction. -/
lemma greenTau_eq (hP : Irreducible P) (h0 : P.coeff 0 ≠ 0) {x : K} (hx : P.aeval x = 0) :
    greenTau T P = (-1 : ℂ) ^ P.natDegree •
      (greenCuspidal k (thetaChar T (Nat.card k ^ P.natDegree) x)).rankPart P.natDegree := by
  -- The chosen root is a Frobenius conjugate `x ^ Nat.card k ^ i` of `x`, and Frobenius permutes
  -- the eigenvalues over which `brauerLift` sums.
  obtain ⟨i, -, hi⟩ : ∃ i < P.natDegree, x ^ Nat.card k ^ i = chosenRoot K P :=
    exists_pow_card_pow_eq_of_root hP hx (aeval_chosenRoot hx)
  have h_roots (c : SimClass k) :
      (c.charpoly.aroots K).map (fun z : K ↦ z ^ Nat.card k ^ i) = c.charpoly.aroots K := by
    let h_fintype : Fintype k := Fintype.ofFinite k
    rw [← aroots_map_frobenius_pow (.id k) (by simp [pow_card_pow]), c.charpoly.map_id]
  have h_brauer (η : K → ℂ) :
      brauerLift k (fun z : K ↦ η (z ^ Nat.card k ^ i)) = brauerLift k η := by
    funext c
    simpa [brauerLift] using congrArg (fun s ↦ (s.map η).sum) (h_roots c)
  simp_rw [greenTau, ← hi, rankPart_greenCuspidal_pow hP h0 hx, greenCuspidal, h_brauer]

open scoped Classical in
/-- Orthogonality of the multiplicative characters of a finite field `L`: the mean over `Lˣ` of
`conj χ · ξ` is `1` if `χ = ξ` and `0` otherwise. -/
private lemma finMean_conj_mul_eq_ite {L : Type*} [Field L] [Finite L] (χ ξ : MulChar L ℂ) :
    finMean (fun z : Lˣ ↦ conj (χ z) * ξ z) = if χ = ξ then 1 else 0 := by
  -- the sum over `Lˣ` of the character `χ⁻¹ ξ` is `|Lˣ|` if it is trivial and `0` otherwise
  let h_fintype : Fintype Lˣ := Fintype.ofFinite Lˣ
  have h_sum : ∑ z : Lˣ, ((χ⁻¹ * ξ).comp (Units.coeHom L)) z =
      ((if (χ⁻¹ * ξ).comp (Units.coeHom L) = 1 then Fintype.card Lˣ else 0 : ℕ) : ℂ) :=
    sum_hom_units ((χ⁻¹ * ξ).comp (Units.coeHom L))
  simpa [finMean_eq, field, ← χ.star_apply', ← inv_mul_eq_one (a := χ), Units.val_inj,
    MulChar.ext_iff, MonoidHom.ext_iff] using h_sum

open scoped Classical in
/-- Let `x` be a root of a monic irreducible `P` and let `S` be monic irreducible. Then `x` is a
root of `S`, and then a simple one, exactly when `P = S`: its multiplicity among the roots of `S`
in `K` is `1` if `P = S` and `0` otherwise. -/
private lemma count_aroots_eq_ite {S : k[X]} (hP : Irreducible P) (hm : P.Monic) {x : K}
    (hx : P.aeval x = 0) (hS : Irreducible S) (hSm : S.Monic) :
    (count x (S.aroots K) : ℂ) = if P = S then 1 else 0 := by
  have h_nodup : (S.aroots K).Nodup := nodup_roots (PerfectField.separable_of_irreducible hS).map
  have h_mem_iff : x ∈ S.aroots K ↔ P = S := by
    rw [mem_aroots, eq_of_irreducible_of_monic hP hx hm]
    simp [hS.ne_zero, eq_comm, eq_iff_aeval_eq_zero, hS, hSm]
  rw [count_eq_of_nodup h_nodup]
  simp [h_mem_iff]

open scoped Classical in
/-- Let `T` be a faithful multiplicative character of the algebraically closed field `K ⊇ k`
(`IsFaithfulMulChar`), let `L` be a finite field extension of `k` embedded in `K`, and let `P` and
`S` be monic irreducible polynomials over `k` with `S.coeff 0 ≠ 0` and `S.natDegree = finrank k L`.
Let `χ` and `ξ` be multiplicative characters of `L` whose names `charName T χ` and `charName T ξ`
map into `K` as roots of `P` and `S`, and suppose that for every multiplicative character `η` of
`L`, the mean over `z : Lˣ` of `conj (χ z) * η z` is `1` if
`algebraMap L K (charName T χ).val = algebraMap L K (charName T η).val` and `0` otherwise. Writing
`θ = thetaChar T (Nat.card L) (algebraMap L K (charName T χ).val)`, the rank-`finrank k L` inner
product of `(-1 : ℂ) ^ finrank k L • rankPart (finrank k L) (greenCuspidal k θ)` with
`greenTau T S` is `1` if `P = S` and `0` otherwise. -/
private lemma rankInner_greenTau_eq_ite_of_roots {L : Type*} [Field L] [Finite L] [Algebra k L]
    [Algebra L K] [IsScalarTower k L K] {S : k[X]} (hP : Irreducible P) (hm : P.Monic)
    (hS : Irreducible S) (hS0 : S.coeff 0 ≠ 0) (hSm : S.Monic)
    (hS_deg : S.natDegree = finrank k L) {χ ξ : MulChar L ℂ}
    (hχ : P.aeval (algebraMap L K (charName T χ).val) = 0)
    (hξ : S.aeval (algebraMap L K (charName T ξ).val) = 0)
    (h_orth : ∀ η : MulChar L ℂ, finMean (fun z : Lˣ ↦ conj (χ z) * η z) =
      if algebraMap L K (charName T χ).val = algebraMap L K (charName T η).val then 1 else 0) :
    rankInner (finrank k L)
        ((-1 : ℂ) ^ finrank k L • rankPart (finrank k L)
          (greenCuspidal k (thetaChar T (Nat.card L) (algebraMap L K (charName T χ).val))))
        (greenTau T S) =
      if P = S then 1 else 0 := by
  let j (η : MulChar L ℂ) : K := algebraMap L K (charName T η).val
  let θ (η : MulChar L ℂ) : MulChar K ℂ := thetaChar T (Nat.card L) (j η)
  let := Fintype.ofFinite k
  let := Fintype.ofFinite Lˣ
  -- Count the Frobenius conjugates of `j ξ` equal to `j χ`.
  rw [← count_aroots_eq_ite hP hm hχ hS hSm, greenTau_eq hS hS0 hξ]
  -- The two signs `(-1) ^ deg P` cancel.
  have h_left :
      rankInner (finrank k L)
          ((-1 : ℂ) ^ finrank k L • rankPart (finrank k L) (greenCuspidal k (θ χ)))
          ((-1 : ℂ) ^ S.natDegree • rankPart S.natDegree
            (greenCuspidal k (thetaChar T (Nat.card k ^ S.natDegree) (j ξ)))) =
        rankInner (finrank k L) (greenCuspidal k (θ χ))
          (greenCuspidal k (θ ξ)) := by
    have h_sign : (-1 : ℂ) ^ finrank k L * (-1) ^ finrank k L = 1 := by simp [← mul_pow]
    simp [-Nat.card_eq_fintype_card, hS_deg, ← natCard_eq_pow_finrank, rankInner, θ, ← mul_assoc,
      mul_right_comm ((-1 : ℂ) ^ finrank k L) _ ((-1 : ℂ) ^ finrank k L), h_sign]
  -- The torus formula pairs the characters over the Frobenius orbit.
  rw [h_left, rankInner_eq_tauCeti, hallEquiv_greenCuspidal, hallEquiv_greenCuspidal,
    TauCeti.HallAlgebra.rankInner_greenCuspidal_greenCuspidal _ (IsScalarTower.toAlgHom k L K)]
  simp_rw [Fintype.expect_eq_sum_div_card, ← finMean_eq]
  -- On `Lˣ`, `θ χ` and `θ ξ` restrict to `χ` and `ξ`. Thus `h_orth` counts precisely the
  -- Frobenius conjugates of `j ξ` equal to `j χ`.
  simp [-Nat.card_eq_fintype_card, aroots_eq_frobenius_orbit hS hξ, hS_deg, h_orth, j, θ, mul_sum,
    ← range_val, finMean_sum, ← ξ.pow_apply_coe, count_map, thetaChar_charName,
    Finset.card_def, Finset.filter_val]

open scoped Classical in
/-- Let `L` be a finite extension of `k` embedded in `K`, and let `χ` be a nontrivial multiplicative
character of `L` (`χ ≠ 1`). Writing `θ = thetaChar T (Nat.card L) (algebraMap L K (charName T χ))`,
the rank-`finrank k L` inner product of `greenCuspidal k θ` with `constOne` vanishes. -/
private lemma rankInner_greenCuspidal_constOne_eq_zero {L : Type*} [Field L] [Finite L]
    [Algebra k L] [Algebra L K] [IsScalarTower k L K] {χ : MulChar L ℂ} (hχ_ne : χ ≠ 1) :
    rankInner (finrank k L)
      (greenCuspidal k (thetaChar T (Nat.card L) (algebraMap L K (charName T χ).val)))
      constOne = 0 := by
  have h_mean : finMean (fun z : Lˣ ↦ conj (χ z)) = 0 := by
    simpa [hχ_ne] using finMean_conj_mul_eq_ite χ 1
  let := Fintype.ofFinite k
  let := Fintype.ofFinite Lˣ
  rw [rankInner_eq_tauCeti, hallEquiv_greenCuspidal, hallEquiv_constOne,
    TauCeti.HallAlgebra.rankInner_greenCuspidal_constOne _ (IsScalarTower.toAlgHom k L K)]
  -- By `thetaChar_charName`, the torus character restricts to `χ` on `Lˣ`, so their
  -- conjugates have the same mean.
  simpa [-Nat.card_eq_fintype_card, Fintype.expect_eq_sum_div_card, finMean_eq,
    thetaChar_charName] using h_mean

open scoped Classical in
/-- Let `T` be a faithful multiplicative character of the algebraically closed field `K ⊇ k`
(`IsFaithfulMulChar`), and let `P` be monic irreducible with `P(0) ≠ 0`. Let `τ_P = greenTau T P` be
Green's class function: `(-1)^d` times the rank `d = deg P` part of `greenCuspidal k θ_x`, where `x`
is a chosen root of `P` in `K`. (a) For `S` monic irreducible with `S(0) ≠ 0`, the inner product of
`τ_P` and `τ_S` on `GL_{deg P}(k)` (the mean over the group of conj τ_P · τ_S) is `1` if `P = S` and
`0` otherwise. (b) If `P(1) ≠ 0`, then `New.Hall.skew` of `τ_P` against the constant function `1` in
rank `deg P` vanishes: for every class `a`, the average over `b ∈ GL_{deg P}(k)` of conj `τ_P(b)`
times the block average of `1` at `(a, b)` is zero. Here `1` is `constOne`, and its block average is
its mean over block triangular matrices with diagonal blocks `a`, `b`. -/
lemma rankInner_greenTau (hP : Irreducible P) (h0 : P.coeff 0 ≠ 0) (hm : P.Monic) :
    -- (a)
    (∀ S : k[X], Irreducible S → S.Monic → S.coeff 0 ≠ 0 →
      rankInner P.natDegree (greenTau T P) (greenTau T S) = if P = S then 1 else 0) ∧
    -- (b)
    (P.eval 1 ≠ 0 → skew P.natDegree (greenTau T P) constOne = 0) := by
  -- Let `L` have degree `deg P` over `k`. An irreducible `S` of that degree with `S.coeff 0 ≠ 0`
  -- has a root `j ξ`, for `ξ` a character of `L`, and the torus formulas turn the two
  -- pairings into means over `Lˣ`.
  have h_deg_ne : NeZero P.natDegree := .of_pos hP.natDegree_pos
  let L : Type := Extension k (ringChar k) P.natDegree
  let alg_LK : Algebra L K := (lift : L →ₐ[k] K).toAlgebra
  have h_deg : P.natDegree = finrank k L := (finrank_extension ..).symm
  let j (χ : MulChar L ℂ) : K := algebraMap L K (charName T χ).val
  have h_root {S : k[X]} (hS : Irreducible S) (hS0 : S.coeff 0 ≠ 0)
      (hS_deg : S.natDegree = finrank k L) : ∃ ξ : MulChar L ℂ, S.aeval (j ξ) = 0 := by
    obtain ⟨y, hy⟩ : ∃ y : L, S.aeval y = 0 :=
      hS.exists_aeval_eq_zero_of_natDegree_dvd_finrank hS_deg.dvd
    have hy0 : y ≠ 0 := fun h ↦ hS0 (by simpa [h, aeval_def] using hy)
    exact ⟨(charName T).symm (.mk0 _ hy0), by simp [j, hy]⟩
  obtain ⟨χ, hχ⟩ := h_root hP h0 h_deg
  -- Orthogonality of the characters of `Lˣ`.
  have h_orth (ξ : MulChar L ℂ) :
      finMean (fun z : Lˣ ↦ conj (χ z) * ξ z) = if j χ = j ξ then 1 else 0 := by
    have h_j_iff : j χ = j ξ ↔ χ = ξ := by
      simp only [j, (algebraMap L K).injective.eq_iff, Units.val_inj, EmbeddingLike.apply_eq_iff_eq]
    simp only [finMean_conj_mul_eq_ite, h_j_iff]
  rw [greenTau_eq hP h0 hχ, h_deg, ← natCard_eq_pow_finrank]
  refine ⟨fun S hS hSm hS0 ↦ ?_, fun h1 ↦ ?_⟩
  · obtain hS_deg | hS_deg := ne_or_eq S.natDegree (finrank k L)
    · -- `greenTau T S` lives in another rank.
      simp [ne_of_apply_ne natDegree (h_deg.trans_ne hS_deg.symm), hS_deg.symm, greenTau, rankInner]
    obtain ⟨ξ, hξ⟩ := h_root hS hS0 hS_deg
    exact rankInner_greenTau_eq_ite_of_roots hP hm hS hS0 hSm hS_deg hχ hξ h_orth
  · -- `χ` is not trivial since `P` does not vanish at `1`, and `skew` pairs with the block
    -- averages of `constOne`, which are `constOne`.
    have hχ_ne : χ ≠ 1 := fun h_eq ↦ h1 (by simpa [h_eq, j, aeval_def] using hχ)
    simpa [skew, blockAverage, Hall.ext_iff, rankInner] using
      rankInner_greenCuspidal_constOne_eq_zero (L := L) hχ_ne

end GreenTau

/-!
## Lower bound for the degrees of Green's characters

Idea: pair with the indicator function of the identity maps times `moebius`. Each factor
`New.greenTau T P` multiplies the pairing by `(-1) ^ d / (q ^ d - 1)`, with `d = deg P` and
`q = |k|`, by `mulMoebius_greenCuspidal_one_mul`.
-/

section LabelDegree

open Module Matrix Finset Complex Hall Fintype ComplexOrder LinearMap GeneralLinearGroup

variable {k n : Type*} {r : ℕ}
  (K : Type*) [Field k] [Field K] [Algebra k K]
  {T : MulChar K ℂ} [IsFaithfulMulChar K T] [Fintype n] {c : Polynomial k}

/-- Induction on labels: start from `1` and multiply by monic irreducible polynomials other than
`X`. -/
@[elab_as_elim]
lemma IsLabel.induction_irreducible_mul [IsAlgClosed K] {p : ℕ → Polynomial k → Prop}
    (hc : IsLabel r c) (h_one : p 0 1)
    (h_step : ∀ (P : Polynomial k) (r : ℕ) (c : Polynomial k) (ξ : K), P.Monic → Irreducible P →
      P.coeff 0 ≠ 0 → P.aeval ξ = 0 → p r c →
      p (P.natDegree + r) (P * c)) :
    p r c := by
  -- Strong induction on the degree: split off a monic irreducible factor.
  induction r using Nat.strongRec generalizing c with
  | ind r ih =>
    obtain ⟨h_monic, h_sqfree, rfl, h_coeff⟩ := hc
    by_cases h_unit : IsUnit c
    · simpa [h_monic.isUnit_iff.1 h_unit] using h_one
    obtain ⟨P, hP_monic, hP_irred, c, rfl⟩ := c.exists_monic_irreducible_factor h_unit
    obtain ⟨ξ, hξ⟩ := IsAlgClosed.exists_aeval_eq_zero K P hP_irred.degree_pos.ne'
    have hc_monic : c.Monic := hP_monic.of_mul_monic_left h_monic
    rw [Polynomial.mul_coeff_zero, mul_ne_zero_iff] at h_coeff
    rw [hP_monic.natDegree_mul hc_monic] at ih ⊢
    exact h_step P _ c ξ hP_monic hP_irred h_coeff.left hξ
      (ih _ (Nat.lt_add_of_pos_left hP_irred.natDegree_pos)
        ⟨hc_monic, h_sqfree.of_mul_right, rfl, h_coeff.right⟩)

variable [Finite k]

/-- A label stays a label over an extension field, as a finite field is perfect. -/
lemma IsLabel.map (hc : IsLabel r c) : IsLabel r (c.map (algebraMap k K)) := by
  obtain ⟨h_monic, h_sqfree, _, _⟩ := hc
  have h_sep : c.Separable := PerfectField.separable_iff_squarefree.mpr h_sqfree
  exact ⟨h_monic.map _, h_sep.map.squarefree, by simpa, by simpa⟩

/-- For a real number q > 1 and m : ℕ, (q - m) q^m ∏_{i<m} q^i ≤ q ∏_{i<m} (q^(i+1) - 1). Divided by
q^(m+1) ∏_{i<m} q^i, this says that ∏_{i<m} (1 - q^(-(i+1))) is at least 1 - m/q. -/
lemma _root_.sub_mul_pow_mul_prod_le_mul_prod {q : ℝ} (hq : 1 < q) (m : ℕ) :
    (q - m) * q ^ m * ∏ i ∈ Finset.range m, q ^ i ≤
      q * ∏ i ∈ Finset.range m, (q ^ (i + 1) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    -- One more factor on each side; it suffices that `q - m ≤ q ^ (m + 1)`.
    have h_factor_nonneg : 0 ≤ q ^ (m + 1) - 1 := sub_nonneg.2 (one_le_pow₀ hq.le)
    have h_key : (q - (m + 1)) * q ^ (m + 1) ≤ (q - m) * (q ^ (m + 1) - 1) := by
      linarith only [le_self_pow₀ hq.le m.add_one_ne_zero, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    push_cast [Finset.prod_range_succ]
    calc (q - (m + 1)) * q ^ (m + 1) * ((∏ i ∈ Finset.range m, q ^ i) * q ^ m)
        ≤ (q - m) * (q ^ (m + 1) - 1) * ((∏ i ∈ Finset.range m, q ^ i) * q ^ m) := by gcongr
      _ = (q - m) * q ^ m * (∏ i ∈ Finset.range m, q ^ i) * (q ^ (m + 1) - 1) := by ring
      _ ≤ q * (∏ i ∈ Finset.range m, (q ^ (i + 1) - 1)) * (q ^ (m + 1) - 1) := by gcongr
      _ = q * ((∏ i ∈ Finset.range m, (q ^ (i + 1) - 1)) * (q ^ (m + 1) - 1)) := by ring

variable (k) in
/-- The power basis of `k` over itself with generator `1`. -/
private def powerBasisOne : PowerBasis k k := ⟨1, 1, .singleton (Fin 1) k, by simp⟩

variable (k) in
open Classical in
/-- The indicator function of the classes of identity maps, in every dimension: for a class `c`,
`c.out.2` is a chosen endomorphism in it. -/
private def identityIndicator : Hall k := fun c : SimClass k ↦ if ∀ x, c.out.2 x = x then 1 else 0

/-- The pointwise product `mulMoebius` with `moebius` of Green's cuspidal function
`greenCuspidal k η` at the identity of `Fin d → k`, times `q ^ d - 1` with `q = |k|`, is `η 1` times
the order of `GL_d(k)`. This is `mulMoebius_greenCuspidal_lsmul` at the generator `1`. -/
private lemma mulMoebius_greenCuspidal_one_mul (d : ℕ) [NeZero d] (η : K → ℂ) :
    (greenCuspidal k η).mulMoebius (simClassOf (1 : End k (Fin d → k))) * (Nat.card k ^ d - 1) =
      η 1 * Nat.card (End k (Fin d → k))ˣ := by
  have h := mulMoebius_greenCuspidal_lsmul (V := Fin d → k) (powerBasisOne k) η
  simp [minpoly.eq_X_sub_C'] at h
  simpa [powerBasisOne, Nat.card_fun, ← Nat.card_congr (generalLinearEquiv ..).toEquiv] using h

omit [IsFaithfulMulChar K T] in
/-- Let `δ` be the indicator function of the identity classes and `q = |k|`. Pairing with
`δ.mulMoebius`, a factor `τ_P` of degree `d = deg P` in front of `F` multiplies the pairing by
`(-1) ^ d / (q ^ d - 1)`. -/
private lemma rankInner_greenTau_mul_mulMoebius (P : Polynomial k) (hP : Irreducible P) (m : ℕ)
    (F : Hall k) :
    rankInner (P.natDegree + m) (greenTau T P * F) (identityIndicator k).mulMoebius *
        (Nat.card k ^ P.natDegree - 1 : ℕ) =
      (-1) ^ P.natDegree * rankInner m F (identityIndicator k).mulMoebius := by
  classical
  have h_deg_ne : NeZero P.natDegree := .of_pos hP.natDegree_pos
  have h_mulMu_one (η : K → ℂ) :
      (greenCuspidal k η).mulMoebius (simClassOf (1 : End k (Fin P.natDegree → k))) *
          (Nat.card k ^ P.natDegree - 1) =
        η 1 * Nat.card (End k (Fin P.natDegree → k))ˣ :=
    mulMoebius_greenCuspidal_one_mul K P.natDegree η
  -- Move `τ_P` to the other side of the pairing by adjunction. Conjugating turns the conjugates in
  -- `rankInner` into plain values; on both sides only the identity classes contribute.
  rw [rankInner_mul_eq_rankInner_skew greenTau_eq_zero_of_dim_ne, ← star_inj]
  set one : SimClass k := simClassOf (1 : End k (Fin P.natDegree → k))
  set one_m : SimClass k := simClassOf (1 : End k (Fin m → k))
  have h_theta_one :
      greenCuspidal k (thetaChar T (Nat.card k ^ P.natDegree) (chosenRoot K P)) one *
          moebius one * ((Nat.card k : ℂ) ^ P.natDegree - 1) =
        Fintype.card (End k (Fin P.natDegree → k))ˣ := by
    simpa using h_mulMu_one (thetaChar T (Nat.card k ^ P.natDegree) (chosenRoot K P))
  simp [identityIndicator, skew, greenTau, field, ite_div, ite_and, forall_and,
    LinearMap.ext_iff (M := _ × _), rankInner, finMean, finsum_eq_sum_of_fintype,
    simClassOf_out_eq_one_iff]
  -- The goal now reads `F(1) C(1) μ(1) μ'(1) (q ^ d - 1) = F(1) μ'(1) |GL_d|`, where `C` is
  -- `greenCuspidal k θ_x` and `μ`, `μ'` are `moebius` at the identities of rank `d`, `m`.
  -- This is `h_mulMu_one` at `η = θ_x`, where `θ_x 1 = 1`, multiplied by `F(1) μ'(1)`.
  linear_combination (F one_m * moebius one_m) * h_theta_one

/-- Let `c` be a label of degree `r`, `q = |k|` and `δ` the indicator function of the identity
classes. There is a natural number `B ≤ q ^ r` such that the pairing of `labelChar T c` with
`δ.mulMoebius` in rank `r`, times `B`, is `(-1) ^ r`. -/
private lemma exists_le_rankInner_labelChar_mul_eq (hc : IsLabel r c) :
    ∃ B ≤ Nat.card k ^ r,
      rankInner r (labelChar T c) (identityIndicator k).mulMoebius * B = (-1) ^ r := by
  -- Induction over the irreducible factors, each contributing `q ^ deg P - 1` to `B`.
  refine hc.induction_irreducible_mul K ⟨1, ?_⟩ fun P m c' _ξ hm hP _hP_coeff _hξ ih ↦ ?_
  · simp [identityIndicator, mulMoebius, moebius_eq_one_of_dim_eq_zero, rankInner, finMean,
      finsum_eq_sum_of_fintype, simClassOf_out_eq_one_iff, eq_iff_true_of_subsingleton]
  obtain ⟨B, hB, h_pair⟩ := ih
  refine ⟨(Nat.card k ^ P.natDegree - 1) * B, ?_, ?_⟩
  · grw [pow_add, hB, Nat.sub_le]
  · rw [map_mul, labelChar_eq_greenTau T hP hm, Nat.cast_mul, ← mul_assoc,
      rankInner_greenTau_mul_mulMoebius K P hP, mul_assoc, h_pair, pow_add]

/-- Pairing a Hall algebra element `F` in rank `card n` with `(identityIndicator k).mulMoebius`
isolates its value at `1 : GL n k`: only the identity class contributes, with Möbius factor
`∏ i < card n, (-|k| ^ i)`. -/
private lemma rankInner_mulMoebius_identityIndicator [DecidableEq n] (F : Hall k) :
    rankInner (card n) F (identityIndicator k).mulMoebius =
      star (F.evalGL (1 : GL n k)) * (∏ i ∈ range (card n), -(Nat.card k : ℂ) ^ i) /
        Nat.card (GL n k) := by
  classical
  have μ_one :
      moebius (simClassOf (1 : End k (n → k))) = ∏ i ∈ range (card n), -(Nat.card k : ℂ) ^ i := by
    simpa [powerBasisOne, Lagrange.eval_nodal] using
      moebius_simClassOf_lsmul (V := n → k) (powerBasisOne k)
  rw [← finrank_pi k, rankInner_eq_classInner_simClassOf, classInner]
  -- `↓`: the count of `GL n k` is rewritten before simp turns it into a count of units.
  simp [mulMoebius, identityIndicator, μ_one, evalGL, ← End.one_eq_id, field,
    ↓← Nat.card_congr toLin.toEquiv, finMean, finsum_eq_sum_of_fintype,
    simClassOf_out_eq_one_iff]

/-- Let `T` be a faithful multiplicative character of the algebraically closed field `K ⊇ k`
(`IsFaithfulMulChar`), and let `c` be a label of degree `r = card n`, i.e. a monic squarefree
polynomial over `k` of degree `r` with nonzero constant term. Let `q = |k|`, and let
`Ξ = labelChar T c` be the class function on `GL n k` obtained by parabolic induction from the
product of Green's functions `τ_P` over the monic irreducible factors `P` of `c`. (a) The real part
of `Ξ(1)` is non-negative. (b) `Ξ(1) conj Ξ(1) / |GL n k|` is at least `(1 - r / q) / q ^ r` in the
order of `ℂ`, so it is a real number. These bounds are consequences of the degree formula of Green
and Deligne–Lusztig for the characters attached to labels; the exact degree is not stated here. -/
lemma labelChar_degree_bounds [DecidableEq n] (hc : IsLabel (Fintype.card n) c) :
    let d := (labelChar T c).evalGL (n := n) 1
    0 ≤ d.re ∧
    ((1 - Fintype.card n / Nat.card k) / Nat.card k ^ Fintype.card n : ℝ) ≤
      d / Nat.card (GL n k) * star d := by
  classical
  -- With `q = |k|`, `r = |n|`: the value at `1` is `|GL| / (B ∏_(i<r) q ^ i)` for a natural number
  -- `B ≤ q ^ r`. To find it, pair with `(identityIndicator k).mulMoebius`, the indicator function
  -- of the identity maps times `moebius`.
  have hq : 1 < Nat.card k := Finite.one_lt_card
  obtain ⟨B, hB, h_pair⟩ :
      ∃ B ≤ Nat.card k ^ card n,
        rankInner (card n) (labelChar T c) (identityIndicator k).mulMoebius * B = (-1) ^ card n :=
    exists_le_rankInner_labelChar_mul_eq K hc
  -- `B = 0` would make the left side of `h_pair` vanish.
  have hB₀ : B ≠ 0 := by
    rintro rfl
    simp [eq_comm (a := (0 : ℂ))] at h_pair
  -- Only `1` contributes to the pairing, which isolates `Ξ(1)`.
  let v : ℝ := Nat.card (GL n k) / B / ∏ i ∈ range (card n), (Nat.card k : ℝ) ^ i
  have value : (labelChar T c).evalGL (1 : GL n k) = v := by
    rw [rankInner_mulMoebius_identityIndicator, ← star_inj] at h_pair
    -- The pairing identity now reads `Ξ(1) * ∏_(i<r) q ^ i * B = |GL|`.
    have h_val : (labelChar T c).evalGL (1 : GL n k) *
        (∏ i ∈ range (card n), (Nat.card k : ℂ) ^ i) * B = Nat.card (GL n k) := by
      simpa [prod_neg, field, NeZero.ne] using h_pair
    simp_all [v, ← eq_div_iff, prod_eq_zero_iff, NeZero.ne]
  suffices h : 0 ≤ v ∧
      (1 - card n / Nat.card k : ℝ) / Nat.card k ^ card n ≤ v / Nat.card (GL n k) * v by
    simp only [value, star_def, conj_ofReal]
    exact_mod_cast h
  rify at hq hB hB₀
  refine ⟨by positivity, ?_⟩
  -- The product inequality `∏_(i<r) (1 - q ^ (-i-1)) ≥ 1 - r / q`, with denominators cleared.
  have h_prod := sub_mul_pow_mul_prod_le_mul_prod hq (card n)
  -- Bound `B` by `q ^ r` and insert `|GL| = ∏_(i<r) q ^ i (q ^ (i + 1) - 1)`.
  unfold v
  grw [hB, hB]
  simpa [card_GL_eq_prod, field, prod_mul_distrib] using h_prod

end LabelDegree

end New

end
