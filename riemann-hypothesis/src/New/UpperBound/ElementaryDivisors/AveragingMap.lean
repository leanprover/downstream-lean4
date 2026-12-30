module

public import New.UpperBound.ElementaryDivisors.Edges
public import New.UpperBound.ElementaryDivisors.FrobeniusFactors
public import New.UpperBound.ElementaryDivisors.InvariantAverage
public import TauCeti.RingTheory.MvPolynomial.Block.TensorDual

/-!
# Averaging: removing the terms of large defect in all Levi translates at once

Fix a Frobenius cycle `T` over `W` and `O` (`New.FrobeniusCycle`; `N = 2 ℓ` letters, `P` a power of
the prime `p`, `w ^ 2 = p`) and an edge, with the Levi subgroup `G` of blocks of sizes `r` and
`k - r`. Forms are written in the normalized monomials of the edge with weights `b_β`, and
`⟨h, h'⟩ = ∑_β h'_β b_β h_β` is the pairing with the forms of the dual edge
(`New.FrobeniusCycle.IsEdgePairing`). Fix `c : ℕ` and put `c* = 3 k c` (`New.defectThreshold`) and
`c₀ = T.multinomialExponent k`. Let `O` be a valuation domain of characteristic `0` in which `p` is
not a unit, and let `P ^ ℓ` be large. The main result
`New.FrobeniusCycle.exists_average_mem_defectConditions_and_dvd_sub` gives a matrix `Av` such that
no `G(W)`-translate of `Av h` has a term of defect above `3 c*` modulo `w ^ c`, while
`⟨Av h, h'⟩ ≡ p ^ (N c₀) ⟨h, h'⟩` modulo `w ^ c` for all `h'` in the halfway lattices of all edges
from the origin of the dual edge (`New.FrobeniusCycle.allEdgesForms`).

Substitute generic matrices, one copy for each letter, in `h`
(`New.FrobeniusCycle.substitutionOperator`). For a set `J` of copies, `Av_J h`
(`New.FrobeniusCycle.partialAverage`) is obtained by applying the average (`New.Average.IsAverage`)
in the copies `j ∈ J` and `p ^ c₀` times the evaluation at `1` in the others. Then
`Av_∅ h = p ^ (N c₀) h`, and `Av` is `Av_J` for the set of all copies. A monomial in one copy is bad
if its row weight for `New.rootVector a r`, `r = a + 1`, is above `2 c* P ^ ℓ`. The substitution in
the frame `g ∈ G(W)` is the one formed from the factors
`New.FrobeniusCycle.conjFrobGenericMatrix g`.

* `New.FrobeniusCycle.contractOtherCopies`, `New.FrobeniusCycle.conjSubst_contractOtherCopies_one`:
  the linear forms are applied in all copies but one, in a frame `g`; the change of frame conjugates
  the remaining copy.
* `New.FrobeniusCycle.abs_weight_div_sub_defect_le`: let the forms be invariant under `G(W)`. If the
  coefficient of `α` in the entry `β` of `contractOtherCopies` is not divisible by `w ^ c`, then the
  row weight of `α` over `P ^ ℓ` is within `c*` of the defect of `β` at the letter `j + ℓ`, for the
  remaining copy `j`.
* `New.FrobeniusCycle.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies`: hence a defect
  of `β` above `3 c*` makes `α` bad, and a bad `α` makes the defect exceed `c*`.
* `New.FrobeniusCycle.pow_dvd_pairing_partialAverage_insert_sub`: one more copy in `J` does not
  change the pairing modulo `w ^ c`. The main result adds these differences along a chain of
  subsets.

Notions from other files:
* `New.FrobeniusCycle.letterRep`: the matrix of `g ∈ GL_k(W)` on the forms, which have degree `n` in
  each letter and are twisted at the letter `s` by `T.embedding s`.
* `New.FrobeniusCycle.substitutionOperator`: the Kronecker product over the letters `s` of the
  matrices on forms of degree `n` that are built from given factors `ψ s d`; with
  `New.FrobeniusCycle.frobGenericMatrix` the factor is the entrywise power `P ^ d` of the copy
  `s - d` of the generic matrix, and odd letters take the cofactor matrix of the product.
* `New.Average.IsAverage`: a linear form that is invariant under conjugation by the Levi subgroup
  and vanishes on bad monomials. If a polynomial of bounded degree has all bad coefficients of its
  Levi conjugates in an ideal, the form agrees on it with a multiple of the evaluation at `1` modulo
  this ideal.
* `New.FrobeniusCycle.defectConditions`: the vectors whose `G(W)`-translates have their coefficients
  of defect above a bound in a given ideal.

## Relation to the literature

Linear forms on polynomials in a generic matrix that are invariant under the Levi subgroup split
evaluation at the identity by weight, up to a power of `p`. This gives a map into the forms without
terms of large defect that keeps the pairing up to `p ^ (N c₀)` modulo `w ^ c`. The Schur algebra as
dual of polynomials in a generic matrix, its spanning by finite points in low degree, and truncation
by weights are known in the literature. Related work: Benson–Doty, Schur–Weyl duality over finite
fields, 2009; Green, Polynomial representations of GL_n, 1980; Donkin, On Schur algebras and related
algebras I, 1986.
-/

@[expose] public section

noncomputable section

namespace New

open MvPolynomial Matrix IsLocalRing Function Module Finset Fintype Ideal Average

/-! ### Tensor products of linear forms on polynomials -/

section TensorDual

variable {ι : Type*} [Fintype ι]

/-- If the form in each block is `evalAtOne z`, that is `z` times the evaluation at the identity
matrix, then the tensor product of the forms is `z` to the number of blocks times the evaluation at
the identity matrix in every block. -/
lemma tensorDual_evalAtOne {k : ℕ} {A : Type} [CommRing A] (z : A)
    (f : MvPolynomial (ι × Fin k × Fin k) A) :
    blockTensorDual (fun _ : ι ↦ evalAtOne z) f = z ^ Fintype.card ι *
      eval (fun v : ι × Fin k × Fin k ↦ vec (1 : Matrix (Fin k) (Fin k) A) v.2) f := by
  simpa only [evalAtOne, prod_const, card_univ] using
    blockTensorDual_smul_aeval (fun _ : ι ↦ z)
      (fun _ : ι ↦ vec (1 : Matrix (Fin k) (Fin k) A)) f

end TensorDual

namespace FrobeniusCycle

variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  (T : FrobeniusCycle N W O)

/-! ### Linear forms applied to the substitution -/

/-- The entries of `T.substitutionOperator r ℓ n T.frobGenericMatrix` are polynomials in `N` generic
`k × k` matrices, the copies, one for each letter `j ∈ ℤ/N`. This is the matrix over `O` obtained by
applying to each entry the tensor product of linear forms `l j`, one for each copy. Its rows and
columns are indexed by the monomials of degree `n` in each of `N` groups of `k` variables. -/
def frobContraction (n r ℓ : ℕ) (l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)) :
    Matrix (Exponents N k n) (Exponents N k n) O :=
  (T.substitutionOperator r ℓ n T.frobGenericMatrix).map (blockTensorDual l)

/-- The matrix `T.frobContraction n r ℓ l`, indexed by the monomials of degree `n` in each of `N`
groups of `k` variables (`Exponents N k n`), arises from the substitution of `N` generic `k × k`
matrices by applying a linear form `l j` in the entries of the `j`-th one. If each form is `z` times
the evaluation at the identity matrix (`evalAtOne z`), it is the scalar matrix `z ^ N`. -/
lemma frobContraction_evalAtOne (r ℓ : ℕ) (z : O) :
    T.frobContraction (k := k) n r ℓ (fun _ : ZMod N ↦ evalAtOne z) =
      z ^ N • (1 : Matrix (Exponents N k n) (Exponents N k n) O) := by
  -- At the identity matrices `substitutionOperator` is `1`.
  let ev : MvPolynomial (ZMod N × Fin k × Fin k) O →+* O :=
    eval fun v : ZMod N × Fin k × Fin k ↦ vec (1 : Matrix (Fin k) (Fin k) O) v.2
  have h_factor (s : ZMod N) (d : ℕ) : (T.frobGenericMatrix s d).map ev = 1 := by
    ext b c
    simp only [Matrix.map_apply, frobGenericMatrix, of_apply, map_pow, ev, eval_X, vec,
      Matrix.one_apply, ite_pow, one_pow, zero_pow (pow_ne_zero d (pow_ne_zero _ T.prime.ne_zero)),
      eq_comm]
  have h_one : (T.substitutionOperator (k := k) r ℓ n T.frobGenericMatrix).map ev = 1 := by
    -- `substitutionOperator_map_eq_conj` at `g = 1` moves `ev` into the factors.
    rw [T.substitutionOperator_map_eq_conj ev (one_mem _), inv_one, MonoidHom.map_one,
      Matrix.one_mul, Matrix.mul_one]
    have h_fn : (fun s d ↦ T.letterConj 1 s ((T.frobGenericMatrix s d).map ev)) =
        fun _ _ ↦ 1 := by
      funext s d
      rw [h_factor, MonoidHom.map_one]
    rw [h_fn, substitutionOperator_one]
  ext β β'
  rw [frobContraction, Matrix.map_apply, tensorDual_evalAtOne, ZMod.card, Matrix.smul_apply,
    smul_eq_mul, ← h_one, Matrix.map_apply]

omit [NeZero N] in
/-- The substitution that conjugates the generic matrix of each letter `j` by `g` through
`T.embedding j` (`conjSubst`) sends the variable `X (s, b, c)` to the `(b, c)` entry of the
conjugate `T.letterConj g⁻¹ s` of the generic matrix of the letter `s`. -/
private lemma aeval_conjSubst_X_eq_letterConj (g : GL (Fin k) W) (s : ZMod N) (b c : Fin k) :
    aeval (R := O) (fun v : ZMod N × Fin k × Fin k ↦
        rename (fun u : Fin k × Fin k ↦ (v.1, u)) (conjSubst (T.embedding v.1) g (X v.2)))
        (X (s, b, c)) =
      (T.map C).letterConj g⁻¹ s (of fun b' c' : Fin k ↦ X (s, b', c')) b c := by
  have h_lhs : aeval (R := O) (fun v : ZMod N × Fin k × Fin k ↦
      rename (fun u : Fin k × Fin k ↦ (v.1, u)) (conjSubst (T.embedding v.1) g (X v.2)))
      (X (s, b, c)) = ∑ b' : Fin k, ∑ c' : Fin k,
      C (T.embedding s (g⁻¹.val b b')) * C (T.embedding s (g.val c' c)) * X (s, b', c') := by
    rw [show aeval (R := O) (fun v : ZMod N × Fin k × Fin k ↦
        rename (fun u : Fin k × Fin k ↦ (v.1, u)) (conjSubst (T.embedding v.1) g (X v.2)))
        (X (s, b, c)) =
        rename (fun u : Fin k × Fin k ↦ (s, u)) (conjSubst (T.embedding s) g (X (b, c))) from
        aeval_X _ _,
      conjSubst, linSubst, aeval_X, map_sum, sum_prod_type]
    refine sum_congr rfl fun b' _ ↦ sum_congr rfl fun c' _ ↦ ?_
    rw [map_smul, rename_X, kroneckerMap_apply, transpose_apply, smul_eq_C_mul, C_mul]
  rw [h_lhs, sum_comm, letterConj, MonoidHom.coe_mk, OneHom.coe_mk, inv_inv, Matrix.mul_apply]
  refine sum_congr rfl fun c' _ ↦ ?_
  rw [Matrix.mul_apply, sum_mul]
  refine sum_congr rfl fun b' _ ↦ ?_
  rw [Matrix.map_apply, Matrix.map_apply, of_apply, mul_right_comm]
  rfl

/-- Let `T` be a Frobenius cycle, with ring maps `T.embedding j : W →+* O` for the letters
`j ∈ ℤ/N`, and let `ρ(g) = T.letterRep n g` be the matrix of `g ∈ GL_k(W)` on polynomials of degree
`n` in each of `N` groups of `k` variables. For a family `ψ` of factors,
`S(ψ) = T.substitutionOperator r ℓ n ψ` is a matrix of the same size; here its entries are
polynomials in `N` generic matrices `X_j`. Write `l(S)` for `S.map (blockTensorDual l)`, the matrix
over `O` obtained by applying the linear form `l j` in the entries of `X_j` for every `j`. Let
`g` be block diagonal with blocks of sizes `r` and `k - r`, and let `m j` be `l j` composed with
`X ↦ g⁻¹ X g` through `T.embedding j` (`conjSubst`). Then `ρ(g) m(S(ψ₁)) = l(S(ψ_g)) ρ(g)`. Here
`ψ₁ = T.frobGenericMatrix` consists of the entrywise powers `P ^ d` of the `X_j`, so that
`m(S(ψ₁)) = T.frobContraction n r ℓ m`, and `ψ_g = T.conjFrobGenericMatrix g` is the same family
with the powers taken in the basis given by `g`. -/
lemma letterRep_mul_frobContraction {r ℓ : ℕ} {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k r))
    {l m : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hm : ∀ (j : ZMod N) (ψ : MvPolynomial (Fin k × Fin k) O),
      m j ψ = l j (conjSubst (T.embedding j) g ψ)) :
    T.letterRep n g * T.frobContraction n r ℓ m =
      (T.substitutionOperator r ℓ n (T.conjFrobGenericMatrix g)).map (blockTensorDual l) *
        T.letterRep n g := by
  -- Move the conjugation by `g` from the forms to the generic matrices.
  let conj :
      MvPolynomial (ZMod N × Fin k × Fin k) O →ₐ[O] MvPolynomial (ZMod N × Fin k × Fin k) O :=
    aeval fun v : ZMod N × Fin k × Fin k ↦
      rename (fun u : Fin k × Fin k ↦ (v.1, u)) (conjSubst (T.embedding v.1) g (X v.2))
  have h_monomial (ν : ZMod N × Fin k × Fin k →₀ ℕ) : conj (monomial ν 1) = ∏ j : ZMod N,
      rename (fun u : Fin k × Fin k ↦ (j, u))
        (conjSubst (T.embedding j) g (monomial (ν.curry j) 1)) := by
    conv_lhs => rw [monomial_eq_prod_rename_curry, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [conj, aeval_rename, Function.comp_def, conjSubst, linSubst, rename_aeval, aeval_X]
  have h_forms : blockTensorDual m = blockTensorDual l ∘ₗ conj.toLinearMap :=
    linearMap_ext fun ν ↦ LinearMap.ext_ring <| by
      change blockTensorDual m (monomial ν 1) = blockTensorDual l (conj (monomial ν 1))
      rw [blockTensorDual_monomial, one_mul, h_monomial, blockTensorDual_prod_rename]
      exact Finset.prod_congr rfl fun j _ ↦ hm j _
  let T' : FrobeniusCycle N W (MvPolynomial (ZMod N × Fin k × Fin k) O) := T.map C
  have h_entry (s : ZMod N) (b c : Fin k) :
      conj (X (s, b, c)) = T'.letterConj g⁻¹ s (of fun b' c' : Fin k ↦ X (s, b', c')) b c :=
    T.aeval_conjSubst_X_eq_letterConj g s b c
  have h_frame : (fun (s : ZMod N) (d : ℕ) ↦
      T'.letterConj g s ((T.frobGenericMatrix s d).map conj.toRingHom)) =
        T.conjFrobGenericMatrix g := by
    funext s d
    rw [conjFrobGenericMatrix]
    refine congrArg (T'.letterConj g s) (Matrix.ext fun b c ↦ ?_)
    rw [Matrix.map_apply, frobGenericMatrix, of_apply, Matrix.map_apply,
      AlgHom.toRingHom_eq_ofClass, RingHom.coe_ofClass, map_pow, h_entry]
  -- After `conj`, the operator is a conjugate of the operator `F` in the frame `g`.
  set F := T.substitutionOperator (k := k) r ℓ n (T.conjFrobGenericMatrix g)
  have h_op : (T.substitutionOperator r ℓ n T.frobGenericMatrix).map conj.toRingHom =
      (T.letterRep n g⁻¹).map C * F * (T.letterRep n g).map C := by
    rw [← substitutionOperator_frobeniusCycle_map T C, substitutionOperator_map_eq_conj _ _ hg,
      h_frame, letterRep_map, letterRep_map, substitutionOperator_frobeniusCycle_map]
  have h_contraction : T.frobContraction n r ℓ m =
      T.letterRep n g⁻¹ * F.map (blockTensorDual l) * T.letterRep n g := by
    rw [← map_C_mul_mul_C, ← h_op, frobContraction, h_forms, Matrix.map_map, LinearMap.coe_comp,
      AlgHom.coe_toLinearMap, AlgHom.toRingHom_eq_ofClass, RingHom.coe_ofClass]
  rw [h_contraction, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← MonoidHom.map_mul, mul_inv_cancel,
    MonoidHom.map_one, Matrix.one_mul]

/-! ### One copy at a time -/

/-- The substitution in the frame `g`, that is `T.substitutionOperator` at the factors
`T.conjFrobGenericMatrix g`, is a matrix of polynomials in `N` generic matrices, the copies. It is
applied to the translate `T.letterRep n g *ᵥ h`, and the linear forms `l i` are applied in all
copies `i ≠ j`. The result is a vector, indexed by `β`, of polynomials in the entries of the copy
`j`. -/
def contractOtherCopies (r ℓ : ℕ) (l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O))
    (j : ZMod N) (g : GL (Fin k) W) (h : Exponents N k n → O) (β : Exponents N k n) :
    MvPolynomial (Fin k × Fin k) O :=
  ∑ γ : Exponents N k n, (T.letterRep n g *ᵥ h) γ •
    blockTensorDualExcept l j (T.substitutionOperator r ℓ n (T.conjFrobGenericMatrix g) β γ)

section ContractOtherCopies

variable {r ℓ : ℕ} {l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)} {j : ZMod N}

/-- Let `g` be block diagonal with blocks of sizes `r` and `k - r`, and let each `l i` be invariant
under `X ↦ g⁻¹ X g` through `T.embedding i` (`conjSubst`). Then a form `m` applied to the entries of
`T.contractOtherCopies r ℓ l j g h` gives the translate by `g` of `T.frobContraction n r ℓ l' *ᵥ h`,
where `l'` is `l` with `l j` replaced by `m` composed with the conjugation. -/
lemma map_contractOtherCopies {g : GL (Fin k) W} (hg : g ∈ levi W (twoBlock k r))
    (hl : ∀ (i : ZMod N) (ψ : MvPolynomial (Fin k × Fin k) O),
      l i (conjSubst (T.embedding i) g ψ) = l i ψ)
    (m : Dual O (MvPolynomial (Fin k × Fin k) O)) (h : Exponents N k n → O) (β : Exponents N k n) :
    m (T.contractOtherCopies r ℓ l j g h β) =
      (T.letterRep n g *ᵥ T.frobContraction n r ℓ
        (update l j (m ∘ₗ (conjSubst (T.embedding j) g).toLinearMap)) *ᵥ h) β := by
  have h_update (i : ZMod N) (ψ : MvPolynomial (Fin k × Fin k) O) :
      update l j (m ∘ₗ (conjSubst (T.embedding j) g).toLinearMap) i ψ =
        update l j m i (conjSubst (T.embedding i) g ψ) := by
    obtain rfl | hi := eq_or_ne i j
    · rw [update_self, update_self, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    · rw [update_of_ne hi, update_of_ne hi, hl i]
  rw [mulVec_mulVec, T.letterRep_mul_frobContraction hg h_update, ← mulVec_mulVec,
    contractOtherCopies, map_sum, mulVec, dotProduct]
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [LinearMap.map_smul, dual_apply_blockTensorDualExcept, smul_eq_mul, Matrix.map_apply, mul_comm]

/-- The entries of `T.contractOtherCopies r ℓ l j 1 h` are the polynomials in the `j`-th generic
matrix that are left when the forms `l i` are applied in the others. A form `m` applied to them
gives `T.frobContraction`, with `m` at the place `j` and `l i` at the others, applied to `h`. -/
lemma map_contractOtherCopies_one (m : Dual O (MvPolynomial (Fin k × Fin k) O))
    (h : Exponents N k n → O) (β : Exponents N k n) :
    m (T.contractOtherCopies r ℓ l j 1 h β) = (T.frobContraction n r ℓ (update l j m) *ᵥ h) β := by
  rw [contractOtherCopies, conjFrobGenericMatrix_one, MonoidHom.map_one, one_mulVec,
    map_sum, frobContraction, mulVec, dotProduct]
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [LinearMap.map_smul, dual_apply_blockTensorDualExcept, smul_eq_mul, Matrix.map_apply, mul_comm]

/-- Change of basis. Let `F_g = T.contractOtherCopies r ℓ l j g h` be the vector of polynomials in
one generic matrix `X` that arises by substituting `N` generic matrices, in the basis given by `g`,
in the translate of `h` by `g`, and applying the linear forms `l i` in all of them but the `j`-th.
Let `g` be block diagonal with blocks of sizes `r` and `k - r`, and let each `l i` be invariant
under `X ↦ g⁻¹ X g` through `T.embedding i` (`conjSubst`). Then `F_1(g⁻¹ X g)`, with the conjugation
through `T.embedding j`, is the translate of `F_g(X)` by `g⁻¹`. -/
lemma conjSubst_contractOtherCopies_one {g : GL (Fin k) W}
    (hg : g ∈ levi W (twoBlock k r))
    (hl : ∀ (i : ZMod N) (ψ : MvPolynomial (Fin k × Fin k) O),
      l i (conjSubst (T.embedding i) g ψ) = l i ψ)
    (h : Exponents N k n → O) (γ : Exponents N k n) :
    conjSubst (T.embedding j) g (T.contractOtherCopies r ℓ l j 1 h γ) =
      ∑ β : Exponents N k n, T.letterRep n g⁻¹ γ β • T.contractOtherCopies r ℓ l j g h β := by
  ext α
  let v : Exponents N k n → O := T.frobContraction n r ℓ
    (update l j (lcoeff O α ∘ₗ (conjSubst (T.embedding j) g).toLinearMap)) *ᵥ h
  have h_frame (β : Exponents N k n) :
      (T.contractOtherCopies r ℓ l j g h β).coeff α = (T.letterRep n g *ᵥ v) β :=
    T.map_contractOtherCopies hg hl (lcoeff O α) h β
  have h_lhs : (conjSubst (T.embedding j) g (T.contractOtherCopies r ℓ l j 1 h γ)).coeff α = v γ :=
    T.map_contractOtherCopies_one (lcoeff O α ∘ₗ (conjSubst (T.embedding j) g).toLinearMap) h γ
  have h_mul : (T.letterRep n g⁻¹ *ᵥ T.letterRep n g *ᵥ v) γ = v γ := by
    rw [mulVec_mulVec, ← MonoidHom.map_mul, inv_mul_cancel, MonoidHom.map_one, one_mulVec]
  rw [h_lhs, ← h_mul, coeff_sum, mulVec, dotProduct]
  refine sum_congr rfl fun β _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, h_frame]

end ContractOtherCopies

/-- Each polynomial `T.contractOtherCopies r ℓ l j 1 h β`, which is left in the `j`-th generic
matrix when the forms `l i` are applied in the others, has total degree at most
`N n k (ℓ + 2) P ^ ℓ`. -/
lemma contractOtherCopies_one_mem_restrictTotalDegree {r ℓ : ℕ}
    {l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)} {j : ZMod N} (h : Exponents N k n → O)
    (β : Exponents N k n) :
    T.contractOtherCopies r ℓ l j 1 h β ∈
      restrictTotalDegree (Fin k × Fin k) O (N * n * k * (ℓ + 2) * T.P ^ ℓ) := by
  rw [contractOtherCopies, conjFrobGenericMatrix_one]
  exact Submodule.sum_mem _ fun γ _ ↦ Submodule.smul_mem _ _ <|
    blockTensorDualExcept_mem_restrictTotalDegree l j fun _ hν ↦
      T.degree_le_of_coeff_substitutionOperator hν j

/-- Weight and defect in one copy. Let `T` be a Frobenius cycle (`P = T.P`, `w = T.sqrtPrime`,
`w ^ 2 = p`) from a local ring `W` to a domain
`O` of characteristic `0` in which `p` is not a unit. Let `r = a + 1`, `N n k (ℓ + 2) ≤ P ^ ℓ` and
`ℓ ≤ N`. Let each linear form `l i` be invariant under conjugation, through `T.embedding i`, by the
Levi subgroup of the blocks of sizes `r` and `k - r`. Let `β` be a monomial of degree `n` in each
letter. The polynomial `T.contractOtherCopies r ℓ l j g h β` in one generic matrix is the entry `β`
of the vector obtained from `T.letterRep n g *ᵥ h` by substituting the `N` generic matrices
conjugated by `g` and applying the `l i` in all of them but the `j`-th. Let its coefficient of `α`
not be divisible by `w ^ c`. Then the row weight of `α` (its degree in the row `r` minus its degree
in the row `a`), divided by `P ^ ℓ`, is within `defectThreshold k c = 3 k c` of the defect of `β` at
the letter `j + ℓ`. The defect is a weighted sum over all letters of the degrees of `β` in the
variables `a` and `r`, with the real weights `T.defectWeight (j + ℓ) a r`; `exponentOf β` is `β` as
one exponent vector. -/
lemma abs_weight_div_sub_defect_le [IsDomain O] [CharZero O] {a r : Fin k} {ℓ c : ℕ}
    (hp : ¬IsUnit (T.p : O)) (ha : a + 1 = r.val) (h_size : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ)
    (hℓ : ℓ ≤ N) {l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hl : ∀ i : ZMod N, ∀ u ∈ levi W (twoBlock k r), ∀ ψ : MvPolynomial (Fin k × Fin k) O,
      l i (conjSubst (T.embedding i) u ψ) = l i ψ)
    {j : ZMod N} {g : GL (Fin k) W} {h : Exponents N k n → O} {β : Exponents N k n}
    {α : Fin k × Fin k →₀ ℕ}
    (h_coeff : ¬T.sqrtPrime ^ c ∣ (T.contractOtherCopies r ℓ l j g h β).coeff α) :
    |(α.weight (fun v : Fin k × Fin k ↦ rootVector a r v.1) : ℤ) / (T.P : ℝ) ^ ℓ -
      (exponentOf β).weight (T.defectWeight (j + ℓ) a r)| ≤ defectThreshold k c := by
  -- Some monomial `ν` in all copies, with the part `α` in the copy `j`, has a coefficient that is
  -- not divisible by `w ^ c`, and for `i ≠ j` no `l i` kills its part in the copy `i`.
  obtain ⟨γ, hγ⟩ : ∃ γ : Exponents N k n, ¬T.sqrtPrime ^ c ∣ (blockTensorDualExcept l j
      (T.substitutionOperator r ℓ n (T.conjFrobGenericMatrix g) β γ)).coeff α := by
    contrapose! h_coeff with h_all
    rw [contractOtherCopies, coeff_sum]
    refine dvd_sum fun γ _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    exact (h_all γ).mul_left _
  obtain ⟨ν, rfl, hν, h_ne_zero⟩ : ∃ ν : ZMod N × Fin k × Fin k →₀ ℕ, ν.curry j = α ∧
      ¬T.sqrtPrime ^ c ∣ (T.substitutionOperator r ℓ n (T.conjFrobGenericMatrix g) β γ).coeff ν ∧
      ∀ i ≠ j, l i (monomial (ν.curry i) 1) ≠ 0 :=
    exists_of_not_dvd_coeff_blockTensorDualExcept _ hγ
  -- An invariant form kills the monomials whose row and column weights differ, so the copies
  -- `i ≠ j` contribute nothing to the weight of `ν`.
  have h_balanced (i : ZMod N) (hi : i ∈ univ.erase j) :
      (ν.curry i).weight (fun v : Fin k × Fin k ↦ rootVector a r v.1) =
        (ν.curry i).weight (fun v : Fin k × Fin k ↦ rootVector a r v.2) := by
    by_contra h_ne
    exact h_ne_zero i (ne_of_mem_erase hi) (apply_monomial_eq_zero_of_weight_ne (twoBlock k r)
      (T.embedding i) T.prime.pos hp (rootVector a r) (hl i) h_ne)
  have h_weight : T.copyWeight ℓ a r j ν =
      ((ν.curry j).weight (fun v : Fin k × Fin k ↦ rootVector a r v.1) : ℤ) / T.P ^ ℓ := by
    rw [copyWeight,
      Finset.sum_eq_zero fun i hi ↦ by rw [h_balanced i hi, sub_self, mul_zero], add_zero]
  rw [← h_weight, abs_sub_comm]
  exact T.abs_defect_sub_copyWeight_le ha j h_size hℓ g hν

/-- Let `T` be a Frobenius cycle from a local ring `W` to a domain `O` of characteristic `0` in
which `p` is not a unit. Let `r = a + 1`, `N n k (ℓ + 2) ≤ P ^ ℓ` and `ℓ ≤ N`. Let each linear form
`l i` be invariant under conjugation, through `T.embedding i`, by the Levi subgroup of the blocks of
sizes `r` and `k - r`. Let `β` be a monomial of degree `n` in each letter. The polynomial
`T.contractOtherCopies r ℓ l j g h β` in one generic matrix is the entry `β` of the vector obtained
from `T.letterRep n g *ᵥ h` by substituting the `N` generic matrices conjugated by `g` and applying
the `l i` in all of them but the `j`-th. Let its coefficient of `α` not be divisible by `w ^ c`, and
put `c* = 3 k c`. The row weight of `α` is its degree in the row `r` minus its degree in the row
`a`, and the defect of `β` at the letter `j + ℓ` is its weighted degree for the weights
`T.defectWeight (j + ℓ) a r`. If the defect is above `3 c*`, then the row weight is above
`2 c* P ^ ℓ`; if the row weight is above `2 c* P ^ ℓ`, then the defect is above `c*`. -/
lemma lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies [IsDomain O] [CharZero O]
    {a r : Fin k} {ℓ c : ℕ} (hp : ¬IsUnit (T.p : O))
    (ha : a + 1 = r.val) (h_size : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ) (hℓ : ℓ ≤ N)
    {l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hl : ∀ i : ZMod N, ∀ u ∈ levi W (twoBlock k r), ∀ ψ : MvPolynomial (Fin k × Fin k) O,
      l i (conjSubst (T.embedding i) u ψ) = l i ψ)
    {j : ZMod N} {g : GL (Fin k) W} {h : Exponents N k n → O} {β : Exponents N k n}
    {α : Fin k × Fin k →₀ ℕ}
    (h_coeff : ¬T.sqrtPrime ^ c ∣ (T.contractOtherCopies r ℓ l j g h β).coeff α) :
    (3 * defectThreshold k c < (exponentOf β).weight (T.defectWeight (j + ℓ) a r) →
      2 * defectThreshold k c * (T.P : ℤ) ^ ℓ <
        α.weight (fun v : Fin k × Fin k ↦ rootVector a r v.1)) ∧
    (2 * defectThreshold k c * (T.P : ℤ) ^ ℓ <
        α.weight (fun v : Fin k × Fin k ↦ rootVector a r v.1) →
      defectThreshold k c < (exponentOf β).weight (T.defectWeight (j + ℓ) a r)) := by
  set wt : ℤ := α.weight fun v : Fin k × Fin k ↦ rootVector a r v.1
  have h_bad_iff : 2 * defectThreshold k c * (T.P : ℤ) ^ ℓ < wt ↔
      2 * defectThreshold k c < wt / (T.P : ℝ) ^ ℓ := by
    rw [lt_div_iff₀ (pow_pos (zero_lt_one.trans T.one_lt_P) ℓ), ← Int.cast_lt (R := ℝ),
      Int.cast_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_natCast, Int.cast_ofNat]
  obtain ⟨h_lower, h_upper⟩ :=
    abs_le.1 (T.abs_weight_div_sub_defect_le hp ha h_size hℓ hl h_coeff)
  rw [h_bad_iff]
  have h3 : (3 : ℝ) * defectThreshold k c = 2 * defectThreshold k c + defectThreshold k c := by
    rw [← Nat.cast_ofNat (n := 3), show (3 : ℕ) = 2 + 1 from rfl, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one, add_mul, one_mul]
  refine ⟨fun h1 ↦ lt_of_add_lt_add_right (a := (defectThreshold k c : ℝ)) ?_,
    fun h2 ↦ lt_of_add_lt_add_left (a := (defectThreshold k c : ℝ)) ?_⟩
  · rw [← h3]
    exact h1.trans_le (neg_le_sub_iff_le_add.1 h_lower)
  · rw [← two_mul]
    exact h2.trans_le (sub_le_iff_le_add.1 h_upper)

/-! ### The averaging map -/

/-- The map `Av_J`: the substitution `T.substitutionOperator` at generic matrices, one for each
letter, is applied, then the forms `I j` (averages, in the applications) in the copies `j ∈ J` and
`p ^ c₀` times the evaluation at the identity matrix in the other copies,
`c₀ = T.multinomialExponent k`. -/
def partialAverage (n r ℓ : ℕ) (I : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O))
    (J : Finset (ZMod N)) : Matrix (Exponents N k n) (Exponents N k n) O :=
  T.frobContraction n r ℓ
    (J.piecewise I fun _ : ZMod N ↦ evalAtOne ((T.p : O) ^ T.multinomialExponent k))

/-- With no average, the map `Av_∅` is `p ^ (N c₀)` times the identity, where
`c₀ = T.multinomialExponent k`. -/
lemma partialAverage_empty {ℓ : ℕ} (r : ℕ) (I : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)) :
    T.partialAverage n r ℓ I ∅ = (T.p : O) ^ (N * T.multinomialExponent k) • 1 := by
  rw [partialAverage, piecewise_empty, frobContraction_evalAtOne, ← pow_mul, mul_comm]

/-- Let `T` be a Frobenius cycle over a domain `O` of characteristic `0` in which `p` is not a unit.
Let `r = a + 1`, `N n k (ℓ + 2) ≤ P ^ ℓ` and `ℓ ≤ N`, and put `c* = 3 k c`. Let the `I j` be
averages; they are linear forms on polynomials in a generic matrix, invariant under the Levi
subgroup of the blocks of sizes `r` and `k - r`, that vanish on the monomials of row weight above
`2 c* P ^ ℓ`. Let `Av = T.partialAverage n r ℓ I univ` be the matrix obtained from the substitution
of `N` generic matrices by applying `I j` in the `j`-th one for every `j`. Then for every
coefficient vector `h`, `w ^ c` divides the coefficient in each Levi translate of `Av h` of each
monomial with defect above `3 c*` at some letter; the defect is the weighted degree for
`T.defectWeight`. -/
lemma partialAverage_univ_mulVec_mem_defectConditions [IsDomain O] [CharZero O] {a r : Fin k}
    {ℓ c : ℕ} (hp : ¬IsUnit (T.p : O)) (ha : a + 1 = r.val)
    (h_size : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ) (hℓ : ℓ ≤ N) {D : ℕ}
    {I : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hI : ∀ j : ZMod N, IsAverage (twoBlock k r) (T.embedding j) (rootVector a r)
      (2 * defectThreshold k c * T.P ^ ℓ) ((T.p : O) ^ T.multinomialExponent k) D (I j))
    (h : Exponents N k n → O) :
    T.partialAverage n r ℓ I univ *ᵥ h ∈
      T.defectConditions n a r (span {T.sqrtPrime ^ c}) (3 * defectThreshold k c) := by
  rintro g hg β ⟨i, h_defect⟩
  obtain ⟨j, rfl⟩ : ∃ j : ZMod N, j + ℓ = i := ⟨i - ℓ, sub_add_cancel i ℓ⟩
  -- The translate by `g` is `I j` applied to the polynomial that remains in the copy `j`.
  have h_invariant : I j ∘ₗ (conjSubst (T.embedding j) g).toLinearMap = I j :=
    LinearMap.ext ((hI j).map_conjSubst g hg)
  have h_value : (T.letterRep n g *ᵥ T.partialAverage n r ℓ I univ *ᵥ h) β =
      I j (T.contractOtherCopies r ℓ I j g h β) := by
    rw [T.map_contractOtherCopies hg fun i ↦ (hI i).map_conjSubst g hg, h_invariant, update_eq_self,
      partialAverage, piecewise_univ]
  rw [mem_span_singleton, h_value]
  -- Modulo `w ^ c` this polynomial has only bad monomials, on which `I j` vanishes.
  refine dvd_dual_apply_of_forall_monomial _ fun α h_coeff ↦ (hI j).map_monomial_eq_zero α ?_
  exact (T.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies hp ha h_size hℓ
    (fun i ↦ (hI i).map_conjSubst) h_coeff).1 h_defect

/-- Let `T` be a Frobenius cycle with `N ≠ 0` letters from a local ring `W` to a commutative ring
`O`, and let `k`, `n`, `r`, `ℓ : ℕ`. Let `g ∈ levi W (twoBlock k r)` be block diagonal with blocks
of sizes `r` and `k - r`, and let `l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)` be a
family of linear forms such that `l i` is invariant under conjugation by `g` through
`T.embedding i` (`conjSubst`) for every `i : ZMod N`. For a letter `j : ZMod N`, vectors
`b`, `h`, `h' : Exponents N k n → O`, and an exponent `α : Fin k × Fin k →₀ ℕ`, the coefficient of
`α` in the `g`-conjugate of
`∑ β : Exponents N k n, (h' β * b β) • T.contractOtherCopies r ℓ l j 1 h β` equals the sum over
`β : Exponents N k n` of `(T.contractOtherCopies r ℓ l j g h β).coeff α` times
`h' ⬝ᵥ (b * T.letterRep n g⁻¹ *ᵥ Pi.single β 1)`. -/
private lemma coeff_conjSubst_sum_smul_contractOtherCopies {r ℓ : ℕ}
    {l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)} {j : ZMod N} {g : GL (Fin k) W}
    (hg : g ∈ levi W (twoBlock k r))
    (hl : ∀ (i : ZMod N) (φ : MvPolynomial (Fin k × Fin k) O),
      l i (conjSubst (T.embedding i) g φ) = l i φ)
    (b h h' : Exponents N k n → O) (α : Fin k × Fin k →₀ ℕ) :
    (conjSubst (T.embedding j) g
      (∑ β : Exponents N k n, (h' β * b β) • T.contractOtherCopies r ℓ l j 1 h β)).coeff α =
      ∑ β : Exponents N k n, (T.contractOtherCopies r ℓ l j g h β).coeff α *
        h' ⬝ᵥ (b * T.letterRep n g⁻¹ *ᵥ Pi.single β 1) := by
  -- The coefficient of `α` in the conjugate of the pairing polynomial is a combination of the
  -- pairings of `h'` with the translates by `g⁻¹` of the monomials `β`. The scalars are
  -- coefficients of `contractOtherCopies` in the frame `g`.
  have h_lhs : (conjSubst (T.embedding j) g
      (∑ β : Exponents N k n, (h' β * b β) • T.contractOtherCopies r ℓ l j 1 h β)).coeff α =
      ∑ γ : Exponents N k n, ∑ β : Exponents N k n,
        (h' γ * b γ) * (T.letterRep n g⁻¹ γ β *
          (T.contractOtherCopies r ℓ l j g h β).coeff α) := by
    rw [map_sum, coeff_sum]
    refine sum_congr rfl fun γ _ ↦ ?_
    rw [map_smul, T.conjSubst_contractOtherCopies_one hg hl,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, coeff_sum, mul_sum]
    refine sum_congr rfl fun β _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rw [h_lhs, sum_comm]
  refine sum_congr rfl fun β _ ↦ ?_
  rw [mulVec_single_one, dotProduct, mul_sum]
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [Pi.mul_apply, col_apply, ← mul_assoc,
    mul_comm _ ((T.contractOtherCopies r ℓ l j g h β).coeff α), mul_assoc]

/-- Let `T` be a Frobenius cycle over a valuation domain `O` of characteristic `0` in which `p` is
not a unit. Let `r = a + 1`, `N n k (ℓ + 2) ≤ P ^ ℓ` and `ℓ ≤ N`, and put `c* = 3 k c` and
`c₀ = T.multinomialExponent k`. Let the `I j` be averages up to the degree `N n k (ℓ + 2) P ^ ℓ`,
whose bad monomials are those of row weight above `2 c* P ^ ℓ`. The matrix
`Av_J = T.partialAverage n r ℓ I J` arises from the substitution of `N` generic matrices by applying
`I i` in the `i`-th one for `i ∈ J`, and `p ^ c₀` times the evaluation at `1` for `i ∉ J`. Let the
weights `b` define a pairing `⟨h, h'⟩ = ∑_β h'_β b_β h_β` that makes the matrices of `g` and `gᵀ`
adjoint, with `b b' = p ^ (N c₀)`. Let `h' ∈ T.allEdgesForms k n r`: it is `w ^ (-m) Δ f` for a
vector `f` over `O` with `w ^ (-m) Δ g f` integral for all `g ∈ GL_k(W)`, where
`Δ = T.depthScaling k n r` is a diagonal matrix of powers of `w`. Then
`⟨Av_{J ∪ {j}} h, h'⟩ ≡ ⟨Av_J h, h'⟩` modulo `w ^ c` for `j ∉ J`. -/
lemma pow_dvd_pairing_partialAverage_insert_sub [IsDomain O] [CharZero O] {a r : Fin k} {ℓ c : ℕ}
    (hp : ¬IsUnit (T.p : O))
    (ha : a + 1 = r.val) (h_size : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ) (hℓ : ℓ ≤ N)
    {I : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O)}
    (hI : ∀ j : ZMod N, IsAverage (twoBlock k r) (T.embedding j) (rootVector a r)
      (2 * defectThreshold k c * T.P ^ ℓ) ((T.p : O) ^ T.multinomialExponent k)
      (N * n * k * (ℓ + 2) * T.P ^ ℓ) (I j))
    {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b') {J : Finset (ZMod N)} {j : ZMod N}
    (hj : j ∉ J) (h : Exponents N k n → O) {h' : Exponents N k n → O}
    (hh' : h' ∈ T.allEdgesForms k n r) :
    T.sqrtPrime ^ c ∣ h' ⬝ᵥ (b * T.partialAverage n r ℓ I (insert j J) *ᵥ h) -
      h' ⬝ᵥ (b * T.partialAverage n r ℓ I J *ᵥ h) := by
  -- The difference is `(I j - ev) ψ` for the pairing `ψ` of `h'` with the polynomials that remain
  -- in the copy `j`. It is enough to show that the bad monomials of the conjugates of `ψ` have
  -- coefficients divisible by `w ^ c` (`coeff_conjSubst_sum_smul_contractOtherCopies`).
  let ev : Dual O (MvPolynomial (Fin k × Fin k) O) :=
    evalAtOne ((T.p : O) ^ T.multinomialExponent k)
  let l : ZMod N → Dual O (MvPolynomial (Fin k × Fin k) O) := J.piecewise I fun _ ↦ ev
  have hl (i : ZMod N) (u : GL (Fin k) W) (hu : u ∈ levi W (twoBlock k r))
      (φ : MvPolynomial (Fin k × Fin k) O) : l i (conjSubst (T.embedding i) u φ) = l i φ := by
    dsimp only [l]
    by_cases hi : i ∈ J
    · rw [piecewise_eq_of_mem J I _ hi, (hI i).map_conjSubst u hu]
    · rw [piecewise_eq_of_notMem J I _ hi, evalAtOne_conjSubst]
  let ψ : MvPolynomial (Fin k × Fin k) O :=
    ∑ β : Exponents N k n, (h' β * b β) • T.contractOtherCopies r ℓ l j 1 h β
  have hψ (m : Dual O (MvPolynomial (Fin k × Fin k) O)) :
      m ψ = h' ⬝ᵥ (b * T.frobContraction n r ℓ (update l j m) *ᵥ h) := by
    rw [map_sum, dotProduct]
    refine sum_congr rfl fun β _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul, T.map_contractOtherCopies_one, Pi.mul_apply, mul_assoc]
  have h_degree : ψ.totalDegree ≤ N * n * k * (ℓ + 2) * T.P ^ ℓ := (mem_restrictTotalDegree ..).1 <|
    sum_mem fun β _ ↦ Submodule.smul_mem _ _ (T.contractOtherCopies_one_mem_restrictTotalDegree h β)
  have h_update_ev : update l j ev = l :=
    update_eq_self_iff.2 (piecewise_eq_of_notMem J I (fun _ ↦ ev) hj).symm
  suffices h_mem : I j ψ - ev ψ ∈ span {T.sqrtPrime ^ c} by
    rwa [hψ, hψ, h_update_ev, mem_span_singleton, ← piecewise_insert] at h_mem
  refine (hI j).sub_evalAtOne_mem (span {T.sqrtPrime ^ c}) ψ h_degree fun g hg α h_bad ↦ ?_
  have h_coeff : (conjSubst (T.embedding j) g ψ).coeff α = ∑ β : Exponents N k n,
      (T.contractOtherCopies r ℓ l j g h β).coeff α *
        h' ⬝ᵥ (b * T.letterRep n g⁻¹ *ᵥ Pi.single β 1) :=
    T.coeff_conjSubst_sum_smul_contractOtherCopies hg (fun i ↦ hl i g hg) b h h' α
  rw [mem_span_singleton, h_coeff]
  refine dvd_sum fun β _ ↦ ?_
  by_cases h_dvd : T.sqrtPrime ^ c ∣ (T.contractOtherCopies r ℓ l j g h β).coeff α
  · exact h_dvd.mul_right _
  · -- As `α` is bad, the defect of `β` is large, so the pairing is divisible by `w ^ c`.
    have h_defect : defectThreshold k c < (exponentOf β).weight (T.defectWeight (j + ℓ) a r) :=
      (T.lt_weight_and_lt_defect_of_not_dvd_coeff_contractOtherCopies hp ha h_size hℓ hl
        h_dvd).2 h_bad
    have h_lt : a < r := Fin.lt_def.2 (ha ▸ Nat.lt_succ_self a.val)
    exact (hb.pow_dvd_pairing_letterRep T h_lt hh' (inv_mem hg) h_defect).mul_left _

/-- The averaging map. Let `T` be a Frobenius cycle (`P = T.P`, `w = T.sqrtPrime`, `w ^ 2 = p`)
over a valuation domain `O` of characteristic
`0` in which `p` is not a unit. Vectors are coefficient vectors of polynomials of degree `n` in each
of `N` groups of `k` variables, on which `GL_k(W)` acts by `T.letterRep n`. Let `r = a + 1`,
`N = 2 ℓ` and `N k (ℓ + 2) n + n + k < P ^ ℓ`. Put `c* = 3 k c` and
`c₀ = T.multinomialExponent k = k² log_p P^N`. Let the weights `b` define a pairing
`⟨h, h'⟩ = ∑_β h'_β b_β h_β` that makes the matrices of `g` and `gᵀ` adjoint, with
`b b' = p ^ (N c₀)`. For every `c` there is a matrix `Av` with two properties.
* For all `h` and all `g` in the Levi subgroup of the blocks of sizes `r` and `k - r`, `w ^ c`
  divides the coefficient in `g Av h` of each monomial with defect above `3 c*` at some letter `i`;
  the defect is the weighted degree for the weights `T.defectWeight i a r`.
* `⟨Av h, h'⟩ ≡ p ^ (N c₀) ⟨h, h'⟩` modulo `w ^ c` for all `h` and all
  `h' ∈ T.allEdgesForms k n r`. -/
theorem exists_average_mem_defectConditions_and_dvd_sub [IsDomain O] [CharZero O] {a r : Fin k}
    [ValuationRing O] (hp : ¬IsUnit (T.p : O)) (ha : a + 1 = r.val) {ℓ : ℕ}
    (hℓ : ℓ + ℓ = N) (h_size : N * k * (ℓ + 2) * n + n + k < T.P ^ ℓ)
    {b b' : Exponents N k n → O} (hb : T.IsEdgePairing b b') (c : ℕ) :
    ∃ Av : Matrix (Exponents N k n) (Exponents N k n) O,
      (∀ h : Exponents N k n → O,
        Av *ᵥ h ∈ T.defectConditions n a r (span {T.sqrtPrime ^ c}) (3 * defectThreshold k c)) ∧
      ∀ (h : Exponents N k n → O), ∀ h' ∈ T.allEdgesForms k n r,
        T.sqrtPrime ^ c ∣ h' ⬝ᵥ (b * Av *ᵥ h) -
          (T.p : O) ^ (N * T.multinomialExponent k) * h' ⬝ᵥ (b * h) := by
  have h_eq : N * n * k * (ℓ + 2) = N * k * (ℓ + 2) * n := by
    rw [mul_right_comm N n k, mul_right_comm (N * k) n (ℓ + 2)]
  have h_small : N * n * k * (ℓ + 2) ≤ T.P ^ ℓ := by
    rw [h_eq]
    exact ((Nat.le_add_right _ n).trans (Nat.le_add_right _ k)).trans h_size.le
  have hℓ_le : ℓ ≤ N := hℓ ▸ Nat.le_add_right ℓ ℓ
  -- `D` bounds the degree in one copy; it is small against `P ^ N`, so the averages exist.
  let D : ℕ := N * n * k * (ℓ + 2) * T.P ^ ℓ
  have hD : D + k < T.P ^ N := by
    have h1 : D + k < (N * k * (ℓ + 2) * n + 1) * T.P ^ ℓ := by
      rw [add_mul, one_mul, ← h_eq]
      exact Nat.add_lt_add_left ((Nat.le_add_left k _).trans_lt h_size) D
    have h2 : (N * k * (ℓ + 2) * n + 1) * T.P ^ ℓ ≤ T.P ^ N :=
      (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt
        (((Nat.le_add_right _ n).trans (Nat.le_add_right _ k)).trans_lt h_size))).trans_eq
        (by rw [← pow_add, hℓ])
    exact h1.trans_le h2
  have hD_pow : D < T.p ^ (T.frobExp * N) := by
    rw [pow_mul]
    exact (Nat.le_add_right D k).trans_lt hD
  have h_exists (j : ZMod N) : ∃ I : Dual O (MvPolynomial (Fin k × Fin k) O),
      IsAverage (twoBlock k r) (T.embedding j) (rootVector a r) (2 * defectThreshold k c * T.P ^ ℓ)
        ((T.p : O) ^ T.multinomialExponent k) D I :=
    exists_isAverage (twoBlock k r) (T.embedding j) T.prime hp (T.frobExp * N) hD_pow
      (hD.le.trans_eq T.card_residueField.symm) _ _
  choose I hI using h_exists
  refine ⟨T.partialAverage n r ℓ I univ,
    T.partialAverage_univ_mulVec_mem_defectConditions hp ha h_small hℓ_le hI, fun h h' hh' ↦ ?_⟩
  -- Add the differences along a chain of subsets that starts at `∅`.
  have h_chain (J : Finset (ZMod N)) :
      T.sqrtPrime ^ c ∣ h' ⬝ᵥ (b * T.partialAverage n r ℓ I J *ᵥ h) -
        (T.p : O) ^ (N * T.multinomialExponent k) * h' ⬝ᵥ (b * h) := by
    induction J using Finset.induction_on with
    | empty =>
      rw [partialAverage_empty, smul_mulVec, one_mulVec, mul_smul_comm, dotProduct_smul,
        smul_eq_mul, sub_self]
      exact dvd_zero _
    | insert j J hj ih =>
      have h_add := dvd_add
        (T.pow_dvd_pairing_partialAverage_insert_sub hp ha h_small hℓ_le hI hb hj h hh') ih
      rwa [sub_add_sub_cancel] at h_add
  exact h_chain univ

end FrobeniusCycle

end New

end
