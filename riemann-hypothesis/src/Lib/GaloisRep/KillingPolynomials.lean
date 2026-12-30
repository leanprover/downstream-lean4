module

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.PicardGroup
public import Lib.GaloisRep.Main.Defs
public import Lib.General.LinearAlgebra.MatrixPolynomials
import TauCeti.Combinatorics.Additive.FreeIntegers
import TauCeti.LinearAlgebra.LinearIndependent.Evaluation
import TauCeti.LinearAlgebra.Matrix.Rank.DiagonalPowMinor
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import TauCeti.LinearAlgebra.Matrix.Rank.DiagonalPowMinor

/-!
# Free cocharacter weights force rank n and identify killing polynomials

A Galois representation that is only known to be killed, for most Frobenius elements (the filter
`New.mostFrobenii`), by monic polynomials of degree `n` is shown to have rank `n`, given that the
span of its image contains the diagonal matrices and that a one-parameter torus with `n` free
weights (`New.HasNoSmallRelations`) lies in the Zariski closure of a conjugate of the image of every
neighbourhood of `1`.

* `New.powMinor y m a`: a minor of order `m` of the matrix whose column `j < m` lists the entries of
  `y ^ j`. Over a field all of them vanish exactly when `1, y, …, y ^ (m - 1)` are linearly
  dependent.
* `New.exists_factor_charpoly`: over an integrally closed domain, if these minors all vanish, a
  factor of degree less than `m` of the characteristic polynomial of `y` kills `y`.
* `New.HasNoSmallRelations.inv_scalar_on_blocks`: if these minors vanish, with `m ≤ n + 1` and `c`
  surjective, for `diagonal (T ∘ e ∘ c) * x` over the Laurent polynomials, then `n < m` and on each
  fibre of `c` the block of `x⁻¹` is a scalar matrix.
* `New.card_eq_and_charpoly_eq`: the rank is `n` and the polynomials are the characteristic
  polynomials.

Notions from other files:
* `New.Ω`: the field `Ω` is an algebraic closure of `ℚ`: it has characteristic zero, is
  algebraically closed and is algebraic over `ℚ`.
* `New.HasNoSmallRelations e`: for `e : Fin n → ℤ`, distinct exponent vectors `α` of the same total
  degree at most `(n + 1) ^ 2` have distinct weights `∑ i, α i * e i`.
* `New.FrobeniusDatum E`: a place of degree one of `E` with a Frobenius element `frob` above it.
* `New.mostFrobenii E`: the filter of sets of such data that, inside every nonempty open set of
  `Gal(Ω/E)`, contain all data at almost all places whose Frobenius lies in a smaller nonempty open
  set.
* `T i`: the monomial of degree `i` in the Laurent polynomials `k[T;T⁻¹]`.

## Relation to the literature

Known result: Rank n and characteristic polynomials from Frobenius polynomial relations. Let a
continuous representation have image spanning the diagonal matrices, and let monic degree-n
polynomials kill it at most Frobenius elements. If a cocharacter with free (very different)
exponents constrains it, then its rank is n and the polynomials are its characteristic polynomials
at most Frobenius elements. This is one step inside the known construction of Galois representations
for definite unitary groups. In the literature, Frobenius polynomial relations on a dense set
determine a representation when the n-dimensional one is known and large. Related work:
Boston–Lenstra–Ribet 1991; Nekovář, Eichler–Shimura relations and semisimplicity, 2018;
Fayad–Nekovář 2019; Harris–Taylor 2001, VII.1.8.

See also `Lib.GaloisRep.Main.OddRank`.
-/

@[expose] public section

namespace New

open Matrix MvPolynomial Polynomial Finset Algebra Fintype Submodule Function ConjAct
  LaurentPolynomial Fin Filter

variable {k K N R S A : Type} [NormedField k] [Fintype N] [DecidableEq N] [CommRing R] [CommRing S]
  {m n : ℕ} {e : Fin n → ℤ}
  (y : Matrix N N R) [NormedField K] [NormedAlgebra K k] [CommRing A] [Algebra A R] [Algebra A S]

/-- The minor of order `m`, at the rows `a 0, …, a (m - 1)`, of the matrix with rows indexed by
`N × N` whose column `j < m` lists the entries of the square matrix `y ^ j`: its entry at `(i, j)`
is the entry of `y ^ j` at the place `a i`. -/
noncomputable abbrev powMinor (m : ℕ) (a : Fin m → N × N) : R :=
  (of (flip (fun j : Fin m ↦ uncurry (y ^ j.val)) ∘ a)).det

/-- Transpose the columns of powers to match Tau Ceti's rows. -/
private lemma powMinor_eq_matrix_powMinor (a : Fin m → N × N) :
    powMinor y m a = y.powMinor m a := by
  rw [Matrix.powMinor_def, ← det_transpose ((y.powRows m).submatrix id a)]
  apply congrArg Matrix.det
  ext i j : 1
  simp [Matrix.powRows_apply, flip, uncurry]

/-- An algebra map `φ` takes `powMinor y m a` to `powMinor (φ.mapMatrix y) m a`. -/
@[simp]
lemma map_powMinor (a : Fin m → N × N) (φ : R →ₐ[A] S) :
    φ (powMinor y m a) = powMinor (φ.mapMatrix y) m a := by
  have h_pow (j : ℕ) : y.map φ ^ j = (y ^ j).map φ := (map_pow φ.mapMatrix y j).symm
  rw [powMinor, powMinor, φ.map_det]
  congr 1
  ext i j
  simp [h_pow, flip, uncurry]

/-- Let `y` be a square matrix over an integrally closed domain `R`. If all minors `powMinor y m a`
of its first `m` powers vanish, then `y.charpoly = p * q` with `p` of degree less than `m` and
`p(y) = 0`. -/
lemma exists_factor_charpoly [IsDomain R] [IsIntegrallyClosed R]
    (h_minor : ∀ a : Fin m → N × N, powMinor y m a = 0) :
    ∃ p q : R[X], y.charpoly = p * q ∧ p.natDegree < m ∧ p.aeval y = 0 := by
  -- Over the fraction field the first `m` powers of `y` are dependent.
  let F : Type := FractionRing R
  let z : Matrix N N F := (ofId R F).mapMatrix y
  have h_lt : (minpoly F z).natDegree < m := by
    by_contra! h_le
    have hz_minor (a : Fin m → N × N) : powMinor z m a = 0 := by
      rw [← map_powMinor y a (ofId R F), h_minor a, map_zero]
    have h_pow : LinearIndependent F fun j : Fin m ↦ z ^ (j : ℕ) :=
      (linearIndependent_pow z).comp (castLE h_le) (castLE_injective h_le)
    exact TauCeti.det_eval_eq_zero_iff_not_linearIndependent.mp hz_minor
      (h_pow.of_comp (LinearEquiv.curry (R := F) (M := F) (V := N) (V₂ := N)).toLinearMap)
  -- By Gauss's lemma the minimal polynomial comes from a monic factor `p` of `y.charpoly`.
  have h_monic : (minpoly F z).Monic := minpoly.monic z.isIntegral
  have h_dvd : minpoly F z ∣ y.charpoly.map (algebraMap R F) :=
    z.minpoly_dvd_charpoly.trans (charpoly_map y (algebraMap R F)).dvd
  obtain ⟨p, hp⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd F y.charpoly_monic h_dvd
  rw [h_monic.leadingCoeff, map_one, mul_one] at hp
  have hi := IsFractionRing.injective R F
  simp only [← hp, ← hi.monic_map_iff, natDegree_map_eq_of_injective hi] at h_monic h_lt h_dvd
  obtain ⟨q, hq⟩ : p ∣ y.charpoly := (map_dvd_map (algebraMap R F) hi h_monic).mp h_dvd
  -- The image of `p(y)` over `F` is `p(z)`, a value of the minimal polynomial of `z`.
  have hz_root : (ofId R F).mapMatrix (p.aeval y) = 0 := by
    rw [← aeval_algHom_apply, ← Polynomial.aeval_map_algebraMap F, hp, minpoly.aeval]
  exact ⟨p, q, hq, h_lt, Matrix.map_injective hi (by simpa [ofId] using hz_root)⟩

/-- Let `c : N → Fin n` and let `x` be a matrix over `k`. Each minor `powMinor` of order `m` of
the product of the diagonal matrix with entries `X (c a)` and `x`, over the polynomials in the
variables `X i`, is homogeneous of degree `∑ i : Fin m, i`. -/
private lemma isHomogeneous_powMinor_diagonal_X_mul (c : N → Fin n) (x : Matrix N N k)
    (a : Fin m → N × N) :
    (powMinor (diagonal (X ∘ c) * x.map MvPolynomial.C) m a).IsHomogeneous
      (∑ i : Fin m, (i : ℕ)) := by
  set y : Matrix N N (MvPolynomial (Fin n) k) := diagonal (X ∘ c) * x.map MvPolynomial.C
  -- Each entry of `y ^ j` is homogeneous of degree `j`.
  have hy (j : ℕ) : ∀ a b : N, ((y ^ j) a b).IsHomogeneous j := by
    induction j with
    | zero => simp [← totalDegree_zero_iff_isHomogeneous, Matrix.one_apply, apply_ite]
    | succ j ih =>
      simp_all [y, pow_add, Matrix.mul_apply, diagonal, mul_comm (X _), isHomogeneous_C_mul_X,
        IsHomogeneous.mul, IsHomogeneous.sum]
  -- In the Leibniz formula each product `∏ i, (y ^ i) (a (σ i))` has degree `∑ i, i`.
  rw [powMinor, det_apply']
  refine IsHomogeneous.sum (h := fun σ _ ↦ ?_)
  rw [← map_intCast (MvPolynomial.C : k →+* MvPolynomial (Fin n) k)]
  exact (IsHomogeneous.prod (h := fun (i : Fin m) _ ↦ hy i (a (σ i)).fst (a (σ i)).snd)).C_mul _

/-- Let the weights `e : Fin n → ℤ` be free (`HasNoSmallRelations e`: distinct exponent vectors of
one total degree at most `(n + 1) ^ 2` have distinct weights `∑ i, α i * e i`), let `c : N → Fin n`,
let `x` be an invertible matrix over `k` and let `m ≤ n + 1`. If all minors `powMinor` of order `m`
of the product of the diagonal matrix with entries `T (e (c a))` and `x` over `k[T;T⁻¹]` vanish,
then so do those of the product of the diagonal matrix with entries `X (c a)` and `x` over the
polynomials in the variables `X i`. -/
private lemma powMinor_diagonal_X_mul_eq_zero {c : N → Fin n} (he : HasNoSmallRelations e)
    {x : GL N k} (hm_le : m ≤ n + 1)
    (h_vanish : ∀ a : Fin m → N × N,
      powMinor (diagonal (T ∘ e ∘ c) * (x : Matrix N N k).map LaurentPolynomial.C) m a = 0)
    (a : Fin m → N × N) :
    powMinor (diagonal (X ∘ c) * (x : Matrix N N k).map MvPolynomial.C) m a = 0 := by
  set y : Matrix N N (MvPolynomial (Fin n) k) :=
    diagonal (X ∘ c) * (x : Matrix N N k).map MvPolynomial.C
  -- The substitution `X i ↦ T (e i)` sends the minor to zero.
  let ψ : MvPolynomial (Fin n) k →ₐ[k] k[T;T⁻¹] :=
    AddMonoidAlgebra.mapDomainAlgHom k k (Finsupp.weight e)
  have hψ_X (i : Fin n) : ψ (X i) = T (e i) := by
    simp [ψ, MvPolynomial.X, ← MvPolynomial.single_eq_monomial, Finsupp.weight_single]
  have h_subst : ψ.mapMatrix y =
      diagonal (T ∘ e ∘ c) * (x : Matrix N N k).map LaurentPolynomial.C := by
    ext i j
    simp [y, hψ_X, LaurentPolynomial.algebraMap_apply]
  have h_zero : ψ (powMinor y m a) = 0 := by rw [map_powMinor, h_subst, h_vanish a]
  -- The monomials of the minor have one degree `≤ (n + 1) ^ 2`, so by freeness the substitution
  -- keeps them apart.
  have h_deg : ∑ i : Fin m, (i : ℕ) ≤ (n + 1) ^ 2 := by
    grw [isLt, ← hm_le]
    simp [sq]
  have h_inj : Set.InjOn (Finsupp.weight e) (powMinor y m a).support :=
    (he (∑ i : Fin m, (i : ℕ)) h_deg).mono
      ((homogeneousSubmodule_eq_finsupp_supported (Fin n) k (∑ i : Fin m, (i : ℕ))).le
        (isHomogeneous_powMinor_diagonal_X_mul c x a))
  -- As `ψ` is injective on the monomials of the minor, the minor is zero.
  have h_support : (ψ (powMinor y m a)).coeff.support =
      (powMinor y m a).support.image (Finsupp.weight e) :=
    Finsupp.mapDomain_support_of_injOn _ h_inj
  rw [h_zero] at h_support
  simpa using h_support.symm

/-- The matrix `diagonal (X ∘ c) * x` over `MvPolynomial (Fin n) k` obtained by scaling row `a` of
`x` by the variable `X (c a)`. -/
private noncomputable abbrev diagonalXMul (c : N → Fin n) (x : Matrix N N k) :
    Matrix N N (MvPolynomial (Fin n) k) :=
  diagonal (X ∘ c) * x.map MvPolynomial.C

/-- In its own variable and the `X i` together, the characteristic polynomial of
`diagonalXMul c x` has total degree at most `card N`. -/
private lemma totalDegree_charpoly_diagonalXMul_le (c : N → Fin n) (x : Matrix N N k) :
    ((optionEquivLeft k (Fin n)).symm (diagonalXMul c x).charpoly).totalDegree ≤ card N := by
  -- In the Leibniz formula each of the `card N` factors has total degree at most one.
  suffices h : MvPolynomial.totalDegree (∑ σ : Equiv.Perm N, Equiv.Perm.sign σ • ∏ i : N,
      ((if σ i = i then MvPolynomial.X none else 0) -
        MvPolynomial.X (some (c (σ i))) * MvPolynomial.C (x (σ i) i))) ≤ card N by
    simpa [charpoly, det_apply, diagonalXMul, charmatrix, diagonal_apply, apply_ite] using h
  grw (transparency := .default) [totalDegree_finsetSum, totalDegree_smul_le,
    totalDegree_finsetProd, totalDegree_sub, totalDegree_mul]
  simp [ite_apply, apply_ite]

/-- If the product of `p` and a nonzero polynomial `q` over `MvPolynomial (Fin n) k` has total
degree in all variables (polynomial variable plus `X i`) at most its degree in the polynomial
variable, then every monomial `α` appearing in `p.coeff 0` has degree `∑ i, α i ≤ p.natDegree`. -/
private lemma sum_le_natDegree_of_totalDegree_mul_le {p q : (MvPolynomial (Fin n) k)[X]}
    (hq : q ≠ 0)
    (h_total : ((optionEquivLeft k (Fin n)).symm (p * q)).totalDegree ≤ (p * q).natDegree)
    {α : Fin n →₀ ℕ} (hα : (p.coeff 0).coeff α ≠ 0) :
    ∑ i, α i ≤ p.natDegree := by
  set Φ : (MvPolynomial (Fin n) k)[X] ≃ₐ[k] MvPolynomial (Option (Fin n)) k :=
    (optionEquivLeft k (Fin n)).symm with hΦ
  -- The nonzero coefficient of `p.coeff 0` forces `p` to be nonzero.
  have hp : p ≠ 0 := by
    rintro rfl
    exact hα (by simp)
  have hp_ne : Φ p ≠ 0 := by aesop
  have hq_ne : Φ q ≠ 0 := by aesop
  -- Total degrees add, that of `α` is at most that of `p`, and that of `q` is at least
  -- `q.natDegree`; so `α` has degree at most `p.natDegree`.
  have hα_p : ∑ i, α i ≤ (Φ p).totalDegree := calc
    ∑ i, α i ≤ (p.coeff 0).totalDegree := by
      simpa [α.sum_fintype] using le_totalDegree (mem_support_iff.mpr hα)
    _ ≤ (Φ p).totalDegree := by
      simpa [hΦ] using totalDegree_coeff_optionEquivLeft_le (p := Φ p) (i := 0)
  have hq_le : q.natDegree ≤ (Φ q).totalDegree := by
    simpa [hΦ, ← natDegree_optionEquivLeft] using degreeOf_le_totalDegree (Φ q) none
  have h_add : (Φ p).totalDegree + (Φ q).totalDegree ≤ p.natDegree + q.natDegree := by
    rw [← totalDegree_mul_of_isDomain hp_ne hq_ne, ← map_mul]
    grw [h_total, natDegree_mul_le]
  lia

namespace HasNoSmallRelations

variable {c : N → Fin n} (he : HasNoSmallRelations e) (hc : Surjective c) {x : GL N k}
include he hc

/-- Let the weights `e : Fin n → ℤ` be free (`HasNoSmallRelations e`: distinct exponent vectors of
one total degree at most `(n + 1) ^ 2` have distinct weights `∑ i, α i * e i`), let `c : N → Fin n`
be onto, let `x` be an invertible matrix over `k`, let `m ≤ n + 1`, and let `y` be the product, over
the Laurent polynomials `k[T;T⁻¹]`, of the diagonal matrix with entries `T (e (c a))` and `x`.
Suppose every `powMinor y m a` vanishes, where `powMinor y m a` is the `m × m` minor at rows
`a 0, …, a (m - 1)` of the matrix with rows indexed by `N × N` whose column `j < m` lists the
entries of `y ^ j`. Then `n < m`, and for `a ≠ b` with `c a = c b` the inverse `x⁻¹` has entry `0`
at `(a, b)` and equal entries at `(a, a)` and `(b, b)`. -/
lemma inv_scalar_on_blocks (hm_le : m ≤ n + 1)
    (h_vanish : ∀ a : Fin m → N × N,
      powMinor (diagonal (T ∘ e ∘ c) * (x : Matrix N N k).map LaurentPolynomial.C) m a = 0) :
    n < m ∧
      ∀ {a b : N}, c a = c b → a ≠ b → x⁻¹ a b = 0 ∧ x⁻¹ a a = x⁻¹ b b := by
  -- Replace `T (e i)` by variables `X i`. The minors still vanish, so a factor `p` of the
  -- characteristic polynomial of the resulting matrix `y` has degree `< m` and kills `y`.
  -- Its constant term is divisible by every `X i`, which forces the degree `n` and the monomial
  -- `∏ i, X i`; the coefficient of this monomial in `p(y) x⁻¹ = 0` gives the entries of `x⁻¹`.
  let y : Matrix N N (MvPolynomial (Fin n) k) := diagonalXMul c x.val
  obtain ⟨p, q, hq, _, hp_root⟩ :=
    exists_factor_charpoly y (powMinor_diagonal_X_mul_eq_zero he hm_le h_vanish)
  -- As `det y ≠ 0`, the constant term of `p` contains a monomial `α`.
  have h_det : y.det ≠ 0 := by simpa [y, diagonalXMul, prod_eq_zero_iff] using (x.map _).det_ne_zero
  obtain ⟨hp_const, hq_const⟩ : p.coeff 0 ≠ 0 ∧ q.coeff 0 ≠ 0 := by
    simpa [det_eq_sign_charpoly_coeff, hq] using h_det
  obtain ⟨α, hα⟩ := ne_zero_iff.mp hp_const
  -- In its own variable and the `X i` together, `y.charpoly` has total degree at most `card N`,
  -- its degree in its own variable; so `α` has degree at most `p.natDegree`.
  have h_total : ((optionEquivLeft k (Fin n)).symm (p * q)).totalDegree ≤ (p * q).natDegree := by
    rw [← hq, y.charpoly_natDegree_eq_dim]
    exact totalDegree_charpoly_diagonalXMul_le c x.val
  have hα_le : ∑ i, α i ≤ p.natDegree :=
    sum_le_natDegree_of_totalDegree_mul_le (by rintro rfl; simp at hq_const) h_total hα
  -- Write `0 = p(y) = y * (r(y) * y + p₁) + p₀` with `r = p.divX.divX`. Row `a` of `y` is
  -- divisible by `X (c a)`, so `p₀` is, and every variable occurs in `α`.
  have hp_split : p = Polynomial.X * (p.divX.divX * Polynomial.X + Polynomial.C (p.divX.coeff 0)) +
      Polynomial.C (p.coeff 0) := by rw [p.divX.divX_mul_X_add, p.X_mul_divX_add]
  have hα_pos : 1 ≤ ⇑α := by
    refine hc.forall.mpr fun a ↦ Nat.pos_of_ne_zero fun hα_zero ↦ hα ?_
    -- If `α` missed the variable `X (c a)`, only `p₀` would contribute to the coefficient of `α`.
    have h_coeff : ((p.aeval y) a a).coeff α = 0 := by simp [hp_root]
    rw [hp_split] at h_coeff
    simpa [y, diagonalXMul, algebraMap, comp_def, mul_assoc, coeff_X_mul', hα_zero] using h_coeff
  -- Now `n ≤ ∑ i, α i ≤ p.natDegree < m ≤ n + 1`, so each variable occurs once.
  have h_card : n ≤ ∑ i, α i := by simpa using sum_mono hα_pos
  have hα_one : ⇑α = 1 := by
    by_contra h_ne
    have : n < ∑ i, α i := by simpa using sum_strictMono (hα_pos.lt_of_ne' h_ne)
    lia
  have h_squarefree : α = Finsupp.equivFunOnFinite.symm 1 := by
    ext i
    simpa using congrFun hα_one i
  exact ⟨by lia, fun hab hne ↦
    Matrix.inv_scalar_on_blocks_of_aeval_diagonal_X_mul_eq_zero hp_root
      (h_squarefree ▸ hα) hab hne⟩

/-- Let the weights `e : Fin n → ℤ` be free, let `c : N → Fin n` be onto, let `x` be an invertible
matrix over `k`. If all minors `powMinor` of order `m` of the product of the
diagonal matrix with entries `T (e (c a))` and `x` over `k[T;T⁻¹]` vanish, then `n < m`. -/
private lemma lt_of_powMinor_eq_zero
    (h_vanish : ∀ a : Fin m → N × N,
      powMinor (diagonal (T ∘ e ∘ c) * (x : Matrix N N k).map LaurentPolynomial.C) m a = 0) :
    n < m := by
  by_cases hm_le : m ≤ n + 1
  · exact (he.inv_scalar_on_blocks hc hm_le h_vanish).left
  · exact (Nat.le_succ n).trans_lt (lt_of_not_ge hm_le)

/-- Let the weights `e : Fin n → ℤ` be free, let `c : N → Fin n` be onto, let `x` be an invertible
matrix over `k` and let `m ≤ n + 1`. If all minors `powMinor` of order `m` of the product of the
diagonal matrix with entries `T (e (c a))` and `x` over `k[T;T⁻¹]` vanish, then for `a ≠ b` with
`c a = c b` the inverse `x⁻¹` has entry `0` at `(a, b)` and equal entries at `(a, a)` and `(b, b)`.
-/
private lemma inv_apply_eq_zero_and_eq_of_powMinor_eq_zero (hm_le : m ≤ n + 1)
    (h_vanish : ∀ a : Fin m → N × N,
      powMinor (diagonal (T ∘ e ∘ c) * (x : Matrix N N k).map LaurentPolynomial.C) m a = 0)
    {a b : N} (hab : c a = c b) (hne : a ≠ b) : x⁻¹ a b = 0 ∧ x⁻¹ a a = x⁻¹ b b :=
  (he.inv_scalar_on_blocks hc hm_le h_vanish).2 hab hne

end HasNoSmallRelations

/-- If a nonzero polynomial `p` of degree less than `m` kills the matrix `M` over `K`, then all
minors `powMinor (φ M) m a` vanish, for any `K`-algebra map `φ` into the matrices over `k`. -/
private lemma powMinor_eq_zero_of_aeval_eq_zero (φ : Matrix N N K →ₐ[K] Matrix N N k)
    {M : Matrix N N K} {p : K[X]} (hp : p ≠ 0) (h_root : p.aeval M = 0)
    (h_deg : p.natDegree < m) : powMinor (φ M) m = 0 := by
  have h_map_root : (p.map (algebraMap K k)).aeval (φ M) = 0 := by
    rw [Polynomial.aeval_map_algebraMap k, aeval_algHom_apply, h_root, map_zero]
  funext a
  rw [powMinor_eq_matrix_powMinor]
  exact Matrix.powMinor_eq_zero_of_aeval_eq_zero (Polynomial.map_ne_zero hp)
    h_map_root (by rwa [natDegree_map_eq_of_injective (algebraMap K k).injective]) a

/-- Let `N` have `n ≥ 1` elements and let a monic polynomial `P` of degree `n` kill the matrix `M`
over `K`. If some minor `powMinor (φ M) n a` is nonzero, for a `K`-algebra map `φ` into the
matrices over `k`, then `P` is the characteristic polynomial of `M`: otherwise `M.charpoly - P`
would be a nonzero polynomial of degree less than `n` that kills `M`. -/
private lemma charpoly_eq_of_powMinor_ne_zero [NeZero n] (φ : Matrix N N K →ₐ[K] Matrix N N k)
    (hN : card N = n) {M : Matrix N N K} {P : K[X]} (h_root : P.aeval M = 0)
    (h_monic : P.IsMonicOfDegree n) (h_minor : powMinor (φ M) n ≠ 0) : M.charpoly = P := by
  have h_char : M.charpoly.IsMonicOfDegree n :=
    ⟨by rw [charpoly_natDegree_eq_dim, hN], charpoly_monic M⟩
  by_contra hne
  have h_sub_root : (M.charpoly - P).aeval M = 0 := by simp [h_root, aeval_self_charpoly]
  exact h_minor (powMinor_eq_zero_of_aeval_eq_zero φ (sub_ne_zero.mpr hne) h_sub_root
    (h_char.natDegree_sub_lt NeZero.out h_monic))

/-- Free weights `e : Fin n → ℤ` are pairwise distinct: apply freeness to the exponent vectors of
degree one. -/
private lemma HasNoSmallRelations.injective (he : HasNoSmallRelations e) : e.Injective := by
  have he_free : TauCeti.HasNoSmallRelations ((n + 1) ^ 2) e :=
    TauCeti.hasNoSmallRelations_iff.mpr fun _ _ hdeg hd hw ↦ he _ hd hdeg rfl hw
  exact he_free.injective (Nat.one_le_pow 2 (n + 1) n.succ_pos)

/-- Let `Q` be an invertible matrix over `k`, let `φ` send a matrix `M` over `K` to `Q * M * Q⁻¹`
over `k`, and let the `K`-subspace `V` contain every diagonal matrix. Then the matrices `φ x`,
`x ∈ V`, do not all have entry `0` at `(a, b)` and equal entries at `(a, a)` and `(b, b)`: for the
diagonal units `Eₜₜ` this would make each `Q a t * Q⁻¹ t a` zero, while their sum over `t` is
`1`. -/
private lemma not_forall_conj_entries_of_diagonal_mem (Q : GL N k)
    {φ : Matrix N N K →ₐ[K] Matrix N N k}
    (hφ : ∀ M : Matrix N N K,
      φ M = (Q : Matrix N N k) * (M.map (algebraMap K k) * (Q : Matrix N N k)⁻¹))
    {V : Submodule K (Matrix N N K)} (h_diag : ∀ v : N → K, diagonal v ∈ V) (a b : N) :
    ¬∀ x ∈ V, φ x a b = 0 ∧ φ x a a = φ x b b := by
  intro h_block
  have h_unit (t : N) : Q a t * (Q : Matrix N N k)⁻¹ t a = 0 := by
    obtain ⟨h_off, h_diag_eq⟩ := h_block (diagonal (Pi.single t 1)) (h_diag (Pi.single t 1))
    have h_off' : (Q : Matrix N N k) a t = 0 ∨ (Q : Matrix N N k)⁻¹ t b = 0 := by
      simpa [hφ, Matrix.mul_apply, diagonal, apply_ite, Pi.single_apply] using h_off
    have h_diag' : (Q : Matrix N N k) a t * (Q : Matrix N N k)⁻¹ t a =
        (Q : Matrix N N k) b t * (Q : Matrix N N k)⁻¹ t b := by
      simpa [hφ, Matrix.mul_apply, diagonal, apply_ite, Pi.single_apply] using h_diag_eq
    rcases h_off' with h_Q | h_Qinv
    · rw [h_Q, zero_mul]
    · rw [h_diag', h_Qinv, mul_zero]
  simpa [Matrix.mul_apply, h_unit] using congrFun₂ Q.val_inv a a

/-- Let `E` be a number field inside `Ω` (`EmbeddedNumberField E`), and let `p` be a property of the
elements of `Gal(Ω/E)`. If every nonempty open set `V` contains a nonempty open set on which `p`
holds, then `p` holds at the Frobenius elements of most Frobenius data. -/
private lemma eventually_mostFrobenii_of_open {E : Type} [Field E] [EmbeddedNumberField E]
    {p : Gal(Ω/E) → Prop}
    (h : ∀ V : Set Gal(Ω/E), IsOpen V → V.Nonempty →
      ∃ O ⊆ V, IsOpen O ∧ O.Nonempty ∧ ∀ g ∈ O, p g) :
    ∀ᶠ y : FrobeniusDatum E in mostFrobenii E, p y.frob := by
  intro V hV hV_ne
  obtain ⟨O, hOV, hO, hO_ne, h_O⟩ := h V hV hV_ne
  refine ⟨O, hOV, hO, hO_ne, .of_forall ?_⟩
  rintro - - s - - - hs_O
  exact h_O s hs_O

/-- Let `e : Fin n → ℤ` be injective and let every `e i` be a value of `κ : N → ℤ`. If all minors
of order `n + 1` of the powers of `diagonal (T ∘ κ)` vanish, then `κ = e ∘ c` for an onto `c`:
otherwise some minor at diagonal places would be a Vandermonde determinant of `n + 1` distinct
monomials. -/
private lemma exists_surjective_comp_eq_of_powMinor_diagonal_eq_zero (he_inj : e.Injective)
    {κ : N → ℤ} (hκ : ∀ i : Fin n, e i ∈ Set.range κ)
    (h_minor : ∀ a : Fin (n + 1) → N × N,
      powMinor (diagonal (T ∘ κ) : Matrix N N k[T;T⁻¹]) (n + 1) a = 0) :
    ∃ c : N → Fin n, Surjective c ∧ e ∘ c = κ := by
  refine Matrix.exists_surjective_comp_eq_of_powMinor_diagonal_single_eq_zero (R := k) he_inj hκ ?_
  rw [Fintype.card_fin]
  simpa only [powMinor_eq_matrix_powMinor, LaurentPolynomial.T, Function.comp_def] using h_minor

/-- If a polynomial relation on `Q * r g` near `1` extends to `diagonal (T ∘ κ) * Q` over
`k[T;T⁻¹]`, and the `m`-th power minors of `φ (r g) = Q * r g * Q⁻¹` vanish on a neighbourhood of
`x`, then they vanish on `diagonal (T ∘ κ) * φ (r x)`. -/
private lemma powMinor_diagonal_mul_eq_zero_of_eventually_eq_zero {E : Type} [Field E]
    [Algebra E Ω] (r : Gal(Ω/E) →* GL N K) (Q : GL N k) (κ : N → ℤ)
    (φ : Matrix N N K →ₐ[K] Matrix N N k)
    (h_φ : ∀ M : Matrix N N K,
      φ M = (Q : Matrix N N k) * (M.map (algebraMap K k) * (Q : Matrix N N k)⁻¹))
    (h_torus : ∀ h : MvPolynomial (N × N) k,
      (∀ᶠ g : Gal(Ω/E) in nhds 1,
        h.aeval ((Q : Matrix N N k) * (r g : Matrix N N K).map (algebraMap K k)).uncurry = 0) →
      h.aeval (diagonal (T ∘ κ) * (Q : Matrix N N k).map LaurentPolynomial.C).uncurry = 0)
    {m : ℕ} (x : Gal(Ω/E)) (h : ∀ᶠ g : Gal(Ω/E) in nhds x, powMinor (φ (r g)) m = 0)
    (a : Fin m → N × N) :
    powMinor (diagonal (T ∘ κ) * (φ (r x)).map LaurentPolynomial.C) m a = 0 := by
  -- Apply `h_torus` to the polynomial `Y ↦ powMinor (Y * Q⁻¹ * φ (r x)) m a`.
  set M : Matrix N N (MvPolynomial (N × N) k) :=
    mvPolynomialX N N k * ((Q : Matrix N N k)⁻¹ * φ (r x)).map MvPolynomial.C
  rw [← map_mul_right_nhds_one x, eventually_map] at h
  have h_poly : (powMinor M m a).aeval
      (diagonal (T ∘ κ) * (Q : Matrix N N k).map LaurentPolynomial.C).uncurry = 0 :=
    h_torus (powMinor M m a) <| h.mono fun g hg ↦ by
      have h_eval (A : Matrix N N k) :
          (mvPolynomialX N N k).map (MvPolynomial.eval A.uncurry) = A :=
        mvPolynomialX_map_eval₂ (RingHom.id k) A
      have h_eq : (Q : Matrix N N k) * (r g : Matrix N N K).map (algebraMap K k) *
          ((Q : Matrix N N k)⁻¹ * φ (r x)) = φ (r (g * x)) := by
        rw [map_mul, Units.val_mul, map_mul, h_φ (r g)]; simp only [mul_assoc]
      simpa [M, h_eval, h_eq, comp_def] using congrFun hg a
  simp only [M, map_powMinor, AlgHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_map, comp_def,
    MvPolynomial.aeval_C] at h_poly
  let B := diagonal (T ∘ κ) * (Q : Matrix N N k).map LaurentPolynomial.C
  have h_eval : (mvPolynomialX N N k).map (MvPolynomial.aeval B.uncurry) = B :=
    mvPolynomialX_map_eval₂ (algebraMap k k[T;T⁻¹]) B
  let C := (Q : Matrix N N k)⁻¹.map LaurentPolynomial.C * (φ (r x)).map LaurentPolynomial.C
  have h_minor : powMinor (B * C) m a = 0 :=
    (congrArg (fun X ↦ powMinor (X * C) m a) h_eval).symm.trans h_poly
  simpa [B, C, mul_assoc, ← Matrix.map_mul] using h_minor

/-- Let `E` be a number field inside `Ω`, a fixed algebraic closure of `ℚ`, let `r` be a continuous
representation of `Gal(Ω/E)` on `K ^ N`, and let `k` be a normed field over `K`. Suppose:
* the span of the image of `r` contains every diagonal matrix;
* for most Frobenius data `v` (the filter `mostFrobenii E`) the polynomial `P v` is monic of degree
  `n ≥ 1` and kills `r v.frob`;
* the free integers `e i` (`HasNoSmallRelations e`: distinct exponent vectors of one total degree at
  most `(n + 1) ^ 2` have distinct weights) all occur among the integers `κ j`;
* for an invertible matrix `Q` over `k`, every polynomial in the entries that vanishes at `Q * r g`
  for all `g` near `1` also vanishes at `diagonal (T ∘ κ) * Q` over `k[T;T⁻¹]`.

Then `N` has `n` elements and `P v` is the characteristic polynomial of `r v.frob` for most
Frobenius data `v`. -/
lemma card_eq_and_charpoly_eq [NeZero n] {E : Type} [Field E] [NumberField E] [Algebra E Ω]
    (r : Gal(Ω/E) →* GL N K) (hr : Continuous r)
    (h_span : ∀ v : N → K, diagonal v ∈ span K (Set.range fun g : Gal(Ω/E) ↦ (r g : Matrix N N K)))
    {P : FrobeniusDatum E → K[X]}
    (hP : ∀ᶠ v : FrobeniusDatum E in mostFrobenii E,
      (P v).aeval (r v.frob : Matrix N N K) = 0 ∧ (P v).IsMonicOfDegree n)
    (Q : GL N k) (κ : N → ℤ) (he : HasNoSmallRelations e) (hκ : ∀ i : Fin n, e i ∈ Set.range κ)
    (h_torus : ∀ h : MvPolynomial (N × N) k,
      (∀ᶠ g : Gal(Ω/E) in nhds 1,
        h.aeval ((Q : Matrix N N k) * (r g : Matrix N N K).map (algebraMap K k)).uncurry = 0) →
      h.aeval (diagonal (T ∘ κ) * (Q : Matrix N N k).map LaurentPolynomial.C).uncurry = 0) :
    Fintype.card N = n ∧
      ∀ᶠ v : FrobeniusDatum E in mostFrobenii E, (r v.frob : Matrix N N K).charpoly = P v := by
  -- Work with the conjugate `φ (r g) = Q * r g * Q⁻¹` over `k` and the minors of its powers.
  let φ : Matrix N N K →ₐ[K] Matrix N N k :=
    (MulSemiringAction.toAlgHom K (Matrix N N k) (toConjAct Q)).comp (ofId K k).mapMatrix
  have h_φ (M : Matrix N N K) :
      φ M = (Q : Matrix N N k) * (M.map (algebraMap K k) * (Q : Matrix N N k)⁻¹) := by
    simp [φ, units_smul_def, mul_assoc, ofId]
  let ρ (g : Gal(Ω/E)) : GL N k := Units.map φ (r g)
  have h_closed (m : ℕ) : IsClosed {g : Gal(Ω/E) | powMinor (φ (r g)) m = 0} := by
    refine isClosed_eq ?_ continuous_zero
    simp only [h_φ]
    fun_prop [flip]
  have h_near {m : ℕ} (x : Gal(Ω/E)) (h : ∀ᶠ g : Gal(Ω/E) in nhds x, powMinor (φ (r g)) m = 0)
      (a : Fin m → N × N) :
      powMinor (diagonal (T ∘ κ) * (ρ x : Matrix N N k).map LaurentPolynomial.C) m a = 0 :=
    powMinor_diagonal_mul_eq_zero_of_eventually_eq_zero r Q κ φ h_φ h_torus x h a
  -- The minors of order `n + 1` vanish at most Frobenius elements, hence everywhere.
  have h_all (g : Gal(Ω/E)) : powMinor (φ (r g)) (n + 1) = 0 := by
    refine (h_closed (n + 1)).closure_subset (dense_of_mostFrobenii (hP.mono ?_) g)
    intro v ⟨h_root, h_monic⟩
    have h_deg : (P v).natDegree < n + 1 := by simp [h_monic.natDegree_eq]
    exact powMinor_eq_zero_of_aeval_eq_zero φ h_monic.ne_zero h_root h_deg
  have h_top (x : Gal(Ω/E)) : ∀ a : Fin (n + 1) → N × N,
      powMinor (diagonal (T ∘ κ) * (ρ x : Matrix N N k).map LaurentPolynomial.C) (n + 1) a = 0 :=
    h_near x (.of_forall h_all)
  -- The weights `κ` are exactly the `e i`: write `κ = e ∘ c` with `c` onto.
  obtain ⟨c, hc_surj, rfl⟩ := exists_surjective_comp_eq_of_powMinor_diagonal_eq_zero
    (HasNoSmallRelations.injective he) hκ fun a ↦ by simpa [ρ] using h_top 1 a
  -- If `c a = c b` with `a ≠ b`, then by
  -- `HasNoSmallRelations.inv_apply_eq_zero_and_eq_of_powMinor_eq_zero` all `φ (r g)`, and so all
  -- elements of their span, have entry `0` at `(a, b)` and equal entries at `(a, a)`, `(b, b)`.
  have hc_inj : Injective c := by
    intro a b hab
    by_contra hne
    refine not_forall_conj_entries_of_diagonal_mem Q h_φ h_span a b fun x hx ↦ ?_
    refine span_induction (motive := fun x _ ↦ φ x a b = 0 ∧ φ x a a = φ x b b) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, rfl⟩
      simpa [ρ] using
        he.inv_apply_eq_zero_and_eq_of_powMinor_eq_zero hc_surj le_rfl (h_top g⁻¹) hab hne
    all_goals simp +contextual
  have hN : card N = n := by simpa using card_of_bijective ⟨hc_inj, hc_surj⟩
  -- The minors of order `n` do not all vanish on a nonempty open set `V`, since
  -- `HasNoSmallRelations.lt_of_powMinor_eq_zero` would give `n < n`; so `V` meets the open set
  -- where they do not.
  have h_most : ∀ᶠ v : FrobeniusDatum E in mostFrobenii E, powMinor (φ (r v.frob)) n ≠ 0 := by
    refine eventually_mostFrobenii_of_open (p := fun g ↦ powMinor (φ (r g)) n ≠ 0) ?_
    rintro V hV ⟨x, hx⟩
    set Z : Set Gal(Ω/E) := {g | powMinor (φ (r g)) n = 0}
    have hV_not_sub : ¬V ⊆ Z := fun h_sub ↦ lt_irrefl n <| he.lt_of_powMinor_eq_zero hc_surj
      (h_near x (mem_nhds_iff.mpr ⟨V, h_sub, hV, hx⟩))
    exact ⟨V \ Z, Set.sdiff_subset, hV.sdiff (h_closed n), Set.sdiff_nonempty.mpr hV_not_sub,
      fun _ ⟨_, hg_Z⟩ ↦ hg_Z⟩
  refine ⟨hN, ?_⟩
  filter_upwards [hP, h_most] with v ⟨h_root, h_monic⟩ hv
  exact charpoly_eq_of_powMinor_ne_zero φ hN h_root h_monic hv

end New
