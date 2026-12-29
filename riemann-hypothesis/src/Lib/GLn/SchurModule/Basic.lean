module

public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
import TauCeti.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
import TauCeti.RingTheory.MvPolynomial.JetPairing.LinearSubstitution
public import Lib.Speed

/-!
# Schur modules: semi-invariants, minors, Fock pairing, Schur and Gram matrices

This file sets up a polynomial model of the representations of products of general linear groups
over any commutative ring `R`. The variables `X (a, i)` of `New.MatrixPoly m R` form an array with
rows `a : m` and columns `i : ℕ`. A colour map `c` assigns each row a place `τ`, and a weight `κ`
gives the number `κ τ h` of columns of height `h` at `τ`. `New.nabla R c l` consists of the `f` with
`f(y b) = ∏ b(τ, i, i) ^ l(τ, i) · f(y)` for upper triangular `b`, one matrix for each colour, and a
chosen set of products of minors is taken as its basis. The Weyl module is the dual module, written
in the dual basis as `New.WeylIndexFamily n κ → R`; `Lib.GLn.SchurModule.TensorModel` embeds it into
a tensor product of exterior powers. Left substitution `f ↦ f(z y)` and the Fock pairing
`⟨p, q⟩ = p(∂) q (0)` are the main tools. The rows of the Schur matrix expand the substituted basis
elements, so it acts on the Weyl module, and the Gram matrix is the coefficient matrix of the kernel
`New.weylKernel` in the basis.

## Main definitions and results

* `MvPolynomial.jetPairing`, `New.fockPairing`: the pairing `P(∂) F` at `0`, on power series and on
  polynomials. `New.fockPairing_linSubst` computes adjoints of linear substitutions.
* `New.nabla`, `New.nablaFamily`: the semi-invariants under upper triangular matrices acting on
  columns.
* `New.tableauPoly`, `New.IsTableauBasis`, `New.nablaBasis`: products of minors, and a chosen basis
  among them.
* `New.schur`, `New.weylGram`, `New.weylEval`: the matrix of `f ↦ f(z y)`, the Gram matrix and the
  evaluation vectors in that basis.
* `New.mem_nabla`, `New.minor_mem_nabla`, `New.rowSubst_mem_nabla`: membership as an identity over
  all algebras; minors are members; left substitution `f ↦ f(z y)` (`New.rowSubst`) keeps the
  weight.
* `New.fockPairing_comm`, `New.fockPairing_rowSubst`, `New.fockPairing_star_self_pos`: the pairing
  `⟨p, q⟩ = p(∂) q (0)` is symmetric, the adjoint of `New.rowSubst z` is substitution by the
  transposes, and `⟨p̄, p⟩ > 0` for `p ≠ 0`.

## Relation to the literature

Known; see `Lib.GLn.SchurModule.MinorBasis` for sources.
-/

@[expose] public section

noncomputable section

/-!
## The polynomial model and its basic objects

Bases are chosen by `Classical.epsilon`. Coordinates in `schur` and `weylGram` are chosen by
`Function.invFun`.
-/

section Defs

open MvPolynomial Module Finset Matrix Nat Sigma Finsupp Fintype Function

namespace New

variable {σ Φ m R : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ]
  (n n' : Φ → Type) [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] (c : m → Φ) (N e : Φ → ℕ)
  (κ : Φ → ℕ → ℕ) (τ : Φ)

/-- For a row colouring `c` and arrays `b` and `y`, the array `y b` has `(a, j)` entry
`Σ_{i≤j} y(a,i) b(c(a),i,j)`; here `x = (a, j)`. It uses the upper triangular part of `b` at the
colour of `a`. -/
def borelMul (b : Φ × ℕ × ℕ → R) (y : m × ℕ → R) (x : m × ℕ) : R :=
  ∑ i ∈ range (x.snd + 1), y (x.fst, i) * b (c x.fst, i, x.snd)

/-- For bounds `N` and column multiplicities `κ` (`κ τ h` columns of height `h` at `τ`, for
`h < N τ`), the finitely supported weight whose value at `(τ, i)`, columns numbered from 0, is the
sum of `κ τ h` over `i < h < N τ`. -/
def diagramWeight : Φ × ℕ →₀ ℕ :=
  ∑ τ : Φ, ∑ h ∈ range (N τ), κ τ h • ∑ i ∈ range h, Finsupp.single (τ, i) 1

variable (m R)

/-! ### Polynomial arrays, the Fock pairing, minors, semi-invariants and fillings -/

/-- Polynomials over `R` in an array of variables `X (a, i)`, with rows `a : m` and columns
`i : ℕ`. -/
abbrev MatrixPoly : Type := MvPolynomial (m × ℕ) R

/-- The type of fillings assigning, for each height h<N, to each of k(h) columns an h-tuple of
elements of m, with no ordering condition. -/
abbrev Tableau (N : ℕ) (k : ℕ → ℕ) : Type := ∀ h : Fin N, Fin (k h) → Fin h → m

variable {m} {h N : ℕ} {k : ℕ → ℕ}

/-- The bilinear form on polynomials ⟨P,Q⟩ = P(∂)Q(0), for which monomials are orthogonal and
⟨x^d,x^d⟩ = d!. -/
@[local simp]
def fockPairing : LinearMap.BilinForm R (MvPolynomial σ R) :=
  jetPairing.compl₂ (coeToMvPowerSeries.algHom R).toLinearMap

/-- For an h-tuple I of rows, the polynomial determinant of the h×h matrix of variables in rows
I and the first h columns. -/
def minor (I : Fin h → m) : MatrixPoly m R := det (of fun a b ↦ X (I a, b))

/-- For a row colouring `c : m → Φ` and a weight `l`, the module of Borel semi-invariants: the
polynomials `f` with `f(yβ) = ∏ β_{τ,ii}^{l(τ,i)} f(y)` for generic upper triangular matrices `β_τ`,
one per colour. -/
def nabla (l : Φ × ℕ →₀ ℕ) : Submodule R (MatrixPoly m R) :=
  -- Both maps go to polynomials over `R[b]`, in the entries `b (τ, i, j)` of a generic upper
  -- triangular matrix: right translation by `b`, and multiplication by the character of `l`.
  (aeval (borelMul c (C ∘ X (R := R)) X)).toLinearMap.eqLocus
    ((l.prod fun p j ↦ X (R := R) (p.fst, p.snd, p.snd) ^ j) • (aeval X).toLinearMap)

/-- For a filling `T` with entries in `σ` and a map `e : σ → m` to the rows, the product over
the columns of `T` of the minors `New.minor` whose rows are the `e`-images of the column's
entries. -/
def tableauPoly (e : σ → m) (T : Tableau σ N k) : MatrixPoly m R :=
  ∏ h : Fin N, ∏ j : Fin (k h), minor (m := m) R (e ∘ T h j)

/-- For x in ℂ^N and l : ℕ → ℕ, the alternant det(x_i^{l(N−1−j)+j}), 0 ≤ i, j < N, if l(N) = 0,
and zero otherwise. -/
def GL.alternant (x : Fin N → ℂ) (l : ℕ → ℕ) : ℂ :=
  if l N = 0 then det (of fun i j ↦ x i ^ (l j.rev + j)) else 0

/-- The set `s` of fillings is a standard set, in two parts: (a) over every commutative ring the
minor products of `s` form a basis of the span of all minor products; (b) for every enumeration `e`
of the rows and every `x : m → ℂ`, `(Σ_{T∈s} x^T) a_0(x) = a_λ(x)`. Here `x^T` is the product of `x`
over the entries of `T`, `a` is the alternant `New.GL.alternant`, and `λ(i)` is the sum of `k(h)`
over `i < h < N`. -/
def IsTableauBasis (s : Finset (Tableau m N k)) : Prop :=
  -- (a) the minor products of `s` are a basis of the span of all minor products
  (∀ (R : Type) [CommRing R],
    let v (T : Tableau m N k) := tableauPoly R id T
    LinearIndepOn R v s ∧ ∀ T : Tableau m N k, v T ∈ Submodule.span R (v '' s)) ∧
  -- (b) the Weyl character formula, for every enumeration `e` of the rows
  ∀ (M : ℕ) (e : Fin M ≃ m) (x : m → ℂ),
    (∑ T ∈ s, ∏ h : Fin N, ∏ j : Fin (k h), ∏ a : Fin h, x (T h j a)) * GL.alternant (x ∘ e) 0 =
      GL.alternant (x ∘ e) fun i ↦ ∑ h ∈ Ioo i N, k h

/-- For a standard set `s` (`IsTableauBasis`), over every commutative ring `R` the minor products
`tableauPoly R id T`, `T ∈ s`, are linearly independent. -/
lemma IsTableauBasis.linearIndepOn {s : Finset (Tableau m N k)} (hs : IsTableauBasis s)
    (R : Type) [CommRing R] :
    LinearIndepOn R (tableauPoly R id) (s : Set (Tableau m N k)) :=
  (hs.left R).left

/-- For a standard set `s`, over every commutative ring `R` the minor product of every filling `T`
lies in the span of the minor products of the members of `s`. -/
lemma IsTableauBasis.mem_span {s : Finset (Tableau m N k)} (hs : IsTableauBasis s)
    (R : Type) [CommRing R] (T : Tableau m N k) :
    tableauPoly R id T ∈ Submodule.span R (tableauPoly R id '' (s : Set (Tableau m N k))) :=
  (hs.left R).right T

/-- The Weyl character formula for a standard set `s`: for every enumeration `e : Fin M ≃ m` of
the rows and every `x : m → ℂ`, `(Σ_{T ∈ s} x^T) a_0(x) = a_λ(x)`, where `x^T` is the product of
`x` over the entries of `T`, `a` is `New.GL.alternant` and `λ i` is the sum of `k h` over
`i < h < N`. -/
lemma IsTableauBasis.weyl_character_formula {s : Finset (Tableau m N k)} (hs : IsTableauBasis s)
    (M : ℕ) (e : Fin M ≃ m) (x : m → ℂ) :
    (∑ T ∈ s, ∏ h : Fin N, ∏ j : Fin (k h), ∏ a : Fin h, x (T h j a)) * GL.alternant (x ∘ e) 0 =
      GL.alternant (x ∘ e) fun i ↦ ∑ h ∈ Ioo i N, k h :=
  hs.right M e x

/-- A set `s` of fillings is a standard set if, over every commutative ring, its minor products are
linearly independent and span all minor products, and it satisfies the Weyl character formula. -/
lemma IsTableauBasis.of_linearIndepOn_of_mem_span_of_character {s : Finset (Tableau m N k)}
    (h_indep : ∀ (R : Type) [CommRing R],
      LinearIndepOn R (tableauPoly R id) (s : Set (Tableau m N k)))
    (h_span : ∀ (R : Type) [CommRing R] (T : Tableau m N k),
      tableauPoly R id T ∈ Submodule.span R (tableauPoly R id '' (s : Set (Tableau m N k))))
    (h_char : ∀ (M : ℕ) (e : Fin M ≃ m) (x : m → ℂ),
      (∑ T ∈ s, ∏ h : Fin N, ∏ j : Fin (k h), ∏ a : Fin h, x (T h j a)) *
          GL.alternant (x ∘ e) 0 =
        GL.alternant (x ∘ e) fun i ↦ ∑ h ∈ Ioo i N, k h) :
    IsTableauBasis s :=
  ⟨fun R _ ↦ ⟨h_indep R, h_span R⟩, h_char⟩

/-- The standard fillings: the members of a chosen finite set of fillings that satisfies
`IsTableauBasis` as soon as some set does. This is the case for a finite alphabet `m`
(`isTableauBasis_epsilon`). They need not be semistandard tableaux. -/
def BasisTableau (m : Type) (N : ℕ) (k : ℕ → ℕ) : Type :=
  {T : Tableau m N k // T ∈ (Classical.epsilon IsTableauBasis : Finset (Tableau m N k))}
deriving Fintype

instance {m : Type} [DecidableEq m] {N : ℕ} {k : ℕ → ℕ} :
    DecidableEq (BasisTableau m N k) := by
  unfold BasisTableau
  infer_instance

/-- The number of elements of the finite row type n_τ at the place τ. -/
abbrev rankAt : ℕ := Fintype.card (n τ)

/-- The fixed enumeration of the rows of n_τ by 0,…,|n_τ|−1, as an equivalence of n_τ with `Fin`
|n_τ|. -/
abbrev GL.rowEquivFin : n τ ≃ Fin (Fintype.card (n τ)) := Fintype.equivFin (n τ)

/-- The type of families choosing, for each place τ, a filling in the chosen standard set with
rows n_τ, heights below |n_τ| and multiplicities κ_τ. It indexes the basis `nablaBasis` of
`nablaFamily`; the Weyl module over `R` is the dual, `WeylIndexFamily n κ → R` in the dual basis. -/
abbrev WeylIndexFamily : Type := ∀ τ : Φ, BasisTableau (n τ) (rankAt n τ) (κ τ)

/-- The type of families of chosen standard fillings over the places, in the case where the row
type is the same finite type n at every place. -/
abbrev WeylIndex (n : Type) [Fintype n] (κ : Φ → ℕ → ℕ) :
    Type := WeylIndexFamily (fun _ : Φ ↦ n) κ

/-- The module of Borel semi-invariant polynomials in rows (τ,a), coloured by τ, whose weight is
the partition tuple built from κ using heights below |n_τ|. It is the span ∇ of the products of
minors, one for each column of the diagram (`span_fillingPoly`). -/
abbrev nablaFamily : Submodule R (MatrixPoly (Sigma n) R) :=
  nabla R (fst (β := n)) (diagramWeight (rankAt n) κ)

/-- For a family i of chosen standard fillings, the polynomial that is the product over places τ
of the minor product of i_τ in the rows of block τ. -/
def nablaBasis (i : WeylIndexFamily n κ) : MatrixPoly ((τ : Φ) × n τ) R :=
  ∏ τ : Φ, tableauPoly (m := Σ τ : Φ, n τ) R (Sigma.mk τ) (i τ).val

/-- The polynomial product over places τ and h<N_τ of the leading principal h×h minor of the
variables in block τ raised to κ_τ(h). -/
def highestPoly (N : Φ → ℕ) : MatrixPoly ((τ : Φ) × Fin (N τ)) R :=
  ∏ τ : Φ,
    tableauPoly R (Sigma.mk τ) (fun h _ ↦ Fin.castLE h.is_le' : Tableau (Fin (N τ)) (N τ) (κ τ))

/-- For exponents `e : Φ → ℕ`, the product over places τ of the determinant of the variables in
all rows of block τ (fixed enumeration) and the first |n_τ| columns, raised to `e τ`. -/
def detPow : MatrixPoly ((τ : Φ) × n τ) R :=
  ∏ τ : Φ, minor (m := Σ τ : Φ, n τ) R (fun a ↦ ⟨τ, (Fintype.equivFin (n τ)).symm a⟩) ^ e τ

/-- The generic tuple of square matrices: the `(a, b)` entry at `τ` is the variable
`X ⟨τ, a, b⟩`. -/
def GL.genericMatrixAt : Matrix (n τ) (n τ) (MvPolynomial ((τ : Φ) × n τ × n τ) R) :=
  of fun a b ↦ X (R := R) (σ := Σ τ : Φ, n τ × n τ) ⟨τ, a, b⟩

/-- The hook number: the integer ⟨f,f⟩ = f(∂)f(0), where f is the product of the leading
principal h×h minors raised to κ_τ(h), h<N_τ. -/
def hookNumber (N : Φ → ℕ) : ℤ := fockPairing ℤ (highestPoly ℤ κ N) (highestPoly ℤ κ N)

/-- The natural number κ_τ(|n_τ|) if |n_τ| < |n'_τ|, and 0 otherwise, as a function of the place
τ. Under `FitsRanks` and for |n_τ| > 0 it is the length of row number |n_τ|, counted from 1, of the
diagram with κ_τ(h) columns of height h < |n'_τ|. -/
def schurDetExp : ℕ := if rankAt n τ < rankAt n' τ then κ τ (rankAt n τ) else 0

/-- The condition, at every place τ, that |n_τ| ≤ |n'_τ| and κ_τ(h) = 0 for |n_τ| < h < |n'_τ|:
the diagram with κ_τ(h) columns of height h < |n'_τ| has at most |n_τ| rows. -/
@[grind]
def FitsRanks : Prop :=
  ∀ τ : Φ, rankAt n τ ≤ rankAt n' τ ∧ ∀ h ∈ Ioo (rankAt n τ) (rankAt n' τ), κ τ h = 0

variable {R n n'} (y : (Σ τ : Φ, n τ) × ℕ → R) (α : σ →₀ ℕ) (a : R) (f g : MvPolynomial σ R) (i : σ)
  (F : MvPowerSeries σ R)

/-! ### Substitutions and evaluations -/

/-- For matrices z_τ of size n'_τ×n_τ, the algebra homomorphism f ↦ f(zy) sending variable
y_{(τ,b),i} to Σ_a z_τ(b,a) y_{(τ,a),i}; here `x = (⟨τ, b⟩, i)`. -/
def rowSubst (z : (τ : Φ) → Matrix (n' τ) (n τ) R) :
    MatrixPoly (Σ τ : Φ, n' τ) R →ₐ[R] MatrixPoly (Σ τ : Φ, n τ) R :=
  aeval fun x ↦ ∑ a : n x.fst.fst, z x.fst.fst x.fst.snd a • X (⟨x.fst.fst, a⟩, x.snd)

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (n' τ)]
  [∀ τ : Φ, DecidableEq (n' τ)] in
/-- Row substitution by `z` sends the variable at row `(τ, b)` and column `k` to the combination
`Σ_a z_τ(b,a) y_{(τ,a),k}` of the variables in the same block and column. -/
lemma rowSubst_X (z : (τ : Φ) → Matrix (n' τ) (n τ) R) (τ : Φ) (b : n' τ) (k : ℕ) :
    rowSubst z (X (⟨τ, b⟩, k)) = ∑ a : n τ, z τ b a • X (⟨τ, a⟩, k) := by
  simp [rowSubst]

/-- For maps e_τ from rows to natural numbers, the array over R whose entry at row (τ,a), column
i is 1 if e_τ(a)=i and 0 otherwise. -/
def permArray (e : ∀ τ : Φ, n τ → ℕ) (x : ((τ : Φ) × n τ) × ℕ) : R :=
  if e x.fst.fst x.fst.snd = x.snd then (1 : R) else 0

/-- A numbering of the rows is read as a map to `ℕ`. -/
instance : CoeOut (∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) (∀ τ : Φ, n τ → ℕ) := ⟨(· · ·)⟩

/-- The R-linear map sending a coordinate vector ξ to the polynomial Σ_i ξ_i b_i, where the b_i are
the basis products of minors `New.nablaBasis`. -/
abbrev GL.nablaCombination : (WeylIndexFamily n κ → R) →ₗ[R] MatrixPoly ((τ : Φ) × n τ) R :=
  Fintype.linearCombination R (nablaBasis R n κ)

/-- For square matrices `z τ`, the ring homomorphism from polynomials in variables (τ,a,b) to R
evaluating each variable at the matrix entry z_τ(a,b); here `x = ⟨τ, (a, b)⟩`. -/
abbrev GL.evalMatrix (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    MvPolynomial ((τ : Φ) × n τ × n τ) R →+* R :=
  MvPolynomial.eval (R := R) fun x : Σ τ : Φ, n τ × n τ ↦ z x.fst x.snd.fst x.snd.snd

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] in
/-- Evaluating the entries of the generic matrix at `τ` by `evalMatrix z` gives the matrix `z τ`. -/
@[simp]
lemma GL.genericMatrixAt_map_evalMatrix (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) (τ : Φ) :
    (genericMatrixAt R n τ).map (evalMatrix z) = z τ := by
  ext a b
  simp [genericMatrixAt]

attribute [local simp↓ low] jetPairing_eq_sum
attribute [local simp↓] jetPairing_mul_X

/-- The Fock pairing `⟨a * X ^ α, g⟩` is `α! * a * g.coeff α`, where `α!` is the product of the
factorials of the exponents. -/
lemma fockPairing_monomial :
    fockPairing R (monomial α a) g = α.prod (fun (_k : σ) (j : ℕ) ↦ j !) * (a * g.coeff α) := by
  classical
  simp
  grind

/-- The Fock pairing of a constant `a` with `g` is `a` times the constant term of `g`. -/
lemma fockPairing_C : fockPairing R (C a) g = a * constantCoeff g := by
  classical
  aesop

/-- For the Fock form, multiplication by `X i` is adjoint to the derivative in `X i`. -/
lemma fockPairing_mul_X : fockPairing R (f * X i) g = fockPairing R f (pderiv i g) := by
  simp [MvPowerSeries.pderiv_coe]

/-- The Schur matrix `S_κ(z)` of a family of matrices `z τ` of size `n' τ × n τ`. Let `b` and `b'`
be `nablaBasis` for `n` and `n'`, and let `d` be `schurDetExp n n' κ`. Row `i` holds chosen
coordinates of `b'_i(z y)` in the family `b_j(y) * ∏ τ, det(y_τ) ^ d τ`; see
`sum_schur_smul_eq_rowSubst_of_exists`. The row is unspecified if there are no such coordinates;
they exist under `FitsRanks n n' κ` (`sum_schur_smul_nablaBasis`). It is the map of Weyl modules
induced by `z`; for square `z` it is the restriction of the action on tensors
(`fillingMatrixOver_mul_schur`). -/
def schur (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) :
    Matrix (WeylIndexFamily n' κ) (WeylIndexFamily n κ) R :=
  of (invFun
    (Fintype.linearCombination R fun j ↦ nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) ∘
      rowSubst z ∘ nablaBasis R n' κ)

omit [(τ : Φ) → DecidableEq (n τ)] [(τ : Φ) → DecidableEq (n' τ)] in
/-- In the notation of `schur` (`n τ`, `n' τ` the finite row types and `κ τ h` the column counts at
the place `τ`): if `b'_i(z y)` is a linear combination of the products
`b_j(y) * ∏ τ, det(y_τ) ^ d τ`, then row `i` of the Schur matrix gives the coefficients of such a
combination. -/
lemma sum_schur_smul_eq_rowSubst_of_exists (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    (i : WeylIndexFamily n' κ)
    (h_coords : ∃ w : WeylIndexFamily n κ → R,
      ∑ j : WeylIndexFamily n κ, w j • (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) =
        rowSubst z (nablaBasis R n' κ i)) :
    ∑ j : WeylIndexFamily n κ, schur κ z i j •
      (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) =
      rowSubst z (nablaBasis R n' κ i) :=
  invFun_eq (f := Fintype.linearCombination R
    fun j ↦ nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) h_coords

/-- For a family i of fillings, a place τ and a row a, the number of entries of the filling i_τ
equal to a. -/
def tableauWeight {κ : Φ → ℕ → ℕ} (i : WeylIndexFamily n κ) (τ : Φ) (a : n τ) : ℕ :=
  ∑ h : Fin (rankAt n τ), ∑ j : Fin (κ τ h), #{s : Fin h | (i τ).val h j s = a}

variable (n)

/-- For an array `y` over `R`, the polynomial `f(yᵀx)` in `x`, where `f` is the product of leading
minors `New.highestPoly`. Block `τ` uses the first `|n_τ|` columns of `y`. It is the pairing of the
tensors of `x` and `y` (`weylKernel_eq_sum_fillingPoly`). -/
def weylKernel : MatrixPoly ((τ : Φ) × n τ) R :=
  rowSubst (fun τ ↦ of fun i a ↦ y (⟨τ, a⟩, i.val)) (highestPoly R κ (rankAt n))

/-- The Gram matrix `G`: chosen integer coefficients of the generic kernel `weylKernel n κ X` in
the products `b_i(x) * b_j(y)`, where `b` is `nablaBasis`. The kernel is first expanded in the
`b_i(x)` with coefficients in `ℤ[y]`, and row `i` expands the `i`-th coefficient in the `b_j(y)`.
Both expansions exist, and `toPoly_weylEval` states
the resulting identity. It is the matrix of the form on the Weyl module for which the basis tensors
are orthonormal (`fillingMatrix_transpose_mul_self`). -/
def weylGram : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℤ :=
  of (invFun (GL.nablaCombination (R := ℤ) κ) ∘
    invFun (GL.nablaCombination (R := MatrixPoly (Σ τ : Φ, n τ) ℤ) κ) (weylKernel n κ X))

variable {n} in
/-- The integer Gram matrix `New.weylGram` for the row type n and column counts κ, with its entries
mapped into R. -/
abbrev weylGramOver {κ : Φ → ℕ → ℕ} : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) R :=
  (weylGram n κ).map (Int.cast : ℤ → R)

/-- The polynomial of a vector ξ of the Weyl module: Σ_i (Gξ)_i b_i, with G the Gram matrix and b_i
the basis minor products. -/
def toPoly : (WeylIndexFamily n κ → R) →ₗ[R] MatrixPoly ((τ : Φ) × n τ) R :=
  GL.nablaCombination κ ∘ₗ ((weylGram n κ).map (Int.cast : ℤ → R)).mulVecLin

/-- For an array `y` over `R`, the value `b_i(y)` at `y` of the basis product of minors
`b_i = nablaBasis R n κ i`. The vector `weylEval n κ y` of the Weyl module is the evaluation at `y`;
as a tensor it is the tensor of `y` (`fillingMatrixOver_mulVec_weylEval`). -/
def weylEval (i : WeylIndexFamily n κ) : R := (nablaBasis R n κ i).eval y

variable [Fintype m] (z : Matrix m σ R) {R' : Type _} [CommRing R'] [Fintype σ] [DecidableEq σ]

/-! ### Linear substitutions, symmetric powers and polynomials from coefficients -/

/-- For an m×σ matrix z over R, the R-algebra map from polynomials in variables indexed by σ to
those indexed by m sending X_b to ∑_t z_{tb} X_t. -/
def linSubst : MvPolynomial σ R →ₐ[R] MvPolynomial m R := aeval fun s ↦ ∑ t : m, z t s • X t

omit [Fintype σ] [DecidableEq σ] in
/-- `linSubst A` substitutes for each variable the linear form of the matching row of `Aᵀ`. -/
lemma linSubst_eq_bind₁ (A : Matrix m σ R) : linSubst A = aeval Aᵀ.toMvPolynomial := by
  ext s : 1
  simp [linSubst, Matrix.toMvPolynomial, smul_eq_C_mul, C_mul_X_eq_monomial]

/-- For an `m × σ` matrix `z` over the commutative ring `R`, the substitutions by `z` and by `zᵀ`
(`New.linSubst`) are adjoint for the Fock form `⟨p, q⟩ = p(∂) q (0)`. -/
lemma fockPairing_linSubst {σ m R : Type} [CommRing R] [Fintype m] (z : Matrix m σ R) [Fintype σ]
    (f : MvPolynomial m R) (g : MvPolynomial σ R) :
    fockPairing R f (linSubst z g) = fockPairing R (linSubst zᵀ f) g := by
  rw [linSubst_eq_bind₁, linSubst_eq_bind₁]
  change jetPairing f (coeToMvPowerSeries.algHom R (aeval zᵀ.toMvPolynomial g)) = _
  rw [comp_aeval_apply]
  simpa only [MvPowerSeries.subst_coe] using!
    jetPairing_subst_toMvPolynomial f zᵀ (g : MvPowerSeries σ R)

variable {n} (a : ℕ) (ψ : R →+* R') (A B : Matrix σ σ R)

variable (σ) in
/-- The exponents of the monomials of degree `a` in variables indexed by `σ`. -/
abbrev Monomials : Type := ↥((univ : Finset σ).finsuppAntidiag a)

/-- Linear substitution by the identity matrix leaves a polynomial unchanged. -/
@[simp]
lemma linSubst_one : linSubst 1 f = f := by
  simp [linSubst_eq_bind₁, aeval_X_left_apply]

omit [DecidableEq σ] in
/-- Linear substitution by a product `A * B` is the composition of substitutions by `B` and `A`. -/
lemma linSubst_mul : linSubst (A * B) f = linSubst A (linSubst B f) := by
  simp [linSubst_eq_bind₁, comp_aeval_apply, ← toMvPolynomial_mul]

omit [DecidableEq σ] in
/-- Linear substitution commutes with mapping coefficients along a ring homomorphism `ψ`. -/
lemma map_linSubst :
    MvPolynomial.map ψ (linSubst A f) = linSubst (A.map ψ) (MvPolynomial.map ψ f) := by
  simp [linSubst, ← C_mul', aeval_def, eval₂_map, MvPolynomial.algebraMap_eq, hom_eval₂, map_comp_C]

variable {a f} {S : Type _} [Fintype S] [DecidableEq S] (α : Monomials σ a)

/-- The exponent of a monomial of degree `a` has degree `a`. -/
lemma Monomials.degree_eq : α.val.degree = a := by
  simpa [degree_eq_sum] using (mem_finsuppAntidiag.mp α.property).left

/-- Applying `linSubst A` to a degree-`a` monomial produces a homogeneous polynomial of degree
`a`. -/
lemma Monomials.isHomogeneous_linSubst : (linSubst A (monomial α 1)).IsHomogeneous a := by
  rw [linSubst_eq_bind₁]
  simpa only [one_mul] using
    (isHomogeneous_monomial (1 : R) α.degree_eq).aeval _ Aᵀ.toMvPolynomial_isHomogeneous

/-- A polynomial `f`, homogeneous of degree `a` in finitely many variables, is the sum of its terms
`f.coeff β • X ^ β` over the exponents `β` of degree `a`. -/
lemma sum_monomials_eq_of_isHomogeneous (hf : f.IsHomogeneous a) :
    ∑ β : Monomials σ a, f.coeff β • monomial β 1 = f := by
  ext d
  -- Only the term `β = d` contributes; if `d` has another degree, `f.coeff d = 0`.
  simpa [coeff_sum, eq_comm, sum_attach _ fun β ↦ ite _ (f.coeff β) 0, ← degree_eq_sum] using
    hf.coeff_eq_zero (d := d)

/-- The a-th symmetric power: the homomorphism sending a square matrix A to the matrix, in the
monomial basis, of `New.linSubst` A on forms of degree a. -/
def symPowMatrix (a : ℕ) : Matrix σ σ R →* Matrix (Monomials σ a) (Monomials σ a) R where
  toFun A := of fun β α ↦ (linSubst A (monomial α.val 1)).coeff β.val
  map_one' := by simp [eq_comm, Matrix.one_apply, ← ext_iff]
  map_mul' A B := by
    ext β α
    -- Expand `linSubst B (monomial α 1)` in the monomials of degree `a`, then apply `linSubst A`.
    change (linSubst (A * B) (monomial α.val 1)).coeff β.val = _
    rw [linSubst_mul, ← sum_monomials_eq_of_isHomogeneous (α.isHomogeneous_linSubst B)]
    simp [mul_comm, Matrix.mul_apply]

/-- For a family `β` of degree-`a` exponent vectors indexed by `S`, the single exponent vector on
the variables `(b, s)` whose value is `β_s(b)`. -/
def exponentOf : (S → Monomials σ a) ↪ σ × S →₀ ℕ where
  toFun β := equivFunOnFinite.symm fun x ↦ (β x.2).val x.1
  inj' :=
    id fun β β' h ↦ by
      ext s t
      exact DFunLike.congr_fun h (t, s)

/-- For a coefficient function F on families β of degree-a exponents, the polynomial ∑_β F(β)
x^β in the variables (b,s). -/
def polyOfCoeffs : ((S → Monomials σ a) → R) →ₗ[R] MvPolynomial (σ × S) R :=
  ∑ β : S → Monomials σ a, monomial (R := R) (exponentOf β) ∘ₗ LinearMap.proj β

/-- Taking the `a`-th symmetric power matrix commutes with mapping entries along `ψ`. -/
lemma symPowMatrix_map : symPowMatrix a (A.map ψ) = (symPowMatrix a A).map ψ := by
  simp [symPowMatrix, ← coeff_map, map_linSubst, ← ext_iff]

end New

end Defs

/-!
## Semi-invariants, substitution, the Fock pairing and change of coefficients

* `New.diagramWeight_apply`: the weight in closed form.
* The pairings and the polynomials `New.nablaBasis`, `New.highestPoly`, `New.detPow` commute with
  change of the coefficient ring.
-/

section Nabla

open Finset MvPolynomial Matrix Sigma SetLike

namespace New

variable {σ : Type} {Φ m : Type} {R S : Type}
  {l : Φ × ℕ →₀ ℕ} [CommRing R] [CommRing S]
  {c : m → Φ} (φ : R →+* S) (p q : MvPolynomial σ R) {n n' : Φ → Type _}
  {n'' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, Fintype (n' τ)]
  (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) {f : MatrixPoly m R}

/-! ### Semi-invariants -/

/-- `f` lies in `New.nabla R c l` (it is a semi-invariant of weight `l` for the row colouring `c`)
iff for every `R`-algebra `S` and all arrays `b`, `y` over `S` we have
`f(y b) = ∏ b(τ, i, i) ^ l(τ, i) · f(y)`. Here `y b` is `New.borelMul c b y`, the array with
`(a, j)` entry `Σ_{i ≤ j} y(a, i) b(c a, i, j)`, so only the upper triangular part of `b` is
used. -/
lemma mem_nabla :
    f ∈ nabla R c l ↔
      ∀ (S : Type) [CommRing S] [Algebra R S] (b : Φ × ℕ × ℕ → S) (y : m × ℕ → S),
        aeval (borelMul c b y) f =
          (l.prod fun (p : Φ × ℕ) (k : ℕ) ↦ b (p.fst, p.snd, p.snd) ^ k) * aeval y f := by
  -- By definition, membership is this identity for the generic arrays, whose entries are variables.
  simp only [nabla, LinearMap.mem_eqLocus, AlgHom.toLinearMap_apply, LinearMap.smul_apply]
  constructor
  · intro h S _ _ b y
    -- Specialise both families of variables, to `b` and to `y`, by the evaluation `ψ`.
    let ψ : MatrixPoly m (MvPolynomial (Φ × ℕ × ℕ) R) →ₐ[R] S := aevalTower (aeval b) y
    simpa [ψ, comp_aeval_apply, borelMul.eq_unfold, smul_eq_C_mul, map_finsuppProd] using
      congr_arg ψ h
  · intro h
    -- The identity for the generic arrays `C ∘ X` and `X` is membership.
    simpa [smul_eq_C_mul, map_finsuppProd] using
      h (MatrixPoly m (MvPolynomial (Φ × ℕ × ℕ) R)) (C ∘ X) X

/-- Semi-invariants multiply, and their weights add. -/
instance : SetLike.GradedMonoid (nabla R c) where
  one_mem := by simp [mem_nabla]
  mul_mem l₁ l₂ f₁ f₂ hf₁ hf₂ := by
    rw [mem_nabla] at hf₁ hf₂ ⊢
    intro S _ _ b y
    simp [hf₁, hf₂, Finsupp.prod_add_index', mul_mul_mul_comm, pow_add]

/-- A minor on `h` rows of colour `τ` and the first `h` columns is a semi-invariant of weight `1`
at `(τ, 0), …, (τ, h - 1)` and `0` elsewhere. -/
lemma minor_mem_nabla {h : ℕ} {τ : Φ} {I : Fin h → m} (hI : ∀ s : Fin h, c (I s) = τ) :
    minor R I ∈ nabla R c (∑ i ∈ range h, Finsupp.single (τ, i) 1) := by
  -- The chosen `h × h` block of `borelMul c b y` is `Y * B`, with `Y` the block of `y` and `B`
  -- upper triangular, so its determinant is the minor of `y` times the diagonal entries of `B`.
  rw [mem_nabla]
  intro S _ _ b y
  let Y : Matrix (Fin h) (Fin h) S := of fun s t ↦ y (I s, t)
  let B : Matrix (Fin h) (Fin h) S := of fun s t ↦ if s ≤ t then b (τ, s, t) else 0
  have h_block : (of fun s t : Fin h ↦ borelMul c b y (I s, t)) = Y * B := by
    ext s t
    simp [Y, B, hI, sum_ite, filter_ge_eq_Iic, Nat.range_succ_eq_Iic, ← Fin.map_valEmbedding_Iic,
      borelMul, Matrix.mul_apply]
  have hB_upper : B.IsUpperTriangular := fun s t h_lt ↦ ite_eq_right h_lt.not_ge
  have hB_det : B.det = ∏ i ∈ range h, b (τ, i, i) := by
    rw [det_of_isUpperTriangular hB_upper, prod_range]
    simp [B]
  have h_minor (y' : m × ℕ → S) :
      aeval y' (minor R I) = (of fun s t : Fin h ↦ y' (I s, t)).det := by
    simp [minor, det_apply]
  have h_weight : ((∑ i ∈ range h, Finsupp.single (τ, i) 1).prod
      fun (x : Φ × ℕ) (k : ℕ) ↦ b (x.fst, x.snd, x.snd) ^ k) = ∏ i ∈ range h, b (τ, i, i) := by
    simp [← Finsupp.prod_finsetSum_index, pow_add]
  rw [h_weight]
  calc aeval (borelMul c b y) (minor R I)
      = (of fun s t : Fin h ↦ borelMul c b y (I s, t)).det := h_minor _
    _ = (∏ i ∈ range h, b (τ, i, i)) * Y.det := by rw [h_block, det_mul, hB_det, mul_comm]
    _ = (∏ i ∈ range h, b (τ, i, i)) * aeval y (minor R I) := by rw [h_minor]

omit [∀ τ : Φ, Fintype (n' τ)] in
/-- Colour the row `(τ, a)` by `τ` (the colouring `fst`). If `f` is a Borel semi-invariant of
weight `l` in the rows `(τ, b)`, `b : n' τ`, then its substitution `f ↦ f(z y)` by the matrices
`z τ` of size `n' τ × n τ` (`New.rowSubst`) is a Borel semi-invariant of the same weight in the
rows `(τ, a)`, `a : n τ`. -/
lemma rowSubst_mem_nabla {f : MatrixPoly ((τ : Φ) × n' τ) R} (hf : f ∈ nabla R fst l) :
    rowSubst z f ∈ nabla R fst l := by
  rw [mem_nabla] at hf ⊢
  intro S _ _ b y
  -- `zy y'` is the array `y'` with its rows combined by `z`; `f(z y)` at `y'` is `f` at `zy y'`.
  let zy (y' : ((τ : Φ) × n τ) × ℕ → S) (x : ((τ : Φ) × n' τ) × ℕ) : S :=
    ∑ a : n x.fst.fst, z x.fst.fst x.fst.snd a • y' (⟨x.fst.fst, a⟩, x.snd)
  have h_subst (y' : ((τ : Φ) × n τ) × ℕ → S) : aeval y' (rowSubst z f) = aeval (zy y') f := by
    simp [zy, rowSubst, comp_aeval_apply, Algebra.smul_def]
  -- `z` combines rows of one colour, so it commutes with the right multiplication `borelMul`.
  have h_comm : zy (borelMul fst b y) = borelMul fst b (zy y) := by
    ext x
    simp [zy, borelMul, smul_sum, sum_mul, sum_comm (γ := n _)]
  rw [h_subst, h_comm, hf, h_subst]

/-! ### Substitution and the Fock pairing -/

/-- Substituting by `z'` (from the rows `n'' τ` to the rows `n' τ`) and then by `z` (to the rows
`n τ`) is substituting by the products `z' τ * z τ`. -/
lemma rowSubst_rowSubst (z' : (τ : Φ) → Matrix (n'' τ) (n' τ) R)
    (f : MatrixPoly ((τ : Φ) × n'' τ) R) :
    rowSubst z (rowSubst (n' := n'') z' f) = rowSubst (fun τ : Φ ↦ z' τ * z τ) f := by
  simp [comp_aeval_apply, mul_smul, sum_smul, sum_comm (γ := n _), rowSubst, smul_sum,
    Matrix.mul_apply]

/-- Row substitution by the family of identity matrices leaves a matrix polynomial unchanged. -/
@[simp]
lemma rowSubst_one [∀ τ : Φ, DecidableEq (n τ)] (f : MatrixPoly (Sigma n) R) :
    rowSubst (fun τ : Φ ↦ (1 : Matrix (n τ) (n τ) R)) f = f := by
  simp [rowSubst, Matrix.one_apply, aeval_X_left_apply]

/-- The Fock pairing `⟨p, q⟩` is the sum, over the monomials `d` of `p`, of
`p.coeff d * d! * q.coeff d`, where `d!` is the product of the factorials of the exponents. -/
lemma fockPairing_eq_sum : fockPairing R p q =
    ∑ d ∈ p.support, p.coeff d * (d.prod fun (_k : σ) (j : ℕ) ↦ (j.factorial : R)) * q.coeff d := by
  simp [fockPairing, jetPairing_eq_sum]

/-- The Fock pairing is symmetric. -/
lemma fockPairing_comm : fockPairing R p q = fockPairing R q p :=
  jetPairing_comm p q

/-- The Fock pairing commutes with a change of coefficients along a ring homomorphism `φ`. -/
lemma map_fockPairing :
    φ (fockPairing R p q) = fockPairing S (MvPolynomial.map φ p) (MvPolynomial.map φ q) := by
  -- Reading `q` as a power series commutes with `map φ`.
  have h_coe : MvPowerSeries.map φ (q : MvPowerSeries σ R) = MvPolynomial.map φ q := by
    ext d
    simp [coeff_map]
  simp [fockPairing, map_jetPairing, h_coe]

/-- For a commutative ring `R`, index type `Φ`, finite row types `n τ` and `n' τ`, a family `z` of
`n' τ × n τ` matrices over `R`, a polynomial `Q` in the rows `n' τ`, an index `τ` in `Φ`, a row
`a` of `n τ`, and a column `k`, the partial derivative of `rowSubst z Q` with respect to
`(⟨τ, a⟩, k)` is `∑ b : n' τ, z τ b a • rowSubst z (Q.pderiv (⟨τ, b⟩, k))`. -/
private lemma pderiv_rowSubst (Q : MatrixPoly ((τ : Φ) × n' τ) R) (τ : Φ) (a : n τ) (k : ℕ) :
    (rowSubst z Q).pderiv (⟨τ, a⟩, k) =
      ∑ b : n' τ, z τ b a • rowSubst z (Q.pderiv (⟨τ, b⟩, k)) := by
  classical
  -- Sum the chain rule over the variables of `Q` and the variables in block `τ`, column `k`.
  -- Differentiating `rowSubst z (X (⟨t, b⟩, j))` in `(⟨τ, a⟩, k)` gives the entry
  -- `z τ b a` when `t = τ` and `j = k`, and zero otherwise.
  let column : n' τ ↪ (Σ t, n' t) × ℕ :=
    ⟨fun b ↦ (⟨τ, b⟩, k), fun _ _ h ↦ sigma_mk_injective (congrArg Prod.fst h)⟩
  let rows := univ.map column
  have h_chain : (rowSubst z Q).pderiv (⟨τ, a⟩, k) =
      ∑ i ∈ Q.vars ∪ rows, rowSubst z (Q.pderiv i) * (rowSubst z (X i)).pderiv (⟨τ, a⟩, k) := by
    have h := pderiv_aeval_of_vars_subset (rowSubst z ∘ X) (⟨τ, a⟩, k) (p := Q)
      (s := Q.vars ∪ rows) subset_union_left
    rwa [← aeval_unique] at h
  rw [h_chain, ← sum_subset (subset_union_right : rows ⊆ Q.vars ∪ rows)]
  · rw [show rows = univ.map column from rfl, sum_map]
    have h_column (b : n' τ) : column b = (⟨τ, b⟩, k) := rfl
    simp [h_column, rowSubst_X, Pi.single_apply, apply_ite]
  · rintro ⟨⟨t, b⟩, j⟩ - hi
    have h_outside (c : n t) : ¬ ((t = τ ∧ c ≍ a) ∧ j = k) := by
      rintro ⟨⟨rfl, _⟩, rfl⟩
      exact hi (mem_map.mpr ⟨b, mem_univ _, rfl⟩)
    simp [rowSubst_X, h_outside]

/-- The adjoint of substitution by `z` for the Fock pairing is substitution by the transposes. -/
lemma fockPairing_rowSubst (p : MatrixPoly ((τ : Φ) × n' τ) R) :
    ∀ q : MvPolynomial (((τ : Φ) × n τ) × ℕ) R,
      fockPairing R (rowSubst z p) q = fockPairing R p (rowSubst (fun τ : Φ ↦ (z τ)ᵀ) q) := by
  set w : MatrixPoly ((τ : Φ) × n τ) R →ₐ[R] MatrixPoly ((τ : Φ) × n' τ) R :=
    rowSubst fun τ ↦ (z τ)ᵀ
  -- The chain rule for the transposed substitution `w`.
  have h_chain (q : MatrixPoly ((τ : Φ) × n τ) R) (τ : Φ) (b : n' τ) (k : ℕ) :
      (w q).pderiv (⟨τ, b⟩, k) = ∑ a : n τ, z τ b a • w (q.pderiv (⟨τ, a⟩, k)) :=
    pderiv_rowSubst (z := fun τ ↦ (z τ)ᵀ) q τ b k
  -- Induction on `p`: multiplication by a variable is adjoint to the partial derivative.
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro q
    -- `w` substitutes linear forms, so it keeps the constant coefficient.
    induction q using MvPolynomial.induction_on with
    | C b => simp [w, fockPairing_C]
    | add q₁ q₂ h₁ h₂ => simp_all [w, fockPairing_C, mul_add]
    | mul_X q i h_q => simp [w, fockPairing_C, rowSubst]
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | mul_X p j h_p =>
    intro q
    obtain ⟨⟨τ, b⟩, k⟩ := j
    -- `rowSubst z (X j)` is a combination of variables, each of which moves across as `pderiv`.
    simp [fockPairing_mul_X, h_chain, rowSubst_X, mul_sum, h_p]

variable [Fintype Φ] {N : Φ → ℕ} {κ κ' : Φ → ℕ → ℕ} {p}

/-- Over a star-ordered domain `R`, `⟨p̄, p⟩ > 0` for every nonzero polynomial `p`, where `p̄`
applies `star` to each coefficient. -/
lemma fockPairing_star_self_pos [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsDomain R]
    (hp : p ≠ 0) :
    0 < fockPairing R (MvPolynomial.map (starRingEnd R) p) p := by
  -- The value is `∑ d, p.coeff d * d! * star (p.coeff d)` over the nonempty support of `p`.
  rw [fockPairing_comm, fockPairing_eq_sum]
  refine sum_pos (fun d hd ↦ ?_) (support_nonempty.mpr hp)
  rw [coeff_map, starRingEnd_apply]
  exact star_right_conjugate_pos (by simp [Finsupp.prod, prod_pos, Nat.factorial_pos])
    (isRegular_iff_ne_zero.mpr (mem_support_iff.mp hd))

/-! ### The weight, and change of coefficients -/

/-- The weight at `(τ, i)` is the number `∑ i < h < N τ, κ τ h` of columns of colour `τ` higher
than `i`. -/
lemma diagramWeight_apply (τ : Φ) (i : ℕ) : diagramWeight N κ (τ, i) = (Ioo i (N τ)).sum (κ τ) := by
  classical
  -- Only the heights `h` at the place `τ` with `i < h` count.
  have h_eval : diagramWeight N κ (τ, i) = ∑ h ∈ range (N τ), if i < h then κ τ h else 0 := by
    simp [Finsupp.single_apply, diagramWeight, smul_sum, ite_and]
  rw [h_eval, ← sum_filter, show (range (N τ)).filter (fun h ↦ i < h) = Ioo i (N τ) by grind]

/-- `diagramWeight N κ` vanishes at `(τ, i)` whenever `N τ ≤ i + 1`, since only columns of height
`h` with `i < h < N τ` contribute. -/
lemma diagramWeight_eq_zero_of_le_succ {i : ℕ} (τ : Φ) (hi : N τ ≤ i + 1) :
    diagramWeight N κ (τ, i) = 0 := by
  simp [diagramWeight_apply, show Ioo i (N τ) = ∅ by grind]

/-- The weight `diagramWeight N κ` is additive in the column multiplicities `κ`. -/
lemma diagramWeight_add : diagramWeight N (κ + κ') = diagramWeight N κ + diagramWeight N κ' := by
  simp [diagramWeight, smul_sum, sum_add_distrib]

/-- `MvPolynomial.map φ` commutes with determinants and fixes the variables, so it sends the
minor `minor R I`, a determinant of variables, to `minor S I`. -/
@[simp]
lemma map_minor {h : ℕ} (I : Fin h → m) :
    MvPolynomial.map φ (minor R I) = minor S I := by
  simp only [minor, RingHom.map_det]
  congr 1
  ext a b
  simp

/-- The tableau polynomial is a product of minors, so by `map_minor`, `MvPolynomial.map φ` sends
`tableauPoly R e T` to `tableauPoly S e T`. -/
@[simp]
lemma map_tableauPoly {σ' : Type} {N' : ℕ} {k : ℕ → ℕ} (e : σ' → m) (T : Tableau σ' N' k) :
    MvPolynomial.map φ (tableauPoly R e T) = tableauPoly S e T := by
  simp [tableauPoly]

/-- A ring homomorphism `φ` maps the basis polynomial `nablaBasis R n κ i` to
`nablaBasis S n κ i`. -/
@[simp]
lemma map_nablaBasis (i : WeylIndexFamily n κ) :
    MvPolynomial.map φ (nablaBasis R n κ i) = nablaBasis S n κ i := by
  simp [nablaBasis]

/-- A ring homomorphism `φ` maps the polynomial `highestPoly R κ N` to `highestPoly S κ N`. -/
@[simp]
lemma map_highestPoly : MvPolynomial.map φ (highestPoly R κ N) = highestPoly S κ N := by
  simp [highestPoly]

/-- A ring homomorphism `φ` maps the determinant power `detPow R n e` to `detPow S n e`. -/
@[simp]
lemma map_detPow (e : Φ → ℕ) : MvPolynomial.map φ (detPow R n e) = detPow S n e := by
  simp [detPow]

/-- The determinant power for the zero exponent family is `1`. -/
@[simp]
lemma detPow_zero : detPow R n 0 = 1 := by simp [detPow]

end New

end Nabla

end
