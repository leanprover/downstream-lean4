module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.LinearAlgebra.Charpoly.CoprimeFactor
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic
import Lib.General.Groups.CongruenceSubgroups
import TauCeti.Algebra.Group.Units.Basic

/-!
# Minors and polynomials of matrices

This file contains general lemmas on matrices over commutative rings. It defines variable minors,
`New.Rows.stackedDet` for a constant matrix stacked above a matrix of variables, a non-degeneracy
condition on a trace form and a freeness condition on a family of integers.

## Main definitions and results

* `New.Rows.variableMinor_ne_zero`: a minor of a matrix of variables with distinct rows and distinct
  columns is not zero.
* `New.IsTraceNondeg r`: the trace form is non-degenerate on the span of the matrices `r g`.
* `New.HasNoSmallRelations e`: here `e : Fin n → ℤ`, with `n` a natural number. A sum of at most
  `(n + 1) ^ 2` of the integers `e i`, together with the number of terms, determines how often each
  `e i` occurs.
* `New.exists_gl_map_eq_of_fixed`: an invertible matrix fixed by `σ` lifts along any injective
  ring map whose image contains the fixed points of `σ`.
-/

@[expose] public section

/-! ## A nonvanishing minor of the matrix of variables -/

section LetterMinor

open Matrix MvPolynomial

/-- The determinant of the square matrix formed by the columns `j` of the constant matrix `η` (rows
`l`) stacked over the matrix of variables `X (τ, a, b)` (rows `n'`), both with columns `n`. -/
noncomputable def New.Rows.stackedDet {Φ l n n' : Type} [Fintype l] [DecidableEq l] [Fintype n']
    [DecidableEq n'] (τ : Φ) (η : Matrix l n ℂ) (j : l ⊕ n' → n) : MvPolynomial (Φ × n' × n) ℂ :=
  (((η.map C).fromRows (of fun (a : n') (b : n) ↦ X (τ, a, b))).submatrix id j).det

variable {Φ : Type*} {l : Type*} {n n' : Type*} [Fintype l] [DecidableEq l]

/-- The minor `det (X (τ, i a, j b))`, with `a b : l`, of the matrix of variables attached to `τ`,
taken in the rows `i` and the columns `j`. -/
noncomputable def New.Rows.variableMinor (τ : Φ) (i : l → n') (j : l → n) :
    MvPolynomial (Φ × n' × n) ℂ :=
  (of fun a b : l ↦ (X (τ, i a, j b) : MvPolynomial (Φ × n' × n) ℂ)).det

/-- If the row indices `i` and the column indices `j` are injective, then the determinant
`variableMinor τ i j` of the matrix of variables `X (τ, i a, j b)` is a nonzero polynomial. -/
@[simp↓]
lemma New.Rows.variableMinor_ne_zero (τ : Φ) (i : l → n') (j : l → n) (hi : i.Injective)
    (hj : j.Injective) : variableMinor τ i j ≠ 0 := by
  -- The minor is the generic determinant, which is not zero, with variables renamed injectively.
  let f : l × l → Φ × n' × n := fun x ↦ (τ, x.map i j)
  have hf : f.Injective := (Prod.mk_right_injective τ).comp (hi.prodMap hj)
  have h_rename : variableMinor τ i j = rename f (mvPolynomialX l l ℂ).det := by
    rw [(rename f).map_det]
    apply congrArg Matrix.det
    exact Matrix.ext fun a b ↦ (rename_X f (a, b)).symm
  rw [h_rename, map_ne_zero_iff _ (rename_injective f hf)]
  exact det_mvPolynomialX_ne_zero l ℂ

end LetterMinor

/-! ## Trace forms, free integers and vanishing minors -/

section TraceFormDefs

open Matrix

variable {k G n : Type} [Field k] [Monoid G] [Fintype n] [DecidableEq n]

/-- The trace form is non-degenerate on the span of the matrices `r g`: any `x` in that span with
`tr (x * r g) = 0` for all `g` is zero. -/
def New.IsTraceNondeg (r : G →* GL n k) : Prop :=
  ∀ x ∈ Submodule.span k (Set.range fun g : G ↦ (r g : Matrix n n k)),
    (∀ g : G, (x * r g).trace = 0) → x = 0

/-- The integers `e i` are free: two vectors `α`, `β` of natural numbers with
`∑ α i = ∑ β i ≤ (n + 1) ^ 2` and `∑ α i * e i = ∑ β i * e i` are equal. -/
def New.HasNoSmallRelations {n : ℕ} (e : Fin n → ℤ) : Prop :=
  ∀ d : ℕ, d ≤ (n + 1) ^ 2 → {α : Fin n →₀ ℕ | Finsupp.degree α = d}.InjOn (Finsupp.weight e)

end TraceFormDefs

/-!
## Polynomials evaluated at matrices and fixed matrices

`New.map_aeval_matrix` and `New.aeval_semiconj` say that `z(Y)` is compatible with ring maps and
with intertwining matrices.
-/

namespace New

open Matrix Polynomial GeneralLinearGroup Finset Algebra

variable {R S n m : Type*} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n] {σ : S →+* S}
  [Fintype m] {ψ : R →+* S} {c : Matrix m n R} {x Y : Matrix n n R}

/-- Applying the ring map `ψ` to the entries of `z(Y)` gives the value at the matrix `Y.map ψ` of
the polynomial `z.map ψ`. -/
lemma map_aeval_matrix (ψ : R →+* S) (Y : Matrix n n R) (z : R[X]) :
    (aeval Y z).map ψ = aeval (Y.map ψ) (z.map ψ) :=
  (aeval_map Y ψ z).symm

/-- If `c` intertwines the square matrices `x` and `y`, then it intertwines `q(x)` and `q(y)`. -/
lemma aeval_semiconj [DecidableEq m] {y : Matrix m m R} (h_semiconj : c * x = y * c) (q : R[X]) :
    c * aeval x q = aeval y q * c :=
  (aeval_mul_eq_mul_aeval h_semiconj.symm q).symm

/-- For a normal matrix `x`, the conjugate transpose of `w(x)` commutes with `z(x)`. -/
lemma commute_conjTranspose_aeval [StarRing R] (x : Matrix n n R) [IsStarNormal x] {w z : R[X]} :
    Commute (aeval x w)ᴴ (aeval x z) := by
  -- `star x` commutes with `x`, hence with `w(x)`; so `w(x)ᴴ` commutes with `x`, hence with `z(x)`.
  have h_star : Commute (star x) (aeval x w) := aeval_semiconj (star_comm_self' x) w
  have h_conj : Commute (aeval x w)ᴴ x := h_star.symm.star_left
  exact aeval_semiconj h_conj.eq z

/-- Polynomials congruent modulo the characteristic polynomial of `Y` agree at `Y`. -/
lemma aeval_eq_of_charpoly_dvd_sub {p q : R[X]} (h : Y.charpoly ∣ p - q) :
    aeval Y p = aeval Y q := by
  rw [← sub_eq_zero, ← map_sub]
  exact aeval_eq_zero_of_dvd_aeval_eq_zero h Y.aeval_self_charpoly

/-- Let `σ` be a ring endomorphism of `S` and `ψ : R →+* S` an injective ring homomorphism whose
image contains every element fixed by `σ`. If applying `σ` to the entries of `g : GL n S` leaves
`g` unchanged, then `g` is obtained from an element of `GL n R` by applying `ψ` to the entries. -/
lemma exists_gl_map_eq_of_fixed (hψ_inj : Function.Injective ψ)
    (h_fixed : ∀ x : S, σ x = x → x ∈ ψ.range) {g : GL n S} (hg : g.map σ = g) :
    ∃ k : GL n R, GeneralLinearGroup.map ψ k = g := by
  -- Lift the entries of `g` and of `g⁻¹`; the lifts are inverse to each other as `ψ` is injective.
  have h_lift {u : GL n S} (hu : u.map σ = u) : ∃ N : Matrix n n R, N.map ψ = u := by
    choose N hN using fun i j : n ↦ h_fixed (u i j) ((GeneralLinearGroup.ext_iff _ _).1 hu i j)
    exact ⟨of N, Matrix.ext hN⟩
  apply TauCeti.exists_units_map_eq_of_mem_range (f := ψ.mapMatrix (m := n))
    (Matrix.map_injective hψ_inj)
  · exact h_lift hg
  · exact h_lift (u := g⁻¹) (by rw [map_inv, hg])

end New
