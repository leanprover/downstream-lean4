module

public import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.HaarAverage
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import Lib.GLn.SchurModule.SchurOrthogonality
public import Lib.GLn.SchurModule.GramMatrix
public import Lib.General.LinearAlgebra.MatrixPolynomials
import Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Lib.GLn.SchurModule.WeylKernel

/-!
# Irreducibility under U(n)^Φ, polarisation and averaging of determinant polynomials

The representations `New.conjWeylRep κ e` of the compact group U(n)^Φ are irreducible, and so is the
module `New.nablaFamily` of semi-invariant polynomials.

## Main definitions and results

* `New.conjWeylRep_isIrreducible`: the determinant-twisted Weyl representation is irreducible.
* `New.span_conjWeylRep_eq_top`, `New.mem_span_rowSubst_unitary`: irreducibility under U(n)^Φ, for
  coordinate vectors and for semi-invariant polynomials.
* `New.exists_pairedDetProd_eq_sum_unitary`: for `card p < card n`, a product of determinants
  `det (η τ k * Y τ)` is a combination of unitary translates of one product of powers of minors,
  with coefficients independent of `Y`.
* `New.exists_forall_eq_mul_map_det_pow`: a linear form `M` that takes the unitary translates of a
  polynomial `q` in square matrices to `t * ∏ τ, det (u τ) ^ c τ` has
  `t = a * M (∏ τ, det (z τ) ^ c τ)`, with `a` depending only on `q` and `c`.

Notions from other files:
* `New.conjWeylRep κ e`: the action of U(n)^Φ on the coordinate vectors `WeylIndex n κ → ℂ` by the
  Schur matrices of the conjugate matrices, times the powers `e` of their determinants;
  `USign (1 : n → ℤˣ)` is the unitary group U(n).
* `New.nablaFamily`: the module of Borel semi-invariant polynomials in rows (τ,a), coloured by τ,
  whose weight has `κ τ h` columns of height `h` at τ, for the heights below |n_τ|.
* `New.rowSubst`: for matrices z_τ, the substitution f ↦ f(zy).
* `New.pairedDetProd`: the element ∏_τ ∏_k det(η_{τk} Y_τ) of a ℂ-algebra S, for n×p matrices Y_τ
  over S and complex p×n matrices η_{τk}.
* `New.Rows.variableMinor`: the minor det(x_{τ,i(a),j(b)}) of the matrix of variables at τ, in rows
  i and columns j.

## Relation to the literature

Irreducibility under U(n) is part of the known theory of the contravariant form on Weyl's lattice.
See `Lib.GLn.SchurModule.SchurNorm`.
-/

@[expose] public section

noncomputable section

/-!
## Irreducibility and polarisation of products of determinants

Let `card p < card n`. A product of `d τ` maximal minors of each `n × p` matrix of variables lies in
the module `New.nablaFamily` whose diagram at `τ` has `d τ` columns of height `card p`. This module
is irreducible under U(n)^Φ, so the unitary translates of one product of powers of minors span it.
-/

section Polarisation

open Matrix MvPolynomial Submodule Fintype ComplexOrder New.GL

namespace New

variable {Φ n : Type} [Fintype Φ] [Fintype n] {κ : Φ → ℕ → ℕ}

variable {p : Type} [Fintype p] [DecidableEq p] {ι : Φ → Type} [∀ τ : Φ, Fintype (ι τ)]

/-- An algebra map `φ` carries `pairedDetProd Y η`, the product over `τ` and `k` of the
`det (η τ k * Y τ)`, to the same product for the images of the matrices `Y τ` under `φ`. -/
lemma map_pairedDetProd {S S' : Type} [CommRing S] [Algebra ℂ S] [CommRing S'] [Algebra ℂ S']
    (φ : S →ₐ[ℂ] S') (Y : Φ → n → p → S) (η : (τ : Φ) → ι τ → Matrix p n ℂ) :
    φ (pairedDetProd Y η) = pairedDetProd (fun (τ : Φ) (i : n) (k : p) ↦ φ (Y τ i k)) η := by
  simp [pairedDetProd, det_apply', Matrix.mul_apply]

omit [Fintype Φ] in
/-- By the Cauchy–Binet formula, the determinant of a `p × n` complex matrix `c` times the `n × p`
matrix of the first `card p` columns of variables at `τ` is a combination of maximal minors, so it
lies in `nabla` with weight `∑ i ∈ Finset.range (card p), Finsupp.single (τ, i) 1`. -/
private lemma det_map_mul_of_X_mem_nabla (τ : Φ) (c : Matrix p n ℂ) :
    (c.map (algebraMap ℂ (MatrixPoly (Σ _ : Φ, n) ℂ)) *
        of fun (i : n) (k : p) ↦
          (X (⟨τ, i⟩, (equivFin p k : ℕ)) : MatrixPoly (Σ _ : Φ, n) ℂ)).det ∈
      nabla ℂ (Sigma.fst (β := fun _ : Φ ↦ n))
        (∑ i ∈ Finset.range (card p), Finsupp.single (τ, i) 1) := by
  have h_det := det_sum_smul_X (n := fun _ : Φ ↦ n) τ (c.submatrix (equivFin p).symm id)
  refine Set.mem_of_eq_of_mem (Eq.trans ?_ h_det) ?_
  · rw [← det_submatrix_equiv_self (equivFin p).symm]
    simp [Matrix.mul_apply, smul_eq_C_mul, Matrix.submatrix]
  exact sum_mem fun I _ ↦ smul_mem _ _ (minor_mem_nabla fun _ ↦ rfl)

/-- Let `card p < card n` and let `Y τ` be the `n × p` matrix formed by the first `card p` columns
of the variables at `τ`, numbered by `equivFin p`. The product `pairedDetProd Y η` of the
`det (η τ k * Y τ)` lies in the module `New.nablaFamily` of Borel semi-invariants whose diagram at
`τ` has `card (ι τ)` columns of height `card p`. -/
lemma pairedDetProd_mem_nablaFamily (hp : card p < card n) (η : (τ : Φ) → ι τ → Matrix p n ℂ) :
    pairedDetProd (fun (τ : Φ) (i : n) (k : p) ↦ X (⟨τ, i⟩, (equivFin p k : ℕ))) η ∈
      nablaFamily ℂ (fun _ : Φ ↦ n) fun τ : Φ ↦ Pi.single (card p) (card (ι τ)) := by
  have h_weight :
      diagramWeight (rankAt fun _ : Φ ↦ n) (fun τ : Φ ↦ Pi.single (card p) (card (ι τ))) =
        ∑ τ : Φ, ∑ _k : ι τ, ∑ i ∈ Finset.range (card p), Finsupp.single (τ, i) 1 := by
    simp [diagramWeight, Pi.single_apply, hp]
  rw [nablaFamily, h_weight]
  -- Semi-invariants multiply and their weights add.
  exact SetLike.prod_mem_graded _ _ _ fun τ _ ↦
    SetLike.prod_mem_graded _ _ _ fun k _ ↦ det_map_mul_of_X_mem_nabla τ (η τ k)

/-- Let `Y τ` be the `n × p` matrix formed by the first `card p` columns of the variables at `τ`,
numbered by `equivFin p`. The substitution `rowSubst z` of `z y` for `y` takes `pairedDetProd Y η`,
the product of the `det (η τ k * Y τ)`, to the product of the `det (η τ k * z τ * Y τ)`. -/
lemma rowSubst_pairedDetProd_X (z : Φ → Matrix n n ℂ) (η : (τ : Φ) → ι τ → Matrix p n ℂ) :
    rowSubst z (pairedDetProd (fun (τ : Φ) (i : n) (k : p) ↦ X (⟨τ, i⟩, (equivFin p k : ℕ))) η) =
      pairedDetProd (fun (τ : Φ) (i : n) (k : p) ↦ X (⟨τ, i⟩, (equivFin p k : ℕ)))
        fun (τ : Φ) (k : ι τ) ↦ η τ k * z τ := by
  rw [map_pairedDetProd]
  simp only [pairedDetProd, Matrix.map_mul, Matrix.mul_assoc]
  congr! 4
  -- Entry by entry, the substitution takes the matrix `Y τ` of variables to `z τ * Y τ`.
  ext : 2
  simp [rowSubst, Matrix.mul_apply, smul_eq_C_mul]

/-- Substituting `Y τ` for the first `card p` columns of variables in `MatrixPoly (Σ _ : Φ, n) ℂ`
sends `pairedDetProd` on the variable matrices to `pairedDetProd Y ξ` for every `ξ`. -/
private lemma exists_aeval_pairedDetProd_X {S : Type} [CommRing S] [Algebra ℂ S]
    (Y : Φ → n → p → S) :
    ∃ φ : MatrixPoly (Σ _ : Φ, n) ℂ →ₐ[ℂ] S,
      ∀ {ι : Φ → Type} [∀ τ : Φ, Fintype (ι τ)] (ξ : (τ : Φ) → ι τ → Matrix p n ℂ),
        φ (pairedDetProd (fun (τ : Φ) (i : n) (k : p) ↦ X (⟨τ, i⟩, (equivFin p k : ℕ))) ξ) =
          pairedDetProd Y ξ := by
  let value : (Σ _ : Φ, n) × ℕ → S := fun (⟨τ, i⟩, t) ↦
    if ht : t < card p then Y τ i ((equivFin p).symm ⟨t, ht⟩) else 0
  exact ⟨aeval value, fun ξ ↦ by simp [value, map_pairedDetProd]⟩

variable [DecidableEq n]

section

variable [DecidableEq Φ]

/-- On the product over `Φ` of copies of U(n), the conjugate Weyl representation with
`κ τ h` columns of height `h` at `τ` and determinant powers `e τ` is irreducible. -/
lemma conjWeylRep_isIrreducible (e : Φ → ℤ) :
    Representation.IsIrreducible (conjWeylRep (s := (1 : n → ℤˣ)) κ e) := by
  refine IsSimpleOrder.of_forall_eq_top fun S hS ↦ ?_
  obtain ⟨v, hvS, hv⟩ := S.toSubmodule.ne_bot_iff.mp
    (fun h ↦ hS (Subrepresentation.toSubmodule_injective h))
  apply Subrepresentation.toSubmodule_injective
  change S.toSubmodule = ⊤
  -- If `w` is outside `S`, a linear form `f` kills `S` and has `f w ≠ 0`.
  -- By Schur orthogonality `(dim ρ)⁻¹ ⟨v, v⟩ f w` is the integral of `f (ρ(x) v) ⟨v, ρ(x⁻¹) w⟩`.
  refine eq_top_iff'.2 fun w ↦ by_contra fun hw ↦ ?_
  obtain ⟨f, hf_ne : f w ≠ 0, hf_ker⟩ := exists_le_ker_of_notMem hw
  have h_kill (x : Φ → USign (1 : n → ℤˣ)) : f (conjWeylRep κ e x v) = 0 :=
    hf_ker (S.apply_mem_toSubmodule x hvS)
  have h_norm : gramForm v v ≠ 0 := (weylGramOver_posDef.dotProduct_mulVec_pos hv).ne'
  have h_zero : (card (WeylIndex n κ) : ℂ)⁻¹ * gramForm v v * f w = 0 := by
    simp [-card_pi, ← schur_orthogonality e f v w v, h_kill]
  simp [-card_pi, h_norm, hf_ne] at h_zero

/-- For the Weyl representation of weight `κ` and determinant powers `e` on U(n)^Φ,
the translates of every nonzero vector `v` span the coordinate space. -/
lemma span_conjWeylRep_eq_top (e : Φ → ℤ) {v : WeylIndex n κ → ℂ} (hv : v ≠ 0) :
    span ℂ (Set.range fun x : Φ → USign (1 : n → ℤˣ) ↦ conjWeylRep κ e x v) = ⊤ := by
  let ρ := conjWeylRep (s := (1 : n → ℤˣ)) κ e
  let : Representation.IsIrreducible ρ := conjWeylRep_isIrreducible e
  have h_ne : ρ.cyclicSubrepresentation v ≠ ⊥ := by
    intro h
    have h_mem := ρ.mem_cyclicSubrepresentation_self v
    rw [h] at h_mem
    exact hv (by simpa using h_mem)
  change span ℂ (Set.range fun x ↦ ρ x v) = ⊤
  rw [← ρ.toSubmodule_cyclicSubrepresentation v,
    (eq_bot_or_eq_top (ρ.cyclicSubrepresentation v)).resolve_left h_ne,
    Subrepresentation.toSubmodule_top]

end

/-- Entrywise complex conjugation on the unitary group `USign (1 : n → ℤˣ)`. -/
private noncomputable abbrev conjUnitary : USign (1 : n → ℤˣ) →* USign (1 : n → ℤˣ) :=
  U.map (starRingEnd ℂ)

/-- The map `toPoly` intertwines the conjugate Weyl representation `conjWeylRep κ 0` of
`U(n)^Φ` with row substitution by the transpose of the entrywise complex conjugate. -/
private lemma toPoly_conjWeylRep [DecidableEq Φ] (x : Φ → USign (1 : n → ℤˣ))
    (v : WeylIndex n κ → ℂ) :
    toPoly (fun _ : Φ ↦ n) κ (conjWeylRep κ 0 x v) =
      rowSubst (fun τ : Φ ↦ (conjUnitary (x τ)).val.valᵀ) (toPoly (fun _ : Φ ↦ n) κ v) := by
  have h_rep : conjWeylRep κ 0 x v =
      schur κ (fun τ : Φ ↦ (conjUnitary (x τ)).val.val) *ᵥ v := by
    simp [conjWeylRep, weylRep, conjUnitary, U.map]
  rw [h_rep, toPoly_schur FitsRanks.refl]
  simp [schurDetExp, detPow]

/-- The module `New.nablaFamily` of Borel semi-invariant polynomials of weight `κ` is irreducible
under U(n)^Φ: if `f` is a non-zero member (a polynomial in `MatrixPoly (Σ _ : Φ, n) ℂ`, whose
variables are `X (⟨τ, i⟩, t)` with row `(τ, i)` and column `t : ℕ`), each member `g` is a linear
combination of the polynomials `y ↦ f (uᵀ y)` with `u` in U(n)^Φ = `Φ → USign 1`. Here
`New.rowSubst z f` is `y ↦ f (z y)`.

This is Weyl's theorem that the highest weight modules of GL_n(ℂ) are irreducible under the compact
group U(n), for polynomial weights and products of copies of U(n). -/
lemma mem_span_rowSubst_unitary {f g : MatrixPoly (Σ _ : Φ, n) ℂ}
    (hf : f ∈ nablaFamily ℂ (fun _ : Φ ↦ n) κ) (hf_ne : f ≠ 0)
    (hg : g ∈ nablaFamily ℂ (fun _ : Φ ↦ n) κ) :
    g ∈ span ℂ (Set.range fun u : Φ → USign (1 : n → ℤˣ) ↦
      rowSubst (fun τ : Φ ↦ (u τ).val.valᵀ) f) := by
  classical
  -- `toPoly` maps the coordinate vectors onto `nablaFamily` and turns the action of `x` into
  -- substitution of the transpose of the conjugate of `x`, which is again unitary.
  rw [← range_toPoly] at hf hg
  obtain ⟨v, rfl⟩ := hf
  obtain ⟨w, rfl⟩ := hg
  have hw : w ∈ span ℂ (Set.range fun x : Φ → USign (1 : n → ℤˣ) ↦ conjWeylRep κ 0 x v) := by
    simp [span_conjWeylRep_eq_top 0 (ne_zero_of_map hf_ne)]
  refine mapsTo_span (f := toPoly (fun _ : Φ ↦ n) κ) ?_ hw
  rintro _ ⟨x, rfl⟩
  exact ⟨conjUnitary ∘ x, (toPoly_conjWeylRep x v).symm⟩

/-- For an injective map `r : p → n`, the polynomial `pairedDetProd` on the first `card p` columns
of variables at the constant family `(1 : Matrix n n ℂ).submatrix r id` is nonzero. -/
private lemma pairedDetProd_X_submatrix_one_ne_zero {r : p → n} (hr : r.Injective) :
    pairedDetProd (S := MatrixPoly (Σ _ : Φ, n) ℂ)
      (fun (τ : Φ) (i : n) (k : p) ↦ X (⟨τ, i⟩, (equivFin p k : ℕ)))
      (fun (τ : Φ) (_ : ι τ) ↦ (1 : Matrix n n ℂ).submatrix r id) ≠ 0 := by
  -- Its value at the transpose of `(1 : Matrix n n ℂ).submatrix r id` is `1`.
  let Y := (1 : Matrix n n ℂ).submatrix id r
  obtain ⟨φ, hφ⟩ := exists_aeval_pairedDetProd_X fun _ : Φ ↦ Y
  have h_frame : (1 : Matrix n n ℂ).submatrix r id * of Y = 1 :=
    (one_submatrix_mul r (.refl n) _).trans (submatrix_one r hr)
  refine ne_zero_of_map (f := φ) ?_
  rw [hφ]
  simp [pairedDetProd, h_frame]

/-- Polarisation. Let `card p < card n`, and let `η₀` be the `p × n` matrix whose row `k` is the
standard basis vector at `r k`, for an injective `r`. For all complex `p × n` matrices `η τ k`, the
product `pairedDetProd Y η` of the `det (η τ k * Y τ)` is a finite combination of the products
`∏ τ, det (η₀ * (u τ)ᵀ * Y τ) ^ card (ι τ)` with `u τ` unitary (`USign 1` is U(n)). The
coefficients do not depend on the matrices `Y τ` or on the algebra `S` that holds their entries. -/
theorem exists_pairedDetProd_eq_sum_unitary (hp : card p < card n) {r : p → n}
    (hr : r.Injective) (η : (τ : Φ) → ι τ → Matrix p n ℂ) :
    ∃ c : (Φ → USign (1 : n → ℤˣ)) →₀ ℂ,
      ∀ (S : Type) [CommRing S] [Algebra ℂ S] (Y : Φ → n → p → S),
        pairedDetProd Y η =
          c.sum fun (u : Φ → USign (1 : n → ℤˣ)) (z : ℂ) ↦ z • pairedDetProd Y
            fun (τ : Φ) (_ : ι τ) ↦ (1 : Matrix n n ℂ).submatrix r id * (u τ).val.valᵀ := by
  classical
  -- Prove the identity for matrices of variables, in the irreducible module `nablaFamily`; then put
  -- `Y` in for the variables.
  let P (ξ : (τ : Φ) → ι τ → Matrix p n ℂ) : MatrixPoly (Σ _ : Φ, n) ℂ :=
    pairedDetProd (fun (τ : Φ) (i : n) (k : p) ↦ X (⟨τ, i⟩, (equivFin p k : ℕ))) ξ
  let η₀ (τ : Φ) (_ : ι τ) : Matrix p n ℂ := (1 : Matrix n n ℂ).submatrix r id
  have h_subst (u : Φ → USign (1 : n → ℤˣ)) :
      rowSubst (fun τ ↦ (u τ).val.valᵀ) (P η₀) = P fun τ k ↦ η₀ τ k * (u τ).val.valᵀ :=
    rowSubst_pairedDetProd_X _ η₀
  have h_span : P η ∈ span ℂ (Set.range fun u : Φ → USign (1 : n → ℤˣ) ↦
      rowSubst (fun τ ↦ (u τ).val.valᵀ) (P η₀)) :=
    mem_span_rowSubst_unitary (pairedDetProd_mem_nablaFamily hp η₀)
      (pairedDetProd_X_submatrix_one_ne_zero hr) (pairedDetProd_mem_nablaFamily hp η)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h_span
  refine ⟨c, fun S _ _ Y ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := exists_aeval_pairedDetProd_X Y
  simp only [← hφ, P, ← hc, map_finsuppSum, map_smul, h_subst, η₀]

end New

end Polarisation

/-!
## Averaging polynomials in square matrices

A tuple `u` of unitary matrices carries a polynomial `q (z)` to `q (uᵀ z)`.
-/

section Averaging

open Matrix MvPolynomial New.GL New.Rows

namespace New

variable {Φ n : Type} [Fintype Φ] [Fintype n] [DecidableEq n]

/-- Averaging over U(n)^Φ = `Φ → USign 1`. Let `q` be a polynomial in square matrices `z τ`. There
is a number `a` such that every linear form `M` with `M (q (uᵀ z)) = t * ∏ τ, det (u τ) ^ c τ` for
all unitary `u` has `t = a * M (∏ τ, det (z τ) ^ c τ)`. Here `t = M q`, by `u = 1`, and `det (z τ)`
is `variableMinor τ id id`. -/
lemma exists_forall_eq_mul_map_det_pow (c : Φ → ℕ) (q : MvPolynomial (Φ × n × n) ℂ) :
    ∃ a : ℂ, ∀ (M : MvPolynomial (Φ × n × n) ℂ →ₗ[ℂ] ℂ) (t : ℂ),
      (∀ u : Φ → USign (1 : n → ℤˣ),
        M (aeval (fun ((τ, j, k) : Φ × n × n) ↦ ∑ i : n, (u τ).val.val i j • X (τ, i, k)) q) =
          t * ∏ τ : Φ, (u τ).val.val.det ^ c τ) →
      t = a * M (∏ τ : Φ, variableMinor τ id id ^ c τ) := by
  obtain ⟨a, ha⟩ := TauCeti.exists_forall_eq_mul_map_det_pow c q
  refine ⟨a, fun M t hM ↦ ha M t fun u ↦ ?_⟩
  simpa using hM fun τ ↦
    U.of (by simp) (u τ : Matrix n n ℂ)
      (by simp [← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').mp (u τ).2])

end New

end Averaging

end
