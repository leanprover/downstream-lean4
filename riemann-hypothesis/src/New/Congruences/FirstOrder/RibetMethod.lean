module
public import Lib.Speed
import Lib.General.LinearAlgebra.Eigenvalues
import TauCeti.LinearAlgebra.Matrix.Charpoly.Amitsur
import TauCeti.LinearAlgebra.Matrix.Charpoly.Ribet
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks
import TauCeti.LinearAlgebra.Matrix.Trace.Ideal
import TauCeti.RepresentationTheory.GroupAlgebra.Ribet.Element

/-!
# Amitsur's formula and Ribet's method for matrices over an algebra

We use Amitsur's formula to control characteristic polynomial coefficients and apply Tau Ceti's
Ribet element theorem to a matrix of tied rows.
Here `u x` (`x : Y`) is a family of matrix representations of `G`. The
coefficients of their characteristic polynomials, as functions of `x`, lie in an algebra `S` of
functions `Y → L`. 'In the image of `R`' is written `∈ (algebraMap R L).range`. The file ends with
Ribet's element for a square matrix of tied rows, a matrix whose rows give relations modulo a left
ideal whose traces are controlled.

## Main definitions and results

* `New.exists_family_algHom_charpoly_mem`: the group representations assemble into a single
  algebra map whose characteristic polynomials have coefficients in the specified algebra.
* `TauCeti.exists_ribet_element_of_tied_rows_of_blocks` supplies the tied-row determinant
  calculation after viewing the coefficient algebra as an `O`-subalgebra.
* `New.Selmer.exists_ribet_element_of_tied_rows`: Ribet's element for a matrix of tied rows, for
  representations `u x` (`x : Y`) of `O[G]` and an algebra `S` of functions `Y → L` that contains
  the constants from `O` and, as functions of `x`, the coefficients of the characteristic
  polynomials of the group elements.
-/

@[expose] public section

namespace New

open Matrix Algebra Submodule Polynomial MonoidAlgebra Finset

variable {O Y σ G L R N Λ : Type*} [CommRing O] [Fintype σ] [DecidableEq σ] [Group G] [CommRing L]
  [Algebra O L] [CommRing R] [Algebra R L]
  {S : Subalgebra R (Y → L)} [Fintype N] [DecidableEq N] [Ring Λ] [Algebra R Λ]

/-- Let `u x` (`x : Y`) be representations of `O[G]` such that the coefficients of the
characteristic polynomials of the group elements, as functions `Y → L` of `x`, lie in the image of
`A`, and let `κ : O → A` agree with `algebraMap O (Y → L)` after `algebraMap A (Y → L)`. Then the
family lifts to an `A`-algebra map `ρ` from `A[G]` to matrices over `Y → L` which (a) is `u x` at
the point `x` on elements coming from `O[G]`, and (b) has all its characteristic polynomials with
coefficients in the image of `A` (Amitsur's formula passes from the group elements to their
span). -/
lemma exists_family_algHom_charpoly_mem {A : Type*} [CommRing A] [Algebra A (Y → L)]
    (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* A)
    (hκ : (algebraMap A (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈
        (algebraMap A (Y → L)).range) :
    ∃ ρ : A[G] →ₐ[A] Matrix σ σ (Y → L),
      (∀ (x : Y) (r : O[G]) (i j : σ), ρ (mapRingHom G κ r) i j x = algebraMap O L (u x r i j)) ∧
      ∀ (a : A[G]) (k : ℕ), (ρ a).charpoly.coeff k ∈ (algebraMap A (Y → L)).range := by
  let uL (x : Y) : G →* Matrix σ σ L :=
    (lift O (Matrix σ σ L) G).symm ((ofId O L).mapMatrix.comp (u x))
  let ρ : A[G] →ₐ[A] Matrix σ σ (Y → L) :=
    lift A (Matrix σ σ (Y → L)) G (piRingEquiv.symm.toMonoidHom.comp (.pi uL))
  have hρ (x : Y) (g : G) (i j : σ) :
      ρ (.single g 1) i j x = algebraMap O L (u x (.single g 1) i j) := by
    change (lift A (Matrix σ σ (Y → L)) G _ (.single g 1)) i j x = _
    rw [lift_single, one_smul]
    rfl
  have hκ_apply (c : O) (x : Y) : algebraMap A (Y → L) (κ c) x = algebraMap O L c :=
    congrFun (RingHom.congr_fun hκ c) x
  refine ⟨ρ, fun x r i j ↦ ?_, ρ.charpoly_coeff_mem_range_of_span (basis G A).span_eq ?_⟩
  · induction r using induction_on with
    | of g =>
      change ρ (mapRingHom G κ (.single g 1)) i j x = algebraMap O L (u x (.single g 1) i j)
      rw [mapRingHom_single, κ.map_one]
      exact hρ x g i j
    | add r r' hr hr' =>
      rw [map_add (mapRingHom G κ), map_add ρ, map_add (u x),
        Matrix.add_apply, Matrix.add_apply, Pi.add_apply, map_add (algebraMap O L),
        hr, hr']
    | smul c r hr =>
      have h_smul : mapRingHom G κ (c • r) = κ c • mapRingHom G κ r := by
        rw [Algebra.smul_def, map_mul (mapRingHom G κ), Algebra.smul_def]
        congr 1
        exact RingHom.congr_fun (mapRingHom_comp_algebraMap (M := G) κ) c
      rw [h_smul, map_smul ρ, Matrix.smul_apply, Algebra.smul_def, Pi.mul_apply, hκ_apply,
        hr, map_smul (u x), Matrix.smul_apply, smul_eq_mul,
        map_mul (algebraMap O L)]
  · -- The group elements span `A[G]`, and their characteristic polynomials have coefficients
    -- in the image of `A`.
    rintro _ ⟨g, rfl⟩ k
    obtain ⟨c, hc⟩ := h_coeff g k
    refine ⟨c, hc.trans (funext fun x ↦ ?_)⟩
    have h_eval : (u x (.single g 1)).map (algebraMap O L) =
        (ρ (.single g 1)).map (Pi.evalRingHom (fun _ ↦ L) x) := by
      ext i j
      exact (hρ x g i j).symm
    change ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k =
      (ρ (.single g 1)).charpoly.coeff k x
    rw [h_eval, charpoly_map, Polynomial.coeff_map, Pi.evalRingHom_apply]


/-- Cayley–Hamilton for a family. Let `ρ` be a representation of `Λ` over `Y → L` whose
characteristic polynomials have their coefficients in the image of `A`, and let `w' : Λ` act
through `ρ` as `u x w` at each point `x`. Then the function `x ↦ det (u x w)` is the image of an
element `D` of `A`, and `ρ` sends some left multiple of `w'` to the scalar matrix `D`. -/
lemma Selmer.exists_mul_eq_algebraMap_det {A Λ : Type*} [CommRing A] [Ring Λ]
    {instAL : Algebra A Λ} [Algebra A (Y → L)] (u : Y → O[G] →ₐ[O] Matrix σ σ O)
    (ρ : Λ →ₐ[A] Matrix σ σ (Y → L))
    (h_charpoly : ∀ (a : Λ) (k : ℕ), (ρ a).charpoly.coeff k ∈ (algebraMap A (Y → L)).range)
    (w : O[G]) (w' : Λ) (hρw : ∀ (x : Y) (i j : σ), ρ w' i j x = algebraMap O L (u x w i j)) :
    ∃ D : A, (algebraMap A (Y → L) D = fun x : Y ↦ algebraMap O L (u x w).det) ∧
      ∃ v : Λ, ρ (v * w') = algebraMap A (Matrix σ σ (Y → L)) D := by
  let _ := instAL
  obtain ⟨v, D, hD, hv, -⟩ :=
    ρ.exists_mul_eq_smul_one_of_charpoly_coeff_mem_range (h_charpoly w')
  refine ⟨D, funext fun x ↦ ?_, v, ?_⟩
  · change Pi.evalRingHom (fun _ : Y ↦ L) x (algebraMap A (Y → L) D) = algebraMap O L (u x w).det
    rw [← hD, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply]
    congr 1
    ext i j
    exact hρw x i j
  · rw [map_mul ρ, hv, Algebra.algebraMap_eq_smul_one]

/-- Auxiliary version of `Selmer.det_mem_of_coeff_mem` for an arbitrary `A`-algebra `Y → L`: if
`κ : O →+* A` lifts `algebraMap O (Y → L)` and the characteristic polynomial coefficients of all
group elements lie in the range of `algebraMap A (Y → L)`, then so does the determinant of every
`w : O[G]`. -/
private lemma Selmer.det_mem_of_coeff_mem_aux {A : Type*} [CommRing A] [Algebra A (Y → L)]
    (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* A)
    (hκ : (algebraMap A (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈
        (algebraMap A (Y → L)).range)
    (w : O[G]) :
    (fun x : Y ↦ algebraMap O L (u x w).det) ∈ (algebraMap A (Y → L)).range := by
  obtain ⟨ρ, hρ, h_charpoly⟩ := exists_family_algHom_charpoly_mem u κ hκ h_coeff
  obtain ⟨D, hD, -⟩ := Selmer.exists_mul_eq_algebraMap_det u ρ h_charpoly w (mapRingHom G κ w)
    (fun x i j ↦ hρ x w i j)
  exact ⟨D, hD⟩

/-- Let `u x` (`x : Y`) be representations of `O[G]`, and let `κ : O → S` send an element of `O` to
the constant function. If the coefficients of the characteristic polynomials of the group elements,
as functions `Y → L` of `x`, lie in the subalgebra `S`, then so does the determinant of every
`w : O[G]`. -/
lemma Selmer.det_mem_of_coeff_mem (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* S)
    (hκ : (algebraMap S (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈ S)
    (w : O[G]) :
    (fun x : Y ↦ algebraMap O L (u x w).det) ∈ S := by
  obtain ⟨D, hD⟩ :=
    Selmer.det_mem_of_coeff_mem_aux u κ hκ (fun g k ↦ ⟨⟨_, h_coeff g k⟩, rfl⟩) w
  rw [← hD]
  exact D.property

/-- Ribet's element for a matrix of tied rows. Let `u x` (`x : Y`) be representations of `O[G]`, and
let `S` be an algebra of functions `Y → L` that contains the constants from `O` and, as functions of
`x`, the coefficients of the characteristic polynomials of the group elements. Let `𝒥` be an
`S`-module of functions `Y → L`, `I` the left ideal spanned by `y`, and `𝔞` the left ideal spanned
by the elements whose traces against every group element lie in `𝒥`. Let `B` be a square matrix,
indexed like `y` by the finite type `N`, of tied rows: the entries of `B y` lie in `𝔞 + I ρ₀`.
Suppose that for `x ∈ 𝓧`, `u x` is, after reindexing along `blockEquiv`, the block `ψ x` plus the
characters `η e`, that `ρ₁` is `μ₀` on `η 0` and zero on the other summands, and that `ρ₀` is zero
on `η 0`. Then one `f : S` multiplies `det (u x w)` into `𝒥` for every `w ∈ I`, and its value at
`x ∈ 𝓧` is `μ₀ det (ψ x B) ∏ det (η e B)`. -/
lemma Selmer.exists_ribet_element_of_tied_rows {r : Type*} [Fintype r] [DecidableEq r] {t : ℕ}
    [NeZero t] (blockEquiv : r ⊕ Fin t ≃ σ) (u : Y → O[G] →ₐ[O] Matrix σ σ O) (κ : O →+* S)
    (hκ : (algebraMap S (Y → L)).comp κ = algebraMap O (Y → L))
    (h_coeff : ∀ (g : G) (k : ℕ),
      (fun x : Y ↦ ((u x (.single g 1)).map (algebraMap O L)).charpoly.coeff k) ∈ S)
    (𝒥 : Submodule S (Y → L)) (y : N → O[G]) (ρ₀ ρ₁ : O[G]) (B : Matrix N N O[G])
    (hB_tied : ∀ i : N,
      ∃ a ∈ span O[G] {w : O[G] | ∀ g : G,
        (fun x : Y ↦ algebraMap O L (u x w * u x (.single g 1)).trace) ∈ 𝒥},
      ∃ z ∈ span O[G] (Set.range y), (B *ᵥ y) i = a + z * ρ₀)
    {𝓧 : Set Y} (ψ : 𝓧 → O[G] →ₐ[O] Matrix r r O) (η : Fin t → O[G] →ₐ[O] O)
    (hu_block : ∀ (x : 𝓧) (w : O[G]),
      u x w = reindex blockEquiv blockEquiv
        (fromBlocks (ψ x w) 0 0 (diagonal fun e : Fin t ↦ η e w)))
    (hψ₁ : ∀ x : 𝓧, ψ x ρ₁ = 0) {μ₀ : O} (hη₁ : ∀ e : Fin t, η e ρ₁ = if e = 0 then μ₀ else 0)
    (hη₀ : η 0 ρ₀ = 0) :
    ∃ f : S,
      (∀ w ∈ span O[G] (Set.range y),
        (f : Y → L) * (fun x : Y ↦ algebraMap O L (u x w).det) ∈ 𝒥) ∧
      ∀ x : 𝓧, (f : Y → L) x = algebraMap O L
        (μ₀ * (comp N N r r O (B.map (ψ x))).det * ∏ e : Fin t, (B.map (η e)).det) := by
  let S' : Subalgebra O (Y → L) :=
    { S.toSubring with
      algebraMap_mem' := fun o ↦ by
        rw [← hκ, RingHom.comp_apply]
        exact (κ o).property }
  let J' : Submodule S' (Y → L) :=
    { 𝒥.toAddSubmonoid with
      smul_mem' := fun s x hx ↦ 𝒥.smul_mem (⟨s.val, s.property⟩ : S) hx }
  have hJ_mem (f : Y → L) : f ∈ J' ↔ f ∈ 𝒥 := Iff.rfl
  have h_coeff' (g : G) (k : ℕ) :
      (fun x ↦ algebraMap O L ((u x (.single g 1)).charpoly.coeff k)) ∈ S' := by
    change _ ∈ S
    simpa only [Matrix.charpoly_map, Polynomial.coeff_map] using h_coeff g k
  obtain ⟨f, hf, hJ, hval⟩ :=
    TauCeti.exists_ribet_element_of_tied_rows_of_blocks (e := blockEquiv)
      u S' h_coeff' J' y ρ₀ ρ₁ B
      (by simpa only [map_mul, hJ_mem] using hB_tied) ψ η hu_block hψ₁ 0 hη₁ hη₀
  exact ⟨⟨f, hf⟩, fun w hw ↦ (hJ_mem _).1 (hJ w hw), hval⟩

end New
