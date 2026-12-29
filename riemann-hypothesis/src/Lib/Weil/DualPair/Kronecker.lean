module

public import Lib.General.Groups.CongruenceSubgroups
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Kronecker

/-!
# The action x ↦ hxg⁻¹ on matrices as a map of unitary groups

`New.U.kroneckerHom` sends `(g, h)` in `U S × U T` to the Kronecker product `h ⊗ₖ g⁻¹ᵀ`, the matrix
of `x ↦ h x g⁻¹` on matrices indexed by pairs (row, column). Here `New.U J` is the group of
invertible `g` with `gᴴ J g = J`.

* `Matrix.GeneralLinearGroup.kronecker`: Mathlib's Kronecker product of two invertible matrices,
  as an invertible matrix.
* `New.U.kroneckerHom`: the homomorphism of unitary groups.
* `New.map_kronecker`: applying a ring homomorphism entrywise commutes with the Kronecker product.

## Relation to the literature

Known; see `Lib.Weil.DualPair.ThetaLiftConvergence` for sources.
-/

@[expose] public section

open Matrix Kronecker

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

attribute [local simp] Matrix.GeneralLinearGroup.kronecker

/-- For SK = 1 and J = T ⊗ Kᵀ, the homomorphism (g, h) ↦ h ⊗ (g⁻¹)ᵀ from U(S) × U(T) to U(J). -/
@[simps! apply_coe_val]
noncomputable def New.U.kroneckerHom [CommRing R] [StarRing R] {S K : Matrix n n R}
    {T : Matrix m m R} {J : Matrix (m × n) (m × n) R} (hS : S * K = 1) (h : J = T ⊗ₖ Kᵀ) :
    U S × U T →* U J :=
  MonoidHom.mk'
    (fun p ↦
      ⟨Matrix.GeneralLinearGroup.kronecker p.2 (transposeGL p.1⁻¹), by
        subst h
        convert Matrix.kroneckerHom_mem_unitaryGroupOf p.2.2
          (Matrix.inverseTranspose_mem_unitaryGroupOf hS p.1.2)
        exact Units.ext <| by
          simp [GeneralLinearGroup.coe_kroneckerHom, GeneralLinearGroup.coe_inverseTranspose]⟩)
    (fun _ _ ↦ Subtype.ext <| Units.ext <| by simp [← mul_kronecker_mul])

/-- Applying a ring homomorphism `f` entrywise commutes with the Kronecker product:
(A ⊗ B).map f = A.map f ⊗ B.map f. -/
lemma New.map_kronecker {a b c d R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (A : Matrix a b R) (B : Matrix c d R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  aesop
