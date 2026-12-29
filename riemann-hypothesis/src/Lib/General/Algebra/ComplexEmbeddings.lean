module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.FieldTheory.IsAlgClosed.Embedding
public import Lib.Speed

/-!
# Extending embeddings of countable rings into ℂ

An embedding of a countable ring into `ℂ` extends along an embedding into an integral domain of
cardinality at most that of `ℂ`.

## Main definitions and results

* `New.exists_ringHom_complex_extend` lets one view a point over an integral domain of cardinality
  at most that of ℂ as a complex point, compatibly with given embeddings of a countable base ring in
  the domain and in ℂ.
-/

@[expose] public section

open Cardinal

/-! ## Extension of embeddings of a countable ring into ℂ -/

section ComplexExtension

/-- Let `D` be a countable ring, `K` an integral domain with `#K ≤ #ℂ`, and `f : D → K`, `φ : D → ℂ`
injective ring maps. Then `φ` extends along `f` to a ring map `ψ : K → ℂ`. -/
lemma New.exists_ringHom_complex_extend {D : Type*} {K : Type} [CommRing D] [Countable D]
    [CommRing K] [IsDomain K] {f : D →+* K} {φ : D →+* ℂ} (hf : Function.Injective f)
    (hφ : Function.Injective φ) (h_le : #K ≤ #ℂ) :
    ∃ ψ : K →+* ℂ, ψ.comp f = φ := by
  obtain ⟨ψ, -, hψ⟩ := TauCeti.IsAlgClosed.exists_ringHom_extend_of_cardinal_le
    (E := ℂ) (by simp [aleph0_lt_continuum]) hf hφ (by simpa using h_le)
  exact ⟨ψ, hψ⟩

end ComplexExtension
