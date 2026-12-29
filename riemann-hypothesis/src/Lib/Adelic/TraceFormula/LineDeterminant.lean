module

import TauCeti.Analysis.InnerProductSpace.LineRelation
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Lib.Speed

/-!
# Traces on the range of an idempotent from traces of a raising operator

Let `T⁺`, `T⁻` be adjoint operators on a finite-dimensional inner product space with
`T⁺ * T⁻ = d • (1 + c • e)`, where `d, c > 0`, `e` is idempotent and `A` commutes with `T⁺` and
`T⁻`. The traces of the `A ^ l * T⁺ ^ i`, `l, i ≥ 1`, determine the trace of `A` on the range of `e`
(`LineRelation.trace_mul_mean_eq`), delegated to Tau Ceti.
-/

@[expose] public section

open Module LinearMap InnerProductSpace

noncomputable section

namespace New

variable {B B' : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [NormedAddCommGroup B'] [InnerProductSpace ℂ B']
variable {d c : ℝ}

/-- The line relations among operators `T⁺ = Tp`, `T⁻ = Tm`, `e` and `A`: `T⁻` is the adjoint of
`T⁺`, `e` is idempotent, `T⁺ T⁻ = d (1 + c e)` with `c, d > 0`, and `A` commutes with `T⁺` and
`T⁻`. They are meant for the stabiliser of a line in `GL_n(𝒪)`, `𝒪` a local ring with residue
field of order `q`: there `e` is the mean over `GL_n(𝒪)` (whence `mean` in the names of the
lemmas), `d = q ^ (n - 2)` and `c = q ^ n - 1`. -/
structure LineRelation (d c : ℝ) (A Tp Tm e : End ℂ B) : Prop where
  /-- The constant `d` is positive. -/
  d_pos : 0 < d
  /-- The constant `c` is positive. -/
  c_pos : 0 < c
  /-- `e` is idempotent. -/
  idem : IsIdempotentElem e
  /-- `T⁻` is the adjoint of `T⁺`. -/
  adjoint : ∀ x y : B, ⟪Tp x, y⟫_ℂ = ⟪x, Tm y⟫_ℂ
  /-- `T⁺ T⁻ = d (1 + c e)`. -/
  mul_eq : Tp * Tm = (d : ℂ) • (1 + (c : ℂ) • e)
  /-- `A` commutes with `T⁺`. -/
  commute_plus : Commute A Tp
  /-- `A` commutes with `T⁻`. -/
  commute_minus : Commute A Tm

namespace LineRelation

variable {A Tp Tm e : End ℂ B} {A' Tp' Tm' e' : End ℂ B'} (h : LineRelation d c A Tp Tm e)
include h

variable [Module.Finite ℂ B] [Module.Finite ℂ B']

/-- `T⁻` is the Hilbert-space adjoint of `T⁺`. -/
private lemma adjoint_eq : Tp.adjoint = Tm := by
  rw [(eq_adjoint_iff Tp Tm).2 h.adjoint, adjoint_adjoint]

/-- The line relation rewritten in terms of `Tp.adjoint`. -/
private lemma mul_adjoint_eq : Tp * Tp.adjoint = (d : ℂ) • (1 + (c : ℂ) • e) := by
  rw [h.adjoint_eq, h.mul_eq]

variable (h' : LineRelation d c A' Tp' Tm' e')
include h'

section MatchingTraces

variable (h_trace : ∀ l i : ℕ,
  trace ℂ B (A ^ (l + 1) * Tp ^ (i + 1)) = trace ℂ B' (A' ^ (l + 1) * Tp' ^ (i + 1)))
include h_trace

/-- Let `A, T⁺, T⁻, e` and `A', T⁺', T⁻', e'` satisfy the line relations (`T⁺`, `T⁻` adjoint,
`T⁺ T⁻ = d (1 + c e)`, `A` commuting with both) for the same `c, d > 0`. If the traces of
`A ^ (l + 1) * T⁺ ^ (i + 1)` and `A' ^ (l + 1) * T⁺' ^ (i + 1)` agree for all `l, i`, then so do
the traces of `A * e` and `A' * e'`, which are those of `A` and `A'` on the ranges of `e` and
`e'`. -/
theorem trace_mul_mean_eq :
    trace ℂ B (A * e) = trace ℂ B' (A' * e') := by
  refine LinearMap.trace_mul_eq_of_trace_pow_mul_pow_eq_of_mul_adjoint_eq h.idem h'.idem
    h.d_pos.ne' (add_pos one_pos h.c_pos) h.c_pos.ne' h.mul_adjoint_eq h'.mul_adjoint_eq
    h.commute_plus (h.adjoint_eq.symm ▸ h.commute_minus) h'.commute_plus
    (h'.adjoint_eq.symm ▸ h'.commute_minus) fun l i hl hi ↦ ?_
  obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  exact h_trace l' i'

end MatchingTraces

end LineRelation

end New

end
