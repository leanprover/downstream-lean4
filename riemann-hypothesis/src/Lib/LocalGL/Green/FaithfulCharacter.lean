module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.NumberTheory.MulChar.Injective

/-!
# A faithful complex character over a finite field

Tau Ceti's `MulChar.exists_injective_algebraicClosure` gives an injective multiplicative character
from the algebraic closure of a finite field to `ℂ`. Green's characters use a fixed choice
`New.faithfulChar` of such a character.
-/

@[expose] public section

noncomputable section

namespace New

open Function

variable (k : Type*) [Field k] [Finite k]

/-- A chosen injective multiplicative character from the algebraic closure of `k` to `ℂ`
(arbitrary if there is none). For finite `k` one exists (`New.exists_injective_mulChar`), so the
chosen character is injective (the instance `New.faithfulChar_injective`). -/
def faithfulChar : MulChar (AlgebraicClosure k) ℂ :=
  Classical.epsilon fun T : MulChar (AlgebraicClosure k) ℂ ↦ Injective T

/-- The field K is algebraically closed and the multiplicative character T : K → ℂ is injective,
so it embeds K^× in ℂ^×. -/
class IsFaithfulMulChar (K : Type*) [Field K] (T : outParam (MulChar K ℂ)) :
    Prop extends IsAlgClosed K where
  /-- The character T is injective. -/
  injective : Injective T

/-- The algebraic closure of a finite field has an injective multiplicative character to `ℂ`. -/
theorem exists_injective_mulChar :
    ∃ T : MulChar (AlgebraicClosure k) ℂ, Injective T :=
  MulChar.exists_injective_algebraicClosure k ℂ

/-- For a finite field `k` the character `faithfulChar k`, chosen among the multiplicative
characters from the algebraic closure of `k` to `ℂ`, is injective, so it is faithful
(`IsFaithfulMulChar`). -/
instance faithfulChar_injective {k : Type*} [Field k] [Finite k] :
    IsFaithfulMulChar (AlgebraicClosure k) (faithfulChar k) where
  injective := Classical.epsilon_spec (exists_injective_mulChar k)

end New
