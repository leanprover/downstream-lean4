module

public import TauCeti.Combinatorics.GridPath.TwoGrid
public import Lib.Speed

/-!
# Monotone paths through two square grids, and their turns

The combinatorics of the paths along which forms are moved through the two grids of unitary groups,
the grid of the `Y^i_j` and the grid of the `Ỹ^i_j`, is supplied by Tau Ceti's
`TauCeti.GridPath` and `TauCeti.TwoGridPath`.

This file re-exports those definitions and theorems under `New.GridPath` and `New.TwoGridPath`,
and adds `TauCeti.TwoGridPath.Turn.exists_corner` combining the two off-diagonal cases via a
boolean grid selector `z`.
-/

@[expose] public section

namespace TauCeti.TwoGridPath

/-- For `i < j`, a turn at `(i, j)` replaces a down-right corner in `Γ.half false`.
In the reflected half the same corner is recorded at `(j, i)`. -/
lemma Turn.exists_corner {m i j : ℕ} {Γ Γ' : TwoGridPath m} {z : Bool}
    (h_turn : Γ.Turn (bif z then (j, i) else (i, j)) Γ') (hij : i < j) :
    ∃ (q : GridPath 0 m i (j + 1)) (r : GridPath (i + 1) j Γ.diagonalIndex Γ.diagonalIndex),
      Γ.half z = q.down.right.append r ∧
      Γ' = ⟨Γ.diagonalIndex, Function.update Γ.half z (q.right.down.append r)⟩ := by
  cases z with
  | false => exact h_turn.exists_half_false_eq_of_lt hij
  | true => exact h_turn.exists_half_true_eq_of_gt hij

end TauCeti.TwoGridPath

namespace New

export TauCeti (GridPath TwoGridPath)

namespace GridPath
export TauCeti.GridPath (nil down right append column row row_zero row_succ squares column_self
  column_of_lt le_and_le eq_row squares_append bounds_of_mem_squares squares_row
  exists_corner_or_eq_down_or_eq)
end GridPath

namespace TwoGridPath
export TauCeti.TwoGridPath (first last Turn squares mem_squares diagonalIndex_le squares_subset
  squares_first squares_last exists_turn turn_induction)
end TwoGridPath

end New
