module

public import New.Appendix.DiscreteSeries.Positions
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.StationaryPosition

/-!
# The stationary position

Existence of a stationary position `(v, i₀)` with entrywise polynomial bounds for a steep
doubled Harish-Chandra parameter `l` and a matching parameter `k`
(`IsSteep.exists_isStationary`), delegated to Tau Ceti.
-/

@[expose] public section

noncomputable section

open Matrix

namespace New.DiscreteSeries

variable {n m X : Type} {ε : n → ℤˣ} {η : m → ℤˣ} {L L' d : ℕ}
variable [Fintype n] [DecidableEq n] {l : HCParam ε}
  {B : ℝ} {e : X ⊕ Fin L ≃ n}
variable [Fintype m] [DecidableEq m] {k : HCParam η} {e' : X ⊕ Fin L' ≃ m}

/-- **The stationary position.** Let `l` be steep for `(X, L, B)` with `B ≥ 1`: on `X` the signs `ε`
are `+1` and the weight `μ` of its lowest `K`-type is `0`, and on the other `L` coordinates the
signs are `+, -, …` and `μ` decreases strictly in `[-3 B, -B]`. Let the weight `μ'` of the lowest
`K`-type of `k` vanish on `X`, where the signs `η` are `+1`, and increase strictly in `[0, B']` on
the other `L'` coordinates, where the signs are `+, -, …`. Let `B' ≥ 0` and `L = L' + 2 d + 1`. Then
there is a stationary position `(v, i₀)` with `j₀ = d + 1` vectors. Moreover `v_{j₀}` has the norm
`(-1) ^ L'`, and the entries of the `v_j`, of `i₀` and of `μ ^ a v₁` for `a ≤ 2 d` have modulus at
most `(3 B + B') ^ L`. -/
theorem IsSteep.exists_isStationary {B' : ℝ} (hl : IsSteep l B e) (hB : 1 ≤ B)
    (hL : L = L' + 2 * d + 1) (hX_sign : ∀ x : X, η (e' (Sum.inl x)) = 1)
    (hX_zero : ∀ x : X, k.lowestKType (e' (Sum.inl x)) = 0)
    (h_alt : ∀ j : Fin L', η (e' (Sum.inr j)) = (-1) ^ j.val)
    (h_mono : StrictMono fun j : Fin L' ↦ k.lowestKType (e' (Sum.inr j))) (hB' : 0 ≤ B')
    (h_mem : ∀ j : Fin L', (k.lowestKType (e' (Sum.inr j)) : ℝ) ∈ Set.Icc 0 B') :
    ∃ (v : Matrix n (Fin (d + 1)) ℂ) (i₀ : Matrix n m ℂ),
      IsStationary l k e e' d v i₀ ∧
      (vᴴ * signMatrix ε * v) (Fin.last d) (Fin.last d) = (-1) ^ L' ∧
      (∀ (i : n) (a : Fin (d + 1)), ‖v i a‖ ≤ (3 * B + B') ^ L) ∧
      (∀ (i : n) (j : m), ‖i₀ i j‖ ≤ (3 * B + B') ^ L) ∧
      ∀ a : ℕ, a ≤ 2 * d → ∀ i : n,
        ‖(intDiagonal l.lowestKType ^ a *ᵥ v.col 0) i‖ ≤ (3 * B + B') ^ L := by
  -- The distinct integer weights are separated by at least `1`.
  have h_one_le {a b : ℤ} (hab : a ≠ b) : 1 ≤ |(a : ℝ) - b| :=
    mod_cast Int.one_le_abs (sub_ne_zero.2 hab)
  obtain ⟨v, i₀, hS, hlast, hv, hi₀, hpow⟩ :=
    TauCeti.exists_isStationaryPosition_and_norm_le
      (ε := fun i ↦ (ε i : ℂ)) (η := fun j ↦ (η j : ℂ))
      (w := fun i ↦ (l.lowestKType i : ℝ)) (w' := fun j ↦ (k.lowestKType j : ℝ))
      (e := e) (e' := e') hL
      (fun x ↦ by simp [hl.sign_inl, hX_sign]) (fun x ↦ by simp [hX_sign])
      (fun i ↦ by simp [hl.sign_inr]) (fun j ↦ by simp [h_alt])
      (fun x ↦ by simp [hl.weight_eq_zero, hX_zero])
      (Int.cast_strictMono.comp_strictAnti hl.weight_strictAnti)
      (Int.cast_strictMono.comp h_mono) hB hB' hl.weight_mem h_mem
      (fun _ _ hij ↦ h_one_le (hl.weight_strictAnti.injective.ne hij))
      (fun _ _ hij ↦ h_one_le (h_mono.injective.ne hij))
  simp only [Complex.ofReal_intCast] at hS hpow
  refine ⟨v, i₀,
    ⟨⟨hS.card_eq, hS.linearIndependent, hS.gram_eq_zero, hS.gram_last, hS.isometry, hS.orthogonal⟩,
      hS.mul_submatrix_castSucc,
      formAdjoint_signMatrix ε η i₀ ▸ hS.formAdjoint_mul_mul,
      fun i x ↦ by simpa [col_apply, Pi.single_apply] using congrFun (hS.col_eq_single x) i⟩,
    hlast, hv, hi₀, hpow⟩


end New.DiscreteSeries

end
