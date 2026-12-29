module

public import New.Determinant.AuxiliaryForms.InterlacingBranching
import Lib.GLn.SchurModule.SchurNorm
import Lib.Weil.CompactLift.DefiniteThetaLift
import New.Determinant.AuxiliaryForms.GridFirstColumns
import New.Determinant.AuxiliaryForms.RegularParameters
import New.OneLift.ComparisonOperator.GluedLattices

/-!
# The periods on the last path

On the last path all spaces are positive definite. Forms are read as algebraic forms on the groups
`New.stdSpace`, and theta lifts become algebraic. Using the bounded integral branching pairing from
`GL (n + 1)` to `GL n` (`New.Exchange.IsBranchingPairing`, `New.Exchange.exists_isBranchingPairing`,
which live in `New.Determinant.AuxiliaryForms.InterlacingBranching` and are re-exported here), a
period over the smaller definite group becomes a constant times an integral over finite points. This
gives the finite sum `Ξ = New.Data.lastPathPeriod` to which all periods on the last path are
proportional. This is part of the construction of spanning forms on `U(Y_0)` with integral twisted
lifts and bounded conjugates; the denominators and the conjugates of `Ξ` are bounded in
`New.Determinant.AuxiliaryForms.SpanningForms`. The prefix `lastPath` of a name refers to the
last path, which consists of the edges between the nodes `(z, j, m)`, `j ≤ m`.

## Main definitions and results

* `New.Data.exists_lastPathPeriod_mem_smul_norm_le`: for a path datum, `Ξ` is a sum of a controlled
  number of terms, each with the bound that holds for the pairings of the vectors reached by the
  lifts.
* `New.Data.isProportional_lastPathPeriod`: every period on the last path is a constant times `Ξ`
  divided by the index of the level `J(𝔪₀)` on `Y_m`, which differs from the index of `J(𝔪)` by a
  constant factor.

Notions from other files:
* `New.IsHCParam`: `l` lists twice the Harish-Chandra parameter of the weight `(κ, e)`, in some
  order; `κ` counts the columns of each height and `e` is the exponent of the determinant.
* `New.ofAlgForm`: the function g ↦ ⟨v⁺, ρ(g_∞⁻¹) φ(g_f)⟩ on the adelic group attached to an
  algebraic form φ, with v⁺ = `New.highestVector` for the parameter.
* `New.classIntegral`: the integral over Γ \ G of a smooth left Γ-invariant function, for the Haar
  measure that gives the level K volume 1, written as a sum over classes.
* `New.StdClasses`: the double cosets of G_f by its rational points on the left and a level K on
  the right.
* `New.Data`: the admissible data `D` for the fixed parameters `P`. They give the CM field `D.E`,
  its infinite places `D.Φ` and the number `m = D.m` of lifts in the chain.
* `New.Data.gridSpace`: the Hermitian space at the node `(z, i, j)`, for the offset `0`. It is
  `Y^i_j` if `z = false` and `Ỹ^j_i` if `z = true`, and `Y_j = Y^0_j`.
* Moduli of a twist `ϑ` with places `Q`, where `ϖ = D.piM` and `b = D.natB`: `𝔪 = ϖ ^ b Q`
  (`New.Data.gridModulus`), `𝔪₀ = ϖ Q` and `𝔟 = ϖ ^ b` (`New.Data.triangleModulus`). The level
  `J(𝔞)` consists of the integral finite points that reduce to `1` modulo `𝔞`.
-/

@[expose] public section

noncomputable section

namespace New.Data

/-!
## The last path: weights, levels, kernels and the finite sum

On the last path all spaces are positive definite. Its two halves run through the nodes `(z, j, m)`,
`j ≤ m`, which are the spaces `Y^j_m` and `Ỹ^m_j`.
-/

section LastPathDefs

open Fintype Subgroup Exchange Matrix

variable {P : Parameters} (D : Data P) (z : Bool) (j : ℕ)

/-- The index type of the space at the node `(z, j, m)` of the last path, which is `Y^j_m` if
`z = false` and `Ỹ^m_j` if `z = true`. Here `D` is a choice of admissible data for the parameters
`P`, `m = D.m` is the number of lifts, and `GridIndex` indexes the coordinates at a node. -/
abbrev LastPathIndex : Type := D.GridIndex z j D.m

/-- Let `D` be admissible data, with `m = D.m` lifts and with `D.Φ` the infinite places of the CM
field `D.E`. Fix a half `z` of the last path, through the nodes `(z, i, m)`: the Hermitian spaces
`Y^i_m` for `z = false` and `Ỹ^m_i` for `z = true`. For the edge from `i` to `i + 1`, let
`gridWeight z i n` be the weight of its character at the end with index type `n`. Along this half
every new block of the parameter lies below all old entries. So there are column multiplicities
`κ` and exponents `e i` of the determinant with three properties.
* `IsLiftWeight`: the rank grows from `i` to `i + 1`, no column has height strictly between the two
  ranks, and `e i` is the weight at the upper end plus the number of columns whose height is the
  rank at `i`.
* The weight at the lower end is `e (i + 1)`.
* For `i ≤ m` the weight `(κ, e i)` has the doubled Harish-Chandra parameter `-gridParam z 0 i m`
  of the forms moved along this half (the offset `0` selects the grids): conjugate forms on `Y^i_m`
  and forms on `Ỹ^m_i`. -/
theorem exists_isLiftWeight_isHCParam :
    ∃ (κ : D.Φ → ℕ → ℕ) (e : ℕ → D.Φ → ℤ),
      (∀ i : ℕ, IsLiftWeight (D.LastPathIndex z i) (D.LastPathIndex z (i + 1)) κ
        (D.gridWeight z i (D.LastPathIndex z (i + 1))) (e i)) ∧
      (∀ i : ℕ, D.gridWeight z i (D.LastPathIndex z i) = e (i + 1)) ∧
      ∀ i ≤ D.m, IsHCParam κ (e i) (-D.gridParam z 0 i D.m) := by
  -- Choose `κ` to fit the parameter at `j = 0`, with `D.gap - D.t - z` columns of each height
  -- `card (ι j)`, `j ≥ 1`, and no other columns higher than `card (ι 0)`. The parameters at larger
  -- `j` follow by induction: across an edge where the weight lifts, parameters correspond exactly
  -- when the second is that of the new weight.
  let ι : ℕ → Type := D.LastPathIndex z
  have h_edge (j : ℕ) (hj : j + 1 ≤ D.m) :
      ParamsCorrespond (D.gridWeight z j (ι j)) (D.gridWeight z j (ι (j + 1)))
        (-D.gridParam z 0 j D.m) (-D.gridParam z 0 (j + 1) D.m) 1 1 := by
    simpa [gridSigns_eq_one] using D.paramsCorrespond_grid_succ_left z j D.m hj le_rfl
  have h_mono : StrictMono fun j ↦ card (ι j) :=
    strictMono_nat_of_lt_succ (by simp [ι, card_gridIndex, D.t_odd.pos])
  have hm : 1 ≤ D.m := D.nat_le_of_hasLogBound
  let κ₁ : ℕ → ℕ := (Set.range fun j ↦ card (ι j)).indicator fun _ ↦ D.gap - D.t - z.toNat
  obtain ⟨κ, h_param, h_above⟩ :
      ∃ κ : D.Φ → ℕ → ℕ,
        IsHCParam κ (fun w ↦ D.gridWeight z 0 (ι 1) w + κ w (card (ι 0)))
          (-D.gridParam z 0 0 D.m) ∧
        ∀ w : D.Φ, ∀ k > card (ι 0), κ w k = κ₁ k :=
    exists_isHCParam_of_le (fun _ ↦ κ₁) (fun w ↦ (D.hasGap_gridParam w z 0 0 D.m).neg)
      (le_div_two_add_of_paramsCorrespond (h_edge 0 hm) (h_mono one_pos))
  let e (j : ℕ) (τ : D.Φ) : ℤ := D.gridWeight z j (ι (j + 1)) τ + κ τ (card (ι j))
  have h_up (j : ℕ) :
      IsLiftWeight (ι j) (ι (j + 1)) κ (D.gridWeight z j (ι (j + 1))) (e j) := by
    refine ⟨fun τ ↦ ⟨(h_mono j.lt_add_one).le, fun k hk ↦ ?_⟩, h_mono j.lt_add_one, rfl⟩
    obtain ⟨h_lower, h_upper⟩ := Finset.mem_Ioo.1 hk
    have h_not_rank (i : ℕ) : card (ι i) ≠ k :=
      h_mono.monotone.ne_of_lt_of_lt_nat j h_lower h_upper i
    rw [h_above τ k ((h_mono.monotone j.zero_le).trans_lt h_lower)]
    simp [κ₁, h_not_rank]
  have h_next (j : ℕ) : D.gridWeight z j (ι j) = e (j + 1) := by
    ext τ
    have h_columns : κ τ (card (ι (j + 1))) = D.gap - D.t - z.toNat := by
      simp [h_above τ _ (h_mono j.succ_pos), κ₁]
    simp only [e, h_columns]
    -- `D.liftWeight` grows by `D.gap` from `j + 1` to `j + 2`. The rank grows by `2 (D.t + z)`
    -- from `j` to `j + 2`, so its half grows by `D.t + z`, and `D.t + 1 ≤ D.gap`.
    have h_div : (card (ι (j + 2)) + (!z).toNat) / 2 =
        (card (ι j) + (!z).toNat) / 2 + (D.t + z.toNat) := by
      rw [show card (ι (j + 2)) + (!z).toNat =
        card (ι j) + (!z).toNat + 2 * (D.t + z.toNat) by simp only [ι, card_gridIndex]; ring]
      exact Nat.add_mul_div_left _ _ two_pos
    have h_sizes : D.k + D.t + 1 ≤ D.halfGap := D.k_add_t_add_one_le_halfGap
    have h_gap : D.gap = 2 * D.halfGap := rfl
    rw [gridWeight, gridWeight, h_div, D.liftWeight_succ (j + 1) τ]
    cases z <;> simp only [Bool.toNat_true, Bool.toNat_false] <;> omega
  refine ⟨κ, e, h_up, h_next, fun j hj ↦ ?_⟩
  induction j with
  | zero => exact h_param
  | succ j ih =>
    rw [← h_next j]
    exact ((ih (by lia)).paramsCorrespond_iff (h_up j)).1 (h_edge j hj)

/-- The column multiplicities of the weights along the half `z` of the last path. -/
def lastPathColumns : D.Φ → ℕ → ℕ := (D.exists_isLiftWeight_isHCParam z).choose

/-- The exponents of the determinant in the weights along the half `z` of the last path. -/
def lastPathDetExp : ℕ → D.Φ → ℤ := (D.exists_isLiftWeight_isHCParam z).choose_spec.choose

/-- The weight at the node `(z, j, m)` goes up to the rank of the node `(z, j + 1, m)`, along the
weight at the upper end of the character of the edge between them. -/
lemma isLiftWeight_lastPathColumns :
    IsLiftWeight (D.LastPathIndex z j) (D.LastPathIndex z (j + 1)) (D.lastPathColumns z)
      (D.gridWeight z j (D.LastPathIndex z (j + 1))) (D.lastPathDetExp z j) :=
  (D.exists_isLiftWeight_isHCParam z).choose_spec.choose_spec.1 j

/-- The weight at the lower end of the character of the edge from `(z, j, m)` to `(z, j + 1, m)` is
the exponent of the determinant at `(z, j + 1, m)`. -/
lemma gridWeight_eq_lastPathDetExp :
    D.gridWeight z j (D.LastPathIndex z j) = D.lastPathDetExp z (j + 1) :=
  (D.exists_isLiftWeight_isHCParam z).choose_spec.choose_spec.2.1 j

/-- For `j ≤ m`, the weight at the node `(z, j, m)` has the doubled Harish-Chandra parameter
`-gridParam z 0 j m`. -/
lemma isHCParam_lastPathColumns {j : ℕ} (hj : j ≤ D.m) :
    IsHCParam (D.lastPathColumns z) (D.lastPathDetExp z j) (-D.gridParam z 0 j D.m) :=
  (D.exists_isLiftWeight_isHCParam z).choose_spec.choose_spec.2.2 j hj

/-- The space of values of the algebraic forms at the node `(z, j, m)`. -/
abbrev LastPathVector : Type := WeylIndex (D.LastPathIndex z j) (D.lastPathColumns z) → ℂ

/-- Algebraic forms at the node `(z, j, m)`, of the weight given by `lastPathColumns` and
`lastPathDetExp`. -/
abbrev LastPathForm : Type := AlgForm (D.LastPathIndex z j) (D.lastPathColumns z)
  (D.lastPathDetExp z j)

/-- Finite data for the theta lift along the edge from `(z, j, m)` to `(z, j + 1, m)`. In the space
of data on the matrices (`hom`) between the standard spaces of the two ranks, this is the span
(`finitePart`) of the translates of the vacuum under the finite Heisenberg operators. -/
abbrev LastPathFiniteDatum : Type :=
  ((stdSpace D.E (D.LastPathIndex z j)).hom (stdSpace D.E (D.LastPathIndex z (j + 1)))).finitePart

/-- An integer matrix, chosen from `exists_isBranchingPairing`, that is a branching pairing between
the weight of the conjugate forms on `Y^m_m` (the node `(false, m, m)`) and the weight of the forms
on `Ỹ^m_m` (the node `(true, m, m)`). Its properties are stated in
`isBranchingPairing_lastPathBranching`. -/
def lastPathBranching : Matrix (WeylIndex (D.LastPathIndex false D.m) (D.lastPathColumns false))
    (WeylIndex (D.LastPathIndex true D.m) (D.lastPathColumns true)) ℤ :=
  (exists_isBranchingPairing (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
    (D.gridSigns_eq_one le_rfl)
    (D.isHCParam_lastPathColumns true le_rfl) (D.isHCParam_lastPathColumns false le_rfl)
    D.gridParam_interlace).choose

/-- The matrix `lastPathBranching` is a branching pairing for the weights and parameters at the
nodes `(true, m, m)` and `(false, m, m)`. -/
lemma isBranchingPairing_lastPathBranching :
    IsBranchingPairing (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
      (D.lastPathDetExp true D.m)
      (D.lastPathDetExp false D.m)
      (D.gridParam false 0 D.m D.m) (-D.gridParam true 0 D.m D.m) D.lastPathBranching :=
  (exists_isBranchingPairing (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
    (D.gridSigns_eq_one le_rfl)
    (D.isHCParam_lastPathColumns true le_rfl) (D.isHCParam_lastPathColumns false le_rfl)
    D.gridParam_interlace).choose_spec

/-- The bilinear pairing `(v', v) ↦ v' ⬝ᵥ B *ᵥ v` of the matrix `B = D.lastPathBranching`. -/
abbrev lastPathPairing : D.LastPathVector false D.m →ₗ[ℂ] D.LastPathVector true D.m →ₗ[ℂ] ℂ :=
  (dotProductBilin ℂ ℂ).compl₂ (D.lastPathBranching.map (↑)).mulVecLin

/-- Let `D` be admissible data with `m = D.m` lifts and infinite places `D.Φ`. The weights on
`Y^m_m` (`false`) and `Ỹ^m_m` (`true`) have column multiplicities `lastPathColumns` and exponents of
the determinant `lastPathDetExp`; the integer matrix `B = lastPathBranching` pairs their Weyl
modules by `v' ⬝ᵥ B *ᵥ v`. There are integers `N τ` with two properties. Let `f τ : S →+* R` be
homomorphisms, one for each place `τ`, from a commutative star ring to a field of characteristic
zero, and let unitary matrices over `S` act through them (`weylRep`). Moving `v'` by `g` and `v` by
`diag (g, u)` multiplies the pairing by `∏ τ, det (f τ u) ^ N τ`. Also `|N τ|` is at most the number
of boxes of the weight on `Ỹ^m_m` plus the absolute value of its exponent of the determinant at
`τ`. -/
lemma exists_lastPathBranching_equivariant :
    ∃ N : D.Φ → ℤ,
      (∀ (S R : Type) [CommRing S] [StarRing S] [Field R] [CharZero R] (f : D.Φ → S →+* R)
          (g : U (1 : Matrix (D.LastPathIndex false D.m) (D.LastPathIndex false D.m) S))
          (u : U (1 : Matrix Unit Unit S))
          (v' : WeylIndex (D.LastPathIndex false D.m) (D.lastPathColumns false) → R)
          (v : WeylIndex (D.LastPathIndex true D.m) (D.lastPathColumns true) → R),
        weylRep (D.lastPathColumns false) (D.lastPathDetExp false D.m)
          (fun τ : D.Φ ↦ g.val.map (f τ)) *ᵥ
            v' ⬝ᵥ
            D.lastPathBranching.map (↑) *ᵥ weylRep (D.lastPathColumns true)
              (D.lastPathDetExp true D.m)
              (fun τ : D.Φ ↦ (U.block (D.gridDiagEquiv D.m) (g, u)).val.map (f τ)) *ᵥ v =
          (∏ τ : D.Φ, (u.val.map (f τ)).det ^ N τ : Rˣ) * v' ⬝ᵥ D.lastPathBranching.map (↑) *ᵥ v) ∧
      ∀ τ : D.Φ, (N τ).natAbs ≤ boxes (D.lastPathColumns true) (card (D.LastPathIndex true D.m)) +
        (D.lastPathDetExp true D.m τ).natAbs :=
  D.isBranchingPairing_lastPathBranching.exists_equivariant

/-- If `M` bounds the number of boxes of the weight at `(true, m, m)`, then
`‖v' ⬝ᵥ lastPathBranching *ᵥ v‖` is at most `(M ^ M) ^ 3 * √(weylNormSq v') * √(weylNormSq v)`, i.e.
`(M ^ M) ^ 3` times the product of the Gram norms of `v'` and `v`. -/
lemma norm_dotProduct_lastPathBranching_mulVec_le {M : ℕ}
    (hM : boxes (D.lastPathColumns true) (card (D.LastPathIndex true D.m)) ≤ M)
    (v' : D.LastPathVector false D.m) (v : D.LastPathVector true D.m) :
    ‖v' ⬝ᵥ D.lastPathBranching.map (↑) *ᵥ v‖ ≤
      ((M ^ M) ^ 3 : ℕ) * √(weylNormSq v') * √(weylNormSq v) :=
  D.isBranchingPairing_lastPathBranching.norm_le M hM v' v

/-- The period at `(m, m)`. For a real point `g` of `Ỹ^m_m` there is a constant `c` with the
following property. Read algebraic forms `η`, `φ` as functions on the adelic groups by `ofAlgForm`.
The integral of `η(x) φ(diag (x, u) g)` over the adelic quotient of a standard space `V` of the rank
of `Y^m_m` is `c` over the index of the level `K` times the integral (`classIntegral`) of the
branching pairing of `η(h)` and `φ(diag (h, u))` over the finite points `h` modulo the rational
points. -/
lemma exists_integral_eq_lastPathPairing (g : GInf D.E (D.gridSigns true 0 D.m D.m)) :
    ∃ c : ℂ,
      ∀ (V : Space D.E (D.LastPathIndex false D.m) (D.gridSigns false 0 D.m D.m)) [V.IsStd]
        (η : D.LastPathForm false D.m) (φ : D.LastPathForm true D.m) (u : Gf D.E Unit)
        (K : Subgroup (Gf D.E (D.LastPathIndex false D.m))) [IsLevel K],
      ∫ x : New.G D.E (D.gridSigns false 0 D.m D.m),
        ofAlgForm (-D.gridParam false 0 D.m D.m) (D.gridSigns false 0 D.m D.m) η x *
          ofAlgForm (-D.gridParam true 0 D.m D.m) (D.gridSigns true 0 D.m D.m) φ
            (G.reindex (D.gridDiagEquiv D.m) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
              (G.sum (x, 1, u)) *
              (g, 1)) ∂V.quotMeasure =
        c / stdLevelIndex K *
          classIntegral stdRatPoints K fun h : Gf D.E (D.LastPathIndex false D.m) ↦
            D.lastPathPairing (η.val h) (φ.val (U.block (D.gridDiagEquiv D.m) (h, u))) :=
  D.isBranchingPairing_lastPathBranching.exists_integral_eq g

/-- The spaces of the last path are standard positive definite spaces. -/
instance isStd_gridSpace_last {D : Data P} {z : Bool} {i : ℕ} :
    (D.gridSpace 0 z i D.m).IsStd := by
  -- The space is `Y_m` at `z = false`, `i = 0`, and diagonal with all signs `1` at the other nodes.
  -- Writing `D.m` as a successor decides the case distinction in `gridSpace`.
  have hm : D.m = 2 * D.ϱ + 2 := D.m_eq_two_mul_varrho_add_two
  obtain _ | i := i
  · cases z
    · exact D.isStd_spaceY_last
    · rw [hm]; exact isStd_signedSpace (D.gridSigns_eq_one hm.le)
  · rw [hm]; cases z <;> exact isStd_signedSpace (D.gridSigns_eq_one hm.le)

/-- Forms at the outer end `(z, 0, m)` of a half of the last path, as algebraic forms. -/
def lastPathToAlgForm : D.GridForm z 0 D.m ≃ₗ[ℂ] D.LastPathForm z 0 :=
  (D.gridSpace 0 z 0 D.m).toAlgForm (D.isHCParam_lastPathColumns z zero_le)

variable {D}

/-- The rank at the node `(z, j, m)` with `j ≤ m` is at most `2 n_m`, twice the rank `n_m = D.n m`
in the sequence `n_j = k + j (t + 1)` of the data. -/
lemma card_lastPathIndex_le (z : Bool) {j : ℕ} (hj : j ≤ D.m) :
    card (D.LastPathIndex z j) ≤ 2 * D.n D.m :=
  D.card_gridIndex_le hj le_rfl

/-- At the node `(z, j, m)` with `j ≤ m` the exponents of the determinant are at most `⌈20 b⌉` in
absolute value, where `b = D.b` is the large weight of the data. -/
lemma natAbs_lastPathDetExp_le (z : Bool) {j : ℕ} (hj : j ≤ D.m) (τ : D.Φ) :
    (D.lastPathDetExp z j τ).natAbs ≤ ⌈20 * D.b⌉₊ :=
  natAbs_le_of_isHCParam (D.isHCParam_lastPathColumns z hj)
    (by simpa using D.abs_gridParam_le τ hj le_rfl)

/-- At the node `(z, j, m)` with `j ≤ m`, the number of boxes of the weight `D.lastPathColumns z` is
at most `b r ^ 4`, where `b` is `D.natB` and `r` is `D.r`. -/
lemma boxes_lastPathColumns_le_natB_mul (z : Bool) {j : ℕ} (hj : j ≤ D.m) :
    boxes (D.lastPathColumns z) (card (D.LastPathIndex z j)) ≤ D.natB * D.r ^ 4 := by
  have h_entry (τ : D.Φ) (i : D.LastPathIndex z j) :
      |(-D.gridParam z 0 j D.m) τ i| ≤ (⌈20 * D.b⌉₊ : ℕ) := by
    simpa using D.abs_gridParam_le τ hj le_rfl i
  calc boxes (D.lastPathColumns z) (card (D.LastPathIndex z j))
      ≤ card D.Φ * card (D.LastPathIndex z j) * ⌈20 * D.b⌉₊ :=
        boxes_le_card_mul_of_isHCParam (D.isHCParam_lastPathColumns z hj) h_entry
    _ ≤ card D.Φ * (2 * D.n D.m) * ⌈20 * D.b⌉₊ := by grw [card_lastPathIndex_le z hj]
    -- This compares orders of magnitude of the constants of `D`.
    _ ≤ D.natB * D.r ^ 4 := D.nat_le_of_hasLogBound

section Twist

variable (ϑ : D.MFoldTwist) (z : Bool) (j : ℕ)

/-- The level at the node `(z, j, m)` of the last path, inside `Gf D.E (D.LastPathIndex z j)`: the
integral points whose reduction modulo `𝔪 = gridModulus ϑ` lies in `nodeLevel`, which is trivial on
`Y_m` (the node `(false, 0, m)`) and elsewhere the kernel of the reduction modulo the part `𝔟` of
`𝔪` that does not depend on the twist `ϑ`. So it is `J(𝔪)` on `Y_m` and `J(𝔟)` on the other spaces,
where `J(𝔞)` consists of the integral points that reduce to `1` modulo `𝔞`. -/
def lastPathLevel : Subgroup (Gf D.E (D.LastPathIndex z j)) :=
  (gridModulus ϑ).levelOfSubgroup (n := D.LastPathIndex z j) (nodeLevel ϑ (z, j, D.m))
  deriving IsLevel

/-- For every twist `ϑ`, the level `lastPathLevel ϑ z j` at the node `(z, j, m)` of the last path
lies in the principal level `J(𝔟)`, the integral points that reduce to `1` modulo `𝔟`. Here `𝔟` is
generated by `D.gridLevelGen = ϖ ^ D.natB`, with `ϖ = D.piM`. It is the part of the modulus
`𝔪 = 𝔟 Q` of `ϑ` that does not depend on the places `Q` of `ϑ`. -/
theorem lastPathLevel_le_principalLevel (ϑ : D.MFoldTwist) (z : Bool) (j : ℕ) :
    lastPathLevel ϑ z j ≤ principalLevel (D.LastPathIndex z j) D.gridLevelGen := by
  rintro _ ⟨k, hk, rfl⟩
  -- `nodeLevel` is trivial or the kernel of the reduction to the modulus of the trivial twist.
  have h_le : nodeLevel ϑ (z, j, D.m) ≤ (GeneralLinearGroup.map (reduceToTriangle ϑ true)).ker := by
    aesop (add simp nodeLevel)
  -- Reducing in two steps is reducing modulo the modulus of the trivial twist.
  have h_factor : GeneralLinearGroup.map (reduceToTriangle ϑ true)
      ((gridModulus ϑ).reductionGL k) = (gridModulus 1).reductionGL k :=
    Units.ext Modulus.factor_reductionGL
  exact (Modulus.mem_principalLevel_iff gridModulus_one_ideal k).2
    (h_factor.symm.trans (h_le hk))

/-- The character at the lower end of the edge from `(z, j, m)` to `(z, j + 1, m)` has as its weight
the exponent of the determinant at `(z, j + 1, m)`. Its tame part, the family of characters of the
residue fields that gives it on integral finite points, is `gridTamePart ϑ z j`. -/
lemma gridChar_hasWeight_lastPathDetExp :
    (gridChar ϑ z j (D.LastPathIndex z j)).HasWeight (D.lastPathDetExp z (j + 1))
      (gridTamePart ϑ z j) := by
  simpa only [D.gridWeight_eq_lastPathDetExp z j] using
    gridChar_hasWeight ϑ z j (D.LastPathIndex z j)

/-- The theta kernel of the edge from `(z, j, m)` to `(z, j + 1, m)`, for the characters `gridChar`
at the two ends and the level at `(z, j, m)`. The derivatives in the Taylor series of the theta
functions are scaled by the constant `jetScale` of the field `D.E = P.E D.towerExp`. -/
def lastPathKernel : Kernel (D.LastPathIndex z j) (D.LastPathIndex z (j + 1)) (D.lastPathColumns z)
  (D.lastPathDetExp z j)
    (D.lastPathDetExp z (j + 1)) (lastPathLevel ϑ z j) (D.LastPathFiniteDatum z j) :=
  thetaKernel (D.isLiftWeight_lastPathColumns z j) (1 * P.jetScale D.towerExp)
    (gridChar_hasWeight_lastPathDetExp ϑ z j) (gridChar_hasWeight ϑ z j (D.LastPathIndex z (j + 1)))
    (lastPathLevel ϑ z j)

/-- The point `diag (h, u ^ m)` of `Ỹ^m_m` for a finite point `h` of `Y^m_m`, where `u` is the
scalar `flipScalar` of the modulus `𝔪`, acting on the line. -/
def lastPathBlockPoint (h : Gf D.E (D.LastPathIndex false D.m)) :
    Gf D.E (D.LastPathIndex true D.m) :=
  U.block (D.gridDiagEquiv D.m) (h, (gridModulus ϑ).flipScalar ^ D.m)

/-- The two forms have the levels at the outer ends of the last path: `J(𝔪)` for the conjugate form
`y false` on `Y_m` and `J(𝔟)` for the form `y true` on `Ỹ^m_0`. -/
abbrev FixedByOuterLevels (y : ∀ z : Bool, D.GridForm z 0 D.m) : Prop :=
  ∀ z : Bool, D.lastPathToAlgForm z (y z) ∈
    levelSpace (algFormRep (D.lastPathColumns z) (D.lastPathDetExp z 0)) (lastPathLevel ϑ z 0)

end Twist

variable {ϑ : D.MFoldTwist}

/-- The finite datum of an edge of the last path: the indicator of the matrix of the edge, on the
vacuum scaled by a power of `vacuumScale`. -/
def lastPathEdgeDatum (S : EdgeTuple ϑ) (z : Bool) (j : ℕ) : D.LastPathFiniteDatum z j :=
  P.vacuumScale D.towerExp ^ card (D.LastPathIndex z (j + 1) × D.LastPathIndex z j) •
    vacuumDatum (stdSpace D.E (D.LastPathIndex z j)) (stdSpace D.E (D.LastPathIndex z (j + 1)))
      (gridModulus ϑ) (Pi.single (S (rowEdge z j D.m)) 1)

/-- The algebraic form of `F` on the outer node `(z, 0, m)`, lifted along the first `j` edges of the
half `z` of the last path with the data that the tuple `S` gives. -/
abbrev lastPathChain (S : EdgeTuple ϑ) (z : Bool) (j : ℕ) (F : D.GridForm z 0 D.m) :
    D.LastPathForm z j :=
  chain (lastPathKernel ϑ z) (lastPathEdgeDatum S z) j (D.lastPathToAlgForm z F)

/-- The finite sum `Ξ` on the last path. An `EdgeTuple` is a matrix modulo `𝔪` for each pair of
nodes, and `tuplesOn` lists the tuples `S` that vanish off the edges of the last path. For each such
`S` the two chains of lifts of `y false` and `y true` are paired and integrated over the finite
points of `Y^m_m` modulo the rational points; `Ξ` is the sum of these integrals against `Ψ S`. -/
def lastPathPeriod (Ψ : EdgeTuple ϑ → ℂ) (y : ∀ z : Bool, D.GridForm z 0 D.m) : ℂ :=
  ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S *
    classIntegral stdRatPoints (lastPathLevel ϑ false D.m)
      fun h : Gf D.E (D.LastPathIndex false D.m) ↦
        D.lastPathPairing ((lastPathChain S false D.m (y false)).val h)
          ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ h))

end LastPathDefs

/-!
## The last path: the sum over classes

The invariance of a path datum makes the integrand of the sum `Ξ = lastPathPeriod` invariant under
the levels, in each variable. These levels are sufficiently small, so `Ξ` is a plain sum over tuples
of classes.
-/

section LastPathPairingTerms

open Finset Subgroup Pointwise Exchange Rows Matrix TensorChain

variable {P : Parameters} {D : Data P} {ϑ : D.MFoldTwist} {N : ℕ} {Ψ : EdgeTuple ϑ → ℂ}

/-- The edges of the last path are those of the row `m` in both grids. -/
lemma edges_last : (TwoGridPath.last D.m).edges =
    (range D.m).image (fun j : ℕ ↦ rowEdge false j D.m) ∪
      (range D.m).image fun j : ℕ ↦ rowEdge true j D.m := by
  have h_row (z : Bool) (a : ℕ) :
      (GridPath.row D.m a).edges z = (range a).image fun j ↦ rowEdge z j D.m := by
    induction a with
    | zero => simp [GridPath.edges]
    | succ a ih => rw [GridPath.row_succ, GridPath.edges, ih, range_add_one, image_insert]
  rw [← h_row, ← h_row]
  rfl

/-- For a family `g` of invertible matrices at the nodes, the product `edgeCharProd g` of the
characters of the edges of the last path splits into one factor for each of these edges. -/
lemma edgeCharProd_last (g : NodeFamily ϑ) : edgeCharProd g (TwoGridPath.last D.m).edges =
    ∏ z : Bool, ∏ j ∈ range D.m, edgeCharProd g {rowEdge z j D.m} := by
  have h_inj (z : Bool) : Set.InjOn (fun j ↦ rowEdge z j D.m) (range D.m) := by simp [Set.InjOn]
  simp only [edgeCharProd, prod_singleton]
  rw [edges_last, prod_union (by simp [disjoint_left]), prod_image (h_inj false),
    prod_image (h_inj true), Fintype.prod_bool, mul_comm]

/-- Let `g` be a family of invertible matrices modulo `gridModulus ϑ` at the nodes. Let the integral
points `u`, `u'` reduce modulo `gridModulus ϑ` to the values of `g` at the ends `(z, j, m)`,
`(z, j + 1, m)` of the edge `rowEdge z j D.m` of the last path. For a tuple `S` of matrices on the
edges, `tupleAction g S` has the matrix `(g q)⁻¹ * S (p, q) * g p` on the edge from `p` to `q`. Then
the action `ω` of `(u, u')` for `lastPathKernel ϑ z j` takes the datum `lastPathEdgeDatum` of
`tupleAction g S` on this edge to that of `S`, times `edgeCharProd g`, the value of the character of
the edge. -/
lemma lastPathKernel_omega_lastPathEdgeDatum {g : NodeFamily ϑ} {z : Bool} {j : ℕ}
    {u : stdLevel D.E (D.LastPathIndex z j)} {u' : stdLevel D.E (D.LastPathIndex z (j + 1))}
    (hu : g (z, j, D.m) = (gridModulus ϑ).reductionGL u)
    (hu' : g (z, j + 1, D.m) = (gridModulus ϑ).reductionGL u') (S : EdgeTuple ϑ) :
    (lastPathKernel ϑ z j).ω (u.val, u'.val) (lastPathEdgeDatum (tupleAction g S) z j) =
      edgeCharProd g {rowEdge z j D.m} • lastPathEdgeDatum S z j := by
  have h_char : edgeCharProd g {rowEdge z j D.m} =
      pairChar (s := 1) (s' := 1) (gridChar ϑ z j (D.LastPathIndex z j))
        (gridChar ϑ z j (D.LastPathIndex z (j + 1))) ((1, u.val), 1, u'.val) := by
    simp [gridChar_det, edgeCharProd, edgeChar, hu, hu', div_eq_mul_inv]
  rw [h_char, lastPathEdgeDatum, lastPathEdgeDatum, map_smul, smul_comm]
  congr 1
  -- What remains is the action of `pairWeil` on the indicator of the matrix of the edge.
  refine Subtype.ext ?_
  simp_rw [vacuumDatum, ← modDatum_vacVector]
  exact pairWeil_modDatum_single _ _ (by simp [tupleAction, hu, hu'])

/-- Let `Ψ` be a path datum: a function of the matrices on the edges, fixed by admissible families
up to the characters of the edges, with sums of roots of unity as values. Let `a` be a family of
elements of the levels along the last path with `a true m = diag (a false m, 1)`. Then moving the
data of all lifts by `a` does not change the sum against `Ψ` of the pairings of linear images `β`,
`β'` of the two tensors `pure` of data. -/
lemma IsPathDatum.sum_lastPathPairing_omega_invariant
    (hΨ : IsPathDatum N (TwoGridPath.last D.m).edges Ψ)
    (a : ∀ (z : Bool) (j : ℕ), lastPathLevel ϑ z j)
    (ha : (a true D.m).val = U.block (D.gridDiagEquiv D.m) ((a false D.m).val, 1))
    (β : TensorChain (D.LastPathFiniteDatum false) D.m →ₗ[ℂ] D.LastPathVector false D.m)
    (β' : TensorChain (D.LastPathFiniteDatum true) D.m →ₗ[ℂ] D.LastPathVector true D.m) :
    ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S * D.lastPathPairing
        (β (pure (fun j : ℕ ↦ (lastPathKernel ϑ false j).ω ((a false j).val, (a false (j + 1)).val)
          (lastPathEdgeDatum S false j)) D.m))
        (β' (pure (fun j : ℕ ↦ (lastPathKernel ϑ true j).ω ((a true j).val, (a true (j + 1)).val)
          (lastPathEdgeDatum S true j)) D.m)) =
      ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S * D.lastPathPairing
        (β (pure (lastPathEdgeDatum S false) D.m)) (β' (pure (lastPathEdgeDatum S true) D.m)) := by
  -- On the admissible residues of `a`, `Ψ` transforms by the edge characters.
  let u (z : Bool) (j : ℕ) : stdLevel D.E (D.LastPathIndex z j) := inclusion IsLevel.le (a z j)
  have hu (z : Bool) (j : ℕ) : (gridModulus ϑ).reductionGL (u z j) ∈ nodeLevel ϑ (z, j, D.m) :=
    (mem_map_iff_mem (x := u z j) Subtype.val_injective).mp (a z j).prop
  -- The family on the grids: `u` modulo `𝔪` at the nodes of the last path, `1` elsewhere.
  let g : NodeFamily ϑ := fun ⟨z, j, b⟩ ↦
    Pi.mulSingle (M := fun b : ℕ ↦ GL (D.GridIndex z j b) _) D.m
      ((gridModulus ϑ).reductionGL (u z j)) b
  have hg (z : Bool) (j : ℕ) : g (z, j, D.m) = (gridModulus ϑ).reductionGL (u z j) :=
    Pi.mulSingle_eq_same ..
  have h_adm : IsAdmissibleFamily g := by
    refine ⟨fun z ↦ by simpa [hg] using hu z 0, fun j ↦ ?_⟩
    obtain rfl | hj := eq_or_ne D.m j
    · -- At `(m, m)` this is `ha`, reduced modulo `𝔪`.
      obtain ⟨h_int, h_red⟩ :=
        map_block_eq_blockGL (gridModulus ϑ).reduction (D.gridDiagEquiv D.m) (u false D.m) 1
      rw [hg, hg, (Subtype.ext ha : u true D.m = ⟨_, h_int⟩)]
      simpa using! h_red
    · simp [g, hj, Prod.mk_one_one]
  -- Acting by `u` on the data of `tupleAction g S` gives those of `S`, times the characters.
  have h_pure (z : Bool) (S : EdgeTuple ϑ) :
      pure (fun j : ℕ ↦ (lastPathKernel ϑ z j).ω ((a z j).val, (a z (j + 1)).val)
          (lastPathEdgeDatum (tupleAction g S) z j)) D.m =
        (∏ j ∈ range D.m, edgeCharProd g {rowEdge z j D.m}) • pure (lastPathEdgeDatum S z) D.m :=
    pure_smul (lastPathEdgeDatum S z) _ D.m fun j _ ↦
      lastPathKernel_omega_lastPathEdgeDatum (hg z j) (hg z (j + 1)) S
  refine mul_left_cancel₀
    (isOfFinOrder_edgeCharProd g (TwoGridPath.last D.m).edges).isUnit.ne_zero ?_
  rw [← hΨ.sum_tupleAction h_adm, mul_sum]
  refine sum_congr rfl fun S _ ↦ ?_
  simp only [h_pure, edgeCharProd_last, Fintype.prod_bool, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  ring

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum Finset.prod Finset.univ in
/-- Let `S` be a tuple of matrices on the edges, which gives the data of the lifts, and let
`y false`, `y true` be forms at the outer ends of the last path. Lift both forms `m = D.m` times
along the last path (`lastPathChain`), to `Y^m_m` and `Ỹ^m_m`. Consider the function that sends a
finite point `h` of `Y^m_m` to the branching pairing `lastPathPairing` of the value of the first
lift at `h` and the value of the second lift at `lastPathBlockPoint ϑ h`. It lies in
`smoothInvariants stdRatPoints`: it is smooth and left invariant under the rational points. -/
lemma lastPathPairing_lastPathChain_mem_smoothInvariants (S : EdgeTuple ϑ)
    (y : ∀ z : Bool, D.GridForm z 0 D.m) :
    (fun h : Gf D.E (D.LastPathIndex false D.m) ↦
      D.lastPathPairing ((lastPathChain S false D.m (y false)).val h)
        ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ h))) ∈
      smoothInvariants stdRatPoints := by
  -- Each lift is an algebraic form: it has an open stabiliser and is automorphic.
  obtain ⟨h_open, h_aut⟩ := (lastPathChain S false D.m (y false)).property
  obtain ⟨h_open', h_aut'⟩ := (lastPathChain S true D.m (y true)).property
  constructor
  · -- Both lifts are automorphic, and the pairing is invariant under `diag(γ, 1)`.
    rintro _ ⟨γ, rfl⟩ g
    obtain ⟨K, h_equiv, -⟩ := D.exists_lastPathBranching_equivariant
    have h_point : lastPathBlockPoint ϑ ((stdSpace D.E (D.LastPathIndex false D.m)).embFin γ * g) =
        (stdSpace D.E (D.LastPathIndex true D.m)).embFin (U.block (D.gridDiagEquiv D.m) (γ, 1)) *
          lastPathBlockPoint ϑ g := by
      simp [lastPathBlockPoint, ← map_mul, ← block_embFin]
    have h_false := (h_aut γ g).trans (stdSpace_weightRep_apply ..)
    have h_true := (h_aut' (U.block (D.gridDiagEquiv D.m) (γ, 1)) (lastPathBlockPoint ϑ g)).trans
      (stdSpace_weightRep_apply ..)
    dsimp only
    rw [h_point, h_false, h_true]
    exact (h_equiv D.E ℂ _ γ 1 _ _).trans (by simp)
  · -- The stabiliser contains the open intersection of that of the first lift with the
    -- preimage of that of the second under `h ↦ diag(h, 1)`.
    let incl : Gf D.E (D.LastPathIndex false D.m) →* Gf D.E (D.LastPathIndex true D.m) :=
      (U.block (D.gridDiagEquiv D.m)).comp (.inl _ _)
    have h_cont : Continuous incl := by
      change Continuous fun h : Gf D.E (D.LastPathIndex false D.m) ↦
        (G.blockEmb (s := 1) Sum.elim_one_one.symm ⟨⟨1, h⟩, 1⟩).2
      fun_prop
    refine Subgroup.isOpen_mono (H₁ := rightStabilizer (lastPathChain S false D.m (y false)).val ⊓
      comap incl (rightStabilizer (lastPathChain S true D.m (y true)).val)) ?_
      (.and h_open (h_open'.preimage h_cont))
    rintro a ⟨ha_false, ha_true⟩ g
    have h_true : (lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ (g * a)) =
        (lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ g) := by
      simpa [incl, lastPathBlockPoint, ← map_mul] using ha_true (lastPathBlockPoint ϑ g)
    simp [ha_false g, h_true]

/-- Let `Ψ` be a path datum (`IsPathDatum N`) for the edges of the last path `TwoGridPath.last D.m`.
It is a function of tuples `S` of matrices modulo `𝔪 = gridModulus ϑ` on those edges. Let the forms
`y false`, `y true` have the levels at the outer ends of the path. For each `S`, lift both forms
`m = D.m` times with the data given by `S` (`lastPathChain`). Pair (`D.lastPathPairing`) the values
of the lifts at a finite point `g` of `Y^m_m` and at the block point `lastPathBlockPoint ϑ g` of
`Ỹ^m_m`. The sum over `S` of `Ψ S` times this pairing does not change if `g` is replaced by `g * u`.
Here `u` is an integral point whose reduction modulo `𝔪` lies in the level
`nodeLevel ϑ (false, D.m, D.m)` at `Y^m_m`. -/
lemma IsPathDatum.sum_lastPathPairing_mul_level (hΨ : IsPathDatum N (TwoGridPath.last D.m).edges Ψ)
    {y : ∀ z : Bool, D.GridForm z 0 D.m} (hy : FixedByOuterLevels ϑ y)
    {u : stdLevel D.E (D.LastPathIndex false D.m)}
    (hu : (gridModulus ϑ).reductionGL u ∈ nodeLevel ϑ (false, D.m, D.m))
    (g : Gf D.E (D.LastPathIndex false D.m)) :
    ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S *
        D.lastPathPairing ((lastPathChain S false D.m (y false)).val (g * u.val))
          ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ (g * u.val))) =
      ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S *
        D.lastPathPairing ((lastPathChain S false D.m (y false)).val g)
          ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ g)) := by
  -- Act by `u` and `diag(u, 1)` at the node `(m, m)` of the two grids.
  obtain ⟨h_int, h_red⟩ :=
    map_block_eq_blockGL (gridModulus ϑ).reduction (D.gridDiagEquiv D.m) u 1
  have h_level : U.block (D.gridDiagEquiv D.m) (u.val, 1) ∈ lastPathLevel ϑ true D.m := by
    refine ⟨⟨_, h_int⟩, ?_, rfl⟩
    -- By `h_red` its residue is `diag(r, 1)`, where `r` is that of `u` and lies in the level.
    simp_all [Modulus.reductionGL, nodeLevel, m_eq_two_mul_varrho_add_two, Units.ext_iff,
      ← submatrix_map, fromBlocks_map]
  -- The family that is `u`, `diag(u, 1)` at `(m, m)` in the two grids and `1` elsewhere.
  let a : ∀ (z : Bool) (j : ℕ), lastPathLevel ϑ z j
    | false => Pi.mulSingle D.m ⟨u.val, u, hu, rfl⟩
    | true => Pi.mulSingle D.m ⟨U.block (D.gridDiagEquiv D.m) (u.val, 1), h_level⟩
  have ha : (a true D.m).val = U.block (D.gridDiagEquiv D.m) ((a false D.m).val, 1) := by simp [a]
  -- The values of the two chains at `g` and at `lastPathBlockPoint ϑ g` are linear images of the
  -- tensors of their data.
  obtain ⟨β, hβ⟩ :=
    exists_linearMap_chain_eq_apply_pure (lastPathKernel ϑ false) D.m
      (D.lastPathToAlgForm false (y false)) g
  obtain ⟨β', hβ'⟩ :=
    exists_linearMap_chain_eq_apply_pure (lastPathKernel ϑ true) D.m
      (D.lastPathToAlgForm true (y true))
      (lastPathBlockPoint ϑ g)
  convert hΨ.sum_lastPathPairing_omega_invariant a ha β β' <;>
    simp [a, ← hβ, ← hβ', chain_equivariant, hy _, lastPathBlockPoint, ← map_mul]

/-- The integrands of the sum `Ξ = lastPathPeriod Ψ y` are smooth and left invariant under the
rational points, so `Ξ` is the class integral over the finite points of `Y^m_m` of the sum against
`Ψ` of the pairings of the two chains of lifts. -/
lemma lastPathPeriod_eq_classIntegral (Ψ : EdgeTuple ϑ → ℂ) (y : ∀ z : Bool, D.GridForm z 0 D.m) :
    lastPathPeriod Ψ y = classIntegral stdRatPoints (lastPathLevel ϑ false D.m) fun g ↦
      ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S *
        D.lastPathPairing ((lastPathChain S false D.m (y false)).val g)
          ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ g)) :=
  (classIntegral_sum _ (fun S ↦ .mulLeft (Ψ S)) 1
    (fun S ↦ lastPathPairing_lastPathChain_mem_smoothInvariants S y) (by simp)).symm

/-- The levels `lastPathLevel ϑ z j`, `j ≤ m`, are small enough that the rational points fixing a
class are trivial. -/
lemma classAut_lastPathLevel_eq_bot (z : Bool) {j : ℕ} (hj : j ≤ D.m)
    (g : Gf D.E (D.LastPathIndex z j)) : classAut stdRatPoints (lastPathLevel ϑ z j) g = ⊥ :=
  D.classAut_eq_bot_of_le_chosenLevel ((lastPathLevel_le_principalLevel ϑ z j).trans
    (D.principalLevel_le_chosenLevel piM_dvd_gridLevelGen)) (card_lastPathIndex_le z hj) g

/-- Let `Ψ` be a path datum, whose values are sums of at most `N` roots of unity, and let `σ` be a
homomorphism from `ℂ` to a normed field. If `‖σ (M * a S)‖ ≤ R` for every tuple `S` in `W`, then the
sum over `W` of `Ψ S * a S` is a sum of `#W * N` numbers `b` with `‖σ (M * b)‖ ≤ R`. -/
lemma IsPathDatum.sum_mul_mem_nsmul {w : Finset (GridNode × GridNode)} (hΨ : IsPathDatum N w Ψ)
    {F : Type*} [NormedField F] (σ : ℂ →+* F) {M : ℂ} {R : ℝ} {W : Finset (EdgeTuple ϑ)}
    {a : EdgeTuple ϑ → ℂ} (ha : ∀ S ∈ W, ‖σ (M * a S)‖ ≤ R) :
    ∑ S ∈ W, Ψ S * a S ∈ #W • N • {b : ℂ | ‖σ (M * b)‖ ≤ R} := by
  rw [← sum_const]
  refine Set.finsetSum_mem_finsetSum _ _ _ fun S hS ↦ ?_
  have h_pair : ‖σ (M * a S)‖ ≤ R := ha S hS
  have h_zero : (0 : ℂ) ∈ {b : ℂ | ‖σ (M * b)‖ ≤ R} := by simpa using (norm_nonneg _).trans h_pair
  refine (hΨ.isSumOfRootsOfUnity S).mul_mem_nsmul h_zero fun c hc ↦ ?_
  have h_norm : ‖σ c‖ = 1 := (σ.isOfFinOrder hc).norm_eq_one
  rwa [Set.mem_ofPred_eq, mul_left_comm, map_mul, norm_mul, h_norm, one_mul]

/-- For a path datum `Ψ` and a linear map `β` on `false`-side tensor chains, the family of
`Ψ S`-weighted last-path pairings against `β (pure (lastPathEdgeDatum S false) D.m)` is jointly
invariant along the `true`-side chain of kernels `lastPathKernel ϑ true`. -/
private lemma IsPathDatum.isJointlyInvariant_lastPathPairing_true
    (hΨ : IsPathDatum N (TwoGridPath.last D.m).edges Ψ)
    (β : TensorChain (D.LastPathFiniteDatum false) D.m →ₗ[ℂ] D.LastPathVector false D.m) :
    IsJointlyInvariant (lastPathKernel ϑ true) D.m
      (tuplesOn ϑ (TwoGridPath.last D.m).edges)
      (fun S ↦ Ψ S • D.lastPathPairing (β (pure (lastPathEdgeDatum S false) D.m)))
      fun S ↦ lastPathEdgeDatum S true := by
  -- Use the family that is `a` in this grid and `1` in the other one.
  intro a ha β'
  have h_ends : (a D.m).val =
      U.block (D.gridDiagEquiv D.m) ((1 : lastPathLevel ϑ false D.m).val, 1) := by
    simp [ha, Prod.mk_one_one]
  simpa [Prod.mk_one_one] using hΨ.sum_lastPathPairing_omega_invariant (Bool.rec 1 a)
    h_ends β β'

/-- The chain of lifts in the grid of the `Ỹ` is a sum over classes. Let `Ψ` be a path datum and let
the form `y` on `Ỹ^m_0` have the level at the outer end of this grid. Let `IsReached j g v` be a
property of a vector `v` at a finite point `g` of the node `(true, j, m)` that holds at `j = 0` for
the values of `y` and is preserved by the kernels. Let `β` be a linear map, and let `B` contain the
sum against `Ψ` of the pairings of the vectors `β (pure (lastPathEdgeDatum S false) D.m)` with any
vectors `v S` that have this property at a point `p` of `Ỹ^m_m`. Then the sum against `Ψ` of their
pairings with the values at `p` of the lifts of `y` is a sum of elements of `B`, one for each tuple
of classes of the levels of this grid. -/
lemma IsPathDatum.sum_lastPathPairing_lastPathChain_true_mem_nsmul
    (hΨ : IsPathDatum N (TwoGridPath.last D.m).edges Ψ) {y : D.GridForm true 0 D.m}
    (hy : D.lastPathToAlgForm true y ∈ levelSpace
      (algFormRep (D.lastPathColumns true) (D.lastPathDetExp true 0)) (lastPathLevel ϑ true 0))
    (IsReached : ∀ j : ℕ, Gf D.E (D.LastPathIndex true j) → D.LastPathVector true j → Prop)
    (h_step : ∀ S : EdgeTuple ϑ, ∀ j < D.m, ∀ (g : Gf D.E (D.LastPathIndex true j))
      (h : Gf D.E (D.LastPathIndex true (j + 1))) (v : D.LastPathVector true j), IsReached j g v →
      IsReached (j + 1) h ((lastPathKernel ϑ true j).jetMap
        ((lastPathKernel ϑ true j).ω (g, h) (lastPathEdgeDatum S true j)) v))
    (h_start : ∀ g : Gf D.E (D.LastPathIndex true 0),
      IsReached 0 g ((D.lastPathToAlgForm true y).val g))
    (β : TensorChain (D.LastPathFiniteDatum false) D.m →ₗ[ℂ] D.LastPathVector false D.m)
    {p : Gf D.E (D.LastPathIndex true D.m)} {B : Set ℂ}
    (hB : ∀ v : EdgeTuple ϑ → D.LastPathVector true D.m,
      (∀ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, IsReached D.m p (v S)) →
      ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges,
        Ψ S * D.lastPathPairing (β (pure (lastPathEdgeDatum S false) D.m)) (v S) ∈ B) :
    ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S *
        D.lastPathPairing (β (pure (lastPathEdgeDatum S false) D.m))
          ((lastPathChain S true D.m y).val p) ∈
      (∏ j ∈ range D.m, Nat.card (StdClasses (lastPathLevel ϑ true j))) • B :=
  (hΨ.isJointlyInvariant_lastPathPairing_true β).sum_chain_mem_nsmul (lastPathKernel ϑ true)
    (fun _ hj ↦ classAut_lastPathLevel_eq_bot true hj.le) hy IsReached (fun S _ ↦ h_step S)
    h_start fun _ hv ↦ hB _ hv

/-- Both chains of lifts on the last path are sums over classes. Let `Ψ` be a path datum and let the
forms `y` have the levels at the outer ends. Let `IsReached z j g v` be a property of a vector `v`
at a finite point `g` of the node `(z, j, m)` that holds at `j = 0` for the values of the two forms
and is preserved by the kernels. Let `B` contain the sum against `Ψ` of the pairings of any two
families of vectors with this property at a point `g` of `Y^m_m` and at `lastPathBlockPoint ϑ g`.
Then the sum against `Ψ` of the pairings of the values at these points of the two chains of lifts
is a sum of elements of `B`, one for each tuple of classes of the levels `lastPathLevel ϑ z j`,
`j < m`, in the two grids. -/
lemma IsPathDatum.sum_lastPathPairing_lastPathChain_mem_nsmul
    (hΨ : IsPathDatum N (TwoGridPath.last D.m).edges Ψ)
    {y : ∀ z : Bool, D.GridForm z 0 D.m} (hy : FixedByOuterLevels ϑ y)
    (IsReached : ∀ (z : Bool) (j : ℕ), Gf D.E (D.LastPathIndex z j) → D.LastPathVector z j → Prop)
    (h_step : ∀ (S : EdgeTuple ϑ) (z : Bool), ∀ j < D.m, ∀ (g : Gf D.E (D.LastPathIndex z j))
      (h : Gf D.E (D.LastPathIndex z (j + 1))) (v : D.LastPathVector z j), IsReached z j g v →
      IsReached z (j + 1) h ((lastPathKernel ϑ z j).jetMap
        ((lastPathKernel ϑ z j).ω (g, h) (lastPathEdgeDatum S z j)) v))
    (h_start : ∀ (z : Bool) (g : Gf D.E (D.LastPathIndex z 0)),
      IsReached z 0 g ((D.lastPathToAlgForm z (y z)).val g))
    (g : Gf D.E (D.LastPathIndex false D.m)) {B : Set ℂ}
    (hB : ∀ {v' : EdgeTuple ϑ → D.LastPathVector false D.m}
      {v : EdgeTuple ϑ → D.LastPathVector true D.m},
      (∀ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, IsReached false D.m g (v' S)) →
      (∀ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges,
        IsReached true D.m (lastPathBlockPoint ϑ g) (v S)) →
      ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S * D.lastPathPairing (v' S) (v S) ∈ B) :
    ∑ S ∈ tuplesOn ϑ (TwoGridPath.last D.m).edges, Ψ S *
        D.lastPathPairing ((lastPathChain S false D.m (y false)).val g)
          ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ g)) ∈
      (∏ j ∈ range D.m, Nat.card (StdClasses (lastPathLevel ϑ false j))) •
        (∏ j ∈ range D.m, Nat.card (StdClasses (lastPathLevel ϑ true j))) • B := by
  obtain ⟨β', hβ'⟩ :
      ∃ β' : TensorChain (D.LastPathFiniteDatum true) D.m →ₗ[ℂ] D.LastPathVector true D.m,
        ∀ S : EdgeTuple ϑ, (lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ g) =
          β' (pure (lastPathEdgeDatum S true) D.m) :=
    (exists_linearMap_chain_eq_apply_pure (lastPathKernel ϑ true) D.m
      (D.lastPathToAlgForm true (y true)) (lastPathBlockPoint ϑ g)).imp
      fun _ h_value S ↦ h_value (lastPathEdgeDatum S true)
  have h_inv : IsJointlyInvariant (lastPathKernel ϑ false) D.m
      (tuplesOn ϑ (TwoGridPath.last D.m).edges)
      (fun S ↦ Ψ S • D.lastPathPairing.flip
        ((lastPathChain S true D.m (y true)).val (lastPathBlockPoint ϑ g)))
      fun S ↦ lastPathEdgeDatum S false := by
    -- Use the family that is `a` in this grid and `1` in the other one.
    intro a ha β
    have h_ends : (1 : lastPathLevel ϑ true D.m).val =
        U.block (D.gridDiagEquiv D.m) ((a D.m).val, 1) := by
      simp [ha, Prod.mk_one_one]
    simpa [hβ', Prod.mk_one_one] using hΨ.sum_lastPathPairing_omega_invariant (Bool.rec a 1)
      h_ends β β'
  -- The chain in the grid of the `Ỹ` is a sum over classes, for each linear image of the data of
  -- the chain in the grid of the `Y`.
  exact h_inv.sum_chain_mem_nsmul (lastPathKernel ϑ false)
    (fun j hj ↦ classAut_lastPathLevel_eq_bot false hj.le) (hy false) (IsReached false)
    (fun S _ ↦ h_step S false) (h_start false) fun β hβ ↦
      hΨ.sum_lastPathPairing_lastPathChain_true_mem_nsmul (hy true) (IsReached true)
        (fun S ↦ h_step S true) (h_start true) β fun _ hv ↦ hB hβ hv

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
/-- Let `Ψ` be a path datum whose values are sums of at most `N` roots of unity, and let the forms
`y` have the levels at the outer ends. Let `σ` be a homomorphism from `ℂ` to a normed field. Let
`IsReached z j g v` be a property of a vector `v` at a finite point `g` of the node `(z, j, m)`,
such as membership in a set that contains all vectors reached by the lifts: it holds at `j = 0` for
the values of the two forms and is preserved by the kernels. Suppose that `‖σ (M * a)‖ ≤ R`, for a
fixed number `M`, for each pairing `a` of vectors with this property at corresponding points `g` and
`lastPathBlockPoint g` of `Y^m_m` and `Ỹ^m_m`.

Then the sum `Ξ = lastPathPeriod Ψ y` over the last path is a sum of numbers with this bound. The
number of summands is `L` times the product of the numbers of classes (`StdClasses`) of the
`2 * m + 1` levels that occur, for some `L ≤ N * edgeMatrixCountBound ^ (2 * m)`. -/
theorem exists_lastPathPeriod_mem_smul_norm_le {ϑ : D.MFoldTwist} {N : ℕ} {Ψ : EdgeTuple ϑ → ℂ}
    (hΨ : IsPathDatum N (TwoGridPath.last D.m).edges Ψ)
    {y : ∀ z : Bool, D.GridForm z 0 D.m} (hy : FixedByOuterLevels ϑ y)
    (IsReached : ∀ (z : Bool) (j : ℕ), Gf D.E (D.LastPathIndex z j) → D.LastPathVector z j → Prop)
    {F : Type*} {M : ℂ} {R : ℝ} [NormedField F] (σ : ℂ →+* F)
    (h_step : ∀ (S : EdgeTuple ϑ) (z : Bool), ∀ j < D.m, ∀ (g : Gf D.E (D.LastPathIndex z j))
      (h : Gf D.E (D.LastPathIndex z (j + 1))) (v : D.LastPathVector z j), IsReached z j g v →
      IsReached z (j + 1) h ((lastPathKernel ϑ z j).jetMap
        ((lastPathKernel ϑ z j).ω (g, h) (lastPathEdgeDatum S z j)) v))
    (h_start : ∀ (z : Bool) (g : Gf D.E (D.LastPathIndex z 0)),
      IsReached z 0 g ((D.lastPathToAlgForm z (y z)).val g))
    (h_bound : ∀ {g : Gf D.E (D.LastPathIndex false D.m)} {v' : D.LastPathVector false D.m}
      {v : D.LastPathVector true D.m}, IsReached false D.m g v' →
      IsReached true D.m (lastPathBlockPoint ϑ g) v →
      ‖σ (M * D.lastPathPairing v' v)‖ ≤ R) :
    ∃ L ≤ N * edgeMatrixCountBound ϑ ^ (2 * D.m), lastPathPeriod Ψ y ∈
      (L * ∏ z : Bool, ∏ j ∈ range (D.m + (!z).toNat),
        Nat.card (StdClasses (lastPathLevel ϑ z j))) • {a : ℂ | ‖σ (M * a)‖ ≤ R} := by
  -- The sum against `Ψ` is invariant under the levels, so the last integral and both chains of
  -- lifts are plain sums over classes. Each term is a sum over the tuples `S` of pairings of
  -- reached vectors, with coefficients `Ψ S`.
  let W : Finset (EdgeTuple ϑ) := tuplesOn ϑ (TwoGridPath.last D.m).edges
  let classes (z : Bool) : ℕ := ∏ j ∈ range D.m, Nat.card (StdClasses (lastPathLevel ϑ z j))
  have h_count : ∏ z : Bool, ∏ j ∈ range (D.m + (!z).toNat),
      Nat.card (StdClasses (lastPathLevel ϑ z j)) =
        classes true * classes false * Nat.card (StdClasses (lastPathLevel ϑ false D.m)) := by
    simp [classes, prod_range_succ, mul_assoc]
  refine ⟨N * #W, Nat.mul_le_mul_left N (card_tuplesOn_edges_le _), ?_⟩
  rw [lastPathPeriod_eq_classIntegral, h_count, mul_nsmul, mul_nsmul, mul_nsmul, mul_nsmul]
  -- As `Ψ S` is a sum of at most `N` roots of unity, each tuple gives `N` numbers with the bound.
  refine classIntegral_mem_nsmul (classAut_lastPathLevel_eq_bot false le_rfl) ?_ fun g ↦
    hΨ.sum_lastPathPairing_lastPathChain_mem_nsmul hy IsReached h_step h_start g
      fun hv' hv ↦ hΨ.sum_mul_mem_nsmul σ fun S hS ↦ h_bound (hv' S hS) (hv S hS)
  -- The integrand is right invariant under the level of `Y^m_m`.
  rintro _ ⟨u, hu, rfl⟩ g
  exact hΨ.sum_lastPathPairing_mul_level hy hu g

end LastPathPairingTerms

/-!
## The last path: the periods

On the last path the lifts are multiples of algebraic lifts, and the period over `U(Y^m_m)` is a
multiple of the branching pairing.
-/

section LastPathPeriods

open Space Fintype Modulus

variable {P : Parameters} (D : Data P)

/-- Along a single edge `(z, j, m) → (z, j + 1, m)` of the last path, the theta lift along the
edge agrees with the algebraic lift by `lastPathEdgeDatum` up to a uniform constant
`β / levelIndex ϑ z j D.m`: the edge is a theta lift between standard definite spaces, so
`exists_lift_ofAlgForm_eq_smul` applies, and the vacuum factor of `lastPathEdgeDatum` is
absorbed into `β`. -/
private lemma exists_liftMove_eq_ofAlgForm_smul_lastPathKernel (D : Data P) (z : Bool) {j : ℕ}
    (hj : j + 1 ≤ D.m) :
    ∃ β : ℂ, ∀ (ϑ : D.MFoldTwist) (S : EdgeTuple ϑ) (y : D.GridForm z j D.m)
      (φ : D.LastPathForm z j),
      y.val = ofAlgForm (-D.gridParam z 0 j D.m) (D.gridSigns z 0 j D.m) φ →
        (liftMove (S (rowEdge z j D.m)) y).val = (β / levelIndex ϑ z j D.m) •
          ofAlgForm (-D.gridParam z 0 (j + 1) D.m) (D.gridSigns z 0 (j + 1) D.m)
            ((lastPathKernel ϑ z j).lift (lastPathEdgeDatum S z j) φ) := by
  have hj_le : j ≤ D.m := Nat.le_of_succ_le hj
  obtain ⟨β, hβ⟩ := exists_lift_ofAlgForm_eq_smul
    (D.isHCParam_lastPathColumns z hj_le) (D.isHCParam_lastPathColumns z hj)
    (D.isLiftWeight_lastPathColumns z j) (c := 1 * P.jetScale D.towerExp) (by simp)
  -- `s` is the factor of the vacuum in `lastPathEdgeDatum`.
  let s : ℂ :=
    P.vacuumScale D.towerExp ^ card (D.LastPathIndex z (j + 1) × D.LastPathIndex z j)
  refine ⟨β / s, fun ϑ S y φ hy ↦ ?_⟩
  -- `f` is the datum of the last edge without the factor `s`.
  let f : D.LastPathFiniteDatum z j :=
    vacuumDatum (stdSpace D.E (D.LastPathIndex z j)) (stdSpace D.E (D.LastPathIndex z (j + 1)))
      (gridModulus ϑ) (Pi.single (S (rowEdge z j D.m)) 1)
  -- The last edge is a theta lift between standard definite spaces. So it is `β` over the index
  -- of the level, times the algebraic lift.
  have h_edge : (liftMove (S (rowEdge z j D.m)) y).val =
      (β / stdLevelIndex (lastPathLevel ϑ z j)) •
        ofAlgForm (-D.gridParam z 0 (j + 1) D.m) (D.gridSigns z 0 (j + 1) D.m)
          ((lastPathKernel ϑ z j).lift f φ) := by
    refine ((isEdgeFamily_grid_succ_left id hj le_rfl).isArrow_modDatum.1.coe_formLift y).trans ?_
    rw [hy, gridHarmonic, D.gridWeight_eq_lastPathDetExp z j]
    -- Replace both spaces by `stdSpace`, where `hβ` applies.
    refine isStd_gridSpace_last.std_induction ?_
    refine isStd_gridSpace_last.std_induction ?_
    exact hβ (gridChar_hasWeight_lastPathDetExp ϑ z j)
      (gridChar_hasWeight ϑ z j (D.LastPathIndex z (j + 1))) (lastPathLevel ϑ z j) f φ
  have h_datum : (lastPathKernel ϑ z j).lift (lastPathEdgeDatum S z j) φ =
      s • (lastPathKernel ϑ z j).lift f φ := by
    change (lastPathKernel ϑ z j).lift (s • f) φ = s • (lastPathKernel ϑ z j).lift f φ
    rw [map_smul, LinearMap.smul_apply]
  have h_lower : (stdLevelIndex (lastPathLevel ϑ z j) : ℂ) = levelIndex ϑ z j D.m :=
    congrArg Nat.cast stdLevelIndex_levelOfSubgroup
  have hs : s ≠ 0 := by simp [s]
  rw [h_edge, h_datum, map_smul, smul_smul, h_lower, div_right_comm, div_mul_cancel₀ _ hs]

/-- Let `D` be admissible data with `m = D.m` lifts, let `z` be a half of the last path, through
the nodes `(z, i, m)`, and let `j ≤ m`. Here `GridPath.row m j` is the path along the first `j`
edges of this half, from the node `(z, 0, m)` to `(z, j, m)`, and its map `formMap` is the composite
of the theta lifts along these edges, for the data given by a tuple `S` of matrices on the
edges. There is a constant `c` such that, for every twist `ϑ`, tuple `S` and form `F` at
`(z, 0, m)`, the function of the lifted form is that given by `ofAlgForm` from `c` times the ratio
of the indices of the levels at the two ends (`levelIndex`) times the algebraic chain of lifts
`lastPathChain S z j F`. -/
theorem exists_gridPathMap_eq_ofAlgForm_smul_lastPathChain (D : Data P) (z : Bool) {j : ℕ}
    (hj : j ≤ D.m) :
    ∃ c : ℂ, ∀ (ϑ : D.MFoldTwist) (S : EdgeTuple ϑ) (F : D.GridForm z 0 D.m),
      ((GridPath.row D.m j).formMap S z F).val =
        ofAlgForm (-D.gridParam z 0 j D.m) (D.gridSigns z 0 j D.m)
          ((c * levelIndex ϑ z j D.m / levelIndex ϑ z 0 D.m) • lastPathChain S z j F) := by
  -- Each edge multiplies the lift by a constant over the index of the level at its lower end, and
  -- the index at its upper end does not depend on `ϑ`.
  induction j with
  | zero =>
    -- No lift is made, and `F` is recovered from its algebraic form by `ofAlgForm`.
    refine ⟨1, fun ϑ S F ↦ ?_⟩
    suffices h_form :
        F.val = ofAlgForm (-D.gridParam z 0 0 D.m) (D.gridSigns z 0 0 D.m)
          (lastPathChain S z 0 F) by
      simpa [GridPath.formMap, Subgroup.index_ne_zero_of_finite] using h_form
    -- By definition `lastPathChain S z 0 F` is the algebraic form of `F`.
    exact (ofAlgForm_toAlgForm (D.isHCParam_lastPathColumns z hj) F).symm
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨β, hβ⟩ := D.exists_liftMove_eq_ofAlgForm_smul_lastPathKernel z hj
    refine ⟨β * c / D.levelIndex 1 z (j + 1) D.m, fun ϑ S F ↦ ?_⟩
    -- Compare the constants.
    have h_upper : levelIndex ϑ z (j + 1) D.m = D.levelIndex 1 z (j + 1) D.m := by
      rw [levelIndex_eq_card_GL_untwisted (.inr j.succ_ne_zero),
        levelIndex_eq_card_GL_untwisted (.inr j.succ_ne_zero)]
    have h_const : β / levelIndex ϑ z j D.m * (c * levelIndex ϑ z j D.m / levelIndex ϑ z 0 D.m) =
        β * c / D.levelIndex 1 z (j + 1) D.m * levelIndex ϑ z (j + 1) D.m /
          levelIndex ϑ z 0 D.m := by
      have h_index (ϑ' : D.MFoldTwist) (i : ℕ) : levelIndex ϑ' z i D.m ≠ 0 :=
        Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite
      rw [h_upper]
      field_simp [h_index]
    calc ((GridPath.row D.m (j + 1)).formMap S z F).val
        = (liftMove (S (rowEdge z j D.m)) ((GridPath.row D.m j).formMap S z F)).val := by
            rw [GridPath.row_succ, GridPath.formMap]; rfl
      _ = (β / levelIndex ϑ z j D.m) •
            ofAlgForm (-D.gridParam z 0 (j + 1) D.m) (D.gridSigns z 0 (j + 1) D.m)
              ((lastPathKernel ϑ z j).lift (lastPathEdgeDatum S z j)
                ((c * levelIndex ϑ z j D.m / levelIndex ϑ z 0 D.m) • lastPathChain S z j F)) :=
          hβ ϑ S _ _ (hc ϑ S F)
      _ = _ := by
          rw [map_smul, map_smul, smul_smul, h_const, ← map_smul]
          rfl

/-- Let `Ψ` be a family of functions on edge tuples, one for each twist. At each real point `g`
there is a number `β` such that, for every twist `ϑ`, conjugate form `y` on `Y_m` and form `φ` on
`Ỹ^m_0`, the period of `Ψ` on the last path at `g` is `β` times the sum `lastPathPeriod (Ψ ϑ)` at
`(y, φ)` divided by `triangleGLCard false ϑ m`. This last number is the order of the general linear
group of the rank of `Y_m` modulo `𝔪₀ = ϖ Q`, with `ϖ = D.piM` and `Q` the product of the places of
`ϑ`. -/
theorem isProportional_lastPathPeriod (Ψ : ∀ ϑ : D.MFoldTwist, EdgeTuple ϑ → ℂ) :
    IsProportional (.last D.m) Ψ fun ((ϑ, y, φ) : D.PeriodTriple) ↦
      lastPathPeriod (Ψ ϑ) (fun z : Bool ↦ z.rec y φ) / triangleGLCard false ϑ D.m := by
  intro g
  -- Choose the constant relating the full row of lifts to the algebraic chain on each side.
  choose c hc using fun z ↦ D.exists_gridPathMap_eq_ofAlgForm_smul_lastPathChain z le_rfl
  obtain ⟨β, hβ⟩ := D.exists_integral_eq_lastPathPairing g
  obtain ⟨κ, hκ⟩ := D.exists_triangleGLCard_eq_mul_levelIndex D.m
  let γ : ℂ := β * (∏ z : Bool, c z) * D.levelIndex 1 true D.m D.m / D.levelIndex 1 true 0 D.m
  refine ⟨γ * κ, fun ⟨ϑ, y, φ⟩ ↦ ?_⟩
  -- Compare the two sides for each tuple `S`; `I S` is its term of `Ξ` without the factor `Ψ S`.
  let I (S : EdgeTuple ϑ) : ℂ := classIntegral stdRatPoints (lastPathLevel ϑ false D.m) fun h ↦
    D.lastPathPairing ((lastPathChain S false D.m y).val h)
      ((lastPathChain S true D.m φ).val (lastPathBlockPoint ϑ h))
  have h_term (S : EdgeTuple ϑ) :
      diagonalPeriodForm ϑ le_rfl g ((GridPath.row D.m D.m).formMap S false y)
          ((GridPath.row D.m D.m).formMap S true φ) = γ / levelIndex ϑ false 0 D.m * I S := by
    suffices h_integral : ∫ x : New.G D.E (D.gridSigns false 0 D.m D.m),
        ((GridPath.row D.m D.m).formMap S false y).val x *
          ((GridPath.row D.m D.m).formMap S true φ).val
            (G.reindex (D.gridDiagEquiv D.m) (D.sumElim_gridSigns_comp_gridDiagEquiv_symm le_rfl)
              (.sum (x, 1, (gridModulus ϑ).flipScalar ^ D.m)) *
              ((g, 1) : New.G D.E (D.gridSigns true 0 D.m D.m)))
          ∂(D.gridSpace 0 false D.m D.m).quotMeasure = γ / levelIndex ϑ false 0 D.m * I S by
      simpa [periodPairing] using h_integral
    -- `erw`, as the grid spaces at `(m, m)` agree with those of `hc` and `hβ` by definition.
    rw [hc, hc, hβ _ _ _ _ (lastPathLevel ϑ false D.m)]
    -- The index at `Y^m_m` cancels, and those in the grid of the `Ỹ` do not depend on the twist.
    simp [I, γ, lastPathLevel, stdLevelIndex_levelOfSubgroup, levelIndex_eq_card_GL_untwisted,
      lastPathBlockPoint]
    field_simp [Subgroup.index_ne_zero_of_finite]
  -- The index of the level on `Y_m` and `triangleGLCard` differ by the constant `κ`.
  have h_index : γ / levelIndex ϑ false 0 D.m = γ * κ / triangleGLCard false ϑ D.m := by
    have h_order_ne : (triangleGLCard false ϑ D.m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
    have hκ_ne : κ ≠ 0 := left_ne_zero_of_mul (by rwa [← hκ ϑ])
    rw [hκ ϑ, mul_comm γ κ, mul_div_mul_left _ _ hκ_ne]
  change gridPeriod (.last D.m) Ψ g (ϑ, y, φ) =
    γ * κ * (lastPathPeriod (Ψ ϑ) (fun z : Bool ↦ z.rec y φ) / triangleGLCard false ϑ D.m)
  rw [mul_div_assoc', ← div_mul_eq_mul_div, ← h_index, gridPeriod, lastPathPeriod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [mul_left_comm, ← h_term S]
  -- The period along `TwoGridPath.last` is `diagonalPeriodForm` at `(m, m)` by definition.
  rfl

end LastPathPeriods

end New.Data

end
