module

import Mathlib.Analysis.Complex.ExponentialBounds
import Std.Tactic.BVDecide.Normalize.Bool
public import New.Reduction.Lattices.Colength
public import New.UpperBound.ElementaryDivisors.Depth
import TauCeti.LinearAlgebra.Matrix.Kronecker.BlockDiagonal
public import New.UpperBound.ElementaryDivisors.Edges
import Lib.General.LinearAlgebra.HermiteForm

/-!
# Near inverses, edge coordinates and size assumptions for the elementary divisor theorem

This file provides the linear-algebraic and coordinate setup for
`New.FrobeniusCycle.elementary_divisors` (proved in
`New.UpperBound.ElementaryDivisors.ElementaryDivisorTheorem`):

* Linear algebra over a valuation domain: applying Nakayama's lemma and
  `New.exists_elementary_divisors_mod_summand` to show that the span of `Add M_all` and few further
  generators contains `p ^ (2 N c₀) 𝒩` (`New.exists_finset_card_le_smul_top_le_sup_span`).
* Coordinates for edges: the map `New.pairingMap` (`Add : M_edge → 𝒩`), its near inverse
  `New.nearInverse` (`Inv`), and the coordinate package `New.EdgeCoordinates` for the edges of a
  Hecke operator.
* Standing size assumptions: `New.FrobeniusCycle.IsLargeDegree`, the congruence precision
  `New.FrobeniusCycle.congruencePrecision`, and the numerical inequalities that follow from them.

Notions from other files:
* `New.FrobeniusCycle N W O`: a prime `p` with a square root `w` in `O`, a power `P` of `p` such
  that the residue field of `W` has `q = P ^ N` elements, and `N` maps `W → O` (the letters), each
  the `P`-th power of the one before modulo `p`.
* `New.FrobeniusCycle.divisorConstant`: the bound `c_div` for the mean depth of the forms that are
  deep for all edges.
-/

@[expose] public section

noncomputable section

namespace New

open Matrix IsLocalRing Function Module Finset Kronecker Pointwise Submodule

/-! ### Linear algebra of a near inverse -/

section LinearAlgebra

variable {O X I E : Type*} [CommRing O]

variable (X) in
/-- The functions on `X × I` whose values `i ↦ φ (x, i)` lie in `C` for every `x`. -/
def valuedIn (C : Submodule O (I → O)) : Submodule O (X × I → O) :=
  ⨅ x : X, C.comap (LinearMap.funLeft O O (Prod.mk x))

/-- A function `φ : X × I → O` lies in `valuedIn X C` if and only if `i ↦ φ (x, i)` lies in `C`
for every `x : X`. -/
lemma mem_valuedIn {C : Submodule O (I → O)} {φ : X × I → O} :
    φ ∈ valuedIn X C ↔ ∀ x : X, (fun i : I ↦ φ (x, i)) ∈ C := mem_iInf _

variable [IsDomain O] [ValuationRing O] [Fintype E] [DecidableEq E]

/-- Let `Q` have the left inverse `R`, and let `R` kill the columns `j ∈ J` of an invertible matrix
`U`. If the columns of `Q` and these columns of `U` have all their values in `S` modulo the maximal
ideal, then `#E + #J ≤ #X * dim S`, because they are independent modulo the maximal ideal. -/
lemma card_add_card_le_mul_finrank [Fintype X] [Fintype I] [DecidableEq X] [DecidableEq I]
    {Q : Matrix (X × I) E O} {R : Matrix E (X × I) O} {U : GL (X × I) O} {J : Finset (X × I)}
    {S : Submodule (ResidueField O) (I → ResidueField O)} (hR : R * Q = 1)
    (h_ker : ∀ j ∈ J, R *ᵥ U.val.col j = 0)
    (hQ : ∀ (j : E) (x : X), (fun i : I ↦ residue O (Q (x, i) j)) ∈ S)
    (hU : ∀ j ∈ J, ∀ x : X, (fun i : I ↦ residue O (U.val (x, i) j)) ∈ S) :
    Fintype.card E + #J ≤ Fintype.card X * finrank (ResidueField O) S := by
  -- The rows of `R` and of `U⁻¹ - U⁻¹ * Q * R` are dual to these columns.
  have h_blocks : R.fromRows (U⁻¹.val - U⁻¹.val * Q * R) * Q.fromCols U.val =
      fromBlocks 1 (R * U.val) 0 (1 - U⁻¹.val * Q * (R * U.val)) := by
    simp [Matrix.sub_mul, Matrix.mul_assoc, hR]
  have hRU (i : E) {j : X × I} (hj : j ∈ J) : (R * U.val) i j = 0 := congrFun (h_ker j hj) i
  rw [← card_univ, ← card_disjSum]
  refine card_le_mul_finrank_of_dual_rows (Q.fromCols U.val)
    (R.fromRows (U⁻¹.val - U⁻¹.val * Q * R)) ?_ ?_
  · rw [h_blocks]
    rintro (j | j) hj (i | i)
    · simp [Matrix.one_apply]
    · simp
    · simp [hRU i (inr_mem_disjSum.1 hj)]
    · simp [Matrix.one_apply, Matrix.mul_apply (N := R * U.val), hRU _ (inr_mem_disjSum.1 hj)]
  · rintro (j | j) hj
    exacts [hQ j, hU j (inr_mem_disjSum.1 hj)]

omit [DecidableEq E] in
/-- If `u` is a multiple of `a * w` with `w` in the maximal ideal and `a • O ^ E` lies in
`G + u • O ^ E`, then `a • O ^ E` lies in `G`, by Nakayama's lemma. -/
lemma smul_top_le_of_le_sup_smul_top {a u w : O} {G : Submodule O (E → O)}
    (hw : w ∈ maximalIdeal O) (hu : a * w ∣ u)
    (h_le : a • (⊤ : Submodule O (E → O)) ≤ G ⊔ u • ⊤) :
    a • (⊤ : Submodule O (E → O)) ≤ G := by
  have h_small : u • ⊤ ≤ maximalIdeal O • a • (⊤ : Submodule O (E → O)) := by
    obtain ⟨v, rfl : u = a * w * v⟩ := hu
    rintro _ ⟨η, -, rfl⟩
    have h_assoc : (a * w * v) • η = w • a • v • η := by rw [mul_comm a w, mul_smul, mul_smul]
    exact Set.mem_of_eq_of_mem h_assoc (smul_mem_smul hw (smul_mem_pointwise_smul _ a ⊤ mem_top))
  exact le_of_le_smul_of_le_jacobson (Module.Finite.fg_top.map _)
    (IsLocalRing.ringJacobson_eq_maximalIdeal _).ge (h_le.trans (sup_le_sup_left h_small G))

omit [IsDomain O] [ValuationRing O] in
/-- Let `B` be a near inverse of `A`: `A * B ≡ a` modulo `u`. If `A` maps the image of `B` into
`G + u • O ^ E`, then `a • O ^ E` lies in `G + u • O ^ E`. -/
lemma smul_top_le_sup_smul_top_of_map_le [Fintype X] [Fintype I] {B : Matrix (X × I) E O}
    {A : Matrix E (X × I) O} {a u : O} {G : Submodule O (E → O)}
    (h_near : ∀ i j : E, u ∣ (A * B - a • (1 : Matrix E E O)) i j)
    (h_map : Submodule.map A.mulVecLin B.mulVecLin.range ≤ G ⊔ u • ⊤) :
    a • (⊤ : Submodule O (E → O)) ≤ G ⊔ u • ⊤ := by
  rintro _ ⟨η, -, rfl⟩
  choose Y hY using h_near
  have h_matrix : u • of Y = A * B - a • (1 : Matrix E E O) :=
    Matrix.ext fun i j ↦ (hY i j).symm
  have h_eq : a • η = A *ᵥ B *ᵥ η - u • of Y *ᵥ η := by
    rw [mulVec_mulVec, ← smul_mulVec, ← sub_mulVec, h_matrix, sub_sub_cancel, smul_mulVec,
      one_mulVec]
  change a • η ∈ G ⊔ u • ⊤
  rw [h_eq]
  have h_image : A *ᵥ B *ᵥ η ∈ G ⊔ u • ⊤ :=
    h_map (mem_map_of_mem (LinearMap.mem_range_self _ η))
  exact sub_mem h_image (mem_sup_right (smul_mem_pointwise_smul _ u ⊤ mem_top))

/-- If `u` is a multiple of `a * w` with `w` in the maximal ideal, `B` is a near inverse of `A`
modulo `u`, and the image of `B` is contained in the span of the image of `Q` and the scaled
columns `t j • U.val.col j` with `u ∣ t j` outside `J`, then `a • O ^ E` lies in the
span of the image of `A * Q` and the columns `A *ᵥ U.val.col j` for `j ∈ J`. -/
private lemma smul_top_le_range_mul_sup_span_image [Fintype X] [Fintype I]
    [DecidableEq X] [DecidableEq I]
    {Q B : Matrix (X × I) E O} {A : Matrix E (X × I) O} {U : GL (X × I) O} {t : X × I → O}
    {a u w : O} (hw : w ∈ maximalIdeal O) (hu : a * w ∣ u)
    (h_near : ∀ i j : E, u ∣ (A * B - a • (1 : Matrix E E O)) i j)
    (h_span : B.mulVecLin.range ≤
      Q.mulVecLin.range ⊔ span O (Set.range fun j : X × I ↦ t j • U.val.col j))
    (J : Set (X × I)) (h_dvd : ∀ j : X × I, j ∉ J → u ∣ t j) :
    a • (⊤ : Submodule O (E → O)) ≤
      (A * Q).mulVecLin.range ⊔ span O ((fun j ↦ A *ᵥ U.val.col j) '' J) := by
  set G : Submodule O (E → O) :=
    (A * Q).mulVecLin.range ⊔ span O ((fun j ↦ A *ᵥ U.val.col j) '' J)
  -- Apply `A` to the module spanned by the images of `Q` and `B`.
  have h_map : Submodule.map A.mulVecLin (Q.mulVecLin.range ⊔ B.mulVecLin.range) ≤
      G ⊔ u • ⊤ := by
    refine (Submodule.map_mono (sup_le le_sup_left h_span)).trans ?_
    rw [Submodule.map_sup, ← LinearMap.range_comp, ← mulVecLin_mul, map_span, sup_le_iff,
      span_le]
    refine ⟨le_sup_of_le_left le_sup_left, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, map_smul, mulVecLin_apply]
    by_cases hj : j ∈ J
    · exact mem_sup_left (smul_mem _ _ (mem_sup_right (subset_span ⟨j, hj, rfl⟩)))
    · obtain ⟨v, hv : t j = u * v⟩ := h_dvd j hj
      rw [hv, mul_smul]
      exact mem_sup_right (smul_mem_pointwise_smul _ u ⊤ mem_top)
  have h_mod : a • (⊤ : Submodule O (E → O)) ≤ G ⊔ u • ⊤ :=
    smul_top_le_sup_smul_top_of_map_le h_near ((Submodule.map_mono le_sup_right).trans h_map)
  exact smul_top_le_of_le_sup_smul_top hw hu h_mod

/-- Let `O` be a valuation domain. Let the matrix `Q` have the left inverse `R`, so that its columns
are a basis of a direct summand of `O ^ (X × I)`, and let `B` be a near inverse of `A`: `A * B ≡ a`
modulo `u`, where `u` is a multiple of `a` times a non-unit `w`. Let every vector `φ` in the images
of `Q` and `B` have all its values `φ (x, ·)` in `C`, and let `h` reduce into `S` modulo the maximal
ideal whenever `u • h ∈ C`. Then `a • O ^ E` lies in the span of the image of `A * Q` and of at most
`#X * dim S - #E` further vectors. -/
lemma exists_finset_card_le_smul_top_le_sup_span [Fintype X] [Fintype I]
    {Q B : Matrix (X × I) E O} {R A : Matrix E (X × I) O}
    {a u w : O} {C : Submodule O (I → O)} {S : Submodule (ResidueField O) (I → ResidueField O)}
    (hR : R * Q = 1) (hw : w ∈ maximalIdeal O) (hu : a * w ∣ u)
    (h_near : ∀ i j : E, u ∣ (A * B - a • (1 : Matrix E E O)) i j)
    (hQ : Q.mulVecLin.range ≤ valuedIn X C) (hB : B.mulVecLin.range ≤ valuedIn X C)
    (hS : ∀ h : I → O, u • h ∈ C → (fun i : I ↦ residue O (h i)) ∈ S) :
    ∃ s : Finset (E → O),
      Fintype.card E + #s ≤ Fintype.card X * finrank (ResidueField O) S ∧
      a • (⊤ : Submodule O (E → O)) ≤ (A * Q).mulVecLin.range ⊔ span O (s : Set (E → O)) := by
  classical
  obtain ⟨U, t, h_ker : ∀ j : X × I, t j ≠ 0 → R *ᵥ U.val.col j = 0,
      h_span : Q.mulVecLin.range ⊔ B.mulVecLin.range =
        Q.mulVecLin.range ⊔ span O (Set.range fun j : X × I ↦ t j • U.val.col j)⟩ :=
    exists_elementary_divisors_mod_summand hR B
  -- The exceptional indices are those with `0 ≠ t j ∣ u`; at the others `u ∣ t j`.
  let J : Finset (X × I) := {j | t j ∣ u ∧ t j ≠ 0}
  have hJ {j : X × I} : j ∈ J ↔ t j ∣ u ∧ t j ≠ 0 := mem_filter_univ _
  have h_dvd (j : X × I) (hj : j ∉ J) : u ∣ t j := by
    grind [ValuationRing.dvd_total u (t j), dvd_zero]
  refine ⟨J.image fun j ↦ A *ᵥ U.val.col j, ?_, by
    simpa only [Finset.coe_image] using
      smul_top_le_range_mul_sup_span_image hw hu h_near
        (le_sup_right.trans h_span.le) (J : Set (X × I)) h_dvd⟩
  -- The columns of `Q` and the exceptional columns of `U` reduce into `S`.
  have h_reduce {φ : X × I → O} (hφ : u • φ ∈ valuedIn X C) (x : X) :
      (fun i : I ↦ residue O (φ (x, i))) ∈ S :=
    hS _ (mem_valuedIn.1 hφ x)
  have hQ_col (j : E) : u • Q.col j ∈ valuedIn X C :=
    smul_mem _ u (hQ ⟨Pi.single j 1, by simp⟩)
  have hU_col (j : X × I) (hj : j ∈ J) : u • U.val.col j ∈ valuedIn X C := by
    obtain ⟨⟨v, hv : u = t j * v⟩, -⟩ := hJ.1 hj
    have h_mem : t j • U.val.col j ∈ valuedIn X C :=
      (h_span.ge.trans (sup_le hQ hB)) (mem_sup_right (subset_span ⟨j, rfl⟩))
    rw [hv, mul_comm, mul_smul]
    exact smul_mem _ v h_mem
  have h_count : Fintype.card E + #J ≤ Fintype.card X * finrank (ResidueField O) S :=
    card_add_card_le_mul_finrank hR (fun j hj ↦ h_ker j (hJ.1 hj).right)
      (fun j ↦ h_reduce (hQ_col j)) fun j hj ↦ h_reduce (hU_col j hj)
  exact (Nat.add_le_add_left card_image_le _).trans h_count

end LinearAlgebra

/-! ### Coordinates for edges -/

section Edgewise

variable {O X H Ed I L : Type*} [CommRing O] [DecidableEq Ed]

/-- A vector indexed by `(H × X) × L`, read as a function `X → I → O` through `I ≃ L × H`. -/
def regroup (J : I ≃ L × H) : ((H × X) × L → O) →ₗ[O] X → I → O :=
  LinearMap.pi fun x : X ↦ LinearMap.funLeft O O fun i : I ↦ (((J i).2, x), (J i).1)

lemma regroup_apply (J : I ≃ L × H) (F : (H × X) × L → O) (x : X) (i : I) :
    regroup J F x i = F (((J i).2, x), (J i).1) := rfl

lemma regroup_surjective (J : I ≃ L × H) :
    Surjective (regroup J : ((H × X) × L → O) → X → I → O) :=
  fun G ↦ ⟨fun ((h, x), l) ↦ G x (J.symm (l, h)), by simp [funext_iff, regroup_apply]⟩

/-- The map on functions of edges with values in `O ^ H ⊗ O ^ L` that acts on the value at the edge
`e` by `u e ⊗ A`. Because `blockDiagonal u` never mixes distinct edges, composing two such maps
multiplies the blocks separately at each edge while the Kronecker product rule composes the common
`O ^ L` factors. -/
def edgewise (u : Ed → Matrix H H O) (A : Matrix L L O) :
    Matrix ((H × Ed) × L) ((H × Ed) × L) O := blockDiagonal u ⊗ₖ A

variable [Fintype H] [Fintype Ed] [Fintype L]

lemma edgewise_mul (u u' : Ed → Matrix H H O) (A A' : Matrix L L O) :
    edgewise u A * edgewise u' A' = edgewise (fun e : Ed ↦ u e * u' e) (A * A') := by
  simp only [edgewise, ← mul_kronecker_mul, ← blockDiagonal_mul]

/-- The value of `edgewise u A *ᵥ ψ` at `x = (h', e)` is `A` applied to the combination of the
values `ψ ((h, e), ·)` with the coefficients `u e h' h`. -/
lemma edgewise_mulVec (u : Ed → Matrix H H O) (A : Matrix L L O) (ψ : (H × Ed) × L → O)
    (x : H × Ed) :
    (fun l : L ↦ (edgewise u A *ᵥ ψ) (x, l)) =
      A *ᵥ ∑ h : H, u x.2 x.1 h • fun l : L ↦ ψ ((h, x.2), l) := by
  exact Matrix.blockDiagonal_kronecker_mulVec u A ψ x

variable {E : Type*} [DecidableEq H] [DecidableEq L]

/-- The map `Add` that sends a function on edges to its pairings with the columns of `Q'`, which
are functions on the dual edges. At the edge `e` the pairing is by `u e` on the factor `O ^ H` and
by `(h, h') ↦ h' ⬝ᵥ (b * h)` on the factor `O ^ L`. -/
def pairingMap (u : Ed → GL H O) (b : L → O) (Q' : Matrix ((H × Ed) × L) E O) :
    Matrix E ((H × Ed) × L) O :=
  Q'ᵀ * edgewise (fun e : Ed ↦ (u e).val) (diagonal b)

/-- The map `Inv` in the direction opposite to `New.pairingMap`. It applies `R'ᵀ`, and then at the
edge `e` it applies `(u e)⁻¹` on the factor `O ^ H` and multiplication by `b'` followed by `Av` on
the factor `O ^ L`. -/
def nearInverse (u : Ed → GL H O) (Av : Matrix L L O) (b' : L → O)
    (R' : Matrix E ((H × Ed) × L) O) : Matrix ((H × Ed) × L) E O :=
  edgewise (fun e : Ed ↦ (u e)⁻¹.val) (Av * diagonal b') * R'ᵀ

/-- Let `Ed` be the set of edges, so that a vector indexed by `(H × Ed) × L` is a function on edges
with values in `O ^ H ⊗ O ^ L`, and let `E` index the columns of `Q'` and the rows of `R'`. The
entry `(i, j)` of `Add * Inv`, for `Add = pairingMap u b Q'` and `Inv = nearInverse u Av b' R'`, is
a sum over `x ∈ H × Ed`: the vector `Av` of `b'` times the part at `x` of row `j` of `R'` is paired,
with the weights `b`, with the part at `x` of column `i` of `Q'`. -/
lemma pairingMap_mul_nearInverse_apply (u : Ed → GL H O) (Av : Matrix L L O) (b b' : L → O)
    (Q' : Matrix ((H × Ed) × L) E O) (R' : Matrix E ((H × Ed) × L) O) (i j : E) :
    (pairingMap u b Q' * nearInverse u Av b' R') i j =
      ∑ x : H × Ed, (fun l : L ↦ Q' (x, l) i) ⬝ᵥ (b * Av *ᵥ (b' * fun l : L ↦ R' j (x, l))) := by
  let B : Matrix L L O := diagonal b * (Av * diagonal b')
  have h_cancel : edgewise (fun e : Ed ↦ (u e).val) (diagonal b) *
      edgewise (fun e : Ed ↦ (u e)⁻¹.val) (Av * diagonal b') =
        (1 : Matrix (H × Ed) (H × Ed) O) ⊗ₖ B := by
    have h_units : (fun e : Ed ↦ (u e).val * (u e)⁻¹.val) = 1 := funext fun e ↦ (u e).mul_inv
    rw [edgewise_mul, h_units, edgewise, blockDiagonal_one]
  have h_product : pairingMap u b Q' * nearInverse u Av b' R' =
      Q'ᵀ * ((1 : Matrix (H × Ed) (H × Ed) O) ⊗ₖ B * R'ᵀ) := by
    simp only [pairingMap, nearInverse, ← h_cancel, Matrix.mul_assoc]
  have hB (v : L → O) : B *ᵥ v = b * Av *ᵥ (b' * v) := by
    have h_diagonal (d w : L → O) : diagonal d *ᵥ w = d * w := funext (mulVec_diagonal d w)
    simp only [B, ← mulVec_mulVec, h_diagonal]
  calc (pairingMap u b Q' * nearInverse u Av b' R') i j
      = ∑ x : H × Ed, (fun l : L ↦ Q' (x, l) i) ⬝ᵥ (B *ᵥ fun l : L ↦ R' j (x, l)) := by
        -- The matrix `1 ⊗ₖ B` is block diagonal over `H × Ed`.
        rw [h_product]
        simp [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := H × Ed), Matrix.one_apply, dotProduct,
          mulVec]
    _ = _ := by simp only [hB]

end Edgewise

/-- The edges of a Hecke operator in coordinates. The situation in mind is this: `p` is a
uniformizer of `W`, and a group `Γ` acts freely, with finitely many orbits, on pairs of a
`W`-lattice of rank `k` and a free `O`-module with a basis indexed by `H`. The points of `X` are
representatives of the orbits, each with a basis of its lattice and of its module, and
`e = (x, b)` is the edge `b` into `x`. The origin of `e` is `δ` times the representative
`origin e` for one `δ ∈ Γ`. In the chosen bases
`δ⁻¹ = originBasisChange e * diag(p⁻¹, …, p⁻¹, 1, …, 1) * terminusBasisChange b`, with `r` entries
`p⁻¹`. Only coordinates are recorded: `p`, `Γ` and `δ` are no part of the structure. -/
structure EdgeCoordinates (W O : Type) [CommRing W] [IsLocalRing W] [CommRing O] (k r : ℕ)
    (X H : Type*) [Fintype H] [DecidableEq H] where
  /-- The representative of the origin of an edge. -/
  origin : X × ParahoricCosets W k r → X
  /-- The matrix whose columns are a basis of the lattice of `origin e` adapted to `δ⁻¹ e`. -/
  originBasisChange : X × ParahoricCosets W k r → GL (Fin k) W
  /-- The change of basis at the terminus of an edge. -/
  terminusBasisChange : ParahoricCosets W k r → GL (Fin k) W
  /-- The matrix of `δ` from the module at `origin e` to the module at `x`. -/
  transition : X × ParahoricCosets W k r → GL H O
  /-- The inverse of `terminusBasisChange b` represents the coset `b`. -/
  mk_terminusBasisChange_inv : ∀ b : ParahoricCosets W k r,
    QuotientGroup.mk (terminusBasisChange b)⁻¹ = b
  /-- An edge is determined by its origin and the coset of its transposed change of basis there;
  this is where the action of `Γ` has to be free. -/
  eq_of_origin_eq : ∀ e e' : X × ParahoricCosets W k r, origin e = origin e' →
    transposeGL (originBasisChange e) * (transposeGL (originBasisChange e'))⁻¹ ∈ parahoric W
      (twoBlock k r) →
      e = e'

namespace FrobeniusCycle

open MvPolynomial Ideal

section ValuationRing

variable {N k n : ℕ} {W O : Type} [NeZero N] [CommRing W] [IsLocalRing W] [CommRing O]
  [IsDomain O] [ValuationRing O] [CharZero O] (T : FrobeniusCycle N W O)

/-! ### The standing assumptions and the sizes that follow -/

section Sizes

omit [IsDomain O] [ValuationRing O] [CharZero O]

/-- The size conditions in the theorem on elementary divisors, for the rank `k`, the degree `n`,
the size `r` of the first block and the proportion `θ` of exceptional elementary divisors. -/
structure IsLargeDegree (k n r : ℕ) (θ : ℝ) : Prop where
  /-- The first block is not empty. -/
  block_pos : 0 < r
  /-- The first block is at most half of the rank. -/
  two_mul_block_le : 2 * r ≤ k
  /-- The proportion `θ` is positive. -/
  proportion_pos : 0 < θ
  /-- The proportion `θ` is at most `1`. -/
  proportion_le_one : θ ≤ 1
  /-- The residue field is large against the degree. -/
  degree_pow_le : n ^ 4 ≤ T.q
  /-- The degree is large against `N k log q / θ` and `P ^ r`. -/
  le_degree : (N * k * Real.log T.q / θ) ^ 5 * T.P ^ (3 * r) ≤ n

/-- Half of the letters are even. -/
lemma card_isEven_add_self : #{s : ZMod N | T.isEven s} + #{s : ZMod N | T.isEven s} = N := by
  have h_shift : #({s | T.isEven s} : Finset (ZMod N))ᶜ = #{s | T.isEven s} :=
    card_equiv (.addRight 1) (by simp [T.isEven_succ])
  simpa only [h_shift, ZMod.card] using card_add_card_compl {s | T.isEven s}

include T in
/-- The number of letters is positive and even, hence at least `2`. -/
lemma two_le_card_letters : 2 ≤ N :=
  Nat.le_of_dvd (NeZero.pos N) (even_iff_two_dvd.1 ⟨_, T.card_isEven_add_self.symm⟩)

/-- The precision `c = 5 N c₀`, with `c₀ = T.multinomialExponent k`, of the congruences modulo
`w ^ c` that are imposed on the value of a function at an edge. -/
def congruencePrecision (k : ℕ) : ℕ := 5 * (N * T.multinomialExponent k)

/-- For positive rank `k` one has `N c₀ ≥ 2`, where `N` is the number of letters and
`c₀ = T.multinomialExponent k = k ^ 2 * (frobExp * N)` with `P = p ^ frobExp`. -/
lemma two_le_mul_multinomialExponent (hk : 0 < k) : 2 ≤ N * T.multinomialExponent k := by
  have h_exponent : 0 < T.multinomialExponent k :=
    Nat.mul_pos (pow_pos hk _) (Nat.mul_pos T.frobExp_pos (NeZero.pos N))
  exact T.two_le_card_letters.trans (Nat.le_mul_of_pos_right _ h_exponent)

omit [NeZero N] in
/-- Let `T` be a Frobenius cycle with `N` letters and prime `p = T.p`, and let
`q = T.q = p ^ (T.frobExp * N)` be the size of the residue field of `W`. Then the number
`c₀ = T.multinomialExponent k = k ^ 2 log_p q` is at most `3 / 2 * k ^ 2 * log q`, because
`log p ≥ log 2 ≥ 2 / 3`. -/
lemma multinomialExponent_le_mul_log (k : ℕ) :
    (T.multinomialExponent k : ℝ) ≤ 3 / 2 * k ^ 2 * Real.log T.q := by
  have h_p : Real.log 2 ≤ Real.log T.p := Real.log_le_log two_pos (by exact_mod_cast T.prime.two_le)
  have h_eq : Real.log T.q = T.frobExp * N * Real.log T.p := by
    rw [FrobeniusCycle.q, FrobeniusCycle.P, ← pow_mul, Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  have h_log : (T.frobExp * N : ℝ) ≤ 3 / 2 * Real.log T.q := by
    nlinarith [Real.log_two_gt_d9, show (0 : ℝ) ≤ T.frobExp * N by positivity]
  calc (T.multinomialExponent k : ℝ) = k ^ 2 * (T.frobExp * N) := by simp [multinomialExponent]
    _ ≤ k ^ 2 * (3 / 2 * Real.log T.q) := by gcongr
    _ = 3 / 2 * k ^ 2 * Real.log T.q := by ring

omit [NeZero N] in
/-- Bounds the precision `c` in the final degree estimate (constant `15 / 2 = 5 * 3 / 2`
from `congruencePrecision = 5 N * multinomialExponent` and `multinomialExponent_le_mul_log`). -/
lemma congruencePrecision_le_mul_log (k : ℕ) :
    (T.congruencePrecision k : ℝ) ≤ 15 / 2 * k ^ 2 * N * Real.log T.q := by
  grw [congruencePrecision, Nat.cast_mul, Nat.cast_mul, T.multinomialExponent_le_mul_log k]
  exact le_of_eq (by ring)

namespace IsLargeDegree

variable {T} {r : ℕ} {θ : ℝ} (h_large : T.IsLargeDegree k n r θ)
include h_large

omit [NeZero N] in
/-- Large degree (`New.FrobeniusCycle.IsLargeDegree`) forces the rank `k ≥ 2 r` to be at least
`2`. -/
lemma two_le_rank : 2 ≤ k := by
  linarith [h_large.block_pos, h_large.two_mul_block_le]

lemma four_le_mul : 4 ≤ N * k :=
  Nat.mul_le_mul T.two_le_card_letters h_large.two_le_rank

omit [NeZero N] in
/-- Dividing `N k log q` by the proportion `θ ∈ (0, 1]` of exceptional elementary divisors does not
make it smaller; here `q = P ^ N` is the size of the residue field. -/
lemma mul_log_le_div : N * k * Real.log T.q ≤ N * k * Real.log T.q / θ :=
  le_div_self (by positivity) h_large.proportion_pos h_large.proportion_le_one

/-- Let `T` be a Frobenius cycle: a prime `p`, a power `P = T.P` of `p` and `N` ring maps `W → O`
(the letters), each the `P`-th power of the one before modulo `p`, where the residue field of `W`
has `q = P ^ N` elements. Let the degree `n` be large: `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `n ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ n`. Then `(N k) ^ 5 ≤ n`, because `log q ≥ 1`. -/
lemma mul_pow_le_degree : (N * k) ^ 5 ≤ n := by
  have h_log : 1 ≤ Real.log T.q := by
    have h_five : (5 : ℝ) ≤ T.q := mod_cast T.five_le_P.trans (Nat.le_self_pow (NeZero.ne N) T.P)
    exact (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_three])
  have hθ : 0 < θ := h_large.proportion_pos
  have h_base : (N * k : ℝ) ≤ N * k * Real.log T.q / θ :=
    (le_mul_of_one_le_right (by positivity) h_log).trans h_large.mul_log_le_div
  rify
  calc ((N : ℝ) * k) ^ 5 ≤ (N * k * Real.log T.q / θ) ^ 5 := by gcongr
    _ ≤ (N * k * Real.log T.q / θ) ^ 5 * T.P ^ (3 * r) :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ T.one_lt_P.le)
    _ ≤ n := h_large.le_degree

/-- Under the size conditions `h_large`, `27 ≤ log T.q`: from `T.q ≥ n ^ 4` and
`n ≥ (N k) ^ 5 ≥ 4 ^ 5` follows `log T.q ≥ 40 log 2 ≥ 27`. -/
lemma twenty_seven_le_log_q : 27 ≤ Real.log T.q := by
  have h_two : 2 ^ 40 ≤ T.q :=
    calc 2 ^ 40 = (4 ^ 5) ^ 4 := by norm_num
      _ ≤ ((N * k) ^ 5) ^ 4 := by grw [← h_large.four_le_mul]
      _ ≤ T.q := (Nat.pow_le_pow_left h_large.mul_pow_le_degree 4).trans h_large.degree_pow_le
  calc (27 : ℝ) ≤ 40 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    _ = Real.log (2 ^ 40) := by simp
    _ ≤ Real.log T.q := Real.log_le_log (by positivity) (mod_cast h_two)

/-- Let `T` be a Frobenius cycle: a prime `p`, a power `P = T.P` of `p` and `N` ring maps `W → O`
(the letters), each the `P`-th power of the one before modulo `p`, where the residue field of `W`
has `q = P ^ N` elements. Let the degree `n` be large: `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `n ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ n`. For `2 ℓ = N` one has `N k (ℓ + 2) n + n + k < P ^ ℓ`, because
`P ^ ℓ = √q ≥ n ^ 2` and `n ≥ (N k) ^ 2 + 2`. -/
lemma mul_degree_add_lt_P_pow {ℓ : ℕ} (hℓ : ℓ + ℓ = N) :
    N * k * (ℓ + 2) * n + n + k < T.P ^ ℓ := by
  have hN : 2 ≤ N := T.two_le_card_letters
  have hk : 2 ≤ k := h_large.two_le_rank
  have h_sqrt : n ^ 2 ≤ T.P ^ ℓ := by
    rw [← Nat.pow_le_pow_iff_left two_ne_zero, ← pow_mul, ← pow_mul, mul_two ℓ, hℓ]
    exact h_large.degree_pow_le
  have hℓ_le : ℓ + 2 ≤ N * k := by nlinarith
  have h_sq : (N * k) ^ 2 + 2 ≤ n :=
    calc (N * k) ^ 2 + 2 ≤ (N * k) ^ 2 * 4 ^ 3 := by nlinarith
      _ ≤ (N * k) ^ 2 * (N * k) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_large.four_le_mul 3)
      _ = (N * k) ^ 5 := by ring
      _ ≤ n := h_large.mul_pow_le_degree
  have hk_lt : k < n := by nlinarith
  calc N * k * (ℓ + 2) * n + n + k ≤ N * k * (N * k) * n + n + k := by gcongr
    _ < ((N * k) ^ 2 + 2) * n := by linarith
    _ ≤ n ^ 2 := by grw [h_sq, sq n]
    _ ≤ T.P ^ ℓ := h_sqrt

/-- A large degree `n` is greater than `1`, because `n ≥ (N k) ^ 5`. -/
lemma one_lt_degree : 1 < n :=
  h_large.mul_pow_le_degree.trans_lt' (one_lt_pow₀ (by linarith [h_large.four_le_mul]) (by simp))

/-- A large degree `n` is less than the size `q` of the residue field, because `n ^ 4 ≤ q`. -/
lemma degree_lt_q : n < T.q :=
  (lt_self_pow₀ h_large.one_lt_degree (by norm_num)).trans_le h_large.degree_pow_le

omit [NeZero N] in
/-- Under the size conditions `h_large`, `(N k log T.q) ^ 5 T.P ^ (3 r) ≤ θ n`: clear the
denominator in the degree condition `(N k log T.q / θ) ^ 5 T.P ^ (3 r) ≤ n` and use `θ ^ 5 ≤ θ`. -/
lemma mul_log_pow_mul_le : (N * k * Real.log T.q) ^ 5 * T.P ^ (3 * r) ≤ θ * n := by
  have hθ : 0 < θ := h_large.proportion_pos
  calc (N * k * Real.log T.q) ^ 5 * T.P ^ (3 * r)
      = θ ^ 5 * ((N * k * Real.log T.q / θ) ^ 5 * T.P ^ (3 * r)) := by field_simp
    _ ≤ θ ^ 5 * n := by grw [h_large.le_degree]
    _ ≤ θ * n := by grw [pow_le_of_le_one hθ.le h_large.proportion_le_one (by norm_num)]

/-- Let `T` be a Frobenius cycle with `N` letters and the prime power `P = T.P`, and let
`q = P ^ N`. Let the degree `n` be large: `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `n ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ n`. Then `8 N k c* P ^ (2 r) ≤ θ n`, where
`c* = defectThreshold k c = 3 k c` for the precision
`c = T.congruencePrecision k = 5 N k ^ 2 log_p q`, `p = T.p`. -/
lemma mul_defectThreshold_le_mul_degree :
    8 * N * k * defectThreshold k (T.congruencePrecision k) * T.P ^ (2 * r) ≤ θ * n := by
  -- With `u = N k log q ≥ 27 N k` the left side is at most `180 N k ^ 3 u P ^ (2 r)`.
  set L : ℝ := Real.log T.q
  set u : ℝ := N * k * L
  have hL : 27 ≤ L := h_large.twenty_seven_le_log_q
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast T.two_le_card_letters
  have hk : (2 : ℝ) ≤ k := by exact_mod_cast h_large.two_le_rank
  have hu : 27 * (N * k) ≤ u :=
    (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hL (by positivity))
  have hc : (T.congruencePrecision k : ℝ) ≤ 15 / 2 * (k * u) :=
    (T.congruencePrecision_le_mul_log k).trans_eq (by ring)
  have h_const : (180 : ℝ) ≤ 27 ^ 4 * N ^ 3 * k := by
    nlinarith [pow_le_pow_left₀ zero_le_two hN 3]
  have h_power : (180 * N * k ^ 3 : ℝ) ≤ u ^ 4 :=
    calc (180 * N * k ^ 3 : ℝ) ≤ 27 ^ 4 * N ^ 3 * k * N * k ^ 3 := by gcongr
      _ = (27 * (N * k)) ^ 4 := by ring
      _ ≤ u ^ 4 := by gcongr
  calc (8 * N * k * defectThreshold k (T.congruencePrecision k) * T.P ^ (2 * r) : ℝ)
      = 24 * N * k ^ 2 * T.congruencePrecision k * T.P ^ (2 * r) := by
        simp only [defectThreshold, Nat.cast_mul, Nat.cast_ofNat]
        ring
    _ ≤ 24 * N * k ^ 2 * (15 / 2 * (k * u)) * T.P ^ (2 * r) := by gcongr
    _ = 180 * N * k ^ 3 * u * T.P ^ (2 * r) := by ring
    _ ≤ u ^ 4 * u * T.P ^ (3 * r) := by
        gcongr
        exacts [T.one_lt_P.le, by norm_num]
    _ = u ^ 5 * T.P ^ (3 * r) := by ring
    _ ≤ θ * n := h_large.mul_log_pow_mul_le

/-- Let `T` be a Frobenius cycle with `N` letters and the prime power `P = T.P`, and let
`q = P ^ N`. Let the degree `n` be large: `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `n ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ n`. Then `c₀ P ^ (2 r) ≤ n`, where
`c₀ = T.multinomialExponent k = k ^ 2 log_p q` for the prime `p = T.p` of which `P` is a power. -/
lemma multinomialExponent_mul_le_degree : (T.multinomialExponent k : ℝ) * T.P ^ (2 * r) ≤ n := by
  have hN : 0 < N := NeZero.pos N
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) h_large.two_le_rank
  have h_coeff : T.multinomialExponent k ≤
      8 * N * k * defectThreshold k (T.congruencePrecision k) := by
    simp only [defectThreshold, congruencePrecision, ← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  calc (T.multinomialExponent k : ℝ) * T.P ^ (2 * r)
      ≤ 8 * N * k * defectThreshold k (T.congruencePrecision k) * T.P ^ (2 * r) := by
          gcongr
          exact_mod_cast h_coeff
    _ ≤ θ * n := h_large.mul_defectThreshold_le_mul_degree
    _ ≤ n := mul_le_of_le_one_left n.cast_nonneg h_large.proportion_le_one

/-- Let `T` be a Frobenius cycle with `N` letters and the prime power `P = T.P`, and let
`q = P ^ N`. Let the degree `n` be large: `0 < r ≤ k / 2`, `0 < θ ≤ 1`, `n ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ n`. Then `N c₀ ≤ c_div`, where
`c₀ = T.multinomialExponent k = k ^ 2 log_p q` with `p = T.p`, and `c_div = T.divisorConstant k n
r = N n (1 / P ^ (2 r) + r ^ 2 / (k P))`. -/
lemma mul_multinomialExponent_le_divisorConstant :
    (N * T.multinomialExponent k : ℝ) ≤ T.divisorConstant k n r := by
  have hP : (1 : ℝ) ≤ T.P := T.one_lt_P.le
  have h_div : (T.multinomialExponent k : ℝ) ≤ n / (T.P : ℝ) ^ (2 * r) :=
    (le_div_iff₀ (by positivity)).2 h_large.multinomialExponent_mul_le_degree
  calc (N * T.multinomialExponent k : ℝ) ≤ N * (n / (T.P : ℝ) ^ (2 * r)) := by gcongr
    _ = N * n * (1 / (T.P : ℝ) ^ (2 * r)) := by ring
    _ ≤ N * n * (1 / (T.P : ℝ) ^ (2 * r) + r ^ 2 / (k * T.P)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    _ = T.divisorConstant k n r := by rw [divisorConstant]

end IsLargeDegree

end Sizes

end ValuationRing

end FrobeniusCycle

end New
