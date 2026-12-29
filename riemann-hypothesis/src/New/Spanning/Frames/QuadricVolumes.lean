module

import Mathlib.CategoryTheory.Countable
import Mathlib.Topology.Algebra.Group.Units
public import New.Spanning.Frames.Correlations
public import Lib.DiscreteSeries.Bruhat.QuadricBlocks
import Lib.DiscreteSeries.Bruhat.FourierKernels
import New.Spanning.Frames.TwoGauges

/-!
# Volumes on quadrics and on sections

The equation of a quadric is solved in a block of orthonormal coordinates: the other coordinates
are free, and the points of size j of the fibres have mass bounded in terms of j. A section
⟨e_a, y⟩ = c of an isotropic cone, for a unit c, is an orbit of a Heisenberg group. The letters
G^(l), U_(<l) and Y^(l) are those of the head of `New.Spanning.Frames.Lengths`.

## Main definitions and results

* `New.Floors.Gauge.exists_isSolvedIn`: the quadric of a floor is solved in a block.
* `New.Floors.Gauge.setLIntegral_orthonormalPart_le`: integrals of functions of the orthonormal
  coordinates.
* `New.Floors.Gauge.lintegral_heisenbergMeasure_le`: integrals over a Heisenberg group.
* `New.Floors.sectionPoint`, `New.Floors.Gauge.lintegral_indicator_sectionPoint_le`: sections and
  their integrals.

Notions from other files:

* `Γ.ofSize j`, `Γ.vecsOfSize j`: the numbers of size j and the vectors whose entries have size j.
  The powers of the number `Γ.loss` bound moduli |u| = `modulus u` and volumes.
* `F.floorBasis b`: a basis of V_b, the span of the basis vectors of floor at least b (a space of
  representatives of Y^(b)), made of hyperbolic pairs and orthonormal vectors indexed by ι. The
  orthonormal vectors whose index lies in the range of `F.freeIndex : F.FreeIndex → ι` span X'.
* `IsSolvedIn blk ρ S B`: the measure ρ is the volume in the coordinates off the block `blk` times
  measures in the block, each of mass at most B on the vectors with coordinates in S.
* `heisenbergElem a (ω, β)`: the element of the Heisenberg group of floor a with vector part ω and
  skew part β.
* `CongrBelow l ω ω'`: the vectors ω and ω' differ by a combination of the e_b with b < l.
* `Γ.HasDualColumnSize a u j x`: the vector (x - 1) e*_a, divided by u, has size j up to a
  combination of the e_b with b < a.

## Relation to the literature

See `New.Spanning.MainTerm.EnergyEstimate` for related work.
-/

@[expose] public section

namespace New.Floors

open Matrix MeasureTheory ENNReal Sum Set Function FloorGroups Size Place TraceOne PlaceData
  HyperbolicBasis Finset

variable {A ι : Type} {𝔰 : Shape} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [Place A] [Fintype ι] [DecidableEq ι] {C B I : ℝ≥0∞} {m j : ℕ} {p : ℕ → Aˣ} {a : Fin 𝔰.ϱ}
  {T : 𝔰.Form A} [IsHermitianUnit T.splitGram] {F : PlaceData ι T m} {Γ : Gauge F} {b : Fin 𝔰.n}

namespace Gauge

/-- If the vector with coordinates x in the basis `F.floorBasis b` of V_b has size j (all its
entries do), then x has size j + 4. -/
lemma mem_vecsOfSize_of_floorBasis_mulVec {x : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A}
    (h : F.floorBasis b *ᵥ x ∈ Γ.vecsOfSize j) :
    x ∈ Γ.vecsOfSize (j + 4) := by
  -- Each entry of the basis is zero, one or an entry of `F.basisMatrix`, and so has size 1.
  have h_basis : Γ.HasMatrixSize 1 (F.floorBasis b)ᴴ := fun i k ↦ by
    simp only [conjTranspose_apply, neg_mem_iff_and_star_mem_iff]
    revert k i
    simp [floorBasis, Matrix.mul_apply, inclMatrix, Matrix.one_apply, -ite_mul, sum_boole_mul,
      Γ.hasMatrixSize_basisMatrix _, zero_one_mem_ofSize, ite_mem]
  have h_pair := (h_basis.mul Γ.splitGram_and_inv_mem.1).mulVec h
  rw [mulVec_mulVec, gram_floorBasis, show 3 + j + 1 = j + 4 by lia] at h_pair
  -- The Gram matrix of the basis swaps the two entries of each pair and fixes the others.
  simp [vecsOfSize, Sum.forall, Fin.forall_fin_two, fromBlocks_mulVec, dotProduct] at h_pair ⊢
  obtain ⟨⟨h₁, h₀⟩, h_last, h_mid, h_first⟩ := h_pair
  exact ⟨⟨h₀, h₁⟩, h_first, h_mid, h_last⟩

/-- The orthonormal basis vectors, indexed by ι, contain two blocks `blk₁`, `blk₂` of `F.blockRank`
distinct vectors each, disjoint from each other and from the basis of X', which `F.freeIndex`
indexes: the three index maps together form an injective map. -/
lemma exists_blocks (Γ : Gauge F) :
    ∃ blk₁ blk₂ : Fin F.blockRank → ι,
      Function.Injective (F.freeIndex ⊕ᵥ (blk₁ ⊕ᵥ blk₂)) := by
  have h_room : 2 * F.blockRank ≤ Fintype.card ι := Γ.two_mul_blockRank_le
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨fun i ↦ e ⟨Fintype.card ι - 2 * F.blockRank + i, by lia⟩,
    fun i ↦ e ⟨Fintype.card ι - F.blockRank + i, by lia⟩, ?_⟩
  -- The indices of X' come first and the two blocks fill the last `2 * F.blockRank` places.
  rintro (i | i | i) (k | k | k) h <;> simp [PlaceData.freeIndex, e, Fin.ext_iff] at h ⊢ <;> lia

/-- Let ρ be the volume `FloorGroups.floorVolume b` of V_b or the measure `F.floorQuadricMeasure b`
of a quadric in V_b. In the coordinates of the basis `F.floorBasis b`, ρ is solved in every block of
`F.blockRank` distinct orthonormal basis vectors. That is, the other coordinates are free, and over
each of their values the points of the block with all coordinates in `Γ.ofSize j` have mass at most
Λ^(`F.blockRank` (j+1)), where Λ = `Γ.loss` is the constant of the gauge Γ. -/
lemma exists_isSolvedIn {ρ : Measure (𝔰.BesselIndex → A)}
    (hρ : ρ = FloorGroups.floorVolume b ∨ ρ = F.floorQuadricMeasure b) :
    ∃ ρ₀ : Measure (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A),
      ρ = ρ₀.map (F.floorBasis b *ᵥ ·) ∧
      ∀ blk : Fin F.blockRank → ι, Function.Injective blk → ∀ j : ℕ,
        IsSolvedIn (inr ∘ inr ∘ inl ∘ blk) ρ₀ (Γ.ofSize j) (Γ.loss ^ (F.blockRank * (j + 1))) := by
  obtain rfl | rfl := hρ
  · refine ⟨volume, (F.map_floorBasis_volume b).symm, fun blk h_inj j ↦ ?_⟩
    have h_box : volume (Γ.ofSize j) ^ Fintype.card (Fin F.blockRank) ≤
        Γ.loss ^ (F.blockRank * (j + 1)) := by
      grw [volume_ofSize_le, ← pow_mul, Fintype.card_fin, mul_comm]
    exact isSolvedIn_volume
      (inr_injective.comp (inr_injective.comp (inl_injective.comp h_inj))) h_box
  · obtain ⟨l, hl_finite, hl, h_mass⟩ :
        ∃ l : ProbabilityTheory.Kernel (skewAdjoint A) (Fin F.blockRank → A),
          ProbabilityTheory.IsSFiniteKernel l ∧ IsDisintegration volume 1 l ∧
            ∀ (β : skewAdjoint A) (j : ℕ),
              l β (Γ.vecsOfSize j) ≤ Γ.loss ^ (F.blockRank * (j + 1)) := Γ.exists_blockKernel
    refine ⟨quadricMeasure (hyperbolicGram (FloorPairs b m) 1) _, rfl, fun blk h_inj j ↦ ?_⟩
    refine hl.isSolvedIn_quadricMeasure (fun β ↦ h_mass β j) ?_
      (inr_injective.comp (inl_injective.comp h_inj)) ?_ _
    · -- the Gram matrix off the first pair is hermitian
      simp [conjTranspose_hyperbolicGram]
    · -- the vectors of the block are orthonormal and orthogonal to the other basis vectors
      rintro i (k | k | k) <;> simp [Matrix.one_apply]

/-- The volume of `Γ.ofSize j` is raised to the number of coordinates of V_b lying outside X' and
outside one block of `F.blockRank` vectors. This power, times the bound Λ^(`F.blockRank` (j+1)) for
the mass in that block, is at most Λ^(99 n (j+2)), where Λ = `Γ.loss` and n = `𝔰.n`. -/
lemma volume_pow_mul_le :
    volume (Γ.ofSize j) ^ (Fintype.card (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) -
        Fintype.card F.FreeIndex - Fintype.card (Fin F.blockRank)) *
      Γ.loss ^ (F.blockRank * (j + 1)) ≤ Γ.loss ^ (99 * 𝔰.n * (j + 2)) := by
  -- There are at most `99 n` coordinates off X', and each costs at most `Λ ^ (j + 1)`.
  have h_pairs : Fintype.card (FloorPairs b m) ≤ m + 𝔰.ϱ := by
    simp [card_finset_fin_le, Fintype.card_subtype]
  have h_card : Fintype.card (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) -
      Fintype.card F.FreeIndex - Fintype.card (Fin F.blockRank) + F.blockRank ≤ 99 * 𝔰.n := by
    have h_le : m ≤ 9 * 𝔰.n := Γ.pairs_le
    simp only [Fintype.card_sum (α := Fin 2), Fintype.card_sum (α := FloorPairs b m),
      Fintype.card_sum (α := ι), Fintype.card_fin]
    lia
  set d : ℕ := Fintype.card (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m) -
    Fintype.card F.FreeIndex - Fintype.card (Fin F.blockRank)
  calc volume (Γ.ofSize j) ^ d * Γ.loss ^ (F.blockRank * (j + 1))
      ≤ (Γ.loss ^ (j + 1)) ^ d * Γ.loss ^ (F.blockRank * (j + 1)) := by grw [volume_ofSize_le]
    _ = Γ.loss ^ ((d + F.blockRank) * (j + 1)) := by ring
    _ ≤ Γ.loss ^ (99 * 𝔰.n * (j + 2)) :=
        pow_le_pow_right₀ Γ.one_le_loss (Nat.mul_le_mul h_card (by lia))

/-- Passage to coordinates in the basis `F.floorBasis b` of V_b: the integral of `Φ` over
`Γ.vecsOfSize j` against the image of `ρ` under x ↦ `F.floorBasis b *ᵥ x` is at most the integral of
`Φ (F.floorBasis b *ᵥ x)` over x in `Γ.vecsOfSize (j + 4)` against `ρ`. -/
lemma setLIntegral_map_floorBasis_le
    {ρ : Measure (Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A)}
    (Φ : (𝔰.BesselIndex → A) → ℝ≥0∞) :
    ∫⁻ v : 𝔰.BesselIndex → A in Γ.vecsOfSize j, Φ v ∂ρ.map (F.floorBasis b *ᵥ ·) ≤
      ∫⁻ x : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A in Γ.vecsOfSize (j + 4),
        Φ (F.floorBasis b *ᵥ x) ∂ρ := by
  rw [Measure.restrict_map (by fun_prop) measurableSet_vecsOfSize]
  refine (lintegral_map_le _ (by fun_prop)).trans (lintegral_mono_set ?_)
  exact fun _ hx ↦ mem_vecsOfSize_of_floorBasis_mulVec hx

/-- Let ρ be the volume of V_b, the span of the basis vectors of floor at least b, or the measure
`F.floorQuadricMeasure b` of a quadric in V_b. Let Λ = `Γ.loss`, n = `𝔰.n`, and let X' be the span
of the columns of `F.orthonormalPart`. If φ is measurable and has integral at most B over the
vectors of size j + 4 of X', then φ(y_X) has ρ-integral at most Λ^(99 n (j+6)) B over the vectors y
of size j. Here y_X = `F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y` is the vector of the products of the
basis vectors of X' with y. -/
lemma setLIntegral_orthonormalPart_le {ρ : Measure (𝔰.BesselIndex → A)}
    {φ : (F.FreeIndex → A) → ℝ≥0∞}
    (hρ : ρ = FloorGroups.floorVolume b ∨ ρ = F.floorQuadricMeasure b)
    (hB : ∫⁻ w : F.FreeIndex → A in Γ.vecsOfSize (j + 4), φ w ≤ B)
    (hφ : Measurable φ := by fun_prop) :
    ∫⁻ y : 𝔰.BesselIndex → A in Γ.vecsOfSize j,
      φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y) ∂ρ ≤ Γ.loss ^ (99 * 𝔰.n * (j + 6)) * B := by
  -- Pairing with the basis of X' reads off coordinates. Solve in a block disjoint from X'.
  have h_cols : F.orthonormalPart =
      (F.floorBasis b).submatrix id (inr ∘ inr ∘ inl ∘ F.freeIndex) := by
    simp [← ext_iff, Matrix.mul_apply, floorBasis, inclMatrix, Matrix.one_apply]
  have h_coord (x : Fin 2 ⊕ FloorPairs b m ⊕ ι ⊕ FloorPairs b m → A) :
      F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ F.floorBasis b *ᵥ x =
        x ∘ inr ∘ inr ∘ inl ∘ F.freeIndex :=
    calc _ = ((F.floorBasis b)ᴴ *ᵥ T.splitGram *ᵥ F.floorBasis b *ᵥ x) ∘
            inr ∘ inr ∘ inl ∘ F.freeIndex := by
          rw [h_cols]
          rfl
      _ = (planeSumGram (hyperbolicGram (FloorPairs b m) (1 : Matrix ι ι A)) *ᵥ x) ∘
            inr ∘ inr ∘ inl ∘ F.freeIndex := by
          rw [← F.gram_floorBasis b, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = _ := by simp [funext_iff, fromBlocks_mulVec]
  obtain ⟨ρ₀, rfl, h_solved⟩ := Γ.exists_isSolvedIn hρ
  obtain ⟨_, blk, h_inj⟩ := Γ.exists_blocks
  have h_blk : Function.Injective blk := h_inj.comp (inr_injective.comp inr_injective)
  have h_disjoint : Function.Injective (F.freeIndex ⊕ᵥ blk) := by
    simpa only [elim_comp_map, Function.comp_id, elim_comp_inr] using
      h_inj.comp (map_injective.2 ⟨Function.injective_id, inr_injective⟩)
  grw [setLIntegral_map_floorBasis_le, ← Γ.volume_pow_mul_le (b := b) (j := j + 4), ← hB]
  simp only [h_coord]
  refine (h_solved blk h_blk (j + 4)).setLIntegral_le (Γ.isCompact_ofSize _).measurableSet ?_ hφ
  simpa only [Function.comp_assoc, comp_elim] using
    inr_injective.comp (inr_injective.comp (inl_injective.comp h_disjoint))

/-- Let S be a set of skew elements and u a unit such that (β - β') / u has size j + 1 for all β, β'
in S. Then S has Haar measure at most |u|^(1/2) Λ^(j+2), where |u| is the modulus of u and
Λ = `Γ.loss`. -/
lemma skewMeasure_le_of_sub_mem_ofSize {S : Set (skewAdjoint A)} (u : Aˣ)
    (h_diff : ∀ β ∈ S, ∀ β' ∈ S, u⁻¹ * (β - β').val ∈ Γ.ofSize (j + 1)) :
    skewMeasure S ≤ Place.modulus u.val ^ (2⁻¹ : ℝ) * Γ.loss ^ (j + 2) := by
  -- For such differences `d₁, d₂` the number `(τ δ⁻¹ d₁ + d₂) / u` has size `j + 3`, where `τ` has
  -- trace one and `δ` is the skew unit. Hence the squared mass of `S` is at most `modulus u`
  -- times the volume of the numbers of size `j + 3`.
  refine skewMeasure_le_of_sub_mem u⁻¹ (C := Γ.ofSize (1 + (j + 1) + 1)) ?_ ?_
  · rintro ⟨β₁, β₂⟩ ⟨hβ₁, hβ₂⟩ ⟨β₁', β₂'⟩ ⟨hβ₁', hβ₂'⟩
    rw [Prod.mk_sub_mk]
    convert sub_mem_ofSize (Γ.mul_mem_ofSize Γ.traceOne_div_mem_ofSize (h_diff β₁ hβ₁ β₁' hβ₁'))
      (mem_ofSize_mono (h_diff β₂' hβ₂' β₂ hβ₂)) using 1
    push_cast
    ring
  · grw [volume_ofSize_le]
    simp only [modulus_inv, inv_inv, mul_pow, ← rpow_mul_natCast, Nat.cast_ofNat,
      inv_mul_cancel₀ (two_ne_zero' ℝ), rpow_one, ← pow_mul]
    gcongr
    · exact Γ.one_le_loss
    · lia

/-- For fixed `u` and `v`, there is a centre `c : A` (independent of `β`) such that whenever the
dual column of `(heisenbergElem a (u • v, β))⁻¹`, divided by `u`, has size `j`
(`Size.HasDualColumnSize`), the vector `inclMatrix *ᵥ v` and `(c - β) / u` have size `j`. -/
private lemma exists_center_of_hasDualColumnSize (u : Aˣ)
    (v : {k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) :
    ∃ c : A, ∀ β : skewAdjoint A,
      Γ.HasDualColumnSize a u j (heisenbergElem (T := T) a (u.val • v, β))⁻¹ →
        inclMatrix A Subtype.val *ᵥ v ∈ Γ.vecsOfSize j ∧ u⁻¹ * (c - β) ∈ Γ.ofSize j := by
  let Q (w : {i : 𝔰.BesselIndex // a + 1 ≤ floorOf i} → A) : A :=
    element * star (inclMatrix A Subtype.val *ᵥ w) ⬝ᵥ T.splitGram *ᵥ inclMatrix A Subtype.val *ᵥ w
  refine ⟨skewPart (Q (u.val • v)) - Q (-(u.val • v)), fun β h_col ↦ ?_⟩
  rw [heisenbergElem_inv] at h_col
  obtain ⟨h_vec, h_skew⟩ :
      u⁻¹.val • inclMatrix A Subtype.val *ᵥ (-(u.val • v)) ∈ Γ.vecsOfSize j ∧
      u⁻¹ * ((skewPart (Q (u.val • v)) - β).val - Q (-(u.val • v))) ∈ Γ.ofSize j :=
    -- `(… :)`: matching this term against the stated type unfolds `Finset.sum`
    (mem_vecsOfSize_of_hasDualColumnSize h_col :)
  exact ⟨by simpa [mulVec_neg, vecsOfSize, mulVec_smul, neg_mem_iff_and_star_mem_iff] using h_vec,
    by rwa [sub_right_comm]⟩

/-- The integral over the skew variable in the Heisenberg group of floor a, with points
n = `heisenbergElem a (ω, β)`; a vector part such as ω is extended by zero to the floors at most a
(`inclMatrix`). Suppose that at each n with Φ(n) ≠ 0, the dual column (n⁻¹ - 1) e*_a, divided
by u, has size j (`Size.HasDualColumnSize`), and Φ(n) ≤ C Ψ(ω / u). Then for ω = u v the integral of
Φ over β is at most |u|^(1/2) `Γ.loss`^(j+2) C Ψ(v), and it vanishes unless v has size j. -/
lemma lintegral_heisenbergElem_skewMeasure_le {Φ : T.G → ℝ≥0∞} {Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞}
    (u : Aˣ)
    (hΦ : ∀ t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A,
      Φ (heisenbergElem a t) ≠ 0 →
        Γ.HasDualColumnSize a u j (heisenbergElem (T := T) a t)⁻¹ ∧
        Φ (heisenbergElem a t) ≤ C * Ψ (u⁻¹.val • inclMatrix A Subtype.val *ᵥ t.1))
    (v : {k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) :
    ∫⁻ β : skewAdjoint A, Φ (heisenbergElem a (u.val • v, β)) ∂skewMeasure ≤
      Place.modulus u.val ^ (2⁻¹ : ℝ) * (Γ.loss ^ (j + 2) *
        (Γ.vecsOfSize j).indicator (C * Ψ ·) (inclMatrix A Subtype.val *ᵥ v)) := by
  let S : Set (skewAdjoint A) := support fun β ↦ Φ (heisenbergElem a (u.val • v, β))
  -- On the support `S` the vector `v` has size `j`, and so has `(c - β) / u`, where `c`
  -- does not depend on `β`.
  obtain ⟨c, hc⟩ := exists_center_of_hasDualColumnSize (Γ := Γ) (a := a) (j := j) u v
  have h_supp (β : skewAdjoint A) (hβ : β ∈ S) :
      inclMatrix A Subtype.val *ᵥ v ∈ Γ.vecsOfSize j ∧
      u⁻¹ * (c - β) ∈ Γ.ofSize j ∧
      Φ (heisenbergElem a (u.val • v, β)) ≤ C * Ψ (inclMatrix A Subtype.val *ᵥ v) := by
    obtain ⟨h_col, h_le⟩ := hΦ (u.val • v, β) hβ
    obtain ⟨h_vec, h_skew⟩ := hc β h_col
    exact ⟨h_vec, h_skew, by simpa [smul_smul, mulVec_smul] using h_le⟩
  have h_diff (β : skewAdjoint A) (hβ : β ∈ S) (β' : skewAdjoint A) (hβ' : β' ∈ S) :
      u⁻¹ * (β - β').val ∈ Γ.ofSize (j + 1) := by
    obtain ⟨-, h_near, -⟩ := h_supp β hβ
    obtain ⟨-, h_near', -⟩ := h_supp β' hβ'
    simpa [mul_sub] using sub_mem_ofSize h_near' h_near
  grw [← setLIntegral_eq_of_support_subset .rfl, ← mul_assoc, mul_comm,
    ← skewMeasure_le_of_sub_mem_ofSize u h_diff, ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun β hβ ↦ ?_
  obtain ⟨h_size, -, h_le⟩ := h_supp β hβ
  rwa [indicator_of_mem h_size]

/-- The integral over the Heisenberg group of floor a, with points n = `heisenbergElem a (ω, β)`,
where ω is extended by zero to the floors at most a (`inclMatrix`). Suppose that at each n with
Φ(n) ≠ 0, the dual column (n⁻¹ - 1) e*_a, divided by u, has size j (`Size.HasDualColumnSize`), and
Φ(n) ≤ C Ψ(ω / u). Let Ψ be measurable, with integral at most I over the vectors of size j for the
volume of V_(a+1). Then the integral of Φ for `heisenbergMeasure a` is at most C B for any
B ≥ |u|^(r + 1/2) Λ^(j+2) I. Here Λ = `Γ.loss`, r is the number of coordinates of ω, and
|u|^(r + 1/2) is `F.floorModulus a u`. -/
lemma lintegral_heisenbergMeasure_le {Φ : T.G → ℝ≥0∞} {Ψ : (𝔰.BesselIndex → A) → ℝ≥0∞} (u : Aˣ)
    (hI : ∫⁻ x : 𝔰.BesselIndex → A in Γ.vecsOfSize j, Ψ x ∂FloorGroups.floorVolume a.succ ≤ I)
    (hΦ : ∀ t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A,
      Φ (heisenbergElem a t) ≠ 0 →
        Γ.HasDualColumnSize a u j (heisenbergElem (T := T) a t)⁻¹ ∧
        Φ (heisenbergElem a t) ≤ C * Ψ (u⁻¹.val • inclMatrix A Subtype.val *ᵥ t.1))
    (hB : F.floorModulus a u * (Γ.loss ^ (j + 2) * I) ≤ B := by
      simp [floorModulus]
      ring_nf
      gcongr <;> simp)
    (hΨ : Measurable Ψ := by fun_prop) :
    ∫⁻ n : T.G, Φ n ∂heisenbergMeasure a ≤ C * B := by
  -- Scale the coordinates `ω` of `V_(a+1)` by `u`, and integrate first over the skew variable.
  set r : ℕ := 𝔰.k + 1 + 2 * (𝔰.ϱ - (a + 1))
  let χ : (𝔰.BesselIndex → A) → ℝ≥0∞ := (Γ.vecsOfSize j).indicator (C * Ψ ·)
  have hχ : Measurable χ := .indicator (by fun_prop) measurableSet_vecsOfSize
  have h_integral : ∫⁻ v : {k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A,
      χ (inclMatrix A Subtype.val *ᵥ v) ≤ C * I :=
    calc _ = ∫⁻ x, χ x ∂FloorGroups.floorVolume a.succ := (lintegral_map hχ (by fun_prop)).symm
      _ ≤ C * I := by grw [lintegral_indicator_le, lintegral_const_mul C hΨ, hI]
  calc ∫⁻ n : T.G, Φ n ∂heisenbergMeasure a
      ≤ ∫⁻ ω, ∫⁻ β, Φ (heisenbergElem a (ω, β)) ∂skewMeasure := by
        rw [heisenbergMeasure, dite_eq_left a.isLt]
        grw [lintegral_map_le _ (by fun_prop), lintegral_prod_le]
    _ = Place.modulus u.val ^ r * ∫⁻ v, ∫⁻ β, Φ (heisenbergElem a (u.val • v, β)) ∂skewMeasure := by
        simpa only [r, card_subtype_succ_le_floorOf_eq] using
          Place.lintegral_scale_pi _ u fun v ↦ ∫⁻ β, Φ (heisenbergElem a (v, β)) ∂skewMeasure
    _ ≤ Place.modulus u.val ^ r * ∫⁻ v : {k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A,
          Place.modulus u.val ^ (2⁻¹ : ℝ) *
            (Γ.loss ^ (j + 2) * χ (inclMatrix A Subtype.val *ᵥ v)) := by
        gcongr with v
        exact lintegral_heisenbergElem_skewMeasure_le u hΦ v
    _ ≤ F.floorModulus a u * (Γ.loss ^ (j + 2) * (C * I)) := by
        grw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp [loss_ne_top]),
          h_integral, floorModulus, mul_assoc]
    _ ≤ C * B := by grw [← hB, mul_left_comm C, mul_left_comm C]

end Gauge

/-! ### Sections of the isotropic cones -/

/-- The vector c n⁻¹ e*_a. For n in the Heisenberg group of floor a it is a point of the section
⟨e_a, y⟩ = c of the isotropic cone of Y^(a). -/
noncomputable def sectionPoint (a : Fin 𝔰.ϱ) (c : A) (n : T.G) : 𝔰.BesselIndex → A :=
  c • n⁻¹.val.val *ᵥ Pi.single (eStar a) 1

omit [IsHermitianUnit T.splitGram] in
/-- The section map `n ↦ c • n⁻¹ e*_a` (`sectionPoint a c`) is measurable. -/
@[fun_prop]
lemma measurable_sectionPoint (c : A) : Measurable (sectionPoint (T := T) a c) := by
  unfold sectionPoint
  fun_prop

/-- The coordinates of a point of a section: for the Heisenberg element n = `heisenbergElem a t`
with t = (ω, β), the point c n⁻¹ e*_a is c (e*_a - ω) plus a multiple of c e_a. Here ω is extended
by zero to the floors at most a. -/
lemma exists_sectionPoint_heisenbergElem_eq (c : A)
    (t : ({k : 𝔰.BesselIndex // a + 1 ≤ floorOf k} → A) × skewAdjoint A) :
    ∃ μ : A, sectionPoint a c (heisenbergElem (T := T) a t) =
      c • (Pi.single (eStar a) 1 - inclMatrix A Subtype.val *ᵥ t.1 + μ • Pi.single (inl a) 1) := by
  rw [sectionPoint, heisenbergElem_inv, heisenbergElem_mulVec_single_eStar,
    mulVec_neg, ← sub_eq_add_neg]
  exact ⟨_, rfl⟩

section

omit [TopologicalSpace A] [MeasureSpace A] [Place A] [IsHermitianUnit T.splitGram]

/-- If n fixes the basis vectors of floor below a, the coordinates of floor below a of the vector
c n⁻¹ e*_a = `sectionPoint a c n` vanish. -/
lemma sectionPoint_apply_eq_zero_of_floorOf_lt {c : A} {n : T.G} {k : 𝔰.BesselIndex}
    (hn : n ∈ floorGroup a) (hk : floorOf k < a) : sectionPoint a c n k = 0 := by
  have h_ne : k ≠ eStar a := fun h ↦ by simp [h] at hk
  rw [sectionPoint, Pi.smul_apply, floorGroup_mulVec_apply (inv_mem hn) k hk (hk.trans a.isLt),
    Pi.single_eq_of_ne h_ne, smul_zero]

/-- Let the isometry n of the form `T` fix the basis vectors of floor below a (`floorGroup a`), and
let z be congruent to the point c n⁻¹ e*_a = `sectionPoint a c n` modulo the e_b with b < a
(`CongrBelow a`). If all entries of z have size j for the scale `S` (`S.vecsOfSize j`), then so
have those of the point, whose coordinates of floor below a vanish. -/
lemma Size.sectionPoint_mem_vecsOfSize {S : Size T} {c : A} {n : T.G} {z : 𝔰.BesselIndex → A}
    (hn : n ∈ floorGroup a) (hz : CongrBelow a (sectionPoint a c n) z)
    (h_size : z ∈ S.vecsOfSize j) : sectionPoint a c n ∈ S.vecsOfSize j := by
  intro k
  by_cases hk : a.val ≤ BesselIndex.level k
  · rw [← hz k hk]
    exact h_size k
  · have h_floor : floorOf k < a := by grind [floorOf_level_cases k]
    simp [sectionPoint_apply_eq_zero_of_floorOf_lt hn h_floor, S.zero_one_mem_ofSize]

open BesselIndex in
/-- Let p be a sequence of units and a < l. The Weyl element w_p = `weylElem l p` sends e_a to
p_a e*_a, so the coordinate of w_p v at e*_a (index `eStar a`) is p_a times the coordinate of v at
e_a (index `inl a`). -/
lemma weylElem_mulVec_eStar {l : ℕ} (ha : a < l) (v : 𝔰.BesselIndex → A) :
    ((weylElem l p : T.G).val.val *ᵥ v) (eStar a) = p a * v (inl a) := by
  simpa [weylElem, ha, level, a.isLt] using
    weylOn_mulVec_apply (T := T) (· < l) (fun k ↦ (p k : A)) v (eStar a)

open BesselIndex in
/-- For the Weyl element w_p = `weylElem (a + 1) p` of the first a + 1 hyperbolic pairs and an
isometry σ, the point (w_p σ)⁻¹ e_a of the orbit of e_a is (star p_a) σ⁻¹ e*_a. -/
lemma orbitPoint_weylElem_mul (σ : T.G) :
    orbitPoint a.castSucc (weylElem (a + 1) p * σ) =
      star (p a).val • σ⁻¹.val.val *ᵥ Pi.single (eStar a) 1 := by
  have h_weyl : orbitPoint a.castSucc (weylElem (a + 1) p : T.G) =
      star (p a).val • Pi.single (eStar a) 1 := by
    ext k
    simp [orbitPoint, weylElem, weylOn, level, Pi.single_apply]
  rw [orbitPoint_mul, h_weyl, mulVec_smul]

/-- For n in G^(a) = `floorGroup a`, ν in U_(<a) = `unipotentBelow a` and the Weyl element
w_p = `weylElem (a + 1) p`, the vector (w_p n ν)⁻¹ e_a is congruent to
(star p_a) n⁻¹ e*_a = `sectionPoint a (star p_a) n` modulo the e_b with b < a. -/
lemma congrBelow_sectionPoint_orbitPoint {n ν : T.G} (hn : n ∈ floorGroup a)
    (hν : ν ∈ unipotentBelow a) :
    CongrBelow a (sectionPoint a (star (p a).val) n)
      (orbitPoint a.castSucc (weylElem (a + 1) p * (n * ν))) := by
  have h_lift : orbitPoint a.castSucc (weylElem (a + 1) p * (n * ν)) =
      ν⁻¹.val.val *ᵥ sectionPoint a (star (p a).val) n := by
    simp [orbitPoint_weylElem_mul, sectionPoint, ← mulVec_mulVec, -mulVec_single, mulVec_smul]
  rw [h_lift]
  have h_orth (b : Fin 𝔰.ϱ) (hb : b.val < a.val) :
      sectionPoint a (star (p a).val) n (eStar b) = 0 :=
    sectionPoint_apply_eq_zero_of_floorOf_lt hn hb
  exact IsOrthogonalBelow.congrBelow_mulVec h_orth (inv_mem hν)

end

open BesselIndex in
/-- If ω and ω' are congruent modulo the e_b with b < l, where l ≤ ϱ, then they have the same
products with the basis vectors of X', the columns of `F.orthonormalPart`. -/
lemma CongrBelow.orthonormalPart_conjTranspose_mulVec_eq {l : ℕ} {ω ω' : 𝔰.BesselIndex → A}
    (h : CongrBelow l ω ω') (hl : l ≤ 𝔰.ϱ) :
    F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ ω' = F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ ω := by
  have h_middle (k : 𝔰.MiddleIndex) : ω' (inr (inl k)) = ω (inr (inl k)) :=
    h (inr (inl k)) (by simpa [level] using hl)
  ext i
  simp [-mulVec_mulVec, Shape.Form.splitGram, hyperbolicGram, fromBlocks_mulVec,
    mulVec_apply_eq_sum, h_middle]

/-- Let the head p of length a + 1 be adapted to the scale. Let y be in the box `F.boxSet`, n in the
Heisenberg group `floorUnipotent a` of floor a, and ν in U_(<a) = `unipotentBelow a`. Suppose w_p n
ν y is near at a + 1 (`F.IsNear`), that is, R^(a+1) w_p n ν y meets the box. Then the point (star
p_a) n⁻¹ e*_a, which lies in the section of the vectors v with ⟨e_a, v⟩ = star p_a, has size
`20 * 𝔰.n`: all its entries lie in `Γ.ofSize (20 * 𝔰.n)`. Here w_p = `weylElem (a + 1) p`,
R^(a+1) = `partialUnitriangularGroup (a + 1)`, and the point is `sectionPoint a (star p_a) n`. -/
lemma Gauge.sectionPoint_mem_vecsOfSize_of_isNear {y n ν : T.G} (hp : Γ.IsHead (a + 1) p)
    (hy : y ∈ F.boxSet) (hn : n ∈ floorUnipotent a) (hν : ν ∈ unipotentBelow a)
    (h_near : F.IsNear (a + 1) (weylElem (a + 1) p * (n * ν) * y)) :
    sectionPoint a (star (p a).val) n ∈ Γ.vecsOfSize (20 * 𝔰.n) := by
  -- For the head `star p`, `star (p a)` and `(n ν)⁻¹ e*_a` have size `10 * 𝔰.n`.
  obtain ⟨h_unit, -, h_col⟩ := head_entries_mem_ofSize Γ.hasMatrixSize_boxSet a.isLt
    (by simpa [IsNear, mul_assoc] using h_near)
    ⟨inv_mem (mul_mem (unipotentBelow_le_partialUnitriangularGroup hn.2)
      (unipotentBelow_le_partialUnitriangularGroup hν)), by simpa [← mul_assoc] using hy⟩
    hp.star_head .refl
  refine sectionPoint_mem_vecsOfSize hn.1 (congrBelow_sectionPoint_orbitPoint hn.1 hν) fun k ↦ ?_
  rw [orbitPoint_weylElem_mul, mulVec_single_one]
  exact mem_ofSize_mono (Γ.mul_mem_ofSize h_unit (h_col k))

/-- If φ is measurable and has integral at most B over the vectors of size j + 5 of X', then for a
unit c the integral of φ(y_X) for `heisenbergMeasure a` over the n for which
y = `sectionPoint a c n` has size j is at most |c⁻¹|^(r + 1/2) Λ^(j+3) Λ^(99 𝔰.n (j+7)) B. Here
y_X = `F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y` is the vector of the products of the basis vectors
of X' with y; |c⁻¹|^(r + 1/2) is `F.floorModulus a c⁻¹`, with |c| = `modulus c` and r the rank of
the vector part of the Heisenberg group of floor a; Λ = `Γ.loss`; and `𝔰.n` = ϱ + 1 is the number
of vectors in the frame (e_1, …, e_ϱ, z). -/
lemma Gauge.lintegral_indicator_sectionPoint_le {φ : (F.FreeIndex → A) → ℝ≥0∞} (c : Aˣ)
    (hB : ∫⁻ w : F.FreeIndex → A in Γ.vecsOfSize (j + 5), φ w ≤ B)
    (hφ : Measurable φ := by fun_prop) :
    ∫⁻ n : T.G, (Γ.vecsOfSize j).indicator
      (fun y ↦ φ (F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ y)) (sectionPoint a c.val n)
        ∂heisenbergMeasure a ≤
      1 * (F.floorModulus a c⁻¹ * (Γ.loss ^ (j + 3) * (Γ.loss ^ (99 * 𝔰.n * (j + 7)) * B))) := by
  -- Integrate over the Heisenberg group at the scale `-1 / c`.
  refine lintegral_heisenbergMeasure_le (j := j + 1) (-c)⁻¹
    (setLIntegral_orthonormalPart_le (.inl rfl) hB) (fun t h_ne ↦ ?_) (by simp [floorModulus])
  obtain ⟨μ, hμ⟩ := exists_sectionPoint_heisenbergElem_eq (T := T) c.val t
  have h_size : sectionPoint a c.val (heisenbergElem (T := T) a t) ∈ Γ.vecsOfSize j :=
    mem_of_indicator_ne_zero h_ne
  have hc : c.val ∈ Γ.ofSize j := by simpa [hμ, inclMatrix_val_mulVec] using h_size (eStar a)
  have h_coord :
      F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ sectionPoint a c.val (heisenbergElem (T := T) a t) =
        F.orthonormalPartᴴ *ᵥ T.splitGram *ᵥ (-c).val • inclMatrix A Subtype.val *ᵥ t.1 := by
    simp [hμ, mulVec_add, mulVec_sub, mulVec_smul, -mulVec_mulVec, mulVec_neg, splitGram_col,
      funext_iff]
  have h_short : (-c)⁻¹⁻¹.val • ((heisenbergElem (T := T) a t)⁻¹.val.val - 1) *ᵥ
      Pi.single (eStar a) 1 ∈ Γ.vecsOfSize (j + 1) := fun k ↦ by
    simpa [sectionPoint, mul_sub, neg_add_eq_sub] using sub_mem_ofSize
      (Γ.mul_mem_ofSize hc (HasMatrixSize.one (i := 0) k (eStar a))) (h_size k)
  refine ⟨⟨_, .refl _ _, h_short⟩, ?_⟩
  rw [indicator_of_mem h_size, h_coord, one_mul, inv_inv]

end New.Floors
