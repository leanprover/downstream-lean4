module

public import New.Spanning.Frames.RealPlaceGauge
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.StableDepth.RealPlace
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Lib.DiscreteSeries.Bruhat.SphereFibres -- shake: keep (needed public by an exposed definition)
import New.Spanning.Bessel.Basic

/-!
# Gauge estimates and depth at the complex place

Continuation of `New.Spanning.Frames.RealPlaceGauge`: sphere-density integral bounds, the
archimedean gauge `New.Floors.RealPlaceSizes.gauge`, stable products, and the depth at the
complex place.

## Main definitions and results

* `New.Floors.RealPlaceSizes.gauge`: the gauge at `ℂ`, with sizes in which volumes are bounded by
  powers of one constant.
* `New.Floors.lengthAt`, `New.Floors.inducedLength`, `New.Floors.realDepth`: the Euclidean length at
  a point of `G₁`, the induced length on a quotient along the frame, and the depth of a frame vector
  as the infimum of `|ζ|_g² + |ζ|_g'²` over its duals `ζ`.
* `New.Floors.RealPlaceSizes.stableProducts_eq`, `New.Floors.RealPlaceSizes.depth_eq`: the set `𝔡_a`
  (`New.Floors.PlaceData.stableProducts`) is a disc, and its inverse area
  `New.Floors.PlaceData.depth` is `New.Floors.realDepth` divided by `π`.
-/

@[expose] public section

noncomputable section

section RealPlaceDepth

namespace New.Floors

open MeasureTheory Measure Matrix Real Metric Fintype ENNReal RealPlace Sum Norms.L2Operator
  FloorGroups WithLp
attribute [local simp ←] ofReal_pow ofReal_mul ofReal_coe_nnreal dotProduct_mulVec
attribute [local simp] inclMatrix star_mulVec Size.vecsOfSize MeasureTheory.volume_pi_closedBall

open Fock Set ComplexOrder ProbabilityTheory Complex EuclideanSpace Size

variable {𝔰 : Shape} {ρ : ℝ} {s : ℕ} {b : ℝ} {L : ℝ} (hF : RealPlaceSizes 𝔰 ρ s b)

/-- For `0 < r`, the density `sphereDensity (s + 1) r / 2` times `(36 / r) ^ s` is at most
`4 * 3 ^ 144`: it is `π (36 π) ^ s / s!`, and `π ≤ 4` and `x ^ s / s! ≤ exp x`. -/
private lemma ofReal_sphereDensity_mul_inv_pow_le {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (sphereDensity (s + 1) r / 2) * (ENNReal.ofReal (r / 36))⁻¹ ^ s ≤
      ENNReal.ofReal (4 * 3 ^ 144) := by
  rw [← ofReal_inv_of_pos (by positivity), ← ofReal_pow (by positivity),
    ← ofReal_mul (by positivity)]
  apply ofReal_le_ofReal
  calc sphereDensity (s + 1) r / 2 * (r / 36)⁻¹ ^ s = π * ((π * 36) ^ s / s.factorial) := by
        simp only [sphereDensity, Nat.add_sub_cancel, inv_div, div_pow, mul_pow, pow_succ]
        field
    _ ≤ 4 * ((4 * 36) ^ s / s.factorial) := by gcongr <;> exact pi_le_four
    _ ≤ 4 * rexp (4 * 36) := by grw [pow_div_factorial_le_exp _ (by norm_num) s]
    _ = 4 * rexp 1 ^ 144 := by norm_num [exp_one_pow]
    _ ≤ 4 * 3 ^ 144 := by grw [exp_one_lt_three]

variable (s) in
/-- The integral of `(36 / r) ^ s` over `0 < r ≤ R` against the density
`sphereDensity (s + 1) r / 2 = π ^ (s + 1) r ^ s / s!` is at most `4 * 3 ^ 144 * R`. -/
lemma setLIntegral_inv_pow_sphereDensity_le (R : ℝ) :
    ∫⁻ r : ℝ in Iic R, (ENNReal.ofReal (r / 36))⁻¹ ^ s
        ∂(volume.restrict (Ioi 0)).withDensity
          (fun r : ℝ ↦ ENNReal.ofReal (sphereDensity (s + 1) r / 2)) ≤
      ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R := by
  have integrand_le (r : ℝ) (hr : 0 < r) : ENNReal.ofReal (sphereDensity (s + 1) r / 2) *
      (ENNReal.ofReal (r / 36))⁻¹ ^ s ≤ ENNReal.ofReal (4 * 3 ^ 144) :=
    ofReal_sphereDensity_mul_inv_pow_le hr
  rw [restrict_withDensity measurableSet_Iic, restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  calc _ ≤ ∫⁻ r : ℝ in Ioc 0 R, ENNReal.ofReal (sphereDensity (s + 1) r / 2) *
          (ENNReal.ofReal (r / 36))⁻¹ ^ s :=
        lintegral_withDensity_le_lintegral_mul _ (by fun_prop) _
    _ ≤ ∫⁻ _r : ℝ in Ioc 0 R, ENNReal.ofReal (4 * 3 ^ 144) :=
        setLIntegral_mono' measurableSet_Ioc fun r hr ↦ integrand_le r hr.1
    _ = ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]

/-- For `L ≥ 4`, `n ≥ 1`, and any natural number `j`,
`4 · 3 ^ 144 · L (L · L ^ j) ^ 2 · (π (L · L ^ j) ^ 2) ^ (3 n) ≤ (L ^ 2) ^ (99 n (j + 1))`. -/
private lemma sphereDensity_mul_complementaryBall_bound (h4 : 4 ≤ L)
    {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    4 * 3 ^ 144 * (L * (L * L ^ j) ^ 2) * (π * (L * L ^ j) ^ 2) ^ (3 * n) ≤
      (L ^ 2) ^ (99 * n * (j + 1)) := by
  have h3 : 3 ≤ L := by linarith
  have h_exp : 145 + (2 * j + 3) * (3 * n + 1) ≤ 2 * (99 * n * (j + 1)) := by
    have hj : j ≤ j * n := Nat.le_mul_of_pos_right j hn
    nlinarith only [hn, hj, Nat.zero_le (j * n)]
  calc 4 * 3 ^ 144 * (L * (L * L ^ j) ^ 2) * (π * (L * L ^ j) ^ 2) ^ (3 * n)
      ≤ L * L ^ 144 * (L * (L * L ^ j) ^ 2) * (L * (L * L ^ j) ^ 2) ^ (3 * n) := by
        gcongr
        exact pi_le_four.trans h4
    _ = L ^ (145 + (2 * j + 3) * (3 * n + 1)) := by ring
    _ ≤ L ^ (2 * (99 * n * (j + 1))) := pow_le_pow_right₀ (by linarith) h_exp
    _ = (L ^ 2) ^ (99 * n * (j + 1)) := pow_mul ..

/-- For a unitary matrix `Q` on `ι` and `D : Finset ι`, map `u : ι → ℂ` to
`(‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖, (Q.valᴴ *ᵥ u)|_{∉ D})`, where `O = Q.val.submatrix id (↑)` is the
matrix of the `D`-columns of `Q`. -/
private noncomputable def unitaryCoordMap {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : unitaryGroup ι ℂ) (D : Finset ι) (u : ι → ℂ) : ℝ × ({i : ι // i ∉ D} → ℂ) :=
  (‖star ((Q.val.submatrix id ((↑) : D → ι))ᴴ *ᵥ u) ⬝ᵥ
      (Q.val.submatrix id ((↑) : D → ι))ᴴ *ᵥ u‖,
    fun i ↦ (Q.valᴴ *ᵥ u) i)

/-- If `Q` is a unitary matrix on `ι` with `card ι ≤ L`, `D : Finset ι`, `0 ≤ M`, and `u : ι → ℂ`
has entries of modulus at most `M`, then `unitaryCoordMap Q D u` lies in
`Iic (L * (L * M) ^ 2) ×ˢ closedBall 0 (L * M)`. -/
private lemma unitary_coord_mem_Iic_prod_closedBall {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : unitaryGroup ι ℂ) (D : Finset ι) {M : ℝ} (hL : card ι ≤ L) (hM : 0 ≤ M)
    {u : ι → ℂ} (hu : ∀ i : ι, ‖u i‖ ≤ M) :
    unitaryCoordMap Q D u ∈
      Iic (L * (L * M) ^ 2) ×ˢ closedBall (0 : {i : ι // i ∉ D} → ℂ) (L * M) := by
  have hL_nonneg : 0 ≤ L := (Nat.cast_nonneg _).trans hL
  have coord_le (i : ι) : ‖(Q.valᴴ *ᵥ u) i‖ ≤ L * M := by
    grw [norm_unitary_conjTranspose_mulVec_le Q hu i, hL]
  refine ⟨?_, mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ coord_le i)⟩
  calc (unitaryCoordMap Q D u).1
      = ∑ i : D, ‖(Q.valᴴ *ᵥ u) i‖ ^ 2 := by
        dsimp only [unitaryCoordMap]
        rw [star_dotProduct_self_eq_norm_sq, norm_pow, norm_real, norm_norm, norm_sq_eq]
        rfl
    _ ≤ ∑ _i : D, (L * M) ^ 2 := by
        gcongr with i
        exact coord_le i
    _ = D.card * (L * M) ^ 2 := by simp
    _ ≤ L * (L * M) ^ 2 := by grw [D.card_le_univ, hL]

/-- Let `Q` be a unitary matrix and `O` the matrix of its columns in a set `D` of `s + 1` indices,
out of `s + 1 + 3 n ≤ L` (`n = 𝔰.n`). For every `j` the integral of `(36 / |Oᴴ u|²)^s`
over the `u` with entries of modulus at most `L^j` is at most `(L²)^(99 n (j+1))`. -/
private lemma setLIntegral_inv_normSq_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (Q : unitaryGroup ι ℂ) {D : Finset ι} (D_card : D.card = s + 1)
    (hcard : card ι = s + 1 + 3 * 𝔰.n) (hL : card ι ≤ L) (j : ℕ) :
    ∫⁻ u : ι → ℂ in {u : ι → ℂ | ∀ i : ι, ‖u i‖ ≤ L ^ j},
        (ENNReal.ofReal (‖star ((Q.val.submatrix id ((↑) : D → ι))ᴴ *ᵥ u) ⬝ᵥ
          (Q.val.submatrix id ((↑) : D → ι))ᴴ *ᵥ u‖ / 36))⁻¹ ^ s ≤
      (ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
  have hn : 1 ≤ 𝔰.n := by simp [Shape.n]
  have h_cols : (4 : ℝ) ≤ card ι := by
    exact_mod_cast (show 4 ≤ card ι by omega)
  have h4 : 4 ≤ L := h_cols.trans hL
  -- Pass to the basis `Q`; of the coordinates in `D` keep only `|Oᴴ u|²`, of law `μ`. The
  -- integral splits as a product.
  have : Nonempty D := (D.card_pos.1 (by lia)).coe_sort
  have hL_pos : 0 < L := by linarith
  let μ : Measure ℝ :=
    (volume.restrict (Ioi 0)).withDensity fun r ↦ ENNReal.ofReal (sphereDensity (s + 1) r / 2)
  let Φ : (ι → ℂ) → ℝ × ({i : ι // i ∉ D} → ℂ) := unitaryCoordMap Q D
  have hΦ : MeasurePreserving Φ volume (μ.prod volume) := by
    have h := measurePreserving_normSq_prod_compl Q D
    simp only [card_coe, D_card] at h
    exact h
  let R : ℝ := L * (L * L ^ j) ^ 2
  let B : Set ({i : ι // i ∉ D} → ℂ) := closedBall 0 (L * L ^ j)
  have box_subset : {u : ι → ℂ | ∀ i : ι, ‖u i‖ ≤ L ^ j} ⊆ Φ ⁻¹' Iic R ×ˢ B := fun _ hu ↦
    unitary_coord_mem_Iic_prod_closedBall Q D hL (by positivity) hu
  have hB : volume B = ENNReal.ofReal ((π * (L * L ^ j) ^ 2) ^ (3 * 𝔰.n)) := by
    have h_compl : card {i : ι // i ∉ D} = 3 * 𝔰.n := by simp [hcard, D_card]
    rw [New.volume_closedBall_pi_complex (by positivity), h_compl]
  calc
    _ ≤ ∫⁻ u in Φ ⁻¹' Iic R ×ˢ B, (ENNReal.ofReal ((Φ u).1 / 36))⁻¹ ^ s :=
      lintegral_mono_set box_subset
    _ = ∫⁻ p in Iic R ×ˢ B, (ENNReal.ofReal (p.1 / 36))⁻¹ ^ s ∂μ.prod volume :=
      hΦ.setLIntegral_comp_preimage (f := fun p ↦ (ENNReal.ofReal (p.1 / 36))⁻¹ ^ s)
        (measurableSet_Iic.prod measurableSet_closedBall) (by fun_prop)
    _ = (∫⁻ r in Iic R, (ENNReal.ofReal (r / 36))⁻¹ ^ s ∂μ) * volume B := by
      rw [← prod_restrict, lintegral_prod_symm _ (by fun_prop)]
      simp [Set.univ_inter]
    _ ≤ ENNReal.ofReal (4 * 3 ^ 144) * ENNReal.ofReal R * volume B := by
      grw [setLIntegral_inv_pow_sphereDensity_le]
    _ ≤ (ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
      rw [hB, ← ofReal_mul (by positivity), ← ofReal_mul (by positivity), ← ofReal_pow hL_pos.le,
        ← ofReal_pow (by positivity)]
      exact ofReal_le_ofReal (sphereDensity_mul_complementaryBall_bound h4 (Nat.succ_pos _) j)

/-- Let n = `𝔰.n` = ϱ + 1; the shape 𝔰 enters only through this number. Let C be a matrix with
s + 1 + 3 n ≤ L columns and rank at most 3 n. The kernel of C contains orthonormal
vectors, the columns of a matrix O, such that for every j the integral of (36 / |Oᴴ u|²)^s over the
u with entries of modulus at most L^j is at most (L²)^(99 n (j+1)). -/
lemma exists_orthonormal_ker_lintegral_le {m ι : Type}
    [Fintype m] [Fintype ι] [DecidableEq ι] (C : Matrix m ι ℂ)
    (hcard : card ι = s + 1 + 3 * 𝔰.n) (hrank : C.rank ≤ 3 * 𝔰.n) (hL : card ι ≤ L) :
    ∃ (D : Finset ι) (O : Matrix ι D ℂ),
      C * O = 0 ∧ Oᴴ * O = 1 ∧
      ∀ j : ℕ,
        ∫⁻ u : ι → ℂ in {u : ι → ℂ | ∀ i : ι, ‖u i‖ ≤ L ^ j},
            (ENNReal.ofReal (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ / 36))⁻¹ ^ s ≤
          (ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) := by
  -- The columns of `O` are `s + 1` columns of a unitary matrix `Q`.
  obtain ⟨Q, D, D_card, hCO⟩ : ∃ (Q : unitaryGroup ι ℂ) (D : Finset ι),
      D.card = s + 1 ∧ C * Q.val.submatrix id ((↑) : D → ι) = 0 :=
    exists_unitary_mul_submatrix_eq_zero C (by lia)
  set O : Matrix ι D ℂ := Q.val.submatrix id (↑)
  have hO : Oᴴ * O = 1 := by
    have hQ : Q.valᴴ * Q.val = 1 := Unitary.star_mul_self_of_mem Q.property
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hQ]
    exact submatrix_one _ Subtype.val_injective
  exact ⟨D, O, hCO, hO, fun j ↦ setLIntegral_inv_normSq_le Q D_card hcard hL j⟩

include hF in
/-- The box size `ρ` is at least 4, being at least 8 times the rank. -/
lemma RealPlaceSizes.four_le : 4 ≤ ρ := by
  have hr : (1 : ℝ) ≤ 𝔰.r := by exact_mod_cast card_pos_iff.2 ⟨𝔰.besselFrame 𝔰.top⟩
  linarith [hF.eight_mul_r_le_rho]

/-- Let `e = orthonormalPart` be the matrix whose columns are the free orthonormal basis vectors of
the place datum at `ℂ`, and let `g` be in the unitary group `G₁` of the form of matrix `J₁`. If `J₁`
fixes `g e w`, then `g e w` and `w` have the same Euclidean length. -/
lemma RealPlaceSizes.norm_sq_mulVec_of_fixed (g : 𝔰.G₁)
    (w : hF.complexData.FreeIndex → ℂ)
    (h_fix :
      𝔰.J₁ *ᵥ g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w =
        g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w) :
    ‖toLp 2 (g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w)‖ ^ 2 = ‖star w ⬝ᵥ w‖ := by
  set e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  have he : eᴴ * (𝔰.J₁ * e) = 1 := by
    ext
    simp [e, complexBasis, Matrix.mul_apply, splitGram, middleGram, Matrix.one_apply,
      PlaceData.freeIndex, Subtype.val_inj]
  calc ‖toLp 2 (g.val.val *ᵥ e *ᵥ w)‖ ^ 2
      = ‖star (g.val.val *ᵥ e *ᵥ w) ⬝ᵥ g.val.val *ᵥ e *ᵥ w‖ := by
        rw [star_dotProduct_self_eq_norm_sq, norm_pow, norm_real, norm_norm]
    _ = ‖star (g.val.val *ᵥ e *ᵥ w) ⬝ᵥ 𝔰.J₁ *ᵥ g.val.val *ᵥ e *ᵥ w‖ := by rw [h_fix]
    _ = ‖star (e *ᵥ w) ⬝ᵥ 𝔰.J₁ *ᵥ e *ᵥ w‖ := by rw [U.form_mulVec_mulVec]
    _ = ‖star w ⬝ᵥ w‖ := by simp [he]

/-- At a real place, with `⟨u, v⟩ = star u ⬝ᵥ J₁ v`, the numbers `⟨ω₁, ω'₁⟩ - ⟨ω₂, ω'₂⟩` for two
close pairs `(ω₁, ω₂)` and `(ω'₁, ω'₂)`, which form the set `productDifferences`, have modulus at
most `1`. -/
lemma RealPlaceSizes.norm_le_of_mem_productDifferences {c : ℂ}
    (hc : c ∈ hF.complexData.productDifferences) : ‖c‖ ≤ 1 := by
  obtain ⟨⟨ω₁, ω₂⟩, h_close, ⟨ω₁', ω₂'⟩, h_close', rfl⟩ := hc
  have form_le (u v : 𝔰.BesselIndex → ℂ) :
      ‖star u ⬝ᵥ 𝔰.J₁ *ᵥ v‖ ≤ (‖toLp 2 u‖ ^ 2 + ‖toLp 2 v‖ ^ 2) / 2 := by
    rw [dotProduct_comm]
    refine (norm_inner_J₁_le (v := toLp 2 u) (w := toLp 2 v)).trans ?_
    linarith only [two_mul_le_add_sq ‖toLp 2 u‖ ‖toLp 2 v‖]
  change ‖toLp 2 ω₁‖ ^ 2 + ‖toLp 2 ω₂‖ ^ 2 < 1 at h_close
  change ‖toLp 2 ω₁'‖ ^ 2 + ‖toLp 2 ω₂'‖ ^ 2 < 1 at h_close'
  simp only [complexData_levelUnit, inv_one, Units.val_one, one_mul]
  grw [norm_sub_le, form_le, form_le]
  linarith

/-- Assume the numerical hypotheses `hF`, and let `e = orthonormalPart` embed the span `X'` of the
free orthonormal basis vectors of the place datum at `ℂ` into the space. The common vectors are the
`w` in `X'` with `v w = 0` and `|x⁻¹ e w|² + |(x y)⁻¹ e w|² < 1`. Let the columns of `O` be
orthonormal, killed by `v`, and carried by `x⁻¹ e` and `(x y)⁻¹ e` into the space on which `J₁` is
the identity. If `r = |Oᴴ u|²` is not `0`, the products `⟨u, w⟩` with the common vectors `w` cover
the closed disc of radius `|Oᴴ u| / 2`. -/
lemma RealPlaceSizes.closedBall_subset_image_commonVectors
    {D : Type} [Fintype D] [DecidableEq D] {x y : 𝔰.G₁}
    {v : Matrix (Fin 𝔰.ϱ) hF.complexData.FreeIndex ℂ}
    {O : Matrix hF.complexData.FreeIndex D ℂ}
    (hO : Oᴴ * O = 1) (hv : v * O = 0)
    (h_fix : ∀ g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁), ∀ t : D → ℂ,
      𝔰.J₁ *ᵥ g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ O *ᵥ t =
        g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ O *ᵥ t)
    {u : hF.complexData.FreeIndex → ℂ} {r : ℂ} (hr : star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u = r)
    (hr_ne : r ≠ 0) :
    closedBall 0 (|√‖r‖| / 2) ⊆ (fun w : hF.complexData.FreeIndex → ℂ ↦ star u ⬝ᵥ w) ''
      hF.complexData.commonVectors x y v := by
  intro t ht
  rw [mem_closedBall_zero_iff] at ht
  set e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  -- The multiple `w` of `O Oᴴ u` with `⟨u, w⟩ = t` has length at most `1 / 2`.
  let w : hF.complexData.FreeIndex → ℂ := O *ᵥ (t / r) • Oᴴ *ᵥ u
  have h_adj (z : hF.complexData.FreeIndex → ℂ) (z' : D → ℂ) :
      star z ⬝ᵥ O *ᵥ z' = star (Oᴴ *ᵥ z) ⬝ᵥ z' := by
    rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]
  have h_prod : star u ⬝ᵥ w = t := by
    rw [h_adj, dotProduct_smul, hr, smul_eq_mul, div_mul_cancel₀ t hr_ne]
  have h_len : ‖star w ⬝ᵥ w‖ ≤ 4⁻¹ := by
    have h_back : Oᴴ *ᵥ w = (t / r) • Oᴴ *ᵥ u := by rw [mulVec_mulVec, hO, one_mulVec]
    have hr_pos : 0 < ‖r‖ := norm_pos_iff.2 hr_ne
    calc ‖star w ⬝ᵥ w‖ = ‖star (t / r) * t‖ := by
          rw [h_adj, h_back, star_smul, smul_dotProduct, ← h_adj, h_prod, smul_eq_mul]
      _ = ‖t‖ ^ 2 / ‖r‖ := by rw [norm_mul, norm_star, norm_div, div_mul_eq_mul_div, sq]
      _ ≤ (|√‖r‖| / 2) ^ 2 / ‖r‖ := by gcongr
      _ = 4⁻¹ := by
          rw [div_pow, sq_abs, sq_sqrt hr_pos.le]
          field
  refine ⟨w, ⟨by simp [w, hv], ?_⟩, h_prod⟩
  change ‖toLp 2 (x⁻¹.val.val *ᵥ e *ᵥ w)‖ ^ 2 + ‖toLp 2 ((x * y)⁻¹.val.val *ᵥ e *ᵥ w)‖ ^ 2 < 1
  rw [hF.norm_sq_mulVec_of_fixed _ w (h_fix _ (.inl rfl) _),
    hF.norm_sq_mulVec_of_fixed _ w (h_fix _ (.inr rfl) _)]
  linarith

/-- For `t > 0`, a set `W ⊆ ℂ` that contains the closed disc of radius `√t / 2` about `0` has
`(volume W)⁻¹` at most `36 / t`. -/
lemma inv_volume_le_of_closedBall_subset {W : Set ℂ} {t : ℝ} (ht : 0 < t)
    (hW : closedBall 0 (√t / 2) ⊆ W) : (volume W)⁻¹ ≤ (ENNReal.ofReal (t / 36))⁻¹ := by
  refine ENNReal.inv_le_inv.2 ?_
  calc ENNReal.ofReal (t / 36) ≤ ENNReal.ofReal (π * (√t / 2) ^ 2) := by
        rw [div_pow, sq_sqrt ht.le]
        exact ofReal_le_ofReal (by nlinarith [pi_gt_three])
    _ = volume (closedBall (0 : ℂ) (√t / 2)) :=
        (New.volume_closedBall_eq_ofReal_pi_mul_sq (by positivity)).symm
    _ ≤ volume W := measure_mono hW

/-- For `t > 0`, a subset of the disc of radius `2 / √t` in `ℂ` has area at most `36 / t`. -/
lemma volume_le_of_subset_closedBall {W : Set ℂ} {t : ℝ} (ht : 0 < t)
    (hW : W ⊆ closedBall 0 (2 / √t)) : volume W ≤ (ENNReal.ofReal (t / 36))⁻¹ := by
  calc volume W ≤ volume (closedBall (0 : ℂ) (2 / √t)) := measure_mono hW
    _ = ENNReal.ofReal (π * (2 / √t) ^ 2) :=
        New.volume_closedBall_eq_ofReal_pi_mul_sq (by positivity)
    _ = ENNReal.ofReal (4 * π / t) := by
        rw [div_pow, sq_sqrt ht.le]
        ring_nf
    _ ≤ ENNReal.ofReal (36 / t) := by
        gcongr
        linarith only [pi_le_four]
    _ = (ENNReal.ofReal (t / 36))⁻¹ := by
        rw [← ofReal_inv_of_pos (by positivity), inv_div]

/-- At `ℂ` the span `X'` of the free orthonormal basis vectors has rank `s + 1 + 3 n`. -/
lemma RealPlaceSizes.card_freeIndex_complexData :
    card hF.complexData.FreeIndex = s + 1 + 3 * 𝔰.n := by
  have h_block : hF.complexData.blockRank = 2 := rfl
  have h_index : card {i : 𝔰.κ // i ≠ 𝔰.k₀} = s + 3 * 𝔰.n + 5 := by simp [hF.k_eq]
  rw [card_fin, h_block, h_index]
  lia

/-- For the place datum `hF.complexData` at `ℂ`, the number of indices in `FreeIndex` (the
orthonormal basis vectors left when two blocks are set aside) is at most the box radius `ρ`. -/
lemma RealPlaceSizes.card_freeIndex_complexData_le :
    card hF.complexData.FreeIndex ≤ ρ := by
  have k_le_r : 𝔰.k ≤ 𝔰.r := by
    simp only [Shape.r, card_sum]
    lia
  have card_le_r : card hF.complexData.FreeIndex ≤ 8 * 𝔰.r := by
    linarith [hF.card_freeIndex_complexData, hF.k_eq]
  exact le_trans (mod_cast card_le_r) hF.eight_mul_r_le_rho

/-- Assume the numerical hypotheses `hF`. Let `e = orthonormalPart` embed the span `X'` of the free
orthonormal basis vectors (`FreeIndex`) of the place datum `complexData` at `ℂ` into the space. Let
`x` and `y` be in `G₁`, and let `v` be a matrix whose number of rows is at most `𝔰.n`. Then there is
a matrix `C` of rank at most `3 * 𝔰.n` such that every `w` in `X'` with `C w = 0` has `v w = 0`.
Such a `w` also has `J₁ g e w = g e w` for `g = x⁻¹` and `g = (x y)⁻¹`. -/
lemma RealPlaceSizes.exists_rank_le_and_fixed_of_mulVec_eq_zero
    (x y : 𝔰.G₁) {m : Type} [Fintype m] (v : Matrix m hF.complexData.FreeIndex ℂ)
    (hm : card m ≤ 𝔰.n) :
    ∃ C : Matrix (m ⊕ (Fin 𝔰.ϱ ⊕ Unit) ⊕ Fin 𝔰.ϱ ⊕ Unit) hF.complexData.FreeIndex ℂ,
      C.rank ≤ 3 * 𝔰.n ∧
      ∀ w : hF.complexData.FreeIndex → ℂ, C *ᵥ w = 0 →
        v *ᵥ w = 0 ∧
        ∀ g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁),
          𝔰.J₁ *ᵥ g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w =
            g.val.val *ᵥ hF.complexData.orthonormalPart *ᵥ w := by
  -- The `n` rows of `N` cut out the space on which `J₁` is the identity.
  let N : Matrix (Fin 𝔰.ϱ ⊕ Unit) 𝔰.BesselIndex ℂ :=
    ((1 - 𝔰.J₁) * 𝔰.frameCols)ᴴ.submatrix (Sum.elim Fin.castSucc (fun _ ↦ Fin.last _)) id
  let e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  have hN (u : 𝔰.BesselIndex → ℂ) (hu : N *ᵥ u = 0) : 𝔰.J₁ *ᵥ u = u := by
    apply RealPlace.J₁_mulVec_eq_self
    exact funext (Fin.lastCases (congrFun hu (inr ())) fun a ↦ congrFun hu (inl a))
  refine ⟨fromRows v (fromRows (N * x⁻¹.val.val * e) (N * (x * y)⁻¹.val.val * e)), ?_,
    fun w hw ↦ ?_⟩
  · grw [rank_le_card_height]
    simp only [card_sum, card_fin, card_unit]
    lia
  · obtain ⟨hv, hx, hxy⟩ : v *ᵥ w = 0 ∧ N *ᵥ x⁻¹.val.val *ᵥ e *ᵥ w = 0 ∧
        N *ᵥ (x * y)⁻¹.val.val *ᵥ e *ᵥ w = 0 := by
      simpa only [fromRows_mulVec, ← mulVec_mulVec, funext_iff, Sum.forall, elim_inl, elim_inr,
        Pi.zero_apply] using hw
    refine ⟨hv, ?_⟩
    rintro g (rfl | rfl)
    exacts [hN _ hx, hN _ hxy]

/-- For `t > 0` and any set `W` of vectors whose image under `w ↦ star u ⬝ᵥ w` contains the closed
disc of radius `√t / 2`, the set of scalars `c` such that `star (c • u) ⬝ᵥ w` lies in
`hF.complexData.productDifferences` for every `w ∈ W` has area at most `36 / t`: testing `c` on a
vector `w ∈ W` with `star u ⬝ᵥ w = √t / 2` forces `‖c‖ ≤ 2 / √t`. -/
private lemma RealPlaceSizes.volume_le_of_closedBall_subset
    {W : Set (hF.complexData.FreeIndex → ℂ)} {u : hF.complexData.FreeIndex → ℂ} {t : ℝ} (ht : 0 < t)
    (h_disc : closedBall 0 (√t / 2) ⊆ (fun w ↦ star u ⬝ᵥ w) '' W) :
    volume {c : ℂ | ∀ w ∈ W, star (c • u) ⬝ᵥ w ∈ hF.complexData.productDifferences} ≤
      (ENNReal.ofReal (t / 36))⁻¹ := by
  refine volume_le_of_subset_closedBall ht fun c hc ↦ ?_
  -- Test `c` on a vector `w ∈ W` whose product with `u` is `√t / 2`.
  obtain ⟨w, hw, hw_eq⟩ : ∃ w ∈ W, star u ⬝ᵥ w = √t / 2 := h_disc (by simp [abs_of_nonneg])
  have h_test : ‖c‖ * (√t / 2) ≤ 1 := by
    simpa [hw_eq, abs_of_nonneg] using hF.norm_le_of_mem_productDifferences (hc w hw)
  rw [mem_closedBall_zero_iff, le_div_iff₀ (sqrt_pos.2 ht)]
  linarith

/-- Let `L ≥ ρ`, and let `S` be the size in which size `j` means modulus at most `L ^ j`. Let
`W = commonVectors x y v` be the set of the `w` with `v w = 0` and `|x⁻¹ w|² + |(x y)⁻¹ w|² < 1`.
Then some measurable `φ` is a common bound for `W` with constant `L²`: `φ u` bounds the inverse area
of `⟨u, W⟩` and the area of the numbers `c` with `⟨c u, W⟩` inside `productDifferences`, a subset of
the unit disc, and the integral of `φ ^ volumeExponent` over the vectors of size `j` is at most
`(L²) ^ (99 n (j + 1))`. -/
lemma RealPlaceSizes.exists_isCommonBound (hρ : ρ ≤ L)
    {S : Size (𝔰.middleGram (1 : ℂ))} (hS : ∀ j : ℕ, S.ofSize j = {c : ℂ | ‖c‖ ≤ L ^ j})
    (x y : 𝔰.G₁) (v : Matrix (Fin 𝔰.ϱ) hF.complexData.FreeIndex ℂ) :
    ∃ φ : (hF.complexData.FreeIndex → ℂ) → ℝ≥0∞, hF.complexData.IsCommonBound S
      (ENNReal.ofReal L ^ 2) (hF.complexData.commonVectors x y v) φ := by
  -- At most `3 n` linear conditions on `w` give `v w = 0` and put `x⁻¹ w` and `(x y)⁻¹ w` into the
  -- space on which `J₁` is the identity; the columns of `O` are orthonormal solutions, and
  -- `φ u = 36 / |Oᴴ u|²`.
  let e : Matrix 𝔰.BesselIndex hF.complexData.FreeIndex ℂ := hF.complexData.orthonormalPart
  obtain ⟨C, rank_le, hC⟩ :
      ∃ C : Matrix (Fin 𝔰.ϱ ⊕ (Fin 𝔰.ϱ ⊕ Unit) ⊕ Fin 𝔰.ϱ ⊕ Unit) hF.complexData.FreeIndex ℂ,
        C.rank ≤ 3 * 𝔰.n ∧ ∀ w : hF.complexData.FreeIndex → ℂ, C *ᵥ w = 0 →
          v *ᵥ w = 0 ∧ ∀ g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁),
            𝔰.J₁ *ᵥ g.val.val *ᵥ e *ᵥ w = g.val.val *ᵥ e *ᵥ w :=
    hF.exists_rank_le_and_fixed_of_mulVec_eq_zero x y v (by simp)
  have exponent_eq : hF.complexData.volumeExponent = s := by
    rw [PlaceData.volumeExponent, hF.card_freeIndex_complexData]
    lia
  obtain ⟨D, O, hCO, hO, h_int⟩ :
      ∃ (D : Finset hF.complexData.FreeIndex) (O : Matrix hF.complexData.FreeIndex D ℂ),
        C * O = 0 ∧ Oᴴ * O = 1 ∧ ∀ j : ℕ,
          ∫⁻ u in {u | ∀ i, ‖u i‖ ≤ L ^ j},
              (ENNReal.ofReal (‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖ / 36))⁻¹ ^ s ≤
            (ENNReal.ofReal L ^ 2) ^ (99 * 𝔰.n * (j + 1)) :=
    exists_orthonormal_ker_lintegral_le C hF.card_freeIndex_complexData
      rank_le (hF.card_freeIndex_complexData_le.trans hρ)
  have h_ker (t : D → ℂ) : C *ᵥ O *ᵥ t = 0 := by rw [mulVec_mulVec, hCO, zero_mulVec]
  have hv : v * O = 0 := Matrix.ext_iff_mulVec.2 fun t ↦ by
    rw [← mulVec_mulVec, (hC _ (h_ker t)).1, zero_mulVec]
  have h_fix (g : 𝔰.G₁) (hg : g ∈ ({x⁻¹, (x * y)⁻¹} : Set 𝔰.G₁)) (t : D → ℂ) :
      𝔰.J₁ *ᵥ g.val.val *ᵥ e *ᵥ O *ᵥ t = g.val.val *ᵥ e *ᵥ O *ᵥ t :=
    (hC _ (h_ker t)).2 g hg
  let q (u : hF.complexData.FreeIndex → ℂ) : ℝ := ‖star (Oᴴ *ᵥ u) ⬝ᵥ Oᴴ *ᵥ u‖
  have h_disc (u : hF.complexData.FreeIndex → ℂ) (hu : 0 < q u) : closedBall 0 (√(q u) / 2) ⊆
      (fun w ↦ star u ⬝ᵥ w) '' hF.complexData.commonVectors x y v := by
    rw [← abs_of_nonneg (sqrt_nonneg (q u))]
    exact hF.closedBall_subset_image_commonVectors hO hv h_fix rfl (norm_pos_iff.1 hu)
  refine ⟨fun u ↦ (ENNReal.ofReal (q u / 36))⁻¹,
    { measurable := by fun_prop
      inv_volume_le u := ?_
      volume_le u := ?_
      lintegral_le j := by simpa only [vecsOfSize, hS, mem_ofPred_eq, exponent_eq] using h_int j }⟩
  · obtain h_zero | h_pos : 0 = q u ∨ 0 < q u := (norm_nonneg _).eq_or_lt
    · simp [← h_zero]
    · exact inv_volume_le_of_closedBall_subset h_pos (h_disc u h_pos)
  · obtain h_zero | h_pos : 0 = q u ∨ 0 < q u := (norm_nonneg _).eq_or_lt
    · simp [← h_zero]
    · exact hF.volume_le_of_closedBall_subset h_pos (h_disc u h_pos)

/-- A vector of `𝔰.BesselIndex → ℂ` with entries of modulus at most `R` has squared Euclidean length
at most `r R²`, where `r` is the rank. -/
lemma norm_toLp_sq_le {R : ℝ} {ω : 𝔰.BesselIndex → ℂ} (hω : ∀ k : 𝔰.BesselIndex, ‖ω k‖ ≤ R) :
    ‖toLp 2 ω‖ ^ 2 ≤ 𝔰.r * R ^ 2 := by
  calc ‖toLp 2 ω‖ ^ 2 = ∑ k : 𝔰.BesselIndex, ‖ω k‖ ^ 2 := norm_sq_eq _
    _ ≤ ∑ _k : 𝔰.BesselIndex, R ^ 2 := by
        gcongr with k
        exact hω k
    _ = 𝔰.r * R ^ 2 := by simp

/-- Assume the numerical hypotheses `hF` and `ρ ≤ L`. Take two vectors `ω₁`, `ω₂` indexed by
`𝔰.BesselIndex` whose entries have modulus at most `L ^ i`. Dividing both by `L ^ (i + 2)` gives a
pair in `closePairs` of the place datum `complexData` at ℂ. -/
lemma RealPlaceSizes.smul_mem_closePairs (hρ : ρ ≤ L) {i : ℕ}
    {ω₁ ω₂ : 𝔰.BesselIndex → ℂ}
    (h₁ : ∀ k : 𝔰.BesselIndex, ‖ω₁ k‖ ≤ L ^ i) (h₂ : ∀ k : 𝔰.BesselIndex, ‖ω₂ k‖ ≤ L ^ i) :
    (((L : ℂ) ^ (i + 2))⁻¹ • ω₁, ((L : ℂ) ^ (i + 2))⁻¹ • ω₂) ∈ hF.complexData.closePairs := by
  have h4 : 4 ≤ L := hF.four_le.trans hρ
  have hr : 8 * 𝔰.r ≤ L := hF.eight_mul_r_le_rho.trans hρ
  have entry_le {ω : 𝔰.BesselIndex → ℂ} (hω : ∀ k : 𝔰.BesselIndex, ‖ω k‖ ≤ L ^ i)
      (k : 𝔰.BesselIndex) : ‖(((L : ℂ) ^ (i + 2))⁻¹ • ω) k‖ ≤ (L ^ 2)⁻¹ := by
    rw [Pi.smul_apply, norm_smul, norm_inv, norm_pow, Complex.norm_of_nonneg (by linarith)]
    grw [hω k]
    field_simp
    rw [pow_add]
  change ‖toLp 2 (((L : ℂ) ^ (i + 2))⁻¹ • ω₁)‖ ^ 2 + ‖toLp 2 (((L : ℂ) ^ (i + 2))⁻¹ • ω₂)‖ ^ 2 < 1
  calc _ ≤ 𝔰.r * (L ^ 2)⁻¹ ^ 2 + 𝔰.r * (L ^ 2)⁻¹ ^ 2 :=
        add_le_add (norm_toLp_sq_le (entry_le h₁)) (norm_toLp_sq_le (entry_le h₂))
    _ = 2 * 𝔰.r / L ^ 4 := by ring
    _ < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [le_self_pow₀ (a := L) (by linarith) four_ne_zero]

/-- For `L ≥ 4`, the volume of `ℂ²` disintegrates along the quadratic form into an s-finite kernel
whose mass on the box of side `L ^ j` is at most `(L ^ 2) ^ (2 * (j + 1))`: the sphere density at
radius `L ^ j` is `4 π² L ^ (2 j)`, and `4 π² ≤ L ^ 4` for `L ≥ 4`. -/
lemma exists_blockKernel_complex (h4 : 4 ≤ L) :
    ∃ l : Kernel (skewAdjoint ℂ) (Fin 2 → ℂ),
      IsSFiniteKernel l ∧
      complexPlace.IsDisintegration volume (1 : Matrix (Fin 2) (Fin 2) ℂ) l ∧
      ∀ (β : skewAdjoint ℂ) (j : ℕ),
        l β {w : Fin 2 → ℂ | ∀ i : Fin 2, ‖w i‖ ≤ L ^ j} ≤
          (ENNReal.ofReal L ^ 2) ^ (2 * (j + 1)) := by
  obtain ⟨l, h_finite, h_dis, h_mass⟩ :=
    exists_isDisintegration_le_sphereDensity (κ := Fin 2) (by simp)
  refine ⟨l, h_finite, h_dis, fun β j ↦ (h_mass β (L ^ j)).trans ?_⟩
  have h_one : 1 ≤ L ^ j := one_le_pow₀ (by linarith)
  have h_sphere : sphereDensity 2 (2 * (L ^ j) ^ 2) ≤ (L ^ 2) ^ (2 * (j + 1)) :=
    calc sphereDensity 2 (2 * (L ^ j) ^ 2) = 4 * π ^ 2 * (L ^ j) ^ 2 := by
          simp only [sphereDensity]
          norm_num
          ring
      _ ≤ L ^ 2 * L ^ 2 * (L ^ j) ^ 4 := by
          gcongr
          exacts [by nlinarith, pi_le_four.trans h4, by norm_num]
      _ = (L ^ 2) ^ (2 * (j + 1)) := by ring
  rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow (by positivity)]
  exact ENNReal.ofReal_le_ofReal h_sphere

/-- The gauge of scale `L ≥ ρ` for the place datum at `ℂ`: a number has size `j` if its modulus is
at most `L ^ j`, and the constant whose powers bound moduli and volumes is the field `loss`, equal
to `L²`. -/
def RealPlaceSizes.gauge (hρ : ρ ≤ L := by rfl) : Gauge hF.complexData := by
  obtain ⟨hk, hr, h4⟩ := hF.k_eq, hF.eight_mul_r_le_rho, hF.four_le.trans hρ
  have hscale : (𝔰.r : ℝ) + 1 ≤ L := by linarith
  have hgram (a b : 𝔰.BesselIndex) : ‖(𝔰.middleGram (1 : ℂ)).splitGram a b‖ ≤ L :=
    (entry_norm_bound_of_unitary IsHermitianInvolution.mem_unitary a b).trans (by linarith)
  exact
    { toSize := Size.ofGramSize (TauCeti.GramSize.ofNorm L hscale hgram
        (by simpa only [inv_eq_left_inv IsHermitianInvolution.mul_self] using hgram))
        (fun j ↦ {x : ℂ | ‖x‖ ≤ L ^ j})
        (funext fun _ ↦ Set.ext fun _ ↦ TauCeti.GramSize.mem_ofNorm_ofSize)
      loss := .ofReal L ^ 2
      isCompact_ofSize _ := by simpa [closedBall] using isCompact_closedBall (0 : ℂ) _
      two_le_loss := by
        simp (disch := positivity)
        bound [sq_nonneg (L - 1)]
      loss_ne_top := by simp
      pairs_le := by simp
      one_le_kernelBound := by simpa [abs_of_pos pi_pos] using by linarith [two_le_pi]
      levelUnit_mem_ofSize := by simpa using by linarith
      hasMatrixSize_basisMatrix := by
        simp [HasMatrixSize, apply_ite, complexBasis, Pi.single_apply, Matrix.one_apply]
        grind [norm_add_le, norm_one, norm_I]
      traceOne_div_mem_ofSize := by
        simp
        linarith
      hasMatrixSize_boxSet := by
        simp +contextual [HasMatrixSize, (norm_apply_le_l2_opNorm ..).trans, hρ.trans']
      mem_vecsOfSize_of_mem_closePairs ω₁ ω₂ h_close := by
        have h_entry (k : 𝔰.BesselIndex) : ‖ω₁ k‖ ≤ 1 ∧ ‖ω₂ k‖ ≤ 1 :=
          norm_apply_le_one_of_sq_add_sq_lt_one h_close k
        refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
        · simpa using (h_entry k).1.trans (by linarith)
        · simpa using (norm_sub_le_of_le (h_entry k).1 (h_entry k).2).trans (by linarith)
      exists_unit_smul_mem_closePairs i _ :=
        ⟨(Units.mk0 ((L : ℂ) ^ (i + 2)) (by simpa using by linarith))⁻¹,
          by simp [abs_of_nonneg, h4.trans'],
          fun _ h₁ _ h₂ ↦ hF.smul_mem_closePairs hρ h₁ h₂⟩
      modulus_le := by
        simp (disch := positivity) [← ofReal_norm, pow_right_comm]
        bound
      volume_ofSize_le := by
        simp (disch := positivity) [← mem_closedBall_zero_iff, -mem_closedBall]
        grw [pi_le_four, h4]
        ring_nf
        bound
      two_mul_blockRank_le := by simp [hk, PlaceData.blockRank]
      exists_blockKernel := exists_blockKernel_complex h4
      exists_commonBound x _ y _ := hF.exists_isCommonBound hρ (fun _ ↦ rfl) x y }

/-! ### Lengths and the depth at the complex place -/

/-- The length of the vector y at the point g: the Euclidean length of g⁻¹ y. -/
abbrev lengthAt (g : 𝔰.G₁) (y : 𝔰.BesselIndex → ℂ) : ℝ := TauCeti.lengthAt g.val y

/-- The length at the point g of the class of y modulo the e_b, b < l: the infimum of the lengths
at g of its lifts. -/
def inducedLength (g : 𝔰.G₁) (l : ℕ) (y : 𝔰.BesselIndex → ℂ) : ℝ :=
  ⨅ y' : {y' : 𝔰.BesselIndex → ℂ // CongrBelow l y y'}, lengthAt g y'

/-- The depth of e_a at the points g and g': the infimum of |ζ|_g² + |ζ|_g'², for the lengths
`inducedLength` modulo the e_b, b < a, over the ζ orthogonal to these e_b with ⟨e_a, ζ⟩ = 1. The
product ⟨e_a, ζ⟩ is the coordinate of ζ at e*_a. -/
def realDepth (a : Fin 𝔰.ϱ) (g g' : 𝔰.G₁) : ℝ :=
  ⨅ ζ : {ζ : 𝔰.BesselIndex → ℂ // IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1},
    inducedLength g a ζ ^ 2 + inducedLength g' a ζ ^ 2

section Depth

variable {a : Fin 𝔰.ϱ} {g g' : 𝔰.G₁} {l : ℕ} {y : 𝔰.BesselIndex → ℂ} {t : ℝ}

open TauCeti (lengthAt_nonneg)

/-- Homogeneity of gauge length under complex scalar multiplication. -/
lemma lengthAt_smul (c : ℂ) : lengthAt g (c • y) = ‖c‖ * lengthAt g y :=
  TauCeti.lengthAt_smul c

/-- The length of the class of `y` modulo the `e_b`, `b < l`, is nonnegative. -/
lemma inducedLength_nonneg : 0 ≤ inducedLength g l y := Real.iInf_nonneg fun _ ↦ lengthAt_nonneg

/-- The depth of `e_a` at `g` and `g'` is nonnegative. -/
lemma realDepth_nonneg : 0 ≤ realDepth a g g' := Real.iInf_nonneg fun _ ↦ by positivity

/-- The squared induced length of y at g is below t exactly if some lift y' of its class modulo the
e_b, b < l, has squared length below t at g. -/
lemma inducedLength_sq_lt_iff :
    inducedLength g l y ^ 2 < t ↔
      ∃ y' : 𝔰.BesselIndex → ℂ, CongrBelow l y y' ∧ lengthAt g y' ^ 2 < t := by
  have : Nonempty {y' : 𝔰.BesselIndex → ℂ // CongrBelow l y y'} := ⟨y, .refl l y⟩
  rw [← lt_sqrt inducedLength_nonneg, inducedLength,
    ciInf_lt_iff ⟨0, forall_mem_range.2 fun _ ↦ lengthAt_nonneg⟩]
  simp [lt_sqrt lengthAt_nonneg]

/-- The depth of the basis vector e_a at the points g and g' is below t exactly if there are a
vector ζ orthogonal to the e_b, b < a, with ⟨e_a, ζ⟩ = 1 and a vector ζ' congruent to ζ modulo these
e_b such that |g⁻¹ ζ|² + |g'⁻¹ ζ'|² < t in the Euclidean length. -/
lemma realDepth_lt_iff :
    realDepth a g g' < t ↔
      ∃ ζ ζ' : 𝔰.BesselIndex → ℂ, IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1 ∧ CongrBelow a ζ ζ' ∧
        lengthAt g ζ ^ 2 + lengthAt g' ζ' ^ 2 < t := by
  have : Nonempty {ζ : 𝔰.BesselIndex → ℂ // IsOrthogonalBelow a ζ ∧ ζ (eStar a) = 1} :=
    ⟨Pi.single (eStar a) 1, fun b hb ↦ by simp [Fin.ne_of_lt hb], by simp⟩
  rw [realDepth, ciInf_lt_iff ⟨0, forall_mem_range.2 fun _ ↦ by positivity⟩]
  constructor
  · -- Choose a lift `ζ₁` at `g`, then a lift `ζ₂` at `g'`.
    rintro ⟨⟨ζ, h_orth, h_one⟩, h_lt⟩
    obtain ⟨ζ₁, h₁, h_lt₁⟩ := inducedLength_sq_lt_iff.1 (lt_sub_iff_add_lt.2 h_lt)
    obtain ⟨ζ₂, h₂, h_lt₂⟩ := inducedLength_sq_lt_iff.1 (lt_sub_comm.1 h_lt₁)
    exact ⟨ζ₁, ζ₂, h_orth.of_congrBelow h₁ a.isLt.le, (h₁.apply_eStar a.isLt.le a).trans h_one,
      h₁.symm.trans h₂, lt_sub_iff_add_lt'.1 h_lt₂⟩
  · rintro ⟨ζ, ζ', h_orth, h_one, h_congr, h_lt⟩
    have h_lt₂ := inducedLength_sq_lt_iff.2 ⟨ζ', h_congr, lt_sub_iff_add_lt'.2 h_lt⟩
    exact ⟨⟨ζ, h_orth, h_one⟩,
      lt_sub_iff_add_lt.1 (inducedLength_sq_lt_iff.2 ⟨ζ, .refl a ζ, lt_sub_comm.1 h_lt₂⟩)⟩

/-- At ℂ a number c lies in `stableProducts a x y` exactly if c = ⟨e_a, ω⟩ for a vector ω orthogonal
to the e_b, b < a, whose class modulo these e_b has a lift ω' with |ω|_x² + |ω'|_{x y}² < 1. -/
lemma RealPlaceSizes.mem_stableProducts_iff {x y : 𝔰.G₁}
    {c : ℂ} :
    c ∈ hF.complexData.stableProducts a x y ↔
      ∃ ω ω' : 𝔰.BesselIndex → ℂ, IsOrthogonalBelow a ω ∧ ω (eStar a) = c ∧ CongrBelow a ω ω' ∧
        lengthAt x ω ^ 2 + lengthAt (x * y) ω' ^ 2 < 1 := by
  simp only [PlaceData.stableProducts, PlaceData.IsStable, complexData_closePairs, lengthAt,
    TauCeti.lengthAt_def, mem_image, mem_ofPred_eq]
  tauto

variable (a) in
/-- Assume the numerical hypotheses `hF`. For the place datum `complexData` at ℂ, the set
`stableProducts a x y` of products with e_a (see `mem_stableProducts_iff`) is the disc of the c ∈ ℂ
with ‖c‖² d < 1. Here d = `realDepth a x (x * y)` is the depth of e_a at the points x and x y. -/
lemma RealPlaceSizes.stableProducts_eq (x y : 𝔰.G₁) :
    hF.complexData.stableProducts a x y = {c : ℂ | ‖c‖ ^ 2 * realDepth a x (x * y) < 1} := by
  -- For c ≠ 0 write ω = c ζ with ⟨e_a, ζ⟩ = 1; the bound 1 on the squared lengths becomes 1 / |c|².
  ext c
  rw [hF.mem_stableProducts_iff, mem_ofPred_eq]
  obtain rfl | hc := eq_or_ne c 0
  · exact iff_of_true ⟨0, 0, fun _ _ ↦ rfl, rfl, .refl a 0, by simp [lengthAt]⟩ (by simp)
  have hc_pos : 0 < ‖c‖ ^ 2 := by positivity
  rw [← lt_div_iff₀' hc_pos, realDepth_lt_iff]
  constructor
  · rintro ⟨ω, ω', h_orth, h_val, h_congr, h_lt⟩
    refine ⟨c⁻¹ • ω, c⁻¹ • ω', h_orth.smul _, by simp [h_val, hc], h_congr.smul _, ?_⟩
    rw [lengthAt_smul, lengthAt_smul, lt_div_iff₀' hc_pos, norm_inv]
    field_simp
    exact h_lt
  · rintro ⟨ζ, ζ', h_orth, h_val, h_congr, h_lt⟩
    refine ⟨c • ζ, c • ζ', h_orth.smul _, by simp [h_val], h_congr.smul _, ?_⟩
    rwa [lengthAt_smul, lengthAt_smul, mul_pow, mul_pow, ← mul_add, ← lt_div_iff₀' hc_pos]

variable (a) in
/-- At ℂ the depth `PlaceData.depth a x y`, the inverse area of the set `stableProducts a x y`, is
the depth `realDepth` of e_a at the points x and x y, divided by π. -/
lemma RealPlaceSizes.depth_eq (x y : 𝔰.G₁) :
    hF.complexData.depth a x y = ENNReal.ofReal (realDepth a x (x * y) / π) := by
  rw [PlaceData.depth, hF.stableProducts_eq]
  set d : ℝ := realDepth a x (x * y)
  obtain h_zero | h_pos : 0 = d ∨ 0 < d :=
    (realDepth_nonneg (a := a) (g := x) (g' := x * y)).eq_or_lt
  · simp [← h_zero]
  have h_ball : {c : ℂ | ‖c‖ ^ 2 * d < 1} = ball 0 √(1 / d) := by
    ext c
    rw [mem_ball_zero_iff, lt_sqrt (norm_nonneg c), lt_div_iff₀ h_pos, mem_ofPred_eq]
  have h_area : volume (ball (0 : ℂ) √(1 / d)) = ENNReal.ofReal (π / d) := by
    rw [← addHaar_closedBall_eq_addHaar_ball,
      New.volume_closedBall_eq_ofReal_pi_mul_sq (sqrt_nonneg _),
      sq_sqrt (by positivity), mul_one_div]
  rw [h_ball, h_area, ← ofReal_inv_of_pos (by positivity), inv_div]

end Depth

end New.Floors

end RealPlaceDepth

end
