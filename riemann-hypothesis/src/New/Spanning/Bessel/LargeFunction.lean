module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Lib.GLn.SchurModule.Basic
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import New.Appendix.DiscreteSeries.PositionGroup
public import New.Spanning.Bessel.Average
public import New.Spanning.Bessel.Basic
import Lib.DiscreteSeries.Bessel.SchurBound
import Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure
import Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Lib.DiscreteSeries.FlenstedJensen.SquareIntegrability
import Lib.DiscreteSeries.Haar.TotalMass
import New.Appendix.DiscreteSeries.StationaryPosition

/-!
# Bessel systems of discrete series type and a Bessel function large at a point

Given a unitary frame that diagonalises the form `New.Shape.J₁`,
`New.Filling.IsDiscreteSeriesBessel` ties an abstract Bessel system `New.BesselSystem` to a discrete
series parameter `l` and a weight `kw` of the subgroup `H = U(X₀)`. Let `𝖴` be the unipotent group
`New.Shape.Form.besselU` and let `R = 𝖴 H` be the Bessel group, realised as the subgroup
`New.Shape.besselGraph` of `G₁ × H`. There is a point `x` of bounded size at which the period of a
discrete series coefficient over `R` is large. For a parameter of large gap, the average of the
coefficient over `R` converges absolutely (`integrable_besselIntegrand`). It is a Bessel function
(`isBesselFunction_besselAverage`) that the kernel of the discrete series reproduces
(`convolve_besselAverage`).

## Main definitions and results

* `New.DiscreteSeries.UnitarySignFrame`: a unitary frame taking `J₁` to the diagonal matrix of signs
  `ε`.
* `New.Filling.IsDiscreteSeriesBessel`: the Bessel system has type `(l, kw)`.
* `New.DiscreteSeries.IsSteep.exists_stationary_point`: a point `x` of bounded length at which the
  period over `R` is large. It carries the stationary position of `U(X₀)` to the standard frame.

Notions from other files:
* `New.Shape.G₁`: the unitary group of the complex hermitian form made of ϱ hyperbolic planes, the
  standard positive form on X₀ = ℂ^κ, and one vector z with h(z, z) = −1. Its Gram matrix is
  `splitGram ϱ (middleGram κ 1)`, indexed by `New.Shape.BesselIndex`. Here n = ϱ + 1, k = |κ| and
  r is the dimension of the whole space.
* `New.Shape.besselGraph`: the Bessel group `R = 𝖴 H`, stored as the pairs of an element of G₁ and
  its image in H, with the measure `du dh`.
* `New.simpleRootSum`: the sum of the entries just above the diagonal on the frame e₁, …, e_ϱ, z.
* `New.besselLength`: for y in G₁, the infimum of ‖s y‖ + 1 over s in R; it is the length of y.
* `New.HCParam.HasLargeGap l A`: for `l = 2λ` with N coordinates, the entries are distinct, of the
  parity of N − 1, and entries of `λ` at coordinates of opposite sign are 500 N³ + A apart or more.

## Relation to the literature

See `New.Appendix.DiscreteSeries.Periods` for related work. See
`Lib.DiscreteSeries.Bessel.UnipotentHaarMeasure` for sources.
-/

@[expose] public section

noncomputable section

section BesselType

open Matrix MeasureTheory

/-- A fixed unitary matrix p with pᴴJ₁p the diagonal matrix of the signs ε, where
J₁ = `New.Shape.J₁`. -/
class New.DiscreteSeries.UnitarySignFrame (𝔰 : Shape)
    (ε : outParam (𝔰.BesselIndex → ℤˣ)) extends SignFrame 𝔰.J₁ ε where
  /-- The matrix `p` is unitary. -/
  mem_unitary : matrix.val ∈ unitary (Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)

open scoped Matrix.Norms.L2Operator in
/-- Conjugating a matrix by the unitary sign frame preserves its operator norm. -/
lemma New.DiscreteSeries.UnitarySignFrame.norm_conj {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}
    (p : New.DiscreteSeries.UnitarySignFrame 𝔰 ε)
    (A : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) :
    ‖p.matrix⁻¹.val * A * p.matrix.val‖ = ‖A‖ := by
  rw [Units.inv_eq_of_mul_eq_one_left (Unitary.star_mul_self_of_mem p.mem_unitary),
    CStarRing.norm_mul_mem_unitary _ p.mem_unitary,
    CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem p.mem_unitary)]

/-- The Bessel system `B` has type `(l, kw)`: its full function is the Bessel function of the
discrete series of parameter `l`, with values in the representation of `H` of weight `kw`. -/
structure New.Filling.IsDiscreteSeriesBessel {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ} {b : ℝ} {f : ℕ}
    [DiscreteSeries.UnitarySignFrame 𝔰 ε] (B : BesselSystem 𝔰 b f) (l : HCParam ε)
    (kw : ℕ → ℕ) where
  /-- The degree is given by Weyl's dimension polynomial at `l`. -/
  deg_eq : B.deg = weylDimensionPoly l
  /-- After an invertible change of coordinates `A`, the representation on the values is given by
  the transposed Schur matrix of weight `kw` at `gᵀ`. Here `Unit` is a set of places with one
  point. -/
  exists_conj_rep_eq_schur :
    letI V := WeylIndex 𝔰.κ fun _ : Unit ↦ kw
    ∃ (A : Matrix V B.Index ℂ) (A' : Matrix B.Index V ℂ),
      A * A' = 1 ∧
      A' * A = 1 ∧
      ∀ g : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
        A * (B.rep g).val = (schur (fun _ ↦ kw) fun _ ↦ (g : Matrix 𝔰.κ 𝔰.κ ℂ)ᵀ)ᵀ * A
  /-- The full function is fixed by right convolution with the kernel `l.dsKernel`, carried over
  from `USign ε` by the fixed frame. -/
  integral_dsKernel_mul (y : 𝔰.G₁) (i : B.Index) :
    ∫ x : USign ε, l.dsKernel x * B.besselFn .full (y * DiscreteSeries.frameEquiv.symm x) i =
      B.besselFn .full y i
  /-- The full function is `c ∫_R c_l(x⁻¹ s y) π(s)⁻¹ v ds` for a constant `c`, a point `x` and a
  vector `v`, and the integral converges absolutely. Here `c_l` is the coefficient of `l` and `π`
  is the representation of `R` that is given by `B.rep` on `H` and a character on `𝖴`. -/
  exists_eq_besselAverage : ∃ (c : ℝ) (x : 𝔰.G₁) (v : EuclideanSpace ℂ B.Index), ∀ y : 𝔰.G₁,
    Integrable (DiscreteSeries.besselIntegrand l B.rep x v y) 𝔰.besselGraphMeasure ∧
      B.besselFn .full y = c • DiscreteSeries.besselAverage l B.rep x v y

end BesselType

/-!
## The stationary point

The point `x` carries the stationary position of `H` in `G₁` to the standard frame, by Witt's
theorem.
-/

namespace New

open Matrix Complex Norms.L2Operator ComplexConjugate Finset Fin RealPlace Filling
  IsHermitianInvolution MeasureTheory Subgroup

namespace DiscreteSeries

variable {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}

/-- `isotropicCols` is the inclusion of the coordinates `inl a` (the vectors `e_a`), so in the
product `isotropicCols * N` the row `inl a` is row `a` of `N`, and every row `inr _` (a middle
or an `e*` coordinate) is zero. -/
private lemma isotropicCols_mul_apply {m : Type*} (N : Matrix (Fin 𝔰.ϱ) m ℂ)
    (i : 𝔰.BesselIndex) (b : m) :
    (𝔰.isotropicCols * N) i b = match i with
      | Sum.inl a => N a b
      | Sum.inr _ => 0 := by
  rw [Matrix.mul_apply]
  rcases i with a | r
  · simp only [inclMatrix, submatrix_apply, id_eq, Matrix.one_apply, Sum.inl.injEq,
      ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  · exact sum_eq_zero fun k _ ↦ by
      simp only [inclMatrix, submatrix_apply, id_eq, Matrix.one_apply, reduceCtorEq, ↓reduceIte,
        zero_mul]

private lemma continuousMul_G₁ : ContinuousMul 𝔰.G₁ := inferInstance

private lemma continuousInv_G₁ : ContinuousInv 𝔰.G₁ := inferInstance

/-- The measure on `R` unfolds 𝖴∖G₁ to G₁: for measurable `f ≥ 0`, the integral of `f (x s y)` over
`s` in `R` and then over `y` in G₁ for `besselQuotMeasure`, which computes integrals over 𝖴∖G₁,
is the integral of `f` over G₁. -/
lemma lintegral_unfold_besselGraphMeasure {x : 𝔰.G₁} (f : 𝔰.G₁ → ENNReal) (hf : Measurable f) :
    ∫⁻ g : 𝔰.G₁, f g = ∫⁻ y : 𝔰.G₁, ∫⁻ s : 𝔰.besselGraph,
      f (x * (s.val.fst * y)) ∂𝔰.besselGraphMeasure ∂besselQuotMeasure := by
  -- Write `s = k * u` with `k` in `H` and `u` in `𝖴`. The integrals over `u` and `y` unfold to one
  -- over the whole group, where left invariance removes `x * k`; and `H` has total mass `1`.
  have : ContinuousMul 𝔰.G₁ := continuousMul_G₁
  have : MeasurableSMul₂ (𝔰.middleGram (1 : ℂ)).besselU 𝔰.G₁ := ⟨by fun_prop⟩
  have : SMulInvariantMeasure (𝔰.middleGram (1 : ℂ)).besselU 𝔰.G₁ volume :=
    ⟨fun c s _ ↦ measure_preimage_mul volume c.val s⟩
  have hf_kg : Measurable fun p : 𝔰.G₁ × U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) ↦
      f (x * (embedH p.2 * p.1)) := by fun_prop
  have h_orbit :
      ∫⁻ y : 𝔰.G₁, ∫⁻ u : (𝔰.middleGram (1 : ℂ)).besselU, ∫⁻ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
          f (x * (embedH k * (u.val * y))) ∂volume ∂𝔰.besselHaar ∂besselQuotMeasure =
        ∫⁻ g : 𝔰.G₁, ∫⁻ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), f (x * (embedH k * g)) :=
    lintegral_orbitMeasure_lintegral
      (f := fun g : 𝔰.G₁ ↦ ∫⁻ k, f (x * (embedH k * g))) hf_kg.lintegral_prod_right'
  have h_inner (y : 𝔰.G₁) : ∫⁻ s : 𝔰.besselGraph, f (x * (s.val.fst * y)) ∂𝔰.besselGraphMeasure =
      ∫⁻ u : (𝔰.middleGram (1 : ℂ)).besselU, ∫⁻ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ),
        f (x * (embedH k * (u.val * y))) ∂volume ∂𝔰.besselHaar := by
    have hf_s : Measurable fun s : 𝔰.besselGraph ↦ f (x * (s.val.fst * y)) := by fun_prop
    rw [Shape.besselGraphMeasure, lintegral_map hf_s 𝔰.besselGraphChart.measurable]
    refine (lintegral_prod _ (hf_s.comp 𝔰.besselGraphChart.measurable).aemeasurable).trans ?_
    simp only [Function.comp_apply, Shape.besselGraphChart_apply_coe, mul_assoc]
  simp_rw [h_inner]
  rw [h_orbit, lintegral_lintegral_swap hf_kg.aemeasurable]
  have h_const (k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) :
      ∫⁻ g : 𝔰.G₁, f (x * (embedH k * g)) = ∫⁻ g : 𝔰.G₁, f g := by
    simp only [← mul_assoc]
    exact lintegral_mul_left_eq_self f (x * embedH k)
  simp_rw [h_const]
  rw [lintegral_const, measure_univ, mul_one]

/-- For `s` in `besselGraph` (the group `R`), its first component `s.val.fst` lowers the flag of the
frame `e₁, …, e_ϱ, z`: `(s.val.fst - 1) * frameCols = isotropicCols * N` for some strictly
triangular `N`. Here `frameCols` has columns `e₁, …, e_ϱ, z` and `isotropicCols` has columns
`e₁, …, e_ϱ`. The sum of the entries `N a a.succ` is `simpleRootSum s.val.fst`. -/
lemma exists_sub_one_mul_frameCols_eq (s : 𝔰.besselGraph) :
    ∃ N : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) ℂ,
      (∀ (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)), b.val ≤ a.val → N a b = 0) ∧
      ((s.val.fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) * 𝔰.frameCols =
        𝔰.isotropicCols * N ∧
      ∑ a : Fin 𝔰.ϱ, N a a.succ = simpleRootSum s.val.fst := by
  -- Each frame column of s - 1 is supported on rows of strictly lower level.
  let M := (s.val.fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1
  have h_zero (i : 𝔰.BesselIndex) (b : Fin (𝔰.ϱ + 1)) (hb : b.val ≤ BesselIndex.level i) :
      M i (𝔰.besselFrame b) = 0 :=
    sub_eq_zero.2 (mem_besselS_iff_frameImage.mp (besselGraph_fst_mem_besselS s) i b hb)
  refine ⟨M.submatrix Sum.inl 𝔰.besselFrame, fun a b hab ↦ h_zero _ _ hab, ?_, ?_⟩
  · ext i b
    rw [mul_inclMatrix, submatrix_apply, id_eq, isotropicCols_mul_apply]
    rcases i with a | r
    · rfl
    · exact h_zero _ _ (b.is_le.trans (le_level_inr r))
  · refine sum_congr rfl fun a _ ↦ ?_
    have h_ne : (Sum.inl a : 𝔰.BesselIndex) ≠ 𝔰.besselFrame a.succ := by
      rw [← besselFrame_castSucc]
      exact besselFrame_injective.ne castSucc_lt_succ.ne
    simp only [submatrix_apply, M, Matrix.sub_apply, Matrix.one_apply_ne h_ne, sub_zero,
      besselFrame_castSucc]

/-- An element `s` of `besselGraph` (the group `R`) acts on `X₀`, the span of the columns of
`definiteCols`, by its image `s.val.snd` in `H`, modulo the span of `e₁, …, e_ϱ` (the columns of
`isotropicCols`). -/
lemma exists_sub_one_mul_definiteCols_eq (s : 𝔰.besselGraph) :
    ∃ C : Matrix (Fin 𝔰.ϱ) 𝔰.κ ℂ,
      ((s.val.fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) * 𝔰.definiteCols =
        𝔰.definiteCols * ((s.val.snd : Matrix 𝔰.κ 𝔰.κ ℂ) - 1) + 𝔰.isotropicCols * C := by
  -- Write `s = h u`; the matrix `C` is the block of `u` from `X₀` to `e₁, …, e_ϱ`.
  obtain ⟨⟨⟨u, hu⟩, h⟩, rfl⟩ := 𝔰.besselGraphChart.surjective s
  let C := u.val.val.submatrix Sum.inl 𝔰.indexX₀
  refine ⟨C, ?_⟩
  have hu_cols : u.val.val * 𝔰.definiteCols = 𝔰.definiteCols + 𝔰.isotropicCols * C := by
    ext (a | r) j <;> rw [mul_inclMatrix, Matrix.add_apply, isotropicCols_mul_apply]
    · simp [C, inclMatrix]
    · simpa [inclMatrix, Matrix.one_apply] using
        apply_inr_of_mem_besselU hu r (𝔰.indexX₀ j) (by simp)
  have hh_cols : (embedH h).val.val * 𝔰.isotropicCols = 𝔰.isotropicCols := by
    simp [coe_embedH, actOnCols, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc,
      inclMatrix_gram_eq_zero]
  change ((embedH h).val.val * u.val.val - 1) * 𝔰.definiteCols =
    𝔰.definiteCols * (h.val.val - 1) + 𝔰.isotropicCols * C
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hu_cols, Matrix.mul_add,
    embedH_mul_definiteCols, ← Matrix.mul_assoc, hh_cols, Matrix.mul_sub, Matrix.mul_one]
  exact add_sub_right_comm _ _ _

/-- Let `g` in `G₁` lower the flag of the frame `e₁, …, e_ϱ, z`. That is, `g - 1` maps the frame
into the span of `e₁, …, e_ϱ` by a strictly triangular matrix `N`. Then `g` is the first component
`s.val.fst` of some `s` in `besselGraph` (the group `R`). -/
lemma exists_besselGraph_fst_eq {g : 𝔰.G₁} {N : Matrix (Fin 𝔰.ϱ) (Fin (𝔰.ϱ + 1)) ℂ}
    (hN_tri : ∀ (a : Fin 𝔰.ϱ) (b : Fin (𝔰.ϱ + 1)), b.val ≤ a.val → N a b = 0)
    (hN : ((g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) * 𝔰.frameCols = 𝔰.isotropicCols * N) :
    ∃ s : 𝔰.besselGraph, s.val.fst = g := by
  have h_mem : g ∈ besselS := by
    refine mem_besselS_iff_frameImage.2 fun i b hb ↦ sub_eq_zero.1 ?_
    have h_entry : (𝔰.isotropicCols * N) i b = 0 := by
      rcases i with a | i <;> rw [isotropicCols_mul_apply]
      exact hN_tri a b hb
    rwa [← hN, mul_inclMatrix] at h_entry
  obtain ⟨u, hu, h, rfl⟩ := exists_besselU_mul_toBesselH h_mem
  exact ⟨⟨(u * embedH h, h), by simpa [Shape.mem_besselGraph_iff_mul_inv_mem] using hu⟩, rfl⟩

variable [p : UnitarySignFrame 𝔰 ε]

/-- The map `s ↦ (x⁻¹ s x, h)`, where `h` is the image of `s` in `H` and `x⁻¹ s x` is written in the
frame of signs `ε`. -/
def besselPairHom (x : 𝔰.G₁) : 𝔰.besselGraph →* USign ε × USign (1 : 𝔰.κ → ℤˣ) :=
  .domRestrict (.prodMap (.comp (frameEquiv (ε := ε)) (MulAut.conj x⁻¹).toMonoidHom)
    (inclusion (by simp [USign]))) 𝔰.besselGraph

/-- The first component `s ↦ x⁻¹ s x` of `besselPairHom x` is proper: `R` is closed in `G₁ × H` and
`H` is compact. -/
lemma isProperMap_besselPairHom_fst (x : 𝔰.G₁) :
    IsProperMap fun s : 𝔰.besselGraph ↦ (besselPairHom (ε := ε) x s).fst := by
  exact ((Homeomorph.smul (x⁻¹ : ConjAct 𝔰.G₁)).trans frameEquiv.toHomeomorph).isProperMap.comp
    (isProperMap_fst_of_compactSpace.restrict inferInstance)

section BesselPairHom

variable (s : 𝔰.besselGraph) (x : 𝔰.G₁)

/-- Subtracting the identity commutes with conjugation into the frame of signs. -/
private lemma frameEquiv_conj_sub_one (g : 𝔰.G₁) :
    ((frameEquiv (ε := ε) (x⁻¹ * g * x)).val.val - 1) =
      (x.val * p.matrix)⁻¹.val * (g.val.val - 1) * (x.val * p.matrix).val := by
  change p.matrix⁻¹.val * (x⁻¹.val.val * g.val.val * x.val.val) * p.matrix.val - 1 = _
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Units.inv_mul]
  simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  rfl

/-- The first entry of `subOnePair (besselPairHom x) s`, the first component minus one, is the
conjugate of `s - 1` by `x p`, where `p` is the frame of signs `ε`. -/
lemma subOnePair_besselPairHom_fst :
    (subOnePair (besselPairHom x) s).fst =
      (x.val * p.matrix)⁻¹.val * ((s.val.fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) *
        (x.val * p.matrix).val := by
  exact frameEquiv_conj_sub_one x s.val.fst

/-- The second component of `besselPairHom x s` has the matrix of the image of `s` in `H`. -/
lemma besselPairHom_snd_val :
    ((besselPairHom (ε := ε) x s).snd : Matrix 𝔰.κ 𝔰.κ ℂ) = (s.val.snd : Matrix 𝔰.κ 𝔰.κ ℂ) := rfl

/-- The second entry of `subOnePair (besselPairHom x) s` is the image of `s` in `H`, minus one. -/
lemma subOnePair_besselPairHom_snd :
    (subOnePair (besselPairHom (ε := ε) x) s).snd = (s.val.snd : Matrix 𝔰.κ 𝔰.κ ℂ) - 1 := rfl

end BesselPairHom

variable {v : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ} {i₀ : Matrix 𝔰.BesselIndex 𝔰.κ ℂ}

/-- The unitary frame `p` takes a vector with entries of modulus at most `M` to one of length at
most `√r M`, where `r` is the dimension. -/
lemma norm_frame_mulVec_le {M : ℝ} {w : 𝔰.BesselIndex → ℂ}
    (hw : ∀ i : 𝔰.BesselIndex, ‖w i‖ ≤ M) :
    ‖WithLp.toLp 2 (p.matrix.val *ᵥ w)‖ ≤ √𝔰.r * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hw Classical.ofNonempty)
  have h_sum : ∑ i : 𝔰.BesselIndex, ‖w i‖ ^ 2 ≤ 𝔰.r * M ^ 2 := by
    have h := sum_le_card_nsmul univ (fun i : 𝔰.BesselIndex ↦ ‖w i‖ ^ 2) (M ^ 2) fun i _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hw i) 2
    rwa [card_univ, nsmul_eq_mul] at h
  refine (l2_opNorm_mulVec p.matrix.val (WithLp.toLp 2 w)).trans ?_
  rw [CStarRing.norm_of_mem_unitary p.mem_unitary, one_mul, EuclideanSpace.norm_eq]
  calc √(∑ i : 𝔰.BesselIndex, ‖w i‖ ^ 2)
      ≤ √(𝔰.r * M ^ 2) := Real.sqrt_le_sqrt h_sum
    _ = √𝔰.r * M := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hM]

/-- Bound `besselLength x ≤ 8 * 𝔰.n * (√𝔰.r * M)` once `(x.val * p.matrix).val * v =`
`𝔰.frameCols` and `w a` are columns of `v` of norm at most `M` with dual pairings `-1` or `0`
along `signMatrix ε`. -/
private lemma besselLength_le_of_mul_eq_frameCols {𝔰 : Shape} {ε : 𝔰.BesselIndex → ℤˣ}
    (p : UnitarySignFrame 𝔰 ε) {v : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ}
    {M : ℝ} {w : ℕ → 𝔰.BesselIndex → ℂ}
    (hw : ∀ a : Fin (𝔰.ϱ + 1), w a = v.col a)
    (hw_le : ∀ a ≤ 2 * 𝔰.ϱ, ∀ i : 𝔰.BesselIndex, ‖w a i‖ ≤ M)
    (hw_dual : ∀ a b : ℕ, a + b ≤ 2 * 𝔰.ϱ →
      star (w a) ⬝ᵥ signMatrix ε *ᵥ w b = if a + b = 2 * 𝔰.ϱ then -1 else 0)
    {x : 𝔰.G₁} (hx_frame : (x.val * p.matrix).val * v = 𝔰.frameCols) :
    besselLength x ≤ 8 * 𝔰.n * (√𝔰.r * M) := by
  -- For `a ≤ 2 n - 2` the vectors `p (w a)` have length at most `√r M`, and their products for
  -- `J₁` are those of the `w a` for `signMatrix ε`.
  have h_vec (a : Fin (𝔰.ϱ + 1)) : frameVector x a = WithLp.toLp 2 (p.matrix.val *ᵥ w a) := by
    have h_inv : x⁻¹.val.val * 𝔰.frameCols = p.matrix.val * v := by
      rw [← hx_frame, Units.val_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        show x⁻¹.val.val * x.val.val = 1 from x.val.inv_mul, Matrix.one_mul]
    ext i
    rw [hw]
    exact (congrFun₂ (mul_inclMatrix x⁻¹.val.val 𝔰.besselFrame) i a).symm.trans
      (congrFun₂ h_inv i a)
  have h_form (a b : ℕ) (hab : a + b ≤ 2 * 𝔰.ϱ) :
      star (p.matrix.val *ᵥ w a) ⬝ᵥ 𝔰.J₁ *ᵥ (p.matrix.val *ᵥ w b) =
        if a + b = 2 * 𝔰.ϱ then -1 else 0 := by
    rw [← hw_dual a b hab, ← p.gram_eq, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec (star (w a)), ← star_mulVec]
  exact_mod_cast besselLength_le_of_dual x
    (fun a : ℕ ↦ WithLp.toLp 2 (p.matrix.val *ᵥ w a)) h_vec
    (fun a ha ↦ norm_frame_mulVec_le (hw_le a ha))
    fun a b hab ↦ (dotProduct_comm _ _).trans (h_form a b hab)

namespace IsPosition

variable (hP : IsPosition ε 1 𝔰.ϱ v i₀)
  (h_norm : (vᴴ * signMatrix ε * v) (last 𝔰.ϱ) (last 𝔰.ϱ) = -1)
include hP h_norm

/-- For a position (`IsPosition`) of `H = U(X₀)` in `U(ε)` given by columns `v₁, …, v_n` of `v`
and an isometry `i₀` in which `v_n` has norm `-1` for `signMatrix ε`, the matrix
`p.matrix.val * fromCols i₀ v` has the same `𝔰.J₁`-Gram matrix as
`fromCols 𝔰.definiteCols 𝔰.frameCols`, where `p` is the unitary sign frame of signs `ε`,
`definiteCols` is the inclusion of `X₀`, and `frameCols` is the frame `e₁, …, e_ϱ, z`. -/
private lemma gram_mul_fromCols_eq :
    (p.matrix.val * fromCols i₀ v)ᴴ * 𝔰.J₁ * (p.matrix.val * fromCols i₀ v) =
      (fromCols 𝔰.definiteCols 𝔰.frameCols)ᴴ * 𝔰.J₁ * fromCols 𝔰.definiteCols 𝔰.frameCols := by
  -- The columns of `i₀` and `v₁, …, v_n` have the Gram matrix of the basis of `X₀` and the frame.
  have h_frame : vᴴ * signMatrix ε * v = 𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.frameCols := by
    rw [conjTranspose_inclMatrix_mul_mul_inclMatrix, middleGram_submatrix_besselFrame]
    ext a b
    by_cases h : a = 𝔰.top ∧ b = 𝔰.top
    · obtain ⟨rfl, rfl⟩ := h
      simpa using h_norm
    · simpa [Matrix.single_apply, eq_comm (a := 𝔰.top), h]
        using hP.gram_eq_zero a b (not_and_or.1 h)
  rw [gram_mul, p.gram_eq]
  simp only [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, mul_fromCols]
  have h_orth : 𝔰.frameColsᴴ * 𝔰.J₁ * 𝔰.definiteCols = 0 := by
    rw [Matrix.mul_assoc, J₁_mul_definiteCols]
    exact inclMatrix_gram_eq_zero (by simp [forall_fin_succ', Shape.besselFrame])
  rw [hP.isometry, hP.orthogonal, hP.vec_orthogonal, h_frame, signMatrix_one]
  refine congrArg₂ fromCols
    (congrArg₂ fromRows ?_ h_orth.symm)
    (congrArg₂ fromRows (orthogonal_symm IsHermitianInvolution.isHermitian.eq h_orth).symm rfl)
  rw [Matrix.mul_assoc, J₁_mul_definiteCols, conjTranspose_definiteCols_mul_self]

/-- For a position (`IsPosition`) of `H = U(X₀)` in `U(ε)` given by `v` and `i₀` in which the
last column of `v` has norm `-1` for `signMatrix ε`, there is an element `x` in `G₁` such that
`x p` sends `i₀` to `𝔰.definiteCols` and `v` to `𝔰.frameCols`, where `p` is the unitary sign
frame of signs `ε`. -/
private lemma exists_mul_eq_frameCols :
    ∃ x : 𝔰.G₁,
      (x.val * p.matrix).val * i₀ = 𝔰.definiteCols ∧
      (x.val * p.matrix).val * v = 𝔰.frameCols := by
  -- Both families are independent, so Witt's theorem gives `x`.
  have h_indep : HasLeftInv (p.matrix.val * fromCols i₀ v) :=
    HasLeftInv.mul ⟨_, p.matrix.inv_mul⟩ hP.hasLeftInv
  have h_indep' : HasLeftInv (fromCols 𝔰.definiteCols 𝔰.frameCols) := by
    let e := Sum.elim 𝔰.indexX₀ 𝔰.besselFrame
    have he : Function.Injective e := Sum.elim_injective.2
      ⟨by simp [Function.Injective], besselFrame_injective,
        by simp [forall_fin_succ', Shape.besselFrame]⟩
    have h_cols : fromCols 𝔰.definiteCols 𝔰.frameCols = inclMatrix ℂ e := by
      ext i (a | b) <;> rfl
    rw [h_cols]
    exact ⟨_, inclMatrix_gram_eq_one (fun _ _ h ↦ he h)⟩
  obtain ⟨x, hx⟩ : ∃ x : 𝔰.G₁,
      x.val.val * (p.matrix.val * fromCols i₀ v) = fromCols 𝔰.definiteCols 𝔰.frameCols :=
    witt ⟨Complex.I, by simp⟩ isHermitian.eq IsHermitianInvolution.isUnit h_indep h_indep'
      (hP.gram_mul_fromCols_eq h_norm)
  rw [← Matrix.mul_assoc, ← Units.val_mul, mul_fromCols, fromCols_ext_iff] at hx
  exact ⟨x, hx⟩

/-- Take a position (`IsPosition`) of `H = U(X₀)` in `U(ε)`: independent vectors `v₁, …, v_n` (the
columns of `v`) whose products for the form `signMatrix ε` vanish except that of `v_n` with itself,
and an isometry `i₀` of `X₀` into their orthogonal complement. Let `v_n` have norm `-1`. Let
`w 0 = v₁, …, w (n - 1) = v_n` continue to a sequence such that `w 0, …, w (2 n - 2)` have entries
of modulus at most `M`, and the product of `w a` and `w b` is `0` for `a + b < 2 n - 2` and `-1`
for `a + b = 2 n - 2`. Then there is an `x` in `G₁` such that `x p`, where `p` is the frame of signs
`ε`, takes `i₀` to the inclusion of `X₀` and `v₁, …, v_n` to `e₁, …, e_ϱ, z`, and such that
`besselLength x`, the infimum of `‖s x‖ + 1` over `s` in the Bessel group, is at most `8 n √r M`. -/
lemma exists_mul_eq_frameCols_and_besselLength_le {M : ℝ}
    {w : ℕ → 𝔰.BesselIndex → ℂ} (hw : ∀ a : Fin (𝔰.ϱ + 1), w a = v.col a)
    (hw_le : ∀ a ≤ 2 * 𝔰.ϱ, ∀ i : 𝔰.BesselIndex, ‖w a i‖ ≤ M)
    (hw_dual : ∀ a b : ℕ, a + b ≤ 2 * 𝔰.ϱ →
      star (w a) ⬝ᵥ signMatrix ε *ᵥ w b = if a + b = 2 * 𝔰.ϱ then -1 else 0) :
    ∃ x : 𝔰.G₁,
      (x.val * p.matrix).val * i₀ = 𝔰.definiteCols ∧
      (x.val * p.matrix).val * v = 𝔰.frameCols ∧
      besselLength x ≤ 8 * 𝔰.n * (√𝔰.r * M) := by
  obtain ⟨x, hx_isometry, hx_frame⟩ := hP.exists_mul_eq_frameCols h_norm
  exact ⟨x, hx_isometry, hx_frame,
    besselLength_le_of_mul_eq_frameCols p hw hw_le hw_dual hx_frame⟩

end IsPosition

section Point

variable {x : 𝔰.G₁}

/-- If `x p` takes the columns of `v` to the frame, then its first ϱ columns `initCols v` are the
images of `e₁, …, e_ϱ`, the columns of `isotropicCols`, under the inverse of `x p`. -/
lemma initCols_eq_of_frame (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols) :
    initCols v = (x.val * p.matrix)⁻¹.val * 𝔰.isotropicCols := by
  have h_isotropic : (x.val * p.matrix).val * initCols v = 𝔰.isotropicCols := by
    ext i a
    calc ((x.val * p.matrix).val * initCols v) i a
      _ = ((x.val * p.matrix).val * v) i a.castSucc := rfl
      _ = 𝔰.frameCols i a.castSucc := congrFun₂ h_frame i a.castSucc
      _ = 𝔰.isotropicCols i a := by simp [inclMatrix, Matrix.one_apply]
  rw [← h_isotropic, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- At a point `x` such that `x p` sends the columns `v₁, …, v_{ϱ+1}` of `v` to the frame
`frameCols`, `x⁻¹ s x - 1` lowers the flag of the `v_j` (`LowersFlag`: it maps the span of the first
`j` into that of the first `j - 1`). The sum of the coefficients of `v_j` in the image of `v_{j+1}`
is `simpleRootSum` of the `G₁` component of `s`. -/
lemma lowersFlag_besselPairHom (s : 𝔰.besselGraph)
    (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols) :
    LowersFlag 𝔰.ϱ v (subOnePair (besselPairHom x) s).fst (simpleRootSum s.val.fst) := by
  obtain ⟨N, hN, h_eq, h_sum⟩ := exists_sub_one_mul_frameCols_eq s
  refine ⟨N, hN, ?_, h_sum⟩
  rw [subOnePair_besselPairHom_fst, Matrix.mul_assoc, h_frame, Matrix.mul_assoc, h_eq,
    initCols_eq_of_frame h_frame, Matrix.mul_assoc]

/-- Take a point `x` such that `x p` takes `i₀` to `definiteCols` and takes the columns of `v` to
`frameCols`. Then every `s` in `besselGraph` (the group `R`) satisfies `InducesOn` for the two
components of `subOnePair (besselPairHom x) s`. That is, `x⁻¹ s x` acts by the image of `s` in `H`
on the image of `i₀`, modulo the span of `v₁, …, v_ϱ`. -/
lemma inducesOn_besselPairHom (s : 𝔰.besselGraph)
    (h_isometry : (x.val * p.matrix).val * i₀ = 𝔰.definiteCols)
    (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols) :
    InducesOn 𝔰.ϱ v i₀ (subOnePair (besselPairHom x) s).fst
      (subOnePair (besselPairHom (ε := ε) x) s).snd := by
  have h_inv : (x.val * p.matrix)⁻¹.val * 𝔰.definiteCols = i₀ := by
    rw [← h_isometry, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  obtain ⟨C, hC⟩ := exists_sub_one_mul_definiteCols_eq s
  refine ⟨C, ?_⟩
  rw [subOnePair_besselPairHom_fst, subOnePair_besselPairHom_snd, Matrix.mul_assoc, h_isometry,
    Matrix.mul_assoc, hC, initCols_eq_of_frame h_frame, Matrix.mul_add, ← Matrix.mul_assoc, h_inv,
    Matrix.mul_assoc]

/-- If `g` is `x⁻¹ g₁ x` written in the frame of signs `ε`, then `g₁ - 1` is the conjugate of
`g - 1` by `(x p)⁻¹`, where `p` is the frame of signs. -/
private lemma sub_one_eq_conj_of_frameEquiv_eq {g₁ : 𝔰.G₁} {g : USign ε}
    (hg₁ : frameEquiv (x⁻¹ * g₁ * x) = g) :
    (g₁ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1 =
      (x.val * p.matrix).val * ((g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) *
        (x.val * p.matrix)⁻¹.val := by
  rw [← hg₁, frameEquiv_conj_sub_one x g₁]
  simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Units.mul_inv_cancel_left]

/-- Let `x` be in `G₁` and `p.matrix` the unitary matrix of `UnitarySignFrame`, with
`p.matrixᴴ J₁ p.matrix = diag(ε)`. Suppose `x * p.matrix` takes the columns of `v` to `frameCols`,
the frame `e₁, …, e_ϱ, z`. Let `g` be in `positionGroup ε v`: the `g` in `USign ε` such that `g - 1`
maps the span of the first `j` columns of `v` into the span of the first `j - 1`, for the `j` up to
a fixed bound. Then `g` is the first component `x⁻¹ s x` of `besselPairHom x s` for some `s` in
`besselGraph` (the group `R`). -/
lemma exists_besselPairHom_fst_eq (h_frame : (x.val * p.matrix).val * v = 𝔰.frameCols)
    {g : USign ε} (hg : g ∈ positionGroup ε v) :
    ∃ s : 𝔰.besselGraph, (besselPairHom x s).fst = g := by
  -- Write `g` as `x⁻¹ g₁ x` in the frame of signs; then `g₁` lowers the flag of the frame.
  obtain ⟨g₁, hg₁⟩ : ∃ g₁ : 𝔰.G₁, frameEquiv (x⁻¹ * g₁ * x) = g :=
    (frameEquiv.surjective.comp (MulAut.conj x).symm.surjective) g
  have h_conj : (g₁ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1 =
      (x.val * p.matrix).val * ((g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) *
        (x.val * p.matrix)⁻¹.val :=
    sub_one_eq_conj_of_frameEquiv_eq hg₁
  obtain ⟨σ, N, hN_tri, hN, -⟩ := hg
  have h_lowers : ((g₁ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1) * 𝔰.frameCols =
      𝔰.isotropicCols * N := by
    rw [h_conj, ← h_frame, ← Matrix.mul_assoc, Units.inv_mul_cancel_right, Matrix.mul_assoc, hN,
      initCols_eq_of_frame h_frame, Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv,
      Matrix.one_mul]
  obtain ⟨s, hs⟩ : ∃ s : 𝔰.besselGraph, s.val.fst = g₁ := exists_besselGraph_fst_eq hN_tri h_lowers
  exact ⟨s, by change frameEquiv (x⁻¹ * s.val.fst * x) = g; rw [hs, hg₁]⟩

end Point

/-- The bound `8 n √r M` of `IsPosition.exists_mul_eq_frameCols_and_besselLength_le` at
`M = (3 B + a) ^ (2 n)` is at most `b ^ (5 n)` when `1 ≤ B`, `3 B + a ≤ b ^ 2` and `8 n r ≤ b`. -/
lemma mul_sqrt_mul_pow_le_pow {B b : ℝ} {a : ℕ} (hB : 1 ≤ B) (hb : 3 * B + a ≤ b ^ 2)
    (hb_rank : 8 * 𝔰.n * 𝔰.r ≤ b) :
    8 * 𝔰.n * (√𝔰.r * (3 * B + a) ^ (2 * 𝔰.ϱ + 2)) ≤ b ^ (5 * 𝔰.n) := by
  have hr : (1 : ℝ) ≤ 𝔰.r := Nat.one_le_cast.2 Fintype.card_pos
  have hn : (1 : ℝ) ≤ 𝔰.n := Nat.one_le_cast.2 (Nat.le_add_left 1 𝔰.ϱ)
  have hb_one : 1 ≤ b := by nlinarith
  have h_sqrt : √(𝔰.r : ℝ) ≤ 𝔰.r :=
    Real.sqrt_le_iff.2 ⟨zero_le_one.trans hr, le_self_pow₀ hr two_ne_zero⟩
  have h_pow : (3 * B + a) ^ (2 * 𝔰.ϱ + 2) ≤ (b ^ 2) ^ (2 * 𝔰.ϱ + 2) :=
    pow_le_pow_left₀ (by linarith [a.cast_nonneg (α := ℝ)]) hb _
  calc _ ≤ 8 * 𝔰.n * (𝔰.r * (b ^ 2) ^ (2 * 𝔰.ϱ + 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h_sqrt h_pow (pow_nonneg (by linarith [a.cast_nonneg (α := ℝ)]) _)
            (zero_le_one.trans hr))
          (by linarith)
    _ = 8 * 𝔰.n * 𝔰.r * b ^ (4 * (𝔰.ϱ + 1)) := by
        rw [← mul_assoc, ← pow_mul]; congr 2; omega
    _ ≤ b * b ^ (4 * (𝔰.ϱ + 1)) :=
        mul_le_mul_of_nonneg_right hb_rank (pow_nonneg (zero_le_one.trans hb_one) _)
    _ ≤ b ^ (5 * 𝔰.n) :=
        (pow_succ' b _).ge.trans (pow_le_pow_right₀ hb_one (by dsimp only [Shape.n]; omega))

/-- Reindex `X ⊕ Unit ≃ κ` as `X ⊕ Fin 1 ≃ κ` via `finOneEquiv`. -/
private abbrev finOneTrans {X κ : Type} (τ : X ⊕ Unit ≃ κ) : X ⊕ Fin 1 ≃ κ :=
  ((Equiv.refl X).sumCongr finOneEquiv).trans τ

/-- On the reindexed `X` summand, the lowest weight of `u` is zero. -/
private lemma lowestKType_finOneTrans_inl {X : Type} {u : HCParam (1 : 𝔰.κ → ℤˣ)}
    {a : ℕ} (τ : X ⊕ Unit ≃ 𝔰.κ)
    (ha : ∀ i : 𝔰.κ, u.lowestKType i = if i = τ (Sum.inr ()) then (a : ℤ) else 0)
    (y : X) : u.lowestKType (finOneTrans τ (Sum.inl y)) = 0 := by
  simp only [finOneTrans, ha, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply,
    Sum.map_inl, EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, ↓reduceIte]

/-- Geometric step of `IsSteep.exists_stationary_point`. Under the steepness and growth hypotheses
on `l`, `u`, `B`, `b`, there exist a stationary position `(v, i₀)` for `(l, u)` and a point
`x : 𝔰.G₁` carrying `(i₀, v)` to `(𝔰.definiteCols, 𝔰.frameCols)` with
`besselLength x ≤ b ^ (5 * 𝔰.n)`. -/
private lemma IsSteep.exists_stationary_point_with_frame {X : Type}
    {l : HCParam ε} {u : HCParam (1 : 𝔰.κ → ℤˣ)}
    {e : X ⊕ Fin (2 * 𝔰.ϱ + 2) ≃ 𝔰.BesselIndex} {B b : ℝ} {a : ℕ}
    (h_steep : IsSteep l B e) (τ : X ⊕ Unit ≃ 𝔰.κ)
    (ha : ∀ i : 𝔰.κ, u.lowestKType i = if i = τ (Sum.inr ()) then (a : ℤ) else 0)
    (hB : 1 ≤ B) (hb : 3 * B + a ≤ b ^ 2) (hb_rank : 8 * 𝔰.n * 𝔰.r ≤ b) :
    ∃ (v : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) ℂ) (i₀ : Matrix 𝔰.BesselIndex 𝔰.κ ℂ) (x : 𝔰.G₁),
      IsStationary l u e (finOneTrans τ) 𝔰.ϱ v i₀ ∧
      (x.val * p.matrix).val * i₀ = 𝔰.definiteCols ∧
      (x.val * p.matrix).val * v = 𝔰.frameCols ∧
      besselLength x ≤ b ^ (5 * 𝔰.n) := by
  classical
  -- The stationary position with `n` vectors, where the weight of `u` lies in `[0, a]`; there are
  -- `2 n` coordinates of `G₁` and one coordinate of `H` outside `X`.
  obtain ⟨v, i₀, hP, h_norm, -, -, h_pow_le⟩ :=
    h_steep.exists_isStationary (k := u) (e' := finOneTrans τ) (d := 𝔰.ϱ) (B' := a) hB (by omega)
      (fun _ ↦ Pi.one_apply _) (lowestKType_finOneTrans_inl τ ha)
      (fun j ↦ by simp only [Fin.eq_zero j, Fin.val_zero, pow_zero, Pi.one_apply])
      (Subsingleton.strictMono _) a.cast_nonneg
      (fun j ↦ by
        simp only [finOneTrans, ha, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
          Subsingleton.elim (finOneEquiv j) (), ↓reduceIte, Int.cast_natCast, Set.mem_Icc,
          a.cast_nonneg, le_rfl, and_self])
  -- The point: with `μ` the weight of the lowest `K`-type of `l` as a diagonal matrix, the vectors
  -- `μ ^ c v₁` continue `v₁, …, v_n`.
  rw [pow_one] at h_norm
  obtain ⟨x, h_isometry, h_frame, h_len⟩ : ∃ x : 𝔰.G₁,
      (x.val * p.matrix).val * i₀ = 𝔰.definiteCols ∧ (x.val * p.matrix).val * v = 𝔰.frameCols ∧
        besselLength x ≤ 8 * 𝔰.n * (√𝔰.r * (3 * B + a) ^ (2 * 𝔰.ϱ + 2)) :=
    hP.exists_mul_eq_frameCols_and_besselLength_le h_norm
      hP.pow_mulVec_col_zero h_pow_le fun c c' hc ↦ by rw [hP.gram_pow_mulVec hc, h_norm]
  exact ⟨v, i₀, x, hP, h_isometry, h_frame, h_len.trans (mul_sqrt_mul_pow_le_pow hB hb hb_rank)⟩

/-- Split the coordinates of `G₁` into `X` and `2 n` more (by `e`), and those of `H` into `X` and
one more (by `τ`). Let the parameter `l` of `U(ε)` be steep with bound `B ≥ 1` (its lowest `K`-type
has weight `0` on `X` and decreasing weight in `[-3 B, -B]` on the others, where the signs
alternate), and let the lowest `K`-type of the parameter `u` of `H` have weight `a` at the last
coordinate and `0` on `X`. Let both parameters have entries of modulus at most `L` and large gap
(`HasLargeGap`: for `2λ` with `N` coordinates, entries of `λ` at coordinates of opposite sign differ
by at least `500 N³ + excess`), where `10 ^ 30 ((r + k)² log β)³ ≤ excess`. If `10 ^ 12 ≤ β`,
`r + k + L ≤ β`, `3 B + a ≤ b ^ 2` and `8 n r ≤ b`, there is a point `x` whose length
`besselLength x`, the infimum of `‖s x‖ + 1` over `s` in `R`, is at most `b ^ (5 n)`, and such that
the volume of `{‖x⁻¹ s x - 1‖ ≤ 1}` in `R` is at most `β ^ (20 (r + k)²)` times the modulus of the
period. The period is the integral over `s` in `R`, with image `t` in `H`, of `c_l(x⁻¹ s x)` times
the conjugate of `c_u(t)` times `exp (conj σ - σ)`. Here `c_l = l.dsCoeff` and `c_u = u.dsCoeff` are
the discrete series coefficients, and `σ = simpleRootSum s` is the sum of the entries of `s` just
above the diagonal on the frame `e₁, …, e_ϱ, z`. -/
theorem IsSteep.exists_stationary_point {X : Type} [Fintype X] {l : HCParam ε}
    {u : HCParam (1 : 𝔰.κ → ℤˣ)} {e : X ⊕ Fin (2 * 𝔰.ϱ + 2) ≃ 𝔰.BesselIndex} {B b β : ℝ}
    {a L excess : ℕ} (h_steep : IsSteep l B e) (τ : X ⊕ Unit ≃ 𝔰.κ)
    (ha : ∀ i : 𝔰.κ, u.lowestKType i = if i = τ (Sum.inr ()) then (a : ℤ) else 0)
    (hB : 1 ≤ B) (hb : 3 * B + a ≤ b ^ 2) (hb_rank : 8 * 𝔰.n * 𝔰.r ≤ b)
    (hl : l.HasLargeGap excess) (hu : u.HasLargeGap excess)
    (hL : ∀ i : 𝔰.BesselIndex, |l i| ≤ L) (hK : ∀ i : 𝔰.κ, |u i| ≤ L)
    (hβ : 10 ^ 12 ≤ β) (h_rank : 𝔰.r + 𝔰.k + L ≤ β)
    (h_excess : 10 ^ 30 * ((𝔰.r + 𝔰.k) ^ 2 * β.log) ^ 3 ≤ excess) :
    ∃ x : 𝔰.G₁,
      besselLength x ≤ b ^ (5 * 𝔰.n) ∧
      𝔰.besselGraphMeasure.real
          {s : 𝔰.besselGraph | ‖(subOnePair (besselPairHom (ε := ε) x) s).fst‖ ≤ 1} ≤
        β ^ (20 * (𝔰.r + 𝔰.k) ^ 2) *
          ‖∫ s : 𝔰.besselGraph, l.laplaceIntegrand u (besselPairHom x)
            (fun s' : 𝔰.besselGraph ↦ simpleRootSum s'.val.fst - conj (simpleRootSum s'.val.fst)) s
            ∂𝔰.besselGraphMeasure‖ := by
  classical
  have : Nonempty 𝔰.κ := ⟨τ (Sum.inr ())⟩
  have hX_sign (y : X) : (1 : 𝔰.κ → ℤˣ) (finOneTrans τ (Sum.inl y)) = 1 := Pi.one_apply _
  have hX_zero := lowestKType_finOneTrans_inl τ ha
  obtain ⟨v, i₀, x, hP, h_isometry, h_frame, h_len⟩ :=
    h_steep.exists_stationary_point_with_frame τ ha hB hb hb_rank
  refine ⟨x, h_len, ?_⟩
  -- The group of the position is `x⁻¹ R x`. The period over it bounds the volume of the set where
  -- both components have norm at most `β + 1`.
  let Large : Set 𝔰.besselGraph := {s : 𝔰.besselGraph |
    ‖((besselPairHom (ε := ε) x s).fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖ ≤ β + 1 ∧
      ‖((besselPairHom (ε := ε) x s).snd : Matrix 𝔰.κ 𝔰.κ ℂ)‖ ≤ β + 1}
  have h_period : 𝔰.besselGraphMeasure Large ≤ ENNReal.ofReal (β ^ (20 * (𝔰.r + 𝔰.k) ^ 2) *
      ‖∫ s : 𝔰.besselGraph, l.laplaceIntegrand u (besselPairHom x)
        (fun s' : 𝔰.besselGraph ↦ simpleRootSum s'.val.fst - conj (simpleRootSum s'.val.fst)) s
        ∂𝔰.besselGraphMeasure‖) :=
    hP.period_lower_bound_of_surjective h_steep hB hX_sign hX_zero
      (fun i ↦ by rw [ha]; split_ifs; exacts [Int.natCast_nonneg a, le_rfl])
      (fun _ _ h ↦ (h rfl).elim) hl hu hL hK hβ h_rank h_excess 𝔰.besselGraphMeasure
      (isProperMap_besselPairHom_fst x) (fun _ ↦ exists_besselPairHom_fst_eq h_frame)
      (lowersFlag_besselPairHom · h_frame) (inducesOn_besselPairHom · h_isometry h_frame)
  -- This set contains the unit ball, as `H` is compact.
  have hβ_one : 1 ≤ β := le_trans (by norm_num) hβ
  have h_ball : {s : 𝔰.besselGraph | ‖(subOnePair (besselPairHom (ε := ε) x) s).fst‖ ≤ 1} ⊆
      Large := by
    refine fun s hs ↦ ⟨(norm_le_insert' _ 1).trans (add_le_add (norm_one.trans_le hβ_one) hs), ?_⟩
    rw [besselPairHom_snd_val, CStarRing.norm_of_mem_unitary (U_one_mem_unitaryGroup s.val.snd)]
    linarith
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (pow_nonneg (zero_le_one.trans hβ_one) _) (norm_nonneg _))
    ((measure_mono h_ball).trans h_period)

end DiscreteSeries

end New

/-! ## The Bessel integral -/

namespace New.DiscreteSeries

open Matrix Fintype Complex Norms.L2Operator MeasureTheory ComplexConjugate ENNReal HCParam
  InnerProductSpace ContinuousLinearMap

variable {𝔰 : Shape} {I : Type*} {ε : 𝔰.BesselIndex → ℤˣ} [Fintype I] [DecidableEq I]
  [UnitarySignFrame 𝔰 ε]


private lemma continuous_uncurry_smul_mul_left {G S E : Type*} [TopologicalSpace G] [Mul G]
    [ContinuousMul G] [TopologicalSpace S] [TopologicalSpace E] [SMul ℂ E] [ContinuousSMul ℂ E]
    {k : G → ℂ} {F : G → S → E} (hk : Continuous k) (hF : Continuous F.uncurry) (y : G) :
    Continuous (Function.uncurry fun (a : G) (s : S) ↦ k a • F (y * a) s) :=
  (hk.comp continuous_fst).smul
    (hF.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd))

/-- The map `(y, s) ↦ s y` carries the measures of 𝖴∖G₁ and of the Bessel group `R = 𝖴 H` to the
Haar measure of G₁. -/
lemma measurePreserving_unfold_besselGraphMeasure :
    MeasurePreserving (fun q : 𝔰.G₁ × 𝔰.besselGraph ↦ q.snd.val.fst * q.fst)
      (besselQuotMeasure.prod 𝔰.besselGraphMeasure) volume := by
  have h_meas : Measurable (fun q : 𝔰.G₁ × 𝔰.besselGraph ↦ q.snd.val.fst * q.fst) :=
    (measurable_fst.comp (measurable_subtypeVal.comp measurable_snd)).mul measurable_fst
  refine ⟨h_meas, Measure.ext_of_lintegral _ fun (g : 𝔰.G₁ → ℝ≥0∞) (hg : Measurable g) ↦ ?_⟩
  rw [lintegral_map hg h_meas,
    lintegral_prod (fun q : 𝔰.G₁ × 𝔰.besselGraph ↦ g (q.snd.val.fst * q.fst))
      (hg.comp h_meas).aemeasurable,
    lintegral_unfold_besselGraphMeasure (x := 1) g hg]
  simp only [one_mul]

variable (l : HCParam ε) (rep : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ) →* unitaryGroup I ℂ) (x : 𝔰.G₁)
  (v : EuclideanSpace ℂ I)

/-- The volume of the set of `s` in `R` with `‖x⁻¹ s x - 1‖ ≤ 1`, the matrix `x⁻¹ s x` being written
in the frame of signs `ε` (the first component of `besselPairHom x s`). -/
noncomputable def besselBallVolume : ℝ≥0∞ :=
  𝔰.besselGraphMeasure {s : 𝔰.besselGraph |
    ‖((besselPairHom (ε := ε) x s).fst : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ) - 1‖ ≤ 1}

/-- The ball whose volume is `besselBallVolume x` has finite measure, as the conjugation by `x` is
proper on `R`. -/
lemma besselBallVolume_ne_top : besselBallVolume (ε := ε) x ≠ ∞ := by
  exact measure_ball_ne_top_of_isProperMap 𝔰.besselGraphMeasure
    (j := (MonoidHom.fst _ _).comp (besselPairHom x)) (isProperMap_besselPairHom_fst x) 1

/-- The ball whose volume is `besselBallVolume x` has nonzero measure, as it is a neighbourhood of
`1` in `R`. -/
lemma besselBallVolume_ne_zero : besselBallVolume (ε := ε) x ≠ 0 := by
  have h_cont : Continuous fun s : 𝔰.besselGraph ↦ (besselPairHom (ε := ε) x s).fst :=
    (isProperMap_besselPairHom_fst x).continuous
  exact measure_sublevel_ne_zero 𝔰.besselGraphMeasure
    (by rw [map_one]; simp only [Prod.fst_one, OneMemClass.coe_one, Units.val_one, sub_self,
      norm_zero, zero_lt_one])
    (((Units.continuous_val.comp (continuous_subtypeVal.comp h_cont)).fun_sub
      continuous_const).norm)

/-- The covering bound: let `N = 9 r ^ 2`. The integral of `(2 / ‖x⁻¹ s y‖) ^ N` over `s` in
`besselGraph` (the group `R`) is at most `16 ^ N` times `besselBallVolume x`, uniformly in `y`. The
norm is the operator norm in the frame of signs `ε` (via `frameEquiv`). -/
lemma lintegral_decay_le_besselBallVolume (y : 𝔰.G₁) :
    ∫⁻ s : 𝔰.besselGraph,
        .ofReal ((2 / ‖(frameEquiv (ε := ε) (x⁻¹ * (s.val.fst * y)) :
          Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖) ^ (9 * 𝔰.r ^ 2))
        ∂𝔰.besselGraphMeasure ≤
      .ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x := by
  let j : 𝔰.besselGraph →* USign ε := (MonoidHom.fst _ _).comp (besselPairHom x)
  have hj_apply (s : 𝔰.besselGraph) : j s = frameEquiv (x⁻¹ * s.val.fst * x) := rfl
  -- The general covering bound for the proper map `j`, at the point `x⁻¹ y`.
  have hr : 0 < 𝔰.r ^ 2 := pow_pos Fintype.card_pos 2
  refine (lintegral_decay_le 𝔰.besselGraphMeasure (j := j) (isProperMap_besselPairHom_fst x)
    (by dsimp only [Shape.r] at hr ⊢; omega) (frameEquiv (x⁻¹ * y))).trans_eq' ?_
  refine lintegral_congr fun s ↦ ?_
  rw [hj_apply, show frameEquiv (ε := ε) (x⁻¹ * s.val.fst * x) * frameEquiv (ε := ε) (x⁻¹ * y) =
      frameEquiv (ε := ε) (x⁻¹ * (s.val.fst * y)) from
    (frameEquiv.map_mul _ _).symm.trans (congrArg frameEquiv (by
      rw [mul_assoc, mul_assoc, mul_inv_cancel_left]))]

variable {l rep v} {excess : ℕ}

/-- If `l` has the gap `500 r ^ 3 + excess` (`HasLargeGap`), its coefficient `c_λ`, which is
`l.dsCoeffInFrame`, satisfies `|c_λ(g)| ≤ (2 / ‖g‖) ^ (j + 9 r ^ 2)` for `j ≤ excess`, the norm
being read in the frame of signs `ε`. -/
lemma norm_dsCoeffInFrame_le (h_gap : l.HasLargeGap excess) {j : ℕ} (hj : j ≤ excess) (g : 𝔰.G₁) :
    ‖l.dsCoeffInFrame g‖ ≤
      (2 / ‖(frameEquiv (ε := ε) g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex ℂ)‖) ^
        (j + 9 * 𝔰.r ^ 2) := by
  have h_sq : 𝔰.r ^ 2 ≤ 𝔰.r ^ 3 := pow_le_pow_right₀ Fintype.card_pos (by omega)
  have h_exponent : j + 9 * 𝔰.r ^ 2 ≤ gapThreshold 𝔰.BesselIndex excess := by
    dsimp only [gapThreshold, Shape.r] at h_sq ⊢
    omega
  exact norm_dsCoeff_le_pow h_gap (mod_cast h_exponent) _

/-- For a continuous representation `rep`, the integrand `besselIntegrand l rep x v y s`, which is
`c_λ(x⁻¹ s y) π(s)⁻¹ v` with `c_λ = l.dsCoeffInFrame`, is jointly continuous in `y` and `s`. -/
lemma continuous_besselIntegrand (h_cont : Continuous rep) :
    Continuous (besselIntegrand l rep x v).uncurry := by
  have : ContinuousMul 𝔰.G₁ := continuousMul_G₁
  change Continuous fun q : 𝔰.G₁ × 𝔰.besselGraph ↦
    l.dsCoeffInFrame (x⁻¹ * (q.snd.val.fst * q.fst)) •
      wave (-simpleRootSum q.snd.val.fst) • WithLp.toLp 2 ((rep q.snd.val.snd⁻¹).val *ᵥ v.ofLp)
  fun_prop [simpleRootSum, wave, continuous_dsCoeffInFrame]

/-- For a unit vector `v`, the norm of the integrand `c_λ(x⁻¹ s y) π(s)⁻¹ v` is `|c_λ(x⁻¹ s y)|`,
as `π` is unitary. -/
lemma enorm_besselIntegrand (hv_norm : ‖v‖ = 1) (y : 𝔰.G₁) (s : 𝔰.besselGraph) :
    ‖besselIntegrand l rep x v y s‖ₑ = ‖l.dsCoeffInFrame (x⁻¹ * (s.val.fst * y))‖ₑ := by
  rw [besselIntegrand, ← ofReal_norm, norm_smul, norm_smul, norm_wave, one_mul,
    Unitary.norm_map, hv_norm, mul_one, ofReal_norm]

/-- For a unit vector `v` and a parameter `l` of gap `500 r³ + excess`, the integral over `R` of the
norm of `besselIntegrand l rep x v y` is at most `16 ^ (9 r ^ 2)` times `besselBallVolume x`, the
volume of `{‖x⁻¹ s x - 1‖ ≤ 1}` in `R`. -/
lemma lintegral_enorm_besselIntegrand_le (hv_norm : ‖v‖ = 1) (h_gap : l.HasLargeGap excess)
    (y : 𝔰.G₁) :
    ∫⁻ s : 𝔰.besselGraph, ‖besselIntegrand l rep x v y s‖ₑ ∂𝔰.besselGraphMeasure ≤
      .ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x := by
  refine (lintegral_mono fun s ↦ ?_).trans (lintegral_decay_le_besselBallVolume x y)
  rw [enorm_besselIntegrand x hv_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [zero_add] using norm_dsCoeffInFrame_le h_gap (Nat.zero_le excess) _)

/-- For a continuous representation `rep`, a unit vector `v` and a parameter `l` of gap
`500 r³ + excess`, the integral over `R` defining `besselAverage l rep x v y` converges
absolutely. -/
lemma integrable_besselIntegrand (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) (y : 𝔰.G₁) :
    Integrable (besselIntegrand l rep x v y) 𝔰.besselGraphMeasure :=
  ⟨((continuous_besselIntegrand x h_cont).uncurry_left y).aestronglyMeasurable,
    (lintegral_enorm_besselIntegrand_le x hv_norm h_gap y).trans_lt
      (mul_lt_top ofReal_lt_top (besselBallVolume_ne_top x).lt_top)⟩

private lemma besselValueRep_mul_val (k₁ k₂ : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (w : EuclideanSpace ℂ I) :
    (besselValueRep rep (k₁ * k₂)).val w =
      (besselValueRep rep k₁).val ((besselValueRep rep k₂).val w) := by
  rw [(besselValueRep rep).map_mul k₁ k₂, Submonoid.coe_mul, mul_apply_eq_comp]

/-- Conjugating a matrix coefficient exchanges its vectors and inverts the group element. -/
private lemma conj_inner_besselValueRep (k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ)) (u w : EuclideanSpace ℂ I) :
    conj ⟪u, (besselValueRep rep k).val w⟫_ℂ = ⟪w, (besselValueRep rep k⁻¹).val u⟫_ℂ := by
  rw [inner_conj_symm, map_inv]
  exact (ContinuousLinearMap.adjoint_inner_right (besselValueRep rep k).val w u).symm

/-- Let `rep` be a continuous unitary representation of `H` on `ℂ^I`, `v` a unit vector of `ℂ^I`,
`x` a point of `G₁`, and `l = 2λ` a parameter with coefficient `c_λ = l.dsCoeffInFrame` and large
gap. For `s = (g, h)` in `R` let `π(s)` be the scalar `wave (simpleRootSum g)` times the operator
`besselValueRep rep h` of `rep h`. Let `W = besselAverage l rep x v`, that is,
`W(y) = ∫_R c_λ(x⁻¹ t y) π(t)⁻¹ v dt` for the measure `du dh` on `R = 𝖴 H`. Then
`W(s y) = π(s) W(y)` for all `s` in `R` and `y` in `G₁`. -/
lemma besselAverage_mul (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) (s : 𝔰.besselGraph) (y : 𝔰.G₁) :
    besselAverage l rep x v (s.val.fst * y) =
      wave (simpleRootSum s.val.fst) •
        (besselValueRep rep s.val.snd).val (besselAverage l rep x v y) := by
  -- Substitute `t * s⁻¹` for `t`; the measure is right invariant and `simpleRootSum` is additive.
  have h_wave (t : 𝔰.besselGraph) : wave (-simpleRootSum (t.val.fst * s.val.fst⁻¹)) =
      wave (simpleRootSum s.val.fst) * wave (-simpleRootSum t.val.fst) := by
    rw [simpleRootSum_mul (besselGraph_fst_mem_besselS t) (inv_mem (besselGraph_fst_mem_besselS s)),
      Filling.simpleRootSum_inv s.val.fst (besselGraph_fst_mem_besselS s), wave, wave, wave,
      ← Complex.exp_add]
    congr 1
    simp only [map_neg, map_add, neg_add, neg_neg]
    ring
  have h_point (t : 𝔰.besselGraph) : besselIntegrand l rep x v (s.val.fst * y) (t * s⁻¹) =
      wave (simpleRootSum s.val.fst) •
        (besselValueRep rep s.val.snd).val (besselIntegrand l rep x v y t) := by
    dsimp only [besselIntegrand]
    have h_fst : (t * s⁻¹ : 𝔰.besselGraph).val.fst = t.val.fst * s.val.fst⁻¹ := rfl
    have h_snd : ((t * s⁻¹ : 𝔰.besselGraph).val.snd)⁻¹ = s.val.snd * t.val.snd⁻¹ := by
      change (t.val.snd * s.val.snd⁻¹)⁻¹ = _
      rw [_root_.mul_inv_rev, inv_inv]
    rw [h_fst, h_snd, mul_assoc t.val.fst, inv_mul_cancel_left, h_wave t,
      besselValueRep_mul_val, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
      smul_smul, smul_smul, smul_smul]
    refine congrArg (· • _) ?_
    ring
  rw [besselAverage, besselAverage, ← integral_mul_right_eq_self _ s⁻¹, funext h_point,
    integral_smul, integral_comp_comm _ (integrable_besselIntegrand x h_cont hv_norm h_gap y)]

/-- Let `rep` be a continuous unitary representation of `H`, `v` a unit vector, and `l = 2λ` a
parameter with coefficient `c_λ = l.dsCoeffInFrame` and large gap. Let `π` be the representation of
`R = 𝖴 H` that is `rep` on `H` and the character `ψ(u) = exp (σ - conj σ)`, `σ = simpleRootSum u`,
on the unipotent group `𝖴`. Then `W = besselAverage l rep x v`, given by
`W(y) = ∫_R c_λ(x⁻¹ s y) π(s)⁻¹ v ds`, is a Bessel function: it is bounded and measurable, with
`W(u y) = ψ(u) W(y)` for `u` in `𝖴` and `W(h y) = rep h W(y)` for `h` in `H`. -/
lemma isBesselFunction_besselAverage (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) : IsBesselFunction rep (besselAverage l rep x v) where
  stronglyMeasurable := by
    exact (continuous_besselIntegrand x h_cont).stronglyMeasurable.integral_prod_right
  bounded :=
    have h_le (y : 𝔰.G₁) : ‖besselAverage l rep x v y‖ₑ ≤
        .ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x :=
      (eNorm_integral_le_lintegral_eNorm _).trans
        (lintegral_enorm_besselIntegrand_le x hv_norm h_gap y)
    ⟨_, fun y ↦ toReal_mono (mul_ne_top ofReal_ne_top (besselBallVolume_ne_top x)) (h_le y)⟩
  map_unipotent_mul s hs y := by
    have h := besselAverage_mul x h_cont hv_norm h_gap (𝔰.besselGraphChart ⟨⟨s, hs⟩, 1⟩) y
    simp only [Shape.besselGraphChart_apply_coe, map_one, one_mul, OneMemClass.coe_one,
      one_apply_eq_self] at h
    exact h
  map_unitary_mul k y := by
    have h := besselAverage_mul x h_cont hv_norm h_gap (𝔰.besselGraphChart ⟨1, k⟩) y
    simp only [Shape.besselGraphChart_apply_coe, OneMemClass.coe_one, mul_one,
      simpleRootSum_eq_zero_of_mem_besselH (toBesselH_mem k), wave, map_zero, sub_self,
      Complex.exp_zero, one_smul] at h
    exact h

/-- The reproducing identity of the coefficient `c_λ = l.dsCoeffInFrame` of a parameter `l` with
large gap and formal degree `deg`: `∫ deg c_λ(a⁻¹) c_λ(g a) da = c_λ(g)` for all `g` in `G₁`. -/
lemma integral_formalDegree_mul_dsCoeffInFrame_mul (h_gap : l.HasLargeGap excess) (g : 𝔰.G₁) :
    ∫ a : 𝔰.G₁, l.formalDegree * l.dsCoeffInFrame a⁻¹ * l.dsCoeffInFrame (g * a) =
      l.dsCoeffInFrame g := by
  have h := dsCoeff_schur_orthogonality h_gap (frameEquiv g) 1
  rw [← integral_comp_frameEquiv (J := 𝔰.J₁)] at h
  simp_rw [mul_comm _ (conj _), ← dsCoeff_inv h_gap] at h
  simpa [dsCoeffInFrame, mul_assoc, integral_const_mul] using h

/-- For a parameter `l` with large gap, convolution with the kernel `deg c_λ` (formal degree times
coefficient `c_λ = l.dsCoeffInFrame`) reproduces the integrand of `besselAverage` at each `s` in
`R`: `∫ deg c_λ(a⁻¹) besselIntegrand(y a, s) da = besselIntegrand(y, s)`. -/
lemma integral_formalDegree_smul_besselIntegrand_mul (h_gap : l.HasLargeGap excess) (y : 𝔰.G₁)
    (s : 𝔰.besselGraph) :
    ∫ a : 𝔰.G₁, (l.formalDegree * l.dsCoeffInFrame a⁻¹) • besselIntegrand l rep x v (y * a) s =
      besselIntegrand l rep x v y s := by
  have h_eq (a : 𝔰.G₁) :
      (l.formalDegree * l.dsCoeffInFrame a⁻¹) • besselIntegrand l rep x v (y * a) s =
        (l.formalDegree * l.dsCoeffInFrame a⁻¹ *
          l.dsCoeffInFrame (x⁻¹ * (s.val.fst * y) * a)) •
          (wave (-simpleRootSum s.val.fst) • (besselValueRep rep s.val.snd⁻¹).val v) := by
    dsimp only [besselIntegrand]
    rw [smul_smul, ← mul_assoc s.val.fst y a, ← mul_assoc x⁻¹]
  simp_rw [h_eq]
  rw [integral_smul_const,
    integral_formalDegree_mul_dsCoeffInFrame_mul h_gap (x⁻¹ * (s.val.fst * y))]
  rfl

/-- For any continuous integrable kernel `f : 𝔰.G₁ → ℂ`, the product
`(a, s) ↦ f a • besselIntegrand l rep x v (y * a) s` is jointly integrable on `G₁ × R`. -/
private lemma integrable_uncurry_smul_besselIntegrand {f : 𝔰.G₁ → ℂ} (hf_cont : Continuous f)
    (hf_int : Integrable f) (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) (y : 𝔰.G₁) :
    Integrable (Function.uncurry fun (a : 𝔰.G₁) (s : 𝔰.besselGraph) ↦
        f a • besselIntegrand l rep x v (y * a) s)
      (volume.prod 𝔰.besselGraphMeasure) := by
  have h_joint_cont : Continuous (Function.uncurry fun (a : 𝔰.G₁) (s : 𝔰.besselGraph) ↦
      f a • besselIntegrand l rep x v (y * a) s) :=
    continuous_uncurry_smul_mul_left hf_cont (continuous_besselIntegrand x h_cont) y
  refine ⟨h_joint_cont.aestronglyMeasurable, (lintegral_prod_le _).trans_lt ?_⟩
  calc ∫⁻ a : 𝔰.G₁, ∫⁻ s : 𝔰.besselGraph,
        ‖f a • besselIntegrand l rep x v (y * a) s‖ₑ ∂𝔰.besselGraphMeasure
    _ ≤ ∫⁻ a : 𝔰.G₁, ‖f a‖ₑ *
        (.ofReal (16 ^ (9 * 𝔰.r ^ 2)) * besselBallVolume (ε := ε) x) := by
      simp_rw [eNorm_smul, lintegral_const_mul' _ _ eNorm_ne_top]
      exact lintegral_mono fun a ↦
        mul_le_mul' le_rfl (lintegral_enorm_besselIntegrand_le x hv_norm h_gap (y * a))
    _ < ∞ := by
      rw [lintegral_mul_const _ (show Measurable fun a : 𝔰.G₁ ↦ ‖f a‖ₑ from
        (continuous_eNorm.comp hf_cont).measurable)]
      exact mul_lt_top hf_int.hasFiniteIntegral
        (mul_lt_top ofReal_lt_top (besselBallVolume_ne_top x).lt_top)

/-- Let `rep` be a continuous unitary representation of `H` on `ℂ^I`, `v` a unit vector of `ℂ^I`,
`x` a point of `G₁`, and `l = 2λ` a parameter with coefficient `c_λ = l.dsCoeffInFrame`, formal
degree `deg` and large gap. Let `W = besselAverage l rep x v`. Then convolution with the idempotent
kernel `e_λ = deg c_λ` reproduces `W`: `∫ e_λ(a⁻¹) W(y a) da = W(y)` for all `y` in `G₁`. -/
lemma convolve_besselAverage (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) :
    convolve (besselAverage l rep x v) (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) =
      besselAverage l rep x v := by
  have : ContinuousMul 𝔰.G₁ := continuousMul_G₁
  have : ContinuousInv 𝔰.G₁ := continuousInv_G₁
  funext y
  -- The double integral converges, by the covering bound and the integrability of the kernel.
  have h_ker_cont : Continuous fun a : 𝔰.G₁ ↦ (l.formalDegree : ℂ) * l.dsCoeffInFrame a⁻¹ :=
    continuous_const.fun_mul (continuous_dsCoeffInFrame.comp continuous_inv)
  have h_int := integrable_uncurry_smul_besselIntegrand x h_ker_cont
    (isIdempotentKernel_dsCoeffInFrame h_gap).integrable.comp_inv h_cont hv_norm h_gap y
  -- Exchange the two integrals and use the product formula of the kernel `deg * c_λ`.
  simp only [besselAverage, convolve, ← integral_smul, integral_integral_swap h_int,
    integral_formalDegree_smul_besselIntegrand_mul x h_gap y]

/-- For a unit vector `v`, the norm of `besselAverage l rep x v y` is at most the integral of
`|c_λ(x⁻¹ s y)|` over `s` in `R`, where `c_λ = l.dsCoeffInFrame`. -/
lemma enorm_besselAverage_le (hv_norm : ‖v‖ = 1) (y : 𝔰.G₁) :
    ‖besselAverage l rep x v y‖ₑ ≤
      ∫⁻ s : 𝔰.besselGraph, ‖l.dsCoeffInFrame (x⁻¹ * (s.val.fst * y))‖ₑ
        ∂𝔰.besselGraphMeasure := by
  simp_rw [← enorm_besselIntegrand (rep := rep) x hv_norm]
  exact eNorm_integral_le_lintegral_eNorm _

/-- Let `rep` be a continuous unitary representation of `H`, `v` a unit vector, and `l = 2λ` a
parameter with coefficient `c_λ = l.dsCoeffInFrame` and large gap. Then
`W = besselAverage l rep x v`, given by `W(y) = ∫_R c_λ(x⁻¹ s y) π(s)⁻¹ v ds` with `π` the unitary
representation of `R = 𝖴 H` in `besselIntegrand`, is integrable for `besselQuotMeasure`, the measure
on G₁ that computes integrals over 𝖴∖G₁. -/
lemma integrable_besselAverage (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) : Integrable (besselAverage l rep x v) besselQuotMeasure := by
  -- The upper bound of `‖W‖` unfolds to the integral of `|c_λ|` over G₁.
  refine ⟨(isBesselFunction_besselAverage x h_cont hv_norm
    h_gap).stronglyMeasurable.aestronglyMeasurable, ?_⟩
  calc _ ≤ ∫⁻ y : 𝔰.G₁, ∫⁻ s : 𝔰.besselGraph, ‖l.dsCoeffInFrame (x⁻¹ * (s.val.fst * y))‖ₑ
          ∂𝔰.besselGraphMeasure ∂besselQuotMeasure :=
      lintegral_mono (enorm_besselAverage_le x hv_norm)
    _ = ∫⁻ g : 𝔰.G₁, ‖l.dsCoeffInFrame g‖ₑ :=
      (lintegral_unfold_besselGraphMeasure (‖l.dsCoeffInFrame ·‖ₑ)
        (continuous_eNorm.comp continuous_dsCoeffInFrame).measurable).symm
    _ < ∞ := (integrable_dsCoeffInFrame h_gap).hasFiniteIntegral

/-- Let `rep` be a continuous unitary representation of `H`, `v` a unit vector, and `l` of large
gap, with `deg = l.formalDegree`, `c_λ = l.dsCoeffInFrame` and `W = besselAverage l rep x v`. Then
for `y` in G₁ the integral over `s` in `R` of `conj (deg c_λ(x⁻¹ s y)) ⟪v, W(s y)⟫` is
`deg ‖W y‖ ^ 2`. -/
private lemma integral_conj_mul_inner_besselAverage (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) (y : 𝔰.G₁) :
    ∫ s : 𝔰.besselGraph, conj (l.formalDegree * l.dsCoeffInFrame (x⁻¹ * (s.val.fst * y))) *
        ⟪v, besselAverage l rep x v (s.val.fst * y)⟫_ℂ ∂𝔰.besselGraphMeasure =
      l.formalDegree * (‖besselAverage l rep x v y‖ ^ 2 : ℂ) := by
  have h_point (s : 𝔰.besselGraph) :
      conj (l.formalDegree * l.dsCoeffInFrame (x⁻¹ * (s.val.fst * y))) *
          ⟪v, besselAverage l rep x v (s.val.fst * y)⟫_ℂ =
        l.formalDegree * conj ⟪besselAverage l rep x v y, besselIntegrand l rep x v y s⟫_ℂ := by
    -- Move `π(s)` to the other side of the inner product, as `π(s)⁻¹ = π(s)*`.
    have h_wave_conj : conj (wave (-simpleRootSum s.val.fst)) =
        wave (simpleRootSum s.val.fst) := by
      simp only [wave, ← Complex.exp_conj, map_sub, map_neg, starRingEnd_self_apply,
        neg_sub_neg]
    dsimp only [besselIntegrand]
    rw [besselAverage_mul x h_cont hv_norm h_gap s y, inner_smul_right, inner_smul_right,
      inner_smul_right, map_mul, map_mul, map_mul, Complex.conj_ofReal, h_wave_conj,
      conj_inner_besselValueRep, inv_inv]
    ring
  simp_rw [h_point, integral_const_mul, integral_conj,
    integral_inner (integrable_besselIntegrand x h_cont hv_norm h_gap y), inner_conj_symm]
  exact congrArg _ (inner_self_eq_norm_sq_to_K (besselAverage l rep x v y))

/-- The norm is a period. Let `rep` be a continuous unitary representation of `H`, `v` a unit
vector, and `l = 2λ` a parameter with coefficient `c_λ = l.dsCoeffInFrame`, formal degree `deg` and
large gap. Let `W = besselAverage l rep x v`. Then `deg ‖W‖₂ ^ 2 = ⟪v, W(x)⟫`, the norm being that
of L²(𝖴∖G₁), computed by `besselQuotMeasure`. -/
lemma formalDegree_mul_integral_norm_sq_besselAverage (h_cont : Continuous rep) (hv_norm : ‖v‖ = 1)
    (h_gap : l.HasLargeGap excess) :
    ((l.formalDegree * ∫ y : 𝔰.G₁, ‖besselAverage l rep x v y‖ ^ 2 ∂besselQuotMeasure : ℝ) : ℂ) =
      ⟪v, besselAverage l rep x v x⟫_ℂ := by
  have : ContinuousMul 𝔰.G₁ := continuousMul_G₁
  -- Insert the integral for one factor of `⟪W y, W y⟫`, unfold, and use that `e_λ` reproduces `W`
  -- at the point `x`.
  set W : 𝔰.G₁ → EuclideanSpace ℂ I := besselAverage l rep x v
  have hW : IsBesselFunction rep W := isBesselFunction_besselAverage x h_cont hv_norm h_gap
  have h_kernel : IsIdempotentKernel fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g :=
    isIdempotentKernel_dsCoeffInFrame h_gap
  -- `Φ` is the integrand of `deg * ⟪W, W⟫` after one factor has been unfolded to G₁.
  let Φ (g : 𝔰.G₁) : ℂ := conj (l.formalDegree * l.dsCoeffInFrame (x⁻¹ * g)) * ⟪v, W g⟫_ℂ
  have hΦ_int : Integrable Φ :=
    (conjCLE.integrable_comp_iff.2 (h_kernel.integrable.comp_mul_left x⁻¹)).mul_of_top_left
      (hW.memLp_top.const_inner v)
  have h_insert (y : 𝔰.G₁) : ∫ s : 𝔰.besselGraph, Φ (s.val.fst * y) ∂𝔰.besselGraphMeasure =
      l.formalDegree * (‖W y‖ ^ 2 : ℂ) :=
    integral_conj_mul_inner_besselAverage x h_cont hv_norm h_gap y
  calc _ = ∫ y : 𝔰.G₁, ∫ s : 𝔰.besselGraph, Φ (s.val.fst * y)
          ∂𝔰.besselGraphMeasure ∂besselQuotMeasure := by
        simp_rw [h_insert, integral_const_mul, ← Complex.ofReal_pow, integral_complex_ofReal,
          Complex.ofReal_mul]
    _ = ∫ g : 𝔰.G₁, Φ g :=
      (measurePreserving_unfold_besselGraphMeasure (𝔰 := 𝔰)).integral_integral_comp hΦ_int
    _ = ∫ a : 𝔰.G₁, ⟪v, (l.formalDegree * l.dsCoeffInFrame a⁻¹) • W (x * a)⟫_ℂ := by
      rw [← integral_mul_left_eq_self _ x]
      simp only [Φ, inv_mul_cancel_left, inner_smul_right, ← h_kernel.apply_inv]
    _ = ⟪v, convolve W (fun g : 𝔰.G₁ ↦ l.formalDegree * l.dsCoeffInFrame g) x⟫_ℂ :=
      integral_inner (hW.integrable_smul h_kernel.integrable.comp_inv x) v
    _ = ⟪v, W x⟫_ℂ := by rw [convolve_besselAverage x h_cont hv_norm h_gap]

/-- If the matrix coefficients `⟪v, rep k v⟫` are the discrete series coefficients of `u`, then `v`
is a unit vector. -/
lemma norm_eq_one_of_inner_eq_dsCoeff {u : HCParam (1 : 𝔰.κ → ℤˣ)}
    (hv : ∀ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), ⟪v, (besselValueRep rep k).val v⟫_ℂ = u.dsCoeff k) :
    ‖v‖ = 1 := by
  have h_inner : ⟪v, v⟫_ℂ = 1 := by
    simpa only [map_one, OneMemClass.coe_one, one_apply_eq_self] using (hv 1).trans dsCoeff_one
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), h_inner, RCLike.one_re, Real.sqrt_one]

/-- Let `rep` be a continuous unitary representation of `H` on `ℂ^I`, `v` a unit vector of `ℂ^I`
such that `⟪v, rep k v⟫` is the coefficient of the parameter `u` at each `k` in `H`, `x` a point of
`G₁`, and `l = 2λ` a parameter with coefficient `c_λ = l.dsCoeffInFrame` and large gap. Let `π` be
the representation of `R = 𝖴 H` that is `rep` on `H` and the character `g ↦ exp (σ - conj σ)`,
`σ = simpleRootSum g`, on `𝖴`, and let `W = besselAverage l rep x v`. Then the period
`∫_R c_λ(x⁻¹ s x) ⟪v, π(s)⁻¹ v⟫ ds`, written with `l.laplaceIntegrand`, is `⟪v, W(x)⟫`. -/
private lemma integral_laplaceIntegrand_eq_inner_besselAverage (h_cont : Continuous rep)
    (h_gap : l.HasLargeGap excess) {u : HCParam (1 : 𝔰.κ → ℤˣ)}
    (hv : ∀ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), ⟪v, (besselValueRep rep k).val v⟫_ℂ = u.dsCoeff k)
    (hv_norm : ‖v‖ = 1) :
    ∫ s : 𝔰.besselGraph, l.laplaceIntegrand u (besselPairHom x)
      (fun s' : 𝔰.besselGraph ↦ simpleRootSum s'.val.fst - conj (simpleRootSum s'.val.fst)) s
      ∂𝔰.besselGraphMeasure = ⟪v, besselAverage l rep x v x⟫_ℂ := by
  -- The period is `⟪v, W x⟫`, as `conj c_u(h) = conj ⟪v, π(h) v⟫ = ⟪v, π(h)⁻¹ v⟫`.
  rw [besselAverage, ← integral_inner (integrable_besselIntegrand x h_cont hv_norm h_gap x)]
  refine integral_congr_ae (.of_forall fun s ↦ ?_)
  have h_fst : (besselPairHom (ε := ε) x s).fst = frameEquiv (x⁻¹ * (s.val.fst * x)) := by
    change frameEquiv (x⁻¹ * s.val.fst * x) = _
    rw [mul_assoc]
  have h_snd : u.dsCoeff (besselPairHom (ε := ε) x s).snd =
      ⟪v, (besselValueRep rep s.val.snd).val v⟫_ℂ := (hv s.val.snd).symm
  have h_exp : cexp (-(simpleRootSum s.val.fst - conj (simpleRootSum s.val.fst))) =
      wave (-simpleRootSum s.val.fst) := by
    rw [wave, map_neg, neg_sub_neg, neg_sub]
  dsimp only [laplaceIntegrand, besselIntegrand]
  rw [h_fst, ← dsCoeffInFrame, h_snd, conj_inner_besselValueRep, h_exp, inner_smul_right,
    inner_smul_right]
  ring

/-- Let `rep` be a continuous unitary representation of `H` on `ℂ^I`, `v` a vector of `ℂ^I` such
that `⟪v, rep k v⟫` is the coefficient of the parameter `u` at each `k` in `H`, and `l = 2λ` a
parameter with coefficient `c_λ = l.dsCoeffInFrame` and large gap. Let `π` be the representation of
`R = 𝖴 H` that is `rep` on `H` and the character `g ↦ exp (σ - conj σ)`, `σ = simpleRootSum g`, on
`𝖴`. Let `W = besselAverage l rep x v`. Suppose that `besselBallVolume x`, the volume of
`{‖x⁻¹ s x - 1‖ ≤ 1}` in `R`, is at most `P` times the modulus of the period
`∫_R c_λ(x⁻¹ s x) ⟪v, π(s)⁻¹ v⟫ ds`. Then it is at most `P` times the formal degree of `l` times
`‖W‖₂ ^ 2`, the norm being that of L²(𝖴∖G₁). -/
lemma besselBallVolume_le_of_period (h_cont : Continuous rep) (h_gap : l.HasLargeGap excess)
    {u : HCParam (1 : 𝔰.κ → ℤˣ)} {P : ℝ}
    (hv : ∀ k : U (1 : Matrix 𝔰.κ 𝔰.κ ℂ), ⟪v, (besselValueRep rep k).val v⟫_ℂ = u.dsCoeff k)
    (h_period : 𝔰.besselGraphMeasure.real
        {s : 𝔰.besselGraph | ‖(subOnePair (besselPairHom (ε := ε) x) s).fst‖ ≤ 1} ≤
      P * ‖∫ s : 𝔰.besselGraph, l.laplaceIntegrand u (besselPairHom x)
        (fun s' : 𝔰.besselGraph ↦ simpleRootSum s'.val.fst - conj (simpleRootSum s'.val.fst)) s
        ∂𝔰.besselGraphMeasure‖) :
    besselBallVolume (ε := ε) x ≤ .ofReal P *
      (.ofReal l.formalDegree *
        ∫⁻ y : 𝔰.G₁, ‖besselAverage l rep x v y‖ₑ ^ 2 ∂besselQuotMeasure) := by
  have hv_norm : ‖v‖ = 1 := norm_eq_one_of_inner_eq_dsCoeff hv
  have h_deg : 0 ≤ l.formalDegree := (formalDegree_pos h_gap).le
  have h_inner : ∫ s : 𝔰.besselGraph, l.laplaceIntegrand u (besselPairHom x)
      (fun s' : 𝔰.besselGraph ↦ simpleRootSum s'.val.fst - conj (simpleRootSum s'.val.fst)) s
      ∂𝔰.besselGraphMeasure = ⟪v, besselAverage l rep x v x⟫_ℂ :=
    integral_laplaceIntegrand_eq_inner_besselAverage x h_cont h_gap hv hv_norm
  have h_nonneg :
      0 ≤ l.formalDegree * ∫ y : 𝔰.G₁, ‖besselAverage l rep x v y‖ ^ 2 ∂besselQuotMeasure :=
    mul_nonneg h_deg (integral_nonneg fun y ↦ sq_nonneg _)
  rw [h_inner, ← formalDegree_mul_integral_norm_sq_besselAverage x h_cont hv_norm h_gap,
    Complex.norm_of_nonneg h_nonneg] at h_period
  -- The set in `h_period` is the ball of `besselBallVolume`, by the definition of `subOnePair`.
  rwa [lintegral_enorm_sq (integrable_besselAverage x h_cont hv_norm h_gap)
      (isBesselFunction_besselAverage x h_cont hv_norm h_gap).memLp_top,
    ← ENNReal.ofReal_mul h_deg, ← ENNReal.ofReal_mul' h_nonneg,
    le_ofReal_iff_toReal_le (besselBallVolume_ne_top x) (measureReal_nonneg.trans h_period)]

end New.DiscreteSeries

end
