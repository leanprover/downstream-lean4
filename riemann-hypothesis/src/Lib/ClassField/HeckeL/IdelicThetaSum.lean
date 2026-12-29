module

import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
import TauCeti.NumberTheory.NumberField.Global.Ideles.ThetaSum
public import Lib.Adelic.Adeles.IdeleModulus

/-!
# Idelic theta sums over principal ideles as Riemann sums

This file provides the lattice-sum estimate behind the continuation of Hecke `L`-functions to
`s = 1`. Ideles are pairs of a unit of the Minkowski space `mixedSpace K` and a finite idele. The
file defines the principal ideles, the module of an idele, an adelic tent and its theta sum over
the principal ideles, and delegates the discreteness of principal ideles and the Riemann-sum
approximation of `thetaSum d (r / 3) b` to Tau Ceti's
`TauCeti.GlobalNumberFields.exists_abs_sub_thetaSum_le_mul_rpow`.

## Main definitions and results

* `New.ZetaIntegral.principalIdeles`: the image of `Kˣ` in the idele group;
  `New.ZetaIntegral.ideleModule` is the module of an idele.
* `New.ZetaIntegral.adelicTent r d`: a tent of height and radius `r` at `1` times the indicator of
  `d * (x - 1) ∈ Ô`.
* `New.ZetaIntegral.thetaSum d r b`: the sum of the tent over the coset of `b` modulo the
  principal ideles. `New.ZetaIntegral.exists_abs_sub_thetaSum_le`: `thetaSum d (r / 3) b`
  depends only on the module `l` of `b`, up to an error: for each `l > 0` some `i` has
  `|i - thetaSum d (r / 3) b| ≤ C * l ^ δ * |thetaSum d r b|` for all `b` of module `l`.

Notions from other files:
* `New.finIdeleAbs`: The module |x| of a finite idele x: the adelic absolute value of the idele with
  finite part x and component 1 at infinity.
* `New.Ô`: The subring Ô of finite adeles of K that are integral at every finite place.

## Relation to the literature

Known; see `Lib.ClassField.HeckeL.ContinuationAtOne` for sources.
-/

@[expose] public section

noncomputable section

section IdelicThetaSum

open NumberField mixedEmbedding Algebra Units Continuous Real IsDedekindDomain
open scoped NNReal

namespace New.ZetaIntegral

/-! ### The principal ideles, the module and the test function -/

/-- The subgroup of principal ideles: the image of K^× in the idele group. -/
def principalIdeles (K : Type*) [Field K] [NumberField K] : Subgroup ((mixedSpace K)ˣ × (𝔸f K)ˣ) :=
  ((Units.map (mixedEmbedding K).toMonoidHom).prod principalIdele).range

variable {K : Type*} [Field K] [NumberField K]
  (r : ℝ) (d : (𝔸f K)ˣ) (a : (mixedSpace K)ˣ × (𝔸f K)ˣ)

/-- The module of an idele, a homomorphism to ℝ: the absolute value of the norm to ℝ of its
infinite part times the module `New.finIdeleAbs` of its finite part. -/
def ideleModule : (mixedSpace K)ˣ × (𝔸f K)ˣ →* ℝ :=
  (normHom.toMonoidHom.comp ((Algebra.norm ℝ).comp (coeHom (mixedSpace K)))).coprod
    (finIdeleAbs (E := K))

open scoped Classical in
/-- The function on adeles x = (x_∞, x_f) equal to the tent max(r − dist(x_∞, 1), 0) if x_f lies
in 1 + d⁻¹Ô, and 0 otherwise. -/
@[simp]
def adelicTent (x : mixedSpace K × 𝔸f K) : ℝ :=
  if d.val * (x.snd - 1) ∈ Ô K then max (r - dist x.fst 1) 0 else 0

deriving instance PolishSpace for mixedSpace K

/-! ### Bridge to Tau Ceti's idele group -/

/-- Embed a pair `(x_∞, x_f) ∈ (mixedSpace K)ˣ × (𝔸f K)ˣ` into Tau Ceti's idele group
`IdeleGroup (𝓞 K) K`. -/
private def toIdele : (mixedSpace K)ˣ × (𝔸f K)ˣ →* IdeleGroup (𝓞 K) K :=
  ((IdeleGroup.ofInfiniteIdele (𝓞 K) K).comp
    (Units.map (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toMonoidHom)).coprod
    (IdeleGroup.ofFiniteIdele (𝓞 K) K)

private lemma coe_toIdele (b : (mixedSpace K)ˣ × (𝔸f K)ˣ) :
    (toIdele b : AdeleRing (𝓞 K) K) =
      ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm b.fst.val, b.snd.val) :=
  Prod.ext (by simp [toIdele]) (by simp [toIdele])

private lemma toIdele_injective : Function.Injective (toIdele (K := K)) := fun b₁ b₂ h ↦ by
  have hval := congrArg Units.val h
  rw [coe_toIdele, coe_toIdele] at hval
  exact Prod.ext
    (Units.ext ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.injective (congrArg Prod.fst hval)))
    (Units.ext (congrArg Prod.snd hval))

private lemma continuous_toIdele : Continuous (toIdele (K := K)) :=
  ((IdeleGroup.continuous_ofInfiniteIdele (𝓞 K) K).comp
    ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm K).units_map _)).fst'.mul
    (IdeleGroup.continuous_ofFiniteIdele (𝓞 K) K).snd'

private lemma toIdele_principal (x : Kˣ) :
    toIdele (((Units.map (mixedEmbedding K).toMonoidHom).prod principalIdele) x) =
      IdeleGroup.unitEmbedding (𝓞 K) K x := by
  apply Units.ext
  rw [coe_toIdele, IdeleGroup.val_unitEmbedding_apply]
  refine Prod.ext ?_ rfl
  change (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (mixedEmbedding K x) = _
  rw [InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp, RingEquiv.symm_apply_apply]
  rfl

private lemma coe_ideleNorm_toIdele (b : (mixedSpace K)ˣ × (𝔸f K)ˣ) :
    ((TauCeti.GlobalNumberFields.ideleNorm (toIdele b) : ℝ≥0) : ℝ) = ideleModule b := by
  rw [TauCeti.GlobalNumberFields.coe_ideleNorm_eq_mixedEmbedding_norm_mul]
  simp only [coe_toIdele, RingEquiv.apply_symm_apply, HeightOneSpectrum.coe_ideleFiniteCoord]
  rw [← abs_algebraNorm]
  simp [ideleModule, finIdeleAbs_apply]

/-! ### Continuity, positivity and supports -/

/-- The idele norm module `ideleModule a` is strictly positive for any idele `a`. -/
@[simp]
lemma ideleModule_pos : 0 < ideleModule a := mul_pos (a.fst.map (norm ℝ)).norm_pos ideleAbs_pos

/-- The module of an idele is continuous. -/
@[fun_prop]
lemma continuous_ideleModule : Continuous (ideleModule (K := K)) := by
  have h : (ideleModule (K := K) : (mixedSpace K)ˣ × (𝔸f K)ˣ → ℝ) =
      fun b ↦ ((TauCeti.GlobalNumberFields.ideleNorm (toIdele b) : ℝ≥0) : ℝ) :=
    funext fun b ↦ (coe_ideleNorm_toIdele b).symm
  rw [h]
  exact NNReal.continuous_coe.comp <| Units.continuous_val.comp <|
    TauCeti.GlobalNumberFields.continuous_ideleNorm.comp continuous_toIdele

/-- The product formula: a principal idele has module one. -/
@[simp]
lemma ideleModule_principal_eq_one : ∀ γ : principalIdeles K, ideleModule γ.val = 1 := by
  rintro ⟨_, x, rfl⟩
  rw [← coe_ideleNorm_toIdele, toIdele_principal,
    TauCeti.GlobalNumberFields.ideleNorm_unitEmbedding]
  simp

open scoped Classical in
/-- The adelic tent is nonzero exactly on the open ball of radius `r` at infinity
and the coset `1 + d⁻¹ Ô` at the finite places. -/
lemma adelicTent_ne_zero_iff {x : mixedSpace K × 𝔸f K} :
    adelicTent r d x ≠ 0 ↔ dist x.fst 1 < r ∧ d.val * (x.snd - 1) ∈ Ô K := by
  by_cases h : d.val * (x.snd - 1) ∈ Ô K <;> simp [adelicTent, h]

/-! ### Theta sums via Tau Ceti -/

/-- The theta sum of radius `ρ` at an idele `b`: the sum of the tent `adelicTent ρ d` over the coset
of `b` modulo the principal ideles. -/
def thetaSum (ρ : ℝ) (b : (mixedSpace K)ˣ × (𝔸f K)ˣ) : ℝ :=
  ∑' γ : principalIdeles K, adelicTent ρ d ((γ.val * b).map val val)

private lemma discreteTopology_principalIdeles : DiscreteTopology (principalIdeles K) := by
  let f : principalIdeles K → IdeleGroup.principalSubgroup (𝓞 K) K := fun γ ↦
    ⟨toIdele γ.val, by
      obtain ⟨x, hx⟩ := γ.property
      exact ⟨x, by rw [← hx, toIdele_principal]⟩⟩
  exact .of_continuous_injective (f := f)
    ((continuous_toIdele.comp continuous_subtypeVal).subtype_mk _)
    fun _ _ h ↦ Subtype.ext (toIdele_injective (congrArg Subtype.val h))

private lemma adelicTent_toIdele (ρ : ℝ) (b : (mixedSpace K)ˣ × (𝔸f K)ˣ) :
    TauCeti.GlobalNumberFields.adelicTent d ρ (toIdele b) =
      adelicTent ρ d (b.map val val) := by
  classical
  by_cases h : d.val * (b.snd.val - 1) ∈ Ô K
  · have h' : (d : 𝔸f K) * ((toIdele b : AdeleRing (𝓞 K) K).2 - 1) ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K := by
      rw [coe_toIdele]
      exact h
    rw [TauCeti.GlobalNumberFields.adelicTent_of_mem h', coe_toIdele, RingEquiv.apply_symm_apply]
    simp [adelicTent, h]
  · have h' : (d : 𝔸f K) * ((toIdele b : AdeleRing (𝓞 K) K).2 - 1) ∉
        FiniteAdeleRing.integralAdeles (𝓞 K) K := by
      rw [coe_toIdele]
      exact h
    rw [TauCeti.GlobalNumberFields.adelicTent_of_notMem h']
    simp [adelicTent, h]

private lemma thetaSum_eq_tauCeti (ρ : ℝ) (b : (mixedSpace K)ˣ × (𝔸f K)ˣ) :
    thetaSum d ρ b = TauCeti.GlobalNumberFields.thetaSum d ρ (toIdele b) := by
  let e : Kˣ ≃ principalIdeles K :=
    (MonoidHom.ofInjective (f := (Units.map (mixedEmbedding K).toMonoidHom).prod principalIdele)
      fun x y h ↦ Units.ext (mixedEmbedding_injective K
        (congrArg (fun p : (mixedSpace K)ˣ × (𝔸f K)ˣ ↦ p.fst.val) h))).toEquiv
  rw [thetaSum, TauCeti.GlobalNumberFields.thetaSum_def, ← e.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  rw [← adelicTent_toIdele, map_mul]
  congr 2
  exact toIdele_principal x

/-- The principal ideles are discrete. Let `0 < r < 1` and let `thetaSum d ρ b` be the sum of the
adelic tent of radius `ρ` over the coset of `b` modulo the principal ideles. There are `δ > 0` and
`C` such that for every `l > 0` some number `i` is within `C * l ^ δ * |thetaSum d r b|` of
`thetaSum d (r / 3) b`, for all ideles `b` of module `l`. The bound on `r` makes the tents of radius
`r` and `r / 3` vanish at `0`, so the theta sums may be taken over all of `K`. -/
lemma exists_abs_sub_thetaSum_le (_hr_pos : 0 < r) (hr : r < 1) :
    DiscreteTopology (principalIdeles K) ∧
    ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ l > (0 : ℝ), ∃ i : ℝ, ∀ b : (mixedSpace K)ˣ × (𝔸f K)ˣ,
      ideleModule b = l → |i - thetaSum d (r / 3) b| ≤ C * l ^ δ * |thetaSum d r b| := by
  obtain ⟨δ, hδ, C, _, h_bound⟩ :=
    TauCeti.GlobalNumberFields.exists_abs_sub_thetaSum_le_mul_rpow d hr.le
  refine ⟨discreteTopology_principalIdeles, δ, hδ, C, fun l hl ↦ ?_⟩
  obtain ⟨i, hi⟩ := h_bound ⟨l, hl.le⟩
  refine ⟨i, fun b hb ↦ ?_⟩
  have hnorm : (TauCeti.GlobalNumberFields.ideleNorm (toIdele b) : ℝ≥0) = ⟨l, hl.le⟩ :=
    NNReal.coe_injective (by rw [coe_ideleNorm_toIdele, hb]; rfl)
  rw [thetaSum_eq_tauCeti, thetaSum_eq_tauCeti,
    abs_of_nonneg (TauCeti.GlobalNumberFields.thetaSum_nonneg d r (toIdele b))]
  exact hi (toIdele b) hnorm

end New.ZetaIntegral

end IdelicThetaSum

end
