module

import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import Lib.SiegelWeil.UnramifiedSeries.VacuumCoefficients
import Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Lib.SiegelWeil.RallisInner.Doubling

/-!
# Summability of the vacuum coefficients from the doubling formula

For `2 * card n < M`, the coefficients `New.SiegelWeil.vacuumCoeff M b` of the vacuum are absolutely
summable over the representatives `New.SiegelWeil.cosetRep` of the cosets of the points integral at
any set of places (`New.SiegelWeil.summable_norm_vacuumCoeff`).

The proof applies Rallis' inner product formula `New.SiegelWeil.inner_product_formula` to the
definite spaces `stdSpace E n`, `stdSpace E m` (with `card m = M`), the vacuum datum and the
constant function `1`: the matrix coefficient `g ↦ ⟨vac, ω(g) vac⟩` is integrable on the adelic
unitary group. Cutting the group into the cosets of the points integral at every place
(`New.hasSum_setIntegral_mul_of_existsUnique`), the integral of its modulus is the sum of the moduli
of the vacuum coefficients times a positive number.
-/

@[expose] public section

noncomputable section

open MeasureTheory Fintype

namespace New

/-- Cutting an integral over a group into cosets. Let `μ` be left invariant on `H`, let `L` be a
measurable subgroup, and let the points `r i`, for `i` in a countable type, meet every coset `g L`
exactly once. The integral of an integrable `Φ` is the sum over `i` of the integrals of
`g ↦ Φ (r i * g)` over `L`. -/
lemma hasSum_setIntegral_mul_of_existsUnique {H ι F : Type*} [Group H] [MeasurableSpace H]
    [MeasurableMul H] {μ : Measure H} [μ.IsMulLeftInvariant] {L : Subgroup H} [Countable ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hL : MeasurableSet (L : Set H)) {r : ι → H}
    (hr : ∀ g : H, ∃! i, (r i)⁻¹ * g ∈ L) {Φ : H → F} (hΦ : Integrable Φ μ) :
    HasSum (fun i ↦ ∫ g in (L : Set H), Φ (r i * g) ∂μ) (∫ g, Φ g ∂μ) := by
  -- The cosets `r i L` are disjoint, cover `H`, and each is the image of `L` under a measure
  -- preserving left translation.
  let coset (i : ι) : Set H := (fun g ↦ (r i)⁻¹ * g) ⁻¹' L
  have h_disjoint : Pairwise (Function.onFun Disjoint coset) := fun i j h_ne ↦
    Set.disjoint_left.2 fun g hi hj ↦ h_ne ((hr g).unique hi hj)
  have h_cover : ⋃ i, coset i = Set.univ :=
    Set.eq_univ_of_forall fun g ↦ Set.mem_iUnion.2 (hr g).exists
  have h_coset (i : ι) : ∫ g in coset i, Φ g ∂μ = ∫ g in (L : Set H), Φ (r i * g) ∂μ := by
    simpa using (measurePreserving_mul_left μ (r i)⁻¹).setIntegral_preimage_emb
      (measurableEmbedding_mulLeft _) (fun g ↦ Φ (r i * g)) L
  simpa only [h_coset, h_cover, Measure.restrict_univ] using
    hasSum_integral_iUnion (s := coset) (fun i ↦ measurable_const_mul _ hL) h_disjoint hΦ.restrict

namespace SiegelWeil

open Space

variable {E n m : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype m]

omit [WeilData E] [Fintype m] in
/-- The subgroup of `G E 1` consisting of points whose finite part is integral at every place. -/
private abbrev integralFinSubgroup : Subgroup (G E (1 : n → ℤˣ)) :=
  (localLevel n Set.univ).comap (MonoidHom.snd (GInf E (1 : n → ℤˣ)) (Gf E n))

omit [WeilData E] [Fintype m] in
/-- The subgroup `integralFinSubgroup` of points with everywhere-integral finite part is open. -/
private lemma isOpen_integralFinSubgroup :
    IsOpen (integralFinSubgroup (E := E) (n := n) : Set (G E (1 : n → ℤˣ))) :=
  (isOpen_coe_localLevel (E := E) (n := n) Set.univ).preimage continuous_snd

variable (E n m) in
/-- The vacuum matrix coefficient `g ↦ weilMatrixCoeff 1 f f g` on `G E 1`, where `f` is the vacuum
of `(stdSpace E n).hom (stdSpace E m)`. -/
private abbrev vacMatrixCoeff [DecidableEq m] (g : G E (1 : n → ℤˣ)) : ℂ :=
  weilMatrixCoeff 1 ((stdSpace E n).hom (stdSpace E m)).vacElem
    ((stdSpace E n).hom (stdSpace E m)).vacElem g

/-- The integral of the norm of the vacuum matrix coefficient of `(stdSpace E n).hom (stdSpace E m)`
over `integralFinSubgroup` (points of `G E 1` integral at every finite place) is positive, as the
coefficient is continuous and equals `1` at the identity. -/
private lemma integral_norm_weilMatrixCoeff_localLevel_pos [DecidableEq m]
    (h_coeff : Integrable (vacMatrixCoeff E n m)) :
    0 < ∫ g in (integralFinSubgroup (E := E) (n := n) : Set (G E (1 : n → ℤˣ))),
      ‖vacMatrixCoeff E n m g‖ := by
  have h_cont : Continuous (vacMatrixCoeff E n m) := by
    unfold vacMatrixCoeff weilMatrixCoeff
    fun_prop
  rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
    h_coeff.norm.integrableOn]
  exact (h_cont.norm.isOpen_support.inter isOpen_integralFinSubgroup).measure_pos volume
    ⟨1, by simp [Function.mem_support, vacMatrixCoeff, weilMatrixCoeff, Prod.mk_one_one,
      dataInner_vacElem_vacElem], integralFinSubgroup.one_mem⟩

/-- For `2 * card n < card m`, the vacuum matrix coefficient `g ↦ weilMatrixCoeff 1 f f g` of
`(stdSpace E n).hom (stdSpace E m)` is integrable on `G E 1`, by Rallis' inner product formula
paired with the constant function `1`. -/
private lemma integrable_weilMatrixCoeff_vacElem [DecidableEq m] (h_rank : 2 * card n < card m) :
    Integrable (vacMatrixCoeff E n m) := by
  let S : Space E n 1 := stdSpace E n
  let T : Space E m 1 := stdSpace E m
  let f : 𝒮 (S.hom T) := (S.hom T).vacElem
  have hf_clean : IsClean f := .inl fun _ _ ↦ rfl
  have h_one : (fun _ : G E (1 : n → ℤˣ) ↦ (1 : ℂ)) ∈ S.rapidFunctions :=
    (S.isAutomorphic_const 1).mem_rapidFunctions fun _ _ ↦ rfl
  obtain ⟨h_int, -⟩ :=
    inner_product_formula h_rank (1 : AutChar E) (1 : AutChar E) hf_clean h_one h_one
  -- The coefficient itself is integrable: the Petersson factor is the volume of `[U(S)]`.
  have h_const : S.petersson (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) ≠ 0 := by
    simp [Space.petersson, measureReal_univ_ne_zero]
  refine (integrable_mul_const_iff (isUnit_iff_ne_zero.2 h_const) _).1 ?_
  convert h_int using 3
  rfl

omit [WeilData E] [Fintype m] in
/-- Decomposing `G E 1` into the left cosets of `integralFinSubgroup`, the integrals of an
integrable function `Φ` over the translated cosets `((cosetRep q).val : G E 1) * L` sum to
`∫ g, Φ g`. -/
private lemma hasSum_setIntegral_cosetRep_mul {Φ : G E (1 : n → ℤˣ) → ℝ} (hΦ : Integrable Φ) :
    HasSum (fun q : Gf E n ⧸ localLevel n Set.univ ↦
      ∫ g in (integralFinSubgroup (E := E) (n := n) : Set (G E (1 : n → ℤˣ))),
        Φ (((cosetRep q).val : G E 1) * g)) (∫ g, Φ g) := by
  classical
  -- Cut the group into the cosets of `integralFinSubgroup`.
  let r (q : Gf E n ⧸ localLevel n Set.univ) : G E (1 : n → ℤˣ) := ((cosetRep q).val : G E 1)
  have mem_L (q : Gf E n ⧸ localLevel n Set.univ) (g : G E (1 : n → ℤˣ)) :
      (r q)⁻¹ * g ∈ integralFinSubgroup ↔ q = (g.2 : Gf E n ⧸ localLevel n Set.univ) := by
    have h_snd : (r q)⁻¹ * g ∈ integralFinSubgroup ↔
        ((cosetRep q).val)⁻¹ * g.2 ∈ localLevel n Set.univ := by
      simp [integralFinSubgroup, r]
    rw [h_snd, ← QuotientGroup.eq, mk_cosetRep]
  have hr (g : G E (1 : n → ℤˣ)) : ∃! q, (r q)⁻¹ * g ∈ integralFinSubgroup :=
    ⟨g.2, (mem_L _ g).2 rfl, fun q hq ↦ (mem_L q g).1 hq⟩
  have := countable_quotient_localLevel (E := E) (n := n) Set.univ
  exact hasSum_setIntegral_mul_of_existsUnique isOpen_integralFinSubgroup.measurableSet hr hΦ

section Summability

variable (h_rank : 2 * card n < card m)
include h_rank

/-- For `2 * card n < card m`, the vacuum coefficients `vacuumCoeff (card m) 1` are absolutely
summable over the cosets of the points integral at every place. -/
lemma summable_norm_vacuumCoeff_univ :
    Summable fun q : Gf E n ⧸ localLevel n Set.univ ↦
      ‖vacuumCoeff (card m) 1 (cosetRep q).val‖ := by
  classical
  -- The vacuum matrix coefficient for the definite spaces, paired with the constant `1`.
  have h_coeff : Integrable (vacMatrixCoeff E n m) := integrable_weilMatrixCoeff_vacElem h_rank
  have h_sum := hasSum_setIntegral_cosetRep_mul h_coeff.norm
  -- On `integralFinSubgroup` the vacuum coefficient comes out of the modulus.
  set I : ℝ :=
    ∫ g in (integralFinSubgroup (E := E) (n := n) : Set (G E (1 : n → ℤˣ))),
      ‖vacMatrixCoeff E n m g‖
  have h_terms (q : Gf E n ⧸ localLevel n Set.univ) :
      ∫ g in (integralFinSubgroup (E := E) (n := n) : Set (G E (1 : n → ℤˣ))),
          ‖vacMatrixCoeff E n m (((cosetRep q).val : G E 1) * g)‖ =
        ‖vacuumCoeff (card m) 1 (cosetRep q).val‖ * I := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun isOpen_integralFinSubgroup.measurableSet
      fun g (hg : g.2 ∈ localLevel n Set.univ) ↦ ?_
    simp only [vacMatrixCoeff,
      weilMatrixCoeff_mul 1 (projOn_vacElem _) (by simp [Gf.mem_supportedOn]) hg, norm_mul]
  have h_pos : 0 < I := integral_norm_weilMatrixCoeff_localLevel_pos h_coeff
  exact (summable_mul_right_iff h_pos.ne').1 (h_sum.congr_fun fun q ↦ (h_terms q).symm).summable

/-- For `2 * card n < card m`, consider the numbers `vacuumCoeff (card m) b g = (b(det g) *
finMultiplier g ^ card m)⁻¹`. This is the factor by which `g` changes the vacuum matrix coefficient
when the second space has rank `m`. These numbers are absolutely summable over the representatives
`cosetRep q` of the cosets `q` of `Gf E n` modulo `localLevel n A`, the points integral at `A`. -/
theorem summable_norm_vacuumCoeff (b : AutChar E) (A : Set (FinPlace E)) :
    Summable fun q : Gf E n ⧸ localLevel n A ↦ ‖vacuumCoeff (card m) b (cosetRep q).val‖ := by
  -- The norms do not see `b`, and the cosets at `A` inject into the cosets at all places.
  let ι (q : Gf E n ⧸ localLevel n A) : Gf E n ⧸ localLevel n Set.univ := ((cosetRep q).val : _)
  have hι : Function.Injective ι := cosetRep_injective_of_subset (Set.subset_univ A)
  refine ((summable_norm_vacuumCoeff_univ (E := E) h_rank).comp_injective hι).congr fun q ↦ ?_
  have h_supp : (cosetRep q).val ∈ Gf.supportedOn n Set.univ := by simp
  simp only [Function.comp_apply, ι, norm_vacuumCoeff]
  rw [finMultiplier_cosetRep_mk h_supp]

end Summability

end SiegelWeil

end New
