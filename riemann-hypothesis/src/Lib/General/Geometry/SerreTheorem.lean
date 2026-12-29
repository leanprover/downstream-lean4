module

public import TauCeti.AlgebraicGeometry.Frobenius.Iterate
import TauCeti.CategoryTheory.Limits.MorphismProperty
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation
public import Lib.General.Geometry.ProjectiveSpace
import Lib.Shimura.AbelianScheme.Basic
public import Lib.General.Algebra.AbsIntegrallyClosed
import Lib.General.Algebra.MultivariatePolynomials

/-!
# Absolute Frobenius, Serre's theorem on sections of powers, and projective embeddings

A line bundle (`New.LineBundle`) is an open cover `U i` with a cocycle `g i j`, and `L.picClass` is
its class in the additively written Picard group. `New.LineBundle.IsLinearSystem` says that the
transition functions behave like the affine coordinates `s j / s i` of a map to a projective space.
The file shows that the absolute `l ^ f`-Frobenius multiplies the class of a linear system by
`l ^ f`.

## Main definitions and results

* `New.Variety.absFrobenius f X`: the absolute `l ^ f`-Frobenius of a scheme `X` over a field of
  characteristic `l`. It acts on `B`-valued points through `x ↦ x ^ l ^ f` on `B`
  (`New.Variety.comp_absFrobenius`), commutes with all morphisms and fixes the underlying space.
* `New.Variety.eventually_span_coordSection`: let `N` be a projective embedding of an integral
  scheme over a field and `p` a base change to a noetherian ring. For large `m` the monomials of
  degree `m` in the coordinates span the sections of `(p^* N) ^ m`.
* The instance `New.isProper_pi`: the product in `Over S` of a finite family of proper schemes over
  `S` is proper over `S`.
* `New.Variety.HasProjEmbedding.of_isClosedImmersion_pi`: if finitely many `S`-schemes have
  projective embeddings over `S`, so does every closed subscheme of their fibre product.

Notions from other files:
* `New.LineBundle.pull`, `New.LineBundle.pow`: the pull-back of a line bundle along a morphism, and
  its `m`-th tensor power, whose charts are indexed by `m`-tuples of indices.
* `New.LineBundle.IsProjEmbedding`: a linear system on a proper scheme whose affine coordinates
  `g i j` separate the ring-valued points of each chart `U i` over the base.
* `New.Variety.coordSection`: the `j`-th coordinate `s j` of a linear system as a global section.
* `New.ThetaTori.formSpan R x m`: the values at a family `x` of the forms of degree `m` over `R`.

## Relation to the literature

Known result: a case of the surjectivity half of Serre's theorem on sections of powers of a
projective embedding.
-/

@[expose] public section

universe u v

namespace New.Variety

/-! ## The absolute Frobenius and classes of linear systems -/

section AbsoluteFrobenius

open CategoryTheory AlgebraicGeometry CommRingCat LineBundle Spec

/-- If `Spec B` maps to the spectrum of a commutative ring `k` of characteristic `l`, then `l = 0`
in `B`. -/
lemma natCast_eq_zero_of_over_charP {k : Type} [CommRing k] {l : ℕ} {B : CommRingCat} [CharP k l]
    (s : Spec B ⟶ Spec ⟨k⟩) : (l : B) = 0 := by
  rw [← map_natCast (preimage s).hom, CharP.cast_eq_zero, map_zero]

variable {k : Type} {l : ℕ} [Field k] [CharP k l] [Fact l.Prime] (f : ℕ) (X Y : Over (Spec ⟨k⟩))

/-- The absolute `l ^ f`-Frobenius of the underlying scheme of `X` over a field of
characteristic `l`, using Tau Ceti's iterated absolute Frobenius. -/
noncomputable def absFrobenius : X.left ⟶ X.left :=
  X.left.iterateFrobenius l
    (Scheme.natCast_eq_zero_of_hom X.hom (Scheme.natCast_spec_eq_zero (.of k))) f

/-- On an affine point the absolute Frobenius is precomposition by the spectrum of the
`l ^ f`-power map on its coordinate ring. -/
lemma comp_absFrobenius {B : CommRingCat} (t : Spec B ⟶ X.left) :
    t ≫ absFrobenius f X =
      specMap (frobPow (natCast_eq_zero_of_over_charP (B := B) (t ≫ X.hom)) f) ≫ t := by
  rcases subsingleton_or_nontrivial B with _ | _
  · have : IsEmpty (Spec B) := inferInstanceAs (IsEmpty (PrimeSpectrum B))
    exact isInitialOfIsEmpty.hom_ext _ _
  have : CharP B l := ((Spec.preimage (t ≫ X.hom)).hom.charP_iff_charP l).mp inferInstance
  have hSpecB : (l : Γ(Spec B, ⊤)) = 0 := Scheme.natCast_spec_eq_zero B
  rw [absFrobenius, ← Scheme.iterateFrobenius_naturality hSpecB _]
  congr 1
  refine (Scheme.Spec_map_iterateFrobenius B f).symm.trans ?_
  exact congrArg specMap (RingHom.ext fun _ ↦ rfl)

/-- Every morphism `X.left ⟶ Y.left` between schemes over a field of characteristic `l` commutes
with the absolute `l ^ f`-Frobenius. -/
lemma absFrobenius_comm (g : X.left ⟶ Y.left) : absFrobenius f X ≫ g = g ≫ absFrobenius f Y :=
  Scheme.iterateFrobenius_naturality _ _ g f

/-- The absolute `l ^ f`-Frobenius acts as the identity on the underlying points of `X.left`. -/
lemma absFrobenius_apply (x : X.left) : absFrobenius f X x = x :=
  Scheme.iterateFrobenius_apply _ f x

/-- Let `L` be a linear system (the data of a map to projective space) on a scheme `X` over a field
of characteristic `l`. The pull-back of `L` along the absolute `l ^ f`-Frobenius has class `l ^ f`
times that of `L` in the additively written Picard group. -/
lemma picClass_pull_absFrobenius {ι : Type} {L : LineBundle X.left ι} (hL : L.IsLinearSystem) :
    l ^ f • L.picClass = (L.pull (absFrobenius f X)).picClass := by
  -- `L.pow (l ^ f)` is indexed by tuples of indices. On the constant tuples its cover is that of
  -- `L` and its cocycle the `l ^ f`-th power of that of `L`.
  -- The Frobenius does not move the charts.
  have h_opens (a : ι) : (L.pull (absFrobenius f X)).opens a = L.opens a :=
    SetLike.ext fun _ ↦ by simp [absFrobenius_apply]
  refine (picClass_pow ..).symm.trans <| picClass_eq_of_le (fun a _ ↦ a)
    (fun a ↦ le_iInf fun _ ↦ (h_opens a).le) fun a b A t ht ↦ ?_
  -- `L.transition a b` is regular on `L.opens a`, so it commutes with `x ↦ x ^ l ^ f`.
  have h_frob : L.transition a b A (t ≫ absFrobenius f X) = L.transition a b A t ^ l ^ f := by
    rw [comp_absFrobenius]
    exact hL.isRegularOn_transition a b _ t (h_opens a ▸ ht)
  simpa [pow] using h_frob

end AbsoluteFrobenius

/-! ## Saturation and Serre's theorem on sections of powers -/

section SerreSaturation

open MvPolynomial AlgebraicGeometry Scheme CategoryTheory MorphismProperty Filter Set Submodule
  ThetaTori LineBundle Spec Limits.pullback

/-- The transition functions of the `m`-th power of `L` are products of `m` transition functions
of `L`. -/
lemma pow_transition_apply {X : Scheme} {ι : Type} (L : LineBundle X ι) {m : ℕ} (c d : Fin m → ι)
    {B : CommRingCat} (ξ : Spec B ⟶ X) :
    (L.pow m).transition c d B ξ = ∏ a : Fin m, L.transition (c a) (d a) B ξ := by
  simp [LineBundle.pow]

open scoped Pointwise in
/-- In the chart of `L.pow m` indexed by the constant tuple `i`, the coordinate sections evaluate
at `ξ` to the degree-`m` monomials in the affine coordinates of `ξ` in the chart `i` of `L`. -/
private lemma span_eval_coordSection_pow_eq_formSpan {k ι : Type} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} {L : LineBundle X.left ι} {m : ℕ}
    (h : (L.pow m).IsLinearSystem) {B : CommRingCat} [Algebra k B] (ξ : Spec B ⟶ X.left) (i : ι) :
    span k (range fun c ↦ (coordSection (R := k) h c).val (fun _ ↦ i) B ξ) =
      formSpan k (fun j ↦ L.transition i j B ξ) m := by
  let x (j : ι) : B := L.transition i j B ξ
  have h_eval (c : Fin m → ι) :
      (coordSection (R := k) h c).val (fun _ ↦ i) B ξ = ∏ a : Fin m, x (c a) :=
    pow_transition_apply _ _ c ξ
  rw [show formSpan k x m = span k (range x ^ m) from span_pow ..]
  congr 1
  ext y
  rw [mem_pow_iff_prod]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun a ↦ x (c a), fun a ↦ mem_range_self (c a), (h_eval c).symm⟩
  · rintro ⟨g, hg, rfl⟩
    choose c hc using hg
    exact ⟨c, by simp [h_eval, hc]⟩

/-- Let `L` be a projective embedding (finitely many coordinates) of a scheme `X` over a ring `k`,
let `t` be a section of `L ^ m`, given as a value `t c` at `B`-valued points in each chart `c` (an
`m`-tuple of indices), regular and compatible with the transition functions (`IsSection`), and let
`ξ` be a `B`-valued point over `k` in the charts `i` and `j`, with affine coordinates
`x l = L.transition i l (ξ)`. Then for some `N`, the value of `t` at `ξ` in the chart `i` times
`x j ^ N` is the value at `x` of a form of degree `m + N`. -/
lemma exists_mul_pow_mem_formSpan_of_isSection {k ι : Type} [CommRing k] [Finite ι]
    {X : Over (Spec (CommRingCat.of k))} {L : LineBundle X.left ι} (hL : L.IsProjEmbedding X.hom)
    {m : ℕ} {t : (Fin m → ι) → PointFn X.left} (ht : (L.pow m).IsSection t)
    {B : CommRingCat} [Algebra k B] {ξ : Spec B ⟶ X.left}
    (h_alg : algebraMap k B = (Spec.preimage (ξ ≫ X.hom)).hom) {i j : ι}
    (hi : LandsIn ξ (L.opens i)) (hj : LandsIn ξ (L.opens j)) :
    ∃ N : ℕ, t (fun _ ↦ i) B ξ * L.transition i j B ξ ^ N ∈
      formSpan k (fun l : ι ↦ L.transition i l B ξ) (m + N) := by
  obtain ⟨t_reg, t_glue⟩ := ht
  let x : ι → B := fun l ↦ L.transition i l B ξ
  let y : ι → B := fun l ↦ L.transition j l B ξ
  -- The chart `j` is affine and its sections are the polynomials `ψ P` in the coordinates
  -- `transition j l`, whose values at `ξ` are the `y l`.
  obtain ⟨-, ψ, ψ_surj, -, ψ_ev⟩ := hL.exists_affine_chart j
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial ι k, ∀ (C : CommRingCat) (u : Spec C ⟶ X.left),
      LandsIn u (L.opens j) → PointFn.ofSection (ψ P) C u = t (fun _ ↦ j) C u :=
    ψ_surj.exists.1 ((t_reg fun _ ↦ j).mono le_iInf_const).exists_ofSection
  -- The value of `t` in the chart `i` is `x j ^ m` times its value in the chart `j`.
  have ht_i : t (fun _ ↦ i) B ξ = x j ^ m * aeval y P := by
    rw [t_glue _ (fun _ ↦ j) B ξ ((landsIn_iInf ξ).2 fun _ ↦ hi) ((landsIn_iInf ξ).2 fun _ ↦ hj),
      ← hP B ξ hj, ψ_ev hj P, aeval_def, h_alg, pow_transition_apply, Fin.prod_const, coe_eval₂Hom]
  -- The `l`-th coordinate is a section: compare its values in the charts `i` and `j`.
  have h_cocycle : x = fun l ↦ x j * y l :=
    funext fun l ↦ (hL.isLinearSystem.isSection l).right i j B ξ hi hj
  -- Homogenise `P` to a form `Q` of degree `D = m + deg P`; then `Q(x) = x j ^ D * P(y)`.
  obtain ⟨Q, hQ, hQP⟩ :=
    exists_homogenization (N := m + P.totalDegree) (isHomogeneous_X k j) P le_add_self
  have hQ_val : aeval x Q = t (fun _ ↦ i) B ξ * x j ^ P.totalDegree :=
    calc aeval x Q = aeval (fun l ↦ x j * y l) Q := by rw [← h_cocycle]
      _ = x j ^ (m + P.totalDegree) * aeval y Q := hQ.eval₂_const_mul _ y (x j)
      _ = t (fun _ ↦ i) B ξ * x j ^ P.totalDegree := by
        rw [hQP (aeval y) (by simp [y, transition_self _ _ _ _ hj]), ht_i, pow_add, mul_right_comm]
  exact ⟨P.totalDegree,
    (TauCeti.map_homogeneousSubmodule_aeval_eq_span_range_pow x _).le ⟨Q, hQ, hQ_val⟩⟩

/-- Let `ξ` be a quasi-compact scheme-theoretically dominant ring-valued point of `X` in the chart
`i` of a line bundle `L`. A global section of `L` whose value at `ξ` in this chart is zero is
zero. -/
lemma eq_zero_of_apply_eq_zero_of_dominant {k ι : Type} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} {L : LineBundle X.left ι} {B : CommRingCat}
    (ξ : Spec B ⟶ X.left) [IsSchemeTheoreticallyDominant ξ] [QuasiCompact ξ] {i : ι}
    (hi : LandsIn ξ (L.opens i)) (s : L.H0 k) (hs : (s : ι → PointFn X.left) i B ξ = 0) :
    s = 0 := by
  obtain ⟨s, ⟨s_reg, s_glue⟩, _⟩ := s
  refine H0_ext fun {c} h_reg h_zero ↦
    h_reg.ext_of_dominant_of_isOpenCover ξ h_zero isOpenCover_top fun _ C u hu _ ↦ ?_
  -- Over `ξ` the section vanishes in the chart `i`, hence in every chart.
  obtain ⟨χ, rfl⟩ := map_surjective u
  change s c C (Spec.map χ ≫ ξ) = 0
  rw [s_glue c i C _ hu (hi.comp _), s_reg _ χ ξ hi, show s i B ξ = 0 from hs, map_zero, mul_zero]

/-- Let `L` be a projective embedding (finitely many coordinates) of a scheme `X` over a noetherian
ring `k`, and let `ξ` be a quasi-compact scheme-theoretically dominant `B`-valued point of `X` in
the chart `i` such that for each index `j`, the affine coordinate `L.transition i j B ξ` is zero
or a unit. For all large `m`, the global sections of `L ^ m` are spanned over `k` by its
coordinates `coordSection h`, where `h` is any proof that `L ^ m` is a linear system. -/
private lemma eventually_span_coordSection_of_dominant {k ι : Type} [CommRing k]
    [IsNoetherianRing k] [Finite ι] {X : Over (Spec (CommRingCat.of k))} {L : LineBundle X.left ι}
    (hL : L.IsProjEmbedding X.hom) {B : CommRingCat} (ξ : Spec B ⟶ X.left)
    [IsSchemeTheoreticallyDominant ξ] [QuasiCompact ξ] {i : ι} (hi : LandsIn ξ (L.opens i))
    (h_coord : ∀ j : ι, L.transition i j B ξ = 0 ∨ IsUnit (L.transition i j B ξ)) :
    ∀ᶠ m : ℕ in atTop, ∀ h : (L.pow m).IsLinearSystem,
      span k (range (coordSection h)) = ⊤ := by
  -- Evaluation at `ξ` embeds `H⁰` in `B`, and the values of the coordinates span the forms of
  -- degree `m` in the `x j = L.transition i j B ξ`. A section times a power of any `x j` is a
  -- form, so by `TauCeti.eventually_mem_span_range_pow_of_mul_pow` the section itself is one.
  let : Algebra k B := (Spec.preimage (ξ ≫ X.hom)).hom.toAlgebra
  -- `x` gives the affine coordinates of `ξ` in the chart `i`.
  let x (j : ι) : B := L.transition i j B ξ
  filter_upwards [TauCeti.eventually_mem_span_range_pow_of_mul_pow (k := k) x
    (subset_span ⟨i, transition_self _ _ _ _ hi⟩)] with m h_sat h
  -- `ev` is evaluation at `ξ` in the chart `i`.
  let ev : (L.pow m).H0 k →ₗ[k] B :=
    { toFun s := (s : (Fin m → ι) → PointFn X.left) (fun _ ↦ i) B ξ
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  -- Since `ξ` is scheme-theoretically dominant, a section vanishing at `ξ` is zero.
  have ev_inj : Function.Injective ev := (injective_iff_map_eq_zero _).2
    (eq_zero_of_apply_eq_zero_of_dominant ξ ((landsIn_iInf ξ).2 fun _ ↦ hi))
  have h_forms : formSpan k x m ≤ span k (ev '' range (coordSection h)) := by
    rw [← range_comp']
    exact (span_eval_coordSection_pow_eq_formSpan h ξ i).ge
  refine eq_top_iff'.2 fun ⟨t, ht, _⟩ ↦ ?_
  suffices h_form : t (fun _ ↦ i) B ξ ∈ formSpan k x m from
    (apply_mem_span_image_iff_mem_span ev_inj).1 (h_forms h_form)
  -- By saturation it is enough that for each `j` some `t(ξ) * x j ^ N` is a form.
  refine h_sat _ fun j ↦ ?_
  rcases h_coord j with h_zero | hx_unit
  · -- At such `j` we have `x j = 0`.
    exact ⟨1, by simp [x, h_zero]⟩
  -- Otherwise `x j` is a unit, so `ξ` lies in the chart `j` as well.
  have hj : LandsIn ξ (L.opens j) :=
    (hL.isLinearSystem.landsIn_iff_isUnit_transition hi j).mpr hx_unit
  exact exists_mul_pow_mem_formSpan_of_isSection hL ht rfl hi hj

/-- Pulling back a quasi-compact scheme-theoretically dominant point `ζ : Spec K ⟶ A.left` along a
base change `p : A'.left ⟶ A.left` over a field `F` yields a quasi-compact scheme-theoretically
dominant affine point `ξ : Spec B ⟶ A'.left` forming a pullback square with `p` and `ζ`. -/
private lemma exists_dominant_pullback_of_isPullback {k F : Type} [CommRing k] [Field F]
    {A : Over (Spec (CommRingCat.of F))} (A' : Over (Spec (CommRingCat.of k)))
    {p : A'.left ⟶ A.left} {b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of F)}
    (h_pb : IsPullback p A'.hom A.hom b) {K : CommRingCat} (ζ : Spec K ⟶ A.left)
    [IsSchemeTheoreticallyDominant ζ] [QuasiCompact ζ] :
    ∃ (B : CommRingCat) (φ : K ⟶ B) (ξ : Spec B ⟶ A'.left),
      IsPullback ξ (Spec.map φ) p ζ ∧ IsSchemeTheoreticallyDominant ξ ∧ QuasiCompact ξ := by
  have : IsAffineHom p := of_isPullback h_pb.flip inferInstance
  have : Flat p := of_isPullback h_pb.flip inferInstance
  obtain ⟨B, φ, ξ, hξ : IsPullback ξ (Spec.map φ) p ζ⟩ := exists_isPullback_SpecMap p ζ
  -- `ξ` is scheme-theoretically dominant by flat base change.
  have h_dom : IsSchemeTheoreticallyDominant ξ := by
    rw [← hξ.isoPullback_hom_fst]
    infer_instance
  have h_qc : QuasiCompact ξ := of_isPullback hξ.flip inferInstance
  exact ⟨B, φ, ξ, hξ, h_dom, h_qc⟩

/-- For a linear system `N` on an integral scheme `A` over a field `F` and a base change
`p : A' ⟶ A` along `b : Spec k ⟶ Spec F`, pulling back the generic point of `A` yields a
quasi-compact scheme-theoretically dominant point `ξ : Spec B ⟶ A'` lying in some chart `i` of
`N.pull p` whose affine coordinates `(N.pull p).transition i j B ξ` are each zero or a unit. -/
private lemma exists_dominant_baseChange_point {k F ι : Type} [CommRing k] [Field F]
    {A : Over (Spec (CommRingCat.of F))} [IsIntegral A.left] {N : LineBundle A.left ι}
    (A' : Over (Spec (CommRingCat.of k))) (hN : N.IsLinearSystem) {p : A'.left ⟶ A.left}
    {b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of F)} (h_pb : IsPullback p A'.hom A.hom b) :
    ∃ (B : CommRingCat) (ξ : Spec B ⟶ A'.left) (i : ι),
      IsSchemeTheoreticallyDominant ξ ∧ QuasiCompact ξ ∧ LandsIn ξ ((N.pull p).opens i) ∧
      ∀ j : ι, (N.pull p).transition i j B ξ = 0 ∨ IsUnit ((N.pull p).transition i j B ξ) := by
  let η : A.left := genericPoint A.left
  let ζ : Spec (A.left.residueField η) ⟶ A.left := A.left.fromSpecResidueField η
  have : IsDominant ζ :=
    ⟨by simp [DenseRange, ζ, η, dense_iff_closure_eq, range_fromSpecResidueField]⟩
  have : IsSchemeTheoreticallyDominant ζ := .of_isDominant ζ
  -- `ξ` is scheme-theoretically dominant and quasi-compact by flat base change.
  obtain ⟨B, φ, ξ, hξ, h_dom, h_qc⟩ := exists_dominant_pullback_of_isPullback A' h_pb ζ
  obtain ⟨i, hζi⟩ := N.exists_landsIn ζ
  have hi : LandsIn ξ ((N.pull p).opens i) := by
    change LandsIn (ξ ≫ p) (N.opens i)
    simpa only [hξ.w] using hζi.comp _
  -- Every affine coordinate of `ξ` in chart `i` is the image of an element of the residue field
  -- of `η`, hence is either zero or a unit.
  have hx (j : ι) : (N.pull p).transition i j B ξ = φ (N.transition i j _ ζ) :=
    (congrArg (N.transition i j B) hξ.w).trans (hN.isRegularOn_transition i j φ ζ hζi)
  refine ⟨B, ξ, i, h_dom, h_qc, hi, fun j ↦ ?_⟩
  by_cases h_zero : N.transition i j _ ζ = 0
  · exact Or.inl (by rw [hx, h_zero, map_zero])
  · exact Or.inr (by simpa only [hx] using (Ne.isUnit h_zero).map φ.hom)

/-- A case of Serre's theorem, surjectivity half. Let `N` be a projective embedding (finitely many
coordinates) of an integral scheme `A` over a field `F`, and `p : A' ⟶ A` the base change along
`b : Spec k ⟶ Spec F`, with `k` noetherian. For all large `m`, the global sections of `(p^* N) ^ m`
are spanned over `k` by its coordinates `coordSection h`, where `h` is any proof that it is a linear
system. These coordinates are indexed by `m`-tuples of indices, each giving a monomial of degree `m`
in the coordinates of `p^* N`. -/
lemma eventually_span_coordSection {k F ι : Type} [CommRing k] [IsNoetherianRing k] [Finite ι]
    [Field F] {A : Over (Spec (CommRingCat.of F))} [IsIntegral A.left] {N : LineBundle A.left ι}
    (A' : Over (Spec (CommRingCat.of k))) (hN : N.IsProjEmbedding A.hom) {p : A'.left ⟶ A.left}
    {b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of F)} (h_pb : IsPullback p A'.hom A.hom b) :
    ∀ᶠ m : ℕ in atTop, ∀ h : ((N.pull p).pow m).IsLinearSystem,
      span k (range (coordSection h)) = ⊤ := by
  -- Pull back the generic point of `A` to a dominant point `ξ` of `A'` whose affine coordinates in
  -- chart `i` are zero or units, then apply `eventually_span_coordSection_of_dominant`.
  obtain ⟨_, ξ, _, _, _, hi, h_coord⟩ := exists_dominant_baseChange_point A' hN.isLinearSystem h_pb
  exact eventually_span_coordSection_of_dominant (hN.of_isPullback h_pb) ξ hi h_coord

end SerreSaturation

end New.Variety

/-! ## Finite products of proper schemes -/

section ProperProduct

open CategoryTheory AlgebraicGeometry Limits MorphismProperty

/-- A finite product of proper schemes over `S` is proper over `S`. -/
instance New.isProper_pi {S : Scheme} {J : Type*} [Finite J] {A : J → Over S}
    [h : ∀ l : J, IsProper (A l).hom] : IsProper (∏ᶜ A).hom := by
  -- Proper morphisms are stable under composition and base change, so proper objects over
  -- `S` are closed under finite products.
  have := Over.isClosedUnderFiniteProducts @IsProper (X := S)
  exact (MorphismProperty.overObj @IsProper).prop_product h

end ProperProduct

/-!
## Projective embeddings of composites and products

The property `New.Variety.HasProjEmbedding` (proper, with a finite linear system that separates
points over the base) passes to composites.
-/

namespace New.Variety

open CategoryTheory AlgebraicGeometry LineBundle Limits

/-- If `A` has a projective embedding over `X`, and `X` has one over `S`, then `A` has one over `S`,
given by the Segre product of the two linear systems. -/
instance {X S : Scheme} {s : X ⟶ S} {A : Over X} [hA : HasProjEmbedding A.hom]
    [hs : HasProjEmbedding (X := X) (S := S) s] :
    HasProjEmbedding ((Over.map s).obj A).hom := by
  obtain ⟨⟨hA⟩, ⟨hs⟩⟩ := And.intro hA hs
  exact ⟨hA.mul hs⟩

/-- If an `S`-scheme `W` has a closed immersion over `S` into the fibre product of finitely many
`S`-schemes `A l`, each with a projective embedding over `S` (proper, with a finite linear system
that separates points), then `W` has a projective embedding over `S`. -/
lemma HasProjEmbedding.of_isClosedImmersion_pi {S : Scheme} {ι : Type} {W : Over S} [Finite ι]
    {A : ι → Over S}
    (i : W ⟶ ∏ᶜ A) [IsClosedImmersion i.left] [h : ∀ l : ι, HasProjEmbedding (A l).hom] :
    HasProjEmbedding W.hom := by
  choose κ N _ hN using fun l ↦ (hasProjEmbedding_iff (A l).hom).1 (h l)
  let := Fintype.ofFinite ι
  -- The Segre product embeds the fibre product; restrict it to the closed subscheme `W`.
  have h_prod : (LineBundle.pi fun l ↦ (N l).pull (Pi.π A l).left).IsProjEmbedding (∏ᶜ A).hom :=
    isProjEmbedding_pi (Pi.π A) hN (Pi.hom_ext _ _)
  rw [← i.w]
  exact ⟨h_prod.comp i.left⟩

end New.Variety
