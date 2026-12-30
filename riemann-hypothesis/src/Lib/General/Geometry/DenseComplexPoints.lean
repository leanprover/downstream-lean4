module

import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.RingTheory.Valuation.ValuationSubring
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Valuation.LocalSubring
public import Lib.General.Geometry.ProjectiveSpace

/-!
# Dense families of complex points: reduced closures, separation of maps, and arcs

Identities between functions or morphisms on a reduced scheme can be checked on a dense family of
complex points. `New.IsDenseFamily ξ` says that the points `ξ z : Spec ℂ ⟶ X` have dense image, and
`New.IsSeparatingFamily ξ` says that moreover `X` is reduced. Every family of complex points factors
through its reduced closure, on which it is separating.

## Main definitions and results

* `New.exists_reduced_closure`: any family of complex points of `X` factors through a closed
  subscheme in which it is `New.IsSeparatingFamily`, namely the reduced closure.
* `New.IsSeparatingFamily.pointFn_ext`, `New.IsSeparatingFamily.hom_ext`: regular functions, and
  morphisms over `S` to a scheme separated over `S`, that agree at the points are equal.
* `New.IsSeparatingFamily.exists_map_of_coords`: if a linear system on `X` gives the points `e z`
  the same coordinates as a projective embedding of `G` gives points `p z`, then it comes from a
  morphism `X ⟶ G` that sends `e z` to `p z`.
* `New.exists_valuative_arc_of_isDenseFamily` joins any point of a locally noetherian scheme with
  finitely many dense complex points to one of them by an arc `Spec V → S`, with `V` the ring of a
  valuation of `ℂ` in `ℝ≥0`.

Notions from other files:
* `New.PointFn X`: rules that attach an element of `A` to every ring-valued point `Spec A ⟶ X`.
  It is regular on `U` (`IsRegularOn`) if, at points landing in `U`, it commutes with ring maps.
* `New.LineBundle X ι`: an open cover `U_i` of `X` with transition functions `g_ij`.
* `New.LineBundle.IsHomogeneousCoords`: `v` is a vector of homogeneous coordinates of the point `t`,
  that is, `t` lands in `U_j` exactly when `v_j` is a unit, and then `g_jk(t) = v_k / v_j`.
* `New.LineBundle.IsLinearSystem`: the data of a map to projective space, the model being
  `g_ij = s_j / s_i` on `U_i = {s_i ≠ 0}` for sections `s_i` without common zero.
* `New.LineBundle.IsProjEmbedding`: a linear system on a proper `X ⟶ S` for which points in one
  chart with the same affine coordinates and the same image in `S` are equal.
-/

@[expose] public section

/-! ## Reduced closures of families of complex points -/

section ReducedClosure

open CategoryTheory AlgebraicGeometry Scheme IdealSheafData IsLocalRing

namespace New

/-- Let `i : Y ⟶ Z` be a closed immersion and `f : X ⟶ Z` with `X` reduced. If the preimage under
`f` of the image of `i` is dense in `X`, then `f` factors through `i`. -/
@[stacks 0356 "'if' direction, with the preimage of the closed subscheme only assumed dense"]
lemma exists_lift_of_dense_preimage {X Y Z : Scheme} [IsReduced X] (i : Y ⟶ Z)
    [IsClosedImmersion i] (f : X ⟶ Z) (h_dense : Dense (f ⁻¹' Set.range i)) :
    ∃ g : X ⟶ Y, g ≫ i = f := by
  -- The pull-back of the ideal of `i` has closed support containing a dense set, hence full
  -- support, so it is zero as `X` is reduced. Thus `f` kills the ideal of `i`.
  have h_supp : (i.ker.comap f).support = ⊤ := by
    ext x
    simp [i.support_ker, f.continuous.closure_preimage_subset _ (h_dense x)]
  have h_ker : i.ker ≤ f.ker := by simpa using (map_gc f).le_u (support_eq_top_iff.1 h_supp).le
  exact ⟨_, IsClosedImmersion.lift_fac i f h_ker⟩

variable {Z : Type} {X : Scheme} (ξ : Z → (Spec (CommRingCat.of ℂ) ⟶ X))

/-- The images of the complex points `ξ z : Spec ℂ ⟶ X` form a dense subset of `X`. -/
abbrev IsDenseFamily : Prop :=
  DenseRange fun z : Z ↦ ξ z (closedPoint ℂ)

/-- `X` is reduced and the complex points `ξ z` are dense in it, so that regular functions are
determined by their values at these points. -/
def IsSeparatingFamily : Prop := AlgebraicGeometry.IsReduced X ∧ IsDenseFamily ξ

/-- Reduced closure: complex points `ξ z : Spec ℂ ⟶ X` factor as `ξ z = i ∘ e z` through a closed
immersion `i : Y ⟶ X`, with `Y` reduced and the points `e z` dense in `Y`
(`IsSeparatingFamily e`). -/
lemma exists_reduced_closure :
    ∃ (Y : Scheme) (i : Y ⟶ X) (e : Z → (Spec (CommRingCat.of ℂ) ⟶ Y)),
      IsClosedImmersion i ∧ (∀ z : Z, e z ≫ i = ξ z) ∧ IsSeparatingFamily e := by
  -- Take the reduced closed subscheme on the closure of the points.
  let I : IdealSheafData X := vanishingIdeal (.closure (.range fun z ↦ ξ z (closedPoint ℂ)))
  -- Each point `ξ z` lands in the support, so it factors through the subscheme.
  have h_lift (z : Z) : ∃ g : Spec (CommRingCat.of ℂ) ⟶ I.subscheme, g ≫ I.subschemeι = ξ z :=
    exists_lift_of_dense_preimage I.subschemeι (ξ z)
      (dense_indiscrete ⟨_, ⟨ξ z (closedPoint ℂ), subset_closure ⟨z, rfl⟩⟩, rfl⟩)
  choose e he using h_lift
  have h_red : IsReduced I.subscheme := isReduced_subscheme_vanishingIdeal _
  -- The image of a point of the subscheme lies in the closure of the images of the `e z`.
  have h_dense : IsDenseFamily e := by
    have h_pt (z : Z) (x : Spec (CommRingCat.of ℂ)) : I.subschemeι (e z x) = ξ z x := by
      rw [← he z, Scheme.Hom.comp_apply]
    refine I.subschemeι.isEmbedding.dense_iff.2 fun y ↦ closure_mono ?_ y.property
    exact Set.range_subset_iff.2 fun z ↦ ⟨e z (closedPoint ℂ), ⟨z, rfl⟩, h_pt z _⟩
  exact ⟨I.subscheme, I.subschemeι, e, inferInstance, he, h_red, h_dense⟩

end New

end ReducedClosure

/-! ## Functions and morphisms on reduced schemes determined by dense points -/

namespace New

open CategoryTheory AlgebraicGeometry Limits Set Over LineBundle PointFn

/-- A family of complex points is dense if each point of a dense family is a
specialization of one of its points. -/
lemma IsDenseFamily.of_specializes {Z W : Type} {X : Scheme}
    {ξ : Z → (Spec (CommRingCat.of ℂ) ⟶ X)} (hξ : IsDenseFamily ξ)
    {η : W → (Spec (CommRingCat.of ℂ) ⟶ X)}
    (h : ∀ z, ∃ w, η w (IsLocalRing.closedPoint ℂ) ⤳ ξ z (IsLocalRing.closedPoint ℂ)) :
    IsDenseFamily η := by
  intro x
  refine hξ.induction_on x isClosed_closure fun z ↦ ?_
  obtain ⟨w, hw⟩ := h z
  exact hw.mem_closed isClosed_closure (subset_closure (mem_range_self w))

/-- A universally closed morphism `f : Y ⟶ X` is surjective if every point `ξ z` of a dense family
of complex points of `X` lifts to a complex point `y z` of `Y`. -/
lemma IsDenseFamily.surjective {Z : Type} {X Y : Scheme}
    {ξ : Z → (Spec (CommRingCat.of ℂ) ⟶ X)} (hξ : IsDenseFamily ξ) (f : Y ⟶ X) [UniversallyClosed f]
    (y : Z → (Spec (CommRingCat.of ℂ) ⟶ Y)) (h_lift : ∀ z : Z, y z ≫ f = ξ z) :
    Surjective f := by
  -- The range of `f` is closed and contains the dense set of the points `ξ z`.
  have h_mem (z : Z) (x : Spec (CommRingCat.of ℂ)) : ξ z x ∈ range f :=
    ⟨y z x, by rw [← h_lift z, Scheme.Hom.comp_apply]⟩
  exact ⟨fun x ↦ hξ.induction_on x f.isClosedMap.isClosed_range fun z ↦ h_mem z _⟩

namespace IsSeparatingFamily

/-- Let `X` be reduced and the complex points `ξ z` dense. Two functions on ring-valued points that
are regular on an open `U` (compatible with ring maps at points of `U`) and agree at all `ξ z`
landing in `U` agree at every ring-valued point `t` landing in `U`. -/
lemma pointFn_ext {Z : Type} {X : Scheme} {ξ : Z → (Spec (CommRingCat.of ℂ) ⟶ X)}
    (hξ : IsSeparatingFamily ξ) {U : X.Opens} {f g : PointFn X} (hf : IsRegularOn f U)
    (hg : IsRegularOn g U)
    (h_agree : ∀ z : Z, LandsIn (ξ z) U → f (CommRingCat.of ℂ) (ξ z) = g (CommRingCat.of ℂ) (ξ z))
    (A : CommRingCat) (t : Spec A ⟶ X) (ht : LandsIn t U) :
    f A t = g A t := by
  obtain ⟨_, h_dense⟩ := hξ
  -- On `U` both `f` and `g` are given by sections of the structure sheaf.
  obtain ⟨s, hs⟩ := hf.exists_ofSection
  obtain ⟨s', hs'⟩ := hg.exists_ofSection
  suffices h_eq : s - s' = 0 by rw [← hs A t ht, ← hs' A t ht, sub_eq_zero.1 h_eq]
  by_contra hs_ne
  -- On a reduced scheme a nonzero section is invertible on a nonempty open set.
  have h_nonempty : (X.basicOpen (s - s') : Set X).Nonempty := by
    simpa [← ne_empty_iff_nonempty] using hs_ne
  -- By density some `ξ z` lies in it: there `s - s'` is a unit, but `f` and `g` agree.
  obtain ⟨z, hz⟩ := h_dense.exists_mem_open (X.basicOpen (s - s')).isOpen h_nonempty
  have hz_U : LandsIn (ξ z) U := (landsIn_iff_mem.2 hz).mono (X.basicOpen_le _)
  exact ((landsIn_basicOpen _).1 (landsIn_iff_mem.2 hz)).ne_zero
    (by simp [hs _ _ hz_U, hs' _ _ hz_U, h_agree z hz_U])

/-- Let `e z` be complex points of the `S`-scheme `X` over the points `η z` of `S`, with `X` reduced
and the `e z` dense. Two morphisms over `S` from `X` to a separated `G` that agree at every `e z`
are equal. -/
lemma hom_ext {Z : Type} {S : Scheme} {η : Z → (Spec (CommRingCat.of ℂ) ⟶ S)} {X G : Over S}
    {e : ∀ z : Z, Over.mk (η z) ⟶ X} (he : IsSeparatingFamily fun z : Z ↦ (e z).left)
    [IsSeparated G.hom] {f g : X ⟶ G} (h_agree : ∀ z : Z, e z ≫ f = e z ≫ g) :
    f = g := by
  obtain ⟨_, h_dense⟩ := he
  -- The ranges contain the dense family of images of the closed point of `Spec ℂ`.
  have h_ranges : Dense (⋃ z, range (e z).left) := by
    refine Dense.mono (range_subset_iff.2 ?_) h_dense
    intro z
    exact mem_iUnion.2 ⟨z, mem_range_self (IsLocalRing.closedPoint ℂ)⟩
  exact OverMorphism.ext (ext_of_dense_iUnion_range_of_isSeparated G.hom (f.w.trans g.w.symm)
    (fun z ↦ (e z).left) h_ranges (fun z ↦ congrArg Over.Hom.left (h_agree z)))

/-- Let `e z`, `p z` be complex points of the `S`-schemes `X`, `G` over the same point `η z`, with
`X` reduced and the `e z` dense. If a linear system `W` on `X` and a projective embedding `M` of
`G`, both with the finite index set `ι`, give `e z` and `p z` the same homogeneous coordinates
`v z`, then some morphism `d : X ⟶ G` over `S` sends each `e z` to `p z` and pulls the charts and
transition functions of `M` back to those of `W`. -/
lemma exists_map_of_coords {Z ι : Type} {S : Scheme} {η : Z → (Spec (CommRingCat.of ℂ) ⟶ S)}
    [Finite ι] {v : Z → ι → ℂ} {X G : Over S} {e : ∀ z : Z, Over.mk (η z) ⟶ X}
    (he : IsSeparatingFamily fun z : Z ↦ (e z).left) {p : ∀ z : Z, Over.mk (η z) ⟶ G}
    {W : LineBundle X.left ι} {M : LineBundle G.left ι}
    (hW : IsLinearSystem W) (hM : IsProjEmbedding M G.hom)
    (he_coords : ∀ z : Z, W.IsHomogeneousCoords (e z).left (v z))
    (hp_coords : ∀ z : Z, M.IsHomogeneousCoords (p z).left (v z)) :
    ∃ d : X ⟶ G, (∀ z : Z, e z ≫ d = p z) ∧ M.pull d.left = W := by
  -- `W` is the pull-back of the hyperplane bundle along a map `f : X ⟶ ℙ × S` over `S`, and `M`
  -- along a closed immersion `j : G ⟶ ℙ × S` over `S`.
  obtain ⟨f, hf_over, rfl⟩ := hW.exists_hom_projSpace X.hom
  obtain ⟨j, _, hj_over, rfl⟩ := hM.exists_isClosedImmersion
  obtain ⟨_, h_dense⟩ := he
  -- Equal homogeneous coordinates give equal points of projective space.
  have h_pt (z : Z) : (p z).left ≫ j = (e z).left ≫ f :=
    isProjEmbedding_projSpace.eq_of_isHomogeneousCoords (by simp [hf_over, hj_over]) (hp_coords z)
      (he_coords z) (LineBundle.exists_landsIn _ _)
  -- So `f` sends a dense set into the image of `j`, and factors through `j`.
  have h_mem (z : Z) (x : (Over.mk (η z)).left) : f ((e z).left x) ∈ range j :=
    ⟨(p z).left x, by rw [← Scheme.Hom.comp_apply, h_pt z, Scheme.Hom.comp_apply]⟩
  have h_dense_pre : Dense (f ⁻¹' range j) :=
    h_dense.mono (range_subset_iff.2 fun z ↦ h_mem z _)
  obtain ⟨d, rfl⟩ := exists_lift_of_dense_preimage j f h_dense_pre
  exact ⟨homMk d (by rw [← hf_over, ← hj_over, Category.assoc]),
    fun z ↦ OverMorphism.ext (by simp [← cancel_mono j, h_pt z]), by simp [pull_comp]⟩

end IsSeparatingFamily

end New

/-! ## Arcs from dense complex points to arbitrary points -/

section ArcExistence

open CategoryTheory AlgebraicGeometry Spec Scheme Set Ideal IsLocalRing MvPolynomial
  IsLocalization.AtPrime CommRingCat ValuativeRel Valuation IsIntegrallyClosed LocalSubring

namespace New

/-- The extension of a prime ideal of `A` to a polynomial ring over `A` is prime. -/
lemma isPrime_map_C_mvPolynomial {A σ : Type*} [CommRing A] (p : Ideal A) [p.IsPrime] :
    (p.map (C : A →+* MvPolynomial σ A)).IsPrime := by
  -- It is the kernel of the map to the polynomial ring over the domain `A ⧸ p`.
  rw [← p.mk_ker, ← ker_map]
  exact RingHom.ker_isPrime _

/-- Extension to a multivariable polynomial ring preserves minimality over an ideal. A
smaller prime would contract to a prime between the original ideal and its minimal prime;
faithful flatness identifies the contraction of the extended prime with the original prime. -/
private lemma map_C_mem_minimalPrimes {A σ : Type*} [CommRing A] {I p : Ideal A}
    (hp : p ∈ I.minimalPrimes) :
    p.map (C : A →+* MvPolynomial σ A) ∈ (I.map C).minimalPrimes := by
  obtain ⟨⟨hp_prime, hIp⟩, hp_min⟩ := hp
  have : Nontrivial A := (Ideal.Quotient.mk p).domain_nontrivial
  refine ⟨⟨isPrime_map_C_mvPolynomial p, map_mono hIp⟩, fun J ⟨hJ_prime, hIJ⟩ hJp ↦ ?_⟩
  apply map_le_of_le_comap
  exact hp_min ⟨hJ_prime.comap C, le_comap_of_map_le hIJ⟩
    ((comap_mono hJp).trans_eq p.comap_map_eq_self_of_faithfullyFlat)

/-- A prime of a noetherian ring that is minimal over one element extends to a prime of height at
most one in a polynomial ring in finitely many variables. -/
lemma height_map_C_le_one {A σ : Type*} [CommRing A] [IsNoetherianRing A] [Finite σ] {x : A}
    {p : Ideal A} (hp : p ∈ (span {x} : Ideal A).minimalPrimes) :
    (p.map (C : A →+* MvPolynomial σ A)).height ≤ 1 := by
  have : p.IsPrime := hp.1.1
  have : Nontrivial A := (Ideal.Quotient.mk p).domain_nontrivial
  -- The extension is minimal over `x`, so Krull's principal ideal theorem applies.
  exact height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ (map_C_mem_minimalPrimes hp)

/-- Let `p` be a prime of a noetherian domain `A` that is minimal over one element. A nonzero prime
`J` of a polynomial ring over `A` that lies in the extension of `p` equals that extension. -/
lemma eq_map_C_of_ne_bot_of_le_map_C {A σ : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] {x : A} {p : Ideal A} (hp : p ∈ (span {x} : Ideal A).minimalPrimes)
    {J : Ideal (MvPolynomial σ A)} [J.IsPrime] (hJ_ne : J ≠ ⊥) (hJ_le : J ≤ p.map C) :
    J = p.map C := by
  -- In the finitely many variables of a nonzero `w ∈ J`, the prime `J` cuts out a nonzero prime
  -- `J'` inside the extension of `p`, which has height at most one; so the two are equal.
  obtain ⟨w, hw_mem, hw_ne⟩ := J.ne_bot_iff.1 hJ_ne
  obtain ⟨n, u, hu, w, rfl⟩ := w.exists_fin_rename
  let J' : Ideal (MvPolynomial (Fin n) A) := J.comap (rename u).toRingHom
  have h_le : J' ≤ p.map C := by
    refine fun a ha ↦ (mem_map_C_iff (I := p) (f := a)).2 fun m ↦ ?_
    rw [← coeff_rename_mapDomain u hu]
    exact (mem_map_C_iff (I := p) (f := rename u a)).1 (hJ_le (mem_comap.1 ha)) _
  have h_ne_bot : J' ≠ ⊥ := J'.ne_bot_iff.2 ⟨w, mem_comap.2 hw_mem, ne_zero_of_map hw_ne⟩
  have h_eq : J' = p.map C := J'.eq_of_le_of_height_le h_le
    ((height_map_C_le_one hp).trans (by simpa [Order.one_le_iff_ne_zero] using h_ne_bot))
  refine hJ_le.antisymm (map_le_of_le_comap fun a ha ↦ ?_)
  simpa [J'] using h_eq.ge (mem_map_of_mem C ha)

section ValuationRankOne

variable {K : Type*} [Field K] (V : ValuationSubring K)

/-- Let `V` be a valuation subring of a field in which every nonzero prime ideal contains the
maximal ideal. Then the valuation of `V` is archimedean: every value is bounded by a
power of any value above one. -/
lemma exists_valuation_le_pow_of_maximalIdeal_le
    (hV : ∀ J : Ideal V, J.IsPrime → J ≠ ⊥ → maximalIdeal V ≤ J) (z : K)
    {y : K} (hy : 1 < V.valuation y) :
    ∃ n : ℕ, V.valuation z ≤ V.valuation y ^ n := by
  -- The element `y⁻¹` lies in the maximal ideal, so a power of it lies in the nonzero ideal `I` of
  -- denominators of `z`.
  let I : Ideal V := (1 : Submodule V K).comap (LinearMap.toSpanSingleton V K z)
  have h_mem_iff (a : V) : a ∈ I ↔ ∃ w : V, (w : K) = a * z := by simp [I, Algebra.smul_def]
  obtain ⟨⟨c, hc⟩, w₀, hw₀⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors V) z
  have hI_ne : I ≠ ⊥ := I.ne_bot_iff.2
    ⟨c, (h_mem_iff c).2 ⟨w₀, by simpa [Algebra.smul_def] using hw₀⟩, nonZeroDivisors.ne_zero hc⟩
  have h_rad : maximalIdeal V ≤ I.radical := by
    rw [radical_eq_sInf]
    exact le_sInf fun J ⟨hIJ, hJ⟩ ↦ hV J hJ (ne_bot_of_le_ne_bot hI_ne hIJ)
  obtain ⟨_, hy_max⟩ := V.mem_nonunits_iff_exists_mem_maximalIdeal.1
    (show y⁻¹ ∈ V.nonunits by simpa [V.mem_nonunits_iff] using inv_lt_one_of_one_lt₀ hy)
  obtain ⟨n, hn⟩ := mem_radical_iff.1 (h_rad hy_max)
  -- Since `y⁻¹ ^ n * z` lies in `V`, its valuation is at most one.
  obtain ⟨w, hw⟩ : ∃ w : V, (w : K) = y⁻¹ ^ n * z := (h_mem_iff _).1 hn
  have h_le : V.valuation (y⁻¹ ^ n * z) ≤ 1 := hw ▸ V.valuation_le_one w
  exact ⟨n, by simpa [inv_pow, inv_mul_le_one₀ (pow_pos (zero_lt_one.trans hy) n)] using h_le⟩

/-- A valuation subring `V` of a field, in which every prime ideal with a nonzero element `c`
contains the maximal ideal, is the ring of a valuation with values in `ℝ≥0`. -/
lemma exists_nnreal_valuation
    (hV : ∀ J : Ideal V, J.IsPrime → ∀ c ∈ nonZeroDivisors V, c ∈ J → maximalIdeal V ≤ J) :
    ∃ v : Valuation K NNReal, v.valuationSubring = V := by
  -- The canonical valuation of the valuative relation of `V` is equivalent to that of `V`.
  let : ValuativeRel K := ofValuation V.valuation
  have : V.valuation.Compatible := .ofValuation V.valuation
  have h : (valuation K).IsEquiv V.valuation := isEquiv _ _
  -- The value group is archimedean, hence has rank at most one and embeds into `ℝ≥0` by some `g`.
  obtain ⟨g, hg⟩ : IsRankLeOne K := isRankLeOne_iff_mulArchimedean.2
    ⟨valuation_surjective.forall₂.2 fun z y hy ↦
      (exists_valuation_le_pow_of_maximalIdeal_le V (fun J hJ hne ↦ (J.ne_bot_iff.1 hne).elim
        fun c ⟨hc, hc0⟩ ↦ hV J hJ c (mem_nonZeroDivisors_of_ne_zero hc0) hc) z
        (h.one_lt_iff_one_lt.1 hy)).imp fun n hn ↦ by rwa [← map_pow, h.le_iff_le, map_pow]⟩
  exact ⟨(valuation K).map ⟨g, hg.monotone⟩, V.valuationSubring_valuation ▸
    (isEquiv_iff_valuationSubring _ _).1 ((isEquiv_map_self_of_strictMono _ hg.injective).trans h)⟩

end ValuationRankOne

/-- In a valuation ring `W` over a local ring `O`, any finite subset `r` of `maximalIdeal O` has a
common divisor `x ∈ maximalIdeal O` after mapping to `W`. -/
private lemma exists_mem_maximalIdeal_dvd_finset {O W : Type*} [CommRing O] [IsLocalRing O]
    [CommRing W] [IsDomain W] [ValuationRing W] [Algebra O W] {r : Finset O}
    (hr : (r : Set O) ⊆ maximalIdeal O) :
    ∃ x : (maximalIdeal O : Set O), ∀ y : r, ∃ c : W, algebraMap O W y = algebraMap O W x * c := by
  have h_total : Std.Total fun a b : W ↦ b ∣ a := ⟨fun a b ↦ ValuationRing.dvd_total b a⟩
  exact (h_total.directed fun y : (maximalIdeal O : Set O) ↦ algebraMap O W y).finite_le
    (inclusion hr)

/-- Blowing up inside a valuation ring. Let `O ⟶ W` be a local map from a noetherian local ring to
a valuation ring. Then `W` has a noetherian `O`-subalgebra `A` with a prime `p` that is minimal
over one element and lies over the maximal ideal of `O`. -/
lemma exists_subalgebra_minimalPrimes_span_singleton (O W : Type*) [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [CommRing W] [IsDomain W] [ValuationRing W] [Algebra O W]
    [IsLocalHom (algebraMap O W)] :
    ∃ (A : Subalgebra O W) (x : A) (p : Ideal A), IsNoetherianRing A ∧
      p ∈ (span {x} : Ideal A).minimalPrimes ∧ maximalIdeal O ≤ p.comap (algebraMap O A) := by
  obtain ⟨r, hr⟩ := (maximalIdeal O).fg_of_isNoetherianRing
  -- Divisibility in `W` is total, so one element `x` of the maximal ideal divides all its
  -- generators; `A` is generated by the quotients `k y = y / x`, so the maximal ideal becomes
  -- principal in `A`.
  obtain ⟨⟨x, hx_mem⟩, hx⟩ :=
    exists_mem_maximalIdeal_dvd_finset (W := W) (r := r) (subset_span.trans hr.le)
  choose k hk using hx
  let A : Subalgebra O W := (aeval (R := O) k).range
  have hx_nonunit : ¬IsUnit (algebraMap O A x) :=
    fun h ↦ map_nonunit (algebraMap O W) x hx_mem (h.map A.val)
  obtain ⟨p, hp⟩ := nonempty_minimalPrimes (span_singleton_ne_top hx_nonunit)
  have h_dvd (y : r) : algebraMap O A x ∣ algebraMap O A y :=
    ⟨⟨k y, X y, aeval_X k y⟩, Subtype.ext (hk y)⟩
  -- `A` is noetherian as the image of a polynomial ring in finitely many variables over `O`.
  refine ⟨A, algebraMap O A x, p, inferInstance, hp, ?_⟩
  exact hr.ge.trans <| span_le.2 fun y hy ↦
    Ideal.IsMinimalPrime.le hp (mem_span_singleton.2 (h_dvd ⟨y, hy⟩))

/-- Let `e` identify a ring `R` with a subring of a field `K`. Every prime `P` of `R` is the centre
of a valuation subring `U` of `K` that contains `R`. -/
@[stacks 00IA "for a prime of a subring"]
lemma exists_valuationSubring_comap_maximalIdeal_eq {R K : Type*} [CommRing R] [Field K]
    {B : Subring K} (e : R ≃+* B) (P : Ideal R) [P.IsPrime] :
    ∃ (U : ValuationSubring K) (f : R →+* U),
      (∀ a : R, (f a : K) = e a) ∧ (maximalIdeal U).comap f = P := by
  let φ : R →+* K := B.subtype.comp e.toRingHom
  have hφ : Function.Injective φ := Subtype.val_injective.comp e.injective
  obtain ⟨U, hU, hP⟩ := φ.exists_valuationSubring_mem_and_mem_nonunits_iff P
    (by simp [(RingHom.injective_iff_ker_eq_bot φ).mp hφ])
  let f := φ.codRestrict U hU
  refine ⟨U, f, fun _ ↦ rfl, ext fun a ↦ ?_⟩
  exact (ValuationSubring.coe_mem_nonunits_iff (a := f a)).symm.trans (hP a)

/-- If `U` is a valuation subring of `K` with centre `p.map C` over a transcendence basis `t` of
`K` over `A`, and `q` is a prime of `U` minimal over the extension of `p.map C`, then the
localization `U.ofPrime q` has rank at most one: every prime containing a non-zero-divisor contains
its maximal ideal. -/
private lemma maximalIdeal_le_of_ofPrime_minimal {A K : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Field K] [Algebra A K] {x : A} {p : Ideal A}
    (hp : p ∈ (span {x} : Ideal A).minimalPrimes) {t : Set K}
    (ht : IsTranscendenceBasis A (Subtype.val : t → K))
    {U : ValuationSubring K} {f : MvPolynomial t A →+* U}
    (hf : ∀ a : MvPolynomial t A, (f a : K) = (ht.1.aevalEquiv.toRingEquiv a : K))
    (h_centre : (maximalIdeal U).comap f = p.map C) {q : Ideal U} [q.IsPrime]
    (hq : q ∈ ((p.map C).map f).minimalPrimes) (hq_le : q ≤ maximalIdeal U)
    (J : Ideal (U.ofPrime q)) (hJ : J.IsPrime) (c : U.ofPrime q)
    (hc : c ∈ nonZeroDivisors (U.ofPrime q)) (hcJ : c ∈ J) :
    maximalIdeal (U.ofPrime q) ≤ J := by
  let V : ValuationSubring K := U.ofPrime q
  let g : MvPolynomial t A →+* V := (algebraMap U V).comp f
  let : Algebra (MvPolynomial t A) V := g.toAlgebra
  rw [← map_eq_maximalIdeal q V, map_le_iff_le_comap]
  -- The ideals of the valuation ring `U` are totally ordered, so we may assume `J ∩ U ≤ q`.
  obtain hqJ | hJq : q ≤ J.comap (algebraMap U V) ∨ J.comap (algebraMap U V) ≤ q :=
    (ValuationRing.le_total_ideal U).total _ _
  · exact hqJ
  -- As `K` is algebraic over the polynomial ring, `c` divides a polynomial `w ≠ 0`.
  have hc_alg : IsAlgebraic (MvPolynomial t A) c :=
    (ht.isAlgebraic.isAlgebraic (c : K)).of_ringHom_of_comp_eq
      (RingHom.ofClass ht.1.aevalEquiv.toRingEquiv) _
      ht.1.aevalEquiv.toRingEquiv.surjective V.subtype_injective (RingHom.ext fun a ↦ (hf a).symm)
  obtain ⟨w, hw_ne, hcw⟩ : ∃ w : MvPolynomial t A, w ≠ 0 ∧ c ∣ g w :=
    hc_alg.exists_ne_zero_dvd hc
  have h_comap : J.comap g = (J.comap (algebraMap U V)).comap f := (comap_comap _ _).symm
  have hJP : J.comap g ≤ p.map C :=
    h_comap.trans_le ((comap_mono (hJq.trans hq_le)).trans_eq h_centre)
  have hJ_eq : J.comap g = p.map C := eq_map_C_of_ne_bot_of_le_map_C hp
    ((J.comap g).ne_bot_iff.2 ⟨w, mem_of_dvd J hcw hcJ, hw_ne⟩) hJP
  -- So `J ∩ U` contains the extension of `p`, and `q` is minimal among such primes.
  have hPJ : (p.map C).map f ≤ J.comap (algebraMap U V) :=
    map_le_iff_le_comap.2 (hJ_eq.ge.trans_eq h_comap)
  exact hq.2 ⟨hJ.comap _, hPJ⟩ hJq

/-- Let `A` be a noetherian subring of a field `K` and `p` a prime of `A` that is minimal over one
element. Then `A` lies in the ring of a valuation `v` of `K` with values in `ℝ≥0`, in such a way
that `p` lies in the maximal ideal. -/
lemma exists_nnreal_valuation_le_comap_maximalIdeal {A : Type*} (K : Type*) [CommRing A]
    [IsDomain A] [IsNoetherianRing A] [Field K] [Algebra A K] [FaithfulSMul A K] {x : A}
    {p : Ideal A} (hp : p ∈ (span {x} : Ideal A).minimalPrimes) :
    ∃ (v : Valuation K NNReal) (ψ : A →+* v.valuationSubring),
      (∀ a : A, (ψ a : K) = algebraMap A K a) ∧ p ≤ (maximalIdeal v.valuationSubring).comap ψ := by
  -- Adjoin a transcendence basis `t`, take a valuation ring `U` with centre the extension of `p`,
  -- and localise at a prime `q` minimal over `p`. The result `V` has rank at most one.
  have hp_prime : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis A K
  let P : Ideal (MvPolynomial t A) := p.map C
  have hP_prime : P.IsPrime := isPrime_map_C_mvPolynomial p
  let e : MvPolynomial t A ≃+* (Algebra.adjoin A (range (Subtype.val : t → K))).toSubring :=
    ht.1.aevalEquiv.toRingEquiv
  obtain ⟨U, f, hf, h_centre⟩ := exists_valuationSubring_comap_maximalIdeal_eq e P
  obtain ⟨q, hq, hq_le⟩ := exists_minimalPrimes_le (map_le_of_le_comap h_centre.ge)
  have : q.IsPrime := hq.1.1
  let V : ValuationSubring K := U.ofPrime q
  let g : MvPolynomial t A →+* V := (algebraMap U V).comp f
  obtain ⟨v, hv⟩ := exists_nnreal_valuation V
    (maximalIdeal_le_of_ofPrime_minimal hp ht hf h_centre hq hq_le)
  exact ⟨v, hv ▸ ⟨g.comp C, fun a ↦ (hf (C a)).trans (aeval_C _ a),
    fun a ha ↦ (under_maximalIdeal V q).ge (hq.1.2 (mem_map_of_mem f (mem_map_of_mem C ha)))⟩⟩

/-- If the image of the closed point of `Spec K` under `t` specializes to `s`, then `t` factors
through the spectrum of the stalk at `s` via the corresponding map on stalks. -/
lemma comp_fromSpecStalk_of_specializes {S : Scheme} {K : CommRingCat} [IsLocalRing K]
    (t : Spec K ⟶ S) {s : S} (h : t (closedPoint K) ⤳ s) :
    Spec.map (S.presheaf.stalkSpecializes h ≫ stalkClosedPointTo t) ≫ S.fromSpecStalk s = t := by
  rw [Spec.map_comp, Category.assoc, SpecMap_stalkSpecializes_fromSpecStalk]
  exact Spec_stalkClosedPointTo_fromSpecStalk t

/-- Any ring homomorphism `θ : O →+* ℂ` from a local noetherian ring `O` factors through a local
homomorphism `φ : O →+* v.valuationSubring` for some real valuation `v : Valuation ℂ NNReal`. -/
private lemma exists_nnreal_valuation_factor_localHom {O : Type*} [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] (θ : O →+* ℂ) :
    ∃ (v : Valuation ℂ NNReal) (φ : O →+* v.valuationSubring),
      IsLocalHom φ ∧ v.valuationSubring.subtype.comp φ = θ := by
  -- By blowing up at the maximal ideal, find a noetherian subring `A` of `ℂ` containing the image
  -- of `O`, with a prime `p` over the maximal ideal minimal over one element; take a real
  -- valuation `v` centred above `p`.
  obtain ⟨W, hW, hW_local⟩ := exists_factor_valuationRing θ
  let : Algebra O W := (θ.codRestrict W hW).toAlgebra
  have : IsLocalHom (algebraMap O W) := hW_local
  obtain ⟨A, x, p, _, hp, h_max_le⟩ := exists_subalgebra_minimalPrimes_span_singleton O W
  obtain ⟨v, ψ, hψ, hp_le⟩ := exists_nnreal_valuation_le_comap_maximalIdeal ℂ hp
  let φ : O →+* v.valuationSubring := ψ.comp (algebraMap O A)
  have h_local : maximalIdeal O ≤ (maximalIdeal v.valuationSubring).comap φ :=
    fun y hy ↦ hp_le (h_max_le hy)
  -- in `local_hom_tfae`, item 4 (`maximalIdeal ≤ comap`) implies item 1 (`IsLocalHom`)
  exact ⟨v, φ, ((local_hom_tfae φ).out 4 1).1 h_local,
    RingHom.ext fun a ↦ hψ (algebraMap O A a)⟩

/-- Let `S` be a locally noetherian scheme with finitely many complex points `η i` whose images are
dense. For every point `s` of `S` there are an index `i`, a valuation `v` of `ℂ` with values in
`ℝ≥0` and a morphism `a` from the spectrum of its valuation ring `V` to `S` that restricts to `η i`
along `Spec ℂ ⟶ Spec V` (the map `specMap` of the inclusion) and sends the closed point to `s`. -/
lemma exists_valuative_arc_of_isDenseFamily {S : Scheme} {ι : Type} [IsLocallyNoetherian S]
    [Finite ι] (η : ι → (Spec (of ℂ) ⟶ S)) (hη : IsDenseFamily η) (s : S) :
    ∃ (i : ι) (v : Valuation ℂ NNReal) (a : Spec (of v.valuationSubring) ⟶ S),
      specMap v.valuationSubring.subtype ≫ a = η i ∧
      a (closedPoint (of v.valuationSubring)) = s := by
  -- Some `η i` specialises to `s`, which gives a map `θ` from the local ring `O` at `s` to `ℂ`.
  obtain ⟨i, h_spec⟩ : ∃ i : ι, η i (closedPoint ℂ) ⤳ s := by
    simpa [← iUnion_singleton_eq_range, ← specializes_iff_mem_closure] using hη s
  let O : CommRingCat := S.presheaf.stalk s
  let θ : O ⟶ of ℂ := S.presheaf.stalkSpecializes h_spec ≫ stalkClosedPointTo (η i)
  obtain ⟨v, φ, _, hφ_eq⟩ :
      ∃ (v : Valuation ℂ NNReal) (φ : O →+* v.valuationSubring),
        IsLocalHom φ ∧ v.valuationSubring.subtype.comp φ = θ.hom :=
    exists_nnreal_valuation_factor_localHom θ.hom
  -- The arc is `Spec V → Spec O → S`, with `V` the ring of `v`.
  refine ⟨i, v, Spec.map (ofHom φ) ≫ S.fromSpecStalk s, ?_, ?_⟩
  · have hφ : ofHom φ ≫ ofHom v.valuationSubring.subtype = θ := CommRingCat.hom_ext hφ_eq
    rw [← map_comp_assoc, hφ]
    exact comp_fromSpecStalk_of_specializes (η i) h_spec
  · -- `φ` is local, so the closed point goes to the closed point.
    exact (congrArg (S.fromSpecStalk s) Spec_closedPoint).trans fromSpecStalk_closedPoint

end New

end ArcExistence
