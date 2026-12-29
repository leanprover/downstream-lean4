module

import TauCeti.Algebra.Group.AffineSequence
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.LinearAlgebra.QuadraticForm.OfParallelogram
public import Lib.Cohomology.Etale.Basic
public import Lib.General.Geometry.ProjectiveSpace
public import Lib.Shimura.AbelianScheme.Basic

/-!
# Pairings of line bundle classes on abelian schemes and their fpqc descent

This file studies classes of line bundles on commutative group schemes and abelian schemes. Line
bundles are cocycles (`New.LineBundle`), and `New.Pic` is written additively. For a class `c` and
points `x`, `y`, the pairing `New.Pic.pairing c x y` is the class (x + y)^*c − x^*c − y^*c + 0^*c.
The file proves rules for the pairing, a quasi-finiteness criterion, and stability of abelian
schemes under base change. It also treats the descent of identities between pairings along an fpqc
cover.

## Main definitions and results

* `New.Variety.locallyQuasiFinite_of_pull_picClass`: a map that pulls a class back to a nonzero
  multiple of an embedding class is locally quasi-finite.
* `New.Pic.ParallelogramLaw.pairing_add_zsmul_left`,
  `New.Pic.ParallelogramLaw.pairing_nsmul_left`, `New.Variety.pairing_comm`,
  `New.Variety.pairing_comp`: rules for the pairing.
* `New.Variety.pull_nsmul_eq_sq_smul`: over a local ring, multiplication by `m` pulls `c` back to
  `m² c` if `c` satisfies the parallelogram law.

Notions from other files:
* `New.Pic.atPoint`: For c in Pic A and a T-point x of A, the pull-back x^*c in Pic T.
* `New.Pic.ParallelogramLaw`: (x + y)^*c + (x − y)^*c + 2·0^*c = 2(x^*c + y^*c) for all points.
* `New.IsAbelianScheme`: a commutative group scheme A over S is abelian if it is smooth and proper
  over S and multiplication by every m ≠ 0 is surjective.
* `New.LineBundle.IsProjEmbedding L s`: `L` embeds `X` in projective space over `S`: it is a linear
  system, `s` is proper, and points of one chart with the same coordinates and the same image in `S`
  are equal.

## Relation to the literature

Known; see `Lib.Shimura.AbelianScheme.IsogenyFlatness` for sources.
-/

@[expose] public section

/-! ## Quasi-finiteness, rules for the pairing, and multiplication by m -/

namespace New

open CategoryTheory Over AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
  LineBundle Pic MorphismProperty

variable {S : Scheme} {A B T : Over S}

/-- If `M` embeds `A` projectively over `f : A ⟶ B` and its Picard class pulls back from `B`, then
any base change of `f` to the spectrum of a local ring `R` is finite: on the pullback `X`, the
pulled-back bundle is trivial and still embeds `X` projectively over `Spec R`. -/
private lemma isFinite_of_isPullback_of_pull_picClass {A B X : Scheme} {R : CommRingCat}
    [IsLocalRing R] {ι : Type} {c : Pic B} {M : LineBundle A ι} {f : A ⟶ B}
    (hM : M.IsProjEmbedding f) (hf : Pic.pull f c = M.picClass)
    {p : X ⟶ A} {s : X ⟶ Spec R} {q : Spec R ⟶ B} (h_pb : IsPullback p s f q) :
    IsFinite s := by
  -- The pullback `M.pull p` embeds `X` projectively over `Spec R`.
  have h_emb : (M.pull p).IsProjEmbedding s := hM.of_isPullback h_pb
  -- The class of `M.pull p` is pulled back from `Spec R`, whose Picard group is trivial, so it
  -- vanishes.
  have h_class : (M.pull p).picClass = 0 := by
    simpa [c.pull_comp, eq_zero_of_isLocalRing, hf] using congrArg (fun g ↦ Pic.pull g c) h_pb.w
  exact h_emb.isFinite_of_picClass_eq_zero h_class

/-- Let N be a linear system separating the points of A, proper over S, and let B be separated
over S. An S-morphism f : A → B with f^*c = m[N] for some c in Pic B and m ≠ 0 is locally
quasi-finite. -/
lemma Variety.locallyQuasiFinite_of_pull_picClass [IsSeparated B.hom] {ι : Type} {c : Pic B.left}
    {m : ℕ} {N : LineBundle A.left ι} (hN : N.IsProjEmbedding A.hom) {f : A ⟶ B} (hm : m ≠ 0)
    (hf : Pic.pull f.left c = m • N.picClass) :
    LocallyQuasiFinite f.left := by
  -- On a fibre `X` of `f` the embedding system `N.pow m` is a trivial bundle, so its sections are
  -- global functions. They embed `X` as a closed subscheme of affine space, so `X` is affine.
  have hN_pow : (N.pow m).IsProjEmbedding A.hom := hN.pow hm
  have hA_proper : IsProper A.hom := hN.isProper
  have hf_proper : IsProper f.left := inferInstance
  -- Since `B` is separated over `S`, `N.pow m` is also a projective embedding over `B`.
  have hN_pow_f : (N.pow m).IsProjEmbedding f.left :=
    ⟨hN_pow.isLinearSystem, hf_proper, fun ha hb h_coord h_base ↦
      hN_pow.eq_of_transition_eq ha hb h_coord (by rw [← f.w, reassoc_of% h_base])⟩
  refine locallyQuasiFinite_iff_isFinite_fiber.mpr fun b ↦ ?_
  exact isFinite_of_isPullback_of_pull_picClass hN_pow_f (by simpa [picClass_pow] using hf)
    (IsPullback.of_hasPullback f.left (B.left.fromSpecResidueField b))

variable [AddObj A]
  {c : Pic A.left} {S' : Scheme} (b : S' ⟶ S)
  {O : Type} [CommRing O] [ModuleObj O A] (x y z : T ⟶ A) (m : ℕ)

/-! ### The pairing of a class that satisfies the parallelogram law -/

/-- If `c` satisfies the parallelogram law, its pairing `⟨·, ·⟩` (`New.Pic.pairing`) satisfies
`⟨x + y, z⟩ + ⟨x - y, z⟩ = 2 ⟨x, z⟩` for `T`-points `x`, `y`, `z` of `A`. -/
lemma Pic.ParallelogramLaw.pairing_add_add_pairing_sub (hc : c.ParallelogramLaw) (x y z : T ⟶ A) :
    c.pairing (x + y) z + c.pairing (x - y) z = 2 • c.pairing x z := by
  grind [pairing, ParallelogramLaw, sub_add_eq_add_sub]

/-- If `c` in `Pic A` satisfies the parallelogram law (`New.Pic.ParallelogramLaw`), then along any
arithmetic progression `a + m • b` (`m : ℤ`) of `T`-points of `A`, the pairing `⟨a + m • b, z⟩` is
affine in `m`: it equals `⟨a, z⟩ + m • (⟨a + b, z⟩ - ⟨a, z⟩)`. -/
lemma Pic.ParallelogramLaw.pairing_add_zsmul_left (hc : c.ParallelogramLaw) (a b z : T ⟶ A)
    (m : ℤ) :
    c.pairing (a + m • b) z = c.pairing a z + m • (c.pairing (a + b) z - c.pairing a z) := by
  have h_nat (x y : T ⟶ A) (n : ℕ) :
      c.pairing (x + n • y) z = c.pairing x z + n • (c.pairing (x + y) z - c.pairing x z) := by
    have h_rec (i : ℕ) (_ : i + 2 < n + 1) :
        c.pairing (x + i • y) z + c.pairing (x + (i + 2) • y) z =
          2 • c.pairing (x + (i + 1) • y) z := by
      have h_sub : x + (i + 1) • y - y = x + i • y := by
        rw [succ_nsmul, ← add_assoc, add_sub_cancel_right]
      have h_add : x + (i + 1) • y + y = x + (i + 2) • y := by
        rw [add_assoc, ← succ_nsmul]
      simpa [h_add, h_sub, add_comm] using hc.pairing_add_add_pairing_sub (x + (i + 1) • y) y z
    simpa using TauCeti.eq_add_nsmul_sub_of_add_eq_two_nsmul h_rec n (Nat.lt_succ_self n)
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · simpa using h_nat a b n
  · -- The step `-b` reverses the first difference by the parallelogram law at `(a, b)`.
    have h_step : c.pairing (a + -b) z - c.pairing a z =
        -(c.pairing (a + b) z - c.pairing a z) := by
      have h_par := hc.pairing_add_add_pairing_sub a b z
      rw [sub_eq_add_neg] at h_par
      grind [two_nsmul]
    calc c.pairing (a + -(n : ℤ) • b) z
        = c.pairing (a + n • (-b)) z := by rw [neg_zsmul, natCast_zsmul, smul_neg]
      _ = c.pairing a z + n • (c.pairing (a + -b) z - c.pairing a z) := h_nat a (-b) n
      _ = c.pairing a z + -(n : ℤ) • (c.pairing (a + b) z - c.pairing a z) := by
            rw [h_step, smul_neg, ← natCast_zsmul, ← neg_zsmul]

/-- If c in Pic A satisfies the parallelogram law on a commutative group scheme A over S, then ⟨mx,
y⟩ = m⟨x, y⟩ in Pic T for T-points x, y and natural m, where ⟨x,
y⟩ = (x+y)^*c − x^*c − y^*c + 0^*c. -/
lemma Pic.ParallelogramLaw.pairing_nsmul_left (hc : c.ParallelogramLaw) (x y : T ⟶ A) (m : ℕ) :
    c.pairing (m • x) y = m • c.pairing x y := by
  simpa [pairing] using hc.pairing_add_zsmul_left 0 x y m

/-- If `c` satisfies the parallelogram law, the pairing of `m • c` at `(x, y)` is the pairing of `c`
at `(m • x, y)`. -/
lemma Pic.ParallelogramLaw.nsmul_pairing_eq_pairing_nsmul (hc : c.ParallelogramLaw) (x y : T ⟶ A)
    (m : ℕ) :
    (m • c).pairing x y = c.pairing (m • x) y := by
  rw [hc.pairing_nsmul_left]
  simp [pairing, atPoint, smul_sub]

/-- For a base change `p : A' → A`, a line bundle `N` on `A`, and `T`-points `u`, `v` of `A'`, the
Picard pairing of the pulled-back class `(p* N).picClass` at `(u, v)` equals the pairing of
`N.picClass` at `(p ∘ u, p ∘ v)`. -/
lemma IsGroupBaseChange.pairing_picClass_pull {b : S' ⟶ S} {A' : Over S'} [AddObj A']
    [ModuleObj O A'] {p : (CategoryTheory.Over.map b).obj A' ⟶ A} (h : IsGroupBaseChange b p)
    {T : Over S'} {ι : Type} {N : LineBundle A.left ι} (u v : T ⟶ A') :
    Pic.pairing (A := A') (N.pull p.left).picClass u v =
      N.picClass.pairing (h.pointEquiv u) (h.pointEquiv v) := by
  simp only [Pic.pairing, h.atPoint_picClass_pull, LinearEquiv.map_add, LinearEquiv.map_zero]

/-- The parallelogram law (`New.Pic.ParallelogramLaw`) for a line bundle class pulls back along a
base change of commutative group schemes (`New.IsGroupBaseChange`). -/
lemma Pic.ParallelogramLaw.of_isGroupBaseChange {b : S' ⟶ S} {A' : Over S'} [AddObj A']
    [ModuleObj O A'] {p : (CategoryTheory.Over.map b).obj A' ⟶ A} (h : IsGroupBaseChange b p)
    {ι : Type} {N : LineBundle A.left ι} (hN : N.picClass.ParallelogramLaw) :
    Pic.ParallelogramLaw (A := A') (N.pull p.left).picClass := fun _ u v ↦ by
  simpa only [h.atPoint_picClass_pull, LinearEquiv.map_add, map_sub h.pointEquiv,
    LinearEquiv.map_zero] using hN (h.pointEquiv u) (h.pointEquiv v)

namespace Variety

/-! ### Base change and products -/

/-- Let `A` be a commutative group scheme over `S` with an action of the ring `O` (`ModuleObj O A`).
The pull-back of `A` along `b : S' → S`, with the counit as projection, is a base change in the
sense of `New.IsGroupBaseChange`: the square is a pullback, and composing with the counit is
`O`-linear on points. -/
lemma isGroupBaseChange_counit :
    IsGroupBaseChange b (A := A) ((mapPullbackAdj b).counit A) where
  isPullback := IsPullback.of_hasPullback A.hom b
  linear {U} := by
    -- The module structure on the `U`-points of the pullback is transported along the adjunction
    -- bijection `e`, and `e.symm` is composition with the counit.
    let e : ((CategoryTheory.Over.map b).obj U ⟶ A) ≃ (U ⟶ (pullback b).obj A) :=
      (mapPullbackAdj b).homEquiv U A
    have h_add (x y : (CategoryTheory.Over.map b).obj U ⟶ A) : e (x + y) = e x + e y := by
      unfold pullbackAddObj
      simp [e, Adjunction.homEquiv, Functor.map_add', comp_add]
    change IsLinearMap O e.symm
    exact (AddEquiv.linearEquiv O (AddEquiv.mk e h_add).symm).isLinear

/-- The pairing `⟨x, y⟩ = (x + y)^*c − x^*c − y^*c + 0^*c` of a class `c` in `Pic A` is symmetric
in the `T`-points `x`, `y` of `A`. -/
lemma pairing_comm : c.pairing x y = c.pairing y x := by grind [pairing]

/-- Pairing after pulling `c` back along a homomorphism `f : B → A` is pairing at the images under
`f`. -/
lemma pairing_comp [AddObj B] (f : B ⟶ A) [IsAdditive f] (x y : T ⟶ B) :
    (c.pull f.left).pairing x y = c.pairing (x ≫ f) (y ≫ f) := by
  simp [pairing, Pic.atPoint, ← c.pull_comp, ← comp_left, add_comp]

/-- The base change of an abelian scheme along `b : S' → S` is an abelian scheme over `S'`. -/
noncomputable instance [i : IsAbelianScheme B] : IsAbelianScheme (pullback b B) :=
  -- `h`: the pull-back of `B` along `b`, with the counit as projection, is a group base change.
  have h := isGroupBaseChange_counit b
  -- Smoothness and properness pass to the base change, and multiplication by `m` on the
  -- pullback is the base change of multiplication by `m` on `B`.
  IsAbelianScheme.mk (toSmooth := of_isPullback h.isPullback i.toSmooth)
    (toIsProper := of_isPullback h.isPullback i.toIsProper) fun m hm ↦
      of_isPullback (.of_bot (by simp_rw [w, h.isPullback]) (h.nsmul_id_comp m).symm h.isPullback)
        (i.nsmul_surjective m hm)

variable {R : CommRingCat} {A : Over (Spec R)} [IsLocalRing R] [AddObj A] {c : Pic A.left}

/-! ### Group schemes over a local ring -/

/-- Let `A` be a commutative group scheme over a local ring and `c` a class in `Pic A` that
satisfies the parallelogram law `New.Pic.ParallelogramLaw`. Then the pull-back of `c` under
multiplication by a natural number `m` is `m² c`. -/
lemma pull_nsmul_eq_sq_smul (hc : c.ParallelogramLaw) (m : ℕ) :
    Pic.pull (m • 𝟙 A).left c = m ^ 2 • c := by
  simpa [Pic.atPoint, pow_two] using
    TauCeti.QuadraticMap.map_nsmul_of_parallelogram (f := fun x : A ⟶ A ↦ c.atPoint x)
      (by simp) (fun x y ↦ by simpa [smul_add] using hc x y) m (𝟙 A)

end Variety

end New

/-!
## Descent of pairing identities along an fpqc cover

A' is a base change to S of an abelian variety over a field, and f : A → A₁ is flat, surjective and
quasi-compact over S.

* `New.Variety.eq_pull_zero_section`: a class on A₁ × A' that is trivial on A × A' is pulled back
  from A₁ × 0.
* `New.Variety.pairing_eq_of_fpqc_cover`: an identity between two pairings that holds for points
  factoring through f holds for all points.

The idea: global functions on a base change of A' are constant along A'
(`New.Variety.hasConstFunctions_of_isPullback`), so a frame normalised along the zero section
descends.
-/

section PairingDescent

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Over New LineBundle
  Pic

/-- Let `f : A → A₁` be a morphism over `S`. For `T`-points `x` of `A` and `a` of `A'`, the point
`(x, a)` of `A × A'` maps to `(f x, a)` under `f × 1` (as morphisms of underlying schemes). -/
lemma New.Variety.lift_left_comp_whiskerRight_left {S : Scheme.{0}} {A A₁ T A' : Over S}
    (x : T ⟶ A) (a : T ⟶ A') (f : A ⟶ A₁) :
    (lift x a).left ≫ (f ▷ A').left = (lift (x ≫ f) a).left := by
  rw [← comp_left, lift_whiskerRight]

/-- Let `f : A → A₁` be a morphism over `S`. Two `Y`-points of `A × A'` with the same image under
`f × 1` lie over one point `s` of `S` and have the form `(x, z)` and `(y, z)` with `f x = f y`. -/
lemma New.Variety.exists_eq_lift_of_comp_whiskerRight_eq {S : Scheme.{0}} {A A₁ A' : Over S}
    (f : A ⟶ A₁) {Y : Scheme}
    {t t' : Y ⟶ (A ⊗ A').left} (same_image : t ≫ (f ▷ A').left = t' ≫ (f ▷ A').left) :
    ∃ (s : Y ⟶ S) (x y : Over.mk s ⟶ A) (z : Over.mk s ⟶ A'),
      x ≫ f = y ≫ f ∧ (lift x z).left = t ∧ (lift y z).left = t' := by
  let s : Y ⟶ S := t ≫ (A ⊗ A').hom
  have ht' : t' ≫ (A ⊗ A').hom = s := by
    rw [← Over.w (f ▷ A'), ← reassoc_of% same_image, Over.w]
  -- `t` and `t'` underlie points `u` and `u'` over `s`; take their components
  obtain ⟨u, hu⟩ : ∃ u : Over.mk s ⟶ A ⊗ A', u.left = t := ⟨homMk t, rfl⟩
  obtain ⟨u', hu'⟩ : ∃ u' : Over.mk s ⟶ A ⊗ A', u'.left = t' := ⟨homMk t' ht', rfl⟩
  have h_image : u ≫ f ▷ A' = u' ≫ f ▷ A' := by
    apply OverMorphism.ext
    rw [comp_left, comp_left, hu, hu', same_image]
  have h_fst : (u ≫ fst A A') ≫ f = (u' ≫ fst A A') ≫ f := by simpa using h_image =≫ fst A₁ A'
  have h_snd : u ≫ snd A A' = u' ≫ snd A A' := by simpa using h_image =≫ snd A₁ A'
  refine ⟨s, u ≫ fst A A', u' ≫ fst A A', u ≫ snd A A', h_fst, ?_, ?_⟩
  · rw [lift_comp_fst_snd, hu]
  · rw [h_snd, lift_comp_fst_snd, hu']

variable {k : Type} [Field k]
  {A₀ : Over (Spec ⟨k⟩)} [IsAbelianScheme A₀] [IsIntegral A₀.left] {S : Scheme}
  {A A₁ A' B B' : Over S} [AddObj A'] [AddObj B] [AddObj B']
  {p : A'.left ⟶ A₀.left} {q : S ⟶ Spec (CommRingCat.of k)}

section PullbackFrame

variable (hp : IsPullback p A'.hom A₀.hom q) {f : A ⟶ A₁} {ι : Type}
  {L : LineBundle (A₁ ⊗ A').left ι} {u : ι → PointFn (A ⊗ A').left}
  (hu : (L.pull (f ▷ A').left).IsFrame u)
include hp hu

/-- Let A' be the base change of an integral abelian variety over a field (`hp`), and let `u` be a
frame of the pull-back of `L` along `f × 1`. For points `x`, `y` of `A` with `f x = f y`, the
values of `u` at `(x, a)` and `(y, a)` differ by a factor that does not depend on `a`. -/
lemma New.Variety.exists_apply_lift_eq_mul_of_isFrame {R : CommRingCat} {s : Spec R ⟶ S}
    {x y : Over.mk s ⟶ A} (hxy : x ≫ f = y ≫ f) :
    ∃ r : R, ∀ (j : ι) (a : Over.mk s ⟶ A'), LandsIn (lift (y ≫ f) a).left (L.opens j) →
      u j R (lift x a).left = r * u j R (lift y a).left := by
  -- The frames pulled back along `x × 1` and `y × 1` differ by a global function `r` on the base
  -- change of `A'` along `s`, and such a function is constant along `A'`.
  have frame (w : Over.mk s ⟶ A) (hw : w ≫ f = y ≫ f) :
      (L.pull ((y ≫ f) ▷ A').left).IsFrame fun j : ι ↦ (u j).pull (w ▷ A').left := by
    rw [← hw, comp_whiskerRight]
    exact hu.pull (w ▷ A').left
  obtain ⟨h_section_x, -⟩ := frame x hxy
  obtain ⟨r, hr⟩ := (frame y rfl).exists_eq_mul h_section_x
  have const : HasConstFunctions (X := (Over.mk s ⊗ A').left) (Limits.pullback.fst s A'.hom) :=
    hasConstFunctions_of_isPullback (Over.w (AddMonObj.zero (X := A₀)))
      (.paste_horiz (.flip (.of_hasPullback ..)) hp)
  have h_over (a : Over.mk s ⟶ A') :
      (lift (𝟙 (Over.mk s)) a).left ≫ (fst (Over.mk s) A').left = 𝟙 (Over.mk s).left := by
    rw [← comp_left, lift_fst, id_left]
  refine ⟨PointFn.ofSection r R (lift (𝟙 (Over.mk s)) 0).left, fun j a ha ↦ ?_⟩
  have h_point {X : Over S} (w : Over.mk s ⟶ X) :
      (lift (𝟙 (Over.mk s)) a).left ≫ (w ▷ A').left = (lift w a).left := by
    rw [lift_left_comp_whiskerRight_left, Category.id_comp]
  have h_value : u j R ((lift (𝟙 (Over.mk s)) a).left ≫ (x ▷ A').left) =
      PointFn.ofSection r R (lift (𝟙 (Over.mk s)) a).left *
        u j R ((lift (𝟙 (Over.mk s)) a).left ≫ (y ▷ A').left) := by
    rw [← h_point (y ≫ f)] at ha
    exact hr j R (lift (𝟙 (Over.mk s)) a).left ha
  rw [h_point x, h_point y] at h_value
  rw [h_value, const r R _ _ ((h_over a).trans (h_over 0).symm)]

/-- Let `A'` be the base change along `q` of an integral abelian variety `A₀` over a field `k`
(`hp`), and let `u` be a frame of the pullback of a line bundle `L` on `A₁ ⊗ A'` along `f ▷ A'`.
For two `Spec R`-points `t` and `t'` of `A ⊗ A'` with the same image under `f ▷ A'`, if this
image lands in `L.opens i` and its image under `A₁ ◁ 0` lands in `L.opens j`, then
`u i R t * Ring.inverse (u j R (t ≫ (A ◁ 0).left))` equals
`u i R t' * Ring.inverse (u j R (t' ≫ (A ◁ 0).left))`. -/
private lemma New.Variety.mul_inverse_zero_section_eq_of_isFrame {i j : ι}
    {R : CommRingCat} {t t' : Spec R ⟶ (A ⊗ A').left}
    (same_image : t ≫ (f ▷ A').left = t' ≫ (f ▷ A').left)
    (h₁ : LandsIn (t ≫ (f ▷ A').left) (L.opens i))
    (h₂ : LandsIn ((t ≫ (f ▷ A').left) ≫ (A₁ ◁ (0 : A' ⟶ A')).left) (L.opens j)) :
    u i R t * Ring.inverse (u j R (t ≫ (A ◁ (0 : A' ⟶ A')).left)) =
      u i R t' * Ring.inverse (u j R (t' ≫ (A ◁ (0 : A' ⟶ A')).left)) := by
  -- Write `t = (x, z)` and `t' = (y, z)` as points over `s` with `x ≫ f = y ≫ f`.
  obtain ⟨s, x, y, z, hxy, rfl, rfl⟩ := exists_eq_lift_of_comp_whiskerRight_eq f same_image
  obtain ⟨r, ratio⟩ := exists_apply_lift_eq_mul_of_isFrame hp hu hxy
  have h_zero {X : Over S} (w : Over.mk s ⟶ X) :
      (lift w z).left ≫ (X ◁ (0 : A' ⟶ A')).left = (lift w 0).left := by
    rw [← comp_left, lift_whiskerLeft, comp_zero]
  have h_image : (lift x z).left ≫ (f ▷ A').left = (lift (y ≫ f) z).left := by
    rw [lift_left_comp_whiskerRight_left, hxy]
  obtain ⟨-, u_unit⟩ := hu
  have h_unit : IsUnit (u i R (lift x z).left) := u_unit i R (lift x z).left h₁
  rw [h_image] at h₁
  rw [h_image, h_zero] at h₂
  -- The factor `r` is a unit, so it cancels between `a = z` and `a = 0`.
  have hr_unit : IsUnit r := by
    rw [ratio i z h₁] at h_unit
    exact isUnit_of_mul_isUnit_left h_unit
  rw [h_zero, h_zero, ratio i z h₁, ratio j 0 h₂, Ring.mul_inverse_rev]
  linear_combination (u i R (lift y z).left * Ring.inverse (u j R (lift y 0).left)) *
    Ring.mul_inverse_cancel r hr_unit

end PullbackFrame

/-- Pulling a frame `u` of `L.pull (f ▷ A').left` back along `A ◁ g` gives a frame of
`(L.pull (A₁ ◁ g).left).pull (f ▷ A').left`, by the interchange law `whisker_exchange`. -/
private lemma isFrame_pull_whiskerLeft {S : Scheme} {A A₁ A' : Over S} {f : A ⟶ A₁} {g : A' ⟶ A'}
    {ι : Type} {L : LineBundle (A₁ ⊗ A').left ι} {u : ι → PointFn (A ⊗ A').left}
    (hu : (L.pull (f ▷ A').left).IsFrame u) :
    ((L.pull (A₁ ◁ g).left).pull (f ▷ A').left).IsFrame fun j : ι ↦ (u j).pull (A ◁ g).left := by
  rw [← LineBundle.pull_comp, ← comp_left, ← whisker_exchange f g, comp_left,
    LineBundle.pull_comp]
  exact hu.pull _

/-- Let A' be the base change along q : S → Spec k of an integral abelian variety A₀ over a field k
(`hp`), and let f : A → A₁ be flat, surjective and quasi-compact over S. A class in Pic(A₁ × A')
that is trivial on A × A' equals its pull-back along (x, a) ↦ (x, 0). -/
lemma New.Variety.eq_pull_zero_section (hp : IsPullback p A'.hom A₀.hom q) (f : A ⟶ A₁)
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left]
    (c : Pic (A₁ ⊗ A').left) (hc : Pic.pull (f ▷ A').left c = 0) :
    c = Pic.pull (A₁ ◁ 0).left c := by
  -- Let `L` represent `c`, and `u` be a frame of the pullback of `L` to `A ⊗ A'`; divide it by its
  -- value along the zero section. The quotient descends to `A₁ ⊗ A'`, because two lifts of a point
  -- change `u` by a global function on a base change of `A'`, which is constant along `A'` and
  -- cancels.
  obtain ⟨ι, L⟩ := c
  obtain ⟨u, hu⟩ : ∃ u : ι → PointFn (A ⊗ A').left, (L.pull (f ▷ A').left).IsFrame u :=
    exists_isFrame_of_picClass_eq_zero hc
  have zero_frame : ((L.pull (A₁ ◁ (0 : A' ⟶ A')).left).pull (f ▷ A').left).IsFrame
      fun j : ι ↦ (u j).pull (A ◁ (0 : A' ⟶ A')).left :=
    isFrame_pull_whiskerLeft hu
  -- `u (x, z) / u (x, 0)` is a frame of the pullback of `L ⊗ ((A₁ ◁ 0)^* L)⁻¹`
  have normalised := hu.mul zero_frame.inv
  have h_flat : Flat (f ▷ A').left := MorphismProperty.overPullbackMap A'.hom f inferInstance
  have h_surj : Surjective (f ▷ A').left := MorphismProperty.overPullbackMap A'.hom f inferInstance
  have h_qc : QuasiCompact (f ▷ A').left := MorphismProperty.overPullbackMap A'.hom f inferInstance
  -- by fpqc descent it suffices that its values at `t`, `t'` agree when their images agree
  refine picClass_eq_iff.mpr (exists_isFrame_of_fpqc _ normalised fun i R t t' same_image hi ↦ ?_)
  obtain ⟨h₁, h₂⟩ : LandsIn (t ≫ (f ▷ A').left) (L.opens i.1) ∧
      LandsIn ((t ≫ (f ▷ A').left) ≫ (A₁ ◁ (0 : A' ⟶ A')).left) (L.opens i.2) :=
    landsIn_inf.1 hi
  exact mul_inverse_zero_section_eq_of_isFrame hp hu same_image h₁ h₂

/-- Let A' be the base change of an integral abelian variety over a field (`hp`), let f : A → A₁ be
flat, surjective and quasi-compact, let a, a' be morphisms from A₁, and let b, b' be homomorphisms
on A'. If ⟨a(x), b(y)⟩_c = ⟨a'(x), b'(y)⟩_c' for all points x of A₁
factoring through f and y of A', it holds for all x. -/
lemma New.Variety.pairing_eq_of_fpqc_cover (hp : IsPullback p A'.hom A₀.hom q) (f : A ⟶ A₁)
    [Flat f.left] [Surjective f.left] [QuasiCompact f.left] {c : Pic B.left} {c' : Pic B'.left}
    (a : A₁ ⟶ B) (b : A' ⟶ B) [IsAdditive b] (a' : A₁ ⟶ B') (b' : A' ⟶ B') [IsAdditive b']
    (h_cover : ∀ ⦃T : Over S⦄ (x : T ⟶ A) (y : T ⟶ A'),
      Pic.pairing c (x ≫ f ≫ a) (y ≫ b) = Pic.pairing c' (x ≫ f ≫ a') (y ≫ b'))
    ⦃T : Over S⦄ (x : T ⟶ A₁) (y : T ⟶ A') :
    c.pairing (x ≫ a) (y ≫ b) = c'.pairing (x ≫ a') (y ≫ b') := by
  -- the difference `d` of the two pairings at the universal point is trivial on `A ⊗ A'`
  let d : Pic (A₁ ⊗ A').left :=
    c.pairing (fst A₁ A' ≫ a) (snd A₁ A' ≫ b) - c'.pairing (fst A₁ A' ≫ a') (snd A₁ A' ≫ b')
  have trivial_on_cover : Pic.pull (f ▷ A').left d = 0 := by
    simp_all [d, Pic.pairing, Pic.atPoint, ← Pic.pull_comp, ← comp_left, -lift_left, comp_add]
  -- so its value at `(x, y)` is its value at `(x, 0)`, where both pairings vanish
  have h_zero_section : d = Pic.pull (A₁ ◁ 0).left d := eq_pull_zero_section hp f d trivial_on_cover
  simpa [d, Pic.pairing, Pic.atPoint, ← Pic.pull_comp, ← comp_left, sub_eq_zero, -lift_left,
    comp_add] using congrArg (Pic.pull (lift x y).left) h_zero_section

end PairingDescent
