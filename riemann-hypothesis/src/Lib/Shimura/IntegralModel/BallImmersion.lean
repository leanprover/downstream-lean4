module

import Mathlib.Algebra.Order.Star.Rat
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TauCeti.NumberTheory.NumberField.Countable
public import Lib.Shimura.IntegralModel.UniversalFamily
import Lib.Adelic.Adeles.StrongApproximation
import Lib.General.Algebra.ComplexEmbeddings
import Lib.General.Geometry.SerreTheorem
import Lib.Shimura.TraceFormula.DefiniteTrace
import Lib.Shimura.Uniformisation.ModelExists

/-!
# Balls immerse; holomorphy, arcs and complex points of the covers

This file gives a local and global description of the covers
`New.Variety.UniversalFamily.GraphClosure`. These are reduced closures `C.scheme` of the complex
points `C.point a`. Here `a = (x, ℓ, P)` (`New.Variety.ModuliPoint`) is an adelic frame, a
reflection (1 on a line, −1 on a complement) and marked vectors.

* `New.Variety.AnalyticFamily.isHolomorphicImmersionAt_of_holomorphicAt`: let the objects `x b'`
  have models of the tori of an analytic family. Let `b` be in its domain. Suppose the uniformised
  points are holomorphic at `(b, z)` for every `z`. Then `x` is a holomorphic immersion at `b`.
* `New.Variety.ModuliPoint.exists_finite_analyticFamily_isLevelIso`: at each nonzero level, finitely
  many analytic families reach every point up to isomorphism.
* `New.Variety.UniversalFamily.isHolomorphicImmersionAt_datumPoint`,
  `New.Variety.UniversalFamily.GraphClosure.holomorphicAt_point`: the points of an analytic family
  depend holomorphically, and immersively, on the parameter.
* `New.Variety.UniversalFamily.GraphClosure.exists_arc`,
  `New.Variety.UniversalFamily.GraphClosure.exists_arc_centre_eq`: every point of `C.scheme`, and
  every complex point, is the centre of an arc of objects.
* `New.Variety.UniversalFamily.GraphClosure.point_surjective`: suppose some map `c` sends each
  `C.point a` to `U.datumPoint 1 a`. Then every complex point of `C.scheme` is some `C.point a`.

`New.HolomorphicAt φ w` says that regular functions pull back along `φ` to functions analytic at
`w`.

Notions from other files:
* `New.Variety.AnalyticFamily`: tori with a fixed frame over a domain `f.domain` in ℂⁿ⁻¹, with
  period maps `Q_b` analytic in `b`; the derivative of `Q` along `v` is ℂ-linear for the complex
  structure given by `Q_b` only if `v = 0` (`eq_zero_of_linear`).
* `New.Variety.ModuliPoint.act`: `a.act g α = (x g, ℓ, α i • P i)` for `a = (x, ℓ, P)`.
* `New.Variety.UniversalFamily.datumPoint`: for `a = (x, ℓ, P)`, a chosen complex point over `R` of
  the fibre power of the family: an object modelled on `(x, ℓ)`, with its non-zero `𝔪`-torsion
  points and the points `P`.

## Relation to the literature

Known; see `Lib.Shimura.IntegralModel.TowerExistence` and `Lib.Shimura.ThetaModuli.UniversalFamily`
for sources.
-/

@[expose] public section

open Filter in
/-- Let `g` be a function between complex normed spaces whose derivative has the derivative `D₂` at
`w₀`. Suppose that, for arbitrarily large `k`, the derivative of `g` at `w₀ + k⁻¹ • a` vanishes
in the direction `u + k⁻¹ • c`. Then the derivative of `g` at `w₀` sends `c` to `-D₂ a u`. -/
lemma fderiv_apply_eq_neg_of_frequently_eq_zero {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {g : F → G} {D₂ : F →L[ℂ] F →L[ℂ] G} {w₀ a u c : F}
    (hD₂ : HasFDerivAt (fderiv ℂ g) D₂ w₀)
    (h_zero : ∃ᶠ k : ℕ in atTop, fderiv ℂ g (w₀ + (k : ℂ)⁻¹ • a) (u + (k : ℂ)⁻¹ • c) = 0) :
    fderiv ℂ g w₀ c = -D₂ a u := by
  -- `δ t` is the derivative of `g` at `w₀ + t • a` in the direction `u + t • c`. It vanishes at
  -- `t = k⁻¹` for arbitrarily large `k`, so its derivative at `0` is zero.
  let δ (t : ℂ) : G := fderiv ℂ g (w₀ + t • a) (u + t • c)
  have hδ : HasDerivAt δ (D₂ a u + fderiv ℂ g w₀ c) 0 :=
    ((hD₂.hasLineDerivAt a).clm_apply ((hasFDerivAt_id u).hasLineDerivAt c)).congr_deriv (by simp)
  -- Otherwise `δ` has no zero in a punctured neighbourhood of `0`.
  by_contra
  have h_ne_seq : ∀ᶠ k : ℕ in atTop, δ (↑k)⁻¹ ≠ 0 :=
    tendsto_natCast_atTop_cobounded
      (tendsto_inv₀_cobounded' (hδ.eventually_ne (by rwa [Ne, add_eq_zero_iff_eq_neg'])))
  exact h_zero h_ne_seq

open Filter Submodule in
/-- Let the derivative of `g : F₁ × F₂ → ℂ` be complex differentiable at `(b, 0)` on a product
of complex normed spaces. Let `L ⊆ F₂` span `F₂` over `ℝ`, and let `T' : F₂ →ₗ[ℝ] F₂` be an
`ℝ`-linear map. Suppose that for some `v : F₁` and every `l ∈ L`, the derivative of `g` at
`(b, k⁻¹ • l)` in the direction `(v, k⁻¹ • T' l)` vanishes for all large `k : ℕ`. Then for every
`y : F₂`, the derivative of `g` at `(b, 0)` vanishes on
`(0, T' (Complex.I • y) - Complex.I • T' y)`. -/
private lemma fderiv_sub_I_smul_eq_zero_of_eventually_eq_zero {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    {g : F₁ × F₂ → ℂ} {b : F₁} (v : F₁)
    (h_second : DifferentiableAt ℂ (fderiv ℂ g) (b, 0))
    {L : Set F₂} (hL : span ℝ L = ⊤) (T' : F₂ →ₗ[ℝ] F₂)
    (h_zero : ∀ l ∈ L, ∀ᶠ k : ℕ in atTop,
      fderiv ℂ g (b, (k : ℂ)⁻¹ • l) (v, (k : ℂ)⁻¹ • T' l) = 0)
    (y : F₂) :
    fderiv ℂ g (b, 0) (0, T' (Complex.I • y) - Complex.I • T' y) = 0 := by
  -- `D₂` is the second derivative of `g` at `(b, 0)`.
  obtain ⟨D₂, hD₂⟩ := h_second
  set i : F₂ →L[ℂ] F₁ × F₂ := .inr ℂ F₁ F₂
  -- The derivative of `g` along `(0, T' y)` is given by the second derivative `D₂`, linearly in
  -- `y`.
  have h_fderiv_T'_eq (y : F₂) :
      fderiv ℂ g (b, 0) (i (T' y)) = -D₂ (i y) (v, 0) := by
    -- Both sides are real-linear in `y`, and `L` spans.
    have h_span : y ∈ span ℝ L := hL.symm ▸ mem_top
    induction h_span using span_induction with
    | mem l hl =>
      refine fderiv_apply_eq_neg_of_frequently_eq_zero hD₂ ?_
      simpa [i] using (h_zero l hl).frequently
    | zero => simp
    | add y y' _ _ hy hy' =>
      simp only [map_add, add_apply, neg_add, hy, hy']
    | smul a y _ hy =>
      simp [hy]
  -- The right side of `h_fderiv_T'_eq` is `ℂ`-linear in `y`.
  change fderiv ℂ g (b, 0) (i (T' (Complex.I • y) - Complex.I • T' y)) = 0
  simp [h_fderiv_T'_eq]

namespace New.Variety

open CategoryTheory Over OverMorphism AlgebraicGeometry NumberField IsLocalRing ThetaObject
  TorusModel Filter Cardinal IsGroupBaseChange LocallyOfFiniteType Set Submodule
  ModuliPoint

variable {E : Type} [Field E] [CMBase E] {D : PEL E}
  {R : Subalgebra (𝓞 E) E} {ν : ℕ} [NeZero ν] {U : UniversalFamily D R} {J : Type} [Finite J]
  {γ : J → nonZeroDivisors (𝓞 E) × GUPlus E D.Index}

omit [NeZero ν] in
/-- Let `a`, `a'` be points and `g` an element of `GUPlus E D.Index`. Suppose `z` carries the
reflection of `a` to that of `a'` and the marked points of `a` to those of `a'`, and
`g⁻¹ = a'.frame⁻¹ * z * a.frame`. Then `z` is an isomorphism from `a.act g` to `a'` at every level
`K`: it matches reflections and marked points, and `a'.frame⁻¹ * z * (a.act g).frame ∈ K`. -/
lemma ModuliPoint.isLevelIso_act_of_inv_eq {a a' : ModuliPoint E D.Index ν} {g : GUPlus E D.Index}
    {z : GL D.Index E} (K : Subgroup (GL D.Index (𝔸f E)))
    (h_x : g.val⁻¹ = a'.frame⁻¹ * toFinGL z * a.frame)
      (h_refl : ratConj z a.reflection = a'.reflection)
    (h_P : ∀ j : Fin ν, a'.markedPoint j = realVecAction z (a.markedPoint j)) :
      (a.act g).IsLevelIso K z a' := by
  refine ⟨?_, by simpa [act] using h_refl, fun j ↦ by simp [act, h_P]⟩
  -- The level part `a'.frame⁻¹ * z * (a.frame * g)` is `g⁻¹ * g = 1`.
  change a'.frame⁻¹ * toFinGL z * (a.frame * g.val) ∈ K
  simp [← mul_assoc, ← h_x]

/-- Parallel transport of a vector `y` in the fibre at `b` along the period maps of an analytic
family `f`: `f.transportVector b y b' = Q_{b'} Q_b⁻¹ y`. -/
private noncomputable def AnalyticFamily.transportVector (f : AnalyticFamily D)
    (b : BallBase D.Index) (y : BallFibre E D.Index) : BallBase D.Index → BallFibre E D.Index :=
  fun b' ↦ (f.torus b').realEquiv ((f.torus b).realEquiv.symm y)

/-- Along an analytic family of theta tori, if the base map `x` is constant to first order at `b`
in the direction `v`, then for every lattice vector `l` and every `k ≠ 0`, the `k`-torsion section
`b' ↦ ψ (b', k⁻¹ • Q_{b'} Q_b⁻¹ l)` is constant to first order at `(b, k⁻¹ • l)` in the direction
`(v, k⁻¹ • D_b(Q_· Q_b⁻¹ l)(v))`: the period maps carry the lattices onto each other so its `k`-th
multiple is the zero section over `x b'`, and multiplication by `k` on an abelian scheme is an
immersion. -/
private lemma AnalyticFamily.isFirstOrderConst_torsionSection {f : AnalyticFamily D} {Z : Scheme}
    {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))}
    {X : ThetaFamily D Z τ} {x : BallBase D.Index → ThetaObject X (Spec (CommRingCat.of ℂ))}
    (m : ∀ b : BallBase D.Index, (x b).TorusModel (f.torus b).toPeriodMap) {b v : BallBase D.Index}
    (hb : b ∈ f.domain)
    (h_hol : ∀ z : BallFibre E D.Index, HolomorphicAt
      (fun q : BallBase D.Index × BallFibre E D.Index ↦
        atGeneric (m q.1).uniformisation.expMap q.2 ≫ (x q.1).toFamily.left) (b, z))
    (hv : IsFirstOrderConst x b v) {l : BallFibre E D.Index}
    (hl : l ∈ (m b).uniformisation.lattice) {k : ℕ} (hk : k ≠ 0) :
    IsFirstOrderConst
      (fun q : BallBase D.Index × BallFibre E D.Index ↦
        atGeneric (m q.1).uniformisation.expMap q.2 ≫ (x q.1).toFamily.left)
      (b, (k : ℂ)⁻¹ • l)
      (v, (k : ℂ)⁻¹ • fderiv ℂ (f.transportVector b l) b v) := by
  let ψ (q : BallBase D.Index × BallFibre E D.Index) :=
    atGeneric (m q.1).uniformisation.expMap q.2 ≫ (x q.1).toFamily.left
  have h_base : f.transportVector b l b = l := (f.torus b).realEquiv.apply_symm_apply l
  have h_an : AnalyticAt ℂ (f.transportVector b l) b :=
    f.analyticAt b hb ((f.torus b).realEquiv.symm l)
  have h_curve : HasFDerivAt
      (fun b' : BallBase D.Index ↦ (b', (k : ℂ)⁻¹ • f.transportVector b l b'))
      ((ContinuousLinearMap.id ℂ (BallBase D.Index)).prod
        ((k : ℂ)⁻¹ • fderiv ℂ (f.transportVector b l) b)) b :=
    (hasFDerivAt_id b).prodMk (h_an.differentiableAt.hasFDerivAt.const_smul (k : ℂ)⁻¹)
  have h_lattice (b' : BallBase D.Index) :
      f.transportVector b l b' ∈ (m b').uniformisation.lattice := by
    simp_all [transportVector, TorusModel.lattice_eq, mem_classLattice,
      (f.torus _).realEquiv.eq_symm_apply]
  have h_mul_eq (b' : BallBase D.Index) :
      ψ (b', (k : ℂ)⁻¹ • f.transportVector b l b') ≫ (k • 𝟙 X.total).left =
        x b' ≫ (X.levelPoints 0).left := by
    simp_all [← (x _).isGroupBaseChange.nsmul_id_comp, ← comp_left_assoc, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℂ, ψ, ← (x _).isGroupBaseChange.pullSection_comp, comp_nsmul]
  have h_still : IsFirstOrderConst
      (fun b' ↦ ψ (b', (k : ℂ)⁻¹ • f.transportVector b l b') ≫ (k • 𝟙 X.total).left) b v := by
    simpa only [h_mul_eq, Category.assoc] using hv.comp_hom (X.levelPoints 0).left
  nth_rw 1 [← h_base]
  exact (h_hol _).isFirstOrderConst_of_nsmul X.relative_dim hk
    ((isJet_comp_iff h_curve ((h_hol _).comp_hom _)).mp h_still)

/-- Balls immerse. Let `f` be an analytic family of theta tori over `f.domain`, and `X` a theta
family (an abelian scheme with `𝓞 E`-action and theta coordinates) over `Z`. Let each `x b'` be a
complex point of `Z` with a model `m b'`, a uniformisation of the fibre of `X` at `x b'` by the
torus `f.torus b'`. Let `ψ (b', z)` be the image of `z` under this uniformisation, a complex point
of `X`. If `b ∈ f.domain` and `ψ` is holomorphic at every `(b, z)`, then `x` is a holomorphic
immersion at `b` as a family of complex points of `Z`: it is holomorphic there, and constant to
first order only in the direction `0`. -/
lemma AnalyticFamily.isHolomorphicImmersionAt_of_holomorphicAt {f : AnalyticFamily D} {Z : Scheme}
    {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))}
    {X : ThetaFamily D Z τ} {x : BallBase D.Index → ThetaObject X (Spec (CommRingCat.of ℂ))}
    (m : ∀ b : BallBase D.Index, (x b).TorusModel (f.torus b).toPeriodMap) {b : BallBase D.Index}
    (hb : b ∈ f.domain) :
    let ψ (q : BallBase D.Index × BallFibre E D.Index) :=
      atGeneric (m q.1).uniformisation.expMap q.2 ≫ (x q.1).toFamily.left
    (∀ z : BallFibre E D.Index, HolomorphicAt ψ (b, z)) → IsHolomorphicImmersionAt x b := by
  intro ψ h_hol
  refine ⟨?_, fun v hv ↦ ?_⟩
  · -- The point `x b'` of the base is the image of `ψ (b', 0)`.
    simpa [ψ] using ((h_hol 0).comp (g := fun b' ↦ (b', 0)) (by fun_prop)).comp_hom X.total.hom
  -- Let the base point be still in the direction `v`. Follow `y` along the family as
  -- `f.transportVector b y b' = Q_b' Q_b⁻¹ y`, with derivative `T' y` along `v`. By
  -- `f.eq_zero_of_linear` it is enough that `T'` commutes with `I`.
  have h_an (w : RealVectors E D.Index) : AnalyticAt ℂ (fun b' ↦ (f.torus b').realEquiv w) b :=
    f.analyticAt b hb w
  -- `T'` is additive and real-linear, because the periods are.
  let T' : BallFibre E D.Index →ₗ[ℝ] BallFibre E D.Index :=
    { toFun y := fderiv ℂ (f.transportVector b y) b v
      map_add' y y' := by
        unfold AnalyticFamily.transportVector
        simp (disch := fun_prop) [fderiv_fun_add]
      map_smul' a y := by
        unfold AnalyticFamily.transportVector
        simp (disch := fun_prop) [fderiv_fun_const_smul] }
  -- On the fibre over `b`, `ψ` is a uniformisation, hence an immersion; so it is enough to test
  -- `T' (I • y) - I • T' y` on functions `r` regular near `ψ (b, 0)`.
  obtain ⟨-, h_fibre_still⟩ :=
    (m b).uniformisation.isHolomorphicImmersionAt_of_isPullback (x b).isGroupBaseChange.isPullback 0
  refine f.eq_zero_of_linear b hb v fun y ↦ sub_eq_zero.mp (h_fibre_still _ ?_)
  refine (isJet_comp_iff (hasFDerivAt_prodMk_right b 0) (h_hol 0)).mpr
    (isFirstOrderConst_iff.mpr fun U r hU ↦ ?_)
  -- `r ∘ ψ` is analytic at `(b, 0)`.
  obtain ⟨h_near, h_analytic⟩ : (∀ᶠ w in nhds (b, 0), LandsIn (ψ w) U) ∧
      AnalyticAt ℂ (fun w ↦ PointFn.ofSection r (CommRingCat.of ℂ) (ψ w)) (b, 0) :=
    h_hol 0 (PointFn.isRegularOn_ofSection r) hU
  refine fderiv_sub_I_smul_eq_zero_of_eventually_eq_zero v h_analytic.fderiv.differentiableAt
    (L := (m b).uniformisation.lattice) (by simp [IsZLattice.span_top]) T' (fun l hl ↦ ?_) y
  -- The `k`-torsion section through `l` is still (`isFirstOrderConst_torsionSection`), so the
  -- derivative of `r ∘ ψ` at `(b, k⁻¹ • l)` in the direction `(v, k⁻¹ • T' l)` vanishes for all
  -- large `k`.
  have h_curve_lim : Tendsto (fun k : ℕ ↦ (b, (k : ℂ)⁻¹ • l)) atTop (nhds (b, 0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_inv_atTop_nhds_zero_nat.zero_smul_const _)
  filter_upwards [eventually_ne_atTop 0, h_curve_lim.eventually h_near] with k hk h_in
  exact isFirstOrderConst_iff.mp (f.isFirstOrderConst_torsionSection m hb h_hol hv hl hk) U r h_in

/-- For `𝔪 ≠ 0` there are finitely many analytic families `f k`, `k : κ`, with this property: every
point `a : ModuliPoint E D.Index ν` is isomorphic at level `levelGU D.Index 𝔪`, by some
`z : GL D.Index E`, to a point `(f k).ballPoint 0 p` (the member of `f k` at `p.1`, with marked
points `p.2`) with `p.1` in the domain of `f k`. -/
lemma ModuliPoint.exists_finite_analyticFamily_isLevelIso (D : PEL E) (ν : ℕ) {𝔪 : 𝓞 E}
    (h𝔪 : 𝔪 ≠ 0) :
    ∃ (κ : Type) (f : κ → AnalyticFamily D),
      Finite κ ∧
      ∀ a : ModuliPoint E D.Index ν, ∃ k : κ, ∃ p ∈ (f k).domain.1 ×ˢ .univ, ∃ z : GL D.Index E,
        a.IsLevelIso (levelGU D.Index 𝔪) z ((f k).ballPoint 0 p) := by
  -- Index by the double cosets of the frames `a.frame`, and take the ball at a chosen point of
  -- each.
  let φ (a : ModuliPoint E D.Index ν) :
      DoubleCoset.Quotient
        ((toFinGL : GL D.Index E →* GL D.Index (𝔸f E)).range : Set (GL D.Index (𝔸f E)))
        (levelGU D.Index 𝔪 : Set (GL D.Index (𝔸f E))) :=
    DoubleCoset.mk toFinGL.range (levelGU D.Index 𝔪) a.frame
  -- For each coset `c`, a family through its chosen point meets every point with that frame.
  choose f hf using fun c : range φ ↦ exists_isBallFamily (rangeSplitting φ c)
  -- Signed frames meet finitely many double cosets.
  have h_finite : (range φ).Finite := by
    exact (finite_isSignedFrame_classes (isOpen_congruenceGL_span h𝔪)).subset <|
      range_subset_iff.mpr fun a ↦ ⟨a.frame, ⟨a.reflection, a.isSignedFrame⟩, rfl⟩
  refine ⟨range φ, f, h_finite, fun a ↦ ?_⟩
  -- The chosen point of the coset of `a` has the frame `toFinGL z * a.frame * k`; move `a` there.
  let c : range φ := ⟨φ a, a, rfl⟩
  obtain ⟨-, ⟨z, rfl⟩, k, hk, hz⟩ := (DoubleCoset.eq ..).mp (apply_rangeSplitting φ c).symm
  obtain ⟨hk_GU, -⟩ := Subgroup.mem_inf.mp hk
  let a' : ModuliPoint E D.Index ν :=
    { frame := toFinGL z * a.frame * k
      reflection := ratConj z a.reflection
      markedPoint := realVecAction z ∘ a.markedPoint
      isSignedFrame := a.isSignedFrame.mul z hk_GU
      isReflection := a.isReflection.conj _ }
  obtain ⟨p, hp, h_pt⟩ := (hf c).exists_ballPoint_eq a' hz.symm
  refine ⟨c, p, hp, z, ?_⟩
  -- `z` carries `a` to `a'`, with level part `k⁻¹`.
  rw [h_pt]
  simpa [a', isLevelIso_iff, mul_assoc]

/-- Let `f` be an analytic family and `P` marked vectors. The map sending a parameter `q` to the
point `U.datumPoint 𝔪 (f.ballPoint P q)` of the fibre power of the universal family `U` is
holomorphic at every `p` whose base coordinate `p.1` lies in the domain of `f`. -/
private lemma UniversalFamily.holomorphicAt_datumPoint {f : AnalyticFamily D}
    {P : Fin ν → RealVectors E D.Index} {𝔪 : nonZeroDivisors (𝓞 E)}
    (p : BallBase D.Index × (Fin ν → BallFibre E D.Index)) (hp : p.1 ∈ f.domain) :
    HolomorphicAt (fun q ↦ (U.datumPoint 𝔪 (f.ballPoint P q)).left) p := by
  have h_an (w : RealVectors E D.Index) : ContDiffAt ℂ ⊤ (fun q ↦ (f.torus q.1).realEquiv w) p :=
    (f.analyticAt _ hp w).contDiffAt.fst''
  -- The uniformisation of the family at an analytic fibre coordinate `k` is holomorphic.
  have h_unif (k : BallBase D.Index × (Fin ν → BallFibre E D.Index) → BallFibre E D.Index)
      (hk : ContDiffAt ℂ ⊤ k p) :
      HolomorphicAt (fun q ↦ atGeneric (U.model (f, q.1)).uniformisation.expMap (k q) ≫
        (ThetaObject.toFamily (U.obj (f, q.1)).left).left) p :=
    (U.holomorphic f _ hp _).comp (v₀ := p) (g := fun q ↦ (q.1, k q))
      (ContDiffAt.analyticAt (by fun_prop))
  -- Describe the points by the models of the family `f`; holomorphy is tested on the projections
  -- to the factors of the fibre power.
  simp_rw [← IsPointOf.eq_datumPoint (a := f.ballPoint P _) ⟨U.model (f, _), rfl⟩]
  refine HasGermAt.of_jointly_mono (fun l ↦ (Over.map U.base.hom).map (Limits.Pi.π _ l))
    (fun h_eq ↦ ext (fibrePower_ext_iff.mpr ⟨?_, fun l ↦ congrArg (·.left) (h_eq l)⟩)) ?_
    -- over the base point: `simp` leaves `Spec.map _ = ?b`, and `rfl` fixes the implicit `b`
    (by simp; rfl)
  · -- The projections separate points: there is at least one factor, and it sees the base.
    simpa using congrArg (·.left ≫ U.family.total.hom) (h_eq Classical.ofNonempty)
  · -- The torsion points and the marked points have analytic fibre coordinates.
    rintro (l | i)
    · -- `using!`: a torsion point is the exponential of its period only after unfolding.
      simpa using! h_unif
        (fun q ↦ (f.torus q.1).realEquiv (toRealVectors (ThetaTori.ratLift f.frame l.val.val)))
          (h_an _)
    · simpa [π] using h_unif (fun q ↦ q.2 i + (f.torus q.1).realEquiv (P i)) (by fun_prop)

/-- Let `f` be an analytic family and `P` marked vectors. The map sending a parameter `p` to the
point `U.datumPoint 𝔪 (f.ballPoint P p)` of the fibre power of the universal family `U` (the member
of `f` at `p`, with its non-zero `𝔪`-torsion points and the points `P` translated by `p.2`) is a
holomorphic immersion at every `p` whose base coordinate `p.1` lies in the domain of `f`. -/
lemma UniversalFamily.isHolomorphicImmersionAt_datumPoint {f : AnalyticFamily D}
    {P : Fin ν → RealVectors E D.Index} {𝔪 : nonZeroDivisors (𝓞 E)}
    (p : BallBase D.Index × (Fin ν → BallFibre E D.Index)) (hp : p.1 ∈ f.domain) :
    IsHolomorphicImmersionAt (fun q ↦ (U.datumPoint 𝔪 (f.ballPoint P q)).left) p := by
  obtain ⟨h_base_hol, h_base_imm⟩ : IsHolomorphicImmersionAt (fun b ↦ (U.obj (f, b)).left) p.1 :=
    f.isHolomorphicImmersionAt_of_holomorphicAt (U.model ⟨f, ·⟩) hp (U.holomorphic f _ hp)
  have h_hol : HolomorphicAt (fun q ↦ (U.datumPoint 𝔪 (f.ballPoint P q)).left) p :=
    U.holomorphicAt_datumPoint p hp
  refine ⟨h_hol, fun (v, y) hv ↦ ?_⟩
  -- Project to the base to get `v = 0`, then to the `i`-th marked point to get `y i = 0`.
  have h_base_still : IsFirstOrderConst (fun b ↦ (U.obj (f, b)).left) p.1
      (ContinuousLinearMap.fst ℂ (BallBase D.Index) (Fin ν → BallFibre E D.Index) (v, y)) := by
    refine (isJet_comp_iff hasFDerivAt_fst h_base_hol).mp ?_
    simp_rw [← IsPointOf.eq_datumPoint (a := f.ballPoint P _) ⟨U.model (f, _), rfl⟩] at hv
    simpa using hv.comp_hom (U.family.fibrePower _).hom
  obtain rfl : v = 0 := h_base_imm v h_base_still
  suffices h_fibre_zero : ∀ i, y i = 0 by simpa [funext_iff] using h_fibre_zero
  intro i
  -- Along the fibre over `p.1`, the `i`-th marked point is still in the direction `y`.
  have h_fibre : IsFirstOrderConst
      (fun w ↦ (U.datumPoint 𝔪 (f.ballPoint P (p.1, w))).left ≫ U.family.proj (.inr i)) p.2 y := by
    simpa only [Category.assoc] using
      ((isJet_comp_iff (hasFDerivAt_prodMk_right p.1 p.2) h_hol).mpr hv).comp_hom
        (U.family.proj (.inr i))
  simp_rw [← IsPointOf.eq_datumPoint (a := f.ballPoint P _) ⟨U.model (f, _), rfl⟩] at h_fibre
  obtain ⟨h_fibre_hol, h_imm⟩ := (U.model
    (f, p.1)).uniformisation.isHolomorphicImmersionAt_of_isPullback
      (ThetaObject.isGroupBaseChange (X := U.family) _).isPullback
        (p.2 i + (f.torus p.1).realEquiv (P i))
  refine h_imm (y i) ((isJet_comp_iff
    ((hasFDerivAt_apply (𝕜 := ℂ) i p.2).add_const _) h_fibre_hol).mp ?_)
  simpa [π] using h_fibre

namespace UniversalFamily.GraphClosure

/-- Let `C` be the cover (the reduced closure of the points `C.point a`, whose component `j` is
`U.datumPoint (γ j).1 (a.act (γ j).2)`), `f` an analytic family and `P` marked vectors. The map
sending a parameter `p` to the complex point `C.point (f.ballPoint P p)` of `C` is holomorphic at
every `p` whose base coordinate `p.1` lies in the domain of `f`. -/
lemma holomorphicAt_point (C : U.GraphClosure γ ν) {f : AnalyticFamily D}
    (P : Fin ν → RealVectors E D.Index)
    (p : BallBase D.Index × (Fin ν → BallFibre E D.Index)) (hp : p.1 ∈ f.domain) :
    HolomorphicAt (fun q ↦ (C.point (f.ballPoint P q)).left) p := by
  -- Test on the components of the cover; each is given by a translated family, so
  -- `holomorphicAt_datumPoint` applies.
  refine .of_jointly_mono _ C.hom_ext (fun j ↦ ?_) fun q ↦ Over.w (C.point (f.ballPoint P q))
  -- The translate by `(γ j).2` of a point of `f` is the point of the translated family.
  have h_act (q : BallBase D.Index × (Fin ν → BallFibre E D.Index)) :
      (f.ballPoint P q).act (γ j).2 = (f.heckeTranslate (γ j).2).ballPoint P q := by
    simp [act, AnalyticFamily.heckeTranslate, funext_iff]
  have h_component (q : BallBase D.Index × (Fin ν → BallFibre E D.Index)) :
      (C.point (f.ballPoint P q)).left ≫ (ReducedClosure.proj C j).left =
        (U.datumPoint (γ j).1 ((f.heckeTranslate (γ j).2).ballPoint P q)).left := by
    rw [← comp_left, C.point_comp_proj, h_act]
  simpa only [h_component] using U.holomorphicAt_datumPoint (𝔪 := (γ j).1)
    (f := f.heckeTranslate (γ j).2) (P := P) p hp

/-- Let `C` be the cover (the reduced closure of the points `C.point a`) and `z` a point of
`C.scheme`. There are a valuation subring `V` of `ℂ`, an arc `α : Spec V ⟶ C.scheme`, a point `b`
and a map `ρ` from the residue field of `z` to the residue field of `V` with two properties. (a) The
closed point of `α` is `z`, through `ρ`. (b) Whenever `C.point b ≫ u` is the point
`U.datumPoint 𝔪 a`, the composite of `α` and `u` is a point of the universal family for `a` at level
`𝔪`. -/
lemma exists_arc (C : U.GraphClosure γ ν) (z : C.scheme.left) :
    ∃ (V : ValuationSubring ℂ), ∃ (α : Spec (CommRingCat.of V) ⟶ C.scheme.left),
      ∃ (b : ModuliPoint E D.Index ν), ∃ (ρ : C.scheme.left.residueField z →+* ResidueField V),
      -- (a)
      specMap ρ ≫ C.scheme.left.fromSpecResidueField z = specMap (residue V) ≫ α ∧
      -- (b)
      ∀ {𝔪 : nonZeroDivisors (𝓞 E)}
        {u : C.scheme ⟶
          (Over.map U.base.hom).obj (ThetaFamily.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν))}
        {a : ModuliPoint E D.Index ν},
        C.point b ≫ u = U.datumPoint 𝔪 a → U.family.IsPointOf 𝔪 a (α ≫ u.left) := by
  have := U.isDedekindDomain
  have := isLocallyNoetherian C.scheme.hom
  -- At the level `𝔫` that determines the points `C.point a`, finitely many families `f k` meet all
  -- of them; in each, one point `C.point ((f k).ballPoint 0 (b k))` specialises to all points of
  -- the family.
  obtain ⟨𝔫, h_level⟩ := C.exists_level_point_eq
  obtain ⟨κ, f, hκ, h_meet⟩ := exists_finite_analyticFamily_isLevelIso D ν
    (nonZeroDivisors.coe_ne_zero 𝔫)
  -- In each family some member `b k` is generic: its point specialises to those of all members.
  choose b hb_mem hb using fun k ↦ exists_generic_member C.scheme.hom
    ((f k).domain.isOpen.prod isOpen_univ)
    ((f k).isConnected.prod isConnected_univ)
    fun p hp ↦ C.holomorphicAt_point 0 p (Set.mem_prod.1 hp).1
  have h_dense : IsDenseFamily fun k ↦ (C.point ((f k).ballPoint 0 (b k))).left := by
    refine C.isSeparatingFamily.right.of_specializes fun a ↦ ?_
    obtain ⟨k, q, hq, z_iso, h_rel⟩ := h_meet a
    exact ⟨k, (h_level h_rel).symm ▸ hb k q hq⟩
  -- So an arc `α` starts at one of these points and has its centre at `z`.
  obtain ⟨k, V, α, h_start, rfl⟩ := New.exists_valuative_arc_of_isDenseFamily _ h_dense z
  -- The closed point of `V` is the image of the point of its residue field.
  have h_pt : (specMap (residue V.valuationSubring) ≫ α) (closedPoint _) = α (closedPoint _) :=
    congrArg α (PrimeSpectrum.comap_residue _ _)
  rw [← h_pt]
  refine ⟨_, α, (f k).ballPoint 0 (b k), _,
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField _ _ (specMap _ ≫ α), ?_⟩
  intro 𝔪 u a h_u
  -- The generic point of `α ≫ u` is the point of `a`.
  refine .of_generic (?_ : U.family.IsPointOf 𝔪 a
    (specMap V.valuationSubring.subtype ≫ α ≫ u.left))
  rw [reassoc_of% h_start, ← comp_left, h_u]
  exact isPointOf_datumPoint

/-- Let `C` be the cover (the reduced closure of the points `C.point a`) and `t` a complex point of
`C.scheme` over `R`. There are a valuation subring `V` of `ℂ`, an arc `α : Spec V ⟶ C.scheme`, a
point `b` and a ring map `φ` from the residue field of `V` to `ℂ` with two properties. (a) The
closed point of `α`, seen through `φ`, is `t`. (b) Whenever `C.point b ≫ u` is the point
`U.datumPoint 𝔪 a`, the composite of `α` and `u` is a point of the universal family for `a` at level
`𝔪`. -/
lemma exists_arc_centre_eq (C : U.GraphClosure γ ν)
    (t : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R ℂ))) ⟶ C.scheme) :
    ∃ (V : ValuationSubring ℂ), ∃ (α : Spec (CommRingCat.of V) ⟶ C.scheme.left),
      ∃ (b : ModuliPoint E D.Index ν), ∃ (φ : ResidueField V →+* ℂ),
      -- (a)
      specMap (φ.comp (residue V)) ≫ α = t.left ∧
      -- (b)
      ∀ {𝔪 : nonZeroDivisors (𝓞 E)} {u : C.scheme ⟶
          (Over.map U.base.hom).obj (ThetaFamily.fibrePower (NonzeroTorsion 𝔪 D.Index ⊕ Fin ν))}
        {a : ModuliPoint E D.Index ν},
        C.point b ≫ u = U.datumPoint 𝔪 a → U.family.IsPointOf 𝔪 a (α ≫ u.left) := by
  -- Take an arc `α` over a valuation ring `V` centred at the image `s` of `t`. The residue field of
  -- `s` is countable, so `t` is the centre of `α` under an embedding `φ` of the residue field of
  -- `V`, whose cardinality is at most that of `ℂ`.
  obtain ⟨s, φ₀, hφ₀, h_countable⟩ := exists_countable_residue_point C.scheme.hom t.left
  obtain ⟨V, α, b, ρ, h_centre_ρ, h_arc⟩ := C.exists_arc s
  obtain ⟨φ, rfl⟩ := exists_ringHom_complex_extend ρ.injective φ₀.injective
    (mk_quotient_le.trans (mk_set_le _) : #(ResidueField V) ≤ #ℂ)
  -- Through `φ`, the closed point of `α` is that of the residue field of `s`, which is `t`.
  refine ⟨V, α, b, φ, ?_, h_arc⟩
  calc specMap (φ.comp (residue V)) ≫ α = specMap φ ≫ specMap (residue V) ≫ α := by
        simp [specMap]
    _ = specMap φ ≫ specMap ρ ≫ C.scheme.left.fromSpecResidueField s := by rw [h_centre_ρ]
    _ = t.left := by simpa [specMap] using hφ₀

/-- Every element `g` of `GUPlus E n` is a scalar frame for some positive natural number `μ`. -/
private lemma exists_pos_isScalarFrame_of_mem_GUPlus {n : Type} [Fintype n] [DecidableEq n]
    [Nonempty n] {g : GL n (𝔸f E)} (hg : g ∈ GUPlus E n) :
    ∃ μ : ℕ, 0 < μ ∧ IsScalarFrame g μ := by
  obtain ⟨c₀, h_pos, h_frame⟩ := hg.1
  obtain ⟨μ, rfl⟩ := h_frame.exists_intCast_eq hg
  lift μ to ℕ using mod_cast h_pos.le
  exact ⟨μ, mod_cast h_pos, h_pos, h_frame⟩

/-- If `x` and `x'` are pull-backs of `y` and `y'` along `s`, and a morphism `ψ` between their
group schemes commutes with `χ` via the pull-back maps, then `χ` pulling back the Picard class of
`y'` to `μ` times that of `y` implies `ψ` pulls back the Picard class of `x'` to `μ` times that of
`x`. -/
private lemma picClass_pull_of_isPullbackAlong {Z S S' : Scheme}
    {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ} {s : S' ⟶ S}
    {x x' : ThetaObject X S'} {y y' : ThetaObject X S}
    (h_pb : x.IsPullbackAlong s y) (h_pb' : x'.IsPullbackAlong s y')
    {χ : y.groupScheme ⟶ y'.groupScheme} {ψ : x.groupScheme ⟶ x'.groupScheme}
    (h_left : ψ.left ≫ h_pb'.schemeMap.left = h_pb.schemeMap.left ≫ χ.left) {μ : ℕ}
    (h_cls : y'.lineBundle.picClass.pull χ.left = μ • y.lineBundle.picClass) :
    x'.lineBundle.picClass.pull ψ.left = μ • x.lineBundle.picClass := by
  rw [h_pb.lineBundle_eq_pull, h_pb'.lineBundle_eq_pull, ← Pic.pull_picClass,
    ← Pic.pull_picClass, ← Pic.pull_comp, h_left, Pic.pull_comp, h_cls, map_nsmul]

/-- If a morphism `ψ` between objects with torus models `m` (frame `g`) and `m'` (frame `g'`) acts
on periods by `z ∈ GL_n(E)` and on torsion points by an adelic matrix `A`, then
`A = g'⁻¹ * toFinGL z * g`. -/
private lemma eq_inv_mul_toFinGL_mul_of_torsionPoint {Z : Scheme}
    {τ : Z ⟶ Spec (CommRingCat.of (𝓞 E))} {X : ThetaFamily D Z τ}
    {O : Type} [CommRing O] [ValuativeArc O]
    {g g' : GL D.Index (𝔸f E)} {ℓ ℓ' : Matrix D.Index D.Index ℂ}
    {V V' : Type} [FinComplexSpace V] [FinComplexSpace V']
    {x x' : ThetaObject X (Spec ⟨O⟩)} {Y : ThetaTori.PeriodMap D g ℓ V}
    {Y' : ThetaTori.PeriodMap D g' ℓ' V'}
    (m : x.TorusModel Y) (m' : x'.TorusModel Y')
    {ψ : x.groupScheme ⟶ x'.groupScheme} {z : GL D.Index E} {A : GL D.Index (𝔸f E)}
    (hz_π : ∀ w : RealVectors E D.Index, m.π w ≫ ψ = m'.π (realVecAction z.val w))
    (h_tor : ∀ w : D.Index → 𝔸f E,
      m.fullStructure.torsionPoint (torsionClass w) ≫ ψ =
        m'.fullStructure.torsionPoint (torsionClass (A.val.mulVec w))) :
    A = g'⁻¹ * toFinGL z * g :=
  eq_of_forall_torsionClass_mulVec_eq fun w ↦
    m'.fullStructure.injective ((h_tor w).symm.trans (torsionPoint_comp m m' hz_π w))

omit [NeZero ν] in
/-- The `i`-th components of `t` and of the candidate `C.point (g, ℓ, P ∘ b.markedPoint)` agree.
Along the arc, an isogeny inducing `(γ i).2⁻¹` on torsion maps `y` to the `i`-th component `y'`.
Pulled back to the closed point, it is given by a rational matrix `z` between the models `m` and
`m'` of the pull-backs, and comparing the two descriptions on torsion gives
`(γ i).2⁻¹ = g'⁻¹ z g`. So `z` identifies the `i`-th component of `t` with the translate of the
candidate by `(γ i).2`. -/
private lemma point_comp_proj_eq_of_torusModel (C : U.GraphClosure γ ν)
    {t : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R ℂ))) ⟶ C.scheme}
    {V : ValuationSubring ℂ} {α : Spec (CommRingCat.of V) ⟶ C.scheme.left}
    {b : ModuliPoint E D.Index ν} {φ : ResidueField V →+* ℂ}
    (h_centre : specMap (φ.comp (residue V)) ≫ α = t.left)
    {y : ThetaObject U.family (Spec (CommRingCat.of V))} {V_y : Type} [FinComplexSpace V_y]
    {Y_y : ThetaTori.PeriodMap D b.frame b.reflection V_y} (e : y.TorusModel Y_y)
    {x_y : ThetaObject U.family (Spec (CommRingCat.of ℂ))}
    (h_pb : x_y.IsPullbackAlong (specMap (φ.comp (residue V))) y)
    {g : GL D.Index (𝔸f E)} {ℓ : Matrix D.Index D.Index ℂ} {d : Type} [FinComplexSpace d]
    {Y : ThetaTori.PeriodMap D g ℓ d} (m : x_y.TorusModel Y)
    (hm : m.fullStructure.torsionPoint =
      h_pb.isGroupBaseChange.pullSection ∘ₗ e.fullStructure.torsionPoint)
    (h_refl : IsReflection ℓ)
    {P : RealVectors E D.Index → RealVectors E D.Index}
    (hP : ∀ w : RealVectors E D.Index, m.π (P w) = h_pb.isGroupBaseChange.pullSection (e.π w))
    (i : J) (h_arc_i : U.family.IsPointOf (γ i).1 (b.act (γ i).2)
      (α ≫ (ReducedClosure.proj C i).left)) :
    C.point ⟨g, ℓ, P ∘ b.markedPoint, ⟨_, Y.isSignedFrameFor⟩, h_refl⟩ ≫
        ReducedClosure.proj C i =
      t ≫ ReducedClosure.proj C i := by
  -- `(γ i).2` is a frame for a positive natural scalar `μ`, and `(γ i).2⁻¹` is integral.
  obtain ⟨μ, hμ_pos, h_scalar⟩ := exists_pos_isScalarFrame_of_mem_GUPlus (γ i).2.prop
  -- Along the arc an isogeny `χ` inducing `(γ i).2⁻¹` on torsion maps `y` to the component `y'`.
  -- Its pull-back `ψ` comes from a rational matrix `z` between the models.
  -- Pull back `y'` and its full level structure to the closed point.
  obtain @⟨y', V_y', h_V_y', Y_y', e', he'⟩ := h_arc_i
  obtain ⟨x_y', h_pb'⟩ := exists_isPullbackAlong (X := U.family) (specMap (φ.comp (residue V))) y'
  obtain ⟨f_y', hf_y'⟩ := FullLevelStructure.exists_pullback h_pb' e'.fullStructure
  have h_refl_b : ratConj (1 : GL D.Index E) b.reflection = (b.act (γ i).2).reflection := by
    simp [ratConj, act]
  have h_level : (b.act (γ i).2).frame⁻¹ * toFinGL 1 * b.frame = (γ i).2.val⁻¹ := by simp [act]
  obtain ⟨χ, hχ⟩ :=
    exists_isIsogenyOfMatrix (μ := μ) 1 h_refl_b e e' h_level (γ i).2.prop.2
      (by simpa using h_scalar)
  have : IsLinear χ := hχ.isLinear
  obtain ⟨ψ, hψ_pt, hψ_lin, hψ_sec⟩ :=
    h_pb.isGroupBaseChange.exists_hom_baseChange h_pb'.isGroupBaseChange (𝟙 _) χ
  have h_struct' (r : 𝓞 E) : x_y'.baseHom r = Φ v₀ r.val := by
    simp [h_pb'.baseHom_eq_comp, baseHom_eq_baseHom e e', ← m.baseHom_eq, h_pb.baseHom_eq_comp]
  obtain ⟨g', ℓ', d', Y', m', hm', h_refl'⟩ := exists_torusModel f_y' h_struct'
  -- Over the centre, `ψ` pulls back the Picard class of `x_y'` to `μ` times that of `x_y`.
  have hψ_cls : x_y'.lineBundle.picClass.pull ψ.left = μ • x_y.lineBundle.picClass :=
    picClass_pull_of_isPullbackAlong h_pb h_pb'
      (by simpa [pointEquiv_apply] using congrArg Hom.left (hψ_pt (𝟙 _))) hχ.pull_picClass
  obtain ⟨z, hz_π, -, hz_ℓ⟩ := exists_matrix_of_hom m m' ψ hμ_pos.ne' hψ_cls
  -- Both descriptions of `ψ` on torsion agree, and torsion determines an adelic matrix.
  have h_matrix : (γ i).2.val⁻¹ = g'⁻¹ * toFinGL z * g :=
    eq_inv_mul_toFinGL_mul_of_torsionPoint m m' hz_π fun w ↦ by
      simp [hm, hm', hf_y', hχ.torsionPoint_comp, hψ_sec]
  -- The component `i` of `t` is the point with frame `g'`, reflection `ℓ'` and the images under `z`
  -- of the marked vectors `P ∘ b.markedPoint`. By `z` it is isomorphic to the translate of our
  -- candidate by `(γ i).2`.
  have h_pt :
      U.family.IsPointOf (γ i).1
        ⟨g', ℓ', fun j ↦ realVecAction z (P (b.markedPoint j)), ⟨_, Y'.isSignedFrameFor⟩, h_refl'⟩
        (t ≫ ReducedClosure.proj C i).left := by
    refine ⟨m', ?_⟩
    rw [comp_left, ← reassoc_of% h_centre, he']
    -- `↓`: `hz_π` must rewrite before the other lemmas
    simp [fibrePower_ext_iff, ← h_pb'.comp_toFamily, ↓← hz_π, pullSection_comp_assoc, act,
      hm', hf_y', hP, hψ_sec, hχ.π_comp, h_pb']
  refine (C.point_comp_proj _ i).trans (ext ((isPointOf_datumPoint.eq_iff h_pt).mpr ⟨z, ?_⟩))
  exact isLevelIso_act_of_inv_eq _ h_matrix hz_ℓ fun j ↦ rfl

/-- Let `C` be the graph closure for the pairs γ_j = (𝔪_j, g_j) and ν. Here `C.scheme` is the
reduced closure, in a product of fibre powers of the universal family `U`, of the tuples over j of
`U.datumPoint 𝔪_j (a.act g_j)`, and `C.point a` is its complex point for a point a = (x, ℓ, P) at
infinite level: an adelic matrix x, a reflection ℓ for which x is a signed frame, and marked
vectors P i in (E ⊗ ℝ)ⁿ.
Suppose a morphism `c` from `C.scheme` to the fibre power of the abelian scheme of `U` indexed by
the nonzero 1-torsion and `Fin ν` sends each `C.point a` to `U.datumPoint 1 a`, the chosen complex
point given by an object modelled on (x, ℓ) with the images of the P i. Then every complex point
over `R` of `C.scheme` is `C.point a` for some a. -/
lemma point_surjective (C : U.GraphClosure γ ν)
    {c : C.scheme ⟶
      (Over.map U.base.hom).obj (ThetaFamily.fibrePower (NonzeroTorsion 1 D.Index ⊕ Fin ν))}
    (hc : ∀ a : ModuliPoint E D.Index ν, C.point a ≫ c = U.datumPoint 1 a) :
    C.point.Surjective := by
  -- Follow an arc from a point `C.point b` to `t`; at its centre the object has a model `(g, ℓ)`,
  -- and the isogenies between components identify `t` with `C.point (g, ℓ, P ∘ b.markedPoint)`.
  intro t
  obtain ⟨V, α, b, φ, h_centre, h_arc⟩ := C.exists_arc_centre_eq t
  -- Along the arc `α ≫ c` is the point of an object `y` with a model `e`.
  obtain @⟨y, V_y, h_V_y, Y_y, e, he⟩ := h_arc (hc b)
  -- Pull `y` and its full structure back to the centre; there `x_y` is modelled on some `(g, ℓ)`.
  obtain ⟨x_y, h_pb⟩ := exists_isPullbackAlong (X := U.family) (specMap (φ.comp (residue V))) y
  obtain ⟨f_y, hf_y⟩ := FullLevelStructure.exists_pullback h_pb e.fullStructure
  -- The structure map of `x_y` on `𝓞 E` is that of `R` followed by the embedding `Φ v₀` in `ℂ`.
  have h_struct (r : 𝓞 E) : x_y.baseHom r = Φ v₀ r.val := by
    calc x_y.baseHom r = algebraMap R ℂ (algebraMap (𝓞 E) R r) := by
          have h_base : y ≫ U.base.hom = α ≫ C.scheme.hom := by simp [← c.w, reassoc_of% he]
          simp [baseHom, ← h_pb, reassoc_of% h_centre, reassoc_of% h_base]
      -- The embedding of `R` in `ℂ` is `Φ v₀` by definition.
      _ = Φ v₀ r.val := rfl
  obtain ⟨g, ℓ, d, Y, m, hm, h_refl⟩ := exists_torusModel f_y h_struct
  have h_onto : m.π.Surjective := m.uniformisation.surjective.comp Y.realEquiv.surjective
  choose P hP using fun w : RealVectors E D.Index ↦
    h_onto (h_pb.isGroupBaseChange.pullSection (e.π w))
  -- The candidate is `(g, ℓ, P ∘ b.markedPoint)`; compare it with `t` on each component `i`.
  exact ⟨{ frame := g, reflection := ℓ, markedPoint := P ∘ b.markedPoint,
           isSignedFrame := ⟨_, Y.isSignedFrameFor⟩, isReflection := h_refl },
    C.hom_ext fun i ↦ point_comp_proj_eq_of_torusModel C h_centre e h_pb m (hm.trans hf_y) h_refl
      hP i (h_arc (C.point_comp_proj b i))⟩

end UniversalFamily.GraphClosure

end New.Variety
