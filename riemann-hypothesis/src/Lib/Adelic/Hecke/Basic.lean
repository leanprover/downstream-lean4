module

import TauCeti.GroupTheory.Coset.Basic
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.RepresentationTheory.HeckeOperator.Basic
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import TauCeti.Topology.Algebra.Group.DoubleCoset
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
public import TauCeti.GroupTheory.DoubleCoset.Basic
public import Mathlib.RepresentationTheory.Coinduced
import Mathlib.CategoryTheory.Shift.Basic
public import Lib.Speed

/-!
# Level spaces, Hecke operators, stabilisers and class sums

For an abstract group `G` with subgroups `Γ`, `K`, `H` and a representation `π` over a commutative
semiring, this file defines the level space of `K`, Hecke operators and weighted class sums over
`Γ \ G / K`. The Hecke operator `New.heckeFun π K f = ∑ f(g) π(g)` sums over chosen representatives
`g` of `G ⧸ K` and is applied to vectors fixed by `K`. When `f (g * k) = f g` for `k ∈ K` and `v` is
such a vector, the term `f g • π g v` depends only on the coset `g K`. The file proves that, under
this condition, the value at `v` does not depend on the choice of representatives.

## Main definitions and results

* `New.levelSpace`: the vectors on which `K` acts through a character `χ`.
* `New.heckeFun`, `New.heckeCoset`: the operator `∑ f(g) π(g)` over chosen representatives of
  `G / K`, and its value on the indicator function of a double coset `K g K`.
* `New.classAut`, `New.classSum`: the stabiliser `Γ ∩ g K g⁻¹`, and the sum over `Γ \ G / K`
  weighted by the inverse orders of the stabilisers.
* `New.relIndex_add_measure_inf`, `New.measure_inter_eq_inv_relIndex_add`: the measure of the
  intersection of a compact and an open additive subgroup in terms of its index.
* `New.measure_inter_eq_inv_relIndex`: the inverse-index formula stated for a set intersection.
* `New.heckeFun_eq_sum`, `New.heckeFun_eq_sum_pullback`: on a vector fixed by `K`, the sum over any
  other system of representatives.
* `New.heckeFun_heckeFun`: on a vector fixed by `K`, the composite of two operators is the operator
  of a convolution.

## Relation to the literature

Known; see `Lib.Adelic.Hecke.ClassSums` for sources.
-/

@[expose] public section

noncomputable section

namespace New

/-!
## Level spaces, Hecke operators, class sums and volumes

The sums are Mathlib's `finsum`, which is zero when the support is infinite. Since `Nat.card` of an
infinite group is zero, a class with infinite stabiliser has weight zero.
-/

section HeckeDefs

open DoubleCoset MeasureTheory Subgroup IsLocallyConstant

variable (A G W : Type*) [Group G] [CommSemiring A] [AddCommMonoid W] [Module A W]

/-- A representation in `Rep A G` may be applied to a group element as a function. -/
scoped instance : CoeFun (Rep A G) (G → Module.End A ·) := ⟨(·.ρ)⟩

/-- The right regular representation of G on functions G → W: (g·F)(x) = F(xg). -/
@[simps! apply_apply]
def rightRegular : Representation A G (G → W) where
  toFun g := LinearMap.funLeft A W fun x ↦ x * g
  map_one' := LinearMap.ext fun F ↦ funext fun x ↦ by simp
  map_mul' g h := LinearMap.ext fun F ↦ funext fun x ↦ by simp [mul_assoc]

variable {A G W} (π : Representation A G W) (Γ K H : Subgroup G)

/-- For a representation π of G, a subgroup K and a character χ of K, the submodule of vectors v
with π(k)v = χ(k)v for all k in K. -/
def levelSpace (χ : K →* A := 1) : Submodule A W where
  carrier := {v : W | ∀ k : K, π k v = χ k • v}
  add_mem' hv hw k := by rw [map_add, hv k, hw k, smul_add]
  zero_mem' k := by rw [map_zero, smul_zero]
  smul_mem' a v hv k := by rw [map_smul, hv k, smul_comm]

/-- For a function f on G, the operator ∑ f(g)π(g), summed over chosen representatives g of G/K
(zero if infinitely many terms are nonzero). Let f be right K-invariant and supported on finitely
many cosets gK. On a vector fixed by K the value does not depend on the representatives
(`New.heckeFun_eq_sum`), and it is the action of f for the measure with vol K = 1. -/
def heckeFun (f : G → A) : Module.End A W := ∑ᶠ q : G ⧸ K, f q.out • π q.out

/-- The Hecke operator of the double coset KgK: the sum of π(h) over chosen representatives h of
the cosets hK in KgK (zero if there are infinitely many). -/
def heckeCoset (g : G) : Module.End A W := heckeFun π K ((doubleCoset g K K).indicator 1)

/-- The subgroup Γ ∩ gKg⁻¹, the stabiliser in Γ of the coset gK. -/
def classAut (g : G) : Subgroup G := Γ ⊓ K.comap (MulAut.conj g⁻¹).toMonoidHom

/-- The set Γ\G/K of double cosets of a group G with respect to subgroups Γ and K. -/
abbrev DoubleCosets : Type _ := DoubleCoset.Quotient (Γ : Set G) K

variable {π Γ K H} {Δ : Type*} [Group Δ]

/-- A vector `v` lies in the level space of `(K, χ)` iff `π k v = χ k • v` for all `k ∈ K`. -/
@[simp]
lemma mem_levelSpace {χ : K →* A} {v : W} : v ∈ levelSpace π K χ ↔ ∀ k : K, π k v = χ k • v :=
  .rfl

/-- If `π k v = χ k • v` for all `k ∈ K` and the linear map `a` commutes with every `π k`, then
`a v` satisfies the same equations: it lies in the level space of `(K, χ)`. -/
lemma map_mem_levelSpace_of_commute {χ : K →* A} {v : W} {a : W →ₗ[A] W}
    (hv : v ∈ levelSpace π K χ) (h_comm : ∀ k : K, Commute (π k) a) :
    a v ∈ levelSpace π K χ := by
  intro k
  rw [show π k (a v) = a (π k v) from LinearMap.congr_fun (h_comm k).eq v, hv k, map_smul]

/-- `γ` lies in the subgroup `classAut Γ K g` (that is, Γ ∩ gKg⁻¹) iff `γ ∈ Γ` and
`g⁻¹ * γ * g ∈ K`. -/
@[simp]
lemma mem_classAut {g γ : G} : γ ∈ classAut Γ K g ↔ γ ∈ Γ ∧ g⁻¹ * γ * g ∈ K := by simp [classAut]

/-- The stabiliser of the coset `gK` in `Γ` is the Mackey subgroup. -/
lemma classAut_eq_mackeySubgroup {G : Type*} [Group G] (Γ K : Subgroup G) (g : G) :
    classAut Γ K g = TauCeti.mackeySubgroup g K Γ := Subgroup.ext (by simp)

/-- If `r` is a system of representatives of the double cosets `e(Δ) \ G / K`, every `g` is
`e γ * r c * k` with `γ ∈ Δ`, `c` a double coset and `k ∈ K`. -/
lemma exists_eq_map_mul_rep_mul (e : Δ →* G) (K : Subgroup G)
    {r : DoubleCoset.Quotient (e.range : Set G) K → G}
    (hr : ∀ c : DoubleCoset.Quotient (e.range : Set G) (K : Set G),
      DoubleCoset.mk e.range K (r c) = c) (g : G) :
    ∃ (c : DoubleCoset.Quotient (e.range : Set G) (K : Set G)) (γ : Δ), ∃ k : K,
      g = e γ * r c * k := by
  -- `g` and the representative of its class lie in the same double coset
  obtain ⟨_, ⟨γ, rfl⟩, k, hk, hg⟩ := DoubleCoset.eq.1 (hr ⟦g⟧)
  exact ⟨⟦g⟧, γ, ⟨k, hk⟩, hg⟩

/-- Let e : Δ → G be a homomorphism and r a system of representatives of e(Δ)\G/K, and let Δ act
freely at the point r(d)K of G/K. Then e(γ) r(d)K = r(c)K only for c = d and γ = 1. -/
lemma eq_and_eq_one_of_doubleCoset_rep {e : Δ →* G}
    {r : DoubleCoset.Quotient (e.range : Set G) K → G}
    (hr : ∀ c : DoubleCoset.Quotient (e.range : Set G) (K : Set G),
      DoubleCoset.mk e.range K (r c) = c)
    {c d : DoubleCoset.Quotient (e.range : Set G) (K : Set G)}
    (h_free : ∀ γ : Δ, (r d)⁻¹ * e γ * r d ∈ K → γ = 1) (γ : Δ) (hγ : (r c)⁻¹ * e γ * r d ∈ K) :
    c = d ∧ γ = 1 := by
  -- `r c` lies in the double coset of `r d`, so `c = d`; then freeness gives `γ = 1`.
  have h_same : mk e.range K (r d) = mk e.range K (r c) :=
    DoubleCoset.eq.2 ⟨e γ, ⟨γ, rfl⟩, _, inv_mem hγ, by group⟩
  obtain rfl : c = d := by rw [← hr c, ← h_same, hr d]
  exact ⟨rfl, h_free γ hγ⟩

/-- The class sum of f: the sum over the double cosets c in Γ\G/K of f(g_c)/#(Γ ∩ g_c K g_c⁻¹), g_c
a chosen representative. For f left invariant under Γ and right invariant under K the choice of
representatives does not matter. -/
def classSum [Module ℚ W] (Γ K : Subgroup G) (f : G → W) : W :=
  ∑ᶠ c : DoubleCoset.Quotient (Γ : Set G) K, (Nat.card (classAut Γ K c.out) : ℚ)⁻¹ • f c.out

/-- The order of the stabiliser Γ ∩ gKg⁻¹ depends only on the double coset ΓgK. -/
lemma card_classAut_mul_mul {γ k : G} (hγ : γ ∈ Γ) (hk : k ∈ K) (g : G) :
    Nat.card (classAut Γ K (γ * g * k)) = Nat.card (classAut Γ K g) := by
  simp only [classAut_eq_mackeySubgroup]
  exact Nat.card_congr (TauCeti.mackeySubgroupCongr hγ hk g).symm.toEquiv

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### Open and compact subgroups of a topological group -/

omit [IsTopologicalGroup G] in
/-- In a group with separately continuous multiplication, a function invariant under right
translation by all elements of a neighbourhood of `1` is locally constant. -/
@[to_additive]
lemma isLocallyConstant_of_eventually_mul [SeparatelyContinuousMul G] {X : Type*} {f : G → X}
    (h_fix : ∀ᶠ k : G in nhds 1, ∀ x : G, f (x * k) = f x) :
    IsLocallyConstant f :=
  -- The neighbourhoods of `x` are the left translates by `x` of those of `1`.
  (iff_eventually_eq f).2 fun x ↦ by
    have h_translate : Filter.map (x * ·) (nhds 1) = nhds x := by
      simpa only [Homeomorph.coe_mulLeft, mul_one] using (Homeomorph.mulLeft x).map_nhds_eq (1 : G)
    rw [← h_translate, Filter.eventually_map]
    filter_upwards [h_fix] with k hk using hk x

omit [IsTopologicalGroup G] in
/-- For a compact subgroup `K` and an open subgroup `H` of a group with separately continuous
multiplication, the index `[K : H ∩ K]` is finite, so it is nonzero as a natural number. -/
@[to_additive relIndex_ne_zero_add]
lemma _root_.IsCompact.relIndex_ne_zero [SeparatelyContinuousMul G] (hK : IsCompact (K : Set G))
    (hH : IsOpen (H : Set G)) : H.relIndex K ≠ 0 := by
  -- An open subgroup of a compact group has finite index.
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : SeparatelyContinuousMul K := K.toSubmonoid.separatelyContinuousMul
  exact (quotient_finite_of_isOpen (H.subgroupOf K) hH.preimage_val).card_pos.ne'

/-- For an additive compact subgroup `K`, an open subgroup `H` and an invariant measure `μ`,
`[K : H ∩ K] · μ (H ∩ K) = μ K`. -/
lemma relIndex_add_measure_inf {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {K H : AddSubgroup G} (hK : IsCompact (K : Set G))
    (hH : IsOpen (H : Set G)) [MeasurableSpace G] [BorelSpace G] [T2Space G]
    (μ : Measure G) [μ.IsAddLeftInvariant] : H.relIndex K * μ ↑(H ⊓ K) = μ K := by
  have : (H ⊓ K).IsFiniteRelIndex K :=
    ⟨(AddSubgroup.inf_relIndex_right H K).symm ▸ hK.relIndex_ne_zero_add hH⟩
  rw [← AddSubgroup.inf_relIndex_right H K]
  exact AddSubgroup.relIndex_mul_measure_of_le inf_le_right hK.measurableSet
    (hH.measurableSet.inter hK.measurableSet) μ

/-- For `K` compact of mass one, `H` open and `μ` left invariant, `H ∩ K` has mass
`1 / [K : H ∩ K]`. -/
lemma measure_inter_eq_inv_relIndex (hK : IsCompact (K : Set G)) (hH : IsOpen (H : Set G))
    [MeasurableSpace G] [BorelSpace G] [T2Space G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ : μ K = 1) : μ (H ∩ K) = (↑(H.relIndex K))⁻¹ :=
  Subgroup.measure_inf_eq_inv_relIndex hK hH μ hμ

/-- For an additive compact subgroup `K` of mass one, an open subgroup `H` and an invariant
measure `μ`, the mass of `H ∩ K` is the inverse of its index in `K`. -/
lemma measure_inter_eq_inv_relIndex_add {G : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {K H : AddSubgroup G} (hK : IsCompact (K : Set G))
    (hH : IsOpen (H : Set G)) [MeasurableSpace G] [BorelSpace G] [T2Space G]
    (μ : Measure G) [μ.IsAddLeftInvariant] (hμ : μ K = 1) :
    μ ((H : Set G) ∩ K) = (↑(H.relIndex K))⁻¹ := by
  have h_mul := (relIndex_add_measure_inf hK hH μ).trans hμ
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

end HeckeDefs

/-!
## Coset sums, transport and composition of Hecke operators

* `New.heckeFun_comp`, `New.heckeFun_comp_inv_mul`: transport of `New.heckeFun` along a group
  homomorphism, and its behaviour under left translation.
* `New.heckeFun_mem_levelSpace`: when the image under an operator lies in a level space.
-/

section HeckeBasic

open Set Function DoubleCoset QuotientGroup Finset

variable {A : Type*}
  {G W W' : Type*} [Group G] [CommSemiring A] [AddCommMonoid W] [Module A W] [AddCommMonoid W']
  [Module A W'] {π : Representation A G W} (K K' : Subgroup G) {χ' : K' →* A} (f : G → A) {v : W}
  {G' : Type*} [Group G']

/-- The function f on G is nonzero at the chosen representatives of only finitely many cosets
gK. -/
abbrev HasFiniteCosets : Prop := (support fun q : G ⧸ K ↦ f q.out).Finite

/-- The function f on G is left and right K-invariant and supported on finitely many cosets gK. -/
abbrev IsHeckeFunction : Prop :=
  HasFiniteCosets K f ∧ ∀ g : G, ∀ k ∈ K, f (g * k) = f g ∧ f (k * g) = f g

variable {K K' f}

private lemma heckeFun_eq_heckeOperator : heckeFun π K f = π.heckeOperator K f :=
  (π.heckeOperator_def K f).symm

/-- If `f` lives on finitely many cosets, its operator is the finite sum over those cosets. -/
lemma heckeFun_eq_sum_toFinset (h : HasFiniteCosets K f) (v : W) :
    heckeFun π K f v = ∑ q ∈ h.toFinset, f q.out • π q.out v := by
  simpa only [heckeFun_eq_heckeOperator, LinearMap.sum_apply, LinearMap.smul_apply] using
    LinearMap.congr_fun (π.heckeOperator_eq_sum h) v

/-- Let `f` live on finitely many cosets `g K`. A linear map `L` that intertwines `π g` and `π' g`
at `v` for all `g` intertwines the two operators of `f` at `v`. -/
lemma map_heckeFun (L : W →ₗ[A] W') (h : HasFiniteCosets K f)
    {π' : Representation A G W'} (hL : ∀ g : G, L (π g v) = π' g (L v)) :
    L (heckeFun π K f v) = heckeFun π' K f (L v) := by simp [heckeFun_eq_sum_toFinset h, hL]

/-- Fixed-vector subspaces `levelSpace π` are antitone in the level (`K ≤ K'`). -/
lemma levelSpace_anti (hK : K ≤ K') : levelSpace π K' ≤ levelSpace π K :=
  fun v hv k ↦ by simpa using hv ⟨k, hK k.property⟩

/-- For a compact open subgroup K of a topological group G and g in G, the indicator function of KgK
is K-invariant on both sides and supported on finitely many left cosets of K. -/
lemma isHeckeFunction_doubleCoset [TopologicalSpace G] [IsTopologicalGroup G]
    (hK : IsOpen (K : Set G)) [CompactSpace K] (g : G) :
    IsHeckeFunction K (indicator (doubleCoset g K K) (1 : G → A)) := by
  classical
  refine ⟨QuotientGroup.finite_support_indicator_doubleCoset hK
    (isCompact_iff_compactSpace.2 inferInstance) g, fun x k hk ↦ ⟨?_, ?_⟩⟩
  · simp [indicator, DoubleCoset.mul_mem_doubleCoset_iff_right hk]
  · simp [indicator, DoubleCoset.mul_mem_doubleCoset_iff hk]

/-- Any representatives serve. Let `f (g * k) = f g` for `k ∈ K`, and let `v` be fixed by `K`.
Suppose the cosets `r i • K`, `i ∈ s`, are distinct and cover the support of `f`. Then (a) `f` lives
on finitely many cosets, and (b) its operator sends `v` to `∑ i ∈ s, f (r i) • π (r i) v`. -/
lemma heckeFun_eq_sum (hf : ∀ (g : G) (k : K), f (g * k) = f g)
    (hv : v ∈ levelSpace (A := A) π K) {ι : Type*} {s : Finset ι} {r : ι → G}
    (hr : InjOn (fun i : ι ↦ (r i : G ⧸ K)) (SetLike.coe s))
    (hs : ∀ g : G, f g ≠ 0 → ∃ i ∈ s, (r i : G ⧸ K) = g) :
    HasFiniteCosets K f ∧ heckeFun π K f v = ∑ i ∈ s, f (r i) • π (r i) v := by
  classical
  refine ⟨(Finset.finite_toSet (s.image fun i ↦ (r i : G ⧸ K))).subset fun q hq ↦ ?_, ?_⟩
  · obtain ⟨i, hi, h⟩ := hs _ hq
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, hi, h.trans q.out_eq'⟩)
  · rw [heckeFun_eq_heckeOperator]
    exact π.heckeOperator_apply_eq_sum (fun g k hk ↦ hf g ⟨k, hk⟩)
      (Representation.mem_weightSpace.2 hv) hr hs

/-- On a vector fixed by `J`, the operator of `J t J` is the sum over any family `r` in `J t J` that
meets each coset `j t J` exactly once. -/
lemma heckeCoset_eq_sum {R ι : Type*} [CommSemiring R] [Module R W]
    {J : Subgroup G} {t : G} {ρ : Representation R G W} {y : W} (hy : y ∈ levelSpace ρ J)
    {s : Finset ι} {r : ι → G}
    (h_mem : ∀ a ∈ s, r a ∈ doubleCoset t J J)
    (h_inj : ∀ a ∈ s, ∀ b ∈ s, (r a)⁻¹ * r b ∈ J → a = b)
    (h_cover : ∀ j ∈ J, ∃ a ∈ s, (r a)⁻¹ * (j * t) ∈ J) :
    heckeCoset ρ J t y = ∑ a ∈ s, ρ (r a) y := by
  -- The indicator of `J t J` is right `J`-invariant, and the cosets `r a J` cover its support.
  have h_right (g : G) (k : J) : (doubleCoset t J J).indicator (1 : G → R) (g * k) =
      (doubleCoset t J J).indicator 1 g := by
    classical simp [Set.indicator_apply, DoubleCoset.mul_mem_doubleCoset_iff_right k.property]
  have h_all (g : G) (hg : (doubleCoset t J J).indicator (1 : G → R) g ≠ 0) :
      ∃ a ∈ s, (r a : G ⧸ J) = g := by
    obtain ⟨j, hj, l, hl, rfl⟩ := mem_doubleCoset.1 (Set.mem_of_indicator_ne_zero hg)
    obtain ⟨a, ha, h_coset⟩ := h_cover j hj
    exact ⟨a, ha, QuotientGroup.eq.2 (by simpa only [mul_assoc] using mul_mem h_coset hl)⟩
  rw [heckeCoset, (heckeFun_eq_sum h_right hy
    (fun a ha b hb h_eq ↦ h_inj a ha b hb (QuotientGroup.eq.1 h_eq)) h_all).2]
  exact sum_congr rfl fun a ha ↦ by simp [Set.indicator_of_mem (h_mem a ha)]

/-- Let f(gk) = f(g) for k ∈ K, let v be fixed by K, and let θ : G' → G induce an injection
G'/J → G/K covering the support of f. Suppose f(θ x) = 0 for the chosen representative x of every
coset outside a finite set s. Then f lives on finitely many cosets, and its operator sends v to
∑ f(θ x)π(θ x)v, over the representatives x of the cosets in s. -/
lemma heckeFun_eq_sum_pullback {J : Subgroup G'} (hf : ∀ (g : G) (k : K), f (g * k) = f g)
    (hv : v ∈ levelSpace (A := A) π K) (s : Finset (G' ⧸ J)) (θ : G' → G)
    (hθ : ∀ g : G, f g ≠ 0 → ∃ x : G', (θ x : G ⧸ K) = g)
    (h_inj : ∀ a b : G', (θ a)⁻¹ * θ b ∈ K ↔ a⁻¹ * b ∈ J)
    (hs : ∀ q : G' ⧸ J, q ∉ s → f (θ q.out) = 0) :
    HasFiniteCosets K f ∧ heckeFun π K f v = ∑ q ∈ s, f (θ q.out) • π (θ q.out) v := by
  have h_coset (a b : G') : (θ a : G ⧸ K) = θ b ↔ (a : G' ⧸ J) = b := by
    simp [QuotientGroup.eq, h_inj]
  have h_injOn : InjOn (fun q : G' ⧸ J ↦ (θ q.out : G ⧸ K)) (SetLike.coe s) := by
    simp [InjOn, h_coset]
  refine heckeFun_eq_sum hf hv h_injOn fun g hg ↦ ?_
  obtain ⟨x, hx⟩ := hθ g hg
  have h_out : (θ (x : G' ⧸ J).out : G ⧸ K) = g := by simp [← hx, h_coset]
  refine ⟨x, ?_, h_out⟩
  by_contra h_not
  -- `θ x.out = g * k` with `k ∈ K`, so `f g = f (θ x.out)`, which `hs` would make `0`
  have h_mem : g⁻¹ * θ (x : G' ⧸ J).out ∈ K := QuotientGroup.eq.1 h_out.symm
  apply hg
  rw [← hf g ⟨_, h_mem⟩, mul_inv_cancel_left, hs _ h_not]

/-- Let the homomorphism a : G' → G be surjective with a⁻¹(K) = J. Let f(gk) = f(g) and π(k)v = v
for k ∈ K, and let F = f∘a be nonzero on finitely many cosets gJ. If ρ(g)v = π(a(g))v for all g,
then the operator of F in ρ and the operator of f in π send v to the same vector. -/
lemma heckeFun_comp {J : Subgroup G'} {F : G' → A} (a : G' →* G)
    (hf : ∀ (g : G) (k : K), f (g * k) = f g) (hv : v ∈ levelSpace (A := A) π K)
    (hF : HasFiniteCosets J F) (ha : Surjective a) (hK : ∀ g : G', a g ∈ K ↔ g ∈ J)
    {ρ : Representation A G' W} (hρ : ∀ g : G', ρ g v = π (a g) v)
    (hF_eq : ∀ g : G', F g = f (a g)) :
    heckeFun ρ J F v = heckeFun π K f v := by
  -- `a` induces a bijection of the coset spaces
  have h_cover (g : G) (_ : f g ≠ 0) : ∃ x : G', (a x : G ⧸ K) = g :=
    (ha g).imp fun x hx ↦ congrArg QuotientGroup.mk hx
  have h_inj (x y : G') : (a x)⁻¹ * a y ∈ K ↔ x⁻¹ * y ∈ J := by simp [← hK]
  have h_zero (q : G' ⧸ J) (hq : q ∉ hF.toFinset) : f (a q.out) = 0 := by
    simpa [← hF_eq] using hq
  obtain ⟨-, h_sum⟩ := heckeFun_eq_sum_pullback hf hv hF.toFinset a h_cover h_inj h_zero
  rw [h_sum, heckeFun_eq_sum_toFinset hF]
  simp [hρ, hF_eq]

/-- Let `f (g * k) = f g` for `k ∈ K`. If `f` lives on finitely many cosets `g K`, so does its left
translate `g ↦ f (x⁻¹ * g)`. -/
lemma HasFiniteCosets.comp_inv_mul (hf_fin : HasFiniteCosets K f)
    (hf : ∀ (g : G) (k : K), f (g * k) = f g) (x : G) :
    HasFiniteCosets K (fun g : G ↦ f (x⁻¹ * g)) :=
  QuotientGroup.finite_support_comp_inv_mul (fun g k hk ↦ hf g ⟨k, hk⟩) hf_fin x

/-- Let `f (g * k) = f g` for `k ∈ K`, and let `v` be fixed by `K`. The operator of the left
translate `g ↦ f (x⁻¹ * g)` sends `v` to `π x` of the image of `v` under the operator of `f`. -/
lemma heckeFun_comp_inv_mul (hf : ∀ (g : G) (k : K), f (g * k) = f g)
    (hv : v ∈ levelSpace (A := A) π K) (x : G) :
    heckeFun π K (fun g : G ↦ f (x⁻¹ * g)) v = π x (heckeFun π K f v) := by
  simp only [heckeFun_eq_heckeOperator]
  exact π.heckeOperator_apply_comp_inv_mul (fun g k hk ↦ hf g ⟨k, hk⟩)
    (Representation.mem_weightSpace.2 hv) x

/-- Let `f` and `f'` live on finitely many cosets `g K`, let `f` be right `K`-invariant, and let `v`
be fixed by `K`. Applying the operator of `f` and then that of `f'` to `v` is the same as applying
the operator of `x ↦ ∑ f' g * f (g⁻¹ * x)`. The sum runs over the chosen representatives `g` of the
cosets where `f'` is nonzero. -/
lemma heckeFun_heckeFun (hf_fin : HasFiniteCosets K f) (hf : ∀ (g : G) (k : K), f (g * k) = f g)
    (hv : v ∈ levelSpace (A := A) π K) {f' : G → A} (h' : HasFiniteCosets K f') :
    heckeFun π K f' (heckeFun π K f v) =
      heckeFun π K (fun x : G ↦ ∑ q ∈ h'.toFinset, f' q.out * f (q.out⁻¹ * x)) v := by
  simp only [heckeFun_eq_heckeOperator]
  exact π.heckeOperator_heckeOperator (fun g k hk ↦ hf g ⟨k, hk⟩) hf_fin
    (Representation.mem_weightSpace.2 hv) h'

/-- Let `f` live on finitely many cosets `g K` with `f (g * k) = f g` for `k ∈ K` and
`χ' k * f (k * g) = f g` for `k ∈ K'`. The operator of `f` sends a vector fixed by `K` into the
level space of `(K', χ')`, where each `k ∈ K'` acts as the scalar `χ' k`. -/
lemma heckeFun_mem_levelSpace (_hf_fin : HasFiniteCosets K f)
    (hf : ∀ (g : G) (k : K), f (g * k) = f g)
    (hf_left : ∀ (g : G) (k : K'), χ' k * f (k * g) = f g)
    (hv : v ∈ levelSpace (A := A) π K) :
    heckeFun π K f v ∈ levelSpace π K' χ' := by
  rw [heckeFun_eq_heckeOperator]
  exact Representation.mem_weightSpace.1 <|
    π.heckeOperator_apply_mem_weightSpace (fun g k hk ↦ hf g ⟨k, hk⟩)
      (fun k g ↦ hf_left g k) (Representation.mem_weightSpace.2 hv)

/-- The operator of a `K`-bi-invariant function on finitely many cosets preserves the space of
vectors fixed by `K`. -/
lemma IsHeckeFunction.heckeFun_mem (hv : v ∈ levelSpace (A := A) π K) (hb : IsHeckeFunction K f) :
    heckeFun π K f v ∈ levelSpace π K := by
  obtain ⟨h_finite, h_inv⟩ := hb
  exact heckeFun_mem_levelSpace h_finite (fun g k ↦ (h_inv g k k.property).1)
    (fun g k ↦ by simp [(h_inv g k k.property).2]) hv

end HeckeBasic

end New

end
