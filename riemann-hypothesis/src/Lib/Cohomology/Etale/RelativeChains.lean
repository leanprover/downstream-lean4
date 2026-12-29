module

public import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import TauCeti.Algebra.Homology.Ext.MayerVietoris
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Dense
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Transfer
import TauCeti.CategoryTheory.Subfunctor.RelativeFree.MayerVietoris
public import Lib.Cohomology.Hodge.CupProduct
public import Lib.Cohomology.Etale.DenseSubfunctors -- shake: keep (needed public by an exposed definition)

/-!
# Relative chains ℤ[V]/ℤ[U]: local isomorphisms, transfer, excision and gluing

This file provides tools for computing the groups Ext^n(N, F) (`New.Variety.H`) of functors from a
category C to abelian groups. For a subfunctor U of a set-valued functor V,
`New.Variety.relFreeAb U` is the quotient ℤ[V]/ℤ[U] of free abelian groups (`New.Variety.freeAb`).
Its Ext^n into F is the relative cohomology H^n(V, U). A map is an equivalence for F
(`New.Variety.IsCohomEquiv`) if it is bijective on all Ext^n(·, F). A subfunctor U of Y is dense
(`New.Variety.IsCohomDense`) if over every point h_A → Y its preimage gives an equivalence; with
these notions the file proves vanishing for locally zero functors, transfer, excision and gluing of
relative classes over finite covers.

## Main definitions and results

* `New.Variety.cohomology_eq_zero_of_locallyZero`, `New.Variety.isCohomEquiv_of_locallyZero`: a
  functor whose sections all die on dense sieves has no cohomology, so a map with such a kernel and
  cokernel is an equivalence.
* `New.Variety.exists_transfer_map`: the transfer attached to finitely many locally permuted maps
  (`New.Variety.permutedPairs`: the pairs on which they are permuted).
* `New.Variety.relFreeAb.shortExact_triple`, `New.Variety.relFreeAb.isCohomEquiv_of_le`,
  `New.Variety.relFreeAb.excision`: the exact sequence of a monomorphism, invariance under enlarging
  U′ to U when U′ is dense in U, and excision.
* `New.Variety.relFreeAb.exists_glued_class`: in the lowest degree where it may be nonzero, relative
  cohomology glues over a finite cover (a Mayer–Vietoris induction).
* `New.Variety.relFreeAb.prod`: the map of pairs that gives exterior products of relative classes.

Notions from other files:
* `New.Variety.isCohomEquiv_iff_subsingleton`, `New.Variety.isCohomEquiv_quotient_of_acyclic`: for
  0 → X₁ → X₂ → X₃ → 0 short exact, X₁ → X₂ is an equivalence for F exactly when all Ext^n(X₃, F)
  vanish, and X₂ → X₃ is one when all Ext^n(X₁, F) vanish.
* `New.Variety.pointMap`: The map h_A → Y from h_A = Hom(A,−) corresponding to a point y of Y(A) by
  the Yoneda lemma.

## Relation to the literature

Known; see `Lib.Cohomology.Etale.FilteredLimits` for sources.
-/

@[expose] public section

section RelativeChains

open CategoryTheory hiding permutedPairs
open Limits (cokernel coequalizer kernel)
open ShortComplex Function MonoidalCategory AddCommGrpCat QuotientAddGroup
  AddMonoidHom FreeAddCommGroup Fintype

namespace New.Variety

variable {C : Type 1} [Category C]
  {V V' V'' : C ⥤ Type 1} {F M N : AbFunctor C} {U : Subfunctor V} {U' : Subfunctor V'}
  {U'' : Subfunctor V''} {α : M ⟶ N}

/-- For a subfunctor `U` of `V`, the sequence `0 → ℤ[U] → ℤ[V] → ℤ[V]/ℤ[U] → 0` (inclusion, then the
quotient map `π U`) is short exact. -/
lemma relFreeAb.shortExact (U : Subfunctor V) :
    ∃ w : freeAb.map U.ι ≫ π U = 0, ShortExact ⟨freeAb.map U.ι, π U, w⟩ := by
  -- `delta` exposes `abCoker.π` and `free.map`, whose `Epi` and `Mono` instances the short exact
  -- structure needs; on each value the kernel of the quotient map is the image (`eq_zero_iff`).
  delta π relFreeAb freeAb
  exact ⟨_, ⟨(exact_of_app fun _ x ↦ eq_zero_iff x).2⟩⟩

/-- The inclusion `ℤ[U] → ℤ[V]` is an equivalence for `F` (bijective on all `Ext^n(·, F)`) exactly
when all the relative groups `H^n(V, U) = Ext^n(ℤ[V]/ℤ[U], F)` vanish. -/
lemma relFreeAb.isCohomEquiv_iff_subsingleton_rel (U : Subfunctor V) :
    IsCohomEquiv F (freeAb.map U.ι) ↔ ∀ n : ℕ, Subsingleton (H (relFreeAb U) F n) :=
  isCohomEquiv_iff_subsingleton (S := ⟨freeAb.map U.ι, π U, (shortExact U).1⟩) (shortExact U).2

variable (v : V'' ⟶ V') (u : V' ⟶ V) (h : U'' ≤ U'.preimage v) (h' : U' ≤ U.preimage u)

/-- The quotient generator `mk U x` vanishes when `x ∈ U A`. -/
lemma relFreeAb.mk_eq_zero {A : C} {x : V.obj A} (hx : x ∈ U A) : mk U x = 0 :=
  (eq_zero_iff _).2 ⟨of ⟨x, hx⟩, rfl⟩

/-- The free abelian groups `ℤ[V(A)]` are flat, being free. -/
instance : HasFlatValues (freeAb V) := ⟨fun _ ↦ .of_linearEquiv (basis _).repr⟩

/-- The classes of the generators `[y]` generate `ℤ[V(A)] / ℤ[U(A)]`. -/
lemma relFreeAb.mem_of_mk_mem {A : C} (S : AddSubgroup (relFreeAb U A))
    (h_gen : ∀ y : V.obj A, mk U y ∈ S) :
    ∀ s : (relFreeAb U).obj A, s ∈ S := by
  rintro ⟨t⟩
  exact t.induction_on S.zero_mem h_gen (fun _ ↦ neg_mem) fun _ _ ↦ add_mem

/-- The groups `ℤ[V(A)]/ℤ[U(A)]` are flat: each is a direct summand of the free group `ℤ[V(A)]`. -/
instance : HasFlatValues (relFreeAb U) := by
  refine ⟨fun A ↦ ?_⟩
  -- The inclusion `ℤ[U A] → ℤ[V A]` has a retraction, so the quotient is a retract of `ℤ[V A]`.
  let incl : FreeAddCommGroup (U A) →ₗ[ℤ] FreeAddCommGroup (V A) := (map Subtype.val).toIntLinearMap
  let retr : FreeAddCommGroup (V A) →ₗ[ℤ] FreeAddCommGroup (U A) :=
    (lift (extend Subtype.val of 0)).toIntLinearMap
  have h_retr : retr ∘ₗ incl = LinearMap.id := (basis _).ext (by simp [basis, retr, incl])
  -- `s` is a section of the quotient map by the range of `incl`.
  obtain ⟨-, s, hs⟩ :=
    (incl.exact_map_mkQ_range.split_tfae'.out 2 1 rfl rfl).mp ⟨mk_surjective, retr, h_retr⟩
  exact .of_retract s _ hs

/-- For set-valued functors X, Y, the map ℤ[X × Y] → ℤ[X] ⊗ ℤ[Y] sending [(x, y)] to [x] ⊗ [y]. -/
def freeAb.prod (X Y : C ⥤ Type 1) : freeAb (X ⊗ Y : C ⥤ Type 1) ⟶ abTensor (freeAb X) (freeAb Y) :=
  desc (fun _ x ↦ FreeAddCommGroup.of x.1 ⊗ₜ FreeAddCommGroup.of x.2) fun _ _ _ _ ↦ rfl

/-- The map `ℤ[V × V'] → ℤ[V] ⊗ ℤ[V']`, `[(x, y)] ↦ [x] ⊗ [y]`, is an isomorphism. -/
instance : IsIso (freeAb.prod V V') := by
  refine (isoOfAppBijective _ fun A ↦ ?_).isIso_hom
  -- On each object the map sends the standard basis to the tensor product of the standard bases.
  -- `e : ℤ[V(A) × V'(A)] ≃ ℤ[V(A)] ⊗ ℤ[V'(A)]`; with its type written out, `aesop` no longer
  -- proves `he`.
  let e := (basis (V A × V' A)).repr.trans ((basis (V A)).tensorProduct (basis (V' A))).repr.symm
  have he : e.toAddMonoidHom = (freeAb.prod V V' A).hom := lift_ext _ _ (by aesop (add simp basis))
  have h_bij : Bijective e.toAddMonoidHom := e.bijective
  rwa [he] at h_bij

/-- Let u: V' → V, φ: ℤ[V'] → N and S ⊂ N(A) a subgroup containing φ[x] − φ[y] when u(x) = u(y)
and φ[x] when u(x) ∈ U(A). Then φ maps the kernel of ℤ[V'(A)] → ℤ[V(A)]/ℤ[U(A)] into S. -/
lemma relFreeAb.mem_of_map_eq_zero (φ : freeAb V' ⟶ N) {A : C} (S : AddSubgroup (N.obj A))
    (h_fib : ∀ x y : V'.obj A,
      u A x = u A y → φ A (FreeAddCommGroup.of x) - φ A (FreeAddCommGroup.of y) ∈ S)
    (h_over : ∀ x : V'.obj A, u A x ∈ U A → φ A (FreeAddCommGroup.of x) ∈ S)
    (t : (freeAb.obj V').obj A) (ht : (freeAb.map u ≫ π U) A t = 0) :
    φ A t ∈ S := by
  classical
  -- The map `x ↦ φ[x] mod S` is constant on the fibres of `u`, so it extends (by zero) to `V(A)`.
  -- The additive map `l` on `ℤ[V(A)]` so defined kills `ℤ[U(A)]`, where the image of `t` lies.
  let g : V' A → N A ⧸ S := fun x ↦ mk' S (φ A (of x))
  have hg : FactorsThrough g (u A) := fun x y hxy ↦ eq_iff_sub_mem.2 (h_fib x y hxy)
  let l : freeAb V A →+ N A ⧸ S := FreeAddCommGroup.lift (extend (u A) g 0)
  have h_fac : l.comp (freeAb.map u A).hom = (mk' S).comp (φ A).hom :=
    lift_ext _ _ fun x ↦ (lift_apply_of ..).trans (hg.extend_apply _ x)
  have h_kill : l.comp (freeAb.map U.ι A).hom = 0 := by
    refine lift_ext _ _ fun y ↦ (lift_apply_of _ y.val).trans ?_
    -- for `y` in `U(A)`, `l [y] = 0`: a preimage `x` of `y` under `u` has `u x ∈ U(A)`, and with no
    -- preimage `l [y] = 0` by definition
    refine dite_eq_right_iff.2 fun hx ↦ (eq_zero_iff _).2 (h_over _ ?_)
    rw [hx.choose_spec]
    exact y.property
  obtain ⟨s, hs⟩ : freeAb.map u A t ∈ (freeAb.map U.ι A).hom.range := (eq_zero_iff _).1 ht
  refine (eq_zero_iff _).1 ?_
  calc mk' S (φ A t) = l (freeAb.map u A t) := (DFunLike.congr_fun h_fac t).symm
    _ = l (freeAb.map U.ι A s) := congrArg l hs.symm
    _ = 0 := DFunLike.congr_fun h_kill s

/-! ### Locally zero functors, locally bijective maps and the transfer -/

/-- The zero section of N: the subfunctor c ↦ {0} of the set-valued functor underlying N. -/
def zeroSection (N : C ⥤ Ab) : Subfunctor (N ⋙ forget Ab) where
  obj _ := {0}
  map _ := OrderBot.bot_le (ker _)

/-- The subgroup of locally zero elements of N(A): the s such that the maps A → B killing s form
a subfunctor of h_A that is dense for F. -/
def locallyZero (F N : AbFunctor C) (A : C) : AddSubgroup (N.obj A) :=
  AddSubgroup.ofSub {s : N.obj A | IsCohomDense F ((zeroSection N).preimage (pointMap s))}
    -- `0` is locally zero: every map kills it.
    ⟨0, IsCohomDense.of_top_le fun _ _ _ ↦ map_zero (N.map _).hom⟩
    -- a difference dies where both sections die, and that intersection is dense
    fun _ hs _ ht ↦ (hs.inf ht).mono fun _ _ h_both ↦ (N.map _).hom.ker.add_mem h_both.1 (by aesop)

private noncomputable def abCokerIsoCokernel (α : M ⟶ N) : abCoker α ≅ cokernel α where
  hom := abCoker.desc (cokernel.π α) (cokernel.condition α)
  inv := cokernel.desc α (abCoker.π α) (by ext A x; exact (eq_zero_iff _).2 ⟨x, rfl⟩)
  hom_inv_id := (cancel_epi (abCoker.π α)).1
    (by rw [← Category.assoc]; exact (cokernel.π_desc ..).trans (Category.comp_id _).symm)
  inv_hom_id := coequalizer.hom_ext (by rw [Category.comp_id]; exact cokernel.π_desc_assoc ..)

private lemma isDenseFor_annihilator {A : C} {s : N.obj A} (hs : s ∈ locallyZero F N A) :
    (N.annihilatorSubfunctor.{1} s).IsDenseFor.{2} F :=
  have heq : N.annihilatorSubfunctor.{1} s = (zeroSection N).preimage (pointMap s) :=
    Subfunctor.ext (funext fun _ ↦ Set.ext fun _ ↦ Functor.mem_annihilatorSubfunctor_iff ..)
  heq ▸ (Subfunctor.isDenseFor_iff_forall_isExtEquivFor _).2 fun _ _ y ↦
    (isExtEquivFor_iff _).2 (hs.preimage y).isCohomEquiv

/-- If every section of N is locally zero for F (`New.Variety.locallyZero`), then Ext^n(N, F) = 0
for all n. -/
theorem cohomology_eq_zero_of_locallyZero {N : AbFunctor C}
    (h_zero : ∀ (A : C) (s : N.obj A), s ∈ locallyZero F N A) (n : ℕ) (x : H N F n) :
    x = 0 := by
  exact (subsingleton_ext_of_forall_isDenseFor_annihilatorSubfunctor.{2, 1}
    (fun A s ↦ isDenseFor_annihilator (h_zero A s)) n).elim x 0

/-- Let `α : M → N` be a map of functors from `C` to abelian groups. Call an element `s` of `M(c)`
locally zero for `F` if the maps `c → d` that kill `s` form a subfunctor of h_c that is dense for
`F`, meaning that its inclusion into h_c, pulled back along every point h_A → h_c, induces
bijections on all `Ext^n(−, F)`. If every section of the kernel of `α` is locally zero for `F`
(`h_ker`), and so is every section of its objectwise cokernel `abCoker α` (`h_coker`), then `α`
induces bijections on all `Ext^n(−, F)`. -/
lemma isCohomEquiv_of_locallyZero
    (h_ker : ∀ (c : C) (s : M.obj c), α c s = 0 → s ∈ locallyZero F M c)
    (h_coker : ∀ (c : C) (t : N.obj c), abCoker.π α c t ∈ locallyZero F (abCoker α) c) :
    IsCohomEquiv F α := by
  refine (isExtEquivFor_iff α).1 (isExtEquivFor_of_isDenseFor_annihilatorSubfunctor.{2, 1} α
    (fun d s ↦ (kernel.ι α).annihilatorSubfunctor_app_of_mono s ▸
      isDenseFor_annihilator (h_ker d _ (congrArg (·.app d s) (kernel.condition α)))) fun d s ↦ ?_)
  obtain ⟨t, ht⟩ : ∃ t, abCoker.π α d t = (abCokerIsoCokernel α).inv.app d s := mk_surjective _
  rw [← (abCokerIsoCokernel α).inv.annihilatorSubfunctor_app_of_mono s, ← ht]
  exact isDenseFor_annihilator (h_coker d t)

/-- `New.Variety.isCohomEquiv_of_locallyZero`, with its two hypotheses given as one conjunction. -/
lemma LocalIso.isCohomEquiv
    (h :
      (∀ (c : C) (s : M.obj c), α c s = 0 → s ∈ locallyZero F M c) ∧
      ∀ (c : C) (t : N.obj c), abCoker.π α c t ∈ locallyZero F (abCoker α) c) :
    IsCohomEquiv F α :=
  isCohomEquiv_of_locallyZero h.1 h.2

/-- The pairs `(w, w')` in a fibre of `p : V' → V` (points of `V' ×_V V'`) whose tuples `(f i w)ᵢ`
and `(f i w')ᵢ` agree up to a permutation of `ι`. -/
abbrev permutedPairs {ι : Type*} (f : ι → (V' ⟶ V'')) (p : V' ⟶ V) : Subfunctor (cech p 1) where
  obj (A : C) :=
    {x : (cech p 1).obj A | ∃ e : ι ≃ ι, ∀ i : ι, f i A (x.val 1) = f (e i) A (x.val 0)}
  -- the maps of `cech p 1` act on both points at once, so they keep the condition
  map := by
    delta cech
    aesop

/-- Transfer. Let `f i : V' → V''` (`i` in a finite type `ι`), `p : V' → V` and `p' : V'' → V`
satisfy `f i ≫ p' = p`. Then there are `Q` and `m : ℤ[V'] → Q`, `l : Q → ℤ[V]`, `ν : Q → ℤ[V'']`
with `m ≫ l = ℤ[p]`, `m ≫ ν = ∑ i, ℤ[f i]` and `ν ≫ ℤ[p'] = card ι • l`. Moreover `l` is an
equivalence for every `F` for which the image of `p` is dense in `V` and `permutedPairs f p` is
dense in `V' ×_V V'`. Here `permutedPairs f p` consists of the pairs `(w, w')` whose tuples
`(f i w)ᵢ` and `(f i w')ᵢ` agree up to a permutation of `ι`. -/
lemma exists_transfer_map {ι : Type*} [Fintype ι] {f : ι → (V' ⟶ V'')} {p : V' ⟶ V} {p' : V'' ⟶ V}
    (h : ∀ i : ι, f i ≫ p' = p) :
    ∃ (Q : AbFunctor C) (m : freeAb.obj V' ⟶ Q) (l : Q ⟶ freeAb.obj V) (ν : Q ⟶ freeAb.obj V''),
      m ≫ l = freeAb.map p ∧
      m ≫ ν = ∑ i : ι, freeAb.map (f i) ∧
      ν ≫ freeAb.map p' = card ι • l ∧
      ∀ F : AbFunctor C, IsCohomDense F (Subfunctor.range p) →
        IsCohomDense F (permutedPairs f p) → IsCohomEquiv F (N' := Q) l := by
  let Q := transferQuot f p; let m := transferProj f p; let l := transferDescent f p
  refine ⟨Q, m, l, transferNorm f p, transferProj_comp_transferDescent f p,
    transferProj_comp_transferNorm f p, transferNorm_comp_free f p h,
    fun F range_dense P_dense ↦ isCohomEquiv_of_locallyZero ?_ ?_⟩
  · -- The kernel of `l` is spanned by the `m ([x] - [y])` with `p x = p y`; these die on `P`.
    have diff_zero (c : C) (x y : V'.obj c) (hxy : p.app c x = p.app c y) :
        m.app c (of x) - m.app c (of y) ∈ locallyZero F Q c :=
      P_dense.of_preimage_le (pointMap ⟨![x, y], by simp_all⟩) fun _ g hs ↦
        (congrArg (Q.map g.down) (map_sub (m.app c).hom (of x) (of y)).symm).trans
          (transferProj_sub_map_eq_zero_of_mem_permutedPairs f p ⟨(x, y), hxy⟩ g.down
            ((mem_permutedPairs_iff f p _).2 hs))
    intro c s hs; obtain ⟨t, rfl⟩ := (epi_iff_surjective (m.app c)).1 inferInstance s
    exact relFreeAb.mem_of_map_eq_zero (U := ⊥) p m _ (diff_zero c) (by simp) t (congrArg _
      ((congrArg (·.app c t) (transferProj_comp_transferDescent f p)).symm.trans hs))
  · -- The cokernel of `l` is spanned by the classes `[y]`; these die on the image of `p`.
    have gen_zero (c : C) (y : V.obj c) : (abCoker.π l).app c (of y) ∈ locallyZero F _ c :=
      range_dense.of_preimage_le (pointMap y) fun _ _ hy ↦
        (eq_zero_iff _).2 (mem_range_transferDescent_of_mem_range f p hy)
    exact fun c t ↦ t.induction_on (zero_mem _) (gen_zero c) (fun _ ↦ neg_mem) fun _ _ ↦ add_mem

namespace relFreeAb

/-- For `u : V' → V` carrying `U'` into `U`, the induced morphism `ℤ[V']/ℤ[U'] → ℤ[V]/ℤ[U]`. -/
def map : relFreeAb U' ⟶ relFreeAb U :=
  abCoker.desc (freeAb.map u ≫ π U) (freeAb.hom_ext fun A x ↦ mk_eq_zero (U := U) (h' A x.property))

lemma π_map : π U' ≫ map u h' = freeAb.map u ≫ π U := rfl

@[simp]
lemma map_comp_map : map v h ≫ map u h' = map (v ≫ u) (by tauto) := hom_ext

private noncomputable abbrev relFreeIso (U : Subfunctor V) :
    relFreeAb U ≅ cokernel (Functor.whiskerRight U.ι AddCommGrpCat.free) := abCokerIsoCokernel _

private lemma relFreeIso_hom_comp :
    (relFreeIso U').hom ≫ U'.relativeFreeMap U u h' = map u h' ≫ (relFreeIso U).hom :=
  (cancel_epi (abCoker.π _)).1 (Subfunctor.π_comp_relativeFreeMap U' U u h')

/-- For a monomorphism u: V' → V and a subfunctor U ⊂ V, the natural maps form a short exact
sequence 0 → ℤ[V']/ℤ[u⁻¹U] → ℤ[V]/ℤ[U] → ℤ[V]/ℤ[u(V') ∪ U] → 0 of functors to abelian
groups. -/
lemma shortExact_triple (U : Subfunctor V) [Mono u] :
    ∃ w : map (U' := U.preimage u) u le_rfl ≫
        map (U' := U) (U := Subfunctor.range u ⊔ U) (𝟙 V) le_sup_right =
      (0 : relFreeAb (U.preimage u) ⟶ relFreeAb (Subfunctor.range u ⊔ U)),
      ShortExact ⟨map u le_rfl, map (𝟙 V) (U := Subfunctor.range u ⊔ U) le_sup_right, w⟩ := by
  refine ⟨hom_ext fun _ _ ↦ mk_eq_zero (by simp), ?_⟩
  exact shortExact_of_iso (isoMk (relFreeIso _) (relFreeIso U) (relFreeIso _)
    (relFreeIso_hom_comp u le_rfl) (relFreeIso_hom_comp (𝟙 V) le_sup_right)).symm
    (U.shortExact_relativeFreeMap u fun c ↦ (injective_of_mono (u.app c)).injOn)

/-- If U′ ≤ U are subfunctors of V and U′ is dense in U for F, then ℤ[V]/ℤ[U′] → ℤ[V]/ℤ[U] induces
bijections on Ext^n(·, F) for all n. -/
lemma isCohomEquiv_of_le {U' U : Subfunctor V} (h_le : U' ≤ U)
    (h_dense : IsCohomDense F (U'.preimage U.ι)) :
    IsCohomEquiv F (map (𝟙 V) h_le) := by
  -- By `shortExact_triple` for the inclusion of `U`, the kernel of the map is `ℤ[U] / ℤ[U']`, which
  -- is acyclic because `U'` is dense in `U`.
  have h_acyclic : ∀ n, Subsingleton (H (relFreeAb (U'.preimage U.ι)) F n) :=
    (isCohomEquiv_iff_subsingleton_rel _).1 h_dense.isCohomEquiv
  -- The third term of that sequence is `relFreeAb U`, since `U = range U.ι ⊔ U'` as `U' ≤ U`; every
  -- goal that `convert` and `congr` leave comes down to this identity and is closed by `simp_all`.
  convert isCohomEquiv_quotient_of_acyclic (shortExact_triple U.ι U').2
      fun n x ↦ (h_acyclic n).allEq x 0 <;> congr <;> simp_all

/-- Excision: let u : V′ → V be a monomorphism, U′ = u⁻¹U, and u(V′) ∪ U dense in V for the
coefficient F. Then ℤ[V′]/ℤ[U′] → ℤ[V]/ℤ[U] induces bijections on Ext^n(·, F) for all n. -/
lemma excision (h : IsCohomDense F (Subfunctor.range u ⊔ U)) [m : Mono u]
    (h_pre : U' = U.preimage u) :
    IsCohomEquiv F (map u h_pre.le) := by
  -- By `shortExact_triple` the cokernel of the map is `ℤ[V] / ℤ[u(V') ∪ U]`, which is acyclic by
  -- density.
  subst h_pre
  exact (isCohomEquiv_iff_subsingleton (shortExact_triple u U).2).2
    ((isCohomEquiv_iff_subsingleton_rel _).1 h.isCohomEquiv)

end relFreeAb

end New.Variety

end RelativeChains

/-! ## Gluing relative classes over a finite cover and products of pairs -/

namespace New.Variety

open CategoryTheory Limits ShortComplex Subfunctor CartesianMonoidalCategory

variable {C : Type _} [Category C]
  {V X : C ⥤ Type 1} (U : Subfunctor V) {A B : Subfunctor V} (h : A ≤ B)

/-- For subfunctors U and A ⊆ B of V, the map ℤ[A]/ℤ[U ∩ A] → ℤ[B]/ℤ[U ∩ B]. -/
abbrev relFreeAb.restrict : relFreeAb (U.preimage A.ι) ⟶ relFreeAb (U.preimage B.ι) :=
  map (homOfLe h) (id le_rfl)

/-- Inside `B`, the image of the inclusion of `A ⊓ B` is the preimage of `A`. -/
lemma range_homOfLe_eq_preimage_of_inf_eq {D : Subfunctor V} (hD : A ⊓ B = D) :
    range (homOfLe (hD.ge.trans inf_le_right)) = A.preimage B.ι := by
  subst D
  rw [range_homOfLe, inf_comm, preimage_ι_inf]

/-- For subfunctors `A`, `B` of `V` with `A ⊓ B = D`, the restriction and quotient maps form a short
exact sequence `0 → ℤ[D]/ℤ[U ∩ D] → ℤ[B]/ℤ[U ∩ B] → ℤ[B]/ℤ[(A ∪ U) ∩ B] → 0`. -/
lemma relFreeAb.shortExact_restrict_of_inf_eq {D : Subfunctor V} (hD : A ⊓ B = D) :
    ∃ w, ShortComplex.ShortExact ⟨restrict U (hD.ge.trans inf_le_right),
      map (𝟙 B.toFunctor) (U := A.preimage B.ι ⊔ U.preimage B.ι) le_sup_right, w⟩ := by
  -- This is `shortExact_triple` for the inclusion of `D` in `B`, whose image is `A ∩ B`.
  rw [← range_homOfLe_eq_preimage_of_inf_eq hD]
  exact shortExact_triple ..

/-- Gluing on the union of the `W i`. Let `S` be a set of subfunctors of `V`, closed under
intersection, whose members `A` have `H^n(A, U ∩ A) = 0` for `n < d`, and let the `W i` lie in `S`.
On the union `⨆ i, W i`: a class of degree `n ≤ d` that restricts to zero on every `W i` is zero;
and classes `x i` in `H^d(W i, U ∩ W i)` that agree on the intersections `W i ⊓ W j` are the
restrictions of one class. -/
lemma relFreeAb.eq_zero_and_exists_glued_of_iSup {F : AbFunctor C} {d : ℕ}
    (S : Set (Subfunctor V)) (hS : InfClosed S)
    (h_vanish : ∀ A ∈ S, ∀ n < d, Subsingleton (H (relFreeAb (U.preimage A.ι)) F n)) {r : ℕ}
    (W : Fin r → Subfunctor V) (hW : ∀ i : Fin r, W i ∈ S)
    (x : ∀ i : Fin r, H (relFreeAb (U.preimage (W i).ι)) F d)
    (hx : ∀ i j : Fin r,
      H.map F (restrict U inf_le_left) d (x i) = H.map F (restrict U inf_le_right) d (x j)) :
    (∀ n ≤ d, ∀ {z : H (relFreeAb (U.preimage (iSup W).ι)) F n},
      (∀ i : Fin r, H.map F (restrict U (le_iSup W i)) n z = 0) → z = 0) ∧
    ∃ y : H (relFreeAb (U.preimage (iSup W).ι)) F d,
      ∀ i : Fin r, H.map F (restrict U (le_iSup W i)) d y = x i := by
  let Q : Subfunctor V ⥤ AbFunctor C := ⟨fun W ↦ relFreeAb (U.preimage W.ι),
    fun f ↦ restrict U (leOfHom f), fun _ ↦ hom_ext, fun _ _ ↦ hom_ext⟩
  let e : Q ≅ U.relFreeInter :=
    NatIso.ofComponents (fun W ↦ relFreeIso (U.preimage W.ι)) fun _ ↦ (relFreeIso_hom_comp ..).symm
  have hmv (A B : Subfunctor V) : (Q.commSq_map_homOfLE_inf_sup A B).shortComplex.ShortExact :=
    shortExact_of_iso (isoMk (e.app _) (biprod.mapIso (e.app A) (e.app B)) (e.app _)
      (by apply biprod.hom_ext <;> simp [CommSq.shortComplex, Q, e, relFreeIso_hom_comp])
      (by apply biprod.hom_ext' <;> simp [CommSq.shortComplex, Q, e, relFreeIso_hom_comp])).symm
      (U.shortExact_relFreeInter_mayerVietoris A B)
  obtain ⟨huniq, y, hy⟩ := Q.eq_and_exists_gluing_finset_sup (U.isZero_relFreeInter_bot.of_iso
    (e.app ⊥)) hmv S hS h_vanish Finset.univ W (fun i _ ↦ hW i) x fun i _ j _ ↦ hx i j
  have h := Finset.sup_univ_eq_iSup W
  refine ⟨fun n hn z hz ↦ ?_, H.map F (restrict U h.ge) d y, fun i ↦ by
    rw [← H.map_comp, map_comp_map]; exact hy i (Finset.mem_univ i)⟩
  have h0 : H.map F (restrict U h.le) n z = 0 := huniq n hn fun i _ ↦
    (H.map_comp ..).symm.trans <| by rw [map_comp_map, Abelian.Ext.comp_zero]; exact hz i
  rw [← H.map_id z, (hom_ext : 𝟙 _ = restrict U h.ge ≫ restrict U h.le), H.map_comp, h0, map_zero]

/-- Let `S` be a set of subfunctors of `V`, closed under intersection, whose members `A` have
`H^n(A, U ∩ A) = 0` for `n < d`. Let finitely many `W i` lie in `S`, with the union of `U` and the
`W i` dense for `F`. Then classes `x i` in `H^d(W i, U ∩ W i)` that agree on the intersections
`W i ⊓ W j` are the restrictions of one class in `H^d(V, U)`. -/
lemma relFreeAb.exists_glued_class {r : ℕ} {F : AbFunctor C} {d : ℕ} (S : Set (Subfunctor V))
    (hS : InfClosed S)
    (h_vanish : ∀ A ∈ S, ∀ n < d, Subsingleton (H (relFreeAb (U.preimage A.ι)) F n))
    (W : Fin r → Subfunctor V) (hW : ∀ i : Fin r, W i ∈ S) (hd : IsCohomDense F (iSup W ⊔ U))
    (x : ∀ i : Fin r, H (relFreeAb (U.preimage (W i).ι)) F d)
    (hx : ∀ i j : Fin r,
      H.map F (restrict U inf_le_left) d (x i) = H.map F (restrict U inf_le_right) d (x j)) :
    ∃ y : H (relFreeAb U) F d, ∀ i : Fin r, H.map F (map (W i).ι le_rfl) d y = x i := by
  -- The classes glue on the union of the `W i`; excision and the density `hd` pass from the union
  -- to `V`.
  obtain ⟨-, z, hz⟩ := eq_zero_and_exists_glued_of_iSup U S hS h_vanish W hW x hx
  have h_dense : IsCohomDense F (Subfunctor.range (iSup W).ι ⊔ U) := by simpa using hd
  obtain ⟨y, rfl⟩ := (excision (iSup W).ι (U := U) h_dense rfl d).surjective z
  exact ⟨y, fun i ↦ by simpa [← H.map_comp] using hz i⟩

/-- For `U ⊆ V` and `W ⊆ X`, the map `ℤ[V × X] / ℤ[U × X ∪ V × W] → ℤ[V] / ℤ[U] ⊗ ℤ[X] / ℤ[W]` that
sends `[(v, w)]` to `[v] ⊗ [w]`. -/
def relFreeAb.prod (W : Subfunctor X) :
    relFreeAb (U.preimage (fst V X) ⊔ Subfunctor.preimage W (snd V X)) ⟶
      (abTensor.obj (relFreeAb U)).obj (relFreeAb W) :=
  abCoker.desc
      (freeAb.prod V X ≫
        (abTensor.map (π U)).app (freeAb.obj X) ≫ (abTensor.obj (relFreeAb U)).map (π W)) <| by
    -- a pair with first entry in `U` or second entry in `W` has a zero factor
    refine freeAb.hom_ext fun A ⟨⟨v, w⟩, hx⟩ ↦ ?_
    change mk U v ⊗ₜ mk W w = 0
    obtain h | h : v ∈ U.obj A ∨ w ∈ W.obj A := hx <;> simp [mk_eq_zero h]

end New.Variety
