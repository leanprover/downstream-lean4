module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives -- shake: keep (needed public by an exposed definition)
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import TauCeti.Algebra.Exact.LongSequence
import TauCeti.Algebra.Homology.Ext.EquivFor
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Basic
import TauCeti.Logic.Function.BijectiveUpTo
public import Lib.Cohomology.Etale.Basic

/-!
# Long exact sequences, four and five lemmas, and Ext with disjoint unions and products

Long exact sequences of abelian groups are packaged as a structure, so that diagram chases, among
them the four and five lemmas, are proved once for all cohomology sequences. In the category
`New.Variety.AbFunctor C` of functors from `C` to abelian groups, with `New.Variety.H N F n`
denoting Ext^n(N, F), short exact sequences in either variable give long exact Ext sequences, and
comparison maps give morphisms between them.

## Main definitions and results

* `New.Variety.LongExactSeq`, `New.Variety.LongExactSeq.Hom`: the sequences and their morphisms.
* `New.Variety.LongExactSeq.Hom.four_lemma` (four lemma) and
  `New.Variety.LongExactSeq.Hom.five_lemma` (five lemma).
* `New.Variety.LongExactSeq.contravariant`, `New.Variety.LongExactSeq.covariant`: the long exact Ext
  sequences of a short exact sequence in the first and in the second variable;
  `New.Variety.Comparison.pull_hom_contravariant` and `New.Variety.Comparison.pull_hom_covariant`
  say that comparison maps give morphisms between them.
* `New.Variety.isCohomEquiv_iff_subsingleton`: in a short exact sequence 0 → X₁ → X₂ → X₃ → 0, the
  map X₁ → X₂ is an equivalence for F iff the quotient X₃ has no cohomology with values in F.
* `New.Variety.H.sigma_bijective`: the cohomology `New.Variety.H (freeAb.obj Y) F n` of a disjoint
  union `Y = New.Variety.sigma X` of set-valued functors is the product of the cohomology groups of
  the `X i`, by pull-back (`New.Variety.H.map`) along the inclusions.
* `New.Variety.H.pi_bijective`: the map Ext^n(N, ∏ F_i) → ∏ Ext^n(N, F_i) is bijective, for the
  objectwise product `New.Variety.piAbFunctor`.

Notions from other files:
* `New.Variety.IsCohomEquiv`: α: N' → N is an equivalence for F: the pull-back
  Ext^n(N,F) → Ext^n(N',F) is bijective for every n; `New.Variety.AllBijective f` says that every
  map f n is bijective.
-/

@[expose] public section

/-!
## Long exact sequences, their morphisms and their rotation

* `New.Variety.LongExactSeq.rotate`: the same sequence with a `0` put in front, so that the terms
  `C (n - 1)`, `A n`, `B n` take the three places; a statement about one place then applies to the
  other two. `New.Variety.LongExactSeq.Hom.rotate` does the same for a morphism of sequences.
-/

section LongExactSeq

open Function

namespace New.Variety

/-- A long exact sequence of abelian groups 0 → A⁰ → B⁰ → C⁰ → A¹ → B¹ → C¹ → ⋯. -/
structure LongExactSeq.{u} where
  /-- The first terms A n of the sequence, the middle terms B n and the third terms C n. -/
  {A B C : ℕ → Ab.{u}}
  /-- The maps A n → B n. -/
  f (n : ℕ) : A n →+ B n
  /-- The maps B n → C n. -/
  g (n : ℕ) : B n →+ C n
  /-- The connecting maps C n → A (n + 1). -/
  δ (n : ℕ) : C n →+ A (n + 1)
  /-- Exactness at A 0: the first map A 0 → B 0 is injective. -/
  injective_f : Injective (f 0)
  /-- Exactness at B n. -/
  exact_f_g (n : ℕ) : Exact (f n) (g n)
  /-- Exactness at C n. -/
  exact_g_delta (n : ℕ) : Exact (g n) (δ n)
  /-- Exactness at A (n + 1). -/
  exact_delta_f (n : ℕ) : Exact (δ n) (f (n + 1))

namespace LongExactSeq

/-- Given additive maps a n, b n, c n on the terms of long exact sequences L and L', the statement
that they form a morphism L → L', that is commute with the maps f, g and the connecting maps δ. -/
structure Hom (L L' : LongExactSeq) (a : ∀ n : ℕ, L.A n →+ L'.A n)
    (b : ∀ n : ℕ, L.B n →+ L'.B n) (c : ∀ n : ℕ, L.C n →+ L'.C n) where
  /-- The square formed by a n, b n and the maps A n → B n commutes. -/
  comm_f (n : ℕ) (x : L.A n) : b n (L.f n x) = L'.f n (a n x)
  /-- The square formed by b n, c n and the maps B n → C n commutes. -/
  comm_g (n : ℕ) (x : L.B n) : c n (L.g n x) = L'.g n (b n x)
  /-- The square formed by c n, a (n + 1) and the connecting maps C n → A (n + 1) commutes. -/
  comm_delta (n : ℕ) (x : L.C n) : a (n + 1) (L.δ n x) = L'.δ n (c n x)

/-- The sequence L moved by one place, 0 → 0 → A⁰ → B⁰ → C⁰ → ⋯: its terms in degree n are
C^(n-1), Aⁿ, Bⁿ, with C^(-1) = 0. -/
abbrev rotate (L : LongExactSeq) : LongExactSeq where
  A
    | 0 => AddCommGrpCat.of PUnit
    | n + 1 => L.C n
  B := L.A
  C := L.B
  f
    | 0 => 0
    | n + 1 => L.δ n
  g := L.f
  δ := L.g
  injective_f := fun x y _ ↦ (rfl : x = y) -- the group in degree `0` is `PUnit`
  exact_f_g
    -- exactness of `0 → L.A 0 → L.B 0` is the injectivity of `L.f 0`
    | 0 => by simp [Exact, ← L.injective_f.eq_iff, eq_comm]
    | n + 1 => L.exact_delta_f n
  exact_g_delta := L.exact_f_g
  exact_delta_f := L.exact_g_delta

/-- Maps cₙ : Cⁿ → C'ⁿ between the third terms of L and L' give maps between the first terms of the
rotated sequences: the zero map in degree 0 and cₙ in degree n + 1. -/
def rotateMap {L L' : LongExactSeq} (c : (n : ℕ) → L.C n →+ L'.C n) :
    (n : ℕ) → L.rotate.A n →+ L'.rotate.A n
  | 0 => 0
  | n + 1 => c n

/-- A morphism (a, b, c) of long exact sequences L → L' gives one between the rotated sequences,
whose components are `rotateMap c` = (0, c₀, c₁, …), a and b. -/
lemma Hom.rotate {L L' : LongExactSeq} {a : (n : ℕ) → L.A n →+ L'.A n}
    {b : (n : ℕ) → L.B n →+ L'.B n} {c : (n : ℕ) → L.C n →+ L'.C n} (h : Hom L L' a b c) :
    L.rotate.Hom L'.rotate (rotateMap c) a b where
  comm_f
    | 0, _ => map_zero (a 0) -- in degree `0` both maps `f` are zero
    | n + 1, x => h.comm_delta n x
  comm_g := h.comm_f
  comm_delta := h.comm_g

end LongExactSeq

end New.Variety

end LongExactSeq

/-!
## Four and five lemmas and the long exact Ext sequences
-/

namespace New.Variety

open CategoryTheory Abelian.Ext Function LongExactSeq H ShortComplex

variable {A B A' B' : ℕ → Type*} (f : ∀ n : ℕ, A n → B n) {r : ℕ}
  {C C' : Type 1} [Category C] [Category C']
  {F N : AbFunctor C} {F' : AbFunctor C'} {n : ℕ} {N' : AbFunctor C'} {L : LongExactSeq}
  {L' : LongExactSeq} {S : ShortComplex (AbFunctor C)} {S' : ShortComplex (AbFunctor C')}
  {a : (n : ℕ) → L.A n →+ L'.A n} {b : (n : ℕ) → L.B n →+ L'.B n} {c : (n : ℕ) → L.C n →+ L'.C n}

/-! ### Bijectivity up to a given place and bijective sides of a square -/

/-- For maps f_n: A_n → B_n, the first r of the conditions: f₀ injective, f₀ surjective, f₁
injective, f₁ surjective, and so on. -/
def BijectiveUpTo (r : ℕ) : Prop :=
  ∀ n : ℕ, (2 * n < r → Function.Injective (f n)) ∧ (2 * n + 1 < r → Surjective (f n))

variable {f}

/-- A sequence bijective up to `r` is injective at degree `n` when `2 * n < r`. -/
lemma BijectiveUpTo.injective (h : BijectiveUpTo f r) (hn : 2 * n < r) : Function.Injective (f n) :=
  (h n).1 hn

/-- A sequence bijective up to `r` is surjective at degree `n` when `2 * n + 1 < r`. -/
lemma BijectiveUpTo.surjective (h : BijectiveUpTo f r) (hn : 2 * n + 1 < r) : Surjective (f n) :=
  (h n).2 hn

/-- Global bijectivity is equivalent to bijectivity up to all stages `r`. -/
lemma allBijective_iff_forall_bijectiveUpTo : AllBijective f ↔ ∀ r : ℕ, BijectiveUpTo f r :=
  TauCeti.forall_bijective_iff_forall_bijectiveUpTo.trans <|
    forall_congr' fun _ ↦ TauCeti.bijectiveUpTo_def

/-- If bijections a_n: A_n → A'_n and b_n: B_n → B'_n carry the maps f_n to the maps g_n, then f
satisfies the first r conditions of `BijectiveUpTo` (f₀ injective, f₀ surjective, f₁ injective, …)
exactly when g does. -/
lemma BijectiveUpTo.congr {g : ∀ n : ℕ, A' n → B' n} {a : (i : ℕ) → A i → A' i}
    {b : (i : ℕ) → B i → B' i} (ha : AllBijective a) (hb : AllBijective b)
    (h_sq : ∀ (n : ℕ) (x : A n), b n (f n x) = g n (a n x)) :
    BijectiveUpTo f r ↔ BijectiveUpTo g r := by
  refine forall_congr' fun n ↦ ?_
  have h_comm : b n ∘ f n = g n ∘ a n := funext (h_sq n)
  rw [← (hb n).injective.of_comp_iff, ← Surjective.of_comp_iff' (hb n), h_comm,
    Injective.of_comp_iff' _ (ha n), Surjective.of_comp_iff _ (ha n).surjective]

/-- In a commutative square with two opposite sides bijective, one of the other two sides is
bijective iff the other is. -/
lemma Comparison.bijective_iff_of_comm_sq {A B A' B' : Sort*} {f : A → B} {f' : A' → B'}
    {g : A → A'} {g' : B → B'} (h_comm : ∀ x : A, f' (g x) = g' (f x)) (hg : Bijective g)
    (hg' : Bijective g') : Bijective f ↔ Bijective f' := by
  rw [← hg.of_comp_iff f', show f' ∘ g = g' ∘ f from funext h_comm, hg'.of_comp_iff']

namespace LongExactSeq

private def toTauCeti.{u} (L : LongExactSeq.{u}) : TauCeti.LongExactSeq.{u} :=
  ⟨fun n ↦ L.A n, fun n ↦ L.B n, fun n ↦ L.C n, L.f, L.g, L.δ, L.injective_f, L.exact_f_g,
    L.exact_g_delta, L.exact_delta_f⟩

/-! ### The long exact Ext sequences and the diagram chases -/

lemma exact_of_shortComplex_exact {S : ShortComplex Ab} (hS : S.Exact) : Function.Exact S.f S.g :=
  S.ab_exact_iff_function_exact.1 hS

/-- For 0 → S₁ → S₂ → S₃ → 0 short exact, the long exact sequence Ext^n(S₃,F) → Ext^n(S₂,F) →
Ext^n(S₁,F) → Ext^{n+1}(S₃,F) of abelian groups. -/
noncomputable def contravariant (hS : S.ShortExact) (F : AbFunctor C) : LongExactSeq :=
  -- The groups `H S.X₃ F n`, `H S.X₂ F n`, `H S.X₁ F n` and the connecting map, composition with
  -- `hS.extClass`, are read off the exactness statements; `f` and `g` are then named as pull-backs.
  { mk _ _ _
    (injective_f := fun _ _ h ↦ by exact precomp_mk₀_injective_of_epi F S.g (hg := hS.epi_g) h)
    (exact_f_g := fun n ↦ exact_of_shortComplex_exact (contravariant_sequence_exact₂' hS F n))
    (exact_g_delta :=
      fun n ↦ exact_of_shortComplex_exact (contravariant_sequence_exact₁' hS F n (n + 1) (by lia)))
    (exact_delta_f := fun _ ↦ exact_of_shortComplex_exact (contravariant_sequence_exact₃' ..)) with
    f := H.map F S.g
    g := H.map F S.f }

/-- For 0 → S₁ → S₂ → S₃ → 0 short exact, the long exact sequence Ext^n(N,S₁) → Ext^n(N,S₂) →
Ext^n(N,S₃) → Ext^{n+1}(N,S₁) of abelian groups. -/
noncomputable def covariant (hS : S.ShortExact) (N : AbFunctor C) : LongExactSeq :=
  -- The groups `H N S.X₁ n`, `H N S.X₂ n`, `H N S.X₃ n` and the maps, composition with `S.f`, `S.g`
  -- and `hS.extClass`, are read off the exactness statements.
  mk _ _ _
    (injective_f := fun _ _ h ↦ by exact postcomp_mk₀_injective_of_mono N S.f (hf := hS.mono_f) h)
    (exact_f_g := fun n ↦ exact_of_shortComplex_exact (covariant_sequence_exact₂' N hS n))
    (exact_g_delta :=
      fun n ↦ exact_of_shortComplex_exact (covariant_sequence_exact₃' N hS n (n + 1) rfl))
    (exact_delta_f := fun _ ↦ exact_of_shortComplex_exact (covariant_sequence_exact₁' ..))

namespace Hom

private lemma toTauCeti (h : Hom L L' a b c) : L.toTauCeti.IsHom L'.toTauCeti a b c :=
  ⟨h.comm_f, h.comm_g, h.comm_delta⟩

/-- Let (a i, b i, c i) be morphisms from the long exact sequence L to the sequences L' i. If the
connecting maps δ out of degree n are onto in L and in all L' i, and the maps x ↦ (b i n x)ᵢ and
x ↦ (c i n x)ᵢ into the products are bijective, then so is x ↦ (a i (n + 1) x)ᵢ. -/
lemma bijective_succ_family {ι : Type*} {L' : ι → LongExactSeq}
    {a : (i : ι) → (n : ℕ) → L.A n →+ (L' i).A n} {b : (i : ι) → (n : ℕ) → L.B n →+ (L' i).B n}
    {c : (i : ι) → (n : ℕ) → L.C n →+ (L' i).C n} (hom : ∀ i : ι, Hom L (L' i) (a i) (b i) (c i))
    (hb : Bijective (swap fun (i : ι) (x : L.B n) ↦ b i n x))
    (hc : Bijective (swap fun (i : ι) (x : L.C n) ↦ c i n x)) (hδ : Surjective (L.δ n))
    (hδ' : ∀ i : ι, Surjective ((L' i).δ n)) :
    Bijective (swap fun (i : ι) (x : L.A n.succ) ↦ a i n.succ x) :=
  TauCeti.LongExactSeq.IsHom.bijective_succ_family
    (fun i ↦ (hom i).toTauCeti) hb.surjective hc hδ hδ'

/-- The injectivity chase for a morphism (a, b, c) from a long exact sequence L to a second one L':
if a is onto and b is injective in degree n, then an element of the third term Cⁿ of L that is
killed by c and by the connecting map δ is zero. -/
lemma eq_zero_of_delta_eq_zero (h : LongExactSeq.Hom L L' a b c) (ha : Surjective (a n))
    (hb : Function.Injective (b n)) (x : L.C n) (hc : c n x = 0) (hδ : L.δ n x = 0) : x = 0 := by
  -- `x = g z`; then `b z = f' (a w) = b (f w)`, so `z = f w` and `x = g (f w) = 0`
  obtain ⟨z, rfl⟩ : ∃ z : L.B n, L.g n z = x := (L.exact_g_delta n x).1 hδ
  have hgbz : L'.g n (b n z) = 0 := by rw [← h.comm_g, hc]
  obtain ⟨w', hw'⟩ : ∃ w' : L'.A n, L'.f n w' = b n z := (L'.exact_f_g n (b n z)).1 hgbz
  obtain ⟨w, rfl⟩ : ∃ w : L.A n, a n w = w' := ha w'
  have hzw : L.f n w = z := hb (by rw [h.comm_f, hw'])
  rw [← hzw, (L.exact_f_g n).apply_apply_eq_zero]

/-- For a morphism (a, b, c) from a long exact sequence L to a second one L', with maps f' : A' → B'
and g' : B' → C': if a is injective in degree n + 1 and `c x = g' y`, then `x = g z` for some z
such that `y - b z` lies in the image of f'. -/
lemma exists_preimage_mod_f (h : LongExactSeq.Hom L L' a b c)
    (ha_inj : Function.Injective (a n.succ)) (y : L'.B n) (x : L.C n) (hxy : c n x = L'.g n y) :
    ∃ z : L.B n, (∃ w : L'.A n, y = b n z + L'.f n w) ∧ L.g n z = x := by
  -- `a (δ x) = δ' (g' y) = 0`, so `δ x = 0` and `x = g z`; then `g'` kills `y - b z`
  have hδ : L.δ n x = 0 := (map_eq_zero_iff _ ha_inj).1 <| by
    rw [h.comm_delta, hxy, (L'.exact_g_delta n).apply_apply_eq_zero]
  obtain ⟨z, hz⟩ := (L.exact_g_delta n x).1 hδ
  obtain ⟨w, hw⟩ := (L'.exact_f_g n (y - b n z)).1 (by rw [map_sub, ← h.comm_g, hz, hxy, sub_self])
  exact ⟨z, ⟨w, by rw [hw, add_sub_cancel]⟩, hz⟩

/-- The surjectivity chase for a morphism h = (a, b, c) of long exact sequences L → L': if a is onto
in degree n and injective in degree n + 1, and `c x = g' y`, then some z has `b z = y` and
`g z = x`. -/
lemma exists_preimage (h : Hom L L' a b c) (ha : Surjective (a n))
    (ha_inj : Function.Injective (a n.succ)) (y : L'.B n) (x : L.C n) (hxy : c n x = L'.g n y) :
    ∃ z : L.B n, b n z = y ∧ L.g n z = x := by
  obtain ⟨z, ⟨w', hy⟩, hz⟩ := h.exists_preimage_mod_f ha_inj y x hxy
  -- lift the correction term along a and add its image to z
  obtain ⟨w, hw⟩ := ha w'
  exact ⟨z + L.f n w, by simp [h.comm_f, hw, hy], by simp [hz, (L.exact_f_g n).apply_apply_eq_zero]⟩

/-- For maps c m : C m → C' m, the component in degree n of `rotateMap c` (c m for n = m + 1, a map
between zero groups for n = 0) is injective if c m is so for n = m + 1. -/
lemma rotateMap_injective (c : (m : ℕ) → L.C m →+ L'.C m)
    (hc : ∀ m : ℕ, n = m + 1 → Function.Injective (c m)) : Function.Injective (rotateMap c n) := by
  cases n with
  | zero => exact fun (x y : PUnit) _ ↦ Subsingleton.elim x y
  | succ m => exact hc m rfl

/-- For maps c m : C m → C' m, the component in degree n of `rotateMap c` (c m for n = m + 1, a map
between zero groups for n = 0) is surjective if c m is so for n = m + 1. -/
lemma rotateMap_surjective (c : (m : ℕ) → L.C m →+ L'.C m)
    (hc : ∀ m : ℕ, n = m + 1 → Surjective (c m)) : Surjective (rotateMap c n) := by
  cases n with
  | zero => exact fun (y : PUnit) ↦ ⟨0, Subsingleton.elim (α := PUnit) _ y⟩
  | succ m => exact hc m rfl

/-- Four lemma for a morphism h = (a, b, c) from L to L', long exact sequences
0 → A⁰ → B⁰ → C⁰ → A¹ → ⋯: if b satisfies the first r of the conditions "injective in degree 0,
surjective in degree 0, injective in degree 1, …" (`BijectiveUpTo`) and c the first r − 1, then a
satisfies the first r. -/
lemma four_lemma (h : Hom L L' a b c) (hb : BijectiveUpTo (fun n : ℕ ↦ b n) r)
    (hc : BijectiveUpTo (fun n : ℕ ↦ c n) (r - 1)) :
    BijectiveUpTo (fun n : ℕ ↦ a n) r :=
  TauCeti.bijectiveUpTo_def.mp <|
    h.toTauCeti.four_lemma (TauCeti.bijectiveUpTo_def.mpr hb) (TauCeti.bijectiveUpTo_def.mpr hc)

/-- Five lemma for the morphism h = (a, b, c) from the long exact sequence L to L': if c is
bijective in all degrees (`AllBijective`), then b is bijective in all degrees exactly when a is. -/
lemma five_lemma (h : Hom L L' a b c) (hc : AllBijective fun n : ℕ ↦ c n) :
    (AllBijective fun n : ℕ ↦ b n) ↔ AllBijective fun n : ℕ ↦ a n :=
  h.toTauCeti.five_lemma hc

end Hom

end LongExactSeq

/-- In a long exact sequence, if all maps g : B m → C m with m < n are surjective, then
f : A n → B n is injective. -/
lemma LongExactSeq.f_injective_of_g_surjective (L : LongExactSeq)
    (hg : ∀ m : ℕ, m < n → Surjective (L.g m)) : Function.Injective (L.f n) := by
  cases n with
  | zero => exact L.injective_f
  | succ m =>
    -- the kernel of `f` is the image of `δ`, which vanishes as `g` is onto
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := (L.exact_delta_f m x).1 hx
    exact (L.exact_g_delta m y).2 (hg m m.lt_succ_self y)

/-- The comparison map of c = (φ, β), with φ = c.functor : C' ⥤ C and β = c.coeffHom : φ ⋙ F → F',
along α: N' → N∘φ sends a class x to α · (x∘φ) · β, where · is the composition of Ext classes and
x∘φ is the restriction of x along φ. -/
lemma Comparison.pull_apply (c : Comparison F F') (α : N' ⟶ c.functor ⋙ N) (x : H N F n) :
    c.pull α n x = (mk₀ α).comp
      ((x.mapExactFunctor (C := AbFunctor C) (D := AbFunctor C') (restrictAlong c.functor)).comp
        (mk₀ c.coeffHom) (add_zero n))
        (zero_add n) :=
  rfl

/-- Let c = (φ, β) be a comparison from F on C to F' on C', that is φ : C' ⥤ C and β : φ ⋙ F → F',
and let τ be a morphism from S' to the restriction of S along φ, for short exact complexes S and
S'. Then the maps c.pull τᵢ (restrict along φ, push by β, pull back by τᵢ) form a morphism from
the contravariant Ext sequence of (S, F) to that of (S', F'). -/
lemma Comparison.pull_hom_contravariant (hS : S.ShortExact) (hS' : S'.ShortExact)
    (c : Comparison F F') (τ : S' ⟶ S.map (restrictAlong c.functor)) :
    (contravariant hS F).Hom (contravariant hS' F') (c.pull τ.τ₃) (c.pull τ.τ₂) (c.pull τ.τ₁) := by
  constructor
  · exact fun n x ↦ (map_pull_eq_pull_map (c := c) (α := S.g) τ.comm₂₃.symm n x).symm
  · exact fun n x ↦ (map_pull_eq_pull_map (c := c) (α := S.f) τ.comm₁₂.symm n x).symm
  · -- the extension class is natural
    intro n (x : H S.X₁ F n)
    change c.pull (N := S.X₃) τ.τ₃ (n + 1) (hS.extClass.precomp F (add_comm 1 n) x) =
      hS'.extClass.precomp F' (add_comm 1 n) (c.pull (N := S.X₁) τ.τ₁ n x)
    rw [pull_apply, pull_apply]
    simp [mapExactFunctor_comp, mapExactFunctor_extClass,
      ← comp_assoc (h₁₂ := zero_add 1), add_comm, ← hS'.extClass_naturality]

/-- For short exact complexes S and S', a morphism τ from the restriction of S along φ to S' and a
map α : N' → N ∘ φ give a morphism from the covariant Ext sequence of (N, S) to that of (N', S').
Its components are the maps pull ⟨φ, τᵢ⟩ α: restrict along φ, push by τᵢ and pull back by α. -/
lemma Comparison.pull_hom_covariant (hS : S.ShortExact) (hS' : S'.ShortExact) {φ : C' ⥤ C}
    (τ : S.map (restrictAlong φ) ⟶ S') (α : N' ⟶ φ ⋙ N) :
    LongExactSeq.Hom (LongExactSeq.covariant hS N) (LongExactSeq.covariant hS' N')
      (pull ⟨φ, τ.τ₁⟩ α) (pull ⟨φ, τ.τ₂⟩ α) (pull ⟨φ, τ.τ₃⟩ α) := by
  refine ⟨fun _ x ↦ pull_push ⟨φ, τ.τ₁⟩ τ.τ₂ S.f S'.f τ.comm₁₂.symm α x,
    fun _ x ↦ pull_push ⟨φ, τ.τ₂⟩ τ.τ₃ S.g S'.g τ.comm₂₃.symm α x, fun n (x : H N S.X₃ n) ↦ ?_⟩
  -- the extension class is natural
  change pull (N := N) ⟨φ, τ.τ₁⟩ α (n + 1) (hS.extClass.postcomp N rfl x) =
    hS'.extClass.postcomp N' rfl (pull ⟨φ, τ.τ₃⟩ α n x)
  rw [pull_apply, pull_apply]
  simp [mapExactFunctor_comp, mapExactFunctor_extClass, comp_assoc (h₂₃ := rfl),
    ShortExact.extClass_naturality (h₂ := hS')]

/-- For 0 → X₁ → X₂ → X₃ → 0 short exact, X₁ → X₂ induces bijections on Extⁿ(-, F) for all n (it is
a cohomological equivalence for F) exactly when Extⁿ(X₃, F) = 0 for all n. -/
lemma isCohomEquiv_iff_subsingleton (hS : S.ShortExact) :
    IsCohomEquiv F S.f ↔ ∀ n : ℕ, Subsingleton (H S.X₃ F n) :=
  (isExtEquivFor_iff S.f).symm.trans (isExtEquivFor_iff_of_shortExact hS)

/-- For a short exact sequence 0 → X₁ → X₂ → X₃ → 0 of functors with Extⁿ(X₁,F) = 0 for all n,
the pull-back Extⁿ(X₃,F) → Extⁿ(X₂,F) is bijective for all n. -/
lemma isCohomEquiv_quotient_of_acyclic (hS : S.ShortExact)
    (hX₁ : ∀ (n : ℕ) (x : H S.X₁ F n), x = 0) : IsCohomEquiv F S.g :=
  (isExtEquivFor_iff S.g).mp <|
    isExtEquivFor_g_of_shortExact hS fun n ↦ subsingleton_of_forall_eq 0 (hX₁ n)

end New.Variety

/-! ## Cohomology of disjoint unions -/

section DisjointUnions

open CategoryTheory Function New.Variety

/-- Let Y = `New.Variety.sigma X` be the disjoint union of a family of set-valued functors X_i.
Write ℤ[Y] = `freeAb.obj Y` for the free abelian functor on Y and H^n(Y, F) for Ext^n(ℤ[Y], F).
Then H^n(Y, F) is in bijection with the product of the H^n(X_i, F): the bijection sends a class to
the family of its pull-backs (`H.map`) along the maps ℤ[X_i] → ℤ[Y] induced by the inclusions. -/
lemma New.Variety.H.sigma_bijective {C : Type 1} [Category C] {ι : Type 1} (X : ι → C ⥤ Type 1)
    (F : AbFunctor C) (n : ℕ) :
    Bijective fun (x : H (freeAb.obj (sigma X)) F n) (i : ι) ↦
      map F (freeAb.map (sigma.ι (C := C) (J := ι) X i)) n x :=
  let hc := Limits.Cofan.IsColimit.mk (Limits.Cofan.mk (sigma X) (sigma.ι X))
    (fun s ↦ sigma.desc s.inj) (fun _ _ ↦ rfl) fun _ _ hm ↦ congrArg sigma.desc (funext hm)
  (show (extFreeCoproductAddEquiv hc F n : _ → _) = _ from
    funext fun x ↦ funext fun i ↦ extFreeCoproductAddEquiv_apply hc F n x i) ▸
    (extFreeCoproductAddEquiv hc F n).bijective

end DisjointUnions

/-!
## Acyclic covers and Ext of products of coefficients

* `New.Variety.exists_acyclic_cover`: each `M` is a quotient of the free abelian functor on a
  disjoint union of representable functors, with surjective connecting maps in `Ext`; this allows
  dimension shifting.
-/

namespace New.Variety

open CategoryTheory Abelian.Ext Comparison piAbFunctor LongExactSeq Function AddCommGrpCat

variable {C : Type 1} [Category C]
  {N : AbFunctor C} {I : Type} {F : I → AbFunctor C} {M G : AbFunctor C} (β : M ⟶ G)

/-- For a morphism β: M → G of abelian-group-valued functors, the three-term complex ker β → M →
G, with the kernel taken objectwise and included into M. -/
def kerComplex : ShortComplex (AbFunctor C) where
  X₁ :=
    { obj A := AddCommGrpCat.of (β.app A).hom.ker
      map f := ofHom (((M.map f).hom.domRestrict _).codRestrict _ (by simp_all)) }
  X₂ := M
  X₃ := G
  f := { app _ := ofHom (AddSubgroup.subtype _) }
  g := β
  zero := by
    ext A ⟨x, hx⟩
    exact hx

/-- `kerComplex α` is short exact when `α c` is surjective for every `c : C`. -/
lemma kerComplex_shortExact {α : M ⟶ G} (hα : ∀ c : C, Surjective (α c)) :
    (kerComplex α).ShortExact :=
  (shortExact_of_app (by simp) (by simp [Exact]) hα).2

/-- Every functor M from C to abelian groups is a quotient, by some map g, of the free abelian
functor ℤ[⊔ h_{c_i}] on a disjoint union of representable functors h_{c_i} = `reprBy (c i)`, such
that, for K = ker g (the first term of the short exact sequence `kerComplex g`), the connecting map
Ext^n(K,F) → Ext^{n+1}(M,F) of the Ext sequence `contravariant` is surjective for all F and n. -/
lemma exists_acyclic_cover (M : C ⥤ Ab) :
    ∃ (ι : Type 1) (c : ι → C) (g : freeAb (sigma fun i : ι ↦ reprBy (c i)) ⟶ M)
      (h_ses : (kerComplex g).ShortExact),
      ∀ (F : AbFunctor C) (n : ℕ), Surjective ((contravariant h_ses F).δ n) := by
  -- Take one copy of h_A for each object A and each element x of M(A), mapped to M by Yoneda.
  let g : freeAb.obj (sigma fun x : Σ A : C, M.obj A ↦ reprBy x.1) ⟶ M :=
    (freeAb.homEquiv ..).symm (sigma.desc fun x ↦ pointMap x.2)
  exact ⟨Σ A : C, M.obj A, Sigma.fst, g, kerComplex_shortExact fun A x ↦
    ⟨FreeAddCommGroup.of ⟨⟨A, x⟩, ULift.up (𝟙 A)⟩, (FreeAddCommGroup.lift_apply_of _ _).trans <|
      (uliftCoyonedaEquiv (F := M ⋙ forget Ab)).apply_symm_apply x⟩,
    -- On each projective summand ℤ[h_A] the pull-back vanishes, so exactness gives a preimage.
    fun F n x ↦ contravariant_sequence_exact₃ _ F x ((H.sigma_bijective _ F (n + 1)).injective <|
      funext fun _ ↦ (eq_zero_of_projective _).trans (eq_zero_of_projective _).symm)
      (add_comm 1 n)⟩

/-- Given natural transformations N→F_i for each index i, the natural transformation from N to
the pointwise product of the functors F_i having these as components. -/
def piAbFunctor.lift (f : ∀ i : I, N ⟶ F i) : N ⟶ piAbFunctor F where
  app A := ofHom (AddMonoidHom.pi fun i ↦ ((f i).app A).hom)
  naturality A B φ := by
    ext x
    exact funext fun i ↦ (f i).naturality_apply φ x

/-- Ext commutes with products in the coefficients: the map Ext^n(N, ∏ F_i) → ∏ Ext^n(N, F_i)
sending a class to the family of its push-forwards (`push`) along the projections π F i of the
objectwise product `piAbFunctor F` is bijective. -/
lemma H.pi_bijective (n : ℕ) :
    Bijective fun (x : H N (piAbFunctor F) n) (i : I) ↦ push N (π F i) n x := by
  -- Dimension shifting. The push-forwards are written as comparison maps along the identity
  -- functor, so that `pull_hom_contravariant` makes them morphisms of long exact Ext sequences.
  simp only [← pull_id_eq_push]
  induction n generalizing N with
  | zero =>
    -- Ext⁰ is Hom, and a map to the product is a family of maps
    have h_hom : Bijective fun (x : N ⟶ piAbFunctor F) (i : I) ↦ x ≫ π F i :=
      (Equiv.mk (fun x (i : I) ↦ x ≫ π F i) lift (fun x ↦ rfl) fun f ↦ rfl).bijective
    refine (bijective_iff_of_comm_sq (fun x ↦ funext fun i ↦ ?_)
      (mk₀_bijective N (piAbFunctor F)) (.piMap fun i ↦ mk₀_bijective N (F i))).1 h_hom
    -- pushing forward a class of degree 0 is composition with the projection
    change pull (⟨𝟭 C, π F i⟩ : Comparison (piAbFunctor F) (F i)) (𝟙 N) 0 (mk₀ x) = mk₀ (x ≫ π F i)
    rw [pull_id_eq_push]
    exact mk₀_comp_mk₀ x (π F i)
  | succ n ih =>
    -- for 0 → K → ℤ[⊔ h_c] → N → 0 with onto connecting maps, degree n + 1 for N follows from
    -- degree n for the two other terms (`bijective_succ_family`, a five lemma for families)
    obtain ⟨ι, c, g, h_ses, hδ⟩ := exists_acyclic_cover N
    -- the components are push-forwards along the π F i (found by unification) followed by
    -- pull-backs along identities
    exact Hom.bijective_succ_family (fun _ ↦ pull_hom_contravariant h_ses h_ses ⟨𝟭 C, _⟩ (𝟙 _))
      ih ih (hδ _ n) fun i ↦ hδ (F i) n

end New.Variety
