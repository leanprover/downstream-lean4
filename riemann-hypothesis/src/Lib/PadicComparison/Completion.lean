module

import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Category.ModuleCat.QuotSMulTop
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.DerivedComplete
import TauCeti.RingTheory.AdicCompletion.Bijective
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.BaseChange
public import Lib.General.Algebra.CohomologyBaseChange

/-!
# Derived completeness, adic approximation of comparisons and completed base change

This file shows that comparison maps of cohomology are bijective, by reduction modulo a scalar and
successive approximation. `New.Variety.H N F n` is `Extⁿ(N, F)` in the category `AbFunctor C` of
functors `C ⥤ Ab`. `New.Variety.moduleCoeff Φ` is a module-valued functor `Φ` (`act a` is
multiplication by `a` on it, `push N q n` is the map on `Hⁿ` induced by `q`, and `a • x` on `Hⁿ` is
`push N (act a) n x`), read as such a functor of coefficients.

## Main definitions and results

* `New.Variety.IsDerivedComplete`: derived π-completeness, the bijectivity of `New.shiftDiff π` on
  sequences. It passes to powers `ι → X`, to retracts up to a power of π, to cohomology
  (`New.Variety.IsDerivedComplete.cohomology`) and, in finite rank, to base change
  (`New.Variety.IsDerivedComplete.baseChange`).
* `New.Variety.Comparison.IsBijective.of_mod`: a comparison of complete cohomology groups that is
  bijective modulo `a` is bijective.
* `New.Variety.IsCompletionBijective`, `New.Variety.moduleCompletionIso`: linear maps that are
  bijective on p-adic completions, and the p-adic completion of an algebra, as a module.
* `New.Variety.HasFlatBaseChange.isBijective_of_isReductionMod`: `Hⁿ(N, S ⊗ Θ) → Hⁿ(N, X)` is
  bijective if `S ⊗ Θ → X` is so modulo p. The cohomology of `N` must commute with flat base change.
  `W` must be a discrete valuation ring, p a prime number, and `S` flat over `W`. The lemma
  also needs completeness and no p-torsion of `W`, `S` and every value of `Θ` and `X`, and finite
  rank of `Hⁿ(N, Θ)` for each n where the kernel of the map on `Hⁿ` is p-divisible.

Notions from other files:
* `New.shiftDiff`: The operator (x_j) ↦ (x_j − π x_{j+1}) on sequences in a module.
* `New.Variety.Comparison.IsBijective`: For a functor φ: C' → C, a map β: F∘φ → F' and α: N' → N∘φ,
  the map Ext^n(N, F) → Ext^n(N', F') is bijective for every n.
* `New.Variety.IsReductionMod`: The map f is surjective, and f(x) = 0 exactly when x is a multiple
  m·y of m.
* `New.Variety.HasFlatBaseChange`: a functor N to abelian groups has it if M ⊗_S Hⁿ(N, Φ) → Hⁿ(N, M
  ⊗_S Φ) is bijective for all n, all functors Φ to S-modules and all S-flat M.
* `New.Variety.Comparison.restrict`: The cohomological comparison datum along a functor φ: C' → C
  from an abelian-group-valued functor N to N∘φ, with identity coefficient map.

## Relation to the literature

Known result: Derived completeness for a principal ideal, covering Nakayama, finiteness and
completed base change. Only modules and Ext groups are treated, and completeness is defined as
bijectivity of x_n - a x_(n+1) on sequences. Base change is proved for modules of finite rank over a
discrete valuation ring, with bounded torsion shown by hand. Source: Stacks Project 091N, 091P,
0G1U, 09BA, 0CQY; B. Bhatt, Torsion completions are bounded, JPAA (2019); L. Positselski,
Contraadjusted modules, contramodules, and reduced cotorsion modules, arXiv 1605.03934.
-/

@[expose] public section

noncomputable section

section Completion

namespace New.Variety

open CoeffAction CategoryTheory Function Ideal TensorProduct Functor ModuleCat ULift H Finset Fact

variable {C C' : Type 1} [Category C] [Category C'] {S : Type} [CommRing S]
  {N G : AbFunctor C} {N' G' : AbFunctor C'} {φ : C' ⥤ C} {α : N' ⟶ φ ⋙ N} {Φ : C ⥤ ModuleCat S}
  {Φ' : C' ⥤ ModuleCat S} {β : φ ⋙ Φ ⟶ Φ'} {a : S} {q : moduleCoeff Φ ⟶ G} {p : ℕ}
  {B : Type _} [CommRing B] [Algebra S B] {W : Type _} [CommRing W] {π : W}
  {X E Y F : Type*} [Algebra W S] [AddCommGroup X] [Module W X] [AddCommGroup E] [Module W E]
  [AddCommGroup Y]

/-! ### Derived completeness -/

variable (π X) in
/-- `X` is derived π-complete: the map `(x j) ↦ (x j - π • x (j + 1))` on sequences in `X` is
bijective. -/
@[stacks 091S "for a module and a principal ideal, in the form of 091P (7)"]
abbrev IsDerivedComplete : Prop := Bijective (shiftDiff X π)

/-- A π-adically complete module is derived π-complete. -/
@[stacks 091R "(1), for a principal ideal"]
lemma IsDerivedComplete.of_isAdicComplete (h_complete : IsAdicComplete (span {π}) X) :
    IsDerivedComplete π X :=
  ⟨out, out⟩

/-- Successive approximation. Let `f : E → X` be a linear map of derived π-complete modules and
`g : F → X` a family whose image lies in `f E + π • g F`. Then the image of `g` lies in `f E`. -/
lemma IsDerivedComplete.exists_apply_eq_of_approx (hX : IsDerivedComplete π X)
    (hE : IsDerivedComplete π E) (f : E →ₗ[W] X) (g : F → X)
    (h_approx : ∀ x : F, ∃ (e : E) (y : F), g x = f e + π • g y) (x : F) :
    ∃ e : E, f e = g x :=
  mem_range_of_approx (s := ⟨hE.surjective⟩) (i := ⟨hX.injective⟩) f (fun e ↦ map_smul f π e) g
    h_approx x

/-- Products of derived complete modules over an index type are derived complete. -/
lemma IsDerivedComplete.pi {ι : Type*} (h : IsDerivedComplete π X) :
    IsDerivedComplete π (ι → X) :=
  -- `shiftDiff` acts on sequences in `ι → X` coordinate by coordinate
  (swap_bijective.comp h.comp_left).comp swap_bijective

/-- Derived `π`-completeness in the sense of `New.shiftDiff` agrees with Tau Ceti's
`TauCeti.IsDerivedComplete` for the principal ideal `(π)`. -/
private lemma tauCeti_iff : IsDerivedComplete π X ↔ TauCeti.IsDerivedComplete (span {π}) X := by
  rw [IsDerivedComplete, ← show ⇑(TauCeti.telescope X π) = shiftDiff X π from
    funext fun _ ↦ funext fun _ ↦ TauCeti.telescope_apply ..,
    TauCeti.isDerivedComplete_span_singleton_iff]

/-- A retract, up to a power of `π`, of a derived π-complete module is derived π-complete. -/
lemma IsDerivedComplete.of_retract (hE : IsDerivedComplete π E) (m : ℕ) (a : E →ₗ[W] X)
    (b : X →ₗ[W] E) (hab : ∀ x : X, a (b x) = π ^ m • x) :
    IsDerivedComplete π X :=
  tauCeti_iff.2 <| (tauCeti_iff.1 hE).of_comp_eq_smul a b hab <|
    span_le.2 <| Set.singleton_subset_iff.2 ⟨m, mem_span_singleton_self _⟩

/-- Linear isomorphisms preserve derived completeness across modules. -/
lemma IsDerivedComplete.congr (e : E ≃ₗ[W] X) (hE : IsDerivedComplete π E) :
    IsDerivedComplete π X :=
  hE.of_retract 0 e e.symm (by simp)

/-- Let `W` be a discrete valuation ring, `π : W`, and `S` a `W`-algebra. Assume that
`W`, `S` and the `W`-module `X` are derived π-complete and that `X` has finite rank. Then
`S ⊗[W] X` is derived π-complete. On `S`-modules `π` acts through its image in `S`. -/
lemma IsDerivedComplete.baseChange [IsDomain W] [IsDiscreteValuationRing W]
    (hX : IsDerivedComplete π X) (hW : IsDerivedComplete π W)
    (hS : IsDerivedComplete (algebraMap W S π) S)
    (h_rank : Module.rank W X < Cardinal.aleph0) :
    IsDerivedComplete (algebraMap W S π) (S ⊗[W] X) :=
  tauCeti_iff.2 <| (tauCeti_iff.1 hW).baseChange (tauCeti_iff.1 hX) h_rank S (tauCeti_iff.1 hS)

private abbrev liftMod (Φ : C ⥤ ModuleCat S) := Φ ⋙ uliftFunctor.{1, 0} S

private lemma act_eq_moduleScalarAction (Φ : C ⥤ ModuleCat S) (s : S) :
    (act (F := moduleCoeff Φ) s).asHom = (moduleScalarAction (liftMod Φ) s).asHom := by
  ext A ⟨y⟩; exact (moduleScalarAction_app_apply (liftMod Φ) s A ⟨y⟩).symm

private def extActionEquiv (Φ : C ⥤ ModuleCat S) (N : AbFunctor C) (n : ℕ) :
    H N (moduleCoeff Φ) n ≃ₗ[S]
      TauCeti.Abelian.ExtWithAction (moduleScalarAction (liftMod Φ)) N n :=
  AddEquiv.toLinearEquiv (.refl _) fun s x ↦
    congrArg (fun f ↦ x.comp (Abelian.Ext.mk₀ f) (add_zero n)) (act_eq_moduleScalarAction Φ s)

/-- If every value of `Φ` is derived `a`-complete, so is the cohomology `Hⁿ(N, Φ)`. -/
lemma IsDerivedComplete.cohomology (h_complete : ∀ A : C, IsDerivedComplete a (Φ.obj A))
    (N : AbFunctor C) (n : ℕ) : IsDerivedComplete a (H N (moduleCoeff Φ) n) := by
  exact tauCeti_iff.2 <| (isDerivedComplete_extWithAction (Φ := liftMod Φ) (fun A ↦
    (tauCeti_iff.1 (h_complete A)).of_linearEquiv ULift.moduleEquiv.symm) N n).of_linearEquiv
    (extActionEquiv Φ N n).symm

/-! ### Reduction modulo a scalar and the adic step -/

/-- The sequence `0 → Φ → Φ → G → 0` formed by multiplication by `a` and by `q` is short exact. -/
abbrev ModShortExact (a : S) (q : moduleCoeff Φ ⟶ G) : Prop :=
  ∃ zero_comp : End.asHom (act a) ≫ q = 0,
    (ShortComplex.mk (End.asHom (act a)) q zero_comp).ShortExact

/-- If every `Φ A` is `m`-torsion-free and `q` is a reduction modulo `m` at every `A`, then
`0 → Φ → Φ → F → 0` is short exact (after the universe lift of `Ab`), the first map being
multiplication by `m`. -/
lemma modShortExact_of_isSMulRegular_of_isReductionMod {F : C ⥤ Ab}
    {q : Φ ⋙ forget₂ (ModuleCat S) Ab ⟶ F} {m : ℕ} (h_regular : ∀ A : C, IsSMulRegular (Φ.obj A) m)
    (h_reduction : ∀ A : C, IsReductionMod m (q.app A : Φ.obj A → F.obj A)) :
    ModShortExact (m : S) (whiskerRight q AddCommGrpCat.uliftFunctor) := by
  -- Read multiplication by the natural number `m` as the action of the scalar `(m : S)`.
  obtain ⟨h_inj, h_surj, h_exact⟩ : (∀ A : C, Injective fun x : Φ.obj A ↦ (m : S) • x) ∧
      (∀ A : C, Surjective (q.app A : Φ.obj A → F.obj A)) ∧
      ∀ A : C, Exact (fun x : Φ.obj A ↦ (m : S) • x) (q.app A : Φ.obj A → F.obj A) := by
    simpa [IsSMulRegular, IsReductionMod, forall_and, ← Nat.cast_smul_eq_nsmul S] using
      And.intro h_regular h_reduction
  -- Short exact objectwise, hence as functors to `Ab`; the universe lift is an exact functor.
  obtain ⟨w, h_short⟩ :=
    shortExact_of_app (α := whiskerRight ((m : S) • 𝟙 Φ) (forget₂ (ModuleCat S) Ab)) (g := q)
      h_inj h_exact h_surj
  exact ⟨_,
    h_short.map_of_exact ((whiskeringRight C Ab AddCommGrpCat).obj AddCommGrpCat.uliftFunctor)⟩

/-- `modShortExact_of_isSMulRegular_of_isReductionMod` with both conditions in one hypothesis. -/
lemma modShortExact_of_isReductionMod {F : C ⥤ Ab} {q : Φ ⋙ forget₂ (ModuleCat S) Ab ⟶ F} {m : ℕ}
    (h : ∀ A : C,
      IsSMulRegular (Φ.obj A) m ∧ IsReductionMod m (q.app A : Φ.obj A → F.obj A)) :
    ModShortExact (m : S) (whiskerRight q AddCommGrpCat.uliftFunctor) :=
  modShortExact_of_isSMulRegular_of_isReductionMod (fun A ↦ (h A).left) fun A ↦ (h A).right

/-- A class killed by reduction modulo a is a multiple of a. -/
lemma ModShortExact.exists_smul_eq_of_push_eq_zero (h_exact : ModShortExact a q) {n : ℕ}
    (x : H N (moduleCoeff Φ) n) (hx : push N q n x = 0) :
    ∃ y : H N (moduleCoeff Φ) n, a • y = x := by
  obtain ⟨zero_comp, h_short⟩ := h_exact
  exact x.covariant_sequence_exact₂ N h_short hx

/-- `M` is `c`-divisible: multiplication by `c` on `M` is surjective. -/
def IsSMulDivisible {R : Type*} (M : Type*) [SMul R M] (c : R) : Prop :=
  Surjective (c • · : M → M)

/-- A submodule `K` of a derived π-complete module on which multiplication by `π` is onto is
zero. -/
@[stacks 09B9 "for a principal ideal, and for any divisible submodule"]
lemma IsDerivedComplete.eq_zero_of_mem_of_isSMulDivisible (hX : IsDerivedComplete π X)
    {K : Submodule W X} (hK : IsSMulDivisible K π) {x : X} (hx : x ∈ K) : x = 0 := by
  exact (Submodule.eq_bot_iff K).1 ((tauCeti_iff.1 hX).eq_bot_of_le_pointwise_smul
    (mem_span_singleton_self π) fun y hy ↦ let ⟨z, hz⟩ := hK ⟨y, hy⟩
      (Submodule.mem_smul_pointwise_iff_exists y π K).2 ⟨z, z.2, congrArg Subtype.val hz⟩) x hx

private lemma isBijective_iff_extComparison {F : AbFunctor C} {F' : AbFunctor C'}
    (c : Comparison F F') (a : N' ⟶ c.functor ⋙ N) :
    c.IsBijective a ↔ IsExtComparisonBijective c.functor c.coeffHom a :=
  (forall_congr' fun n ↦ by rw [show ⇑(c.pull a n) = _ from
    funext fun _ ↦ (extComparison_apply ..).symm]).trans (isExtComparisonBijective_iff ..).symm

/-- The adic step. Let `α : N' ⟶ φ ⋙ N`, let `0 → Φ → Φ → G → 0` and `0 → Φ' → Φ' → G' → 0` be exact
with first maps multiplication by `a`, and let `β : φ ⋙ Φ ⟶ Φ'` induce `γ : φ ⋙ G ⟶ G'` on the
quotients (`β` followed by `q'` equals `q` followed by `γ`); with `α`, these induce comparison maps
`Hⁿ(N, Φ) → Hⁿ(N', Φ')` and `Hⁿ(N, G) → Hⁿ(N', G')`. Assume every `Hⁿ(N', Φ')` is derived
`a`-complete, and `Hⁿ(N, Φ)` is derived `a`-complete whenever the kernel of the degree-`n`
comparison map for `β` is `a`-divisible. If the comparison maps for `γ` are bijective in every
degree `n`, then so are those for `β`. -/
lemma Comparison.IsBijective.of_mod {q' : moduleCoeff Φ' ⟶ G'} {γ : φ ⋙ G ⟶ G'}
    (h_exact : ModShortExact a q) (h_exact' : ModShortExact a q')
    (h_comm : coeffMap β ≫ q' = φ.whiskerLeft q ≫ γ)
    (h_source : ∀ n : ℕ,
      IsSMulDivisible (pullₗ β α n).ker a → IsDerivedComplete a (H N (moduleCoeff Φ) n))
    (h_target : ∀ n : ℕ, IsDerivedComplete a (H N' (moduleCoeff Φ') n))
    (hγ : (of φ γ).IsBijective α) :
    (ofModuleHom φ β).IsBijective α := by
  let β' : φ ⋙ liftMod Φ ⟶ liftMod Φ' := whiskerRight β (uliftFunctor.{1, 0} S)
  have hker (n : ℕ) (x : H N (moduleCoeff Φ) n) :
      x ∈ (pullₗ β α n).ker ↔ extActionEquiv Φ N n x ∈ (extComparisonLinearMap β' α n).ker := by
    rw [LinearMap.mem_ker, LinearMap.mem_ker,
      ← (TauCeti.Abelian.ExtWithAction.toExt _).map_eq_zero_iff, extComparisonLinearMap_apply,
      extComparison_apply, TauCeti.Abelian.ExtWithAction.toExt_apply]
    rfl
  exact (isBijective_iff_extComparison (ofModuleHom φ β) α).2 <| IsExtComparisonBijective.of_mod
    (β := β') ((TauCeti.modShortExact_iff _ _).2 (act_eq_moduleScalarAction Φ a ▸ h_exact))
    ((TauCeti.modShortExact_iff _ _).2 (act_eq_moduleScalarAction Φ' a ▸ h_exact')) h_comm
    (fun n hdiv ↦ (tauCeti_iff.1 <| h_source n fun ⟨x, hx⟩ ↦
      let ⟨⟨y, hy⟩, hyx⟩ := (TauCeti.isSMulDivisible_iff _ _).1 hdiv ⟨x, (hker n x).1 hx⟩
      ⟨⟨y, (hker n y).2 hy⟩, Subtype.ext <|
        ((extActionEquiv Φ N n).map_smul a y).trans (congrArg Subtype.val hyx)⟩).of_linearEquiv
      (extActionEquiv Φ N n))
    (fun n ↦ (tauCeti_iff.1 (h_target n)).of_linearEquiv (extActionEquiv Φ' N' n))
    ((isBijective_iff_extComparison (of φ γ) α).1 hγ)

/-! ### p-adic completion of algebras and modules -/

/-- A `p`-torsion-free, `p`-adically complete algebra (`IsCompleteTorsionFree B`, with fields
`complete` and `regular`) is derived `p`-complete. Here `p` is the prime fixed by `ThePrime p`. -/
lemma IsCompleteTorsionFree.isDerivedComplete [ThePrime p] (hB : IsCompleteTorsionFree B) :
    IsDerivedComplete (p : S) B :=
  .of_isAdicComplete (isAdicComplete_over_base hB.complete)

/-- The prime `p` acts regularly by scalar multiplication on complete torsion-free algebras. -/
lemma IsCompleteTorsionFree.isSMulRegular_natCast [ThePrime p] (hB : IsCompleteTorsionFree B) :
    IsSMulRegular B (p : S) :=
  fun _ _ hxy ↦ hB.regular (mod_cast hxy)

open AdicCompletion Adic Submodule.Quotient LinearMap IsScalarTower Comparison LinearEquiv

/-- The linear map `j` induces a bijection of the `p`-adic completions. -/
abbrev IsCompletionBijective (p : ℕ) (j : X →ₗ[W] E) : Prop :=
  Bijective (AdicCompletion.map (span {(p : W)}) j)

/-- An algebra map that is onto modulo `p` and injective modulo every power of `p` is bijective
on the `p`-adic completions. -/
lemma IsCompletionBijective.of_dvd_sub_of_pow_dvd {B' : Type*} [CommRing B'] [Algebra S B']
    (κ : B →ₐ[S] B') (h_approx : ∀ y : B', ∃ x : B, (p : B') ∣ y - κ x)
    (h_dvd : ∀ (n : ℕ) (x : B), (p : B') ^ n ∣ κ x → (p : B) ^ n ∣ x) :
    IsCompletionBijective p κ.toLinearMap := by
  -- modulo each `p ^ n`, `κ` is injective
  have h_inj (n : ℕ) : Function.Injective (κ.toLinearMap.reduceModIdeal (span {(p : S)} ^ n)) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨b⟩
    simpa [quot_mk_eq_mk, span_singleton_pow, mem_span_singleton, Ideal.map_span] using h_dvd n b
  refine ⟨fun x y e ↦ AdicCompletion.ext fun n ↦ h_inj n (congrArg (fun z ↦ z.val n) e :),
    map_surjective_of_mkQ_comp_surjective ?_⟩
  -- modulo `p`, `κ` is onto
  rintro ⟨b'⟩
  simpa [quot_mk_eq_mk, Submodule.Quotient.eq, mem_span_singleton, dvd_sub_comm, Ideal.map_span]
    using h_approx b'

/-- Every element of the `p`-adic completion of `B` is congruent modulo `p` to the image of an
element of `B`. -/
private lemma exists_dvd_sub_algebraMap (y : PrincipalCompletion B p) :
    ∃ x : B, (p : PrincipalCompletion B p) ∣ y - algebraMap B (PrincipalCompletion B p) x := by
  obtain ⟨x, hx⟩ := exists_approx y 1
  -- the coercion of `x` into the completion is, by definition, the algebra map
  exact ⟨x, by simpa using hx⟩

/-- The map from `B` to its `p`-adic completion `PrincipalCompletion B p` is bijective on the
`p`-adic completions. -/
lemma isCompletionBijective_completion :
    IsCompletionBijective p (toAlgHom S B (PrincipalCompletion B p)).toLinearMap :=
  .of_dvd_sub_of_pow_dvd _ exists_dvd_sub_algebraMap fun _ _ ↦ pow_dvd_iff.mp

/-- If `j : X → E` is bijective on the `p`-adic completions, every linear map from `X` to a
`p`-adically complete module extends uniquely along `j`. -/
lemma IsCompletionBijective.linearMap_comp_bijective {j : X →ₗ[W] E}
    (h_bij : IsCompletionBijective p j) [Module W Y] [IsAdicComplete (span {(p : W)}) Y] :
    Bijective fun f : E →ₗ[W] Y ↦ f ∘ₗ j := by
  exact AdicCompletion.bijective_comp_of_map_bijective h_bij

/-- A reduction modulo `p` of the `p`-adic completion of `B` restricts to a reduction modulo `p`
of `B`. -/
lemma IsReductionMod.comp_algebraMap {q : PrincipalCompletion B p →+ X}
    (h_red : IsReductionMod p q) :
    IsReductionMod p (q.comp (algebraMap B (PrincipalCompletion B p)).toAddMonoidHom) := by
  obtain ⟨h_surj, h_exact⟩ : Surjective q ∧ Exact (fun x ↦ p • x) q := h_red
  refine ⟨h_surj.forall.mpr fun y ↦ ?_, fun x ↦ ?_⟩
  · -- `y` is an element of `B` plus a multiple of `p`, which `q` kills
    obtain ⟨x, z, hz⟩ := exists_dvd_sub_algebraMap y
    have hq : q (p * z) = 0 := (h_exact _).mpr ⟨z, nsmul_eq_mul p z⟩
    exact ⟨x, by simp [eq_add_of_sub_eq hz, hq]⟩
  · -- `p` divides `x` in the completion exactly when it does in `B`
    simpa [h_exact _, dvd_def, eq_comm] using pow_dvd_iff (π := (p : B)) (n := 1) (y := x)

/-- Completed base change. Let `W` be a discrete valuation ring, `p` a prime number, `S` a flat
`W`-algebra, `Θ` a functor to `W`-algebras and `X` a functor to `S`-algebras. Assume that `W`,
`S`, every `Θ A` and every `X A` are `p`-torsion-free and `p`-complete, and that the cohomology
of `N` commutes with flat base change. Let `j : S ⊗ Θ ⟶ X` be bijective modulo `p`, and let
`Hⁿ(N, Θ)` have finite rank over `W` whenever the kernel of `Hⁿ(j)` is `p`-divisible. Then
`Hⁿ(j) : Hⁿ(N, S ⊗ Θ) → Hⁿ(N, X)` is bijective for all `n`. -/
lemma HasFlatBaseChange.isBijective_of_isReductionMod [ThePrime p]
    [IsDomain W] [IsDiscreteValuationRing W]
    [Module.Flat W S] {Θ : C ⥤ CommAlg W} {X : C ⥤ CommAlg S} (hN : HasFlatBaseChange N)
    (hW : IsCompleteTorsionFree W) (hS : IsCompleteTorsionFree S)
    (hΘ : ∀ A : C, IsCompleteTorsionFree (Θ.obj A))
    (j : 𝟭 C ⋙ asModules Θ ⋙ tensorWith S S ⟶ asModules X)
    (h_rank : ∀ n : ℕ, IsSMulDivisible (pullₗ j (𝟙 N) n).ker (p : S) →
      Module.rank W (H N (moduleCoeff (asModules Θ)) n) < Cardinal.aleph0)
    (hX : ∀ A : C, IsCompleteTorsionFree (X.obj A))
    -- `j` is bijective mod `p`: it carries a reduction mod `p` back to a reduction mod `p`
    (hj : ∀ (A : C) {Y : Type} [AddCommGroup Y] (q : X.obj A →+ Y),
      IsReductionMod p q → IsReductionMod p (q ∘ j.app A)) :
    (ofModuleHom (𝟭 C) j).IsBijective (𝟙 N) := by
  -- Apply `Comparison.IsBijective.of_mod` with `a = p`. Both `S ⊗ Θ` and `X` are
  -- `p`-torsion-free, and both reduce mod `p` to the same functor, `X` mod `p`.
  let q := (asModules X).whiskerLeft (TauCeti.ModuleCat.quotSMulTopNatTrans S (p : S))
  have isMod_q (A : C) : IsReductionMod p (q.app A).hom.toAddMonoidHom := by
    have ⟨hs, he⟩ := (TauCeti.isSMulReductionMod_iff _ _).1 <|
      TauCeti.ModuleCat.isSMulReductionMod_quotSMulTopNatTrans_app S (p : S) ((asModules X).obj A)
    exact ⟨hs, fun x ↦ (he x).trans <| by simp [← Nat.cast_smul_eq_nsmul S]⟩
  have reg_ten (A : C) : IsSMulRegular (S ⊗[W] Θ.obj A) p := fun _ _ e ↦
    (hΘ A).isSMulRegular_natCast.lTensor S (mod_cast e)
  have h_exact_source : ModShortExact (p : S) (coeffMap (j ≫ q)) :=
    modShortExact_of_isSMulRegular_of_isReductionMod reg_ten fun A ↦ hj A _ (isMod_q A)
  have h_exact_target : ModShortExact (p : S) (coeffMap q) :=
    modShortExact_of_isSMulRegular_of_isReductionMod (fun A ↦ (hX A).regular) isMod_q
  -- mod `p` both sides are `X` mod `p` and the comparison is the identity
  refine .of_mod (q := coeffMap (j ≫ q)) (q' := coeffMap q) h_exact_source h_exact_target rfl
    (fun n h_div ↦ ?_) (.cohomology (fun A ↦ (hX A).isDerivedComplete) N)
    (IsCohomEquiv.of_isIso (𝟙 N)).bij
  -- The source is `S ⊗ Hⁿ(N, Θ)` by flat base change, and `Hⁿ(N, Θ)` is complete of finite rank.
  have h_ten : IsDerivedComplete (p : S) (S ⊗[W] H N (moduleCoeff (asModules Θ)) n) := by
    simpa using IsDerivedComplete.baseChange
      (.cohomology (fun A ↦ (hΘ A).isDerivedComplete) N n) hW.isDerivedComplete
      (mod_cast hS.isDerivedComplete) (h_rank n h_div)
  exact h_ten.congr (.ofBijective _ (hN W S S (asModules Θ) n))

variable (S p)

/-- The natural transformation from the identity functor on commutative S-algebras to the p-adic
completion functor, given by the canonical map from B to its completion. -/
def algCompletion.of : 𝟭 (CommAlg S) ⟶ algCompletion S p where
  app B := CommAlgCat.ofHom (toAlgHom S B (PrincipalCompletion B p))
  naturality := by
    delta algCompletion
    aesop

/-- The functor sending an S-module to its p-adic completion. -/
def moduleCompletion : ModuleCat S ⥤ ModuleCat S :=
  CategoryTheory.Functor.mk _ fun f ↦
    ofHom (LinearMap.restrictScalars S (AdicCompletion.map (span {↑p}) f.hom'))

/-- The `p`-adic completion functor on `S`-modules is additive. -/
instance : (moduleCompletion S p).Additive := ⟨hom_ext (map_ext'' _ rfl)⟩

/-- For commutative S-algebras B, the p-adic completion of the S-module B is naturally
isomorphic to the S-module underlying the p-adic completion of the algebra B. -/
def moduleCompletionIso :
    asModules (𝟭 (CommAlg S)) ⋙ moduleCompletion S p ≅ asModules (algCompletion S p) :=
  -- The map from `B` to its completion `PrincipalCompletion B p` is bijective on completions of
  -- modules,
  isoOfAppBijective (whiskerRight (whiskerRight (algCompletion.of S p) _) (moduleCompletion S p))
    (fun B ↦ isCompletionBijective_completion (B := B)) ≪≫
    -- and the complete module `PrincipalCompletion B p` is its own completion.
    Iso.symm
    (NatIso.ofComponents fun _ ↦
      (@ofLinearEquiv S _ _ _ _ _ (isAdicComplete_over_base Adic.isAdicComplete)).toModuleIso)

end New.Variety

end Completion

/-! ## Comparisons with identity coefficient map as restrictions -/

section CoefficientComparison

open CategoryTheory Functor

/-- Let `θ : Ψ ⋙ G ≅ M` be an isomorphism of coefficient functors. The comparison maps
`Hⁿ(N, G∘Ψ) → Hⁿ(N', G∘Ψ∘φ)` along `α : N' ⟶ φ ⋙ N`, with identity map `𝟙 (φ ⋙ Ψ)` of coefficients
(the statement `CoeffCompBijective (𝟙 (φ ⋙ Ψ)) α G`), are bijective for all `n` if and only if
restriction along `φ` with coefficients `M`, `Hⁿ(N, M) → Hⁿ(N', M∘φ)`, is bijective for all `n`. -/
lemma New.Variety.Comparison.coeffCompBijective_id_iff_restrict {C C' : Type 1} {D : Type*}
    {S : Type} [Category C] [Category C'] [Category D] [CommRing S] {φ : C' ⥤ C}
    {N : C ⥤ AddCommGrpCat}
    {N' : AbFunctor C'} {α : N' ⟶ φ ⋙ N} {Ψ : C ⥤ D} {G : D ⥤ ModuleCat S} {M : C ⥤ ModuleCat S}
    (θ : Ψ ⋙ G ≅ M) :
    CoeffCompBijective (S := S) (𝟙 (φ ⋙ Ψ)) α G ↔ (restrict φ (moduleCoeff M)).IsBijective α := by
  -- `θ` gives isomorphisms of coefficients on `C` and, through `φ`, on `C'`. Both comparison maps
  -- are identities, so they are compatible with these isomorphisms.
  let γ : (Ψ ⋙ G) ⋙ moduleCoeff (𝟭 (ModuleCat S)) ⟶ M ⋙ moduleCoeff (𝟭 (ModuleCat S)) :=
    whiskerRight θ.hom (moduleCoeff (𝟭 _))
  apply isBijective_iff_of_coeff_iso γ (φ.whiskerLeft γ)
  -- what is left is the compatibility of the two identity comparison maps with `γ`, componentwise
  aesop

end CoefficientComparison

end
