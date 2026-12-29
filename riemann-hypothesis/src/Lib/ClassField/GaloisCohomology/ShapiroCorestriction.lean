module

public import Lib.ClassField.GaloisCohomology.ContinuousCocycles
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.TransversalWord
import Mathlib.GroupTheory.IndexNormal
import Lib.General.Groups.ProfiniteCharacters

/-!
# Shapiro's lemma, corestriction and reduction of H² statements to steps of prime index

Let `Γ` be a compact group, `U` an open subgroup and `M` a discrete `Γ`-module. `M.restrictTo U` is
`M` as a `U`-module, and `M.resH2 U` is restriction `H²(Γ, M) → H²(U, M)`. `M.funModule U` is the
module of functions `Γ ⧸ U → M` with `(g F) x = g (F (g⁻¹ x))`. The file proves the parts of
Shapiro's lemma that are needed, the norm from `U` on invariants with a projection formula for the
symbols `(χ, w)`, and the fact that a class in `H²` that dies on `U` is killed by `[Γ : U]`.

## Main definitions and results

* `New.DiscreteModule.shapiroZ1`, `New.DiscreteModule.shapiroH2`: restrict a cocycle to `U` and
  evaluate it at the coset `U`.
* `New.DiscreteModule.shapiro_H0`, `New.DiscreteModule.shapiro_H1`,
  `New.DiscreteModule.shapiroH2_injective`: the parts of Shapiro's lemma that are used. In degree
  zero, every `Γ`-invariant function is `x ↦ x.out y` for some `U`-invariant `y`. In degree one, a
  cocycle whose image is a coboundary is itself a coboundary. In degree two, the map is injective.
* `New.DiscreteModule.corestrictH0`: the norm from `U`.
  `New.DiscreteModule.cyclicClass_corestrictH0` gives the projection formula: if `α` restricts on
  `U` to `(χ|U, w)`, then `(χ, N w)` is `[Γ : U] α`.
* `New.DiscreteModule.mem_of_prime_step`: a class `α` in `H²(Γ, M)` lies in a subgroup `S` if it
  dies on an open normal subgroup `W` and the vanishing of `α - s` (some `s ∈ S`) can be lifted
  through normal steps of prime index. The proof climbs a chain of `l`-subgroups of a finite
  quotient `Γ ⧸ W`, as in Sylow's theorem.
* `New.DiscreteModule.HoldsCorestrictions`: a group of cocycles of `Γ` contains the coboundaries and
  corestrictions of a given group of cocycles of an open subgroup `U`; it is used in local duality.

Notions from other files:
* `New.cyclicClass`: The symbol (χ, w) = δχ ∪ w in H²(G,M) of a continuous character χ: G → ℚ/ℤ
  (`New.QZChar`) and an invariant w. It is the class of (g,h) ↦ carry(χ(g), χ(h))·w.
* `New.H2`: Continuous cohomology H²(G,M): continuous 2-cocycles of ρ modulo coboundaries of
  continuous 1-cochains.

## Relation to the literature

Known; see `Lib.ClassField.GaloisCohomology.KummerCyclicClasses` for sources.
-/

@[expose] public section

noncomputable section

/-!
## Shapiro's lemma, norms and corestriction for open subgroups

Corestriction on `H²` is not defined as a map. `New.DiscreteModule.mapH2_sum_eq_index_smul`
expresses corestriction after restriction through a class `β` with values in the functions
`Γ ⧸ U → M`. This class is summed over the cosets by `New.DiscreteModule.sum`.
-/

section Corestriction

open QuotientGroup MulAction Function AddMonoidHom Fintype

variable {R Γ : Type} {H : Type*} [CommRing R] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Group H] {M : New.DiscreteModule R Γ} [CompactSpace Γ] (U : OpenSubgroup Γ) [TopologicalSpace H]
  (φ : H →ₜ* Γ)

/-- For a continuous homomorphism φ: H → Γ, the additive map from continuous ℚ/ℤ-valued
characters of Γ to those of H, χ ↦ χ∘φ. -/
def New.QZChar.comap : QZChar Γ →+ QZChar H := pairMapZ1 φ LinearMap.id

omit [CompactSpace Γ] in
/-- An open normal subgroup `U` with finite cyclic quotient is the kernel of a continuous
character `Γ → ℚ/ℤ`. -/
lemma New.QZChar.exists_ker_eq_of_isCyclic [U.Normal] [Finite (Γ ⧸ U.toSubgroup)]
    (h_cyclic : IsCyclic (Γ ⧸ U.toSubgroup)) :
    ∃ χ : ↥(QZChar Γ), ker χ = U.toSubgroup := by
  -- Compose `Γ → Γ ⧸ U`, an isomorphism with `ZMod n` for `n = [Γ : U]`, and the embedding of
  -- `ZMod n` in `ℚ/ℤ`.
  let f : Γ → ZMod (Nat.card (Γ ⧸ U.toSubgroup)) := fun g ↦
    ((zmodCyclicMulEquiv h_cyclic).symm (g : Γ ⧸ U.toSubgroup)).toAdd
  have hf_cont : Continuous f := by fun_prop
  have hf_cocycle : ∀ g k : Γ, f (g * k) =
      f g + Representation.trivial ℤ Γ (ZMod (Nat.card (Γ ⧸ U.toSubgroup))) g (f k) := by
    simp [f]
  refine ⟨ofZModCocycle _ ⟨f, hf_cont, hf_cocycle⟩, Subgroup.ext fun g ↦ ?_⟩
  have hf_eq_zero : f g = 0 ↔ g ∈ U.toSubgroup := by simp [f, MulEquiv.symm_apply_eq]
  -- The character sends `g` to the image of `f g` in `ℚ/ℤ`, which vanishes exactly when `f g` does.
  change QZ.ofZMod (Nat.card (Γ ⧸ U.toSubgroup)) (f g) = 0 ↔ g ∈ U.toSubgroup
  exact (map_eq_zero_iff _ QZ.ofZMod_injective).trans hf_eq_zero

namespace New.DiscreteModule

/-! ### The Shapiro maps and the norm -/

omit [CompactSpace Γ] in
/-- An element `u` of `U` fixes the coset `U`, so acting by `u` on a function `F : Γ ⧸ U → M`
and evaluating at the coset `U` gives `u` acting on the value `F U`. -/
lemma funModule_apply_one [Finite (Γ ⧸ U.toSubgroup)] (u : U.toSubgroup) (F : (M.funModule U).V) :
    (M.funModule U).ρ u F ⟦1⟧ = (M.restrictTo U).ρ u (F ⟦1⟧) := by
  -- Both sides are `u` applied to a value of `F`; the arguments agree as `u⁻¹` fixes the coset `U`.
  refine congrArg (_ ∘ F) ?_
  simp [QuotientGroup.eq]

omit [CompactSpace Γ] in
/-- The Shapiro map on continuous 1-cocycles, Z¹(Γ, Fun(Γ/U, M)) → Z¹(U, M): restrict to U and
evaluate at the trivial coset. -/
abbrev shapiroZ1 [Finite (Γ ⧸ U.toSubgroup)] :
    ↥(Z1 (M.funModule U).ρ) →+ ↥(Z1 (M.restrictTo U).ρ) :=
  pairMapZ1 (ρ := (M.funModule U).ρ) (subgroupIncl U.toSubgroup) (LinearMap.proj ⟦1⟧)
    (M.funModule_apply_one U)

omit [CompactSpace Γ] in
/-- The linear map H²(Γ, Fun(Γ/U,M)) → H²(U,M) given by restriction to U followed by evaluation
at the identity coset. -/
abbrev shapiroH2 [Finite (Γ ⧸ U.toSubgroup)] :
    New.H2 (M.funModule U).ρ →ₗ[R] New.H2 (M.restrictTo U).ρ :=
  pairMapH2 (ρ := (M.funModule U).ρ) (subgroupIncl U.toSubgroup) (LinearMap.proj ⟦1⟧)
    (M.funModule_apply_one U)

/-- The norm of a U-invariant y of M: the sum of g·y over the cosets gU in Γ/U. -/
abbrev corestrictH0 (y : (M.restrictTo U).H0) : M.V := M.sum U fun x ↦ M.ρ x.out y

/-! ### Shapiro's lemma -/

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- A section of `Γ → Γ ⧸ U` adapted to `U`: for a subgroup `U` of `Γ` there is `s : Γ ⧸ U → Γ` that
sends the coset `U` to `1` (first clause), with `s x` in the coset `x` (second clause), and with
`(s x)⁻¹ g s (g⁻¹ x) ∈ U` for all `x` and `g` (third clause). -/
lemma exists_coset_section (U : Subgroup Γ) :
    ∃ s : Γ ⧸ U → Γ,
      (∀ g ∈ U, s g = 1) ∧
      (∀ x : Γ ⧸ U, (s x)⁻¹ • x = ⟦1⟧) ∧
      ∀ (x : Γ ⧸ U) (g : Γ), (s x)⁻¹ * g * s (g⁻¹ • x) ∈ U := by
  -- Choose a left transversal through `1`, the desired representative of the trivial coset.
  obtain ⟨S, hS, h1⟩ := U.exists_isComplement_left (1 : Γ)
  let T : U.LeftTransversal := ⟨S, hS⟩
  let s := U.leftTransversalRep T
  have hs := U.leftTransversalRep_mk T
  refine ⟨s, fun g hg ↦ ?_, fun x ↦ inv_smul_of_mk_eq (hs x), fun x g ↦ ?_⟩
  · rw [mk_eq_one_iff.mpr hg]
    exact U.leftTransversalRep_mk_of_mem T h1
  · exact TauCeti.lWord_def U s x g ▸ TauCeti.lWord_mem U s hs x g

omit [CompactSpace Γ] in
/-- Shapiro's lemma in degree zero. A `Γ`-invariant element `F` of the module of functions
`Γ ⧸ U → M` (an equivariant function) is `x ↦ x.out y` for some `U`-invariant `y` in `M`, where
`x.out` is the chosen representative of the coset `x`. This is the function summed in the norm
`New.DiscreteModule.corestrictH0`, so the sum of `F` is the norm of `y`. -/
lemma shapiro_H0 [Finite (Γ ⧸ U.toSubgroup)] (F : (M.funModule U).H0) :
    ∃ y : (M.restrictTo U).H0, (fun x : Γ ⧸ U.toSubgroup ↦ M.ρ x.out y) = F.val := by
  -- Take for `y` the value of `F` at the coset `U`.
  have h_inv (g : Γ) : (M.funModule U).ρ g F.val = F.val := F.prop g
  refine ⟨⟨F.val ⟦1⟧, fun u ↦ ?_⟩, funext fun x ↦ ?_⟩
  · rw [← funModule_apply_one, h_inv]
  · -- `F x = F (x.out • U) = x.out • F U`, by the invariance of `F` under `x.out`.
    have h_at : M.ρ x.out (F.val (x.out⁻¹ • x)) = F.val x := congrFun (h_inv x.out) x
    simpa [← Quotient.mk_smul_out] using h_at

/-- Shapiro's lemma in degree one, injectivity. If the restriction to `U` of a 1-cocycle `F` with
values in the functions `Γ ⧸ U → M`, evaluated at the coset `U`, is the coboundary of `m`, then
`F` is a coboundary.

This is a special case of [Neukirch, Schmidt and Wingberg, *Cohomology of Number Fields*
(Chapter I, §6, Proposition (1.6.4) (Shapiro's lemma))][neukirch-schmidt-wingberg2008]. -/
lemma shapiro_H1 (F : Z1 (M.funModule U).ρ) (m : M.V)
    (h_cob : ∀ u : U.toSubgroup, F.val u ⟦1⟧ = M.ρ u m - m) :
    ∃ n : (M.funModule U).V, ∀ g : Γ, F.val g = ρ (M.funModule U) g n - n := by
  -- Put `n (g U) = g m - F g (g U)`; the hypothesis makes this independent of the representative.
  have h_cocycle (g k : Γ) : F.val (g * k) = F.val g + (M.funModule U).ρ g (F.val k) :=
    F.prop.right g k
  have h_well (g : Γ) (u : U.toSubgroup) :
      M.ρ (g * u) m - F.val (g * u) ↑(g * u) = M.ρ g m - F.val g g := by
    simp [h_cocycle, mk_mul_of_mem g u.prop, h_cob u, ← sub_sub]
  refine ⟨Quotient.lift (fun g : Γ ↦ M.ρ g m - F.val g g) ?_, fun g ↦ funext fun x ↦ ?_⟩
  · rintro _ g ⟨u, rfl⟩
    exact h_well g ⟨_, u.prop⟩
  · -- Every coset is `g * k U`.
    obtain ⟨k, rfl⟩ := (mk_surjective.comp (mul_left_surjective g)) x
    simp [h_cocycle]

omit [CompactSpace Γ] in
/-- Shapiro's lemma in degree two, injectivity: for an open subgroup U of finite index, the map
H²(Γ, Fun(Γ/U, M)) → H²(U, M), restriction followed by evaluation at the trivial coset, is
injective.

This is a special case of [Neukirch, Schmidt and Wingberg, *Cohomology of Number Fields*
(Chapter I, §6, Proposition (1.6.4) (Shapiro's lemma))][neukirch-schmidt-wingberg2008]. -/
lemma shapiroH2_injective [Finite (Γ ⧸ U.toSubgroup)] : Injective (M.shapiroH2 U) := by
  -- With a section `s` of `Γ → Γ ⧸ U`, let `t x g = (s x)⁻¹ * g * s (g⁻¹ • x)` in `U`. If the
  -- image of the cocycle `F` is the coboundary of `c`, then `F` is the coboundary of `b` below.
  obtain ⟨s, -, hs_inv, hs_mem⟩ := exists_coset_section U.toSubgroup
  let t (x : Γ ⧸ U.toSubgroup) (g : Γ) : U := ⟨(s x)⁻¹ * g * s (g⁻¹ • x), hs_mem x g⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨F, _, h_cocycle⟩ h_zero
  obtain ⟨c, _, hc : ∀ a b : U, F (a, b) ⟦1⟧ = M.ρ a (c b) - c (a * b) + c a⟩ :=
    (QuotientAddGroup.eq_zero_iff _).mp h_zero
  let b (g : Γ) (x : Γ ⧸ U.toSubgroup) : M :=
    M.ρ (s x) (c (t x g)) - F (s x, t x g) x + F (g, s (g⁻¹ • x)) x
  refine (QuotientAddGroup.eq_zero_iff _).mpr ⟨b, by fun_prop, fun g k ↦ funext fun x ↦ ?_⟩
  change F (g, k) x = M.ρ g (b k (g⁻¹ • x)) - b (g * k) x + b g x
  -- Three instances of the cocycle identity, evaluated at `x`.
  have h_cocycle_at (p q r : Γ) :
      F (p * q, r) x = F (p, q * r) x - F (p, q) x + M.ρ p (F (q, r) (p⁻¹ • x)) :=
    congrFun (h_cocycle p q r) x
  -- The identities of `s` and `t` that make the terms match.
  have h_t_mul : (t x g : Γ) * t (g⁻¹ • x) k = t x (g * k) := by simp [t, mul_assoc, mul_smul]
  have h_st (y : Γ ⧸ U.toSubgroup) (h : Γ) : s y * t y h = h * s (h⁻¹ • y) := by
    simp [t, mul_assoc]
  have h_ρ_st (v : M.V) : M.ρ (s x) (M.ρ (t x g) v) = M.ρ g (M.ρ (s (g⁻¹ • x)) v) := by
    simpa using congrArg (fun γ : Γ ↦ M.ρ γ v) (h_st x g)
  -- The value of `F (t x g, t (g⁻¹ • x) k)` at the coset `(s x)⁻¹ • x`, which is `U`, from `hc`.
  have hc_at : F (t x g, t (g⁻¹ • x) k) ((s x)⁻¹ • x) =
      M.ρ (t x g) (c (t (g⁻¹ • x) k)) - c (t x (g * k)) + c (t x g) := by
    rw [hs_inv, hc, (Subtype.ext h_t_mul : t x g * t (g⁻¹ • x) k = t x (g * k))]
  linear_combination (norm := skip) h_cocycle_at g k (s (k⁻¹ • g⁻¹ • x)) +
    h_cocycle_at (s x) (t x g) (t (g⁻¹ • x) k) - h_cocycle_at g (s (g⁻¹ • x)) (t (g⁻¹ • x) k)
  -- Unfold `b` and rewrite by these identities; then all terms cancel.
  simp only [b, hc_at, h_ρ_st, h_st, h_t_mul, map_sub, map_add, mul_inv_rev, mul_smul]
  abel

/-! ### Corestriction and restriction of classes in `H²` -/

omit [CompactSpace Γ] in
/-- Summing the constant function `m` over the cosets `Γ ⧸ U` multiplies `m` by the index
`U.index`. -/
lemma index_smul_eq_sum_const [Finite (Γ ⧸ U.toSubgroup)] (m : M.V) :
    U.index • m = M.sum U fun _ : Γ ⧸ U.toSubgroup ↦ m := by
  simp [sum, card_eq_nat_card, Subgroup.index_eq_card]

/-- Corestriction after restriction is multiplication by the index. If `β` is a class with values
in the functions `Γ ⧸ U → M` whose Shapiro image is the restriction of `α` to `U`, then summing
`β` over the cosets gives `[Γ : U] α`.

This is a special case of [Neukirch, Schmidt and Wingberg, *Cohomology of Number Fields*
(Chapter I, §5, Corollary (1.5.7))][neukirch-schmidt-wingberg2008]. -/
lemma mapH2_sum_eq_index_smul (β : New.H2 (M.funModule U).ρ) (α : M.H2) :
    M.resH2 U α = M.shapiroH2 U β → (M.sum U).mapH2 β = U.index • α := by
  induction α using Quotient.ind with | _ x =>
  intro h_res
  -- The restriction of the class of `x` is the Shapiro image of `x` with values in the constant
  -- functions, so by Shapiro's lemma `β` is that class.
  have h_shapiro : M.shapiroH2 U ((M.const U).mapH2 ⟦x⟧) = M.shapiroH2 U β := h_res
  obtain rfl : (M.const U).mapH2 ⟦x⟧ = β := shapiroH2_injective U h_shapiro
  -- Summing a constant function multiplies by the index.
  refine (congrArg (Quotient.mk _) ?_).symm
  ext p
  change U.index • x.val p = M.sum U fun _ : Γ ⧸ U.toSubgroup ↦ x.val p
  exact index_smul_eq_sum_const U (x.val p)

/-- The projection formula for symbols. Suppose `v` is the norm of the `U`-invariant `w`, and the
restriction of `α` to `U` is `(χ|U, w)`. Here `χ|U` is `QZChar.comap (subgroupIncl U) χ`, `χ`
composed with the inclusion `U → Γ`, and `H0` denotes invariants. Then `(χ, v)` is `[Γ : U] α`. -/
lemma cyclicClass_corestrictH0 (χ : ↥(QZChar Γ))
    (w : ↥(M.restrictTo U).H0) {v : M.H0} (h_norm : M.corestrictH0 U w = v) (α : M.H2)
    (h_res : M.resH2 U α = cyclicClass (M.restrictTo U).ρ (QZChar.comap (subgroupIncl U) χ) w) :
    cyclicClass M.ρ χ v = U.index • α := by
  -- Since `w` is `U`-invariant, `g w` depends only on the coset `gU`.
  have h_out (g : Γ) : M.ρ (g : Γ ⧸ U.toSubgroup).out w = M.ρ g w := by
    obtain ⟨u, hu⟩ := mk_out_eq_mul U.toSubgroup g
    simp [hu, show M.ρ u w = w from w.prop u]
  -- Apply `mapH2_sum_eq_index_smul` to the symbol of `χ` and the invariant function `F : gU ↦ g w`.
  let F : (M.funModule U.toSubgroup).H0 := ⟨fun x : Γ ⧸ U.toSubgroup ↦ M.ρ x.out w,
    by simp [funext_iff, forall_mk, h_out]⟩
  -- The value of `F` at the coset `U` is `w`.
  have h_value : cyclicClass (M.restrictTo U).ρ (QZChar.comap (subgroupIncl U) χ) w =
      M.shapiroH2 U (cyclicClass (M.funModule U).ρ χ F) := by
    have h_F_one : F.val ⟦1⟧ = (w : M.V) := by simpa using h_out 1
    refine congrArg (Quotient.mk _) (Subtype.ext (funext fun p ↦ ?_))
    -- Both sides are `carry (χ u, χ u') •` a value: `w` on the left, `F` at the coset `U` on the
    -- right (the Shapiro image evaluates there).
    change (χ.val p.fst).carry (χ.val p.snd) • (w : M.V) =
      (χ.val p.fst).carry (χ.val p.snd) • F.val ⟦1⟧
    rw [h_F_one]
  -- The sum of the values of `F` is the norm of `w`, which is `v`.
  have h_sum : cyclicClass M.ρ χ v = (M.sum U).mapH2 (cyclicClass (M.funModule U).ρ χ F) := by
    refine congrArg (Quotient.mk _) (Subtype.ext (funext fun p ↦ ?_))
    simp [F, show M.sum U.toSubgroup (fun x ↦ M.ρ x.out w) = v from h_norm]
  rw [h_sum, mapH2_sum_eq_index_smul U _ α (h_res.trans h_value)]

/-- For Γ compact and U an open subgroup, a class in H²(Γ, M) whose restriction to U vanishes is
killed by the index [Γ : U]. -/
lemma index_smul_eq_zero_of_resH2 {x : M.H2} : M.resH2 U x = 0 → U.index • x = 0 := by
  intro h_res
  rw [← mapH2_sum_eq_index_smul U 0 x (by rw [h_res, map_zero]), map_zero]

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- Let `w = k • r` be a `Γ`-invariant element of `M`, and `U` a subgroup of `Γ` that fixes `r`
and on which `k • χ` vanishes. Then the class `(χ, w) = δχ ∪ w` in `H²(Γ, M)` restricts to zero
on `U`. -/
lemma resH2_cyclicClass_eq_zero_of_nsmul_eq {χ : ↥(QZChar Γ)} {k : ℕ} {r : M.V}
    {U : Subgroup Γ} {w : M.H0} (h_w : k • r = ↑w) (h_fix : ∀ g : U, M.ρ g r = r)
    (h_kχ : ∀ g : U, k • χ.val g = 0) : M.resH2 U (cyclicClass M.ρ χ w) = 0 := by
  obtain ⟨w, _⟩ := w
  obtain rfl : k • r = w := h_w
  -- On `U` the element `r` is itself invariant, and the restricted character is killed by `k`.
  let r' : (M.restrictTo U).H0 := ⟨r, h_fix⟩
  have hχ : k • QZChar.comap (subgroupIncl U) χ = 0 := Subtype.ext (funext h_kχ)
  -- The symbol is additive in both arguments: `(χ, k • r) = (k • χ, r)` on `U`. The first step
  -- holds by definition: restricting a symbol restricts the character and the invariant.
  calc _ = cyclicClass (M.restrictTo U).ρ (QZChar.comap (subgroupIncl U) χ) (k • r') := rfl
    _ = cyclicClass (M.restrictTo U).ρ (k • QZChar.comap (subgroupIncl U) χ) r' := by
      simp only [map_nsmul, _root_.smul_apply]
    _ = 0 := by rw [hχ, map_zero, _root_.zero_apply]

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- `resH2_cyclicClass_eq_zero_of_nsmul_eq` with its two conditions on `U` (`U` fixes `r`, and
`k • χ` vanishes on `U`) joined in one hypothesis. -/
lemma resH2_cyclicClass_eq_zero {χ : ↥(QZChar Γ)} {k : ℕ} {r : M.V} {U : Subgroup Γ} :
    ∀ {w : M.H0}, (k : ℕ) • r = ↑w →
      (∀ g : U, M.ρ g r = r ∧ k • χ.val g = 0) → M.resH2 U (cyclicClass M.ρ χ w) = 0 :=
  fun h_w h_U ↦
    resH2_cyclicClass_eq_zero_of_nsmul_eq h_w (fun g ↦ (h_U g).left) fun g ↦ (h_U g).right

end New.DiscreteModule

end Corestriction

/-! ## Reduction to steps of prime index and corestriction of cocycles -/

section SylowReduction

open QuotientGroup QuotientAddGroup Subgroup

namespace New.DiscreteModule

variable {R Γ : Type} [CommRing R] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {M : DiscreteModule R Γ} [CompactSpace Γ]

/-- The group `Y ≤ Z¹(Γ, M)` of cocycles contains every coboundary and a corestriction of each
cocycle in `Y' ≤ Z¹(U, M)`, for an open subgroup `U` of `Γ`. -/
structure HoldsCorestrictions (U : OpenSubgroup Γ) (Y' : AddSubgroup (Z1 (M.restrictTo U).ρ))
    (Y : AddSubgroup (Z1 M.ρ)) : Prop where
  /-- Every coboundary `g ↦ g m - m` lies in `Y`. -/
  coboundary_mem : ∀ m : M.V, M.coboundary m ∈ Y
  /-- Each `y ∈ Y'` is the Shapiro image (restrict to `U`, evaluate at the trivial coset) of a
  cocycle `F` with values in the functions `Γ ⧸ U → M` whose sum over `Γ ⧸ U` lies in `Y`. -/
  exists_corestriction :
    ∀ y ∈ Y', ∃ F : ↥(Z1 (M.funModule U).ρ), M.shapiroZ1 U F = y ∧ (M.sum U).mapZ1 F ∈ Y

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- If the restriction of `α` to `U ⊓ V`, seen as a subgroup of `V`, vanishes, then so does
its restriction to `U ⊓ V` seen as a subgroup of `U`. -/
lemma resH2_subgroupOf_eq_zero_symm {U V : Subgroup Γ} {α : M.H2} :
    (M.restrictTo V).resH2 (U.subgroupOf V) (M.resH2 V α) = 0 →
    (M.restrictTo U).resH2 (V.subgroupOf U) (M.resH2 U α) = 0 := by
  -- Pull the vanishing class back along the identification of the two copies of `U ⊓ V`.
  let swap : V.subgroupOf U →ₜ* U.subgroupOf V :=
    .mk (.mk' (fun g ↦ ⟨⟨g, Subgroup.mem_subgroupOf.mp g.prop⟩, g.val.prop⟩) (by tauto))
      ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _ |>.subtype_mk _)
  intro h_zero
  -- By definition, restricting to `U` and then to `U ⊓ V` is the pull-back along `swap` of
  -- restricting to `V` and then to `U ⊓ V`.
  have h_comp : (M.restrictTo U).resH2 (V.subgroupOf U) (M.resH2 U α) =
      (pairMapH2 swap LinearMap.id) ((M.restrictTo V).resH2 (U.subgroupOf V) (M.resH2 V α)) := by
    induction α using QuotientAddGroup.induction_on
    rfl
  rw [h_comp, h_zero, map_zero]

/-- In a finite group `G`, let `K` be a subgroup of prime-power order `l ^ n` for a prime `l`
dividing the index `K.index`. Then `K` lies as a normal subgroup of relative index `l` in a
subgroup `L` of `G` of order `l ^ (n + 1)`. -/
private lemma exists_subgroup_card_pow_succ_normal {G : Type*} [Group G] [Finite G] {l n : ℕ}
    (hl : l.Prime) {K : Subgroup G} (hK : Nat.card K = l ^ n) (hdvd : l ∣ K.index) :
    ∃ L : Subgroup G,
      Nat.card L = l ^ (n + 1) ∧ K ≤ L ∧ K.relIndex L = l ∧ (K.subgroupOf L).Normal := by
  have pow_dvd : l ^ (n + 1) ∣ Nat.card G :=
    calc l ^ (n + 1) = Nat.card K * l := by rw [pow_succ, hK]
      _ ∣ Nat.card K * K.index := mul_dvd_mul_left (Nat.card K) hdvd
      _ = Nat.card G := K.card_mul_index
  obtain ⟨L, card_L, K_le⟩ : ∃ L : Subgroup G, Nat.card L = l ^ (n + 1) ∧ K ≤ L :=
    Sylow.exists_subgroup_card_pow_succ (hp := ⟨hl⟩) pow_dvd hK
  -- Indices multiply along `⊥ ≤ K ≤ L`: `l ^ n * [L : K] = l ^ (n + 1)`.
  have index_eq : K.relIndex L = l :=
    TauCeti.index_eq_of_natCard_eq_mul (pow_pos hl.pos n)
      ((Nat.card_congr (subgroupOfEquivOfLe K_le).toEquiv).trans hK)
      (card_L.trans (pow_succ l n))
  have h_minFac : l = (Nat.card L).minFac := by simp [card_L, hl.pow_minFac]
  have hK_normal : (K.subgroupOf L).Normal :=
    normal_of_index_eq_minFac_card (index_eq.trans h_minFac)
  exact ⟨L, card_L, K_le, index_eq, hK_normal⟩

omit [CompactSpace Γ] in
/-- The preimage in `Γ` of any subgroup `L ≤ Γ ⧸ W` is open when `W` is an open normal subgroup. -/
private lemma isOpen_comap_mk' {W : OpenSubgroup Γ} [W.Normal] (L : Subgroup (Γ ⧸ W.toSubgroup)) :
    IsOpen (SetLike.coe (comap (mk' W.toSubgroup) L)) :=
  isOpen_mono (le_comap_mk' _ L) W.isOpen'

/-- If `α - s` vanishes on the preimage of `K ≤ Γ ⧸ W` for some `s ∈ S`, then `K.index` kills the
class of `α` modulo `S`. -/
private lemma index_smul_mk'_eq_zero_of_resH2_comap (S : AddSubgroup M.H2) {α s : M.H2}
    {W : OpenSubgroup Γ} [W.Normal] (K : Subgroup (Γ ⧸ W.toSubgroup)) (hs : s ∈ S)
    (hK_dies : M.resH2 (comap (mk' W.toSubgroup) K) (α - s) = 0) :
    K.index • mk' S α = 0 := by
  let UK : OpenSubgroup Γ := ⟨comap (mk' W.toSubgroup) K, isOpen_comap_mk' K⟩
  have h_index : UK.index = K.index := by simp [UK, index_comap]
  have hs_zero : mk' S s = 0 := (eq_zero_iff s).mpr hs
  calc K.index • mk' S α = mk' S (UK.index • (α - s)) := by
        rw [map_nsmul, map_sub, hs_zero, sub_zero, h_index]
    _ = 0 := by rw [index_smul_eq_zero_of_resH2 UK hK_dies, map_zero]

omit [CompactSpace Γ] in
/-- Given `K ≤ L` in `Γ ⧸ W` with `K` normal of prime index in `L`, lifting vanishing modulo `S`
across open subgroups of prime index lifts vanishing on the preimage of `K` to the preimage of
`L`. -/
private lemma exists_resH2_comap_eq_zero_of_prime_step (S : AddSubgroup M.H2) {α s : M.H2}
    {W : OpenSubgroup Γ} [W.Normal] {K L : Subgroup (Γ ⧸ W.toSubgroup)}
    (hK_normal : (K.subgroupOf L).Normal) (h_prime : (K.relIndex L).Prime) (hs : s ∈ S)
    (hK_dies : M.resH2 (comap (mk' W.toSubgroup) K) (α - s) = 0)
    (h_step : ∀ (U : OpenSubgroup Γ) (V : OpenSubgroup U.toSubgroup) [V.Normal], W ≤ U →
      W.toSubgroup.subgroupOf U ≤ V → V.index.Prime → ∀ s ∈ S,
        (M.restrictTo U).resH2 V (M.resH2 U (α - s)) = 0 →
        ∃ s' ∈ S, M.resH2 U (α - s') = 0) :
    ∃ s' ∈ S, M.resH2 (comap (mk' W.toSubgroup) L) (α - s') = 0 := by
  let U : OpenSubgroup Γ := ⟨comap (mk' W.toSubgroup) L, isOpen_comap_mk' L⟩
  let V : OpenSubgroup U.toSubgroup :=
    ⟨(comap (mk' W.toSubgroup) K).subgroupOf U, subgroupOf_isOpen _ _ (isOpen_comap_mk' K)⟩
  have hV_normal : V.Normal := hK_normal.comap (MonoidHom.subgroupComap (mk' W.toSubgroup) L)
  have V_prime : V.index.Prime := by
    simp [U, V, ← relIndex.eq_1, relIndex_comap, map_comap_eq_self, h_prime]
  have h_dies_V : (M.restrictTo U).resH2 V (M.resH2 U (α - s)) = 0 :=
    resH2_subgroupOf_eq_zero_symm (by rw [hK_dies, map_zero])
  have hW_le_V : W.toSubgroup.subgroupOf U ≤ V := fun _ hg ↦ le_comap_mk' W.toSubgroup K hg
  exact h_step U V (le_comap_mk' W.toSubgroup L) hW_le_V V_prime s hs h_dies_V

/-- Let `S ≤ H²(Γ, M)`, and let `α` vanish on an open normal subgroup `W`. Suppose that for
all open `W ≤ V ≤ U` with `V` normal of prime index in `U`: if `α - s` vanishes on `V` for
some `s ∈ S`, then `α - s'` vanishes on `U` for some `s' ∈ S`. Then `α ∈ S`. -/
lemma mem_of_prime_step (S : AddSubgroup M.H2) {α : M.H2} {W : OpenSubgroup Γ} [W.Normal]
    (hW : M.resH2 W α = 0)
    (h_step : ∀ (U : OpenSubgroup Γ) (V : OpenSubgroup U.toSubgroup) [V.Normal], W ≤ U →
      W.toSubgroup.subgroupOf U ≤ V →
      V.index.Prime →
      ∀ s ∈ S,
        (M.restrictTo U).resH2 V (M.resH2 U (α - s)) = 0 → ∃ s' ∈ S, M.resH2 U (α - s') = 0) :
    α ∈ S := by
  -- Suppose that a prime `l` divides the order of `α` modulo `S`.
  suffices addOrderOf (mk' S α) = 1 by simpa
  refine (addOrderOf (mk' S α)).eq_one_iff_not_exists_prime_dvd.mpr fun l l_prime l_dvd ↦ ?_
  -- Take a maximal `l`-subgroup `K` of `Γ ⧸ W` on whose preimage some `α - s` dies.
  let Dies (U : Subgroup Γ) : Prop := ∃ s ∈ S, M.resH2 U (α - s) = 0
  let Good : Set (Subgroup (Γ ⧸ W.toSubgroup)) :=
    {L | ∃ n : ℕ, Dies (comap (mk' W.toSubgroup) L) ∧ Nat.card L = l ^ n}
  -- The trivial subgroup is good: its preimage is `W`, on which `α - 0` dies.
  have hW_dies : M.resH2 (comap (mk' W.toSubgroup) ⊥) (α - 0) = 0 := by
    rwa [MonoidHom.comap_bot, QuotientGroup.ker_mk', sub_zero]
  have h_bot : ⊥ ∈ Good := ⟨0, ⟨0, S.zero_mem, hW_dies⟩, by simp⟩
  obtain ⟨K, ⟨n, ⟨s, hs, hK_dies⟩, card_K⟩, K_max⟩ :
      ∃ K : Subgroup (Γ ⧸ W.toSubgroup), Maximal (· ∈ Good) K :=
    Good.toFinite.exists_maximal ⟨⊥, h_bot⟩
  -- A class that dies on an open subgroup is killed by its index. So the index of `K` kills `α`
  -- modulo `S`, `l` divides it, and `K` lies in a subgroup `L` of order `l ^ (n + 1)`.
  have index_kills : K.index • mk' S α = 0 :=
    index_smul_mk'_eq_zero_of_resH2_comap S K hs hK_dies
  obtain ⟨L, card_L, K_le, index_eq, hK_normal⟩ :
      ∃ L : Subgroup (Γ ⧸ W.toSubgroup),
        Nat.card L = l ^ (n + 1) ∧ K ≤ L ∧ K.relIndex L = l ∧ (K.subgroupOf L).Normal :=
    exists_subgroup_card_pow_succ_normal l_prime card_K
      (l_dvd.trans (addOrderOf_dvd_of_nsmul_eq_zero index_kills))
  -- `K` is normal of index `l` in `L`, so `h_step` lifts the vanishing to `L`, against maximality.
  have dies_L : Dies (comap (mk' W.toSubgroup) L) :=
    exists_resH2_comap_eq_zero_of_prime_step S hK_normal (index_eq ▸ l_prime) hs hK_dies h_step
  have L_le : L ≤ K := K_max ⟨n + 1, dies_L, card_L⟩ K_le
  exact l_prime.ne_one (index_eq.symm.trans (relIndex_eq_one.mpr L_le))

end New.DiscreteModule

end SylowReduction

end
