module

public import Mathlib.RingTheory.DualNumber
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.LinearAlgebra.FixedSubmodule
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.TotallySplit
public import Lib.Shimura.CongruenceRelation.KernelReduction
import Lib.PadicComparison.Descent.TestCategory
import Lib.Shimura.HeckeTower.Model

/-!
# Counting w-torsion points bounds a space of natural semilinear functions by n − 1

`x` is a `k`-point of a family of abelian schemes with `𝓞 E`-action (`New.ThetaObject`).
`x.groupScheme` is its abelian variety, `x.baseHom : 𝓞 E → k` is the structure map and `w` its
kernel. A morphism `specOver k C ⟶ x.groupScheme` is a `C`-point, and `placeTorsion x C` is the
`𝓞 E`-module of the `C`-points killed by `w`; `placeTorsionMap ψ` carries such points along
`ψ : C → C'`, composing with `specOver.map ψ`. The main result is
`New.Variety.finrank_le_of_placeTorsion`; there `n = Fintype.card D.Index`.

## Relation to the literature

Known; see `Lib.Shimura.Deformation.TangentBound` for sources.
-/

@[expose] public section

namespace New.Variety

open Algebra Polynomial AlgebraicGeometry CategoryTheory Fintype IsAlgClosed LinearMap minpoly
  specOver Module Submodule RingHom TrivSqZeroExt Ideal Quotient FiniteField IsLocalRing
  CartesianMonoidalCategory

variable {E : Type} [Field E] [CMBase E] {D : PEL E}
  {k : Type} [Field k]
  {Z : Scheme} {σ : Z ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers E))}
  {Y : ThetaFamily D Z σ} {x : ThetaObject Y (Spec ⟨k⟩)}

attribute [local instance low] Fintype.ofFinite in
/-- If x ↦ x^i, for a natural number i, is F-linear on an algebraically closed extension k of a
finite field F, then i is a power of |F|. -/
lemma mem_powers_card_of_isLinearMap_pow (F : Type*) {i : ℕ} [Field F] [Finite F] [Algebra F k]
    [IsAlgClosed k] (h_lin : IsLinearMap F fun a : k ↦ a ^ i) :
    i ∈ Submonoid.powers (Nat.card F) := by
  -- Let `q = card F`. The fixed points of the `F`-linear map `x ↦ x ^ (q * i)` are the `q * i`
  -- roots of a separable polynomial, and a finite `F`-space has a power of `q` elements.
  let P : F[X] := X ^ (Fintype.card F * i) - X
  have h_sep : P.Separable := galois_poly_separable _ _ (ringChar.dvd (by simp))
  -- `x ↦ x ^ i` sends `0` to `0`, so `i ≠ 0`, and `card F > 1`.
  have h_ne : Fintype.card F * i ≠ 0 ∧ Fintype.card F * i ≠ 1 := by
    simpa [one_lt_card.ne'] using h_lin.map_zero
  have h_two : 2 ≤ Fintype.card F * i := (Nat.two_le_iff _).mpr h_ne
  let Φ : k →ₗ[F] k := h_lin.mk' _ ∘ₗ frobeniusAlgHom F k
  -- the fixed points of `Φ` are the roots of `P`
  have h_roots : rootSet P k = (Φ.fixedSubmodule : Set k) := by
    simp [Φ, P, Set.ext_iff, mem_rootSet, h_sep.ne_zero, sub_eq_zero, ← pow_mul]
  let V : Submodule F k := Φ.fixedSubmodule.copy (rootSet P k) h_roots
  let V_fintype : Fintype V := rootSetFintype _ k
  have h_card : Fintype.card F * i = Fintype.card F ^ finrank F V := calc
    _ = P.natDegree := (natDegree_X_pow_sub_X h_two).symm
    _ = Fintype.card V := (card_rootSet_eq_natDegree h_sep (splits _)).symm
    _ = _ := card_eq_pow_finrank
  -- The exponent is not `0`, so one factor `q` cancels.
  have h_pos : finrank F V ≠ 0 := fun h_zero ↦ by simp [h_card, h_zero] at h_two
  have h_pow : Fintype.card F * Fintype.card F ^ (finrank F V - 1) = Fintype.card F * i :=
    (mul_pow_sub_one h_pos _).trans h_card.symm
  exact ⟨finrank F V - 1, by simpa using h_pow⟩

section UniversalPoint

variable {p : NumberField.RingOfIntegers E} (hp : x.baseHom p = 0) (hp₀ : p ≠ 0)
include hp hp₀

/-- Suppose that the kernel of `x.baseHom` contains some `p ≠ 0`. Then the finite group scheme
`placeTorsion x` is represented by a finite `k`-algebra `Γ` with a universal point `u₀`: for every
`k`-algebra `C`, evaluating at `u₀` gives a bijection `(Γ →ₐ[k] C) ≃ placeTorsion x C`. -/
private lemma exists_finite_universal_point :
    ∃ (Γ : Type) (_ : CommRing Γ) (_ : Algebra k Γ) (_ : Module.Finite k Γ)
      (u₀ : placeTorsion x Γ),
      ∀ (C : Type) [CommRing C] [Algebra k C],
        Function.Bijective fun ψ : Γ →ₐ[k] C ↦ placeTorsionMap ψ u₀ := by
  -- With `ker x.baseHom = (p, c)` the points form the kernel of the finite map `κ = (p, c)`.
  obtain ⟨c, hc⟩ := IsDedekindDomain.exists_eq_span_pair (mem_ker.mpr hp) hp₀
  let κ : x.groupScheme ⟶ MonoidalCategoryStruct.tensorObj x.groupScheme x.groupScheme :=
    lift (p • 𝟙 x.groupScheme) (c • 𝟙 x.groupScheme)
  have hκ_fin : IsFinite κ.left := by
    -- `κ` followed by the first projection is `p • 𝟙`, which is finite.
    have : IsFinite (κ.left ≫ (fst x.groupScheme x.groupScheme).left) := by
      simpa only [κ, ← Over.comp_left, lift_fst] using
        (x.isIsogeny_smul_id hp₀).toIsFinite
    exact IsFinite.of_comp κ.left (fst x.groupScheme x.groupScheme).left
  have hκ {C : Type} [CommRing C] [Algebra k C] {y : specOver k C ⟶ x.groupScheme} :
      y ∈ placeTorsion x C ↔ y ≫ κ = 0 := by
    simp [κ, placeTorsion, hc, CartesianMonoidalCategory.hom_ext_iff,
      ← torsionBySet_eq_torsionBySet_span]
  -- The kernel of `κ` is a closed subscheme `ι : Spec Γ ⟶ x.groupScheme` with `Γ` finite over `k`.
  obtain ⟨Γ, ι, _, -, _, hι, h_lift⟩ := exists_finite_kernel_ring hκ_fin
  let u₀ : placeTorsion x Γ := ⟨ι, hκ.mpr hι⟩
  refine ⟨Γ, inferInstance, inferInstance, inferInstance, u₀, fun C _ _ ↦ ⟨?_, ?_⟩⟩
  · -- `ι` is a monomorphism and `specOver.map` is injective
    intro ψ₁ ψ₂ h_eq
    have h_val : specOver.map ψ₁ ≫ ι = specOver.map ψ₂ ≫ ι := congrArg Subtype.val h_eq
    exact map_bijective.injective ((Over.mono_of_mono_left ι).right_cancellation _ _ h_val)
  · -- a point killed by `κ` factors through `ι`
    intro y
    obtain ⟨ψ, hψ⟩ := map_bijective.surjective.exists.mp (h_lift _ (hκ.mp y.prop))
    exact ⟨ψ, Subtype.ext hψ⟩

/-- Suppose that the kernel of `x.baseHom` contains some `p ≠ 0`. Then `placeTorsion x k` is finite,
and there is a local ring `B` (that of the finite group scheme `placeTorsion x` at the origin) with
a universal point `u`: a homomorphism out of `B` is determined by the image of `u`, and every point
with values in a local ring `C` that reduces to `0` along some `C → k` is such an image. -/
lemma exists_local_universal_point :
    _root_.Finite (placeTorsion x k) ∧
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : IsLocalRing B) (u : placeTorsion x B),
      (∀ {C : Type} [CommRing C] [Algebra k C],
        Function.Injective fun ψ : B →ₐ[k] C ↦ placeTorsionMap ψ u) ∧
      ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (π : C →ₐ[k] k)
          (y : placeTorsion x C),
        placeTorsionMap π y = 0 → ∃ ψ : B →ₐ[k] C, placeTorsionMap ψ u = y := by
  -- The points with values in `C` are the algebra maps `Γ → C`, with `Γ` finite over `k`.
  obtain ⟨Γ, _, _, _, u₀, h_bij⟩ := exists_finite_universal_point hp hp₀
  -- Localize `Γ` at the origin `o`.
  obtain ⟨o, ho : placeTorsionMap o u₀ = 0⟩ := (h_bij k).surjective 0
  let B : Type := Localization.AtPrime (Ideal.comap (o : Γ →+* k) ⊥)
  -- A map out of `B` is determined by its restriction to `Γ`.
  have h_inj_B {C : Type} [CommRing C] [Algebra k C] :
      Function.Injective fun ψ : B →ₐ[k] C ↦
        placeTorsionMap ψ (placeTorsionMap (algHom k Γ B) u₀) := by
    intro ψ₁ ψ₂ h_eq
    have h_comp : placeTorsionMap (ψ₁.comp (algHom k Γ B)) u₀ =
        placeTorsionMap (ψ₂.comp (algHom k Γ B)) u₀ := by simpa using h_eq
    exact Localization.algHom_ext _ ((h_bij _).injective h_comp)
  refine ⟨.of_surjective _ (h_bij k).surjective, B, _, _, inferInstance,
    placeTorsionMap (algHom k Γ B) u₀, fun h_eq ↦ h_inj_B h_eq, fun π y hy ↦ ?_⟩
  obtain ⟨ψ, rfl : placeTorsionMap ψ u₀ = y⟩ := (h_bij _).surjective y
  -- As `π ∘ ψ = o`, the map `ψ` sends elements outside the kernel of `o` to units.
  have hψ : π.comp ψ = o := (h_bij k).injective (by simp [ho, hy])
  have hπ_surj : Function.Surjective π.toRingHom := fun c ↦ ⟨_, π.commutes c⟩
  have h_unit (g : primeCompl (Ideal.comap (o : Γ →+* k) ⊥)) : IsUnit (ψ g) := by
    have h_ne : π (ψ g) ≠ 0 := (AlgHom.congr_fun hψ g).trans_ne g.prop
    exact (IsLocalHom.of_surjective π.toRingHom hπ_surj).map_nonunit _ h_ne.isUnit
  refine ⟨IsLocalization.liftAlgHom h_unit, ?_⟩
  rw [← placeTorsionMap_comp]
  congr with g
  exact IsLocalization.lift_eq h_unit g

end UniversalPoint

/-- If a nilpotent `τ` divides every element of the kernel of `z : B → k`, then `τ` generates the
`k`-algebra `B`, and each scaling `τ ↦ a • τ` extends to an endomorphism of `B`. -/
lemma adjoin_eq_top_and_exists_algHom_eq_smul {B : Type*} [CommRing B] [Algebra k B] (z : B →ₐ[k] k)
    {τ : B} {N : ℕ} (hN : τ ^ N = 0) (h_dvd : ∀ b : B, z b = 0 → τ ∣ b) :
    k[τ] = ⊤ ∧ ∀ a : k, ∃ σ : B →ₐ[k] B, σ τ = a • τ := by
  -- Descending induction: write `b = τ * d + z b`.
  have h_top : k[τ] = ⊤ :=
    Nat.rec (motive := fun m ↦ (∀ b : B, τ ^ m * b ∈ k[τ]) → k[τ] = ⊤)
      (fun h ↦ by simpa [SetLike.ext_iff] using h)
      (fun m ih h ↦ ih fun b ↦ by
        obtain ⟨d, hd⟩ := h_dvd (b - z b • 1) (by simp)
        rw [eq_add_of_sub_eq hd, mul_add, ← mul_assoc, ← pow_succ]
        exact add_mem (h d) (by simp [Subalgebra.smul_mem, pow_mem])) N (by simp [hN])
  -- The minimal polynomial of `τ` is a power of `X`, so it also kills `a • τ`.
  obtain ⟨m, -, hm⟩ := (dvd_prime_pow prime_X N).mp (dvd k τ (by simp [hN]))
  let pb := PowerBasis.ofAdjoinEqTop (ne_zero_iff.mp (by simp [hm.eq_zero_iff])) h_top
  exact ⟨h_top, fun a ↦ ⟨pb.lift (a • τ) (aeval_eq_zero_of_dvd_aeval_eq_zero hm.dvd' <| by
    simp [_root_.smul_pow, (by simpa [dvd_iff] using hm.dvd : τ ^ m = 0)]), pb.lift_gen _ _⟩⟩

/-- Iterated divisibility by a nilpotent element forces vanishing. -/
lemma eq_zero_of_dvd_cofactor {B : Type*} [MonoidWithZero B] {τ b : B} {N : ℕ} (hN : τ ^ N = 0)
    (h_dvd : ∀ (i : ℕ) (g : B), b = τ ^ i * g → τ ^ i ≠ 0 → τ ∣ g) :
    b = 0 := by
  have h_pow (i : ℕ) : τ ^ i ∣ b := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨g, hg⟩ := ih
      by_cases hi : τ ^ i = 0
      · simp [hg, hi]
      · simpa only [hg, pow_succ] using mul_dvd_mul_left _ (h_dvd i g hg hi)
  simpa [hN] using h_pow N

/-- Facts on a `k`-algebra `B` with a point `u` of `placeTorsion x`, a map `s : B → k[ε]` and
an element `τ`, relative to a line `L` of tangent vectors of `x.groupScheme` at `0`: `u` is
universal (as in `exists_local_universal_point`), `s` sends `u` to `L 1`, and `τ` is a nilpotent
local parameter of `B` that `s` sends to a nonzero multiple of `ε`. -/
structure IsLocalParameter (L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)) (N : ℕ)
    {B : Type} [CommRing B] [Algebra k B] (u : placeTorsion x B) (s : B →ₐ[k] TrivSqZeroExt k k)
    (τ : B) : Prop where
  /-- A homomorphism out of `B` is determined by the image of `u`. -/
  injective : ∀ {C : Type} [CommRing C] [Algebra k C],
    Function.Injective fun ψ : B →ₐ[k] C ↦ placeTorsionMap ψ u
  /-- A point over a local `C` that reduces to `0` along `π : C → k` is an image of `u`. -/
  exists_map_eq : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (π : C →ₐ[k] k)
    (y : placeTorsion x C), placeTorsionMap π y = 0 → ∃ ψ : B →ₐ[k] C, placeTorsionMap ψ u = y
  /-- `s` sends `u` to the tangent vector `L 1`. -/
  val_eq : (placeTorsionMap s u).val = L 1
  /-- Scaling `ε` by `a` then sends `u` to `L a`. -/
  val_map_eq : ∀ a : k,
    (placeTorsionMap (TrivSqZeroExt.map (a • LinearMap.id)) (placeTorsionMap s u)).val = L a
  /-- `s τ` has no constant term. -/
  fst_eq_zero : (s τ).fst = 0
  /-- `s τ` has a nonzero `ε`-term. -/
  snd_ne_zero : (s τ).snd ≠ 0
  /-- `τ` is nilpotent of order at most `N`. -/
  pow_eq_zero : τ ^ N = 0
  /-- `τ` divides every element of `B` that `s` sends to a multiple of `ε`. -/
  dvd_of_fst_eq_zero : ∀ b : B, (s b).fst = 0 → τ ∣ b

/-- Scaling the parameter lifts every tangent vector `L a` to a point over `B`. -/
lemma IsLocalParameter.exists_lift
    {L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)} {N : ℕ} {B : Type}
    [CommRing B] [Algebra k B] {u : placeTorsion x B} {s : B →ₐ[k] TrivSqZeroExt k k} {τ : B}
    (self : IsLocalParameter L N u s τ) (a : k) :
    ∃ y : placeTorsion x B, (placeTorsionMap s y).val = L a := by
  obtain ⟨h_top, h_scale⟩ := adjoin_eq_top_and_exists_algHom_eq_smul ((fstHom k k k).comp s)
    self.pow_eq_zero self.dvd_of_fst_eq_zero
  obtain ⟨σ, hσ⟩ := h_scale a
  have h_gen : ∀ b ∈ ({τ} : Set B), s.comp σ b = (TrivSqZeroExt.map (a • .id)).comp s b := by
    simp [TrivSqZeroExt.ext_iff, hσ, self.fst_eq_zero]
  have h_eq : s.comp σ = (TrivSqZeroExt.map (a • .id)).comp s :=
    AlgHom.ext_of_adjoin_eq_top h_top h_gen
  refine ⟨placeTorsionMap σ u, ?_⟩
  rw [← placeTorsionMap_comp, h_eq, placeTorsionMap_comp, self.val_map_eq]

/-- Let `ker x.baseHom` contain `p ≠ 0`, and let `L` be a line of tangent vectors of `x.groupScheme`
at `0` (`L 1 ≠ 0`, each `L m` reduces to `0`) on which `𝓞 E` acts through `x.baseHom`, scaled by
the maps `ε ↦ m ε`. Let `ν` map a type `T` to the `k`-points of `placeTorsion x` such that every
point `z` over a local `k`-algebra with a `k`-point `π` has a parameter `t` with `π t = 0` and
`t ^ N = 0`, `N` the size of the fibre of `ν` over the reduction of `z`, and with `z` zero
modulo `t` when its reduction is `0` (`h_param`). Then some local `k`-algebra `B`, point `u`, map
`s : B → k[ε]` and element `τ` satisfy `IsLocalParameter` for `L` and the fibre of `ν` over `0`. -/
lemma exists_isLocalParameter {p : NumberField.RingOfIntegers E} (hp : x.baseHom p = 0)
    (hp₀ : p ≠ 0) {L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)} (hL_ne : L 1 ≠ 0)
    (hL_fst : ∀ m : k, specOver.map (fstHom k k k) ≫ L m = 0)
    (hL_smul : ∀ (a : NumberField.RingOfIntegers E) (m : k),
      a • L m = L (((algebraMap k k).comp x.baseHom) a * m))
    (hL_map : ∀ m : k,
      specOver.map (AlgHom.restrictScalars k (TrivSqZeroExt.map (m • LinearMap.id))) ≫ L 1 = L m)
    {T : Type} (ν : T → placeTorsion x k)
    (h_param : ∀ (B : Type) [CommRing B] [IsLocalRing B] [Algebra k B] (z : placeTorsion x B)
      (π : B →ₐ[k] k), ∃ t : B, π t = 0 ∧ t ^ Nat.card {t' : T // ν t' = placeTorsionMap π z} = 0 ∧
        (placeTorsionMap π z = 0 → ∀ (C : Type) [CommRing C] [Algebra k C] (G : B →ₐ[k] C),
          G t = 0 → placeTorsionMap G z = 0)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : IsLocalRing B) (u : placeTorsion x B)
      (s : B →ₐ[k] TrivSqZeroExt k k) (τ : B),
      IsLocalParameter L (Nat.card {t' : T // ν t' = 0}) u s τ := by
  obtain ⟨-, B, _, _, _, u, h_inj, h_fac⟩ := exists_local_universal_point hp hp₀
  -- The tangent vector `L 1` is given by `s : B → k[ε]`, and `z` is the origin.
  have hL_mem : L 1 ∈ placeTorsion x (TrivSqZeroExt k k) := by simp +contextual [hL_smul]
  obtain ⟨s, hs⟩ : ∃ s : B →ₐ[k] TrivSqZeroExt k k, (placeTorsionMap s u).val = L 1 :=
    (h_fac _ ⟨L 1, hL_mem⟩ (Subtype.ext (hL_fst 1))).imp fun _ ↦ congrArg Subtype.val
  have hs_map (a : k) :
      (placeTorsionMap (TrivSqZeroExt.map (a • .id)) (placeTorsionMap s u)).val = L a := by
    rw [← hL_map a, ← hs]; rfl
  let z : B →ₐ[k] k := (fstHom k k k).comp s
  have h_fst_u : specOver.map (fstHom k k k) ≫ (placeTorsionMap s u).val = 0 := by rw [hs, hL_fst]
  have hz : placeTorsionMap z u = 0 := (placeTorsionMap_comp ..).trans (Subtype.ext h_fst_u)
  -- `τ` vanishes at the origin, `u ≡ 0` modulo `τ`, and `τ ^ N = 0` where `N` is the size of the
  -- fibre of `ν` over `0`.
  obtain ⟨τ, hτ_fst : (s τ).fst = 0, hN, hτ_zero⟩ := h_param B u z
  rw [hz] at hN
  replace hτ_zero : ∀ (C : Type) [CommRing C] [Algebra k C] (G : B →ₐ[k] C),
      G τ = 0 → placeTorsionMap G u = 0 := hτ_zero hz
  -- Modulo `τ` the universal point is `0`, so `τ` generates the maximal ideal.
  have h_dvd (b : B) (hb : (s b).fst = 0) : τ ∣ b := by
    have h_pts : placeTorsionMap (mkₐ k (.span {τ})) u =
        placeTorsionMap ((ofId k (B ⧸ Ideal.span {τ})).comp z) u := by
      simp [hz, hτ_zero]
    have h_eq : mkₐ k (.span {τ}) = .comp (ofId k (B ⧸ Ideal.span {τ})) z := h_inj h_pts
    simpa [z, hb, eq_zero_iff_dvd] using AlgHom.congr_fun h_eq b
  have hτ_snd : (s τ).snd ≠ 0 := fun h_snd ↦
    -- otherwise `s τ = 0`, so `s` kills `u` and `L 1 = 0`
    hL_ne (by simp [← hs, hτ_zero _ s (ext hτ_fst h_snd)])
  exact ⟨B, inferInstance, inferInstance, inferInstance, u, s, τ,
    { injective := fun h_eq ↦ h_inj h_eq, exists_map_eq := h_fac, val_eq := hs,
      val_map_eq := hs_map, fst_eq_zero := hτ_fst, snd_ne_zero := hτ_snd, pow_eq_zero := hN,
      dvd_of_fst_eq_zero := h_dvd }⟩

/-- For `u`, `s`, `τ` satisfying `IsLocalParameter` relative to a tangent line `L`, a function
`f₀ : placeTorsion x B → B` natural under endomorphisms of `B` at `u` with `f₀ u = τ ^ i * g`, and
a functional `γ : Dual k B` reading the coefficient of `τ ^ i` in multiples of `τ ^ i`, if `L a`
reduces to `0` and `y : placeTorsion x B` lifts `L a` along `s`, then
`γ (f₀ y) = a ^ i * (s g).fst`. -/
private lemma IsLocalParameter.coeff_lift_eq
    {L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)} {N : ℕ}
    {B : Type} [CommRing B] [Algebra k B] [IsLocalRing B]
    {u : placeTorsion x B} {s : B →ₐ[k] TrivSqZeroExt k k} {τ : B}
    (hT : IsLocalParameter L N u s τ)
    (f₀ : placeTorsion x B → B) (hf₀ : ∀ ψ : B →ₐ[k] B, f₀ (placeTorsionMap ψ u) = ψ (f₀ u))
    {i : ℕ} {g : B} (h_factor : f₀ u = τ ^ i * g)
    {γ : Dual k B} (hγ : ∀ b : B, γ (τ ^ i * b) = (s b).fst)
    {a : k} (hL_fst : specOver.map (fstHom k k k) ≫ L a = 0)
    {y : placeTorsion x B} (hy : (placeTorsionMap s y).val = L a) :
    γ (f₀ y) = a ^ i * (s g).fst := by
  have hy_fst : specOver.map (fstHom k k k) ≫ (placeTorsionMap s y).val = 0 := by
    rw [hy, hL_fst]
  obtain ⟨ψ, rfl⟩ := hT.exists_map_eq ((fstHom k k k).comp s) y
    ((placeTorsionMap_comp ..).trans (Subtype.ext hy_fst))
  have h_comp : s.comp ψ = (TrivSqZeroExt.map (a • .id)).comp s := by
    simpa only [← placeTorsionMap_comp, ← hT.val_map_eq, SetLike.coe_eq_coe,
      hT.injective.eq_iff] using hy
  have hψ (b : B) : s (ψ b) = TrivSqZeroExt.map (a • .id) (s b) := AlgHom.congr_fun h_comp b
  obtain ⟨b, hb⟩ : τ ∣ ψ τ := hT.dvd_of_fst_eq_zero _ (by simp [hψ, hT.fst_eq_zero])
  have hb_fst : (s b).fst = a := by
    simpa [hb, hT.fst_eq_zero, hT.snd_ne_zero, mul_comm] using congrArg TrivSqZeroExt.snd (hψ τ)
  have h_apply : f₀ (placeTorsionMap ψ u) = τ ^ i * (b ^ i * ψ g) := by
    rw [hf₀, h_factor, map_mul, map_pow, hb, mul_pow, mul_assoc]
  rw [h_apply, hγ]
  simp [hψ, hb_fst]

/-- The residue ring `𝓞 E ⧸ ker x.baseHom` at `x`. -/
private abbrev baseResidueRing (x : ThetaObject Y (Spec ⟨k⟩)) : Type :=
  NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom

/-- When `ker x.baseHom ≠ ⊥`, the kernel of `x.baseHom` is a maximal ideal of `𝓞 E`. -/
private lemma isMaximal_ker_baseHom (h_ker : RingHom.ker x.baseHom ≠ ⊥) :
    (RingHom.ker x.baseHom).IsMaximal :=
  (ker_isPrime x.baseHom).isMaximal h_ker

/-- Suppose `ker x.baseHom ≠ ⊥`, `k` is algebraically closed, `L` is a tangent line on which `𝓞 E`
acts through `x.baseHom`, and every `L a` lifts along `s : B → k[ε]` to a point of
`placeTorsion x B`. If an `x.baseHom`-semilinear map `φ : placeTorsion x B →ₛₗ[x.baseHom] k` and a
nonzero scalar `c : k` satisfy `φ y = a ^ i * c` on every lift `y` of `L a`, then `i` is a power
of the cardinality of the residue field `baseResidueRing x`. -/
private lemma mem_powers_card_of_exists_lift_eq_pow_mul (h_ker : RingHom.ker x.baseHom ≠ ⊥)
    [IsAlgClosed k] {L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)}
    (hL_smul : ∀ (a : NumberField.RingOfIntegers E) (m : k),
      a • L m = L (((algebraMap k k).comp x.baseHom) a * m))
    {B : Type} [CommRing B] [Algebra k B] {s : B →ₐ[k] TrivSqZeroExt k k}
    (h_lift : ∀ a : k, ∃ y : placeTorsion x B, (placeTorsionMap s y).val = L a)
    (φ : placeTorsion x B →ₛₗ[x.baseHom] k) {c : k} (hc : c ≠ 0) {i : ℕ}
    (h_coeff : ∀ (y : placeTorsion x B) (a : k),
      (placeTorsionMap s y).val = L a → φ y = a ^ i * c) :
    i ∈ Submonoid.powers (Nat.card (baseResidueRing x)) := by
  -- `pt a` lifts the tangent vector `L a` to `B`.
  choose pt h_pt using h_lift
  have := isMaximal_ker_baseHom h_ker
  let : Field (baseResidueRing x) := Quotient.field _
  algebraize [x.baseHom.kerLift]
  have h_pow_eq_div (y : placeTorsion x B) (a : k) (hy : (placeTorsionMap s y).val = L a) :
      a ^ i = φ y / c :=
    eq_div_of_mul_eq hc (h_coeff y a hy).symm
  -- Semilinearity of `φ` makes `a ↦ a ^ i` linear over `baseResidueRing x`, so `i` is a power of
  -- its cardinality.
  have h_lin : IsLinearMap (baseResidueRing x) fun a : k ↦ a ^ i := by
    refine ⟨fun a b ↦ ?_, Quot.ind fun a b ↦ ?_⟩
    · rw [h_pow_eq_div (pt a + pt b) (a + b) (by simp [h_pt])]
      simp [h_pow_eq_div _ _ (h_pt _), add_div]
    · -- The scalar `a` of `baseResidueRing x` acts on `k` through `x.baseHom`.
      change (x.baseHom a * b) ^ i = x.baseHom a * b ^ i
      rw [h_pow_eq_div (a • pt b) (x.baseHom a * b) (by simp [h_pt, hL_smul]),
        h_pow_eq_div _ _ (h_pt b)]
      simp [mul_div_assoc, smul_eq_mul]
  exact mem_powers_card_of_isLinearMap_pow (baseResidueRing x) h_lin

/-- If `f` vanishes at `l` on the universal point `u` and all constant points, it vanishes at
`l` on every point over a local `k`-algebra admitting a `k`-algebra map to `k`. Such a point is a
constant point plus one that factors through `u`. -/
private lemma apply_eq_zero_of_apply_universal_eq_zero {B : Type} [CommRing B] [Algebra k B]
    [IsLocalRing B] {u : placeTorsion x B}
    (h_fac : ∀ {C : Type} [CommRing C] [Algebra k C] [IsLocalRing C] (π : C →ₐ[k] k)
      (y : placeTorsion x C), placeTorsionMap π y = 0 → ∃ ψ : B →ₐ[k] C, placeTorsionMap ψ u = y)
    {W : Type*} [AddCommGroup W] [Module k W]
    (f : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C],
      placeTorsion x C →ₛₗ[x.baseHom] W →ₗ[k] C)
    (hf : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [IsLocalRing C]
      [IsLocalRing C'] (ψ : C →ₐ[k] C') (z : ↥(placeTorsion x C)) (l : W),
      f C' (placeTorsionMap ψ z) l = ψ (f C z l))
    {l : W} (h_zero : f B u l = 0) (h_const : ∀ y : placeTorsion x k, f k y l = 0)
    (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] (π : C →ₐ[k] k)
    (y : placeTorsion x C) :
    f C y l = 0 := by
  have h_red : placeTorsionMap π (y - placeTorsionMap (ofId k C) (placeTorsionMap π y)) = 0 := by
    -- `↓`: after `map_sub` splits the difference, simp must form `π ∘ ofId` before the inner
    -- `ofId ∘ π`.
    simp [↓map_sub, ↓← placeTorsionMap_comp]
  obtain ⟨ψ, hψ⟩ := h_fac π _ h_red
  have h_diff : f C (y - placeTorsionMap (ofId k C) (placeTorsionMap π y)) l = 0 := by
    rw [← hψ, hf, h_zero, map_zero]
  simpa only [map_sub, LinearMap.sub_apply, hf (ofId k C), h_const, map_zero, sub_zero] using h_diff

/-- Under `IsLocalParameter`, if `f₀ : placeTorsion x B →ₛₗ[x.baseHom] B` is natural at `u`, has
vanishing dual-number component `(s (f₀ u)).snd = 0`, and has vanishing `τ ^ q ^ j`-coefficients for
`j > 0` (`τ ^ q ^ j ≠ 0`), then in any factorisation `f₀ u = τ ^ i * g` with `τ ^ i ≠ 0` the
cofactor `g` vanishes at the closed point (`(s g).fst = 0`). -/
private lemma fst_eq_zero_of_eq_pow_mul_of_isLocalParameter (h_ker : RingHom.ker x.baseHom ≠ ⊥)
    [IsAlgClosed k] {L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)}
    (hL_fst : ∀ m : k, specOver.map (fstHom k k k) ≫ L m = 0)
    (hL_smul : ∀ (a : NumberField.RingOfIntegers E) (m : k),
      a • L m = L (((algebraMap k k).comp x.baseHom) a * m))
    {N : ℕ} {B : Type} [CommRing B] [Algebra k B] [IsLocalRing B] {u : placeTorsion x B}
    {s : B →ₐ[k] TrivSqZeroExt k k} {τ : B} (hT : IsLocalParameter L N u s τ)
    {γ : ℕ → Dual k B} (hγ : ∀ i : ℕ, τ ^ i ≠ 0 → ∀ b : B, γ i (τ ^ i * b) = (s b).fst)
    (f₀ : placeTorsion x B →ₛₗ[x.baseHom] B)
    (h_nat : ∀ ψ : B →ₐ[k] B, f₀ (placeTorsionMap ψ u) = ψ (f₀ u))
    (h_snd : (s (f₀ u)).snd = 0)
    (h_coeff_zero : ∀ j : ℕ, 0 < j →
      τ ^ Nat.card (NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom) ^ j ≠ 0 →
      γ (Nat.card (NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom) ^ j) (f₀ u) = 0)
    {i : ℕ} {g : B} (h_factor : f₀ u = τ ^ i * g) (hi : τ ^ i ≠ 0) :
    (s g).fst = 0 := by
  by_contra hg
  -- On a lift `y` of `L a`, the `τ ^ i`-coefficient `φ y = γ i (f₀ y)` scales by `a ^ i`.
  let φ : placeTorsion x B →ₛₗ[x.baseHom] k := γ i ∘ₛₗ f₀
  have h_coeff (y : placeTorsion x B) (a : k) (hy : (placeTorsionMap s y).val = L a) :
      φ y = a ^ i * (s g).fst :=
    hT.coeff_lift_eq f₀ h_nat h_factor (hγ i hi) (hL_fst a) hy
  -- `(s (f₀ u)).snd = 0` excludes a linear term.
  have hi_ne : i ≠ 1 := by
    rintro rfl
    simp [h_factor, hT.fst_eq_zero, hT.snd_ne_zero, hg] at h_snd
  -- Semilinearity of `φ` (with scalar `(s g).fst ≠ 0`) makes `a ↦ a ^ i` linear over the
  -- residue field `𝓞 E ⧸ ker x.baseHom`, so `i` is a power of its cardinality.
  obtain ⟨j, rfl⟩ :
      i ∈ Submonoid.powers
        (Nat.card (NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom)) :=
    mem_powers_card_of_exists_lift_eq_pow_mul h_ker hL_smul hT.exists_lift φ hg h_coeff
  have hj : 0 < j := j.pos_of_ne_zero fun hj_zero ↦ hi_ne (by simp [hj_zero])
  exact hg (by rw [← hγ _ hi, ← h_factor, h_coeff_zero j hj hi])

/-- Under `IsLocalParameter`, a semilinear map `f₀ : placeTorsion x B →ₛₗ[x.baseHom] B` natural at
`u` whose value `f₀ u` has vanishing dual-number component `(s (f₀ u)).snd = 0` and vanishing
`τ ^ q ^ j`-coefficients for `j > 0` (`τ ^ q ^ j ≠ 0`) satisfies `f₀ u = 0`. -/
private lemma apply_universal_eq_zero_of_isLocalParameter (h_ker : RingHom.ker x.baseHom ≠ ⊥)
    [IsAlgClosed k] {L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)}
    (hL_fst : ∀ m : k, specOver.map (fstHom k k k) ≫ L m = 0)
    (hL_smul : ∀ (a : NumberField.RingOfIntegers E) (m : k),
      a • L m = L (((algebraMap k k).comp x.baseHom) a * m))
    {N : ℕ} {B : Type} [CommRing B] [Algebra k B] [IsLocalRing B] {u : placeTorsion x B}
    {s : B →ₐ[k] TrivSqZeroExt k k} {τ : B} (hT : IsLocalParameter L N u s τ)
    {γ : ℕ → Dual k B} (hγ : ∀ i : ℕ, τ ^ i ≠ 0 → ∀ b : B, γ i (τ ^ i * b) = (s b).fst)
    (f₀ : placeTorsion x B →ₛₗ[x.baseHom] B)
    (h_nat : ∀ ψ : B →ₐ[k] B, f₀ (placeTorsionMap ψ u) = ψ (f₀ u))
    (h_snd : (s (f₀ u)).snd = 0)
    (h_coeff_zero : ∀ j : ℕ, 0 < j →
      τ ^ Nat.card (NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom) ^ j ≠ 0 →
      γ (Nat.card (NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom) ^ j) (f₀ u) = 0) :
    f₀ u = 0 := by
  -- The key step: `f₀ u` has no lowest term `τ ^ i * g` with `g` a unit.
  have h_lowest (i : ℕ) (g : B) (h_factor : f₀ u = τ ^ i * g) (hi : τ ^ i ≠ 0) :
      (s g).fst = 0 :=
    fst_eq_zero_of_eq_pow_mul_of_isLocalParameter h_ker hL_fst hL_smul hT hγ f₀ h_nat h_snd
      h_coeff_zero h_factor hi
  -- As `τ` is nilpotent and generates the maximal ideal, `f₀ u` vanishes.
  exact eq_zero_of_dvd_cofactor hT.pow_eq_zero fun i g hg hi ↦
    hT.dvd_of_fst_eq_zero g (h_lowest i g hg hi)

/-- The main step of `finrank_le_of_placeTorsion`. Let `u`, `s`, `τ` satisfy `IsLocalParameter`
for the tangent line `L`, let `γ i` read the coefficient of `τ ^ i` (`hγ`), and let `f` be as in
`finrank_le_of_placeTorsion`. If `l` gives `0` at every `k`-point and the coefficient of
`τ ^ q ^ j` in `f B u l` is `0` for every `j > 0` with `τ ^ q ^ j ≠ 0`, with `q` the norm of
`w = ker x.baseHom`, then `l = 0`: a lowest term of `f B u l` would have degree `q ^ j` with
`j > 0`. -/
lemma eq_zero_of_isLocalParameter (h_ker : RingHom.ker x.baseHom ≠ ⊥)
    [IsAlgClosed k] {L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)}
    (hL_fst : ∀ m : k, specOver.map (fstHom k k k) ≫ L m = 0)
    (hL_smul : ∀ (a : NumberField.RingOfIntegers E) (m : k),
      a • L m = L (((algebraMap k k).comp x.baseHom) a * m))
    {N : ℕ} {B : Type} [CommRing B] [Algebra k B] [IsLocalRing B] {u : placeTorsion x B}
    {s : B →ₐ[k] TrivSqZeroExt k k} {τ : B} (hT : IsLocalParameter L N u s τ)
    {γ : ℕ → Dual k B} (hγ : ∀ i : ℕ, τ ^ i ≠ 0 → ∀ b : B, γ i (τ ^ i * b) = (s b).fst)
    {W : Type*} [AddCommGroup W] [Module k W]
    (f : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C],
      placeTorsion x C →ₛₗ[x.baseHom] W →ₗ[k] C)
    (hf : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [IsLocalRing C]
      [IsLocalRing C'] (ψ : C →ₐ[k] C') (z : ↥(placeTorsion x C)) (l : W),
      f C' (placeTorsionMap ψ z) l = ψ (f C z l))
    (hf_tangent : ∀ z : placeTorsion x (TrivSqZeroExt k k),
      specOver.map (fstHom k k k) ≫ z.val = 0 → f (TrivSqZeroExt k k) z = 0)
    (h_sep : ∀ l : W,
      (∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] [Module.Finite k C]
        (z : ↥(placeTorsion x C)), f C z l = 0) → l = 0)
    {l : W} (h_const : ∀ y : placeTorsion x k, f k y l = 0)
    (h_coeff_zero : ∀ j : ℕ, 0 < j →
      τ ^ Nat.card (NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom) ^ j ≠ 0 →
      γ (Nat.card (NumberField.RingOfIntegers E ⧸ RingHom.ker x.baseHom) ^ j) (f B u l) = 0) :
    l = 0 := by
  have h_snd : (s (f B u l)).snd = 0 := by
    rw [← hf s u l, hf_tangent _ (by rw [hT.val_eq, hL_fst])]
    rfl
  have h_zero : f B u l = 0 :=
    apply_universal_eq_zero_of_isLocalParameter h_ker hL_fst hL_smul hT hγ (applyₗ l ∘ₛₗ f B)
      (fun ψ ↦ hf ψ u l) h_snd h_coeff_zero
  -- A point over a finite local `C` is a constant point plus one that factors through `u`.
  exact h_sep l fun C _ _ _ _ y ↦
    apply_eq_zero_of_apply_universal_eq_zero hT.exists_map_eq f hf h_zero h_const C
      (lift.comp (mkₐ k (maximalIdeal C))) y

/-- For a local `k`-algebra `B`, a `k`-algebra map `z : B →ₐ[k] k`, and a nonzero element `t : B`,
there is a `k`-linear functional `γ : Dual k B` with `γ (t * b) = z b` for all `b : B`. -/
private lemma exists_dual_mul_eq {B : Type*} [CommRing B] [Algebra k B] [IsLocalRing B]
    (z : B →ₐ[k] k) {t : B} (ht : t ≠ 0) :
    ∃ γ : Dual k B, ∀ b : B, γ (t * b) = z b := by
  have hz_surj : Function.Surjective z.toRingHom := fun c ↦ ⟨algebraMap k B c, z.commutes' c⟩
  have h_ann (a : B) (ha : t * a = 0) : z a = 0 :=
    (ker_eq_maximalIdeal z.toRingHom hz_surj).ge fun ha_unit ↦ ht (ha_unit.mul_left_eq_zero.mp ha)
  obtain ⟨γ, hγ⟩ : ∃ γ : Dual k B, (mulLeft k t).dualMap γ = z.toLinearMap :=
    (mulLeft k t).range_dualMap_eq_dualAnnihilator_ker.ge
      ((mem_dualAnnihilator z.toLinearMap).mpr h_ann)
  exact ⟨γ, fun b ↦ DFunLike.congr_fun hγ b⟩

/-- Suppose `w = ker x.baseHom` is nonzero and `placeTorsion x k` is finite. Let `W` be a
`k`-vector space, `g : placeTorsion x k →ₛₗ[x.baseHom] W →ₗ[k] k` an `x.baseHom`-semilinear map,
`c : ℕ → Dual k W` a family of `k`-linear functionals, and `m : ℕ`. If every `l : W`
with `g y l = 0` for all `y : placeTorsion x k` and `c j l = 0` for all `0 < j < m` satisfies
`l = 0`, then `Module.finrank k W ≤ Module.finrank (𝓞 E ⧸ w) (placeTorsion x k) + (m - 1)`. -/
private lemma finrank_le_of_semilinear_and_dual (h_ker : RingHom.ker x.baseHom ≠ ⊥)
    [_root_.Finite (placeTorsion x k)] {W : Type*} [AddCommGroup W] [Module k W]
    (g : placeTorsion x k →ₛₗ[x.baseHom] W →ₗ[k] k) (c : ℕ → Dual k W) {m : ℕ}
    (h_zero : ∀ l : W, (∀ y : placeTorsion x k, g y l = 0) →
      (∀ j : ℕ, 0 < j → j < m → c j l = 0) → l = 0) :
    Module.finrank k W ≤ Module.finrank (baseResidueRing x) (placeTorsion x k) + (m - 1) := by
  have := isMaximal_ker_baseHom h_ker
  let : Field (baseResidueRing x) := Quotient.field _
  algebraize [x.baseHom.kerLift]
  -- `Φ l` lists the values `y ↦ g y l` on `k`-points and the functionals `c j` for `0 < j < m`.
  let Φ : W →ₗ[k] (placeTorsion x k →ₗ[baseResidueRing x] k) × (Set.Ioo 0 m → k) :=
    -- The `baseResidueRing x`-linear map `z ↦ g z`; semilinearity along `x.baseHom` is linearity.
    (⟨g.toAddHom, Quot.ind fun a z ↦ g.map_smul' a z⟩ :
      placeTorsion x k →ₗ[baseResidueRing x] W →ₗ[k] k).flip.prod
      (.pi fun j : Set.Ioo 0 m ↦ c j.val)
  -- The target has dimension `d + (m - 1)`, with `d` the dimension of `placeTorsion x k`.
  have h_dim :
      finrank k ((placeTorsion x k →ₗ[baseResidueRing x] k) × (Set.Ioo 0 m → k)) =
        finrank (baseResidueRing x) (placeTorsion x k) + (m - 1) := by
    simp [finrank_linearMap]
  refine (Φ.finrank_le_finrank_of_injective ((injective_iff_map_eq_zero _).mpr fun l hl ↦ ?_)).trans
    h_dim.le
  -- `Φ l = 0`: `l` vanishes under `g y` at every `k`-point and under every `c j` (`0 < j < m`).
  have h_const (y : placeTorsion x k) : g y l = 0 := LinearMap.congr_fun (congrArg Prod.fst hl) y
  exact h_zero l h_const fun j hj hj_lt ↦ congrFun (congrArg Prod.snd hl) ⟨j, hj, hj_lt⟩

/-- Let `F` be a finite field of order `q`, `V` an `F`-vector space, and `ν : A →+ V` a
surjective homomorphism from an additive group of order `q ^ n`. If `τ ^ #ker ν = 0` in a monoid
with zero `B`, then every `i` with `τ ^ q ^ i ≠ 0` satisfies `i < n - finrank F V`. -/
private lemma lt_sub_finrank_of_pow_ne_zero {F V A B : Type*} [Field F] [_root_.Finite F]
    [AddCommGroup V] [Module F V] [AddCommGroup A]
    [MonoidWithZero B] {n : ℕ} {ν : A →+ V} (hν : Function.Surjective ν)
    (hA : Nat.card A = Nat.card F ^ n) {τ : B} (hτ : τ ^ Nat.card {t : A // ν t = 0} = 0)
    {i : ℕ} (hi : τ ^ Nat.card F ^ i ≠ 0) :
    i < n - Module.finrank F V := by
  have hA_ne : Nat.card A ≠ 0 := hA.trans_ne (pow_ne_zero n Nat.card_pos.ne')
  let : Finite A := Nat.finite_of_card_ne_zero hA_ne
  let : Finite V := Finite.of_surjective ν hν
  have h_count : Nat.card F ^ n = Nat.card ν.ker * Nat.card F ^ finrank F V := by
    rw [← natCard_eq_pow_finrank, AddSubgroup.card_ker_mul_card_of_surjective hν, hA]
  have h_lt_card : Nat.card F ^ i < Nat.card ν.ker := by
    simpa using (fun h_le ↦ pow_eq_zero_of_le h_le hτ).mt hi
  rw [lt_tsub_iff_right, ← pow_lt_pow_iff_right₀ (Finite.one_lt_card (α := F)), pow_add, h_count]
  exact Nat.mul_lt_mul_of_pos_right h_lt_card (pow_pos Nat.card_pos _)

/-- Given a local parameter `(B, u, s, τ)` for the tangent line `L` whose nilpotency order is the
fibre cardinality of a surjective reduction map `ν` from `w`-torsion sections to `k`-points, the
space `W` of functionals `f` as in `finrank_le_of_placeTorsion` has `dim W ≤ card D.Index - 1`. -/
private lemma finrank_le_of_isLocalParameter (h_ker : RingHom.ker x.baseHom ≠ ⊥)
    [IsAlgClosed k] [_root_.Finite (placeTorsion x k)]
    {L : k →+ (specOver k (DualNumber k) ⟶ x.groupScheme)}
    (hL_fst : ∀ m : k, specOver.map (fstHom k k k) ≫ L m = 0)
    (hL_smul : ∀ (a : NumberField.RingOfIntegers E) (m : k),
      a • L m = L (((algebraMap k k).comp x.baseHom) a * m))
    {ν : torsionBySet (NumberField.RingOfIntegers E) (AdelicTorsion E D.Index)
        (RingHom.ker x.baseHom : Set (NumberField.RingOfIntegers E)) →+ placeTorsion x k}
    (hν : Function.Surjective ν)
    {B : Type} [CommRing B] [Algebra k B] [IsLocalRing B] {u : placeTorsion x B}
    {s : B →ₐ[k] TrivSqZeroExt k k} {τ : B}
    (hT : IsLocalParameter L (Nat.card {t // ν t = 0}) u s τ)
    {W : Type*} [AddCommGroup W] [Module k W]
    (f : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C],
      placeTorsion x C →ₛₗ[x.baseHom] W →ₗ[k] C)
    (hf : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [IsLocalRing C]
      [IsLocalRing C'] (ψ : C →ₐ[k] C') (z : ↥(placeTorsion x C)) (l : W),
      f C' (placeTorsionMap ψ z) l = ψ (f C z l))
    (hf_tangent : ∀ z : placeTorsion x (TrivSqZeroExt k k),
      specOver.map (fstHom k k k) ≫ z.val = 0 → f (TrivSqZeroExt k k) z = 0)
    (h_sep : ∀ l : W,
      (∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] [Module.Finite k C]
        (z : ↥(placeTorsion x C)), f C z l = 0) → l = 0) :
    Module.finrank k W ≤ Fintype.card D.Index - 1 := by
  -- For `τ ^ i ≠ 0` the functional `γ i` reads the coefficient of `τ ^ i` in a multiple of `τ ^ i`,
  -- applying `exists_dual_mul_eq` to `(fstHom k k k).comp s` and `τ ^ i`.
  have h_coeff (i : ℕ) (hi : τ ^ i ≠ 0) : ∃ γ : Dual k B, ∀ b : B, γ (τ ^ i * b) = (s b).fst :=
    exists_dual_mul_eq ((fstHom k k k).comp s) hi
  choose! γ hγ using h_coeff
  -- The residue field `baseResidueRing x` at `w`, with `q` elements.
  have := isMaximal_ker_baseHom h_ker
  let : Field (baseResidueRing x) := Quotient.field _
  set q : ℕ := Nat.card (baseResidueRing x)
  have h_lt {i : ℕ} (hi : τ ^ q ^ i ≠ 0) :
      i < card D.Index - finrank (baseResidueRing x) (placeTorsion x k) :=
    lt_sub_finrank_of_pow_ne_zero hν
      ((card_torsionBySet_adelicTorsion h_ker).trans (by rw [Ideal.absNorm_eq_natCard]))
      hT.pow_eq_zero hi
  have h_pos : 0 < card D.Index - finrank (baseResidueRing x) (placeTorsion x k) :=
    h_lt fun h_zero ↦ hT.snd_ne_zero (by rw [pow_zero, pow_one] at h_zero; simp [h_zero])
  -- Values on `k`-points (`g = f k`) and coefficients of `τ ^ q ^ j` (`c j = γ (q ^ j) ∘ₗ f B u`)
  -- for `0 < j < n - d` determine `l`, bounding `dim W` by `d + (n - d - 1) ≤ n - 1` (with
  -- `n = card D.Index` and `d` the dimension of `placeTorsion x k`).
  have h_zero (l : W) (h_const : ∀ y : placeTorsion x k, f k y l = 0)
      (h_c : ∀ j : ℕ, 0 < j → j < card D.Index - finrank (baseResidueRing x) (placeTorsion x k) →
        γ (q ^ j) (f B u l) = 0) : l = 0 :=
    eq_zero_of_isLocalParameter h_ker hL_fst hL_smul hT hγ f hf hf_tangent h_sep h_const
      fun j hj hi ↦ h_c j hj (h_lt hi)
  calc finrank k W
    _ ≤ finrank (baseResidueRing x) (placeTorsion x k) +
          (card D.Index - finrank (baseResidueRing x) (placeTorsion x k) - 1) :=
      finrank_le_of_semilinear_and_dual h_ker (f k) (fun j ↦ γ (q ^ j) ∘ₗ f B u) h_zero
    _ ≤ card D.Index - 1 := by omega

/-- Let `x` over `k` be the reduction, at a good place `w = ker x.baseHom` (which gives some `p ≠ 0`
in `w` and a tangent line at `0` on which `𝓞 E` acts through `x.baseHom`), of an object `y` over a
valuation subring of `ℂ` with a full structure. Let `f` attach to each `l ∈ W` a function
`y ↦ f C y l` from the `w`-torsion points over a local `k`-algebra `C` to `C`, semilinear in `y`
along `x.baseHom` and linear in `l`, such that (a) `f` is natural in `C`; (b) `f` vanishes on the
points over `k[ε]` that reduce to `0`; (c) only `l = 0` gives zero on all finite local `C`. Then
`dim W ≤ n - 1`, where `n = Fintype.card D.Index` is the number of indices of the PEL datum `D`. -/
lemma finrank_le_of_placeTorsion (hw : D.IsGoodAt (RingHom.ker x.baseHom)) {V : ValuationSubring ℂ}
    [IsAlgClosed k] {φ : V →+* k} {y : ThetaObject Y (Spec (CommRingCat.of V))}
    (hy : x.IsPullbackAlong (specMap φ) y) (h_full : y.FullLevelStructure) {W : Type*}
    [AddCommGroup W] [Module k W]
    (f : ∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C],
      placeTorsion x C →ₛₗ[x.baseHom] W →ₗ[k] C)
    (hf : ∀ {C C' : Type} [CommRing C] [Algebra k C] [CommRing C'] [Algebra k C'] [IsLocalRing C]
      [IsLocalRing C'] (ψ : C →ₐ[k] C') (z : ↥(placeTorsion x C)) (l : W),
      f C' (placeTorsionMap ψ z) l = ψ (f C z l))
    (hf_tangent : ∀ z : placeTorsion x (TrivSqZeroExt k k),
      specOver.map (fstHom k k k) ≫ z.val = 0 → f (TrivSqZeroExt k k) z = 0)
    (h_sep : ∀ l : W,
      (∀ (C : Type) [CommRing C] [Algebra k C] [IsLocalRing C] [Module.Finite k C]
        (z : ↥(placeTorsion x C)), f C z l = 0) → l = 0) :
    Module.finrank k W ≤ Fintype.card D.Index - 1 := by
  -- The local ring `B` of `placeTorsion x` at the origin is `k[τ]` with `τ` nilpotent. The lowest
  -- term of `f B u l`, if any, has degree a power `q ^ j` of the norm `q` of `w = ker x.baseHom`,
  -- with `0 < j < n - dim (placeTorsion x k)`, where `n = card D.Index`. These coefficients and the
  -- values on `k`-points determine `l`, which bounds the dimension of `W`.
  obtain ⟨-, ⟨h_ker, p, hp, hp₀, -⟩, _, hβ, -⟩ :=
    ringChar_prime_and_exists_isCoprime_of_isGoodAt_ker hw
  -- `ν` reduces `w`-torsion sections to `k`-points. For a `w`-torsion point over a local `B` with a
  -- `k`-point, `h_card` gives a local parameter `τ` whose nilpotency is bounded by a fibre of `ν`.
  obtain ⟨ν, -, h_card⟩ := exists_param_pow_card_eq_zero hw h_full hy
  -- `L` is a line of tangent vectors at `0` on which `𝓞 E` acts through `x.baseHom`.
  obtain ⟨L, hL_ne, hL_fst, hL_smul, hL_map, -⟩ := exists_isLieLine x rfl hβ
  obtain ⟨h_finite, -⟩ := exists_local_universal_point hp hp₀
  obtain ⟨B, _, _, _, u, s, τ, hT⟩ :=
    exists_isLocalParameter hp hp₀ hL_ne hL_fst hL_smul hL_map ν h_card
  -- The `q ^ n` torsion sections map onto the `k`-points, so `q ^ (n - dim)` pass through `0`.
  have hν : Function.Surjective ν := by
    intro z
    -- `h_card` gives `t ^ N = 0` in `k`, so `N ≠ 0`: the fibre of `ν` over `z` is not empty.
    obtain ⟨t, -, ht, -⟩ := h_card k z (AlgHom.id k k)
    obtain ⟨-, h_card_ne⟩ := pow_eq_zero_iff'.mp ht
    obtain ⟨h_nonempty, -⟩ := Nat.card_ne_zero.mp h_card_ne
    simpa [placeTorsionMap] using h_nonempty
  exact finrank_le_of_isLocalParameter h_ker hL_fst hL_smul hν hT f hf hf_tangent h_sep

end New.Variety
