module

import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Topology.Instances.ZMod
import TauCeti.LinearAlgebra.TensorProduct.IdealSection
import TauCeti.RingTheory.AdicCompletion.Map
import TauCeti.RingTheory.Perfectoid.PreTilt.NearZeros
import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.AlgHom
import TauCeti.RingTheory.WittVector.Ideal.Reduction
public import Lib.Cohomology.TorsionTheories
public import Lib.PadicComparison.Descent.AlmostDescent
public import Lib.PadicComparison.HodgeTate.GenericFibre
public import Lib.PadicHodge.ArtinSchreierSequence
public import Lib.PadicComparison.Primitive.TiltProducts

/-!
# Tilts and period coefficients of p-adic tests: products, comparisons, theories

This file treats the `p`-adic side of the comparison of cohomologies. A `p`-adic test `c`
(`New.Variety.PadicTest`) has a ring `R = c.ProdRing`, a generic ring `R[1/p] = c.GenericRing` and a
tilt `R♭` (`New.Variety.PadicTest.tilt`), an algebra over `O♭ = OFlat`. Here `^` denotes `p`-adic
completion. `S` is an `A_inf`-algebra and `K` is an `S`-algebra.

## Main definitions and results

* `New.Variety.IsPeriodRingPair`: `S` is `p`-torsion-free and `p`-complete, `p` divides the image of
  `ξ`, and `τ` is a unit in `K`.
* `New.Variety.CoeffCompBijective.periodAlg_of_almostCoeff`: for an `A_inf`-algebra `S` with
  `IsPeriodRingPair p S K` and `Flat S K`, under base-change hypotheses on `N` and `N'` and with
  `ψ`, `ψ'` perfect and torsion-free, bijectivity of a comparison of cohomology groups
  (`New.Variety.CoeffCompBijective`) passes from the coefficients `b ↦ b ⊗ (O♭ ⊗ S) ⊗ 𝔪`
  (`New.Variety.almostCoeff`) to the coefficients `b ↦ K ⊗ (S ⊗ W(b))^` (`New.Variety.periodAlg`).
  The bridge is the ideal `W(𝔪)` of `A_inf` (`New.Lift.wittOfMaxIdeal`). It reduces to `𝔪` modulo
  `p` and contains `τ` (`New.Period.tau`).
* `New.Variety.primitiveMap`: the `O♭`-algebra map `O♭ ⊗_{𝔽_p} LC(Spec R[1/p]) → R♭` that extends
  `New.Variety.locConstToTilt`, where `LC` denotes locally constant functions.
* `New.Variety.tiltTheory`: with coefficients `R ↦ R♭ ⊗_{O♭} M`, a theory (`New.Variety.Theory`)
  along `New.Variety.genericTestOver`.

Notions from other files:
* `New.Period.OFlat`: the ring `O♭`, the inverse limit of `O_C / p` along `x ↦ x ^ p`.
* `New.Variety.IsPerfectTorsionFree b`: the `O♭`-algebra `b` is perfect, and `pFlat`, the class of
  `ξ` modulo `p`, is a non-zero-divisor on it.
* `New.Variety.CoeffCompBijective β α F`: the comparison of cohomology groups along `β` and `α` is
  bijective in every degree for the coefficients `F`.
* `New.Variety.moduleCoeff F`: a functor `F` to modules, read as a functor to abelian groups, to
  serve as coefficients of cohomology.

## Relation to the literature

Known; see `Lib.PadicComparison.Descent.TestCovers` and `Lib.PadicComparison.HodgeTate.PeriodMap`
for sources.
-/

@[expose] public section

noncomputable section

namespace New.Variety

/-!
## Period ring pairs and additivity of period coefficients

Let `S` be an `A_inf`-algebra and `K` an `S`-algebra. The period coefficient sends a `p`-adic test
with ring `R` to `K ⊗ (S ⊗ W(R♭))^`, where `^` is `p`-adic completion. `Ψ` is any functor
isomorphic to it.
-/

section PeriodPairs

open CategoryTheory Algebra TensorProduct Period PadicTest Equiv

variable (p : ℕ) (S : Type) [CommRing S]
  (K : Type _) [CommRing K] [Algebra S K] [ThePrime p] [Algebra Ainf S]
  {Ψ : PadicTest ⥤ ModuleCat K}

/-- The `A_inf`-algebra `S` is `p`-torsion-free and `p`-adically complete, `p` divides the image of
`ξ` in `S`, and the image of `τ` in the `S`-algebra `K` is a unit. -/
structure IsPeriodRingPair extends isCompleteTorsionFree : IsCompleteTorsionFree S where
  /-- The prime `p` divides the image of `ξ` in `S`. -/
  dvd_xi : (p : S) ∣ algebraMap Ainf S xi
  /-- The image of `τ` in `K` is a unit. -/
  isUnit_tau : IsUnit (algebraMap S K (algebraMap Ainf S tau))

variable {p S}

/-- `O_C` and `ℂ_p` form a period ring pair: `O_C` is `p`-torsion-free and `p`-complete, `θ ξ = 0`
for `θ = theta`, the structure map `A_inf → O_C`, and `θ τ ≠ 0` is a unit of the field `ℂ_p`. -/
lemma isPeriodRingPair_OC : IsPeriodRingPair p OC ℂ_[p] where
  regular := .of_ne_zero NeZero.out
  complete := {}
  -- the structure map `Ainf → OC` is `theta`, which kills `xi`
  dvd_xi := ⟨0, theta_xi.trans (mul_zero _).symm⟩
  -- `theta tau` is not `0`, so it is a unit of the field
  isUnit_tau := by simp [RingHom.algebraMap_toAlgebra]

variable {K}

/-- For a period ring pair, `pFlat`, the class of `ξ` modulo `p`, kills `O♭ ⊗ S`. -/
lemma IsPeriodRingPair.pFlat_smul_eq_zero (hK : IsPeriodRingPair p S K) (x : OFlat ⊗[Ainf] S) :
    pFlat • x = 0 := by
  -- `pFlat` acts as `xi`, whose image in `S` is a multiple of `p`; and `p = 0` in `OFlat ⊗ S`.
  have h_dvd : (p : OFlat ⊗[Ainf] S) ∣ algebraMap Ainf (OFlat ⊗[Ainf] S) xi := by
    simpa using map_dvd (includeRight (R := Ainf) (A := OFlat)) hK.dvd_xi
  change xi • x = 0
  rw [natCast_eq_zero_of_algebra_oFlat, zero_dvd_iff] at h_dvd
  rw [Algebra.smul_def, h_dvd, zero_mul]

end PeriodPairs

/-! ## Passing bijectivity from almost coefficients to period coefficients -/

section PeriodLifting

open CategoryTheory TensorProduct Function Functor Module LinearMap AlgebraTensorModule Period Lift
  WittVector AdicCompletion Submodule ModuleCat Comparison AddCommGrpCat

/-- There is a linear map `W(𝔪) → 𝔪` that is onto with kernel `p W(𝔪)`: the zeroth coordinate.
Here `𝔪` is the maximal ideal of `O♭` and `W(𝔪) = wittOfMaxIdeal`. -/
lemma exists_isReductionMod_wittOfMaxIdeal {p : ℕ} [ThePrime p] :
    ∃ c : wittOfMaxIdeal →ₗ[Ainf] MaxIdealFlat, IsReductionMod p c := by
  rw [show wittOfMaxIdeal = ideal p (IsLocalRing.maximalIdeal OFlat) from
    Ideal.ext fun _ ↦ by rw [mem_wittOfMaxIdeal, mem_ideal_iff]; rfl]
  exact ⟨{ idealConstantCoeff p _ with
      map_smul' r x := Subtype.ext <| (idealConstantCoeff_apply p _ (r • x)).trans <|
        (mul_coeff_zero r x.val).trans (congrArg _ (idealConstantCoeff_apply p _ x).symm) },
    idealConstantCoeff_surjective p _,
    idealConstantCoeff_eq_zero_iff p (IsLocalRing.maximalIdeal.isMaximal OFlat).isPrime.isRadical⟩

/-- There are `S`-linear maps between `S ⊗ W(𝔪)` and `S`, with `W(𝔪) = wittOfMaxIdeal`, that compose
to `τ` in both orders: `s ⊗ w ↦ w s` and `s ↦ s ⊗ τ`. -/
lemma exists_comp_eq_tau_smul_id {p : ℕ} [ThePrime p] (S : Type*) [CommRing S] [Algebra Ainf S] :
    ∃ (u : S ⊗[Ainf] wittOfMaxIdeal →ₗ[S] S) (v : S →ₗ[S] S ⊗[Ainf] wittOfMaxIdeal),
      v ∘ₗ u = algebraMap Ainf S tau • LinearMap.id ∧
      u ∘ₗ v = algebraMap Ainf S tau • LinearMap.id :=
  ⟨idealMul Ainf S S wittOfMaxIdeal, idealSection Ainf S S (toWittResidue_tau : tau ∈ _),
    idealSection_comp_idealMul Ainf S S _, idealMul_comp_idealSection Ainf S S _⟩

/-- The functor `b ↦ (S ⊗ W(𝔪)) ⊗ W(b)` from `O♭`-algebras to `S`-modules, for an
`A_inf`-algebra `S`. Here `𝔪` is the maximal ideal of `O♭` and `W(𝔪) = wittOfMaxIdeal`. -/
private abbrev tensorWittOfMaxIdeal (p : ℕ) [ThePrime p] (S : Type) [CommRing S]
    [Algebra Ainf S] :
    CommAlg OFlat ⥤ ModuleCat S :=
  asModules (wittFunctor (k := OFlat)) ⋙ tensorWith S (S ⊗[Ainf] wittOfMaxIdeal)

/-- The zeroth coordinates give a natural map `red b : (S ⊗ W(𝔪)) ⊗ W(b) → b ⊗ (O♭ ⊗ S) ⊗ 𝔪`
that kills `p` and is reduction modulo `p` for perfect `b`. The same reductions show that `p`
acts regularly on `S ⊗ W(𝔪)` when it acts regularly on `S`. Here `𝔪` is the maximal ideal of `O♭`
and `W(𝔪) = wittOfMaxIdeal`. -/
private lemma exists_isReductionMod_tensor_wittOfMaxIdeal {p : ℕ} [ThePrime p] (S : Type)
    [CommRing S] [Algebra Ainf S] (h_reg : IsSMulRegular S p) :
    IsSMulRegular (S ⊗[Ainf] wittOfMaxIdeal) p ∧
      ∃ red : ∀ b : CommAlg OFlat,
        (tensorWittOfMaxIdeal p S).obj b →+ (almostCoeff (OFlat ⊗[Ainf] S)).obj b,
      (∀ b : CommAlg OFlat, ∀ x ∈ Ideal.span {(p : S)} ^ 1 •
        (⊤ : Submodule S ((tensorWittOfMaxIdeal p S).obj b)), red b x = 0) ∧
      (∀ {b b' : CommAlg OFlat} (f : b ⟶ b'),
        (red b').comp ((tensorWittOfMaxIdeal p S).map f).hom.toAddMonoidHom =
          ((almostCoeff (OFlat ⊗[Ainf] S)).map f).hom.toAddMonoidHom.comp (red b)) ∧
      ∀ (b : CommAlg OFlat) [PerfectRing b p], IsReductionMod p (red b) := by
  have h_modW : IsReductionMod p (constantCoeff : Ainf →+* OFlat) :=
    isReductionMod_constantCoeff OFlat OFlat
  have h_witt : IsCompleteTorsionFree Ainf := isCompleteTorsionFree_wittVector OFlat OFlat
  obtain ⟨c, hc⟩ : ∃ c : wittOfMaxIdeal →ₗ[Ainf] MaxIdealFlat, IsReductionMod p c :=
    exists_isReductionMod_wittOfMaxIdeal
  -- `red b` takes zeroth coordinates, applies `c`, then rearranges the factors.
  have h_smul : TensorProduct.CompatibleSMul Ainf OFlat (OFlat ⊗[Ainf] S) MaxIdealFlat :=
    CompatibleSMul.of_algebraMap_surjective (OFlat ⊗[Ainf] S) MaxIdealFlat h_modW.left
  let rearrange (b : CommAlg OFlat) : S ⊗[Ainf] MaxIdealFlat ⊗[Ainf] b ≃ₗ[Ainf]
      b ⊗[OFlat] (OFlat ⊗[Ainf] S ⊗[OFlat] MaxIdealFlat) :=
    TensorProduct.comm Ainf (S ⊗[Ainf] MaxIdealFlat) b ≪≫ₗ
      LinearEquiv.restrictScalars Ainf
        ((cancelBaseChange Ainf OFlat OFlat b (S ⊗[Ainf] MaxIdealFlat)).symm ≪≫ₗ .lTensor b
          ((assoc Ainf Ainf OFlat OFlat S MaxIdealFlat).symm ≪≫ₗ
            equivOfCompatibleSMul OFlat Ainf OFlat (OFlat ⊗[Ainf] S) MaxIdealFlat))
  let red (b : CommAlg OFlat) :
      (tensorWittOfMaxIdeal p S).obj b →+ (almostCoeff (OFlat ⊗[Ainf] S)).obj b :=
    ((rearrange b).toLinearMap ∘ₗ (c.lTensor S).rTensor b ∘ₗ
      (wittConstCoeff b).lTensor _).toAddMonoidHom
  have h_red_zero (b : CommAlg OFlat) :
      ∀ x ∈ Ideal.span {(p : S)} ^ 1 • (⊤ : Submodule S ((tensorWittOfMaxIdeal p S).obj b)),
        red b x = 0 := by
    -- A multiple of `p` goes to `p` times an element of an `O♭`-module, where `p = 0`.
    intro x hx
    obtain ⟨y, rfl⟩ : ∃ y : (tensorWittOfMaxIdeal p S).obj b, p ^ 1 • y = x :=
      nsmulRange.mem_span_pow_smul_top_iff.mp hx
    simp [natCast_eq_zero_of_algebra_oFlat, ← Nat.cast_smul_eq_nsmul OFlat]
  have h_red_nat {b b' : CommAlg OFlat} (f : b ⟶ b') :
      (red b').comp ((tensorWittOfMaxIdeal p S).map f).hom.toAddMonoidHom =
        ((almostCoeff (OFlat ⊗[Ainf] S)).map f).hom.toAddMonoidHom.comp (red b) :=
    tmul_ext fun _ _ ↦ rfl
  -- For perfect `b`, `red b` is reduction modulo `p`: so is `wittConstCoeff b`, and `c` becomes
  -- bijective after tensoring with `b`, which `p` kills.
  have h_red_mod (b : CommAlg OFlat) [PerfectRing b p] : IsReductionMod p (red b) := by
    have h_bij : Bijective ((rearrange b).toLinearMap ∘ₗ (c.lTensor S).rTensor b) :=
      (rearrange b).bijective.comp
        ((hc.lTensor _).bijective_rTensor _ (by simp [natCast_eq_zero_of_algebra_oFlat]))
    have h_mod : IsReductionMod p ((wittConstCoeff b).lTensor (S ⊗[Ainf] wittOfMaxIdeal)) :=
      (isReductionMod_constantCoeff OFlat b).lTensor _
    exact ⟨h_bij.surjective.comp h_mod.left,
      fun x ↦ (map_eq_zero_iff _ h_bij.injective).trans (h_mod.right x)⟩
  exact ⟨isSMulRegular_tensor_of_flat_mod c h_modW hc
    (h_witt.regular.submodule (wittOfMaxIdeal.restrictScalars ℕ) _) h_reg,
    red, h_red_zero, h_red_nat, h_red_mod⟩

/-- Let `red b : P b → b ⊗ (O♭ ⊗ S) ⊗ 𝔪` be natural in `b`, kill `p`, and be reduction modulo `p`
for perfect `b`, where `𝔪` is the maximal ideal of `O♭`. Then `red` induces a natural map `redCompl`
on the `p`-adic completion of `P`, which is again reduction modulo `p` for perfect `b`. -/
private lemma exists_isReductionMod_moduleCompletion {p : ℕ} [ThePrime p] {S : Type} [CommRing S]
    [Algebra Ainf S] {P : CommAlg OFlat ⥤ ModuleCat S}
    (red : ∀ b : CommAlg OFlat, P.obj b →+ (almostCoeff (OFlat ⊗[Ainf] S)).obj b)
    (h_red_zero : ∀ b : CommAlg OFlat,
      ∀ x ∈ Ideal.span {(p : S)} ^ 1 • (⊤ : Submodule S (P.obj b)), red b x = 0)
    (h_red_nat : ∀ {b b' : CommAlg OFlat} (f : b ⟶ b'),
      (red b').comp (P.map f).hom.toAddMonoidHom =
        ((almostCoeff (OFlat ⊗[Ainf] S)).map f).hom.toAddMonoidHom.comp (red b))
    (h_red_mod : ∀ (b : CommAlg OFlat) [PerfectRing b p], IsReductionMod p (red b)) :
    ∃ redCompl : (P ⋙ moduleCompletion S p) ⋙ forget₂ _ Ab ⟶
        almostCoeff (OFlat ⊗[Ainf] S) ⋙ forget₂ _ Ab,
      ∀ (b : CommAlg OFlat) [PerfectRing b p],
        IsReductionMod p fun y : (P ⋙ moduleCompletion S p).obj b ↦ redCompl.app b y := by
  let Q : ModuleCat S ⥤ ModuleCat S := moduleCompletion S p
  -- As `red b` kills `p P b`, it induces a natural map on the completion, via `P b / p`.
  let redCompl : (P ⋙ Q) ⋙ forget₂ _ Ab ⟶ almostCoeff (OFlat ⊗[Ainf] S) ⋙ forget₂ _ Ab :=
    { app b := ofHom <| (QuotientAddGroup.lift _ (red b) (h_red_zero b)).comp
        (AdicCompletion.eval _ _ 1).toAddMonoidHom
      naturality _ _ f :=
        ConcreteCategory.coe_ext (map_ext _ fun x ↦ DFunLike.congr_fun (h_red_nat f) (x 1)) }
  have h_fg : (Ideal.span {(p : S)}).FG := fg_span_singleton _
  have h_compl_mod (b : CommAlg OFlat) [PerfectRing b p] :
      IsReductionMod p fun y : (P ⋙ Q).obj b ↦ redCompl.app b y := by
    refine ⟨.of_comp (g := of _ _) (h_red_mod b).left,
      fun y : AdicCompletion (Ideal.span {(p : S)}) (P.obj b) ↦ ?_⟩
    obtain ⟨x, hx⟩ : ∃ x : P.obj b,
        (Ideal.span {(p : S)} ^ 1 • (⊤ : Submodule S (P.obj b))).mkQ x = y.val 1 :=
      mkQ_surjective _ (y.val 1)
    -- `redCompl y = red x`, and `x ∈ p P b` if and only if `y` vanishes modulo `p`.
    have hxy : redCompl.app b y = red b x := congrArg (Quot.lift _ _) hx.symm
    have h_ker : y ∈ (AdicCompletion.eval (Ideal.span {(p : S)}) (P.obj b) 1).ker ↔
        y ∈ nsmulRange p _ := by
      rw [← pow_smul_top_eq_ker_eval h_fg, nsmulRange.mem_span_pow_smul_top_iff, pow_one]
    have h_rep_zero : y.val 1 = 0 ↔ x ∈ nsmulRange p _ := by
      rw [← hx, mkQ_apply, Submodule.Quotient.mk_eq_zero, nsmulRange.mem_span_pow_smul_top_iff,
        pow_one]
    change redCompl.app b y = 0 ↔ ∃ z, p • z = y
    rw [hxy, (h_red_mod b).right x]
    exact h_rep_zero.symm.trans h_ker
  exact ⟨redCompl, h_compl_mod⟩

/-- The adic step: let `F` have a map `r` to the almost coefficients `b ↦ b ⊗ (O♭ ⊗ S) ⊗ 𝔪` that,
on values with `IsPerfectTorsionFree`, completes `p` to a short exact sequence, and let the
cohomology with coefficients `F` be derived `p`-complete. If `ψ` and `ψ'` take values with
`IsPerfectTorsionFree` and the comparison `β`, `α` is bijective for the almost coefficients, then it
is bijective for `F`. -/
private lemma CoeffCompBijective.of_almostCoeff_of_modShortExact {C C' : Type 1} [Category C]
    [Category C'] {p : ℕ} [ThePrime p] {N : AbFunctor C} {N' : AbFunctor C'} {φ : C' ⥤ C}
    {α : N' ⟶ φ ⋙ N} {S : Type} [CommRing S] [Algebra Ainf S] {ψ : C ⥤ CommAlg OFlat}
    {ψ' : C' ⥤ CommAlg OFlat} {β : φ ⋙ ψ ⟶ ψ'} (hψ : ∀ A : C, IsPerfectTorsionFree (ψ A))
    (hψ' : ∀ A : C', IsPerfectTorsionFree (ψ' A))
    (h_red : CoeffCompBijective β α (almostCoeff (OFlat ⊗[Ainf] S)))
    {F : CommAlg OFlat ⥤ ModuleCat S}
    (r : F ⋙ forget₂ _ Ab ⟶ almostCoeff (OFlat ⊗[Ainf] S) ⋙ forget₂ _ Ab)
    (h : ∀ {D : Type 1} [Category D] {χ : D ⥤ CommAlg OFlat},
      (∀ A : D, IsPerfectTorsionFree (χ.obj A)) →
        ModShortExact (Φ := χ ⋙ F) (G := moduleCoeff (χ ⋙ almostCoeff (OFlat ⊗[Ainf] S)))
          (p : S) (whiskerRight (χ.whiskerLeft r) uliftFunctor))
    (h' : ∀ {D : Type 1} [Category D] (χ : D ⥤ CommAlg OFlat) (L : AbFunctor D) (n : ℕ),
      IsDerivedComplete (p : S) (H L (moduleCoeff (χ ⋙ F)) n)) :
    CoeffCompBijective β α F := by
  refine .of_mod (h hψ) (h hψ') ?_ (fun n _ ↦ h' ψ N n) (h' ψ' N') h_red
  -- The square of `r` and `β` commutes: it is its naturality, read in `ULift`.
  ext A x
  exact congrArg ULift.up (ConcreteCategory.congr_hom (r.naturality (β.app A)) x.down)

/-- The completed step of `CoeffCompBijective.periodAlg_of_almostCoeff`. Let `ψ`, `ψ'` be functors
to `O♭`-algebras with perfect values on which `pFlat` is regular, compared by `β` along `φ`, and let
`S` be a `p`-torsion-free `A_inf`-algebra; `α : N' ⟶ φ ⋙ N` compares `N` and `N'`, the functors on
`C` and `C'` whose cohomology is taken. If the comparison is bijective for the coefficients
`b ↦ b ⊗ (O♭ ⊗ S) ⊗ 𝔪`, then it is bijective for the coefficients `b ↦ ((S ⊗ W(𝔪)) ⊗ W(b))^`. Here
`𝔪` is the maximal ideal of `O♭`, `W(𝔪) = wittOfMaxIdeal`, and `^` is the `p`-adic completion. -/
private lemma CoeffCompBijective.completion_wittOfMaxIdeal_of_almostCoeff {C C' : Type 1}
    [Category C] [Category C'] {p : ℕ} [ThePrime p] {N : AbFunctor C} {N' : AbFunctor C'}
    {φ : C' ⥤ C} {α : N' ⟶ φ ⋙ N} {S : Type} [CommRing S] [Algebra Ainf S]
    (h_reg : IsSMulRegular S p) {ψ : C ⥤ CommAlg OFlat} {ψ' : C' ⥤ CommAlg OFlat}
    {β : φ ⋙ ψ ⟶ ψ'} (hψ : ∀ A : C, IsPerfectTorsionFree (ψ A))
    (hψ' : ∀ A : C', IsPerfectTorsionFree (ψ' A))
    (h_red : CoeffCompBijective β α (almostCoeff (OFlat ⊗[Ainf] S))) :
    CoeffCompBijective β α (tensorWittOfMaxIdeal p S ⋙ moduleCompletion S p) := by
  -- Put `P b = (S ⊗ W(𝔪)) ⊗ W(b)`. The zeroth coordinates give a natural map
  -- `red b : P b → b ⊗ (O♭ ⊗ S) ⊗ 𝔪` that kills `p` and is reduction modulo `p` for perfect `b`.
  -- It induces `redCompl` on the completion of `P`, to which the adic step lifts `h_red`.
  let Q : ModuleCat S ⥤ ModuleCat S := moduleCompletion S p
  obtain ⟨h_reg_tensor, red, h_red_zero, h_red_nat, h_red_mod⟩ :=
    exists_isReductionMod_tensor_wittOfMaxIdeal (p := p) S h_reg
  obtain ⟨redCompl, h_compl_mod⟩ :=
    exists_isReductionMod_moduleCompletion red h_red_zero h_red_nat h_red_mod
  have h_fg : (Ideal.span {(p : S)}).FG := fg_span_singleton _
  -- So on values with `IsPerfectTorsionFree` the sequence of `p` and `redCompl` is short exact.
  have h_exact {D : Type 1} [Category D] {χ : D ⥤ CommAlg OFlat}
      (hχ : ∀ A : D, IsPerfectTorsionFree (χ.obj A)) :
      ModShortExact (Φ := χ ⋙ tensorWittOfMaxIdeal p S ⋙ Q)
        (G := moduleCoeff (χ ⋙ almostCoeff (OFlat ⊗[Ainf] S)))
        (p : S) (whiskerRight (χ.whiskerLeft redCompl) uliftFunctor) := by
    refine modShortExact_of_isReductionMod (Φ := χ ⋙ tensorWittOfMaxIdeal p S ⋙ Q)
      (q := χ.whiskerLeft redCompl) fun A ↦ ?_
    have h_perf : PerfectRing (χ.obj A) p := (hχ A).left
    exact ⟨Adic.isSMulRegular_completion (isSMulRegular_tensor_witt h_reg_tensor (hχ A)),
      h_compl_mod _⟩
  -- A comparison of derived complete cohomology groups is bijective if it is so modulo `p`.
  have h_dc {D : Type 1} [Category D] (χ : D ⥤ CommAlg OFlat) (L : AbFunctor D) (n : ℕ) :
      IsDerivedComplete (p : S) (H L (moduleCoeff (χ ⋙ tensorWittOfMaxIdeal p S ⋙ Q)) n) :=
    .cohomology (fun _ ↦ .of_isAdicComplete (isAdicComplete h_fg)) L n
  exact CoeffCompBijective.of_almostCoeff_of_modShortExact hψ hψ' h_red redCompl h_exact h_dc

/-- After `p`-adic completion and `K ⊗ –`, the functors `b ↦ (S ⊗ W(𝔪)) ⊗ W(b)` and
`b ↦ S ⊗ W(b)` are isomorphic, for a period ring pair `(S, K)`: tensored with `W(b)`, the maps of
`exists_comp_eq_tau_smul_id` compose to `τ`, a unit of `K`. Here `W(𝔪) = wittOfMaxIdeal`, for `𝔪`
the maximal ideal of `O♭`. -/
private lemma nonempty_completion_wittOfMaxIdeal_iso {p : ℕ} [ThePrime p] {S K : Type}
    [CommRing S] [Algebra Ainf S] [CommRing K] [Algebra S K] (hK : IsPeriodRingPair p S K) :
    Nonempty (tensorWittOfMaxIdeal p S ⋙ moduleCompletion S p ⋙ tensorWith K K ≅
      asModules (wittFunctor (k := OFlat) ⋙ algBaseChange S) ⋙ moduleCompletion S p ⋙
        tensorWith K K) := by
  obtain ⟨u₀, v₀, huv₀, hvu₀⟩ := exists_comp_eq_tau_smul_id (p := p) S
  let u : tensorWittOfMaxIdeal p S ⟶ asModules (wittFunctor (k := OFlat) ⋙ algBaseChange S) :=
    { app _ := ↟(AlgebraTensorModule.rTensor _ _ u₀)
      naturality b b' f := hom_ext (tmul_ext fun _ _ ↦ rfl) }
  refine ⟨isoOfAppBijective (whiskerRight u (moduleCompletion S p ⋙ tensorWith K K)) fun b ↦ ?_⟩
  let ub := AdicCompletion.map (Ideal.span {(p : S)}) (rTensor Ainf (wittFunctor.obj b) u₀)
  let e := lTensorEquivOfCompEqSmul K K (ub.restrictScalars S)
    ((AdicCompletion.map _ (rTensor Ainf (wittFunctor.obj b) v₀)).restrictScalars S)
    (map_comp_map_eq_smul_id _ (tmul_ext fun m x ↦ congrArg (· ⊗ₜ x) congr($huv₀ m)))
    (map_comp_map_eq_smul_id _ (tmul_ext fun m x ↦ congrArg (· ⊗ₜ x) congr($hvu₀ m))) hK.isUnit_tau
  exact show Bijective ⇑(lTensor K K (ub.restrictScalars S)) from
    (show ⇑e = _ from funext fun _ ↦ lTensorEquivOfCompEqSmul_apply ..) ▸ e.bijective

/-- Bijectivity of the coefficient comparison along `β` and `α` passes along an isomorphism
`W : F ≅ F'` of coefficient functors. -/
private lemma CoeffCompBijective.of_iso {C C' : Type 1} [Category C] [Category C']
    {p : ℕ} [ThePrime p] {N : AbFunctor C} {N' : AbFunctor C'} {φ : C' ⥤ C}
    {α : N' ⟶ φ ⋙ N}
    {K : Type} [CommRing K] {ψ : C ⥤ CommAlg OFlat} {ψ' : C' ⥤ CommAlg OFlat}
    {β : φ ⋙ ψ ⟶ ψ'} {F F' : CommAlg OFlat ⥤ ModuleCat K} (W : F ≅ F')
    (h : CoeffCompBijective β α F) : CoeffCompBijective β α F' := by
  let γ {D : Type 1} [Category.{0} D] (χ : D ⥤ CommAlg OFlat) :
      moduleCoeff (χ ⋙ F) ≅ moduleCoeff (χ ⋙ F') :=
    isoWhiskerRight (isoWhiskerRight (χ.isoWhiskerLeft W) (forget₂ _ Ab)) uliftFunctor
  refine (isBijective_iff_of_coeff_iso
      (c := ofModuleHom φ (Φ := ψ ⋙ F) (whiskerRight β F)) (γ ψ).hom (γ ψ').hom ?_).mp h
  ext A x
  exact congrArg ULift.up (ConcreteCategory.congr_hom (W.hom.naturality (β.app A)).symm x.down)

/-- Let `ψ`, `ψ'` be functors to `O♭`-algebras with perfect values on which `pFlat` is regular,
compared by `β` along `φ`, and let `α : N' ⟶ φ ⋙ N`. Let `S` be an `A_inf`-algebra and `K` a flat
`S`-algebra that form a `New.Variety.IsPeriodRingPair`. Suppose that the cohomology of `N` commutes
with flat extension of coefficients. Suppose also that the cohomology of `N'` commutes with `K ⊗ –`
for coefficients that factor through `ψ'`. If the comparison is bijective for the coefficients
`b ↦ b ⊗ (O♭ ⊗ S) ⊗ 𝔪`, `𝔪` the maximal ideal of `O♭`, then it is bijective for the
coefficients `b ↦ K ⊗ (S ⊗ W(b))^`, with `^` the `p`-adic completion. -/
lemma CoeffCompBijective.periodAlg_of_almostCoeff {C C' : Type 1} [Category C] [Category C'] {p : ℕ}
    [ThePrime p] {N : AbFunctor C} {N' : AbFunctor C'} {φ : C' ⥤ C} {α : N' ⟶ φ ⋙ N}
    (hN : HasFlatBaseChange N) {S K : Type} [CommRing S] [Algebra Ainf S] [CommRing K] [Algebra S K]
    [Flat S K] (hK : IsPeriodRingPair p S K) {ψ : C ⥤ CommAlg OFlat} {ψ' : C' ⥤ CommAlg OFlat}
    {β : φ ⋙ ψ ⟶ ψ'}
    (hN' : ∀ G : CommAlg OFlat ⥤ ModuleCat S,
      AllBijective fun n : ℕ ↦ baseChangeMap K K N' (ψ' ⋙ G) n)
    (hψ : ∀ A : C, IsPerfectTorsionFree (ψ A)) (hψ' : ∀ A : C', IsPerfectTorsionFree (ψ' A))
    (h_red : CoeffCompBijective β α (almostCoeff (OFlat ⊗[Ainf] S))) :
    CoeffCompBijective β α (asModules (periodAlg S) ⋙ tensorWith K K) := by
  -- Put `P b = (S ⊗ W(𝔪)) ⊗ W(b)`. Bijectivity lifts from `h_red` to the completion of `P` and
  -- passes to `K ⊗ –` by flatness. After completion and `K ⊗ –`, `P` is isomorphic to
  -- `b ↦ S ⊗ W(b)`, as `τ` is a unit of `K`.
  let B : CommAlg OFlat ⥤ CommAlg S := wittFunctor (k := OFlat) ⋙ algBaseChange S
  let G : ModuleCat S ⥤ ModuleCat K := moduleCompletion S p ⋙ tensorWith K K
  have h_cpl : CoeffCompBijective β α (tensorWittOfMaxIdeal p S ⋙ moduleCompletion S p) :=
    .completion_wittOfMaxIdeal_of_almostCoeff hK.regular hψ hψ' h_red
  obtain ⟨U⟩ : Nonempty (tensorWittOfMaxIdeal p S ⋙ G ≅ asModules B ⋙ G) :=
    nonempty_completion_wittOfMaxIdeal_iso hK
  -- Transport along `U` and along `moduleCompletionIso`, which compares the completions of
  -- modules and of algebras. The whiskering `κ` is stated for any functors `Q`, `Q'` in place of
  -- the two completions.
  let κ {Q : ModuleCat S ⥤ ModuleCat S} {Q' : CommAlg S ⥤ CommAlg S}
      (ι : asModules (𝟭 (CommAlg S)) ⋙ Q ≅ asModules Q') :
      asModules B ⋙ Q ⋙ tensorWith K K ≅
        asModules (wittFunctor (k := OFlat) ⋙ algBaseChange S ⋙ Q') ⋙ tensorWith K K :=
    (B.isoWhiskerLeft (isoWhiskerRight ι (tensorWith K K)) :)
  let V : tensorWittOfMaxIdeal p S ⋙ G ≅ asModules (periodAlg S) ⋙ tensorWith K K :=
    U ≪≫ κ (moduleCompletionIso S p)
  -- By `hN` and `hN'`, `K ⊗ –` carries bijectivity from the coefficients `F ⋙ Q` to
  -- `F ⋙ Q ⋙ tensorWith K K`.
  have h_tensor (F : CommAlg OFlat ⥤ ModuleCat S) (Q : ModuleCat S ⥤ ModuleCat S)
      (h : CoeffCompBijective β α (F ⋙ Q)) : CoeffCompBijective β α (F ⋙ Q ⋙ tensorWith K K) :=
    (IsBijective.baseChangeMap_bijective_iff h hN).mp (hN' _)
  exact CoeffCompBijective.of_iso V (h_tensor _ (moduleCompletion S p) h_cpl)

end PeriodLifting

/-!
## Near-zero submodules and the generic fibre of a p-adic test

* `New.Variety.PadicTest.nearZeros`: the submodule of near-zero elements.
* `New.Variety.PadicTest.bijective_locConstAlg_map_algebraMap`: locally constant functions on
  `Spec R` and on `Spec R[1/p]` correspond.
* `New.Variety.genericTestOver`: the functor `c ↦ R[1/p]` to tests over `Ω`.
-/

section TiltedTheoryA

open CategoryTheory TensorProduct PrimeSpectrum Functor CommRingCat Ideal PadicTest MonoidalCategory
  Quotient RingHom LocallyConstant Submodule CommAlgCat ZMod

variable {p : ℕ} [ThePrime p] (c : PadicTest) (I : Ideal c.GenericRing)
  {S X : Type _} [CommRing S] [AddCommMonoid X]

/-- For an additive functor `F` of modules, `moduleCoeff F` is additive. -/
instance (F : ModuleCat S ⥤ ModuleCat S) [F.Additive] : (moduleCoeff F).Additive :=
  instAdditiveComp ..

/-- Near-zero elements. Let `κ f` be submodules of `X` indexed by maps of tests `f : c ⟶ d`, and
let `I` be an ideal of `R[1/p] = c.GenericRing`. This is the submodule of the `y` for which some
`a ∈ I` has `y ∈ κ f` whenever `f` makes `1 - a` a unit. -/
def PadicTest.nearZeros [Module S X] (κ : ∀ {d : PadicTest}, (c ⟶ d) → Submodule S X) :
    Submodule S X where
  carrier :=
    {y : X | ∃ a ∈ I, ∀ (d : PadicTest) (f : c ⟶ d), IsUnit (mapGeneric f (1 - a)) → y ∈ κ f}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    -- `1 - (a + (1 - a) * b) = (1 - a) * (1 - b)` is a unit only where both factors are.
    refine ⟨a + (1 - a) * b, I.add_mem ha (I.mul_mem_left _ hb), fun d f hf ↦ ?_⟩
    rw [← sub_sub, ← mul_one_sub, map_mul, IsUnit.mul_iff] at hf
    exact add_mem (hx d f hf.1) (hy d f hf.2)
  smul_mem' s y := fun ⟨a, ha, hy⟩ ↦ ⟨a, ha, fun d f hf ↦ (κ f).smul_mem s (hy d f hf)⟩

private lemma PadicTest.nearZeros_eq [Module S X]
    (κ : ∀ {d : PadicTest}, (c ⟶ d) → Submodule S X) :
    c.nearZeros I κ =
      Ideal.nearZeros I (fun g : Σ d, c ⟶ d ↦ (mapGeneric g.2).toRingHom) (κ ·.2) := by
  ext; simp [nearZeros, Ideal.mem_nearZeros, Sigma.forall]

variable (Ω : Type) [CommRing Ω] [Algebra Ω ℂ_[p]]

/-- Every locally constant function on `Spec R[1/p]` with values in `ZMod p` extends uniquely to
`Spec R`, for the ring `R = c.ProdRing` of a `p`-adic test. -/
lemma PadicTest.bijective_locConstAlg_map_algebraMap :
    Function.Bijective (locConstAlg.map (ofHom (algebraMap c.ProdRing c.GenericRing))).hom := by
  -- `R → R[1/p]` is injective, so the map of spectra has dense image.
  have h_dense : DenseRange (PrimeSpectrum.comap (algebraMap c.ProdRing c.GenericRing)) :=
    (denseRange_comap_iff_ker_le_nilRadical _).mpr
      (bot_le.trans' c.eq_zero_of_algebraMap_genericRing)
  refine ⟨fun x y hxy ↦ coe_injective ?_, comapAddMonoidHom_surjective_of_isComparableRing _
    (c.isTest.isComparableRing_of_associated exists_associated_localization)⟩
  exact h_dense.equalizer x.continuous y.continuous (coe_inj.mpr hxy)

/-- The functor sending a `p`-adic test with ring `R` to `R[1/p]`, a test over `Ω` with algebra
structure through `Ω → ℂ_p`. -/
def genericTestOver : PadicTest ⥤ TestOver Ω :=
  ObjectProperty.lift _ (genericAlg ⋙ restrictAlg Ω (ℂ_[p])) (·.isTest.localization)

end TiltedTheoryA

/-!
## Locally constant functions into the tilt and the theory R♭ ⊗ M

Take an ideal `I` of `R[1/p]`. The maps of tests that kill `I` are those whose tilt factors through
the perfect quotient of `R♭` by the ideal `New.Variety.PadicTest.tiltNearZeros`.
-/

section TiltedTheory

open CategoryTheory TensorProduct PrimeSpectrum Functor CommRingCat Ideal Period PadicTest
  MonoidalCategory Quotient RingHom IsLocalization Away NeZero Perfection LocallyConstant Submodule
  CommAlgCat ZMod

section

variable {p : ℕ} [ThePrime p] (c : PadicTest) (I : Ideal c.GenericRing)

/-- The ideal of the tilt `R♭` of `c` of the elements `y` for which some `a ∈ I` has `g♭ y = 0`
for every map of tests `g` that makes `1 - a` a unit, `g♭` the map of tilts: the near-zero
elements (`PadicTest.nearZeros`) for the kernels of the maps of tilts. -/
def PadicTest.tiltNearZeros : Ideal (TiltRing c) :=
  c.nearZeros I fun g ↦ ker (tilt.map g).hom.toRingHom

/-- Naturality of the ring homomorphism reading locally constant `𝔽_p`-valued functions on
`Spec R` as elements of `R`: if a ring map `ρ : R₁ →+* R₂` between `𝔽_p`-algebras pulls back
`x` on `Spec R₁` to `y` on `Spec R₂`, then `φ₂ y = ρ (φ₁ x)`. -/
lemma map_ringHom_of_locallyConstant {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    [Algebra (ZMod p) R₁] [Algebra (ZMod p) R₂] (ρ : R₁ →+* R₂)
    {φ₁ : LocallyConstant (PrimeSpectrum R₁) (ZMod p) →+* R₁}
    {φ₂ : LocallyConstant (PrimeSpectrum R₂) (ZMod p) →+* R₂}
    (hφ₁ : ∀ (x : LocallyConstant (PrimeSpectrum R₁) (ZMod p)) (q : PrimeSpectrum R₁),
      algebraMap R₁ (Localization.AtPrime q.asIdeal) (φ₁ x) =
        algebraMap (ZMod p) (Localization.AtPrime q.asIdeal) (x q))
    (hφ₂ : ∀ (x : LocallyConstant (PrimeSpectrum R₂) (ZMod p)) (q : PrimeSpectrum R₂),
      algebraMap R₂ (Localization.AtPrime q.asIdeal) (φ₂ x) =
        algebraMap (ZMod p) (Localization.AtPrime q.asIdeal) (x q))
    {x : LocallyConstant (PrimeSpectrum R₁) (ZMod p)}
    {y : LocallyConstant (PrimeSpectrum R₂) (ZMod p)}
    (hy : ∀ q : PrimeSpectrum R₂, y q = x (PrimeSpectrum.comap ρ q)) :
    φ₂ y = ρ (φ₁ x) := by
  rw [eq_locallyConstantAlgHom_of_algebraMap_atPrime x (hφ₁ x),
    eq_locallyConstantAlgHom_of_algebraMap_atPrime y (hφ₂ y),
    map_locallyConstantAlgHom (RingHom.id (ZMod p)) ρ (ext_zmod _ _) x]
  exact congrArg _ (LocallyConstant.ext hy)

/-- For a `p`-adic test `c` with ring `R = c.ProdRing`, the natural map of `𝔽_p`-algebras from the
locally constant functions `Spec R[1/p] → 𝔽_p` to the tilt `R♭`. A function is extended to
`Spec R`, restricted to `Spec (R/p)` and read as the element `x` of `R/p` whose germ at each prime
is the value there. It goes to the constant sequence `(x, x, …)`, which lies in `R♭` because
`t ^ p = t` in `𝔽_p`. -/
def locConstToTilt : genericTest ⋙ testIncl ⋙ locConstAlg ⟶ tilt ⋙ restrictAlg (ZMod p) OFlat := by
  let (c : PadicTest) : Algebra (ZMod p) (ModP c.ProdRing p) := algebra ..
  -- `φ c` reads a locally constant function `x` on `Spec (R/p)` as the element of `R/p` whose germ
  -- at each prime `q` is the constant `x q`; here `R = c.ProdRing`.
  choose φ hφ using fun c : PadicTest ↦
    exists_ringHom_of_locallyConstant (ZMod p) (ModP c.ProdRing p)
  -- First map: extend a locally constant function from `Spec R[1/p]` to `Spec R` (the inverse of
  -- restriction). Second map: restrict it to `Spec (R/p)`, read it by `φ` as an element of `R/p`,
  -- and take the constant sequence.
  refine (NatIso.ofComponents (F := ringFunctor ⋙ locConstAlg)
      (G := genericTest ⋙ testIncl ⋙ locConstAlg)
      (fun c ↦ isoMk (.ofBijective
        (locConstAlg.map (ofHom (algebraMap c.ProdRing c.GenericRing))).hom'
        c.bijective_locConstAlg_map_algebraMap))
      fun _ ↦ ?restrict).inv ≫
    { app c := ConcreteCategory.ofHom (.mk'
        (.codRestrict
          (.pi fun _ ↦ (φ c).comp (locConstAlg.map (ofHom (Ideal.Quotient.mk _))).1.1)
          (subring ..) fun x n ↦ ?root) (map_smul _))
      naturality c d f := ?natural }
  case restrict =>
    exact (locConstAlg.map_commSq
      ⟨CommRingCat.hom_ext (RingHom.ext (mapGeneric_algebraMap _))⟩).w.symm
  -- The constant sequence lies in the tilt, because `t ^ p = t` in `ZMod p`.
  case root => exact (map_pow (φ c) ..).symm.trans (congrArg _ (ext fun _ ↦ ZMod.pow_card _))
  case natural =>
    -- Compare the images in the localisation of `d.ProdRing/p` at each prime `q`; by `hφ` both are
    -- the value of the function at the image of `q`.
    ext x
    refine Perfection.ext fun n ↦ ?_
    -- `f♭` reduces `f` modulo `p` in each coordinate
    have h_map : ModP.map p f.1 = quotientMap _ f.1 (by simp) :=
      Ideal.Quotient.ringHom_ext (RingHom.ext fun _ ↦ by simp)
    -- the same, coordinate by coordinate on the tilt, stated in the `ModP` spelling of the goal
    have h_coeff (y : (tilt ⋙ restrictAlg (ZMod p) OFlat).obj c) :
        coeff (ModP d.ProdRing p) p n (((tilt ⋙ restrictAlg (ZMod p) OFlat).map f).hom y) =
          quotientMap _ f.1 (by simp) (coeff (ModP c.ProdRing p) p n y) := by
      rw [← h_map]
      exact PreTilt.coeff_map f.1 y n
    simp only [CommAlgCat.hom_comp, AlgHom.coe_comp, Function.comp_apply]
    rw [h_coeff]
    exact map_ringHom_of_locallyConstant (quotientMap _ f.toRingHom (by simp)) (hφ c) (hφ d)
      fun _ ↦ rfl

/-- The functor from test rings to `O♭`-algebras sending `A` to `O♭ ⊗_{𝔽_p} LC(A)`, where `LC(A)` is
the ring of locally constant functions `Spec A → 𝔽_p`. -/
abbrev oFlatLocConst : TestRing ⥤ CommAlg OFlat := (testIncl ⋙ locConstAlg) ⋙ algBaseChange OFlat

/-- The natural map of `O♭`-algebras `O♭ ⊗_{𝔽_p} LC(Spec R[1/p]) → R♭` for `p`-adic tests with
ring `R`, where `LC` denotes the locally constant `𝔽_p`-valued functions. It is the extension of
`locConstToTilt` to `O♭`-algebras, its transpose under base change to `O♭`. -/
def primitiveMap : genericTest ⋙ oFlatLocConst ⟶ tilt :=
  (baseChangeTranspose (genericTest ⋙ testIncl ⋙ locConstAlg) tilt).invFun locConstToTilt

/-- Let `f : c ⟶ d` be a map of `p`-adic tests and `I` an ideal of the generic ring `R[1/p]` of `c`.
Suppose the map of tilts `f♭` kills the ideal `PadicTest.tiltNearZeros c I`, which consists of the
elements `y` of the tilt `R♭` for which some `a ∈ I` has `g♭ y = 0` for every map of tests `g` out
of `c` that makes `1 - a` a unit. Then the induced map `mapGeneric f` of generic rings kills `I`. -/
lemma PadicTest.le_ker_of_tiltNearZeros_le_ker {d : PadicTest} (f : c ⟶ d)
    (hf : c.tiltNearZeros I ≤ ker (tilt.map f).hom.toRingHom) :
    I ≤ ker (mapGeneric f).toRingHom :=
  PreTilt.le_ker_of_nearZeros_le_ker p (g := fun g : Σ d' : PadicTest, c ⟶ d' ↦ g.2.toRingHom)
    (gLoc := fun g ↦ (mapGeneric g.2).toRingHom) (φ := fun g ↦ algebraMap g.1.ProdRing _)
    (fun g ↦ RingHom.ext fun x ↦ (c.mapGeneric_algebraMap g.2 x).symm)
    (fun g ↦ (injective_iff_map_eq_zero _).mpr g.1.eq_zero_of_algebraMap_genericRing)
    (fun r n ↦ c.isTest.isComparableRing r (p ^ n)) (ψ := algebraMap d.ProdRing d.GenericRing)
    (RingHom.ext fun x ↦ (c.mapGeneric_algebraMap f x).symm) inferInstance
    ((c.nearZeros_eq I _).symm.le.trans hf)

/-- For an ideal `I` of the generic ring `R[1/p]` of `c`, the quotient of the tilt `R♭` by the
ideal `PadicTest.tiltNearZeros c I` is perfect. -/
lemma PadicTest.perfectRing_quotient_tiltNearZeros :
    PerfectRing (TiltRing c ⧸ c.tiltNearZeros I) p := by
  rw [tiltNearZeros, nearZeros_eq]
  -- The ideal is radical, since the kernel of a map to a reduced ring is radical.
  exact Ideal.perfectRing_quotient_nearZeros p I _ fun g ↦
    have : IsReduced (tilt.obj g.1) := isReduced_of_perfectRing (isPerfectTorsionFree_tilt g.1).left
    isRadical_bot.comap _

/-- Let `M` be an `O♭`-module and `J = PadicTest.tiltNearZeros c I`. Let `x ∈ R♭ ⊗_{O♭} M` have
image zero in `(R♭ ⧸ J) ⊗ M`. Then the same holds for `x` and the maps `g♭ ⊗ M`, `g♭` the map of
tilts: for some `a ∈ I`, `(g♭ ⊗ M) x = 0` for every map of tests `g` that makes `1 - a` a unit. -/
lemma PadicTest.mem_nearZeros_of_rTensor_eq_zero (M : ModuleCat OFlat) (x : TiltRing c ⊗[OFlat] M)
    (hx : (mkₐ OFlat (c.tiltNearZeros I)).toLinearMap.rTensor M x = 0) :
    x ∈ c.nearZeros I fun {d : PadicTest} (f : c ⟶ d) ↦
      ((tilt ⋙ tensorCoeff M).map f).hom.ker := by
  rw [tiltNearZeros, nearZeros_eq] at hx; rw [nearZeros_eq]
  exact Ideal.ker_rTensor_mkₐ_nearZeros_le (k := OFlat) (M := M) I
    (fun g : Σ d, c ⟶ d ↦ (mapGeneric g.2).toRingHom) (fun g ↦ (tilt.map g.2).hom) hx

end

/-- The support statement behind `tiltTheory`. Let `J = PadicTest.tiltNearZeros c I`, so the maps of
tests killing `I` are those whose tilt factors, uniquely, through the perfect algebra `R♭ ⧸ J`.
Then restriction of cohomology to these maps is onto as soon as `R♭ ⊗ M → (R♭ ⧸ J) ⊗ M` is, and a
section that dies along these maps has image zero in `(R♭ ⧸ J) ⊗ M`. It is a separate lemma so that
`tiltTheory` stays small for the kernel. -/
lemma tiltTheory_supp {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p]
    [Algebra Ω ℂ_[p]] (M : ModuleCat OFlat)
    (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) (c : PadicTest)
    (I : Ideal c.GenericRing) :
    let J : Ideal (TiltRing c) := c.nearZeros I fun f ↦ ker (tilt.map f).hom.toRingHom
    let q : tilt.obj c ⟶ CommAlgCat.of OFlat (c.TiltRing ⧸ J) := CommAlgCat.ofHom (mkₐ OFlat J)
    (Function.Surjective ((moduleCoeff (tensorCoeff M)).map q) → ∀ n : ℕ,
      Function.Surjective (H.map (tilt ⋙ moduleCoeff (tensorCoeff M))
        (freeAb.map (killingMaps (ringOf (genericTestOver Ω)) I).ι) n)) ∧
    ∀ x : (tilt ⋙ moduleCoeff (tensorCoeff M)).obj c,
      (∀ (d : PadicTest) (f : c ⟶ d), ⟨f⟩ ∈ (killingMaps (ringOf (genericTestOver Ω)) I) d →
        (tilt ⋙ moduleCoeff (tensorCoeff M)).map f x = 0) →
      (moduleCoeff (tensorCoeff M)).map q x = 0 := by
  intro J q
  refine surjective_and_map_eq_zero_of_quotient_sieve tilt
    (R := killingMaps (ringOf (genericTestOver Ω)) I) q
    (fun {d} f hf ↦ by
      have h_kill : ∀ y ∈ J, (tilt.map f).hom y = 0 := fun y ⟨a, ha, hy⟩ ↦
        hy d f (by simp [show mapGeneric f a = 0 from le_comap_of_map_le hf.le ha])
      refine ⟨ofHom (liftₐ _ (tilt.map f).hom h_kill), rfl, fun g hg ↦ ?_⟩
      ext ⟨y⟩
      exact ConcreteCategory.congr_hom hg y)
    (fun f g hg ↦ (map_eq_bot_iff_le_ker _).2 <| c.le_ker_of_tiltNearZeros_le_ker I f fun y hy ↦
      RingHom.mem_ker.mpr <| (ConcreteCategory.congr_hom hg y).symm.trans
        (mk_ker.ge.trans (ker_le_comap (K := ker g.hom.toRingHom) _) hy))
    (@ac (CommAlgCat.of OFlat (c.TiltRing ⧸ J)) (c.perfectRing_quotient_tiltNearZeros I))

/-- The theory (`New.Variety.Theory`, for the prime `ℓ = p`) on `p`-adic tests along `R ↦ R[1/p]`
(`New.Variety.genericTestOver`), with coefficients `R ↦ R♭ ⊗_{O♭} M`. It needs `p` invertible in
`Ω`, and every perfect `O♭`-algebra acyclic for these coefficients (`ac`,
`New.Variety.IsAcyclicOnPerfect`). For an ideal `I` of `R[1/p]`, the maps of tests that kill `I` are
those whose tilt factors, uniquely, through the perfect quotient `R♭ ⧸ J`, with
`J = PadicTest.tiltNearZeros c I`. Besides `p` killing the coefficients and Zariski descent (tilting
and `· ⊗ M` keep products), this gives the two other properties of a theory: restriction of
cohomology to these maps is onto, and a section that dies along them vanishes near every maximal
ideal containing `I`. -/
def tiltTheory {p : ℕ} (Ω : Type) [CommRing Ω] [InvertsPrime Ω p] [Algebra Ω ℂ_[p]]
    (M : ModuleCat OFlat) (ac : IsAcyclicOnPerfect (moduleCoeff (tensorCoeff M))) :
    Theory (genericTestOver Ω) :=
  have h_supp := tiltTheory_supp Ω M ac
  { functor := tilt ⋙ moduleCoeff (tensorCoeff M)
    prime_smul_eq_zero c x := ULift.down_injective (show p • x.down = 0 by
      simp [natCast_eq_zero_of_algebra_oFlat, ← Nat.cast_smul_eq_nsmul OFlat])
    -- Zariski descent: tilting and `· ⊗ M` keep the product of two tests. The rings `R[1/p]` do
    -- not depend on the ground field in `hasZariskiDescent_genericOver`, so `ℚ` will do.
    zariski_descent :=
      letI : EmbeddedInQpBar p ℚ := {}
      hasZariskiDescent_genericOver (k := ℚ) (𝟭 PadicTest)
        ⟨exists_quotient, fun f g hfg ↦ (bijective_prod_tilt f g hfg).map_prod
          (moduleCoeff (MonoidalCategory.tensorRight M) ⋙ forget AddCommGrpCat)⟩
    -- By `h_supp` it is enough that `R♭ ⊗ M → (R♭ ⧸ J) ⊗ M` is onto.
    restrict_surjective c I :=
      (h_supp c I).1 (ULift.map_surjective.2 (LinearMap.rTensor_surjective M Quot.exists_rep))
    dies_near c I x hx n hn hI := by
      -- By `h_supp`, `x` has image zero in `(R♭ ⧸ J) ⊗ M`.
      obtain ⟨a, ha, h_dies⟩ :=
        c.mem_nearZeros_of_rTensor_eq_zero I M x.down (congrArg ULift.down ((h_supp c I).2 x hx))
      -- `1 - a ∉ n`, since `a ∈ I ≤ n` and `1 ∉ n`.
      exact ⟨(1 - a : c.GenericRing), (n.sub_mem_iff_left (hI ha)).1.mt n.one_notMem, fun d f hf ↦
        congrArg _ (h_dies d f hf)⟩ }

end TiltedTheory

end New.Variety

end
