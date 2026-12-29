module

public import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.RingTheory.PiTensorProduct
public import Lib.General.Analysis.FourierTransforms
import Lib.Adelic.Adeles.AdditiveCharacter
import Lib.General.Topology
public import TauCeti.Analysis.Complex.AppellHumbert.Basic
public import TauCeti.Analysis.Complex.AppellHumbert.Translation
import TauCeti.Analysis.Complex.AppellHumbert.Nonvanishing
import TauCeti.Algebra.Module.ZLattice.BilinFormDual
import TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic
public import TauCeti.Algebra.Module.ZLattice.Quotient

/-!
# Theta functions on complex tori: Appell–Humbert data and factors of automorphy

This file defines theta functions on a finite-dimensional complex vector space `V` for a subgroup
`L` and a form `B`. The form has type `ThetaTori.LatticeForm L`, which is `RealComplexForm V`
tagged with `L` and imposes no condition. `B` is real linear in the first argument and complex
linear in the second, and is not assumed hermitian. The file also defines the Riemann form
`E = New.RealComplexForm.riemannForm B`, Appell–Humbert data, twisted translations and the dual
lattice, and proves their first properties. Under the assumption that `L` is a full lattice, it
treats positive Riemann forms and theta functions without zeros. Below,
`𝐞 t` is `exp (2πi t)` (`New.coe_fourierChar_eq_exp`).

## Main definitions and results

* `New.RealComplexForm.thetaSpace`: the entire `f` with
  `f (z + l) = χ l * exp (B l z + B l l / 2) * f z` for `l ∈ L`. Products and powers of theta
  functions are theta functions (`New.thetaSpace.mul`, `New.thetaSpace.pow`).
* `New.IsAppellHumbert`: Appell–Humbert data; then `riemannForm B` is integral on `L`
  (`New.IsAppellHumbert.le_dualLattice`).
* `New.RealComplexForm.thetaShift`: translation by `a` twisted by `exp (-(B a z + B a a / 2))`. Two
  of these commute, for Appell–Humbert data, up to `𝐞 (E u v)`
  (`New.IsAppellHumbert.thetaShift_comm`). Those by vectors of the dual lattice
  `New.RealComplexForm.dualLattice` preserve, for such data, the theta functions
  (`New.IsAppellHumbert.thetaShift_mem_of_mem_dualLattice`).

## Relation to the literature

Known; see `Lib.Shimura.ComplexTheta.DimensionFormula` for sources.
-/

@[expose] public section

noncomputable section

/-!
## Theta functions, Riemann forms and Appell–Humbert data

The definitions (theta functions, the Riemann form, Appell–Humbert data, twisted translations and
the dual lattice) and their first properties.
-/

section ThetaSpace

namespace New

open Complex LinearMap Submodule FourierTransform
open scoped Real

instance : SMulCommClass ℂ ℝ ℂ := inferInstance

instance : ContinuousAdd ℂ := inferInstance

@[simp]
lemma coe_fourierChar_eq_exp (t : ℝ) : 𝐞 t = exp (2 * π * I * t) := by
  simp [Real.fourierChar_apply, mul_right_comm]

/-- A finite-dimensional complex normed space. -/
class FinComplexSpace (V : Type*) extends NormedAddCommGroup V, NormedSpace ℂ V, Module.Finite ℂ V

-- The projections rank low, so that direct instances (on `ℂ`, for example) are found first.
attribute [instance 100] FinComplexSpace.toNormedAddCommGroup FinComplexSpace.toNormedSpace

instance : FinComplexSpace ℂ where

instance {ι V : Type*} [Fintype ι] [FinComplexSpace V] : FinComplexSpace (ι → V) where

/-- The continuous complex-valued forms B(u, v) on V that are real-linear in u and
complex-linear in v. -/
abbrev RealComplexForm (V : Type*) [FinComplexSpace V] : Type _ := V →L[ℝ] V →L[ℂ] ℂ

instance {V V' : Type*} [FinComplexSpace V] [FinComplexSpace V'] : FinComplexSpace (V × V') where

/-- The subgroup `L` of `V` is a lattice of full rank: it is discrete and spans `V` over the
reals. -/
class abbrev IsFullRankLattice {V : Type*} [FinComplexSpace V] (L : Submodule ℤ V) :=
  DiscreteTopology L, IsZLattice ℝ L

variable {V V' : Type*} [FinComplexSpace V] [FinComplexSpace V'] {L : Submodule ℤ V}
  (φ : V' →L[ℂ] V) (B : RealComplexForm V) (χ : V → ℂ) (u v : V)

/-- The type `New.RealComplexForm` V of forms on V, tagged with a subgroup L of V (the lattice).
`New.RealComplexForm.thetaSpace` and `New.RealComplexForm.dualLattice` read L from the type. No
condition is imposed. -/
abbrev ThetaTori.LatticeForm (_ : Submodule ℤ V) : Type _ := RealComplexForm V

/-! ### Definitions -/

/-- The pull-back (u, v) ↦ B(φu, φv) of the form B along the complex-linear map φ. -/
@[simps! apply_apply]
def RealComplexForm.pullForm : V' →L[ℝ] V' →L[ℂ] ℂ :=
  (φ.precomp ℂ).restrictScalars ℝ ∘L B ∘L φ.restrictScalars ℝ

/-- The space of theta functions of type (B, χ) for L: entire f on V with
f(z + l) = χ(l)·exp(B(l,z) + B(l,l)/2)·f(z) for l in L. -/
def RealComplexForm.thetaSpace (B : ThetaTori.LatticeForm L) : Submodule ℂ (V → ℂ) :=
  ofLinearComb
    {f : V → ℂ |
      Differentiable ℂ f ∧
      ∀ l ∈ L, ∀ z : V, f (z + l) = χ l * Complex.exp (B l z + B l l / 2) * f z}
    ⟨0, by simp⟩ (by
      simp +contextual only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, and_imp,
        field, implies_true, and_true]
      fun_prop)

/-- The Riemann form of B: the alternating real form E(u, v) = Im(B(u,v) − B(v,u))/(2π). It is
additive in B, as a map from forms to real bilinear forms on V. -/
def RealComplexForm.riemannForm : RealComplexForm V →+ LinearMap.BilinForm ℝ V :=
  AddMonoidHom.mk'
    (fun B ↦
      mk₂ ℝ (fun u v ↦ (B u v - B v u).im / (2 * π)) (by simp; grind) (by simp; grind)
        (by simp; grind) (by simp; grind))
    (by simp [ext_iff₂]; grind)

/-- The complex number exp(2πi E(u, v)) of modulus one, where E is the Riemann form
`New.RealComplexForm.riemannForm` of B. -/
abbrev RealComplexForm.riemannPhase : ℂ := 𝐞 (B.riemannForm u v)

/-- Definition of the Riemann form associated to a sesquilinear form `B`. -/
lemma riemannForm_def : B.riemannForm u v = (B u v - B v u).im / (2 * π) := rfl

/-- Appell–Humbert data: Re B is symmetric, and on L one has |χ| = 1 and
χ(l + m) = χ(l)χ(m)·exp(πi E(m, l)), E the Riemann form of B. -/
@[mk_iff]
class IsAppellHumbert (B : ThetaTori.LatticeForm L) (χ : V → ℂ) where
  /-- The real part of B is symmetric. -/
  re_symm (u v : V) : (B u v).re = (B v u).re
  /-- The multiplier χ has absolute value 1 on L. -/
  norm_eq_one : ∀ l ∈ L, ‖χ l‖ = 1
  /-- χ is a semicharacter of L for the Riemann form E of B:
  χ(l + m) = χ(l) χ(m) exp(π i E(m, l)). -/
  semicharacter : ∀ l ∈ L, ∀ m ∈ L, χ (l + m) = χ l * χ m * exp (π * I * B.riemannForm m l)

/-- The Riemann form E of B is positive: E(u, iu) > 0 for every u ≠ 0. -/
@[mk_iff pr_iff]
class IsPosRiemann : Prop where
  /-- E(u, iu) > 0 for every u ≠ 0. -/
  riemannForm_pos : ∀ u ≠ (0 : V), 0 < B.riemannForm u (I • u)

/-- The twisted translation by `a`, a complex-linear map on all functions `V → ℂ`:
`thetaShift B a f z = exp (-(B a z + B a a / 2)) * f (z + a)`. The factor is the inverse of the
exponential in `New.RealComplexForm.thetaSpace`, so for `a ∈ L` it multiplies a theta function by
`χ a`. -/
@[simps! -isSimp apply]
def RealComplexForm.thetaShift (a : V) : (V → ℂ) →ₗ[ℂ] V → ℂ :=
  (fun z ↦ Complex.exp (-(B a z + B a a / 2))) • funLeft ℂ ℂ (· + a)

/-- The dual of L for the Riemann form E of B: the v in V with E(v, l) an integer for all l in
L. -/
def RealComplexForm.dualLattice (B : ThetaTori.LatticeForm L) : Submodule ℤ V :=
  (B.riemannForm.dualSubmodule L).copy {v : V | ∀ l ∈ L, ∃ n : ℤ, B.riemannForm v l = n}
    (by simp [BilinForm.dualSubmodule, eq_comm])

/-- `L` as a subgroup of `New.RealComplexForm.dualLattice`, so that the dual lattice modulo `L` is
`B.dualLattice ⧸ B.latticeInDual`. -/
abbrev RealComplexForm.latticeInDual (B : ThetaTori.LatticeForm L) : AddSubgroup B.dualLattice :=
  (L.submoduleOf B.dualLattice).toAddSubgroup

export RealComplexForm (pullForm pullForm_apply_apply riemannForm thetaShift thetaShift_apply
  thetaSpace)

@[fun_prop, local simp]
lemma differentiable_thetaShift {f : V → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (B.thetaShift u f) :=
  .mul (by fun_prop) (hf.comp (differentiable_id.add_const u))

/-- The Riemann form of the pulled-back form `B.pullForm φ` is the pullback of `B.riemannForm`
along `φ`. -/
lemma riemannForm_pullForm (u v : V') :
    riemannForm (B.pullForm φ) u v = B.riemannForm (φ u) (φ v) :=
  rfl

variable {B} {B' : RealComplexForm V} {f g : V → ℂ} (n : ℕ)

/-- Skew-symmetry of the Riemann form. -/
lemma riemannForm_swap : B.riemannForm v u = -B.riemannForm u v := by simp [riemannForm, fieldEq]

@[simp] lemma riemannForm_self : B.riemannForm u u = 0 := by simp [riemannForm]

/-- Pointwise evaluation of the theta translation `B.thetaShift a f` at `z`. -/
lemma thetaShift_apply_apply (a z : V) :
    B.thetaShift a f z = exp (-(B a z + B a a / 2)) * f (z + a) :=
  rfl

/-- A real linear form φ with 𝐞(φ x) = 1 for every x is zero. -/
lemma eq_zero_of_forall_fourierChar_eq_one {W : Type*} [AddCommMonoid W] [Module ℝ W]
    (φ : W →ₗ[ℝ] ℝ)
    (h_exp : ∀ x : W, (𝐞 (φ x) : ℂ) = 1) :
    φ = 0 := by
  by_contra h_ne
  obtain ⟨x, hx⟩ := φ.surjective h_ne 2⁻¹
  have h : (-1 : ℂ) = 1 := by simpa [hx, mul_right_comm _ _ (2⁻¹ : ℂ)] using h_exp x
  norm_num at h

@[simp]
lemma thetaShift_zero : B.thetaShift 0 f = f := by
  simp [funext_iff, thetaShift_apply]

@[simp]
lemma thetaShift_mul : (B + B').thetaShift u (f * g) = B.thetaShift u f * B'.thetaShift u g := by
  simp [funext_iff, thetaShift_apply, add_div, exp_add, exp_neg, fieldEq]

@[simp]
lemma thetaShift_pow : (n • B).thetaShift u (f ^ n) = B.thetaShift u f ^ n := by
  simp [funext_iff, thetaShift_apply, exp_add, exp_neg, mul_pow, ← exp_nsmul, mul_div]

/-- If Re B(u, u) > 0 for every u ≠ 0, the Riemann form of B is positive. -/
lemma isPosRiemann_of_re_pos (h_re_pos : ∀ u ≠ (0 : V), 0 < (B u u).re) : IsPosRiemann B :=
  ⟨fun u hu ↦ pos_of_mul_pos_right (a := 2 * π) (by
    simpa [riemannForm_def, field, sub_eq_add_neg] using
      add_pos (h_re_pos u hu) (h_re_pos (I • u) (smul_ne_zero I_ne_zero hu))) (by positivity)⟩

/-- A positive integer multiple of a positive Riemann form is again a positive Riemann form. -/
lemma IsPosRiemann.nsmul (h_pos : IsPosRiemann B) {n : ℕ} (hn : n ≠ 0) : IsPosRiemann (n • B) :=
  ⟨fun u hu ↦ by simpa using mul_pos (Nat.cast_pos.2 hn.bot_lt) (h_pos.riemannForm_pos u hu)⟩

instance [h : IsPosRiemann B] [NeZero n] : IsPosRiemann (n • B) := h.nsmul NeZero.out

variable {B B' : ThetaTori.LatticeForm L} {χ} {χ' : V → ℂ} {l : V} {m : ℕ} {a : V}

variable (B χ) in
/-- The term exp(B(x, y − x + l) − B(l,y) − B(l,l)/2)/χ(l) of the Poincaré series at (x, y), for
l in L. -/
def ThetaTori.LatticeForm.poincareTerm (x y : V) (l : L) : ℂ :=
  Complex.exp (B x (y - x + l) - B l y - B l l / 2) / χ l

variable (B χ) in
/-- The Poincaré series K(x, y) = ∑_{l ∈ L} exp(B(x, y − x + l) − B(l,y) − B(l,l)/2)/χ(l) of
Appell–Humbert data (B, χ). -/
def ThetaTori.LatticeForm.poincareSeries (x y : V) : ℂ := tsum (B.poincareTerm χ x y)

/-- Every theta function of type `(B, χ)` is holomorphic on `V`. -/
lemma differentiable_of_mem_thetaSpace (hf : f ∈ B.thetaSpace χ) : Differentiable ℂ f := hf.1

/-- The automorphy law of a theta function of type (B, χ) at `z + l`, for `l` in `L`. -/
lemma apply_add_of_mem_thetaSpace (hf : f ∈ B.thetaSpace χ) (hl : l ∈ L) (z : V) :
    f (z + l) = χ l * exp (B l z + B l l / 2) * f z :=
  hf.2 l hl z

/-- A vector `a` lies in the dual lattice of `m • B` if and only if `m • a` lies in the dual
lattice of `B`. -/
lemma ThetaTori.mem_dualLattice_nsmul : a ∈ (m • B).dualLattice ↔ m • a ∈ B.dualLattice :=
  forall_congr' (by simp)

section BundledData

variable {B : ThetaTori.LatticeForm L} {χ f : V → ℂ}

/-- Restrict the semicharacter to the lattice to obtain a bundled Appell–Humbert datum. -/
def IsAppellHumbert.toAppellHumbertData (h : IsAppellHumbert B χ) :
    TauCeti.AppellHumbertData L where
  form := B
  re_form_comm := h.re_symm
  semichar l := ⟨χ l, mem_sphere_zero_iff_norm.mpr (h.norm_eq_one l l.property)⟩
  semichar_add_eq_circleExp_mul_mul l m := by
    ext
    simp only [Submodule.coe_add, h.semicharacter l l.property m m.property, riemannForm_def]
    rw [mul_comm (χ l * χ m), ← mul_assoc]
    congr 2
    push_cast
    field_simp [Real.pi_ne_zero]

/-- The bundled datum has the same theta functions, with the same law of translation. -/
lemma IsAppellHumbert.mem_thetaSpace_toAppellHumbertData (h : IsAppellHumbert B χ) :
    f ∈ h.toAppellHumbertData.thetaSpace ↔ f ∈ B.thetaSpace χ := by
  rw [TauCeti.AppellHumbertData.mem_thetaSpace_iff]
  change (_ ∧ _) ↔ Differentiable ℂ f ∧ ∀ l ∈ L, ∀ z : V,
    f (z + l) = χ l * exp (B l z + B l l / 2) * f z
  simp [IsAppellHumbert.toAppellHumbertData, TauCeti.AppellHumbertData.factor_def, Subtype.forall]

variable [hB : IsAppellHumbert B χ] in
/-- Passing to the bundled datum reverses the arguments of the Riemann form. -/
lemma IsAppellHumbert.toAppellHumbertData_riemannForm (u v : V) :
    hB.toAppellHumbertData.riemannForm u v = B.riemannForm v u := by
  rw [TauCeti.AppellHumbertData.riemannForm_apply, riemannForm_def]
  rfl

end BundledData

variable [hB : IsAppellHumbert B χ]
include hB

/-! ### Consequences of the Appell–Humbert conditions -/

namespace IsAppellHumbert

/-- As `Re B` is symmetric, `B u v - B v u` is purely imaginary, equal to `2πi E(u, v)`. -/
lemma sub_eq_riemannForm : B u v - B v u = 2 * π * I * B.riemannForm u v := by
  simpa only [show hB.toAppellHumbertData.form = B from rfl,
    hB.toAppellHumbertData_riemannForm] using
    hB.toAppellHumbertData.form_sub_form v u

/-- Twisted translation for `hB.toAppellHumbertData` equals `B.thetaShift`. -/
lemma toAppellHumbertData_twistedTranslate (a : V) :
    hB.toAppellHumbertData.twistedTranslate a = B.thetaShift a := by
  ext f z
  rw [TauCeti.AppellHumbertData.twistedTranslate_apply, thetaShift_apply_apply]
  rfl

/-- For Appell–Humbert data (`B`, `χ`) on `L`, the twisted translation
`thetaShift B a f z = exp (-(B a z + B a a / 2)) * f (z + a)` by `v` followed by the one by `u`
equals `exp (π i E(u, v))` times the twisted translation by `u + v`. Here E is the Riemann form of
`B`, and the identity holds for every function `f : V → ℂ`. -/
lemma thetaShift_thetaShift (u v : V) :
    B.thetaShift u (B.thetaShift v f) =
      exp (π * I * B.riemannForm u v) • B.thetaShift (u + v) f := by
  have hs : B.riemannForm v u = -B.riemannForm u v := riemannForm_swap _ _
  simpa only [hB.toAppellHumbertData_twistedTranslate, hB.toAppellHumbertData_riemannForm, hs,
    ofReal_neg, mul_neg, neg_neg] using
    hB.toAppellHumbertData.twistedTranslate_twistedTranslate u v f

/-- The sum of the forms and the product of the multipliers of two Appell–Humbert data are again
Appell–Humbert data. -/
lemma add (hB' : IsAppellHumbert B' χ') : IsAppellHumbert (B + B') (χ * χ') where
  re_symm u v := by simp [hB.re_symm u v, hB'.re_symm u v]
  norm_eq_one l hl := by simp [hB.norm_eq_one l hl, hB'.norm_eq_one l hl]
  semicharacter l hl m hm := by
    simp [hB.semicharacter l hl m hm, hB'.semicharacter l hl m hm, mul_add, exp_add]
    ring

/-- If `(B, χ)` are Appell–Humbert data, then so are `(-B, χ⁻¹)`. -/
lemma neg : IsAppellHumbert (-B) χ⁻¹ where
  re_symm u v := by simp [hB.re_symm u v]
  norm_eq_one l hl := by simp [hB.norm_eq_one l hl]
  semicharacter l hl m hm := by simp [hB.semicharacter l hl m hm, exp_neg, mul_comm]

/-- If `(B, χ)` are Appell–Humbert data, then so are `(n • B, χ ^ n)`. -/
instance nsmul : IsAppellHumbert (n • B) (χ ^ n) where
  re_symm u v := by simp [hB.re_symm u v]
  norm_eq_one l hl := by simp [hB.norm_eq_one l hl]
  semicharacter l hl m hm := by
    simp [hB.semicharacter l hl m hm, mul_pow, ← exp_natCast_mul, mul_left_comm]

/-- Multiplying `χ` by the unitary character `l ↦ exp (2πi E(l, a))`, with `E` the Riemann form of
any `C` (by default `B`), keeps the Appell–Humbert conditions. -/
instance mul_riemannPhase (a : V) (C : RealComplexForm V := B) :
    IsAppellHumbert B fun l : V ↦ χ l * C.riemannPhase l a where
  re_symm := hB.re_symm
  norm_eq_one l hl := by simp [hB.norm_eq_one l hl, norm_exp]
  semicharacter l hl m hm := by
    simp [RealComplexForm.riemannPhase, hB.semicharacter l hl m hm, mul_add, exp_add]
    ring

/-- For Appell–Humbert data, two twisted translations commute up to the phase 𝐞(E(u, v)). -/
lemma thetaShift_comm (u v : V) :
    B.thetaShift u (B.thetaShift v f) = B.riemannPhase u v • B.thetaShift v (B.thetaShift u f) := by
  simpa only [hB.toAppellHumbertData_twistedTranslate, hB.toAppellHumbertData_riemannForm,
    RealComplexForm.riemannPhase, Real.fourierChar_apply, Circle.coe_exp, mul_assoc] using
    hB.toAppellHumbertData.twistedTranslate_twistedTranslate_eq_smul_swap u v f

/-- The semicharacter `χ` of Appell–Humbert data does not vanish on the lattice `L`. -/
lemma ne_zero (hl : l ∈ L) : χ l ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [hB.norm_eq_one l hl])

/-- The dual lattice of `hB.toAppellHumbertData` equals `B.dualLattice`. -/
lemma toAppellHumbertData_dualSubmodule :
    hB.toAppellHumbertData.riemannForm.dualSubmodule L = B.dualLattice := by
  ext v
  rw [RealComplexForm.dualLattice, Submodule.copy_eq,
    BilinForm.mem_dualSubmodule, BilinForm.mem_dualSubmodule]
  refine forall₂_congr fun l _ ↦ ?_
  rw [hB.toAppellHumbertData_riemannForm, riemannForm_swap v l, neg_mem_iff]

/-- For Appell–Humbert data, L lies in its dual lattice: the Riemann form is integral on L. -/
lemma le_dualLattice : L ≤ B.dualLattice :=
  hB.toAppellHumbertData_dualSubmodule ▸ hB.toAppellHumbertData.le_dualSubmodule

/-- For Appell–Humbert data, if n • a and m • b lie in L, then exp(πi E(a, b)) is a root of unity
of order dividing 2nm. -/
lemma exp_riemannForm_pow_eq_one {n m : ℕ} {b : V} (hna : n • a ∈ L)
    (hmb : m • b ∈ L) :
    exp (π * I * B.riemannForm a b) ^ (2 * n * m) = 1 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, B.riemannForm (n • a) (m • b) = k := hB.le_dualLattice hna (m • b) hmb
  have h_int : (n : ℂ) * m * B.riemannForm a b = k := by
    rw [← ofReal_intCast, ← hk]
    simp [mul_assoc]
  rw [← exp_natCast_mul, exp_eq_one_iff]
  refine ⟨k, ?_⟩
  push_cast
  linear_combination (2 * π * I) * h_int

/-- If `(B, χ)` and `(B', χ')` are Appell–Humbert data with the same Riemann form and the same
multiplier on `L`, then multiplication by `exp ((B' z z - B z z) / 2)` turns theta functions of the
first type into theta functions of the second. -/
lemma exp_mul_mem_thetaSpace (hB' : IsAppellHumbert B' χ')
    (h_riem : B.riemannForm = B'.riemannForm) (hχ : ∀ l ∈ L, χ l = χ' l) (hf : f ∈ B.thetaSpace χ) :
    (fun z : V ↦ Complex.exp ((B' z z - B z z) / 2) * f z) ∈ B'.thetaSpace χ' := by
  apply hB'.mem_thetaSpace_toAppellHumbertData.mp
  apply TauCeti.AppellHumbertData.exp_mul_mem_thetaSpace (D := hB.toAppellHumbertData)
  · exact LinearMap.ext₂ fun u v ↦ by simp only [toAppellHumbertData_riemannForm, h_riem]
  · exact funext fun l ↦ Subtype.ext (hχ l l.property)
  · exact hB.mem_thetaSpace_toAppellHumbertData.mpr hf

end IsAppellHumbert

omit hB in
/-- Lattice-translation law for theta functions: shifting `f ∈ B.thetaSpace χ` by
`l ∈ L` cancels the automorphy factor and scales `f` by `χ l`. -/
lemma thetaShift_of_mem (hf : f ∈ B.thetaSpace χ) (hl : l ∈ L) : B.thetaShift l f = χ l • f := by
  funext z
  rw [thetaShift_apply_apply, apply_add_of_mem_thetaSpace hf hl z, exp_neg]
  simp [field]

omit hB in
/-- Unwinding `B.thetaShift l f = χ l • f` recovers the theta automorphy equation at `z + l`, so a
differentiable `f` with `B.thetaShift l f = χ l • f` for every `l ∈ L` lies in `B.thetaSpace χ`.
This is the converse of `thetaShift_of_mem`. -/
private lemma mem_thetaSpace_of_thetaShift (hf : Differentiable ℂ f)
    (h_shift : ∀ l ∈ L, B.thetaShift l f = χ l • f) : f ∈ B.thetaSpace χ := by
  refine ⟨hf, fun l hl z ↦ ?_⟩
  have h := congrFun (h_shift l hl) z
  rw [thetaShift_apply_apply, exp_neg, inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _)] at h
  simpa [mul_left_comm, mul_assoc] using h

/-! ### Translates, products and powers of a theta function -/

namespace IsAppellHumbert

/-- On a theta function, adding a lattice vector `l` to `u` changes the translation by `u` only by
a scalar. -/
lemma thetaShift_add_eq_smul_of_mem (hf : f ∈ B.thetaSpace χ) (u : V) (hl : l ∈ L) :
    B.thetaShift (u + l) f = (exp (-(π * I * B.riemannForm u l)) * χ l) • B.thetaShift u f := by
  -- Translation by `l ∈ L` multiplies `f` by `χ l`; compose it with translation by `u`.
  have h_comp : B.thetaShift u (B.thetaShift l f) =
      exp (π * I * B.riemannForm u l) • B.thetaShift (u + l) f :=
    hB.thetaShift_thetaShift u l
  rw [thetaShift_of_mem hf hl, map_smul] at h_comp
  rw [mul_smul, h_comp, smul_smul, exp_neg, inv_mul_cancel₀ (exp_ne_zero _), one_smul]

/-- For Appell–Humbert data (B, χ) for a subgroup `L` of the complex space `V`, the translate by
`a ∈ V` of a theta function is a theta function for the multiplier `l ↦ χ l * exp (2πi E(l, a))`. -/
lemma thetaShift_mem (hf : f ∈ B.thetaSpace χ) (a : V) :
    B.thetaShift a f ∈ B.thetaSpace fun l : V ↦ χ l * B.riemannPhase l a := by
  refine mem_thetaSpace_of_thetaShift
    (differentiable_thetaShift B a (differentiable_of_mem_thetaSpace hf)) fun l hl ↦ ?_
  rw [hB.thetaShift_comm l a, thetaShift_of_mem hf hl, map_smul, smul_smul, mul_comm]

/-- For Appell–Humbert data, the twisted translation by a vector a of the dual lattice maps theta
functions of type (B, χ) to theta functions of the same type. -/
lemma thetaShift_mem_of_mem_dualLattice (ha : a ∈ B.dualLattice)
    (hf : f ∈ B.thetaSpace χ) :
    B.thetaShift a f ∈ B.thetaSpace χ := by
  have h_mem := hB.thetaShift_mem hf a
  refine ⟨differentiable_of_mem_thetaSpace h_mem, fun l hl z ↦ ?_⟩
  obtain ⟨k, hk⟩ := ha l hl
  have h_one : B.riemannPhase l a = 1 := by simp [riemannForm_swap a, hk, ← zsmul_eq_mul', exp_neg]
  simpa only [h_one, mul_one] using apply_add_of_mem_thetaSpace h_mem hl z

/-- Let (B, χ) be Appell–Humbert data and `a` a vector in the dual lattice of L. This is the twisted
translation `New.RealComplexForm.thetaShift` by `a`, as an endomorphism of the theta functions of
type (B, χ). -/
abbrev thetaShiftEnd (a : B.dualLattice) : B.thetaSpace χ →ₗ[ℂ] B.thetaSpace χ :=
  (B.thetaShift a).restrict fun _ ↦ hB.thetaShift_mem_of_mem_dualLattice a.prop

end IsAppellHumbert

omit hB

/-- The product of theta functions of types `(B, χ)` and `(B', χ')` is a theta function of type
`(B + B', χ * χ')`. -/
lemma thetaSpace.mul (hf : f ∈ B.thetaSpace χ) (hg : g ∈ B'.thetaSpace χ') :
    f * g ∈ (B + B').thetaSpace (χ * χ') := by
  refine mem_thetaSpace_of_thetaShift
    ((differentiable_of_mem_thetaSpace hf).mul (differentiable_of_mem_thetaSpace hg)) fun l hl ↦ ?_
  rw [thetaShift_mul, thetaShift_of_mem hf hl, thetaShift_of_mem hg hl]
  ext z
  simp [mul_mul_mul_comm]

/-- The `n`-th power of a theta function of type `(B, χ)` is one of type `(n • B, χ ^ n)`. -/
lemma thetaSpace.pow (hf : f ∈ B.thetaSpace χ) (n : ℕ) : f ^ n ∈ (n • B).thetaSpace (χ ^ n) := by
  refine mem_thetaSpace_of_thetaShift ((differentiable_of_mem_thetaSpace hf).pow n) fun l hl ↦ ?_
  rw [thetaShift_pow, thetaShift_of_mem hf hl]
  ext z
  simp [mul_pow]

end New

end ThetaSpace

/-!
## Positive Riemann forms and theta functions without zeros

`L` is a full lattice in a finite-dimensional complex space `V`, and the form `B` is real-linear in
the first variable and complex-linear in the second.

* `New.IsPosRiemann.isDualFamily`: for a positive Riemann form `E` the characters
  `x ↦ exp (2πi E(x, a))`, `a` in the dual lattice, separate the points of `V ⧸ L`.
* `New.IsAppellHumbert.eq_exp_of_ne_zero`: a theta function without zeros is
  `f 0 * exp (B z z / 2)`.
-/

namespace New

open FourierTransform Complex Module MeasureTheory QuotientAddGroup Fintype Quotient
  LinearMap.BilinForm Submodule Finset ComplexConjugate IsZLattice

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L] {B : ThetaTori.LatticeForm L}
  {χ f : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B] (hf : f ∈ B.thetaSpace χ)

/-! ### Positive Riemann forms and the dual lattice -/

omit [IsFullRankLattice L] in
/-- A positive Riemann form (instance `hp`) is nondegenerate. -/
lemma IsPosRiemann.nondegenerate : B.riemannForm.Nondegenerate :=
  .ofSeparatingLeft fun u hu ↦ by_contra fun h_ne ↦ (hp.riemannForm_pos u h_ne).ne' (hu _)

omit [IsFullRankLattice L] in
/-- Positivity of the Riemann form is an open condition on `B`: if the Riemann form of `B` is
positive (instance `hp`), so is that of `B - A` for every `A` near `0`. -/
lemma IsPosRiemann.eventually_add_neg :
    ∀ᶠ A : ThetaTori.LatticeForm L in nhds 0, IsPosRiemann (B + -A) := by
  have sphere_pos : ∀ᶠ A in nhds (0 : RealComplexForm V), ∀ u ∈ Metric.sphere (0 : V) 1,
      (B - A).riemannForm u (I • u) ∈ Set.Ioi 0 := by
    refine (isCompact_sphere 0 1).eventually_forall_mem (fun A u ↦ (B - A).riemannForm u (I • u)) _
      (fun u hu ↦ Ioi_mem_nhds ?_) ?_
    · simpa using hp.riemannForm_pos u (ne_zero_of_mem_unit_sphere ⟨u, hu⟩)
    · simp only [riemannForm_def]
      fun_prop
  filter_upwards [sphere_pos] with A hA
  refine ⟨fun u hu ↦ ?_⟩
  have h_unit : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : V) 1 := by simp [norm_smul, hu]
  simpa [smul_comm I, hu, norm_smul] using hA (‖u‖⁻¹ • u) h_unit

/-- If the Riemann form of `B` is positive (instance `hp`), the dual lattice
`New.RealComplexForm.dualLattice` is a full lattice in `V`. -/
scoped instance IsAppellHumbert.isFullRankLattice_dualLattice :
    IsFullRankLattice B.dualLattice := by
  rw [RealComplexForm.dualLattice, copy_eq, ← (finBasis _ L).ofZLatticeBasis_span ℝ,
    dualSubmodule_span_of_basis _ hp.nondegenerate]
  exact {}

/-- For a positive Riemann form `E` of `B` (instance `hp`), `a ↦ (x ↦ exp (2πi E(x, a)))` embeds the
dual lattice in the unitary characters of `V ⧸ L`, and these characters separate the points of
`V ⧸ L`. -/
lemma IsPosRiemann.isDualFamily :
    IsDualFamily L.toAddSubgroup fun (a : B.dualLattice) (x : V) ↦ 𝐞 (B.riemannForm x a) where
  periodic a := by
    refine ⟨by continuity, fun l hl x ↦ ?_⟩
    obtain ⟨n, hn⟩ : ∃ n : ℤ, B.riemannForm a l = n := a.prop l hl
    simp [riemannForm_swap (a : V), hn, exp_add, exp_neg, mul_add, ← zsmul_eq_mul']
  add_left a b x := by simp [exp_add, mul_add]
  add_right a x y := by simp [exp_add, mul_add]
  norm_eq_one a x := by simp [norm_exp]
  mem_of_forall_eq_one x hx := by
    have h_double_dual :
        B.riemannForm.flip.dualSubmodule (B.riemannForm.dualSubmodule L) = L :=
      B.riemannForm.dualSubmodule_flip_dualSubmodule_of_isZLattice hp.nondegenerate L
    rw [← h_double_dual, Submodule.mem_toAddSubgroup, mem_dualSubmodule]
    intro a ha
    have ha_dual : a ∈ B.dualLattice := by rwa [RealComplexForm.dualLattice, copy_eq]
    have h_one : (𝐞 (B.riemannForm x a) : ℂ) = 1 := hx ⟨a, ha_dual⟩
    simpa [↓Circle.coe_eq_one, ↓Real.fourierChar_eq_one_iff, riemannForm_swap x, eq_comm] using
      h_one
  eq_zero_of_forall_eq_one a ha := by
    have h_form_zero : B.riemannForm.flip (a : V) = 0 := eq_zero_of_forall_fourierChar_eq_one _ ha
    simpa using LinearMap.ker_eq_bot'.mp hp.nondegenerate.flip.ker_eq_bot _ h_form_zero

include hB hf

omit hp

/-! ### Theta functions on complex lines -/

/-- Let (B, χ) be Appell–Humbert data (instance `hB`) and f a theta function of that type
(hypothesis `hf`). Then the values ‖thetaShift u f 0‖ = |exp(−B(u, u)/2)·f(u)|, for u in V, form a
compact set. -/
lemma IsAppellHumbert.isCompact_range_norm_thetaShift :
    IsCompact (Set.range fun u : V ↦ ‖B.thetaShift u f 0‖) := by
  have := (differentiable_of_mem_thetaSpace hf).continuous
  refine isCompact_range_of_periodic L _ ?_ fun u l hl ↦ ?_
  · simp only [thetaShift_apply_apply]
    fun_prop
  · simp [thetaShift_add_eq_smul_of_mem hf u hl, norm_exp, hB.norm_eq_one l hl]

/-- Let f be a theta function (hypothesis `hf`) for Appell–Humbert data (B, χ) (instance `hB`) on
the full lattice L in V. If the Riemann form E of B satisfies E(u, iu) ≤ 0, then
f(tu) = exp(t²B(u, u)/2)·f(0) for every complex t. -/
lemma IsAppellHumbert.apply_smul_of_nonpos (u : V) (h_nonpos : B.riemannForm u (I • u) ≤ 0)
    (t : ℂ) :
    f (t • u) = exp (t * t * B u u / 2) * f 0 := by
  exact TauCeti.AppellHumbertData.apply_smul_of_riemannForm_nonpos
    (hB.mem_thetaSpace_toAppellHumbertData.mpr hf) u
    (by simpa only [hB.toAppellHumbertData_riemannForm] using h_nonpos) t

/-- If a theta function f (hypothesis `hf`) for Appell–Humbert data (B, χ) (instance `hB`) has no
zero on V, then the Riemann form of B vanishes identically, χ is 1 on L, and
f(z) = f(0)·exp(B(z, z)/2) for all z. -/
lemma IsAppellHumbert.eq_exp_of_ne_zero (hf_ne : ∀ z : V, f z ≠ 0) :
    B.riemannForm = 0 ∧ (∀ l ∈ L, χ l = 1) ∧ ∀ z : V, f z = exp (B z z / 2) * f 0 := by
  obtain ⟨h_form, h_char, h_exp⟩ :=
    TauCeti.AppellHumbertData.eq_exp_of_ne_zero (hB.mem_thetaSpace_toAppellHumbertData.mpr hf) hf_ne
  refine ⟨LinearMap.ext₂ fun u v ↦ ?_, fun l hl ↦ ?_, h_exp⟩
  · rw [← hB.toAppellHumbertData_riemannForm v u, h_form]
    rfl
  · exact congrArg (fun c : L → Circle ↦ (c ⟨l, hl⟩ : ℂ)) h_char

omit hf

end New

end
