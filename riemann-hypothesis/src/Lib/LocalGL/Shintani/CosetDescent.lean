module

public import Lib.Adelic.Unitary.ComponentsAndBlockSums
public import Lib.LocalGL.Shintani.CosetRootChoice
public import Lib.LocalGL.Green.HallAlgebra
import Lib.General.LinearAlgebra.MatrixPolynomials
import Lib.LocalGL.Green.CuspidalFunctions
import TauCeti.FieldTheory.Galois.FixedField
import TauCeti.GroupTheory.SemidirectProduct.NormHom
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.EigenvalueLift
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.Lift
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Shintani.TorusLift

/-!
# Descent of class functions along a coset and lifts from GL_n(k') ⋊ Gal(k'/k)

This file applies descent along a coset to `GL_n(k') ⋊ Gal(k'/k)` for an extension `k'/k` of finite
fields. Here functions on similarity classes of matrices (`New.Hall k`) are multiplied by parabolic
induction. It defines lifts of such functions from `k` to `k'` and proves that they are stable under
differences and products. It then shows that the eigenvalue sums `New.Hall.brauerLift k θ` have
virtual lifts.

## Main definitions and results

* `New.DescendsTo Φ X`: a function Φ on GL_n(k') ⋊ Gal(k'/k) (`New.GalSemidirect`) descends to X,
  that is, Φ(s) = X(s^{ord σ}) on the coset of each σ whose fixed field is the field of X.
* `New.Lift Z F F'`: in each rank, some `Z`-combination of characters of `GL_n(k') ⋊ Gal(k'/k)`
  descends to `F` over `k` and to `F'` over `k'`.
* `New.Lift.sub`, `New.Lift.mul`, `New.Lift.mulMoebius`,
  `New.Lift.rankPart_mulMoebius_mul_constOne`: lifts are stable under differences, under the
  product, and under pointwise multiplication by the inverse μ (`moebius`; `F.mulMoebius` is F·μ) of
  the constant function 1.
* `New.exists_torus_induced_descendsTo`: the character induced from (k' ⊗ L)ˣ ⋊ Gal(k'/k), for
  [L:k] = m, descends to C_θ·μ over k, where C_θ = `New.Hall.greenCuspidal` k θ.
* `New.exists_lift_brauerLift`: the eigenvalue sum `β_θ = New.Hall.brauerLift k θ` has a virtual
  lift. It is obtained from `New.exists_torus_induced_descendsTo` by recursion on the rank and
  `β_θ = −C_θ ∗ 𝟙`.

Notions from other files:
* `New.Hall.constOne`: The complex-valued function on classes of endomorphisms that takes the value
  1 on every class, in every dimension.
* `New.Hall.rankPart`: The function on similarity classes equal to F on classes of dimension n and
  zero on the others.
* `New.Hall.rankInner`: For complex functions F, H on similarity classes, the average over GL_n(k)
  of the conjugate of F times H.
* `New.IsRootChoice` (`Lib.LocalGL.Shintani.CosetRootChoice`): a conjugation-equivariant choice of
  `(ord σ)`-th roots over `σ`.
* `New.induceClassFn` (`Lib.LocalGL.Shintani.CosetRootChoice`): induction of class functions
  along `ρ` over `Γ`.

## Relation to the literature

Known; see `Lib.LocalGL.Shintani.LiftingGreenCharacters` and `Lib.LocalGL.Green.CuspidalFunctions`
for sources.
-/

@[expose] public section

namespace New

/-!
## Descent from GL_n(k') ⋊ Gal(k'/k) and lifts under products

`F.evalGL` is the restriction of a function `F` in `New.Hall k` to one `GL_n(k)`, and
`New.virtualChars Z G` is the `Z`-span of the characters of `G`. For levels `b : n → ι`,
`parabolic b` is the subgroup of block upper triangular matrices and `blockHom b i` takes the
diagonal block of level `i`.
-/

section CharacterLifts

open Finset Matrix GeneralLinearGroup Hall SemidirectProduct Function Fintype Submodule

variable (k k' Z : Type*)
  {k₀ R : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k'] [Finite k] [Algebra k₀ k']
  [Finite k'] [Finite k₀] [CommSemiring Z] [Algebra Z ℂ] [CommRing R] [Algebra R ℂ]
  {F G : Hall k} {F' G' : Hall k'} {σ : Gal(k'/k)}
  (n : Type*) [Fintype n] [DecidableEq n]

/-- The action of Gal(k'/k) on GL_n(k') by group automorphisms, applying the field automorphism
to each matrix entry. -/
noncomputable def galActionGL : Gal(k'/k) →* MulAut (GL n k') :=
  MonoidHom.mk' (fun σ ↦ Units.mapEquiv σ.mapMatrix.toMulEquiv) (by tauto)

/-- The semidirect product GL_n(k') ⋊ Gal(k'/k), the Galois group acting on matrix entries. -/
abbrev GalSemidirect : Type _ := GL n k' ⋊[galActionGL k k' n] Gal(k'/k)

variable {k k' n} (Φ : GalSemidirect k k' n → ℂ) (X : Hall k₀)

variable (k₀) in
/-- The fixed field of σ ∈ Gal(k'/k) is k₀: the image of k₀ in k' is exactly the set of elements
fixed by σ. -/
abbrev HasFixedField (σ : Gal(k'/k)) : Prop := Set.range (algebraMap k₀ k') = fixedPoints σ

/-- For each σ ∈ Gal(k'/k) with fixed field k₀ and each s over σ in GL_n(k')⋊Gal(k'/k) whose
power s^{ord σ} is γ ∈ GL_n(k₀), Φ(s) = X(γ). -/
def DescendsTo : Prop :=
  ∀ σ : Gal(k'/k), HasFixedField k₀ σ →
    DescendsOnCoset rightHom σ (fun γ : GL n k₀ ↦ inl (γ.map (algebraMap k₀ k'))) Φ X.evalGL

variable (F F' n)

/-- Some Z-combination Φ of characters of GL_n(k') ⋊ Gal(k'/k) descends, in the sense of
`New.DescendsTo`, both to F over k and to F' over k'. -/
def HasCommonLift : Prop :=
  ∃ Φ ∈ virtualChars Z (GalSemidirect k k' n), DescendsTo Φ F ∧ DescendsTo Φ F'

/-- F lifts to F' over Z: for every m, one Z-combination Φ of characters of GL_m(k')⋊Gal(k'/k)
satisfies `New.DescendsTo` for both F (over k) and F' (over k'). -/
def Lift : Prop := ∀ m : ℕ, HasCommonLift Z F F' (Fin m)

end CharacterLifts

section TauCetiBridge

open SemidirectProduct Hall

variable {k k' k₀ Z n : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k'] [Algebra k₀ k']
  [CommSemiring Z] [Algebra Z ℂ] [Fintype n] [DecidableEq n]

/-- Identification between `New.GalSemidirect` and `TauCeti.HallAlgebra.GalSemidirect`. -/
private def galSemidirectEquiv :
    GalSemidirect k k' n ≃* TauCeti.HallAlgebra.GalSemidirect k k' n where
  toFun s := ⟨s.left, s.right⟩
  invFun s := ⟨s.left, s.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := SemidirectProduct.ext (by
    simp only [SemidirectProduct.mul_left]
    congr 1
    ext i j
    simp [galActionGL]) rfl

/-- `New.DescendsTo` corresponds to `TauCeti.HallAlgebra.DescendsTo` via `galSemidirectEquiv` and
`hallEquiv`. -/
private lemma descendsTo_iff_tauCeti {Φ : GalSemidirect k k' n → ℂ} {X : Hall k₀} :
    DescendsTo Φ X ↔
      TauCeti.HallAlgebra.DescendsTo (Φ ∘ galSemidirectEquiv.symm) (hallEquiv X) := by
  rw [DescendsTo, TauCeti.HallAlgebra.descendsTo_iff_forall]
  refine forall₂_congr fun σ _ ↦ ?_
  rw [galSemidirectEquiv.surjective.forall]
  refine forall₂_congr fun s γ ↦ ?_
  have hpow : (galSemidirectEquiv s) ^ orderOf σ = inl (γ.map (algebraMap k₀ k')) ↔
      s ^ orderOf σ = inl (γ.map (algebraMap k₀ k')) := by
    rw [← map_pow, ← galSemidirectEquiv.injective.eq_iff]
    rfl
  simp only [hpow, Function.comp_apply, MulEquiv.symm_apply_apply,
    TauCeti.HallAlgebra.toClassFunction_apply, hallEquiv_apply, simClassEquiv_symm_ofEnd, evalGL]
  rfl

/-- `New.HasCommonLift` corresponds to `TauCeti.HallAlgebra.HasCommonLift` via `hallEquiv`. -/
private lemma hasCommonLift_iff_tauCeti {F : Hall k} {F' : Hall k'} :
    HasCommonLift Z F F' n ↔
      TauCeti.HallAlgebra.HasCommonLift Z (hallEquiv F) (hallEquiv F') n := by
  rw [HasCommonLift, TauCeti.HallAlgebra.hasCommonLift_iff]
  exact ⟨fun ⟨Φ, hΦ, hF, hF'⟩ ↦ ⟨Φ ∘ galSemidirectEquiv.symm,
      comp_mem_virtualChars hΦ galSemidirectEquiv.symm.toMonoidHom,
      descendsTo_iff_tauCeti.mp hF, descendsTo_iff_tauCeti.mp hF'⟩,
    fun ⟨Φ, hΦ, hF, hF'⟩ ↦ ⟨Φ ∘ galSemidirectEquiv,
      comp_mem_virtualChars hΦ galSemidirectEquiv.toMonoidHom,
      descendsTo_iff_tauCeti.mpr hF, descendsTo_iff_tauCeti.mpr hF'⟩⟩

/-- `New.Lift` corresponds to `TauCeti.HallAlgebra.LiftsTo` via `hallEquiv`. -/
private lemma lift_iff_tauCeti {F : Hall k} {F' : Hall k'} :
    Lift Z F F' ↔ TauCeti.HallAlgebra.LiftsTo Z (hallEquiv F) (hallEquiv F') := by
  rw [Lift, TauCeti.HallAlgebra.liftsTo_iff_forall]
  exact forall_congr' fun _ ↦ hasCommonLift_iff_tauCeti

/-- `hallEquiv` intertwines `New.Hall.rankPart` with `TauCeti.HallAlgebra.rankPart`. -/
private lemma hallEquiv_rankPart (m : ℕ) (F : Hall k) :
    hallEquiv (rankPart m F) = TauCeti.HallAlgebra.rankPart m (hallEquiv F) := by
  funext c
  obtain ⟨c, rfl⟩ := simClassEquiv.surjective c
  simp [TauCeti.HallAlgebra.rankPart_apply]

/-- `hallEquiv` intertwines `New.Hall.mulMoebius` with pointwise multiplication by `moebius`. -/
private lemma hallEquiv_mulMoebius [Finite k] (F : Hall k) :
    hallEquiv F.mulMoebius = fun c ↦ hallEquiv F c * TauCeti.HallAlgebra.moebius c := by
  have hμ : hallEquiv (moebius : Hall k) = TauCeti.HallAlgebra.moebius :=
    TauCeti.HallAlgebra.isUnit_constOne.mul_right_cancel <| by
      rw [TauCeti.HallAlgebra.moebius_mul_constOne, ← hallEquiv_constOne, ← hallEquiv_mul,
        moebius_mul_constOne, hallEquiv_one]
  rw [← hμ]
  rfl

end TauCetiBridge

section CharacterLifts

open Finset Matrix GeneralLinearGroup Hall SemidirectProduct Function Fintype Submodule

variable {k k' Z : Type*} {k₀ R : Type*} [Field k] [Field k'] [Field k₀] [Algebra k k']
  [Algebra k₀ k'] [Finite k₀] [CommSemiring Z] [Algebra Z ℂ] [CommRing R] [Algebra R ℂ]
  {F G : Hall k} {F' G' : Hall k'} {σ : Gal(k'/k)} {n : Type*} [Fintype n] [DecidableEq n]
  {Φ : GalSemidirect k k' n → ℂ} (X : Hall k₀)

/-- Renumbering the rows and columns along `e` commutes with the action of `τ` on the entries. -/
private lemma reindexGL_comp_galActionGL {n' : Type*} [Fintype n'] [DecidableEq n'] (e : n ≃ n')
    (τ : Gal(k'/k)) :
    (reindexGL e).toMonoidHom.comp (galActionGL k k' n τ).toMonoidHom =
      (galActionGL k k' n' (MonoidHom.id Gal(k'/k) τ)).toMonoidHom.comp (reindexGL e).toMonoidHom :=
  rfl

omit [Finite k₀] in
/-- Renumbering the rows and columns along `e` keeps the relation `DescendsTo` with `X`. -/
lemma descendsTo_comp_reindexGL {n' : Type*} [Fintype n'] [DecidableEq n'] (e : n ≃ n')
    {Ψ : GalSemidirect k k' n' → ℂ} {X : Hall k₀} (hΨ : DescendsTo Ψ X) :
    DescendsTo
    (Ψ ∘ SemidirectProduct.map (φ₁ := galActionGL k k' n) (φ₂ := galActionGL k k' n')
      (reindexGL e).toMonoidHom (MonoidHom.id Gal(k'/k)) (by exact reindexGL_comp_galActionGL e))
      X := by
  rw [descendsTo_iff_tauCeti]
  convert (descendsTo_iff_tauCeti.mp hΨ).comp_reindex e using 1
  funext s
  refine congrArg Ψ (SemidirectProduct.ext ?_ (by simp [galSemidirectEquiv]))
  ext i j
  simp [galSemidirectEquiv, reindexGL, Equiv.coe_reindexGL]

/-- If (F, F') is a lift with coefficients in Z, then for every finite index set n some
Z-combination of characters of GL_n(k')⋊Gal(k'/k) descends (`New.DescendsTo`) to F over k and to F'
over k'. -/
lemma Lift.hasCommonLift (h : Lift Z F F') (n : Type*) [Fintype n] [DecidableEq n] :
    HasCommonLift Z F F' n := by
  exact hasCommonLift_iff_tauCeti.mpr ((lift_iff_tauCeti.mp h).hasCommonLift n)

/-- The restriction `F.evalGL` of a function on similarity classes to `GL n k` is a class
function. -/
lemma isClassFunction_evalGL : IsClassFunction (F.evalGL (n := n)) := by
  intro g x
  -- Multiplication by `x` intertwines `g` with `x * g * x⁻¹`.
  have h_sim : simClassOf g.val.toLin' = simClassOf (x * g * x⁻¹).val.toLin' :=
    simClassOf_eq_of_equiv x.toLin.toLinearEquiv fun _ ↦ by simp
  exact congrArg F h_sim.symm

/-! ### First properties and examples of lifts -/

omit [Finite k₀] in
/-- Let σ have fixed field k₀. Then the matrices γ in GL_n(k₀) have (a) a natural choice of
(ord σ)-th roots r(γ) over σ in GL_n(k') ⋊ Gal(k'/k) (`New.IsRootChoice`) such that (b) the matrix
part of r(γ) lies in every k'-subalgebra of matrices that contains the image of γ. -/
lemma exists_isRootChoice_GL [Finite k'] (hσ : HasFixedField k₀ σ) :
    ∃ r : GL n k₀ → GalSemidirect k k' n,
      -- (a) `r` is a natural choice of roots in the coset of `σ`
      IsRootChoice rightHom σ (inl.comp (GeneralLinearGroup.map (algebraMap k₀ k'))) r ∧
      -- (b) the matrix part of `r γ` lies in every subalgebra that contains `γ`
      ∀ (B : Subalgebra k' (Matrix n n k')) (γ : GL n k₀),
        (γ.map (algebraMap k₀ k')).val ∈ B → (r γ).left.val ∈ B := by
  have : Finite k₀ := Finite.of_injective _ (algebraMap k₀ k').injective
  let j : GL n k₀ →* GL n k' := map (algebraMap k₀ k')
  -- A matrix over `k'` is fixed by `σ` exactly when its entries lie in `k₀`.
  have h_fixed (u : GL n k') : u ∈ j.range ↔ galActionGL k k' n σ u = u := by
    refine ⟨?_, exists_gl_map_eq_of_fixed (σ := σ.toRingHom) (RingHom.injective _) hσ.ge⟩
    rintro ⟨g, rfl⟩
    ext
    exact hσ.le ⟨_, rfl⟩
  -- `σ` acts on `GL n k'` through the ring map that applies `σ` to each entry.
  have h_act (u : GL n k') :
      (galActionGL k k' n σ u : Matrix n n k') = RingHom.mapMatrix (σ : k' →+* k') u := rfl
  have h_semiconj :
      Semiconj (algebraMap k' (Matrix n n k')) σ (RingHom.mapMatrix (σ : k' →+* k')) := by
    simp [algebraMap, Semiconj]
  exact exists_isRootChoice _ h_act h_semiconj
    (by simp [Injective, GeneralLinearGroup.ext_iff]) h_fixed

/-- Φ descends to a class function F' over k' itself exactly when F' is the restriction of Φ to
GL_n(k'). -/
@[simp]
lemma DescendsTo.iff_comp_inl_eq_evalGL :
    DescendsTo Φ F' ↔ (fun g : GL n k' ↦ Φ (inl g)) = F'.evalGL := by
  rw [descendsTo_iff_tauCeti, TauCeti.HallAlgebra.descendsTo_self_iff]
  simp only [funext_iff, Function.comp_apply, TauCeti.HallAlgebra.toClassFunction_apply,
    hallEquiv_apply, simClassEquiv_symm_ofEnd, evalGL]
  rfl

/-- If in every rank some Z-combination of characters descends to F, then F lifts to some class
function G over k'. -/
lemma Lift.exists_lift_of_descendsTo
    (h : ∀ m : ℕ, ∃ Φ ∈ virtualChars Z (GalSemidirect k k' (Fin m)), DescendsTo Φ F) :
    ∃ G : Hall k', Lift Z F G := by
  obtain ⟨G, hG⟩ := TauCeti.HallAlgebra.LiftsTo.exists_of_descendsTo (Z := Z) (k := k) (k' := k')
    (F := hallEquiv F) fun m ↦ let ⟨Φ, hΦ, hF⟩ := h m
      ⟨Φ ∘ galSemidirectEquiv.symm, comp_mem_virtualChars hΦ galSemidirectEquiv.symm.toMonoidHom,
        descendsTo_iff_tauCeti.mp hF⟩
  exact ⟨hallEquiv.symm G, lift_iff_tauCeti.mpr (by rw [hallEquiv.apply_symm_apply]; exact hG)⟩

/-- Suppose Gal(k'/k) is trivial, F' on GL_n(k') is a Z-combination of characters, and F' agrees
with F on GL_n(k). Then some Z-combination of characters of GL_n(k') ⋊ Gal(k'/k) descends
(`New.DescendsTo`) to both F and F'. -/
lemma hasCommonLift_of_gal_trivial (h_triv : ∀ σ : Gal(k'/k), σ = 1)
    (h : F'.evalGL ∈ virtualChars Z (GL n k'))
    (h_ev : ∀ g : GL n k, F'.evalGL (g.map (algebraMap k k')) = F.evalGL g) :
    HasCommonLift Z F F' n := by
  -- With trivial Galois group, `left` is a homomorphism; pull `F'.evalGL` back along it.
  have h_left_mul (a b : GalSemidirect k k' n) : (a * b).left = a.left * b.left := by
    rw [mul_left, h_triv a.right, map_one, MulAut.one_apply]
  let π : GalSemidirect k k' n →* GL n k' := .mk' left h_left_mul
  -- The only `σ` is `1`, of order one, so `s ^ orderOf σ = inl γ` says that `s` is `inl` of the
  -- image of `γ`, and `π s` is that image; `h_ev` gives the value over `k`.
  have h_desc_k : DescendsTo (F'.evalGL ∘ π) F := by simp_all [π, DescendsTo, DescendsOnCoset]
  have h_desc_k' : DescendsTo (F'.evalGL ∘ π) F' := by simp_all [π, DescendsTo, DescendsOnCoset]
  exact ⟨F'.evalGL ∘ π, comp_mem_virtualChars h π, h_desc_k, h_desc_k'⟩

/-- The zero class function lifts to itself through the zero virtual character. -/
lemma Lift.zero : Lift (k := k) (k' := k') Z 0 0 := by
  exact lift_iff_tauCeti.mpr TauCeti.HallAlgebra.LiftsTo.zero

/-- If one Z-combination Φ of characters of GL_m(k')⋊Gal(k'/k) descends (`New.DescendsTo`) to F over
k and to F' over k', then the dimension m parts of F and F' form a lift over Z in all ranks. -/
lemma Lift.rankPart_of_hasCommonLift {m : ℕ} (h : HasCommonLift Z F F' (Fin m)) :
    Lift Z (rankPart m F) (rankPart m F') := by
  rw [lift_iff_tauCeti, hallEquiv_rankPart, hallEquiv_rankPart]
  exact TauCeti.HallAlgebra.LiftsTo.rankPart_of_hasCommonLift (hasCommonLift_iff_tauCeti.mp h)

/-- The constant function 1 lifts to itself, through the trivial character. -/
lemma Lift.lift_constOne : Lift Z (constOne : Hall k) (constOne : Hall k') := by
  rw [lift_iff_tauCeti, hallEquiv_constOne, hallEquiv_constOne]
  exact TauCeti.HallAlgebra.LiftsTo.constOne

/-- The unit of the product, the dimension 0 part of the constant function, lifts to itself. -/
@[simp]
lemma Lift.one : Lift (k := k) (k' := k') Z 1 1 := rankPart_of_hasCommonLift (lift_constOne 0)

variable [Finite k']

/-- If `F` lifts to `G` with coefficients in `Z` (`New.Lift`, here with both functions over
`k`, so along the trivial extension `k/k`), then the restriction of `F` to `GL_n(k)` is a
`Z`-combination of characters of `GL_n(k)`. -/
lemma Lift.evalGL_mem_virtualChars (h : Lift Z F G) : F.evalGL ∈ virtualChars Z (GL n k) := by
  obtain ⟨Φ, hΦ, hF, -⟩ := h.hasCommonLift n
  -- The restriction of `Φ` to `GL n k` is `F.evalGL`.
  rw [← DescendsTo.iff_comp_inl_eq_evalGL.mp hF]
  exact comp_mem_virtualChars hΦ inl

variable [Finite k]

/-- If F lifts to F' and G lifts to G' with coefficients in a commutative ring R (`New.Lift`), then
F - G lifts to F' - G'. -/
lemma Lift.sub (h : Lift R F F') (h' : Lift R G G') : Lift R (F - G) (F' - G') := by
  exact lift_iff_tauCeti.mpr ((lift_iff_tauCeti.mp h).sub (lift_iff_tauCeti.mp h'))

omit [Finite k] in
/-- Let `b` split the indices `n` into ordered blocks. Let `P` be the subgroup of
`GL_n(k') ⋊ Gal(k'/k)` whose matrix part is block upper triangular for `b`, and let `β i` send an
element of `P` to its `i`-th diagonal block together with its Galois part. If each `Ψ i` is a
`Z`-combination of characters of its block's group that descends to `Y i` (its value at `s` over `σ`
with fixed field `k₀` is `Y i` at `s ^ orderOf σ`), then the function induced along `P`
(`induceClassFn`; it conjugates only by matrices, since `rightHom` is the Galois part) from the
product of the `Ψ i ∘ β i` descends to the induction product of the `Y i`, each `Y i` taken in the
dimension of its block. -/
lemma DescendsTo.induceClassFn_parabolic {ι : Type*} [Fintype ι] [LinearOrder ι] {b : n → ι}
    {P : Subgroup (GalSemidirect k k' n)}
    (hP : ∀ s : GalSemidirect k k' n, s ∈ P ↔ s.left ∈ parabolic b)
    (β : ∀ i : ι, P →* GalSemidirect k k' {j // b j = i})
    (hβ : ∀ (i : ι) (s : P),
      β i s = ⟨blockHom b i ⟨(s : GalSemidirect k k' n).left, (hP s).mp s.property⟩,
        (s : GalSemidirect k k' n).right⟩)
    {Ψ : ∀ i : ι, GalSemidirect k k' {j // b j = i} → ℂ}
    (hΨ : ∀ i : ι, Ψ i ∈ virtualChars Z (GalSemidirect k k' {j // b j = i})) {Y : ι → Hall k₀}
    (hY : ∀ i : ι, DescendsTo (Ψ i) (Y i)) :
    DescendsTo (induceClassFn rightHom P.subtype (∏ i : ι, Ψ i ∘ β i))
      (∏ i : ι, (Y i).rankPart (Nat.card {j // b j = i})) := by
  intro σ hσ
  simp only [Nat.card_eq_fintype_card]
  obtain ⟨r, hr, hr_sub⟩ := exists_isRootChoice_GL (n := n) hσ
  -- Block triangular matrices form a subalgebra, so the roots of elements of the parabolic
  -- subgroup lie in `P`, and `r` restricts to a choice of roots for the two subgroups.
  have hr_mem : ∀ γ ∈ parabolic b, r γ ∈ P := fun γ hγ ↦ (hP _).mpr
    (hr_sub (blockTriangularSubalgebra k' k' b) γ (mem_blockTriangularSubalgebra.mpr (.map _ hγ)))
  -- The preimage of `P` in `GL n k₀` is the parabolic subgroup.
  have h_comap :
      Subgroup.comap (MonoidHom.comp inl (GeneralLinearGroup.map (algebraMap k₀ k'))) P =
        parabolic b := by
    simp [Subgroup.ext_iff, hP, parabolic, BlockTriangular]
  have h_class : IsClassFunction (∏ i : ι, Ψ i ∘ β i) :=
    isClassFunction_of_mem_virtualChars (prod_mem fun i _ ↦ comp_mem_virtualChars (hΨ i) _)
  -- Descent commutes with induction (`DescendsOnCoset.induce`), and the product of the `Y i` is
  -- induced from the parabolic subgroup (`classInner_evalGL_prod`). This reduces the claim to `P`,
  -- where it holds block by block.
  refine DescendsOnCoset.induce hr h_class (fun γ : parabolic (R := k₀) b ↦ (γ : GL n k₀))
    (fun _ ↦ rfl) (hr.restrict_subgroup P h_comap hr_mem) (fun s γ hs hpow ↦ ?_)
      isClassFunction_evalGL
    (classInner_evalGL_prod b Y fun j ↦ mem_univ (b j))
  simp only [Finset.prod_apply]
  refine prod_congr rfl fun i _ ↦ ?_
  have h_pow : β i s ^ orderOf σ = inl ((blockHom b i γ).map (algebraMap k₀ k')) := by
    rw [← map_pow, hpow, hβ]
    -- the diagonal block of the image of `γ` is the image of the diagonal block of `γ`
    rfl
  exact hY i σ hσ (β i s) (blockHom b i γ) (by simpa [hβ] using hs) h_pow

/-- The value of the product `F * G` at `γ` in `GL_m(k)`, sorted by the dimension `a` of the stable
subspace: it is the sum over `a ≤ m` of the value at `γ` of the product of the part of `F` of
dimension `#{j < a} = a` and the part of `G` of dimension `#{j ≥ a} = m - a`. -/
lemma sum_evalGL_prod_rankPart {m : ℕ} (γ : GL (Fin m) k) :
    ∑ a ∈ Iic m,
        (∏ i : Bool, rankPart (Nat.card {j : Fin m // decide (j.val < a) = i}) (cond i F G)).evalGL
          γ =
      (F * G).evalGL γ := by
  -- Expand both products over the stable subspaces `W` and exchange the sums: only `a = dim W`
  -- contributes, and then the quotient has dimension `m - a`.
  -- (`mul_ite` and `not_lt` are erased: without that this simp runs out of steps)
  simp +contextual [mul_simClassOf, -not_lt, -mul_ite, -Nat.not_lt, sum_comm,
    card_fin_lt_of_le ∘ mem_Iic.mp, finrank_quotient, (finrank_le _).trans, evalGL,
    finsum_eq_sum_of_fintype]

omit [Finite k] in
/-- `F` lifts to `F'` over `Z` (`New.Lift`) when, for every `m`, one `Z`-combination of characters
of `GL_m(k') ⋊ Gal(k'/k)` descends (`New.DescendsTo`) both to `F` over `k` and to `F'` over `k'`.
Lifting is multiplicative: if `F` lifts to `F'` and `G` lifts to `G'` over `Z`, then the
parabolic-induction product `F * G` lifts to `F' * G'`. -/
lemma Lift.mul (h : Lift Z F F') (h' : Lift Z G G') : Lift Z (F * G) (F' * G') := by
  rw [lift_iff_tauCeti, hallEquiv_mul, hallEquiv_mul]
  exact (lift_iff_tauCeti.mp h).mul (lift_iff_tauCeti.mp h')

/-! ### The inverse of the constant function, and characters of degree one -/

/-- If F lifts to F' with coefficients in a commutative ring R, then F·μ lifts to F'·μ. Here μ is
the inverse of the constant function 1 for the parabolic-induction product. -/
lemma Lift.mulMoebius (h : Lift R F F') : Lift R F.mulMoebius F'.mulMoebius := by
  rw [lift_iff_tauCeti, hallEquiv_mulMoebius, hallEquiv_mulMoebius]
  exact (lift_iff_tauCeti.mp h).pointwiseMul_moebius

/-- If F lifts to F', then (−1)^m times the dimension m part of `F.mulMoebius * constOne` lifts to
the same expression for F'. Here `F.mulMoebius` is the pointwise product F·μ, with μ the inverse of
`constOne`. -/
lemma Lift.rankPart_mulMoebius_mul_constOne {m : ℕ} (h : Lift R F F') :
    Lift R ((-1 : ℂ) ^ m • rankPart m (F.mulMoebius * constOne))
      ((-1 : ℂ) ^ m • rankPart m (F'.mulMoebius * constOne)) := by
  have h_part : Lift R (rankPart m (F.mulMoebius * constOne))
      (rankPart m (F'.mulMoebius * constOne)) :=
    rankPart_of_hasCommonLift (h.mulMoebius.mul lift_constOne m)
  obtain h_even | h_odd := m.even_or_odd
  · simpa [h_even] using h_part
  · simpa [h_odd] using Lift.zero.sub h_part

omit [Finite k] in
/-- Let S be a finite monoid, α an action of Gal(k'/k) on its unit group Sˣ, and ν : S → ℂ a monoid
homomorphism. Then there is a function ϑ on Sˣ ⋊ Gal(k'/k) such that (a) ϑ is a character, (b)
ϑ(s) = ∏_τ ν(α(τ) s₁), with s₁ the component of s in Sˣ, and (c) for σ with fixed field k,
ϑ(s) = ν(γ) whenever s lies over σ and s^{ord σ} = γ.

Reference: [Gluck and Isaacs, *Tensor induction of generalized characters and permutation
characters* (Definition 2.1, p. 515)][gluck-isaacs1983]. This is a special case of [Gluck and
Isaacs, *Tensor induction of generalized characters and permutation characters*
(Theorem A (a), p. 514)][gluck-isaacs1983]. -/
lemma exists_norm_char_semidirect {S : Type*} [Monoid S] (α : Gal(k'/k) →* MulAut Sˣ)
    (ν : S →* ℂ) :
    ∃ ϑ : Sˣ ⋊[α] Gal(k'/k) → ℂ,
      -- (a) `ϑ` is a character
      IsChar ϑ ∧
      -- (b) its value is the product of `ν` over the Galois conjugates
      (∀ s : Sˣ ⋊[α] Gal(k'/k), ϑ s = ∏ τ : Gal(k'/k), ν (α τ s.left)) ∧
      -- (c) on the cosets of the `σ` with fixed field `k` it is `ν` of the norm
      ∀ σ : Gal(k'/k), HasFixedField k σ →
        DescendsOnCoset rightHom σ inl ϑ fun u : Sˣ ↦ ν u.val := by
  classical
  have : Module.Finite k k' := Module.Finite.of_finite
  refine ⟨MonoidHom.normHom α (ν.comp (Units.coeHom S)), isChar_monoidHom _,
    fun _ ↦ MonoidHom.normHom_apply .., fun σ hσ s γ hs hγ ↦ ?_⟩
  rw [MonoidHom.normHom_eq_map_left_pow_orderOf _
    (TauCeti.zpowers_eq_top_of_range_eq_fixedPoints hσ) hs, hγ, left_inl]
  rfl

end CharacterLifts

/-!
## Green's theorem with Galois action for Brauer functions

Let `k'/k` be an extension of finite fields and `θ` a multiplicative character of an algebraically
closed field `K` over `k'`.
-/

section GreenLift

open Module Hall ComplexConjugate SemidirectProduct Algebra TensorProduct LinearMap

attribute [local instance low] Fintype.ofFinite

variable (k k' : Type*) {K L : Type*}
  {m : ℕ} [Field k] [Field k'] [Algebra k k'] [Finite k'] [Field K]
  [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]
  (θ : MulChar K ℂ) [Field L] [Finite L] [Algebra k L]

/-- For a basis `b` of a finite `k`-algebra `A` and an element `t` of `A`, the matrix of left
multiplication by `t` in the basis `b` and left multiplication by `t` on `A` have the same
similarity class. -/
lemma simClassOf_leftMulMatrix {A ι : Type*} [Ring A] [Algebra k A] [Finite A] [Fintype ι]
    [DecidableEq ι] (b : Basis ι k A) (t : A) :
    simClassOf (leftMulMatrix b t).toLin' = simClassOf (mulLeft k t) := by
  -- The coordinates in `b` turn multiplication by `t` into its matrix.
  have h_coords (x : A) :
      b.equivFun (mulLeft k t x) = Matrix.toLin' (leftMulMatrix b t) (b.equivFun x) := by
    simp [leftMulMatrix_mulVec_repr]
  exact (simClassOf_eq_of_equiv b.equivFun h_coords).symm

variable [Finite k]

/-- Let `k ⊆ k'` be finite fields, `K` a field over `k'` with a multiplicative character `θ`, `L` an
extension of `k` of degree `m`, and `φ : k' ⊗[k] L → K` a `k'`-algebra map. (a) There is a character
`Φ` of `GL_m(k') ⋊ Gal(k'/k)` that (b) descends over `k` to `C_θ·μ`, and (c) descends over `k'` to
every `X : Hall k'` whose rank-`m` inner product with every `Y` is the mean over `t ∈ (k' ⊗[k] L)ˣ`
of `conj θ(φ(∏_τ τ t))` times `Y` at the class of multiplication by `t`. Here
`C_θ = greenCuspidal k θ = (β_θ·μ) ∗ 1`, `μ` is the inverse of the constant function 1 for parabolic
induction, `τ ∈ Gal(k'/k)` acts on the factor `k'`, and `DescendsTo Φ X` means `Φ(s) = X(s^{ord σ})`
whenever `s` lies over a `σ` whose fixed field is the field of `X`. -/
lemma exists_torus_induced_descendsTo (hrank : finrank k L = m) (φ : k' ⊗[k] L →ₐ[k'] K) :
    ∃ Φ : GalSemidirect k k' (Fin m) → ℂ,
      -- (a)
      IsChar Φ ∧
      -- (b)
      DescendsTo Φ (greenCuspidal k θ).mulMoebius ∧
      -- (c)
      ∀ X : Hall k',
        (∀ Y : Hall k',
          rankInner m X Y =
            finMean fun t : (k' ⊗[k] L)ˣ ↦
              conj (θ (φ (∏ τ : Gal(k'/k),
                  Algebra.TensorProduct.map τ.toAlgHom (AlgHom.id k L) t.val))) *
                Y (simClassOf (mulLeft k' t.val))) →
        DescendsTo Φ X := by
  classical
  have : Finite (k' ⊗[k] L) := Module.finite_of_finite k'
  let : Fintype (k' ⊗[k] L)ˣ := Fintype.ofFinite _
  obtain ⟨_, ⟨V, rfl⟩, hΦ_k, hΦ_k'⟩ :=
    TauCeti.HallAlgebra.exists_torus_induced_descendsTo (ι := Fin m)
      (by rw [hrank, Fintype.card_fin]) θ φ
  refine ⟨V.character ∘ galSemidirectEquiv,
    IsChar.comp ⟨V, rfl⟩ galSemidirectEquiv.toMonoidHom,
    descendsTo_iff_tauCeti.mpr ?_,
    fun X hX ↦ descendsTo_iff_tauCeti.mpr (hΦ_k' (hallEquiv X) fun Y ↦ ?_)⟩
  · rw [hallEquiv_mulMoebius, hallEquiv_greenCuspidal]
    exact hΦ_k
  · rw [Fintype.card_fin, ← hallEquiv.apply_symm_apply Y, ← rankInner_eq_tauCeti, hX,
      finMean_eq, ← Fintype.expect_eq_sum_div_card]
    refine Fintype.expect_equiv (.refl _) _ _ fun t ↦ ?_
    rw [Equiv.refl_apply, hallEquiv_symm_apply, simClassEquiv_simClassOf,
      hallEquiv.apply_symm_apply]
    congr 2

omit [Finite k] in
/-- For a multiplicative character `θ` of `K`, let `β_θ = New.Hall.brauerLift k θ` send a matrix
over `k` to the sum of `θ` over the roots of its characteristic polynomial, with multiplicity. Then
some class function `B : Hall k'` lifts `β_θ` over `ℤ` (`New.Lift`). That is, for each `m` one
ℤ-combination of characters of `GL_m(k') ⋊ Gal(k'/k)` descends to both. -/
lemma exists_lift_brauerLift [IsAlgClosed K] : ∃ B : Hall k', Lift ℤ (brauerLift k θ) B := by
  have : Finite k := Finite.of_injective _ (algebraMap k k').injective
  obtain ⟨B, hB⟩ := TauCeti.HallAlgebra.exists_liftsTo_eigenvalueSum (R := ℤ) (k := k) (k' := k') θ
  refine ⟨hallEquiv.symm B, lift_iff_tauCeti.mpr ?_⟩
  rw [hallEquiv.apply_symm_apply,
    show hallEquiv (brauerLift k θ) = TauCeti.HallAlgebra.eigenvalueSum K θ from
      TauCeti.HallAlgebra.ext_ofEnd fun _ _ ↦ by simp]
  exact hB

end GreenLift

end New
