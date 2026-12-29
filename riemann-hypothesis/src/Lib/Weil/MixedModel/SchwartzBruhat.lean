module

import Mathlib.Topology.LocallyConstant.Algebra
public import Lib.Weil.Construction.FiniteMultiplier
import TauCeti.Algebra.Group.AddChar.Quotient
import TauCeti.Topology.Algebra.AddChar

/-!
# Schwartz–Bruhat functions on a set of places and the Schrödinger model there

Functions on finite adelic vectors that only see the components at a set `S` of finite places, and
the action of the Heisenberg group on them when `S` is disjoint from its conjugate.

* `New.IsSchwartzBruhat S Ψ`: `Ψ` is Schwartz–Bruhat above `S`. Examples are the indicator
  `New.boxIndicator` of the vectors integral on `S` and the coset functions `New.cosetIndicator`.
* `New.IsSchwartzBruhat.mem_of_cosets`: a Schwartz–Bruhat function belongs to a subspace if it
  contains indicators of all sufficiently small cosets around the support.
* `New.schrodingerAct`: the Schrödinger model, with the Heisenberg law
  `New.schrodingerAct_schrodingerAct`. `New.semichar_smul_schrodingerAct` gives its form in the
  normalisation that represents the lattice, and its vacuum is the box function
  (`New.schrodingerAct_boxIndicator`).
* `New.Space.mem_range_schrodingerCombination`: every Schwartz–Bruhat function above `S` is a finite
  combination of Heisenberg translates of the box function.

Notions from other files:
* `New.idem S`: the finite adele with component 1 at the places of `S` and 0 elsewhere, so that
  `idem S • x` is the part of `x` at `S`.
* `New.stdLattice.selfDualAddChar`: a character of the finite adeles for which `Ô^n` is its own dual
  under the pairing `selfDualAddChar E (y* x)`.
* `Set.conjClosure`: the set `S ∪ S̄` of the places in `S` and their complex conjugates;
  `Set.IsConjDisjoint S` says that `S` and `S̄` are disjoint.
* `New.stdLattice.half` is `1 / 2`, `New.stdLattice.traceOneAdele` an integer `c₀` with
  `c₀ + c̄₀ = 1`, and `New.stdLattice.semichar x` is `selfDualAddChar E (c₀ / 2 * x* x)`.

## Relation to the literature

Known; see `Lib.Weil.MixedModel.ZeroTerm` for sources.
-/

@[expose] public section

noncomputable section

namespace New

open Finset in
open scoped Classical in
/-- Let `U 0 ≥ U 1 ≥ …` be subgroups, so that two cosets `x + U i` are nested or disjoint. A
function that is constant on finitely many such cosets `x + U (i x)`, `x ∈ F`, and vanishes off
their union lies in every subspace `P` that contains their indicators. -/
lemma mem_of_nested_cosets {X : Type*} [AddCommGroup X] {U : ℕ → AddSubgroup X} (hU : Antitone U)
    (i : X → ℕ) (P : Submodule ℂ (X → ℂ)) (F : Finset X)
    (h_mem : ∀ x ∈ F, (fun y : X ↦ if y - x ∈ U (i x) then (1 : ℂ) else 0) ∈ P) {Ψ : X → ℂ}
    (h_const : ∀ x ∈ F, ∀ y : X, y - x ∈ U (i x) → Ψ y = Ψ x)
    (h_supp : ∀ y : X, Ψ y ≠ 0 → ∃ x ∈ F, y - x ∈ U (i x)) : Ψ ∈ P := by
  -- Remove a largest coset `a + U (i a)`; each of the others lies in it or is disjoint from it.
  induction F using Finset.induction_on_min_value i generalizing Ψ with
  | empty =>
    obtain rfl : Ψ = 0 := funext fun y ↦ by simpa using h_supp y
    exact P.zero_mem
  | insert a F _ h_min ih =>
    let C (y : X) : ℂ := if y - a ∈ U (i a) then 1 else 0
    have h_rest : Ψ - Ψ a • C ∈ P := by
      refine ih (fun x hx ↦ h_mem x (mem_insert_of_mem hx)) (fun x hx y hy ↦ ?_) fun y hy ↦ ?_
      · have h_diff : y - x ∈ U (i a) := hU (h_min x hx) hy
        have h_iff : y - a ∈ U (i a) ↔ x - a ∈ U (i a) := by
          rw [← sub_add_sub_cancel y x a, add_mem_cancel_left h_diff]
        have hC_eq : C y = C x := if_congr h_iff rfl rfl
        simp [hC_eq, h_const x (mem_insert_of_mem hx) y hy]
      · have h_out : y - a ∉ U (i a) := fun h_in ↦ by
          simp [C, h_in, h_const a (mem_insert_self a F) y h_in] at hy
        have h_ne : Ψ y ≠ 0 := by simpa [C, h_out] using hy
        obtain ⟨x, hx, hxy⟩ : ∃ x ∈ insert a F, y - x ∈ U (i x) := h_supp y h_ne
        have hxa : x ≠ a := fun h_eq ↦ h_out (by rwa [h_eq] at hxy)
        exact ⟨x, mem_of_mem_insert_of_ne hx hxa, hxy⟩
    rw [← sub_add_cancel Ψ (Ψ a • C)]
    exact P.add_mem h_rest (P.smul_mem (Ψ a) (h_mem a (mem_insert_self a F)))

open NumberField Filter MeasureTheory Matrix ComplexConjugate AddSubgroup QuotientAddGroup
  OpenAddSubgroup Quotient stdLattice Submodule AddChar Set Prod

section

variable {E : Type*} [Field E] [NumberField E] (n : Type*) [Fintype n] [DecidableEq n]
  (S : Set (FinPlace E))

/-! ### The box, coset functions and the partial determinant -/

/-- The additive group of finite adelic n-vectors that are integral at every place of S. -/
def integralBox : AddSubgroup (n → 𝔸f E) :=
  (stdLattice E n).comap (idem S • AddMonoidHom.id (n → 𝔸f E))

section ScaledBoxes

variable {K ι : Type*} [Field K] [NumberField K] {T : Set (FinPlace K)}

variable (ι T) in
/-- The vectors whose quotient by the finite idele `t` is integral at all places of `T`. -/
def scaledIntegralBox (t : (𝔸f K)ˣ) : AddSubgroup (ι → 𝔸f K) :=
  (integralBox ι T).comap (smulAddHom (𝔸f K) (ι → 𝔸f K) t⁻¹.val)

/-- Membership in a scaled box amounts to projecting to `T` and taking a multiple of a
vector in the standard lattice. -/
lemma mem_scaledIntegralBox_iff_exists {t : (𝔸f K)ˣ} {x : ι → 𝔸f K} :
    x ∈ scaledIntegralBox ι T t ↔ ∃ y ∈ stdLattice K ι, idem T • x = t.val • y := by
  change idem T • t⁻¹.val • x ∈ stdLattice K ι ↔ _
  rw [smul_comm (idem T) t⁻¹.val]
  refine ⟨fun h ↦ ⟨t⁻¹.val • idem T • x, h, by simp [smul_smul]⟩, ?_⟩
  rintro ⟨y, hy, heq⟩
  rwa [heq, smul_smul, t.inv_mul, one_smul]

/-- If `a ∣ b`, the box scaled by `b` is contained in the one scaled by `a`. -/
lemma scaledIntegralBox_le_of_dvd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ∣ b) :
    scaledIntegralBox ι T (isUnit_natCast_finAdele (E := K) hb).unit ≤
      scaledIntegralBox ι T (isUnit_natCast_finAdele (E := K) ha).unit := by
  intro x hx
  obtain ⟨c, rfl⟩ := h
  obtain ⟨y, hy, heq⟩ := mem_scaledIntegralBox_iff_exists.1 hx
  refine mem_scaledIntegralBox_iff_exists.2 ⟨c • y, nsmul_mem hy c, heq.trans ?_⟩
  change ((a * c : ℕ) : 𝔸f K) • y = (a : 𝔸f K) • c • y
  rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul _ c]

end ScaledBoxes

open scoped Classical in
/-- The complex-valued indicator function of the finite adelic n-vectors that are integral at
every place of S. -/
def boxIndicator (x : n → 𝔸f E) : ℂ := if x ∈ integralBox n S then (1 : ℂ) else 0

variable {n}

/-- Ψ is Schwartz–Bruhat above S: it depends only on the components at S, is locally constant,
and the S-parts of its support lie in a compact set. -/
@[local grind]
class IsSchwartzBruhat (Ψ : (n → 𝔸f E) → ℂ) where
  /-- `Ψ x` depends only on the components of `x` at the places of `S`. -/
  idem_smul (x : n → 𝔸f E) : Ψ (idem S • x) = Ψ x
  /-- `Ψ` is locally constant. -/
  locally_constant : IsLocallyConstant Ψ
  /-- On the support of `Ψ`, the part of `x` at the places of `S` stays in a compact set. -/
  compact_support : ∃ C : Set (n → 𝔸f E), IsCompact C ∧ ∀ x : n → 𝔸f E, Ψ x ≠ 0 → idem S • x ∈ C

/-- The homomorphism sending g in GL_n of the finite adeles to the idele equal to det g at the
places of S and 1 elsewhere. -/
@[simps! apply_val_fst]
def detOn : GL n (𝔸f E) →* (𝔸 E)ˣ :=
  finIdeleIncl.comp (GeneralLinearGroup.det.comp (cutGL (idem_mul_self S)))

/-- The indicator function of the finite adelic vectors x such that t⁻¹(x − z) is integral at
every place of S. -/
abbrev cosetIndicator (t : (𝔸f E)ˣ) (z x : n → 𝔸f E) : ℂ := boxIndicator n S (t⁻¹.val • (x - z))

end

section

variable {E : Type*} [Field E] [NumberField E] {n : Type*} {S : Set (FinPlace E)}

open scoped Classical in
/-- The indicator function of the integral box evaluates to 1 on `integralBox` and 0 outside. -/
@[simp]
lemma boxIndicator_apply (x : n → 𝔸f E) :
    boxIndicator n S x = (if x ∈ integralBox n S then 1 else 0) :=
  rfl

/-- Membership in the integral box is equivalent to component integrality after scaling. -/
lemma mem_integralBox {x : n → 𝔸f E} : x ∈ integralBox n S ↔ ∀ i : n, idem S * x i ∈ Ô E := .rfl

variable [Fintype n]

/-- The integral box `integralBox n S` is an open subset in the adelic topology. -/
lemma isOpen_integralBox : (integralBox n S).IsOpen := isOpen_stdLattice.preimage (by continuity)

variable [IsCMField E] [DecidableEq n] (g : Gf E n)

open scoped Classical in
/-- The component of the idele `detOn S g` (`g` a finite adelic unitary point) at a finite place
`w`: `det g_w` if `w ∈ S`, and `1` otherwise. -/
@[simp]
lemma detOn_apply (w : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :
    (detOn S g.val).val.2 w = (if w ∈ S then (g.atPlace w).val.det else 1) := by
  -- The simp writes the component as the determinant of the cut matrix at `w` (`↓` so that
  -- `RingHom.map_det` applies before the matrix is expanded); at `w ∈ S` it is `g_w`, else `1`.
  simp [detOn, ← evalAt_apply, map_add, Matrix.map_smul', cutGL, ↓ RingHom.map_det]
  by_cases hw : w ∈ S
  · simp [hw, evalAt_apply, Gf.atPlace]
  · simp [hw, evalAt_apply]

/-- For a finite adelic unitary point g (`g : Gf E n`) and a finite set T of finite places, the
idele det g_T is the product over w ∈ T of the ideles with component det g_w at w and 1
elsewhere. -/
lemma detOn_eq_prod (T : Finset (FinPlace E)) :
    detOn T g.val = ∏ w ∈ T, locFullIdele w (g.atPlace w).det := by
  classical
  ext v
  · -- At infinity both sides are `1`.
    simp [locFullIdele, fst_prod]
  · -- At the finite place `v` only the factor `w = v` differs from `1`.
    -- The first call evaluates both sides at `v`; the second evaluates the product over `T`.
    simp [locFullIdele, snd_prod, ← evalAt_apply]
    simp_all [T.prod_eq_ite v, eq_comm]

/-- At a single finite place, the cut determinant is the idele supported there. -/
lemma detOn_singleton (w : FinPlace E) :
    detOn ({w} : Set (FinPlace E)) g.val = locFullIdele w (g.atPlace w).det := by
  simpa using detOn_eq_prod g ({w} : Finset (FinPlace E))

end

section

variable {E ι : Type*} [Field E] [NumberField E]

/-- The preimage of the integral box at `S` under coordinatewise multiplication by `d`. -/
def weightedIntegralBox (S : FinPlace E → Prop) (d : ι → 𝔸f E) : AddSubgroup (ι → 𝔸f E) :=
  ((integralBox ι {w | S w}).comap (AddMonoidHom.mulLeft d)).copy
    {x | ∀ i w, S w → Valued.v (evalAt w (d i * x i)) ≤ 1} (by
      ext x
      simp [mem_integralBox, idem_mul_mem_Ô, AddMonoidHom.mulLeft, evalAt_apply])

@[simp] lemma mem_weightedIntegralBox {S : FinPlace E → Prop} {d x : ι → 𝔸f E} :
    x ∈ weightedIntegralBox S d ↔ ∀ i w, S w → Valued.v ((d i * x i) w) ≤ 1 := Iff.rfl

end

attribute [local grind] IsSchwartzBruhat

section

variable {E : Type*} [Field E] [NumberField E] {n : Type*} {S : Set (FinPlace E)}
  {Ψ : (n → 𝔸f E) → ℂ} [hΨ : IsSchwartzBruhat S Ψ]

/-! ### Schwartz–Bruhat functions -/

/-- A vector integral off `S` and integral on `S` is integral everywhere. -/
lemma integralBox_compl_inter :
    SetLike.coe (integralBox n Sᶜ) ∩ integralBox n S = stdLattice E n := by
  grind [mem_integralBox, mem_stdLattice, mem_Ô, SetLike.mem_coe, idem_mul_mem_Ô]

local notation "facIdele" K:arg i:arg =>
  IsUnit.unit (isUnit_natCast_finAdele (E := K) (Nat.factorial_ne_zero i))

/-- Suppose the projection to `T` of the support of `Φ` lies in a compact set, and `Φ` is
constant on sufficiently small factorial classes about each point. If a subspace contains
indicators of arbitrarily small classes centred on each point of the support, it contains `Φ`. -/
lemma mem_of_factorial_cosets_on_support {K ι : Type*} [Field K] [NumberField K]
    [Fintype ι] {T : Set (FinPlace K)} {Φ : (ι → 𝔸f K) → ℂ} (P : Submodule ℂ ((ι → 𝔸f K) → ℂ))
    (h_compact : ∃ C : Set (ι → 𝔸f K), IsCompact C ∧ ∀ y, Φ y ≠ 0 → idem T • y ∈ C)
    (h_const : ∀ x, ∀ᶠ i : ℕ in atTop,
      ∀ y, y - x ∈ scaledIntegralBox ι T (facIdele K i) → Φ y = Φ x)
    (h_small : ∀ x, Φ x ≠ 0 → ∃ᶠ i : ℕ in atTop, cosetIndicator T (facIdele K i) x ∈ P) :
    Φ ∈ P := by
  classical
  have h_level (x : ι → 𝔸f K) : ∃ i : ℕ, (Φ x ≠ 0 → cosetIndicator T (facIdele K i) x ∈ P) ∧
      ∀ y : ι → 𝔸f K, y - x ∈ scaledIntegralBox ι T (facIdele K i) → Φ y = Φ x :=
    ((frequently_imp_distrib_left.mpr (h_small x)).and_eventually (h_const x)).exists
  choose i h_mem h_eq using h_level
  obtain ⟨C, hC, h_supp⟩ := h_compact
  -- The projected support has a finite cover by classes on which `Φ` is constant.
  let U (x : ι → 𝔸f K) : Set (ι → 𝔸f K) :=
    {y | y - x ∈ scaledIntegralBox ι T (facIdele K (i x))}
  obtain ⟨F, hF⟩ : ∃ F : Finset (ι → 𝔸f K), C ⊆ ⋃ x ∈ F, U x :=
    hC.elim_finite_subcover U (fun x ↦ ((isOpen_integralBox (S := T)).preimage
      (continuous_const_smul (facIdele K (i x))⁻¹.val)).preimage
      (continuous_sub_right x)) fun y _ ↦ Set.mem_iUnion.2 ⟨y, by simp [U]⟩
  have h_nested : Antitone (fun j : ℕ ↦ scaledIntegralBox ι T (facIdele K j)) :=
    fun i j hij ↦ scaledIntegralBox_le_of_dvd i.factorial_ne_zero j.factorial_ne_zero
      (Nat.factorial_dvd_factorial hij)
  -- Classes with zero centre value can be discarded by constancy.
  refine mem_of_nested_cosets h_nested i P (F.filter (fun x ↦ Φ x ≠ 0))
    (fun x hx ↦ h_mem x (Finset.mem_filter.1 hx).2) (fun x _ ↦ h_eq x) fun y hy ↦ ?_
  obtain ⟨x, hx, hxy⟩ : ∃ x ∈ F, idem T • y ∈ U x := by simpa using hF (h_supp y hy)
  -- A vector and its projection to `T` lie in the same class at every level.
  have h_idem : y - idem T • y ∈ scaledIntegralBox ι T (facIdele K (i x)) :=
    mem_scaledIntegralBox_iff_exists.2 ⟨0, zero_mem _, by simp [smul_sub, smul_smul, idem_mul_self]⟩
  have hxy' : y - x ∈ scaledIntegralBox ι T (facIdele K (i x)) := by simpa using add_mem h_idem hxy
  exact ⟨x, Finset.mem_filter.2 ⟨hx, fun h ↦ hy ((h_eq x y hxy').trans h)⟩, hxy'⟩

namespace IsSchwartzBruhat

/-- For every neighbourhood of the part of `x` at `S`, the parts at `S` of the class
of `x` modulo `i!` lie in that neighbourhood for all sufficiently large `i`. -/
private lemma eventually_projected_factorial_coset (x : n → 𝔸f E) {U : Set (n → 𝔸f E)}
    (hU : U ∈ nhds (idem S • x)) :
    ∀ᶠ i : ℕ in atTop, ∀ y : n → 𝔸f E, y - x ∈ scaledIntegralBox n S (facIdele E i) →
      idem S • y ∈ U := by
  -- A multiple of the compact lattice fits in the neighbourhood translated to zero.
  have h_nhds : {u : n → 𝔸f E | u + idem S • x ∈ U} ∈ nhds 0 :=
    (continuous_add_const (idem S • x)).continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨N, hN, h_small⟩ :=
    exists_natCast_smul_mem_of_isCompact E stdLattice.isCompact_stdLattice h_nhds
  filter_upwards [eventually_ge_atTop N] with i hi y hy
  obtain ⟨u, hu, heq⟩ := mem_scaledIntegralBox_iff_exists.1 hy
  change idem S • (y - x) = (i.factorial : 𝔸f E) • u at heq
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hN) hi
  have h_project : (N : 𝔸f E) • c • u + idem S • x = idem S • y := by
    rw [← Nat.cast_smul_eq_nsmul (𝔸f E), ← mul_smul, ← Nat.cast_mul, ← hc, ← heq, ← smul_add,
      sub_add_cancel]
  exact h_project ▸ h_small (c • u) (nsmul_mem hu c)

/-- A Schwartz–Bruhat function is constant on the factorial class of each point for all
sufficiently large levels. -/
lemma eventually_eq_on_factorial_coset (x : n → 𝔸f E) :
    ∀ᶠ i : ℕ in atTop, ∀ y : n → 𝔸f E, y - x ∈ scaledIntegralBox n S (facIdele E i) →
      Ψ y = Ψ x := by
  have hU : {y | Ψ y = Ψ (idem S • x)} ∈ nhds (idem S • x) :=
    hΨ.locally_constant.eventually_eq _
  filter_upwards [eventually_projected_factorial_coset x hU] with i hi y hy
  simpa only [Set.mem_ofPred_eq, hΨ.idem_smul] using hi y hy

end IsSchwartzBruhat

variable [Fintype n]

open scoped Classical in
/-- The indicator of the vectors integral at every place of `S` is Schwartz–Bruhat above `S`. -/
instance isSchwartzBruhat_boxIndicator : IsSchwartzBruhat S (boxIndicator n S) where
  idem_smul := by simp [integralBox, smul_smul, idem_mul_self]
  -- The box is an open subgroup, hence also closed.
  locally_constant :=
    (LocallyConstant.charFn ℂ (isClopen ⟨integralBox n S, isOpen_integralBox⟩)).isLocallyConstant
  -- Where the box function is not zero, the part at `S` lies in the lattice.
  compact_support := ⟨stdLattice E n, isCompact_stdLattice, by simp [integralBox]⟩

namespace IsSchwartzBruhat

/-- If `Ψ` is Schwartz–Bruhat above `S` and `B A` fixes every vector projected to `S`,
then `x ↦ Ψ (A x + y)` is Schwartz–Bruhat above `S` for every `y`. -/
lemma comp {m : Type*} [Fintype m] {A : Matrix n m (𝔸f E)} (B : Matrix m n (𝔸f E))
    (h_left_inv : ∀ x : m → 𝔸f E, B *ᵥ A *ᵥ (idem S • x) = idem S • x) (y : n → 𝔸f E) :
    IsSchwartzBruhat S fun x : m → 𝔸f E ↦ Ψ (A *ᵥ x + y) := by
  obtain ⟨C, hC, h_supp⟩ := hΨ.compact_support
  refine ⟨fun x ↦ ?_, hΨ.locally_constant.comp_continuous (by fun_prop),
    (fun z ↦ B *ᵥ (z - idem S • y)) '' C, hC.image (by fun_prop), fun x hx ↦
      ⟨idem S • (A *ᵥ x + y), h_supp _ hx, by simp [smul_add, ← mulVec_smul, h_left_inv]⟩⟩
  rw [← hΨ.idem_smul (A *ᵥ (idem S • x) + y), ← hΨ.idem_smul (A *ᵥ x + y)]
  simp [smul_add, mulVec_smul, smul_smul, idem_mul_self]

/-- A translate of a Schwartz–Bruhat function above `S` is Schwartz–Bruhat above `S`. -/
instance comp_add (y : n → 𝔸f E) : IsSchwartzBruhat S fun x : n → 𝔸f E ↦ Ψ (x + y) := by
  classical
  simpa using comp (A := diagonal 1) 1 (by simp) y

variable [DecidableEq n] in
/-- The composite of a Schwartz–Bruhat function above `S` with an invertible matrix over the finite
adeles is Schwartz–Bruhat above `S`. -/
instance comp_mulVec (g : GL n (𝔸f E)) :
    IsSchwartzBruhat S fun x : n → 𝔸f E ↦ Ψ (g.val *ᵥ x) := by
  simpa using comp g.inv (by simp) 0

open scoped Pointwise in
/-- If `Ψ` is Schwartz–Bruhat above `S` and `F` is locally integrable for `latticeMeasure`,
the measure giving `Ô^n` mass one, then their product is integrable on the vectors
integral off `S`. -/
lemma integrableOn_mul {F : (n → 𝔸f E) → ℂ} (hF : LocallyIntegrable F (latticeMeasure E n)) :
    IntegrableOn (fun x : n → 𝔸f E ↦ F x * Ψ x) (integralBox n Sᶜ) (latticeMeasure E n) := by
  -- On `integralBox n Sᶜ` the support of `F Ψ` lies in the compact set `C + stdLattice E n`.
  obtain ⟨C, hC, h_supp⟩ : ∃ C : Set (n → 𝔸f E), IsCompact C ∧
      ∀ x : n → 𝔸f E, Ψ x ≠ 0 → idem S • x ∈ C := hΨ.compact_support
  have hK := hC.add isCompact_stdLattice
  have h_int : IntegrableOn (fun x : n → 𝔸f E ↦ F x * Ψ x) (C + (stdLattice E n : Set (n → 𝔸f E)))
      (latticeMeasure E n) :=
    (hF.integrableOn_isCompact hK).mul_continuousOn hΨ.locally_constant.continuous.continuousOn hK
  have h_subset : (integralBox n Sᶜ : Set (n → 𝔸f E)) ∩ Function.support (fun x ↦ F x * Ψ x) ⊆
      C + (stdLattice E n : Set (n → 𝔸f E)) := by
    rintro x ⟨hx_box, hx⟩
    -- `x` is its part at `S`, in `C`, plus its part off `S`, in the lattice.
    have h_split : idem S • x + idem Sᶜ • x = x := idem_smul_add_compl_smul S x
    exact ⟨idem S • x, h_supp x (right_ne_zero_of_mul hx), idem Sᶜ • x, hx_box, h_split⟩
  exact .of_inter_support isOpen_integralBox.measurableSet (h_int.mono_set h_subset)

/-- A Schwartz–Bruhat function Ψ above S (instance `hΨ`) lies in a subspace P if each y with
Ψ(y) ≠ 0 has a neighbourhood U such that P contains every coset function `cosetIndicator S t z`,
t an integral idele, whose coset has S-parts in U. -/
lemma mem_of_cosets (P : Submodule ℂ ((n → 𝔸f E) → ℂ))
    (h_small : ∀ y : n → 𝔸f E, Ψ y ≠ 0 → ∃ U ∈ nhds y,
      ∀ (t : (𝔸f E)ˣ) (z : n → 𝔸f E), t.val ∈ Ô E →
        (∀ x : n → 𝔸f E, t⁻¹.val • (x - z) ∈ integralBox n S → idem S • x ∈ U) →
        cosetIndicator S t z ∈ P) :
    Ψ ∈ P := by
  refine mem_of_factorial_cosets_on_support P hΨ.compact_support
    (eventually_eq_on_factorial_coset (S := S) (Ψ := Ψ)) fun x hx ↦ ?_
  obtain ⟨U, hU, h_mem⟩ := h_small (idem S • x) (by simpa only [hΨ.idem_smul] using hx)
  apply Filter.Eventually.frequently
  filter_upwards [eventually_projected_factorial_coset x hU] with i hi
  exact h_mem _ x (by change (i.factorial : 𝔸f E) ∈ Ô E; simp) hi

end IsSchwartzBruhat

open scoped Classical in
/-- The coset functions are Schwartz–Bruhat above `S`. -/
@[instance]
theorem instIsSchwartzBruhatCosetIndicator (t : (𝔸f E)ˣ) (z : n → 𝔸f E) :
    IsSchwartzBruhat S fun x : n → 𝔸f E ↦ cosetIndicator S t z x := by
  -- `using!`: simp unfolds `boxIndicator` only in the goal, and unfolding it in the term times out.
  simpa [sub_eq_add_neg] using! (isSchwartzBruhat_boxIndicator.comp_add _).comp_mulVec (.scalar _ _)

end

variable {E : Type*} [Field E] [CMType E] {n : Type*} [Fintype n]
  (S : Set (FinPlace E)) (hS : S.IsConjDisjoint) {Ψ : (n → 𝔸f E) → ℂ}
  [hΨ : IsSchwartzBruhat S Ψ]

/-! ### The Schrödinger model -/

/-- The Schrödinger model at the places of `S`: the vector `y` acts on functions by
`Ψ ↦ (x ↦ selfDualAddChar E (½ y* (2 x + y)_S) * Ψ (x + y))`, where `z_S = idem S • z` is the part
of `z` at `S`. -/
def schrodingerAct [WeilData E] (y : n → 𝔸f E) : Module.End ℂ ((n → 𝔸f E) → ℂ) :=
  LinearMap.pi fun x ↦ selfDualAddChar E (half * star y ⬝ᵥ idem S • (x + (x + y))) • LinearMap.proj
    (x + y)

/-- The value of the Schrödinger operator of `y` on `f` at `x`. -/
lemma schrodingerAct_apply [WeilData E] (y x : n → 𝔸f E) (f : (n → 𝔸f E) → ℂ) :
    schrodingerAct S y f x = selfDualAddChar E (half * star y ⬝ᵥ idem S • (x + (x + y))) * f
      (x + y) :=
  rfl

/-- The linear map sending finitely supported coefficients c_y to the function ∑ c_y
`New.schrodingerAct` S y applied to the indicator of vectors integral on S. -/
abbrev schrodingerCombination [WeilData E] : ((n → 𝔸f E) →₀ ℂ) →ₗ[ℂ] (n → 𝔸f E) → ℂ :=
  Finsupp.lift ((n → 𝔸f E) → ℂ) ℂ (n → 𝔸f E) (schrodingerAct S · (boxIndicator n S))

/-- The inner product ∫ conj(Ψ) Ψ′ over the finite adelic vectors integral off S, for the Haar
measure giving Ô^n mass one. -/
def localInner (Ψ Ψ' : (n → 𝔸f E) → ℂ) : ℂ :=
  ∫ x : n → 𝔸f E in integralBox n Sᶜ, conj (Ψ x) * Ψ' x ∂latticeMeasure E n

variable {S}

lemma isLocallyConstant_selfDualAddChar [WeilData E] : IsLocallyConstant (selfDualAddChar E) := by
  exact AddChar.isLocallyConstant_of_setOf_eq_one_mem_nhds_zero
    ((isOpen_Ô.eventually_mem (zero_mem _)).mono fun _ ↦ selfDualAddChar_eq_one_of_mem)

include hS in
/-- For `S` disjoint from its conjugate (hypothesis `hS`), the idempotents of `S` and of `S̄` have
product zero. -/
lemma idem_mul_star : idem S * star (idem S) = 0 := by aesop (add simp [disjoint_left, idem_apply])

include hS in
/-- For `S` disjoint from its conjugate (hypothesis `hS`), the idempotent of `S ∪ S̄` is the sum of
those of `S` and of `S̄`. -/
lemma idem_conjClosure_eq_add_star : idem S.conjClosure = idem S + star (idem S) := by
  aesop (add simp [disjoint_left, idem_apply])

variable [WeilData E]

include hS in
/-- The Heisenberg law, for `S` disjoint from its conjugate (hypothesis `hS`): the operators compose
up to the bicharacter `β` of `New.stdLattice.finHeisenberg` at the parts of `y` and `y'` at
`S ∪ S̄`. -/
lemma schrodingerAct_schrodingerAct (y y' : n → 𝔸f E) (f : (n → 𝔸f E) → ℂ) :
    schrodingerAct S y (schrodingerAct S y' f) =
      (stdLattice.finHeisenberg E n).β (idem S.conjClosure • y) (idem S.conjClosure • y') •
        schrodingerAct S (y + y') f := by
  funext x
  -- Both sides are `selfDualAddChar E` of an exponent times `f (x + y + y')`, whose exponents
  -- differ by `t + star t` for `t = -(half * idem S * star y ⬝ᵥ y')`.
  simp only [schrodingerAct_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, add_assoc]
  refine congrArg (· * f (x + (y + y'))) ?_
  change selfDualAddChar E _ * selfDualAddChar E _ = selfDualAddChar E _ * selfDualAddChar E _
  rw [← map_add_eq_mul, ← map_add_eq_mul]
  refine selfDualAddChar_congr (-(half * idem S * star y ⬝ᵥ y')) (zero_mem _) ?_
  rw [idem_conjClosure_eq_add_star hS]
  simp only [star_smul, star_add, star_neg, star_star, star_mul, star_half, smul_dotProduct,
    dotProduct_smul, add_dotProduct, dotProduct_add, add_smul, smul_add, smul_eq_mul]
  linear_combination
    -(half * (star y' ⬝ᵥ y)) * idem_mul_self S -
      (half * (star y' ⬝ᵥ y)) * ((star_mul _ _).symm.trans (congrArg star (idem_mul_self S))) -
      (2 * half * (star y' ⬝ᵥ y)) * idem_mul_star hS +
      (half * star (idem S)) * (Matrix.star_dotProduct y' y).symm

include hS in
/-- For `S` disjoint from its conjugate (hypothesis `hS`), the operator of `y`, corrected by the
semicharacter `semichar` of the part of `y` at `S ∪ S̄`, sends `Ψ` to
`x ↦ selfDualAddChar E (y* (x + c₀ y)_S) * Ψ (x + y)`, where `c₀ = traceOneAdele` and
`z_S = idem S • z`. -/
lemma semichar_smul_schrodingerAct (y : n → 𝔸f E) (Ψ : (n → 𝔸f E) → ℂ) :
    semichar (idem S.conjClosure • y) • schrodingerAct S y Ψ =
      fun x : n → 𝔸f E ↦
        selfDualAddChar E (star y ⬝ᵥ idem S • (x + (traceOneAdele : 𝔸f E) • y)) * Ψ (x + y) := by
  -- The two exponents on the left add up to the exponent on the right plus `t + star t`, which
  -- `selfDualAddChar E` kills.
  ext x
  set t : 𝔸f E := star (traceOneAdele : 𝔸f E) * half * idem S ^ 2 * star y ⬝ᵥ y with ht
  have h_exp :
      (traceOneAdele : 𝔸f E) * half * star (idem S.conjClosure • y) ⬝ᵥ idem S.conjClosure • y +
          half * star y ⬝ᵥ idem S • (x + (x + y)) =
        star y ⬝ᵥ idem S • (x + (traceOneAdele : 𝔸f E) • y) + (t + star t) + 0 := by
    -- Expand in `e = idem S`, `c₀`, `half` and the pairings `y* y`, `y* x`; the identity
    -- holds since `e * e = e`, `e * star e = 0`, `c₀ + star c₀ = 1`, `2 * half = 1` and `y* y`
    -- is self-adjoint.
    rw [ht, idem_conjClosure_eq_add_star hS]
    simp only [star_smul, star_add, star_star, star_mul, star_pow, star_half, smul_dotProduct,
      dotProduct_smul, add_dotProduct, dotProduct_add, add_smul, smul_add, smul_eq_mul]
    linear_combination
      (traceOneAdele * idem S * (star y ⬝ᵥ y) + idem S * (star y ⬝ᵥ x)) * two_mul_half (E := E) -
        (half * idem S * (star y ⬝ᵥ y)) * traceOneAdele_add_star (E := E) -
        (traceOneAdele * half * star (idem S) ^ 2) * (Matrix.star_dotProduct y y).symm +
        ((traceOneAdele * half - star traceOneAdele * half) * (star y ⬝ᵥ y)) * idem_mul_self S +
        (2 * traceOneAdele * half * (star y ⬝ᵥ y)) * idem_mul_star hS
  rw [Pi.smul_apply, schrodingerAct_apply, smul_eq_mul, ← mul_assoc, semichar, ← map_add_eq_mul,
    selfDualAddChar_congr t (zero_mem _) h_exp]

include hS in
/-- For `S` disjoint from its conjugate (hypothesis `hS`) and `y` integral on `S ∪ S̄`, the operator
of `y`, corrected by the semicharacter `semichar` of the part of `y` at `S ∪ S̄`, fixes the box
function. -/
lemma schrodingerAct_boxIndicator {y : n → 𝔸f E} (hy : y ∈ integralBox n S.conjClosure) :
    semichar (idem S.conjClosure • y) • schrodingerAct S y (boxIndicator n S) =
      boxIndicator n S := by
  -- Translation by `y` preserves the box, and on the box the phase of
  -- `semichar_smul_schrodingerAct` is `selfDualAddChar E` of an integral element.
  have hyS : idem S • y ∈ stdLattice E n := by
    simpa [smul_smul, mul_comm (idem S), idem_conjClosure_mul_idem] using
      smul_mem_stdLattice (idem_mem_Ô S) hy
  have h_phase (x : n → 𝔸f E) (hx : idem S • x ∈ stdLattice E n) :
      selfDualAddChar E (star y ⬝ᵥ idem S • (x + (traceOneAdele : 𝔸f E) • y)) = 1 := by
    have h_vec : idem S • (x + (traceOneAdele : 𝔸f E) • y) ∈ stdLattice E n := by
      rw [smul_add, smul_comm]
      exact add_mem hx (smul_mem_stdLattice traceOneAdele_mem hyS)
    have h_int : star (idem S.conjClosure • y) ⬝ᵥ idem S • (x + (traceOneAdele : 𝔸f E) • y) ∈
        Ô E := star_dotProduct_mem h_vec hy
    rw [star_smul, smul_dotProduct, ← dotProduct_smul, smul_smul, star_idem_conjClosure,
      idem_conjClosure_mul_idem] at h_int
    exact selfDualAddChar_eq_one_of_mem h_int
  rw [semichar_smul_schrodingerAct hS]
  ext x
  have h_box : x + y ∈ integralBox n S ↔ x ∈ integralBox n S := by
    simp [integralBox, smul_add, add_mem_cancel_right hyS]
  by_cases hx : x ∈ integralBox n S
  · simp only [boxIndicator_apply, h_box, hx, ↓reduceIte, mul_one, h_phase x hx]
  · simp [h_box, hx]

namespace IsSchwartzBruhat

include hS in
/-- For `S` disjoint from its conjugate (hypothesis `hS`) and `Ψ` Schwartz–Bruhat above `S`
(instance `hΨ`), a vector supported on `S` acts on `Ψ` by translation. -/
lemma schrodingerAct_idem (y : n → 𝔸f E) :
    schrodingerAct S (idem S • y) Ψ = fun x : n → 𝔸f E ↦ Ψ (x + y) := by
  -- The phase is `selfDualAddChar E 0 = 1`, as `idem S * star (idem S) = 0`, and `Ψ` only sees the
  -- part at `S`.
  have h_exp (x : n → 𝔸f E) :
      half * star (idem S • y) ⬝ᵥ idem S • (x + (x + idem S • y)) = 0 := by
    simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    linear_combination (half * (star y ⬝ᵥ (x + (x + idem S • y)))) * idem_mul_star hS
  have h_part (x : n → 𝔸f E) : Ψ (x + idem S • y) = Ψ (x + y) := by
    rw [← hΨ.idem_smul (x + idem S • y), ← hΨ.idem_smul (x + y), smul_add, smul_add, smul_smul,
      idem_mul_self]
  funext x
  rw [schrodingerAct_apply, h_exp x, map_zero_eq_one, one_mul, h_part x]

include hS in
/-- Let `E` be a CM number field with Weil data (instances `CMType E`, `WeilData E`; they fix the
character `selfDualAddChar E`), `n` a finite index type and `S` a set of finite places disjoint
from its conjugate (hypothesis `hS`), and let `Ψ` be Schwartz–Bruhat above `S` (instance `hΨ`).
Then a vector supported on the conjugate of `S` acts on `Ψ` by multiplication with a character. -/
lemma schrodingerAct_star_idem_smul (y : n → 𝔸f E) :
    schrodingerAct S (star (idem S) • y) Ψ =
      fun x : n → 𝔸f E ↦ selfDualAddChar E (star y ⬝ᵥ idem S • x) * Ψ x := by
  -- The shift disappears on S, both in the argument of Ψ and in the phase.
  funext x
  have h_cut : idem S • (x + star (idem S) • y) = idem S • x := by
    rw [smul_add, smul_smul, idem_mul_star hS, zero_smul, add_zero]
  have h_part : Ψ (x + star (idem S) • y) = Ψ x := by
    rw [← hΨ.idem_smul (x + star (idem S) • y), h_cut, hΨ.idem_smul]
  have h_pair : star (star (idem S) • y) ⬝ᵥ idem S • x = star y ⬝ᵥ idem S • x := by
    rw [star_smul, star_star, smul_dotProduct, ← dotProduct_smul, smul_smul, idem_mul_self]
  rw [schrodingerAct_apply, h_part, smul_add, h_cut, dotProduct_add, h_pair,
    ← two_mul, ← mul_assoc, mul_comm half, two_mul_half, one_mul]

variable [DecidableEq n]

omit [DecidableEq n] in
/-- The Schrödinger operators keep the Schwartz–Bruhat functions above `S`. -/
instance (y : n → 𝔸f E) : IsSchwartzBruhat S (schrodingerAct S y Ψ) := by
  classical
  -- `schrodingerAct S y Ψ` is the translate of `Ψ` by `y` times a locally constant function.
  have h_add : IsSchwartzBruhat S fun x : n → 𝔸f E ↦ Ψ (x + y) := hΨ.comp_add y
  refine ⟨?_, (isLocallyConstant_selfDualAddChar.comp_continuous (by fun_prop)).mul
    h_add.locally_constant, ?_⟩
  · intro x
    -- The phase and `Ψ` only see the part of `x` at `S`.
    have h_vec : idem S • (idem S • x + (idem S • x + y)) = idem S • (x + (x + y)) := by
      simp only [smul_add, smul_smul, idem_mul_self]
    rw [schrodingerAct_apply, schrodingerAct_apply, h_vec, ← hΨ.idem_smul,
      ← hΨ.idem_smul (x + y)]
    simp only [smul_add, smul_smul, idem_mul_self]
  · simp only [schrodingerAct_apply]
    -- Where the product is not zero, `Ψ (x + y)` is not zero.
    obtain ⟨C, hC, h_supp⟩ := h_add.compact_support
    exact ⟨C, hC, fun x hx ↦ h_supp x (right_ne_zero_of_mul hx)⟩

/-! ### Translates of the box function span -/

omit [DecidableEq n] in
open scoped Classical in
/-- Averaging a pairing character over a finite quotient of the standard lattice detects
integrality of the paired vector if the character is trivial on the subgroup. -/
private lemma average_selfDualAddChar_quotient (a : n → 𝔸f E) (H : AddSubgroup (stdLattice E n))
    [Fintype (stdLattice E n ⧸ H)]
    (hH : ∀ u ∈ H, selfDualAddChar E (star a ⬝ᵥ (u : n → 𝔸f E)) = 1) :
    (Fintype.card (stdLattice E n ⧸ H) : ℂ)⁻¹ *
        ∑ q : stdLattice E n ⧸ H, selfDualAddChar E (star a ⬝ᵥ (q.out : n → 𝔸f E)) =
      if a ∈ stdLattice E n then 1 else 0 := by
  let χ : AddChar (stdLattice E n) ℂ := (selfDualAddChar E).compAddMonoidHom
    ((dotProductBilin (𝔸f E) (𝔸f E) (star a)).toAddMonoidHom.comp (stdLattice E n).subtype)
  have hχ (u : stdLattice E n) : χ u = selfDualAddChar E (star a ⬝ᵥ (u : n → 𝔸f E)) := rfl
  have h_triv : χ = 0 ↔ a ∈ stdLattice E n := by
    simp [AddChar.eq_zero_iff, hχ, Subtype.forall, star_dotProduct a, selfDualAddChar_star,
      map_neg_eq_inv, ← mem_stdLattice_iff_selfDualAddChar]
  simp_rw [← hχ]
  simp only [χ.sum_quotient_out_eq_ite H hH, h_triv]
  split <;> simp

omit [DecidableEq n] in
/-- Let `E` be a CM number field with Weil data (instances `CMType E`, `WeilData E`; they fix the
character in `schrodingerAct`), `n` a finite index type and `S` a set of finite places of `E`
disjoint from its complex conjugate. Let `Φ` be a function on finite adelic `n`-vectors that is
Schwartz–Bruhat above `S`: locally constant, depending only on the components at `S`, and with
compact support there. Then `Φ` is a finite combination of Heisenberg translates of the box
function: there are finitely supported coefficients `c` with
`Φ = ∑ c y • schrodingerAct S y (boxIndicator n S)`, which is `schrodingerCombination S c`. Here
`boxIndicator n S` is the indicator of the vectors integral at every place of `S`. -/
lemma _root_.New.Space.mem_range_schrodingerCombination {S : Set (FinPlace E)}
    (hS : S.IsConjDisjoint) {Φ : (n → 𝔸f E) → ℂ} (hΦ : IsSchwartzBruhat S Φ) :
    ∃ c : (n → 𝔸f E) →₀ ℂ, schrodingerCombination S c = Φ := by
  classical
  -- It suffices to treat a coset function. By character orthogonality on the finite group
  -- `stdLattice / (B ∩ stdLattice)`, with `B` equal to `star t` times the lattice, the coset
  -- function is the average over the classes `q`. Each term is the box function, twisted by
  -- the character of `q` and moved to `z`.
  suffices h_coset : ∀ (t : (𝔸f E)ˣ) (z : n → 𝔸f E), t.val ∈ Ô E →
      cosetIndicator S t z ∈ (schrodingerCombination S).range by
    exact hΦ.mem_of_cosets (schrodingerCombination S).range fun _ _ ↦
      ⟨Set.univ, univ_mem, fun t z ht _ ↦ h_coset t z ht⟩
  intro t z ht
  let B : OpenAddSubgroup (n → 𝔸f E) :=
    comap (smulAddHom (𝔸f E) (n → 𝔸f E) (star t⁻¹.val)) (continuous_const_smul _)
      ⟨stdLattice E n, isOpen_stdLattice⟩
  let Q := stdLattice E n ⧸ B.toAddSubgroup.addSubgroupOf (stdLattice E n)
  let _ : Fintype Q := fintypeOfIndexNeZero (isCompact_stdLattice.relIndex_ne_zero_add B.isOpen)
  let f (q : Q) : (n → 𝔸f E) → ℂ :=
    schrodingerAct S (idem S • -z)
      (schrodingerAct S (star (idem S) • -(star t⁻¹.val • (q.out : n → 𝔸f E))) (boxIndicator n S))
  suffices h_eq : cosetIndicator S t z = (Fintype.card Q : ℂ)⁻¹ • ∑ q, f q by
    -- By the Heisenberg law each `f q` is a multiple of a translate of the box function.
    have h_translate (y : n → 𝔸f E) :
        schrodingerAct S y (boxIndicator n S) ∈ (schrodingerCombination S).range :=
      ⟨Finsupp.single y 1, by simp⟩
    rw [h_eq]
    refine smul_mem _ _ (sum_mem fun q _ ↦ ?_)
    simp only [f, schrodingerAct_schrodingerAct hS]
    exact smul_mem _ _ (h_translate _)
  -- Evaluate at `x + z`; the two operators in `f q` are a translation and a character.
  funext w
  obtain ⟨x, rfl⟩ : ∃ x : n → 𝔸f E, x + z = w := ⟨w - z, sub_add_cancel w z⟩
  have h_term (q : Q) :
      f q (x + z) = selfDualAddChar E (star (idem S • t⁻¹.val • x) ⬝ᵥ (q.out : n → 𝔸f E)) *
        boxIndicator n S x := by
    have h_arg (u : n → 𝔸f E) : star (-(star t⁻¹.val • u)) ⬝ᵥ idem S • x =
        star (-(star (idem S • t⁻¹.val • x) ⬝ᵥ u)) := by
      rw [Matrix.star_dotProduct]
      simp [mul_left_comm]
    simp only [f]
    rw [schrodingerAct_idem hS, schrodingerAct_star_idem_smul hS]
    simp only [add_neg_cancel_right, h_arg, selfDualAddChar_star, neg_neg]
  by_cases hx : x ∈ integralBox n S
  · -- The average of the quotient character is the indicator of the smaller box.
    simp only [Pi.smul_apply, Finset.sum_apply, h_term, boxIndicator_apply, ite_eq_left hx,
      mul_one, add_sub_cancel_right]
    apply (average_selfDualAddChar_quotient (idem S • t⁻¹.val • x)
      (B.toAddSubgroup.addSubgroupOf (stdLattice E n)) ?_).symm
    intro u hu
    apply selfDualAddChar_eq_one_of_mem
    have h_int : star (idem S • x) ⬝ᵥ star t⁻¹.val • (u : n → 𝔸f E) ∈ Ô E :=
      star_dotProduct_mem (AddSubgroup.mem_addSubgroupOf.1 hu) hx
    simpa [star_smul, smul_dotProduct, dotProduct_smul, mul_left_comm] using h_int
  · -- Off the box both sides vanish, because `t` is integral.
    have h_not : t⁻¹.val • x ∉ integralBox n S := by
      refine fun h_mem ↦ hx ?_
      have h_t : t.val • idem S • t⁻¹.val • x ∈ stdLattice E n := smul_mem_stdLattice ht h_mem
      rwa [smul_smul, smul_smul, mul_right_comm, Units.mul_inv, one_mul] at h_t
    simp [cosetIndicator, h_term, hx, h_not]

end IsSchwartzBruhat

end New

end
