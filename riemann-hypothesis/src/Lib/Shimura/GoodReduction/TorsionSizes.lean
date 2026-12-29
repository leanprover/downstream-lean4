module

import Mathlib.Tactic.Linarith.NNRealPreprocessor -- shake: keep (`nlinarith` over `ℝ≥0`)
import Mathlib.Algebra.GroupWithZero.Torsion
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import TauCeti.Algebra.Module.ZLattice.TorsionPoints
public import TauCeti.Algebra.Module.Torsion.Int
public import Lib.Shimura.ComplexTheta.AppellHumbertData
import Lib.General.Topology
import Lib.Shimura.ComplexTheta.DimensionFormula
import TauCeti.Analysis.Complex.AppellHumbert.Torsion.Sizes
import TauCeti.RingTheory.Valuation.Basic

/-!
# Sizes of theta functions at torsion points: products, bounds and shift bounds

Theta functions (`New.RealComplexForm.thetaSpace`) on a complex torus `V / L`, measured at the
torsion points by a valuation `v` on `ℂ`. The degree is a form `B` (a `LatticeForm L`: it has
complex values B x y, and degrees are added and scaled by reals) with Appell–Humbert data
`New.IsAppellHumbert` and Riemann form `New.RealComplexForm.riemannForm`;
`New.RealComplexForm.thetaShift` is translation with the exponential factor that keeps the degree.
The size `New.ThetaTori.LatticeForm.sizeAt` of `f` at a torsion point `x` is
`v (exp (-B x x / 2) * f x)`, and `New.ThetaTori.LatticeForm.sizes` is the set of all sizes of
degree `B`, over all multipliers χ of finite order with `New.ThetaTori.IsAmpleType`. Roots of unity
have valuation `1`, so sizes are periodic and do not see these multipliers.

* `New.ThetaTori.mul_shift_mem_sizes`: products of sizes with torsion translates of sizes are sizes.
* `New.ThetaTori.bddAbove_of_mem_sizes`, `New.ThetaTori.IsAmpleType.thetaNorm_pos`: sizes are
  bounded, and the sup norm of `f ≠ 0` is positive.
* `New.ThetaTori.LatticeForm.HasShiftBound`: the bound `φ ^ 2 ≤ C * ⨆ x, φ x * φ (x + w)`. It passes
  from `B` to `B'` when the Riemann form of `B - B'` is positive
  (`New.ThetaTori.LatticeForm.HasShiftBound.of_isPosRiemann_sub`), and with `C = 1` it compares
  products of translates (`New.ThetaTori.mul_le_iSup_of_hasShiftBound`).

Notions from other files:
* `New.IsPosRiemann`: The Riemann form E of B is positive: E(u, iu) > 0 for every u ≠ 0.
* `New.RealComplexForm.dualLattice`: The dual of L for the Riemann form E of B: the v in V with E(v,
  l) an integer for all l in L.

## Relation to the literature

Known; see `Lib.Shimura.GoodReduction.MultiplicativeNorm` for sources.
-/

@[expose] public section

noncomputable section

namespace New.ThetaTori

open Function Complex NNReal Module Filter Submodule Set Quotient ZSpan thetaSpace

variable {V : Type} [FinComplexSpace V] {L : Submodule ℤ V}

/-! ### Definitions -/

export Submodule (torsionPoints)

variable (v : Valuation ℂ ℝ≥0) (B B' : LatticeForm L)

/-- (L, B, χ) is an Appell–Humbert datum (the Riemann form E of B is integral on L, and χ is a
nonvanishing multiplier on L) with positive Riemann form, and χ has finite order on L: χⁿ = 1 there
for some n ≠ 0. -/
structure IsAmpleType (χ : V → ℂ) extends isAppellHumbert : IsAppellHumbert B χ,
  isPosRiemann : IsPosRiemann B where
  /-- The multiplier `χ` has finite order on `L`. -/
  finite_order : ∃ n ≠ (0 : ℕ), ∀ l ∈ L, χ l ^ n = 1

namespace LatticeForm

/-- The size of f at a vector x of V of finite order modulo L: the value
v(exp(−B(x, x)/2)·f(x)). -/
def sizeAt (f : V → ℂ) (x : torsionPoints L) : ℝ≥0 := v (B.thetaShift x f 0)

/-- The sup norm of f in degree B: the supremum of its sizes `New.ThetaTori.LatticeForm.sizeAt` over
all torsion points of V/L. -/
abbrev thetaNorm (v : Valuation ℂ ℝ≥0) (f : V → ℂ) : ℝ≥0 := iSup (B.sizeAt v f)

/-- The sizes of degree B: the functions `New.ThetaTori.LatticeForm.sizeAt` of f on the torsion
points of V/L, for f a theta function of type (B, χ) (f is holomorphic, and for l in L, f(z + l) is
χ(l) times an exponential factor fixed by B, times f(z)), with any χ such that
`New.ThetaTori.IsAmpleType` holds for B and χ (a twisted theta function of degree B). -/
inductive IsSize : (torsionPoints L → ℝ≥0) → Prop
  /-- For `f` in `B.thetaSpace χ` with `IsAmpleType B χ`, the function `B.sizeAt v f` belongs to
  `LatticeForm.sizes`. -/
  | of_mem_thetaSpace {χ f : V → ℂ} : IsAmpleType B χ → f ∈ B.thetaSpace χ → IsSize (B.sizeAt v f)

/-- The set of the functions satisfying `New.ThetaTori.LatticeForm.IsSize` (`Set` is a structure, so
an inductive predicate cannot be a `Set` directly). -/
abbrev sizes : Set (torsionPoints L → ℝ≥0) := {φ | B.IsSize v φ}

end LatticeForm

/-- The analytic form of good reduction of V/L at v: for all degrees B, C and all sizes φ, ψ of
these degrees (sizes of twisted theta functions f, g), the sup norm of the product φψ, the size of
fg, is the product of the sup norms. -/
def HasMultiplicativeNorm (L : Submodule ℤ V) : Prop :=
  ∀ ⦃B C : LatticeForm L⦄ ⦃φ ψ : ↥(torsionPoints L) → ℝ≥0⦄, φ ∈ B.sizes v →
    ψ ∈ C.sizes v →
    iSup (φ * ψ) = iSup φ * iSup ψ

/-- The conditions of `New.ThetaTori.IsAmpleType`, plus three more. Some natural N with v(N) = 1
maps the dual lattice of L into L. The level r > 1 has v(r) = 1. The sup norm is multiplicative
(`New.ThetaTori.HasMultiplicativeNorm`). -/
structure HasGoodReduction (χ : V → ℂ) (v : Valuation ℂ ℝ≥0) (r : ℕ) extends IsAmpleType B χ where
  /-- Some natural number of valuation `1` multiplies the dual lattice of `L` into `L`. -/
  dual_torsion : ∃ N : ℕ, v N = 1 ∧ ∀ a ∈ B.dualLattice, N • a ∈ L
  /-- The level `r` has valuation `1`. -/
  val_eq_one : v r = 1
  /-- The level `r` is at least `2`. -/
  one_lt : 1 < r
  /-- The sup norm of theta functions on the torsion points is multiplicative. -/
  hasMultiplicativeNorm : HasMultiplicativeNorm v L

/-- For the size function φ of every twisted theta function of degree B, (sup φ)² ≤ C · sup_x
φ(x) φ(x + w), x over the torsion points. -/
def LatticeForm.HasShiftBound (w : ↥(torsionPoints L)) (C : ℝ≥0) : Prop :=
  ∀ φ ∈ B.sizes v, ∀ y : ↥(torsionPoints L),
    φ y ^ 2 ≤ C * ⨆ x : ↥(torsionPoints L), φ x * φ (x + w)

open LatticeForm

variable {v : Valuation ℂ ℝ≥0} {B B' : LatticeForm L} {χ g : V → ℂ}
  {φ ψ : ↥(torsionPoints L) → ℝ≥0} {C : ℝ≥0} {n : ℕ} {f : V → ℂ} {x y w : torsionPoints L}

/-! ### Products, translates and periodicity of sizes -/

/-- The size of the product `f * g` in degree `B + B'` is the product of the size of `f` in degree
`B` and the size of `g` in degree `B'`. -/
@[simp]
lemma sizeAt_mul : (B + B').sizeAt v (f * g) = B.sizeAt v f * B'.sizeAt v g := by
  ext
  simp [sizeAt]

/-- The size of `f ^ n` in degree `n • B` is the `n`-th power of the size of `f` in degree `B`. -/
lemma sizeAt_pow : (n • B).sizeAt v (f ^ n) = B.sizeAt v f ^ n := by
  ext
  simp [sizeAt]

/-- Let `B` carry an Appell–Humbert datum (`New.IsAppellHumbert`), with Riemann form `E`. At torsion
points `a`, `b` the number `exp (π i E(a, b))` is a root of unity, so it has valuation `1`. -/
lemma _root_.New.IsAppellHumbert.valuation_exp_riemannForm (hB : IsAppellHumbert B χ)
    (a b : torsionPoints L) :
    v (exp (Real.pi * I * B.riemannForm a b)) = 1 := by
  obtain ⟨n, hn, ha⟩ := mem_torsionPoints_iff.mp a.property
  obtain ⟨m, hm, hb⟩ := mem_torsionPoints_iff.mp b.property
  -- `n • a` and `m • b` lie in `L`, so the exponential is a root of unity
  exact v.map_eq_one_of_pow_eq_one (n := 2 * n * m) (by simp [hn, hm])
    (hB.exp_riemannForm_pow_eq_one ha hb)

/-- The size at `x` of the translate `B.thetaShift w f` is the size of `f` at `x + w`, for torsion
points `w`, `x`. -/
lemma _root_.New.IsAppellHumbert.sizeAt_thetaShift (hB : IsAppellHumbert B χ)
    (w x : torsionPoints L) :
    B.sizeAt v (B.thetaShift w f) x = B.sizeAt v f (x + w) := by
  simp [sizeAt, hB.thetaShift_thetaShift, hB.valuation_exp_riemannForm]

/-- The local and bundled sizes use the same exponential factor at a torsion point. -/
private lemma sizeAt_eq_thetaSize (g : V → ℂ) :
    B.sizeAt v g = TauCeti.AppellHumbertData.thetaSize L v B g := by
  ext x
  simp [sizeAt, thetaShift_apply, TauCeti.AppellHumbertData.thetaSize_apply]

/-- The two size predicates measure the same theta functions on the torsion points of `V/L`.
The local multiplier is a function on `V`, while the bundled semicharacter is defined on `L`. -/
private lemma mem_sizes_iff_mem_thetaSizes :
    φ ∈ B.sizes v ↔ φ ∈ TauCeti.AppellHumbertData.thetaSizes L v B := by
  rw [TauCeti.AppellHumbertData.mem_thetaSizes_iff]
  constructor
  · intro h
    obtain @⟨χ, g, h_ample, hg⟩ := h
    let D := h_ample.isAppellHumbert.toAppellHumbertData
    have hD : D.IsAmpleType :=
      { isPositive :=
          h_ample.isAppellHumbert.isPositive_toAppellHumbertData h_ample.isPosRiemann
        isOfFinOrder_semichar := by
          obtain ⟨n, hn, hχ⟩ := h_ample.finite_order
          exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, funext fun l ↦ by
            rw [Pi.pow_apply, Pi.one_apply]
            exact Subtype.ext (by rw [Circle.coe_pow, Circle.coe_one]; exact hχ l l.property)⟩ }
    exact ⟨D, rfl, hD, g, h_ample.isAppellHumbert.mem_thetaSpace_toAppellHumbertData.mpr hg,
      sizeAt_eq_thetaSize g⟩
  · rintro ⟨D, rfl, hD, g, hg, rfl⟩
    -- The translation law only evaluates the multiplier at lattice points.
    let χ : V → ℂ := Function.extend (Subtype.val : L → V) (fun l ↦ ↑(D.semichar l)) 1
    have hχ (l : L) : χ l = D.semichar l := Subtype.val_injective.extend_apply _ _ l
    have h_ample : IsAmpleType (L := L) D.form χ :=
      { isAppellHumbert :=
          { re_symm := D.re_form_comm
            norm_eq_one := fun l hl ↦ by rw [hχ ⟨l, hl⟩]; exact Circle.norm_coe _
            semicharacter := fun l hl m hm ↦ by
              rw [hχ ⟨l + m, L.add_mem hl hm⟩, hχ ⟨l, hl⟩, hχ ⟨m, hm⟩]
              have h_sum : (⟨l, hl⟩ : L) + ⟨m, hm⟩ = ⟨l + m, L.add_mem hl hm⟩ :=
                Subtype.ext rfl
              have h_add := congrArg ((↑) : Circle → ℂ)
                (D.semichar_add_eq_circleExp_mul ⟨l, hl⟩ ⟨m, hm⟩)
              simpa only [h_sum, Circle.coe_mul, Circle.coe_exp,
                TauCeti.AppellHumbertData.riemannForm_apply,
                riemannForm_def, Complex.ofReal_mul, mul_assoc, mul_left_comm, mul_comm]
                using h_add }
        isPosRiemann := ⟨fun u hu ↦ by
          simpa [TauCeti.AppellHumbertData.riemannForm_apply, riemannForm_def] using
            hD.isPositive.pos hu⟩
        finite_order := by
          obtain ⟨n, hn, hn_pow⟩ := hD.exists_semichar_pow_eq_one
          exact ⟨n, hn, fun l hl ↦ by
            rw [hχ ⟨l, hl⟩, ← Circle.coe_pow, hn_pow, Circle.coe_one]⟩ }
    rw [← sizeAt_eq_thetaSize]
    obtain ⟨hg_diff, hg_translate⟩ := D.mem_thetaSpace_iff.mp hg
    refine .of_mem_thetaSpace h_ample ⟨hg_diff, fun l hl z ↦ ?_⟩
    simpa [TauCeti.AppellHumbertData.factor_def, hχ ⟨l, hl⟩] using hg_translate ⟨l, hl⟩ z

/-- Sizes are periodic modulo `L`: a size `φ` of degree `B` takes the same value at two torsion
points with the same class in `V ⧸ L`. -/
lemma factorsThrough_mkQ_of_mem_sizes (hφ : φ ∈ B.sizes v) :
    FactorsThrough φ fun x : ↥(torsionPoints L) ↦ L.mkQ x :=
  TauCeti.AppellHumbertData.factorsThrough_mkQ_of_mem_thetaSizes
    (mem_sizes_iff_mem_thetaSizes.mp hφ)

/-- Let `φ` and `ψ` be sizes of degrees `B` and `B'`. For every torsion point `w` the function
`x ↦ φ x * ψ (x + w)` is a size of degree `B + B'`. -/
lemma mul_shift_mem_sizes (hφ : φ ∈ B.sizes v) (hψ : ψ ∈ B'.sizes v) (w : ↥(torsionPoints L)) :
    (fun x : ↥(torsionPoints L) ↦ φ x * ψ (x + w)) ∈ (B + B').sizes v :=
  mem_sizes_iff_mem_thetaSizes.mpr <|
    TauCeti.AppellHumbertData.mul_shift_mem_thetaSizes
      (mem_sizes_iff_mem_thetaSizes.mp hφ) (mem_sizes_iff_mem_thetaSizes.mp hψ) w

/-- If `(B, χ)` and `(B', ζ)` satisfy `New.ThetaTori.IsAmpleType` and the Riemann form of
`B + -B'` is positive, then `(B + -B', χ * ζ⁻¹)` satisfies `IsAmpleType`. -/
lemma IsAmpleType.add_neg {ζ : V → ℂ} (h_ample : IsAmpleType B χ) (h_ample' : IsAmpleType B' ζ)
    (h_pos : IsPosRiemann (B + -B')) : IsAmpleType (B + -B') (χ * ζ⁻¹) := by
  obtain ⟨n, hn, hχ⟩ := h_ample.finite_order
  obtain ⟨m, hm, hζ⟩ := h_ample'.finite_order
  refine ⟨h_ample.add h_ample'.isAppellHumbert.neg, h_pos, n * m, mul_ne_zero hn hm, fun l hl ↦ ?_⟩
  simp only [Pi.mul_apply, Pi.inv_apply, mul_pow, inv_pow]
  rw [pow_mul, hχ l hl, one_pow, one_mul, mul_comm n m, pow_mul, hζ l hl, one_pow, inv_one]

variable [IsFullRankLattice L]

/-! ### Finiteness and density of torsion points -/

/-- A function on the torsion points that depends only on the class modulo `L` takes finitely many
values on the points `x` with `n • x ∈ L`, for `n ≠ 0`. -/
lemma finite_range_nsmul_torsion {α : Type*} {p : torsionPoints L → α} (hn : n ≠ 0)
    (hp : p.FactorsThrough fun x : ↥(torsionPoints L) ↦ L.mkQ x) :
    (range fun x : L.comap (n • (torsionPoints L).subtype) ↦ p x).Finite := by
  have : HasUniqueDiv V := .of_isTorsionFree ℂ V
  exact Submodule.finite_range_on_nsmul_torsionPoints_of_factorsThrough_mkQ hn hp

/-- A full-rank lattice `L` in `V` is cocompact: some compact set meets every coset of `L`. -/
lemma isCocompact_of_isFullRankLattice : L.toAddSubgroup.IsCocompact := by
  let b := (finBasis ℤ L).ofZLatticeBasis ℝ
  refine ⟨b.parallelepiped, b.parallelepiped.isCompact, fun x ↦ ?_⟩
  -- Every coset meets the fundamental domain, which lies in the compact parallelepiped.
  obtain ⟨z, hz, -⟩ := exist_unique_vadd_mem_fundamentalDomain b x
  exact ⟨z, ((finBasis ℤ L).ofZLatticeBasis_span ℝ).le z.property,
    fundamentalDomain_subset_parallelepiped b hz⟩

/-- A set is dense if it contains lattices of arbitrarily small mesh. The mesh is given by a
continuous linear map `d` arbitrarily close to zero, with a left inverse `c` identifying the
lattice as the preimage of `L`. -/
lemma dense_of_small_mesh {s : Set V}
    (h_small : ∃ᶠ d : V →L[ℂ] V in nhds 0, ∃ c : V →L[ℂ] V,
      (∀ y : V, c (d y) = y) ∧ ∀ y : V, c y ∈ L → y ∈ s) : Dense s := by
  obtain ⟨K, hK, h_cover⟩ := isCocompact_of_isFullRankLattice (L := L)
  intro z
  refine mem_closure_iff.2 fun U hU hz ↦ ?_
  -- For small enough `d`, the translate `z - d K` fits inside `U`.
  have h_mem : ∀ᶠ d : V →L[ℂ] V in nhds 0, ∀ u ∈ K, z - d u ∈ U :=
    hK.eventually_forall_mem (fun (d : V →L[ℂ] V) u ↦ z - d u) U (by
      intro u _
      simpa using hU.mem_nhds hz)
  obtain ⟨d, ⟨c, hcd, h_lattice⟩, hd⟩ := (h_small.and_eventually h_mem).exists
  -- Write `l + c z ∈ K` for some `l ∈ L`. The corresponding point maps to `-l` under `c`.
  obtain ⟨l, hl, hu⟩ := h_cover (c z)
  refine ⟨z - d (l + c z), hd _ hu, h_lattice _ ?_⟩
  simpa [hcd] using hl

/-- A continuous function that vanishes on lattices of arbitrarily small mesh is zero. -/
lemma eq_zero_of_small_mesh (hf : Continuous f)
    (h_small : ∃ᶠ d : V →L[ℂ] V in nhds 0, ∃ c : V →L[ℂ] V,
      (∀ y : V, c (d y) = y) ∧ ∀ y : V, c y ∈ L → f y = 0) :
    f = 0 :=
  Continuous.ext_on (dense_of_small_mesh (s := {y | f y = 0}) h_small) hf continuous_const
    (fun _ hy ↦ hy)

section SizeBounds

variable (hφ : φ ∈ B.sizes v)
include hφ

/-- Each size of a twisted theta function on a full lattice is bounded above. -/
lemma bddAbove_of_mem_sizes : BddAbove (range φ) :=
  TauCeti.AppellHumbertData.bddAbove_of_mem_thetaSizes (mem_sizes_iff_mem_thetaSizes.mp hφ)

/-- Each value `φ x` of a size `φ` of degree `B` (an element of `LatticeForm.sizes`) is at most
the supremum of `φ` over the torsion points. -/
lemma le_iSup_of_mem_sizes (x : ↥(torsionPoints L)) : φ x ≤ iSup φ :=
  le_ciSup (bddAbove_of_mem_sizes hφ) x

/-- Let `L` be a full-rank lattice in `V`, `v` a valuation on ℂ, `x`, `y`, `w` torsion points, and
φ, ψ sizes of degrees `B`, `B'` (`sizes`: functions x ↦ v(exp(−B(x, x)/2)·f(x)) on the torsion
points, for f a twisted theta function of degree B). Suppose every size ρ of degree B + B' satisfies
(sup ρ)² ≤ sup_z ρ(z)·ρ(z + (y − x − w)), which is `HasShiftBound` for y − x − w with C = 1. Then
φ(x)ψ(y) ≤ sup_z φ(z)ψ(z + w). -/
lemma mul_le_iSup_of_hasShiftBound (hψ : ψ ∈ B'.sizes v)
    (h_shift : (B + B').HasShiftBound v (y - x - w) 1) :
    φ x * ψ y ≤ ⨆ z : ↥(torsionPoints L), φ z * ψ (z + w) := by
  -- For d = y - x - w, Tau Ceti proves that the suprema of φ · ψ (· + w + k d)
  -- form a periodic log-convex sequence, so the supremum at k = 1 is at most that at k = 0.
  refine TauCeti.AppellHumbertData.mul_le_iSup_of_hasShiftBound
    (mem_sizes_iff_mem_thetaSizes.mp hφ) (mem_sizes_iff_mem_thetaSizes.mp hψ) ?_
  apply TauCeti.AppellHumbertData.hasShiftBound_iff.mpr
  exact fun ρ hρ _ ↦ h_shift ρ (mem_sizes_iff_mem_thetaSizes.mpr hρ)

end SizeBounds

omit [IsFullRankLattice L] in
/-- A fixed point argument for the constant in `New.ThetaTori.LatticeForm.HasShiftBound`, for a
family of degrees `B i` with translations `w i`. Suppose that some constant `D₀` serves every
`B i` with `w i`, and that whenever a constant `D` serves every `B i` with `w i`, the constant
`D * C` serves every `B i + B i` with `w i`. Then `C` serves every `B i` with `w i`. -/
lemma LatticeForm.HasShiftBound.of_doubling {ι : Sort*} (B : ι → LatticeForm L)
    (w : ι → torsionPoints L) (h_nonempty : ∃ D₀ : ℝ≥0, ∀ i : ι, (B i).HasShiftBound v (w i) D₀)
    (h_double : ∀ D : ℝ≥0, (∀ i : ι, (B i).HasShiftBound v (w i) D) →
      ∀ i : ι, (B i + B i).HasShiftBound v (w i) (D * C)) :
    ∀ i : ι, (B i).HasShiftBound v (w i) C := by
  obtain ⟨D₀, h₀⟩ := h_nonempty
  have toTau {A : LatticeForm L} {u : torsionPoints L} {D : ℝ≥0} (h : A.HasShiftBound v u D) :
      TauCeti.AppellHumbertData.HasShiftBound L v A u D :=
    TauCeti.AppellHumbertData.hasShiftBound_iff.mpr fun φ hφ _ ↦
      h φ (mem_sizes_iff_mem_thetaSizes.mpr hφ)
  -- An initial shift bound bounds each size, even when the lattice is not full.
  have fromTau {i : ι} {D : ℝ≥0}
      (h : TauCeti.AppellHumbertData.HasShiftBound L v (B i) (w i) D) :
      (B i).HasShiftBound v (w i) D := by
    intro φ hφ
    apply (TauCeti.AppellHumbertData.hasShiftBound_iff.mp h) φ (mem_sizes_iff_mem_thetaSizes.mp hφ)
    exact ⟨_, Set.forall_mem_range.mpr fun y ↦ NNReal.le_sqrt_iff_sq_le.mpr (h₀ i φ hφ y)⟩
  intro i
  apply fromTau
  exact TauCeti.AppellHumbertData.HasShiftBound.of_doubling (fun j ↦ (B j : V →L[ℝ] V →L[ℂ] ℂ)) w
    ⟨D₀, fun j ↦ toTau (h₀ j)⟩ (fun D hD j ↦ toTau (h_double D (fun k ↦ fromTau (hD k)) j)) i

omit [IsFullRankLattice L] in
/-- If `B` and `χ` satisfy `IsAmpleType`, then so do `n • B` and `χ ^ n` for `n ≠ 0`. -/
lemma IsAmpleType.nsmul (h_ample : IsAmpleType B χ) (hn : n ≠ 0) : IsAmpleType (n • B) (χ ^ n) := by
  obtain ⟨m, hm, hχm⟩ := h_ample.finite_order
  exact ⟨h_ample.isAppellHumbert.nsmul n, h_ample.isPosRiemann.nsmul hn, m, hm,
    fun l hl ↦ by rw [Pi.pow_apply, pow_right_comm, hχm l hl, one_pow]⟩

/-- The sup norm `B.thetaNorm v f` of a nonzero theta function `f` of type `(B, χ)` is positive. -/
lemma IsAmpleType.thetaNorm_pos (h_ample : IsAmpleType B χ) (hf : f ∈ B.thetaSpace χ)
    (h_ne : f ≠ 0) : 0 < B.thetaNorm v f := by
  -- Ample theta functions have bounded sizes, so the finite supremum agrees with Tau Ceti's
  -- extended supremum after coercion.
  have h_bdd : BddAbove (range (B.sizeAt v f)) := bddAbove_of_mem_sizes ⟨h_ample, hf⟩
  have h_norm : (B.thetaNorm v f : ENNReal) = TauCeti.AppellHumbertData.thetaNorm L v B f := by
    rw [LatticeForm.thetaNorm, ENNReal.coe_iSup h_bdd, sizeAt_eq_thetaSize,
      ← TauCeti.AppellHumbertData.thetaNorm_def]
  apply ENNReal.coe_pos.mp
  rw [h_norm]
  exact TauCeti.AppellHumbertData.thetaNorm_pos hf.1.continuous h_ne

/-- Given an Appell–Humbert datum `(B, χ)` with positive Riemann form on a full-rank lattice `L`,
theta functions `f` of Appell–Humbert type `(B', ζ)` and `g` of type `(B + -B', χ * ζ⁻¹)`, and a
vector `t` in `V` torsion modulo `L`, there is a vector `u` in `V` torsion modulo `L` such that
the product of translates `B'.thetaShift (u - t) f * (B + -B').thetaShift u g` is a theta
function of type `(B, χ)`. -/
lemma exists_torsion_thetaShift_mul_mem {ζ : V → ℂ} (hB : IsAppellHumbert B χ)
    (h_pos : IsPosRiemann B) (hζ : IsAppellHumbert B' ζ) (hf : f ∈ B'.thetaSpace ζ)
    (hg : g ∈ (B + -B').thetaSpace (χ * ζ⁻¹)) (t : torsionPoints L) :
    ∃ u : torsionPoints L,
      B'.thetaShift (u - t) f * (B + -B').thetaShift u g ∈ B.thetaSpace χ := by
  -- With `E`, `E'` the Riemann forms of `B`, `B'`, solve `E(u, ·) = E'(t, ·)`. If `r • t ∈ L`,
  -- then `r • u` lies in the dual lattice of `B`, so `u` is torsion.
  obtain ⟨u, hu⟩ := hB.toAppellHumbertData.exists_torsionPoint_riemannForm_eq
    (hB.isPositive_toAppellHumbertData h_pos).nondegenerate hζ.toAppellHumbertData t
  refine ⟨u, ?_⟩
  -- The exponents `E'(l, u - t)` and `E(l, u) - E'(l, u)` that twist the multipliers cancel.
  suffices B'.thetaShift (u - t) f * (B + -B').thetaShift u g ∈ (B' + (B + -B')).thetaSpace χ by
    rwa [show B' + (B + -B') = B by rw [add_left_comm, add_neg_cancel, add_zero]] at this
  refine (mul (hζ.thetaShift_mem hf (u - t)) ((hB.add hζ.neg).thetaShift_mem hg u)).imp_right
    fun h_per l hl z ↦ ?_
  rw [h_per l hl z]
  refine congrArg (· * _) (congrArg (· * _) ?_)
  have h_eq : B'.riemannForm l (↑u - ↑t) + (B + -B').riemannForm l ↑u = 0 := by
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, map_sub]
    rw [← hB.toAppellHumbertData_riemannForm, hu l, hζ.toAppellHumbertData_riemannForm]
    ring
  -- The opposite arguments give inverse phases, and the two factors of ζ cancel.
  simp only [Pi.mul_apply, Pi.inv_apply, RealComplexForm.riemannPhase,
    eq_neg_of_add_eq_zero_left h_eq, AddChar.map_neg_eq_inv, Circle.coe_inv]
  field_simp [hζ.ne_zero hl]

variable (x y) in
/-- Let `v : Valuation ℂ ℝ≥0` be a valuation on `ℂ`, let `(B, χ)`, `(B', ζ)`, and
`(B + -B', χ * ζ⁻¹)` satisfy `IsAmpleType`, and let `f ∈ B'.thetaSpace ζ` and
`g ∈ (B + -B').thetaSpace (χ * ζ⁻¹)`. If every theta function of type `(B, χ)` satisfies the bound
of `LatticeForm.HasShiftBound` with respect to `v` for `w` with constant `C`, then for all torsion
points `x` and `y`, the sizes `φ = B'.sizeAt v f` and `σ = (B + -B').sizeAt v g` satisfy
`φ x ^ 2 * σ y ^ 2 ≤ C * ((⨆ z, φ z * φ (z + w)) * iSup σ ^ 2)`. -/
private lemma sizeAt_sq_mul_sizeAt_sq_le {ζ : V → ℂ} (h_ample : IsAmpleType B χ)
    (h_ample_B' : IsAmpleType B' ζ) (h_ample' : IsAmpleType (B + -B') (χ * ζ⁻¹))
    (hf : f ∈ B'.thetaSpace ζ) (hg : g ∈ (B + -B').thetaSpace (χ * ζ⁻¹))
    (h_shift : ∀ h ∈ B.thetaSpace χ, ∀ z₀ : ↥(torsionPoints L),
      B.sizeAt v h z₀ ^ 2 ≤
        C * ⨆ z : ↥(torsionPoints L), B.sizeAt v h z * B.sizeAt v h (z + w)) :
    B'.sizeAt v f x ^ 2 * (B + -B').sizeAt v g y ^ 2 ≤
      C * ((⨆ z, B'.sizeAt v f z * B'.sizeAt v f (z + w)) *
        iSup ((B + -B').sizeAt v g) ^ 2) := by
  have hφ : B'.sizeAt v f ∈ B'.sizes v := IsSize.of_mem_thetaSpace h_ample_B' hf
  have hσ : (B + -B').sizeAt v g ∈ (B + -B').sizes v := ⟨h_ample', hg⟩
  set φ : torsionPoints L → ℝ≥0 := B'.sizeAt v f
  set σ : torsionPoints L → ℝ≥0 := (B + -B').sizeAt v g
  -- Choose translates of `f` and `g` whose product has type `(B, χ)`, apply `h_shift`, and bound
  -- the two factors of `σ` on the right by `iSup σ`.
  let t : torsionPoints L := y - x
  obtain ⟨u, h_mem⟩ := exists_torsion_thetaShift_mul_mem h_ample.isAppellHumbert
    h_ample.isPosRiemann h_ample_B'.isAppellHumbert hf hg t
  have h_size (z : torsionPoints L) :
      B.sizeAt v (B'.thetaShift (u - t) f * (B + -B').thetaShift u g) z =
        φ (z + (u - t)) * σ (z + u) := by
    rw [show B.sizeAt v = (B' + (B + -B')).sizeAt v by
      rw [← sub_eq_add_neg, add_sub_cancel], sizeAt_mul, Pi.mul_apply]
    exact congrArg₂ (· * ·) (h_ample_B'.sizeAt_thetaShift (u - t) z)
      (h_ample'.sizeAt_thetaShift u z)
  calc
    φ x ^ 2 * σ y ^ 2 = (φ (y - u + (u - t)) * σ (y - u + u)) ^ 2 := by
      dsimp only [t]
      rw [sub_add_sub_cancel, sub_add_cancel, sub_sub_cancel, mul_pow]
    _ ≤ C * ⨆ z, φ (z + (u - t)) * σ (z + u) * (φ (z + w + (u - t)) * σ (z + w + u)) := by
      simp only [← h_size]
      exact h_shift _ h_mem _
    _ ≤ C * ((⨆ z, φ z * φ (z + w)) * iSup σ ^ 2) := by
      gcongr
      refine ciSup_le' fun z ↦ ?_
      rw [mul_mul_mul_comm, add_right_comm z w, sq]
      gcongr
      exacts [le_iSup_of_mem_sizes (mul_shift_mem_sizes hφ hφ w) _, le_iSup_of_mem_sizes hσ _,
        le_iSup_of_mem_sizes hσ _]

/-- Let L be a lattice of full rank in the finite-dimensional complex space V, let (L, B, χ) satisfy
`New.ThetaTori.IsAmpleType`, and let the Riemann form of B − B' be positive. If the bound of
`New.ThetaTori.LatticeForm.HasShiftBound` for w with constant C holds for the sizes of all theta
functions of type (B, χ), then it holds in degree B'. -/
lemma LatticeForm.HasShiftBound.of_isPosRiemann_sub (h_ample : IsAmpleType B χ)
    (h_pos : IsPosRiemann (B + -B'))
    (h_shift : ∀ f ∈ B.thetaSpace χ, ∀ y : ↥(torsionPoints L),
      B.sizeAt v f y ^ 2 ≤
        C * ⨆ x : ↥(torsionPoints L), B.sizeAt v f x * B.sizeAt v f (x + w)) :
    B'.HasShiftBound v w C := by
  -- Let `φ` be the size of `f`, of degree `B'` and multiplier `ζ`, and `σ` the size of a nonzero
  -- `g` of degree `B - B'` and multiplier `χ / ζ`. Apply `sizeAt_sq_mul_sizeAt_sq_le`, take the
  -- sup over `s` on the left, and cancel `iSup σ ^ 2 > 0`.
  intro φ₀ hφ₀ x
  obtain @⟨ζ, f, h_ample_B', hf⟩ := hφ₀
  have h_ample' : IsAmpleType (B + -B') (χ * ζ⁻¹) := h_ample.add_neg h_ample_B' h_pos
  obtain ⟨g, hg, hg0⟩ := h_ample'.exists_mem_thetaSpace_ne_zero
  have hσ_pos : 0 < iSup ((B + -B').sizeAt v g) := h_ample'.thetaNorm_pos hg hg0
  set φ : torsionPoints L → ℝ≥0 := B'.sizeAt v f
  set σ : torsionPoints L → ℝ≥0 := (B + -B').sizeAt v g
  set S : ℝ≥0 := ⨆ z, φ z * φ (z + w)
  refine le_of_mul_le_mul_right ?_ (pow_pos hσ_pos 2)
  calc φ x ^ 2 * iSup σ ^ 2 = φ x ^ 2 * ⨆ s, σ s ^ 2 := by rw [iSup_pow]
    _ ≤ C * (S * iSup σ ^ 2) :=
      mul_iSup_le fun s ↦ sizeAt_sq_mul_sizeAt_sq_le x s h_ample h_ample_B' h_ample' hf hg h_shift
    _ = C * S * iSup σ ^ 2 := (mul_assoc C S _).symm

omit [IsFullRankLattice L] in
/-- Let (L, B, χ) satisfy `New.ThetaTori.IsAmpleType`. For every form A and all large enough m,
m ≠ 0 and the Riemann form of m • B − A is positive. -/
lemma IsAmpleType.eventually_isPosRiemann_smul_sub (h_ample : IsAmpleType B χ) (A : LatticeForm L) :
    ∀ᶠ m : ℕ in atTop, m ≠ 0 ∧ IsPosRiemann (m • B + -A) := by
  have hpos : B.HasPositiveRiemannForm :=
    ContinuousLinearMap.hasPositiveRiemannForm_iff.mpr fun u hu ↦ by
      simpa [ContinuousLinearMap.riemannForm_apply, riemannForm_def] using
        h_ample.isPosRiemann.riemannForm_pos u hu
  filter_upwards [hpos.eventually_nsmul_sub A] with m ⟨hm0, hm⟩
  exact ⟨hm0, ⟨fun u hu ↦ by
    simpa [ContinuousLinearMap.riemannForm_apply, riemannForm_def, sub_eq_add_neg] using
      ContinuousLinearMap.hasPositiveRiemannForm_iff.mp hm u hu⟩⟩

end New.ThetaTori

end
