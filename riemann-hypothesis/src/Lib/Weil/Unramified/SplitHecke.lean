module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import Aesop.BuiltinRules
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Adjoint
import TauCeti.LinearAlgebra.PolynomialFamily
public import Lib.Adelic.Hecke.ClassSums
public import Lib.Adelic.Unitary.Defs
import Lib.Adelic.Adeles.StrongApproximation
import Lib.Weil.Unramified.HeckeGL

/-!
# Hecke operators and Hecke polynomials at split places; spherical eigenvectors

Let `w` be a split finite place (`star w ≠ w`) with residue field of order `q`. Through
`New.ofSplitPlace`, the spherical Hecke operators of `GL_n(E_w)` act on representations of the
finite adelic unitary group `New.Gf`. A vector is spherical at `w` when it lies in
`New.sphericalAt`, that is, when it is fixed by the integral elements `New.maxCompactAt` supported
at `w` and `w̄`.

## Main definitions and results

* `New.exists_inf_trivialOn_le`: an open subgroup contains the integral points trivial at some
  finite set `S`, which avoids each `w, w̄` for which the subgroup contains `maxCompactAt n w`.
* `New.heckeSplit`: the operator `T_{w,j}` of the double coset `New.basicDoubleCoset` of
  `diag (ϖ 1_j, 1)`.
* `New.heckeSplit_star`: on vectors spherical at `w`, `T_{w̄,j}` is the action at `w` of the inverse
  double coset. Hence `New.heckeSplit_dual` (`ϖ T_{w̄,i} = T_{w,n-i}` on such vectors) and
  `New.heckeSplit_adjoint` (`T_{w̄,j}` is adjoint to `T_{w,j}` on spherical vectors, for a
  `G_f`-invariant pairing).
* `New.heckeSplit_comm`: the operators at two split places commute on vectors spherical at the
  first.
* `New.IsUnitary.le_span_joint_eigenvectors`: in a representation unitary for a form `B`
  (`B y y > 0` for `y ≠ 0`, `B (π g x) (π g y) = B x y`), a finite-dimensional stable space of
  spherical vectors is spanned by joint eigenvectors. `New.IsUnitary.le_span_hecke_eigenvectors` is
  the form for places given by a predicate.
* `New.heckePolyEval`, `New.heckePolyOp`: the Hecke polynomial `∑ (-X)^i q^(i choose 2) T_{w,i}`,
  where `i` runs from `0` to `n`, `q` is the order of the residue field at `w`, and
  `New.heckePolyOp` takes the `T_{w,i}` to be the operators `New.heckeSplit`, while
  `New.heckePolyEval` allows any coefficients `t i`.
* `New.HasHeckePolynomial`: vectors spherical at `w` (`New.sphericalAt`) on which this polynomial
  acts by given scalars.

Notions from other files:
* `New.levelSpace`: For a representation π of G, a subgroup K and a character χ of K, the submodule
  of vectors v with π(k)v = χ(k)v for all k in K.
* `New.heckeFun`: For a function f on G, the operator ∑ f(g)π(g), summed over representatives g of
  G/K.
* `New.stdLevel`: The subgroup K₀ = G_f ∩ GL_n(Ô) of the finite adelic unitary group.
* `New.Gf.supportedOn`: The subgroup of G_f of elements supported on S ∪ S̄, that is, with component
  1 at every place outside S ∪ S̄; `New.Gf.trivialOn`: those with component 1 at every place in S.
* `New.localIntGL`: For a finite place w of E, the subgroup GL_n(O_w) of GL_n(E_w) of matrices that,
  with their inverses, have entries in the local integers.

## Relation to the literature

Known; see `Lib.General.LinearAlgebra.IntegralLattices` for sources.
-/

@[expose] public section

namespace New

section SplitHecke

open Matrix NumberField Gf Set RingHom

variable {n A W W' E : Type*} [Fintype n] [DecidableEq n] [Field E] [NumberField E] [IsCMField E]
  [CommRing A] [AddCommGroup W] [Module A W] [AddCommGroup W'] [Module A W']
  {w u : FinPlace E} (π : Representation A (Gf E n) W) {π' : Representation A (Gf E n) W'} {v : W}

variable (n w) in
/-- The subgroup of K₀ of elements whose components away from w and w̄ are 1. -/
noncomputable abbrev maxCompactAt : Subgroup (Gf E n) := stdLevel E n ⊓ supportedOn n {w}

/-- At a split place the standard compact subgroup supported there is the image of
`GL_n(O_w)`. -/
lemma map_localIntGL_ofSplitPlace (hw : w.IsSplit) :
    (localIntGL n w).map (ofSplitPlace hw) = maxCompactAt n w := by
  have h_comap : (stdLevel E n).comap (ofSplitPlace hw) = localIntGL n w := by
    ext x
    exact ofSplitPlace_mem_stdLevel hw x
  rw [← h_comap, Subgroup.map_comap_eq, range_ofSplitPlace, inf_comm]

/-- The Hecke operator `T_{w,j}` at a split place `w`: the operator of the double coset of
`diag (ϖ 1_j, 1)` in `GL_n(E_w)`, acting through the embedding `ofSplitPlace hw` of `GL_n(E_w)` in
the finite adelic unitary group. -/
noncomputable def heckeSplit (hw : w.IsSplit) (j : ℕ) : Module.End A W :=
  heckeGL (π.comp (ofSplitPlace hw)) j

/-- `T_{w,j}` is the operator `New.heckeFun` of the indicator function of the double coset. -/
lemma heckeSplit_eq_heckeFun (hw : w.IsSplit) (j : ℕ) :
    heckeSplit π hw j =
      heckeFun (π.comp (ofSplitPlace hw)) (localIntGL n w) ((basicDoubleCoset n w j).indicator 1) :=
        rfl

/-- For a representation π of G_f, the vectors spherical at w: those fixed by all elements of K₀
whose components away from w and w̄ are 1. -/
noncomputable abbrev sphericalAt (w : FinPlace E) : Submodule A W := levelSpace π (maxCompactAt n w)

variable {π} {σ : A →+* A}

/-- The conjugate of a split place is split. -/
lemma FinPlace.IsSplit.star (hw : w.IsSplit) : (Star.star w).IsSplit := star_injective.ne hw

/-- The elements supported at `w, w̄` do not depend on which of the two places is named. -/
lemma Gf.supportedOn_star : supportedOn n {star w} = supportedOn n {w} := by aesop

/-- For a finite set S of places containing neither w nor w̄, every vector of π fixed by the
elements of K₀ with component 1 at all places of S is spherical at w. -/
lemma levelSpace_le_sphericalAt {S : Finset (FinPlace E)} (hw : w ∉ S) (hw' : star w ∉ S) :
    levelSpace π (stdLevel E n ⊓ trivialOn n S) ≤ sphericalAt π w := by
  exact levelSpace_anti (inf_le_inf_left _ (supportedOn_singleton_le_trivialOn
    (by simp [Set.conjClosure, hw, hw'])))

section SplitPlace

variable (hw : w.IsSplit)

/-- At a split place, spherical means fixed by `GL_n(O_w)` acting through `New.ofSplitPlace`. -/
lemma mem_sphericalAt_iff :
    v ∈ sphericalAt π w ↔ v ∈ levelSpace (π.comp (ofSplitPlace hw)) (localIntGL n w) := by
  simp [sphericalAt, ← map_localIntGL_ofSplitPlace hw, Subgroup.mem_map]

/-- A semilinear map `L` that intertwines, on `v`, the actions of the elements supported at
`w, w̄` intertwines the Hecke operators `T_{w,j}` on `v`. -/
lemma map_heckeSplit (j : ℕ) (L : W →ₛₗ[σ] W')
    (hL : ∀ g ∈ supportedOn n {w}, L (π g v) = π' g (L v) := by tauto) :
    L (heckeSplit π hw j v) = heckeSplit π' hw j (L v) := by
  -- The operator is a finite sum, with coefficients `0` or `1`, of elements supported at `w, w̄`.
  simp [heckeSplit, heckeGL, heckeFun_eq_sum_toFinset, map_indicator, hL]

/-- An element with component 1 at `w` (hence at `w̄`) commutes with `T_{w,j}` on every vector. -/
lemma heckeSplit_comm_of_trivialOn (j : ℕ) {g : Gf E n} (hg : g ∈ trivialOn n {w}) :
    π g (heckeSplit π hw j v) = heckeSplit π hw j (π g v) := by
  -- An element trivial at `w, w̄` commutes with every element supported there.
  refine map_heckeSplit hw j (π g) fun k hk ↦ ?_
  have h_comm : Commute k g := commute_supportedOn_trivialOn hk hg
  exact DFunLike.congr_fun (h_comm.symm.map π).eq v

/-! ### The operators on spherical vectors -/

/-- For a split place `w` and `g ∈ GL_n(E_w̄)`, the inverse of `(ofSplitPlace hw.star g).atPlace w`
lies in `basicDoubleCoset n w j` iff `g` lies in `basicDoubleCoset n (star w) j`. -/
private lemma inv_atPlace_ofSplitPlace_star_mem_basicDoubleCoset_iff (j : ℕ)
    (g : GL n (LocField (star w))) :
    ((ofSplitPlace hw.star g).atPlace w)⁻¹ ∈ basicDoubleCoset n w j ↔
      g ∈ basicDoubleCoset n (star w) j := by
  -- `((ofSplitPlace hw.star g).atPlace w)⁻¹` is the conjugate transpose of `g`, which keeps the
  -- three conditions. (`-coe_units_inv`: the inverse must stay on the unit for `map_inv` to move
  -- it inside.)
  simp [basicDoubleCoset, ← map_inv, atPlace_star (star_star _), -coe_units_inv,
    ← mapMatrix_apply, ← map_det]
  aesop

/-- The transport homomorphism `GL_n(E_w̄) →* GL_n(E_w)` sending a matrix embedded at `w̄` to its
component at `w`. -/
private noncomputable abbrev splitStarMap : GL n (LocField (star w)) →* GL n (LocField w) :=
  (atPlace w).comp (ofSplitPlace (n := n) hw.star)

/-- For a split place `w`, `splitStarMap hw : GL_n(E_w̄) →* GL_n(E_w)` is surjective, preserves
the maximal compact subgroup `localIntGL`, and satisfies
`ofSplitPlace hw.star g = ofSplitPlace hw (splitStarMap hw g)` for all `g`. -/
private lemma splitStarMap_surjective_and_eq :
    Function.Surjective (splitStarMap (n := n) hw) ∧
    (∀ g : GL n (LocField (star w)),
      splitStarMap (n := n) hw g ∈ localIntGL n w ↔ g ∈ localIntGL n (star w)) ∧
    ∀ g : GL n (LocField (star w)),
      ofSplitPlace hw.star g = ofSplitPlace hw (splitStarMap (n := n) hw g) := by
  refine ⟨fun g ↦ ?_, fun g ↦ ?_, fun g ↦ ?_⟩
  · -- `splitStarMap hw` is onto: the groups embedded at `w` and at `w̄` have the same image.
    obtain ⟨a, ha⟩ := (range_ofSplitPlace hw.star).ge
      (supportedOn_star.ge (ofSplitPlace_mem_supportedOn (n := n) hw g))
    exact ⟨a, by simp [splitStarMap, ha]⟩
  · -- `splitStarMap hw` matches the maximal compact subgroups.
    simp [splitStarMap, ← atPlace_star_mem_iff]
  · -- Both elements are supported at `w, w̄` with the same `w`-component.
    exact eq_of_supportedOn (supportedOn_star.le (ofSplitPlace_mem_supportedOn hw.star g))
      (ofSplitPlace_mem_supportedOn hw (splitStarMap hw g)) (by simp [splitStarMap])

/-- For `w` split and `v` spherical at `w`, the vector `T_{w̄,j} v` is the action on `v`, through
`GL_n(E_w)`, of the indicator function of the inverse of the double coset of `diag (ϖ 1_j, 1)`. -/
lemma heckeSplit_star (j : ℕ) (hv : v ∈ sphericalAt π w) :
    heckeSplit π hw.star j v =
      heckeFun (π.comp (ofSplitPlace hw)) (localIntGL n w)
        (fun g : GL n (LocField w) ↦ (basicDoubleCoset n w j).indicator 1 g⁻¹) v := by
  -- Transport the operator along `φ : GL_n(E_w̄) → G_f → GL_n(E_w)`, which by `atPlace_star` is
  -- the conjugate transpose inverse; `heckeFun_comp` asks for the facts below.
  let φ : GL n (LocField (star w)) →* GL n (LocField w) := splitStarMap hw
  obtain ⟨h_surj, h_level, h_eq⟩ :
      Function.Surjective φ ∧
      (∀ g : GL n (LocField (star w)), φ g ∈ localIntGL n w ↔ g ∈ localIntGL n (star w)) ∧
      ∀ g : GL n (LocField (star w)), ofSplitPlace hw.star g = ofSplitPlace hw (φ g) :=
    splitStarMap_surjective_and_eq hw
  have h_right_inv := indicator_basicDoubleCoset_mul_inv (A := A) (n := n) (w := w) j
  have h_finite := (isHeckeFunction_basicDoubleCoset (A := A) (n := n) (w := star w) j).1
  -- The conditions defining `basicDoubleCoset` are stable under the conjugate transpose.
  have h_fun (g : GL n (LocField (star w))) :
      (basicDoubleCoset n (star w) j).indicator (1 : GL n (LocField (star w)) → A) g =
        (basicDoubleCoset n w j).indicator 1 (φ g)⁻¹ :=
    Set.indicator_eq_indicator
      (inv_atPlace_ofSplitPlace_star_mem_basicDoubleCoset_iff hw j g).symm rfl
  rw [heckeSplit_eq_heckeFun]
  exact heckeFun_comp φ h_right_inv ((mem_sphericalAt_iff hw).mp hv) h_finite h_surj h_level
    (fun g ↦ congrArg (π · v) (h_eq g)) h_fun

/-- For a uniformiser `ϖ` of `E_w`, `n = i + j` and `v` spherical at the split place `w`: applying
`T_{w̄,i}` and then the scalar matrix `ϖ` embedded at `w` gives `T_{w,j} v`. -/
lemma heckeSplit_dual (i j : ℕ) (hv : v ∈ sphericalAt π w) {ϖ : (LocField w)ˣ}
    (hϖ : Valued.v ϖ.val = WithZero.exp (-1)) (hn : Fintype.card n = i + j) :
    π (ofSplitPlace hw (GeneralLinearGroup.scalar n ϖ)) (heckeSplit π hw.star i v) =
      heckeSplit π hw j v := by
  rw [heckeSplit_star hw i hv]
  exact heckeGL_dual ((mem_sphericalAt_iff hw).mp hv) hϖ hn

/-- On a spherical vector, `T_{w,j}` commutes with every element that is integral at `w`. -/
lemma heckeSplit_comm_of_atPlace_mem (j : ℕ) (hv : v ∈ sphericalAt π w) {g : Gf E n}
    (hg : g.atPlace w ∈ localIntGL n w) :
    heckeSplit π hw j (π g v) = π g (heckeSplit π hw j v) := by
  -- Write `g = g / k * k` with `k = ofSplitPlace hw (g.atPlace w)`, so that `g / k` is trivial at
  -- `w`. Then `k` fixes both `v` and `heckeSplit π hw j v`, and `g / k` commutes with the operator.
  set k : Gf E n := ofSplitPlace hw (g.atPlace w) with hk
  have h_sph : v ∈ levelSpace (π.comp (ofSplitPlace hw)) (localIntGL n w) :=
    (mem_sphericalAt_iff hw).mp hv
  have h_off : g / k ∈ trivialOn n {w} := by simp [trivialOn, hk]
  have h_fix : π k v = v := by simpa using mem_levelSpace.mp h_sph ⟨_, hg⟩
  have h_T_sph : heckeSplit π hw j v ∈ levelSpace (π.comp (ofSplitPlace hw)) (localIntGL n w) := by
    rw [heckeSplit_eq_heckeFun]
    exact (isHeckeFunction_basicDoubleCoset j).heckeFun_mem h_sph
  have h_fix_T : π k (heckeSplit π hw j v) = heckeSplit π hw j v := by
    simpa using mem_levelSpace.mp h_T_sph ⟨g.atPlace w, hg⟩
  have h_g (x : W) : π g x = π (g / k) (π k x) := by
    rw [← mul_apply_eq_comp (π (g / k)) (π k), ← map_mul, div_mul_cancel]
  calc heckeSplit π hw j (π g v) = heckeSplit π hw j (π (g / k) v) := by rw [h_g, h_fix]
    _ = π (g / k) (heckeSplit π hw j v) := (heckeSplit_comm_of_trivialOn hw j h_off).symm
    _ = π g (heckeSplit π hw j v) := by rw [h_g, h_fix_T]

/-- The adjoint of `T_{w,j}` is `T_{w̄,j}`. Let `w` be split, let `v` and `v'` be spherical at `w`
for `π` and `π'`, and let `B` be an invariant pairing of `π` with `π'`, `σ`-semilinear in the first
variable. Then `B (T_{w,j} v) v' = B v (T_{w̄,j} v')`. -/
lemma heckeSplit_adjoint (j : ℕ) {Z : Type*} [AddCommMonoid Z] [Module A Z]
    (B : W →ₛₗ[σ] W' →ₗ[A] Z) {v' : W'} (hv : v ∈ sphericalAt π w) (hv' : v' ∈ sphericalAt π' w)
    (hB : ∀ (g : Gf E n) (x : W) (y : W'), B (π g x) (π' g y) = B x y) :
    B (heckeSplit π hw j v) v' = B v (heckeSplit π' hw.star j v') := by
  -- The adjoint is the action at `w` of the inverse double coset, which is `T_{w̄,j}` by
  -- `heckeSplit_star`.
  have h_adj : B (heckeSplit π hw j v) v' = B v (heckeFun (π'.comp (ofSplitPlace hw))
    (localIntGL n w) (fun g ↦ σ ((basicDoubleCoset n w j).indicator 1 g⁻¹)) v') :=
    ((isHeckeFunction_basicDoubleCoset j).heckeFun_adjoint B ((mem_sphericalAt_iff hw).mp hv)
      (fun g ↦ hB (ofSplitPlace hw g)) ((mem_sphericalAt_iff hw).mp hv')).right
  -- `σ` fixes the values `0` and `1` of the indicator function.
  rw [heckeSplit_star hw j hv']
  simpa only [map_indicator, Function.comp_def, Pi.one_apply, map_one, Pi.one_def] using h_adj

/-- Let w be split, K a subgroup of K₀ and χ a character of K. If v is spherical at w and of
level (K, χ), then T_{w,j} v is of level (K, χ). -/
lemma heckeSplit_mem_levelSpace (j : ℕ) (hv : v ∈ sphericalAt π w) {K : Subgroup (Gf E n)}
    {χ : K →* A} (hK : K ≤ stdLevel E n) (hv_eigen : v ∈ levelSpace π K χ) :
    heckeSplit π hw j v ∈ levelSpace π K χ := by
  -- Elements of `K` are integral at `w`, so on `v` they commute with the operator.
  refine mem_levelSpace.mpr fun k ↦ ?_
  have hk_int : (k : Gf E n).atPlace w ∈ localIntGL n w := mem_stdLevel_iff.mp (hK k.prop) w
  calc π k (heckeSplit π hw j v) = heckeSplit π hw j (π k v) :=
        (heckeSplit_comm_of_atPlace_mem hw j hv hk_int).symm
    _ = χ k • heckeSplit π hw j v := by rw [mem_levelSpace.mp hv_eigen k, map_smul]

end SplitPlace

/-- Hecke operators at split places `w` and `u` commute on a vector `v` spherical at `w`:
`T_{w,i} T_{u,j} v = T_{u,j} T_{w,i} v`. When `u` is `w` or `w̄`, sphericity at `w` gives the
commutativity of the spherical Hecke algebra at `w`; otherwise the operators act at disjoint
pairs of places and commute on all vectors. -/
lemma heckeSplit_comm (hw : w.IsSplit) (hu : u.IsSplit) (i j : ℕ) (hv : v ∈ sphericalAt π w) :
    heckeSplit π hw i (heckeSplit π hu j v) = heckeSplit π hu j (heckeSplit π hw i v) := by
  have h_sph : v ∈ levelSpace (π.comp (ofSplitPlace hw)) (localIntGL n w) :=
    (mem_sphericalAt_iff hw).mp hv
  rcases em (w = u ∨ star w = u) with (rfl | rfl) | _
  · -- same place: Gelfand's trick (`IsHeckeFunction.heckeFun_comm`: bi-invariant functions commute)
    rw [heckeSplit_eq_heckeFun π hw i, heckeSplit_eq_heckeFun π hu j]
    exact (isHeckeFunction_basicDoubleCoset i).heckeFun_comm (isHeckeFunction_basicDoubleCoset j)
      h_sph
  · -- conjugate places: on vectors spherical at `w`, `T_{w̄,j}` is the action at `w` of the inverse
    -- double coset (`heckeSplit_star`), which is again bi-invariant, so Gelfand's trick applies
    have h_Tv_sph : heckeSplit π hw i v ∈ sphericalAt π w :=
      heckeSplit_mem_levelSpace hw i hv inf_le_left hv
    rw [heckeSplit_star hw j h_Tv_sph, heckeSplit_star hw j hv, heckeSplit_eq_heckeFun π hw i]
    exact (isHeckeFunction_basicDoubleCoset i).heckeFun_comm
      ((isHeckeFunction_basicDoubleCoset j).dual (RingHom.id A))
      h_sph
  · -- different pairs of places: elements supported at `u, ū` are trivial at `w`, so commute with
    -- `T_{w,i}` (`heckeSplit_comm_of_trivialOn`)
    refine map_heckeSplit hu j (heckeSplit π hw i) fun g _ ↦ ?_
    have h_triv : g ∈ trivialOn n {w} := by simp_all [trivialOn]
    exact (heckeSplit_comm_of_trivialOn hw i h_triv).symm

/-! ### Joint eigenvectors in a unitary representation -/

open ComplexOrder in
/-- Spectral theorem for spherical Hecke operators. Let `π` be a unitary representation of the
finite adelic unitary group and `S` a set of split places stable under conjugation. Let `U` be a
finite-dimensional subspace, spherical at every `w ∈ S` and stable under every `T_{w,j}` with
`w ∈ S`. Then `U` lies in the span of its vectors `x` that are eigenvectors of all these `T_{w,j}`
at once; `c w j` is the eigenvalue. -/
lemma IsUnitary.le_span_joint_eigenvectors [Module ℂ W] {π : Representation ℂ (Gf E n) W}
    {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} (hB : IsUnitary π B) {S : Set (FinPlace E)}
    (h_split : ∀ w ∈ S, w.IsSplit) (h_star : ∀ w ∈ S, star w ∈ S)
    {U : Submodule ℂ W} [Module.Finite ℂ U] (hU : ∀ w ∈ S, U ≤ sphericalAt π w)
    (h_stable : ∀ w (hw : w ∈ S) (j : ℕ), ∀ x ∈ U, heckeSplit π (h_split w hw) j x ∈ U) :
    U ≤ Submodule.span ℂ {x ∈ U | ∃ c : FinPlace E → ℕ → ℂ,
      ∀ w (hw : w ∈ S) (j : ℕ), heckeSplit π (h_split w hw) j x = c w j • x} := by
  -- Apply the spectral theorem for commuting normal operators, with `T_{w̄,j}` adjoint to
  -- `T_{w,j}`.
  classical
  let T (i : S × ℕ) : Module.End ℂ W := heckeSplit π (h_split i.1 i.1.property) i.2
  let T' (i : S × ℕ) : Module.End ℂ W := heckeSplit π (h_split _ (h_star i.1 i.1.property)) i.2
  have h_span := TauCeti.iSup_inf_iInf_eigenspace_of_adjoint_of_invariant (B := B) T T' U
    (fun i ↦ h_stable _ i.1.property i.2)
    (fun i ↦ h_stable _ (h_star _ i.1.property) i.2)
    (fun y _ hy ↦ by_contra fun hy_ne ↦ (hB.pos y hy_ne).ne' hy)
    (fun i y hy z hz ↦
      heckeSplit_adjoint (h_split _ i.1.property) i.2 B (hU _ i.1.property hy)
        (hU _ i.1.property hz) hB.map_map_eq)
    (fun i j x hx ↦ heckeSplit_comm _ _ i.2 j.2 (hU _ i.1.property hx))
    (fun i x hx ↦ heckeSplit_comm _ _ i.2 i.2 (hU _ i.1.property hx))
  refine h_span.ge.trans (iSup_le fun χ x ⟨hxU, hxχ⟩ ↦ ?_)
  refine Submodule.subset_span ⟨hxU, fun w j ↦ if hw : w ∈ S then χ (⟨w, hw⟩, j) else 0,
    fun w hw j ↦ ?_⟩
  simpa [T, hw, Module.End.mem_eigenspace_iff] using (Submodule.mem_iInf _).1 hxχ (⟨w, hw⟩, j)

/-- For a complex representation `π` of `Gf E n` that is unitary for the form `B`, let `p` be a set
of split finite places closed under conjugation `star`. Let `U` be a finite-dimensional subspace
that is spherical at every place in `p` and stable under every Hecke operator `heckeSplit π _ j` at
those places. Then `U` is spanned by its vectors that are simultaneous eigenvectors of all these
operators, with eigenvalues indexed by pairs of a place satisfying `p` and a degree `j` (a version
of `IsUnitary.le_span_joint_eigenvectors`). -/
lemma IsUnitary.le_span_hecke_eigenvectors [Module ℂ W] {π : Representation ℂ (Gf E n) W}
    {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ} (hB : IsUnitary π B) {p : FinPlace E → Prop}
    (hp : ∀ w : FinPlace E, p w → w.IsSplit ∧ p (star w))
    {U : Submodule ℂ W} [Module.Finite ℂ U] (hU : ∀ w : FinPlace E, p w → U ≤ sphericalAt π w)
    (h_stable : ∀ (w : FinPlace E) (hw : p w) (j : ℕ),
      ∀ x ∈ U, heckeSplit π (hp w hw).left j x ∈ U) :
    U ≤ Submodule.span ℂ {x ∈ U | ∃ c : Subtype p × ℕ → ℂ,
      ∀ i : Subtype p × ℕ, heckeSplit π (hp i.fst i.fst.property).left i.snd x = c i • x} := by
  refine (hB.le_span_joint_eigenvectors (S := {w | p w}) (fun w hw ↦ (hp w hw).left)
    (fun w hw ↦ (hp w hw).right) hU h_stable).trans (Submodule.span_mono ?_)
  rintro x ⟨hx, c, hc⟩
  exact ⟨hx, fun (w, j) ↦ c w j, fun (w, j) ↦ hc w w.property j⟩

end SplitHecke

section OpenSubgroups

open Gf

variable {E n : Type} [Field E] [CMType E] [Fintype n] [DecidableEq n]

/-- For an open subgroup `H` of the finite adelic unitary group there is a finite set `S` of places
such that `H` contains all integral points (`stdLevel E n`) that are trivial at `S`: the compact
set `stdLevel \ H` is covered by the open sets `{g | g.atPlace w ≠ 1}`, and a finite subcover
gives `S`; the caller takes a minimal such `S`. -/
private lemma exists_finset_inf_trivialOn_le {H : Subgroup (Gf E n)} (hH : H.IsOpen) :
    ∃ S : Finset (FinPlace E), stdLevel E n ⊓ trivialOn n S ≤ H := by
  have h_cover : (stdLevel E n : Set (Gf E n)) \ H ⊆ ⋃ w : FinPlace E, {g | g.atPlace w ≠ 1} := by
    intro g hg
    have hg_ne : g ≠ 1 := (H.one_mem.ne_of_notMem hg.right).symm
    simpa using mt Gf.ext hg_ne
  obtain ⟨S, hS⟩ := (isCompact_stdLevel.diff hH).elim_finite_subcover _
    (fun w ↦ isOpen_ne_fun (continuous_atPlace w) continuous_const) h_cover
  refine ⟨S, fun g ⟨hg, hoff⟩ ↦ by_contra fun hgH ↦ ?_⟩
  simpa +contextual [mem_trivialOn.1 hoff] using hS ⟨hg, hgH⟩

/-- For an open subgroup `H` of the finite adelic unitary group there is a finite set `S` of
places such that (a) neither `w` nor its conjugate is in `S` when `H` contains `maxCompactAt n w`,
the integral points supported at `w, w̄`, and (b) `H` contains all integral points (`stdLevel E n`)
that are trivial at `S`. -/
lemma exists_inf_trivialOn_le {H : Subgroup (Gf E n)} (hH : H.IsOpen) :
    ∃ S : Finset (FinPlace E), (∀ w : FinPlace E, maxCompactAt n w ≤ H → w ∉ S ∧ star w ∉ S) ∧
      stdLevel E n ⊓ trivialOn n S ≤ H := by
  classical
  -- Take a minimal finite `S` with `stdLevel ⊓ trivialOn S ≤ H`.
  have hex := exists_finset_inf_trivialOn_le hH
  obtain ⟨S, hS, hmin⟩ := exists_minimal_of_wellFoundedLT _ hex
  refine ⟨S, fun w hw ↦ ?_, hS⟩
  -- If `maxCompactAt n w ≤ H`, the places `w, w̄` can be dropped from `S`: write `g = a * b` with
  -- `a` supported at `w, w̄` and `b` trivial there; `a ∈ maxCompactAt n w`, and `b` is trivial on
  -- all of `S`.
  have hdrop : stdLevel E n ⊓ trivialOn n (S \ {w, star w} : Finset _) ≤ H := by
    rintro g ⟨hg, hoff⟩
    obtain ⟨a, ha, b, _, rfl, hab⟩ := exists_supportedOn_mul_trivialOn {w} g
    obtain ⟨ha_int, hb_int⟩ : a ∈ stdLevel E n ∧ b ∈ stdLevel E n := hab hg
    refine mul_mem (hw ⟨ha_int, ha⟩) (hS ⟨hb_int, mem_trivialOn.2 fun u _ ↦ ?_⟩)
    have hoff_u : u ∈ (↑(S \ {w, star w}) : Set (FinPlace E)) → (a * b).atPlace u = 1 :=
      mem_trivialOn.1 hoff u
    grind [mem_trivialOn, mem_supportedOn, atPlace_star_eq_one_iff, star_star]
  have hsub : S ⊆ S \ {w, star w} := hmin hdrop Finset.sdiff_subset
  grind

/-- An open subgroup `K` of the finite adelic group contains `maxCompactAt n v`, the integral
elements supported at `v` and its conjugate, for almost all places `v`. -/
lemma eventually_maxCompactAt_le {K : Subgroup (Gf E n)} (hK : K.IsOpen) :
    ∀ᶠ v : FinPlace E in Filter.cofinite, maxCompactAt n v ≤ K := by
  obtain ⟨S, -, hS⟩ := exists_inf_trivialOn_le hK
  filter_upwards [S.finite_toSet.conjClosure.eventually_cofinite_notMem] with v hv
  exact (inf_le_inf_left _ (supportedOn_singleton_le_trivialOn hv)).trans hS

end OpenSubgroups


/-! ## The Hecke polynomial at a split place -/

section HeckePolynomial

variable (n : Type*)
  {W E : Type*} [Fintype n] [DecidableEq n] [AddCommGroup W] [Module ℂ W] [Field E] [NumberField E]
  [NumberField.IsCMField E] (π : Representation ℂ (Gf E n) W) (w : FinPlace E)

/-- For a sequence t_i in a complex vector space and X ∈ ℂ, the sum ∑_{i=0}^{n} (−X)^i
q^{binom(i,2)} t_i, with q the order of the residue field at w and n the number of elements of the
index type `n`. -/
noncomputable def heckePolyEval (t : ℕ → W) (X : ℂ) : W :=
  ∑ i ∈ Finset.range (Fintype.card n + 1), ((-X) ^ i * w.q ^ i.choose 2) • t i

variable {n w} (hw : star w ≠ w)

/-- The Hecke polynomial at `w` as a family of operators on `π`: the function sending `X : ℂ` to
`∑ i ≤ n, (-X)^i q^(i choose 2) T_{w,i}`, with `n` the rank and `q` the order of the residue
field at `w`. Here `hw` is a proof that `star w ≠ w`. -/
noncomputable def heckePolyOp : ℂ → Module.End ℂ W := heckePolyEval n w (heckeSplit π hw)

lemma heckePolyOp_apply (X : ℂ) (y : W) :
    heckePolyOp π hw X y =
      ∑ i ∈ Finset.range (Fintype.card n + 1),
        ((-X) ^ i * w.q ^ i.choose 2) • heckeSplit π hw i y := by
  simp [heckePolyOp, heckePolyEval]

/-- The vector y is spherical at w (`New.sphericalAt`), that is, fixed by the elements of the
maximal compact subgroup whose components away from w and w̄ are 1. Moreover, the Hecke polynomial
`New.heckePolyOp` at each T ∈ ℂ acts on y by p(T). -/
def HasHeckePolynomial (p : ℂ → ℂ) (y : W) : Prop :=
  y ∈ sphericalAt π w ∧ ∀ T : ℂ, heckePolyOp π hw T y = p T • y

end HeckePolynomial

/-!
## Spherical eigenvectors and adjoints of the Hecke polynomial

Eigenvectors of the `T_{w,i}` and of the Hecke polynomial, equivariant maps and adjoints.
-/

section SphericalHecke

open Finset PowerSeries Polynomial NumberField

variable {E n W W' : Type} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {π : Representation ℂ (Gf E n) W} {w : FinPlace E} {p : ℂ → ℂ} {y : W}
  {π' : Representation ℂ (Gf E n) W'} {hw : star w ≠ w} {σ : ℂ →+* ℂ} (L : W →ₛₗ[σ] W')

/-- A spherical vector on which each `T_i` acts by `t i` is an eigenvector of the Hecke polynomial,
with eigenvalue the polynomial made from the `t i`. -/
theorem hasHeckePolynomial_of_heckeSplit (hy : y ∈ sphericalAt π w) {t : ℕ → ℂ}
    (h : ∀ i : ℕ, heckeSplit π hw i y = t i • y) :
    HasHeckePolynomial π hw (heckePolyEval n w t) y := by
  change y ∈ sphericalAt π w ∧ ∀ T : ℂ, heckePolyOp π hw T y = heckePolyEval n w t T • y
  refine ⟨hy, fun T ↦ ?_⟩
  -- termwise, `T_i` acts on `y` by `t i`
  calc heckePolyOp π hw T y
      = ∑ i ∈ range (Fintype.card n + 1), ((-T) ^ i * w.q ^ i.choose 2) • heckeSplit π hw i y :=
        heckePolyOp_apply π hw T y
    _ = heckePolyEval n w t T • y := by simp [heckePolyEval, h, sum_smul, mul_smul]

/-- A `σ`-semilinear map that is equivariant on `y` for the elements supported above `w` and
`star w` carries the Hecke polynomial at `T` to the Hecke polynomial at `σ T`. -/
theorem map_heckePolyOp (T : ℂ)
    (hL : ∀ g ∈ Gf.supportedOn n {w}, L (π g y) = π' g (L y)) :
    L (heckePolyOp π hw T y) = heckePolyOp π' hw (σ T) (L y) := by
  -- termwise: `L` commutes with each `T_{w,i}` (`map_heckeSplit`)
  simp [heckePolyOp_apply, fun i : ℕ ↦ map_heckeSplit hw i L hL]

/-- Let w be split and B a G_f-invariant pairing of π and π', σ-semilinear in the first
variable. On vectors spherical at w, the adjoint of the Hecke polynomial H_w(X) is
H_{w̄}(σX): B(H_w(X)y, z) = B(y, H_{w̄}(σX)z). -/
theorem heckePolyOp_adjoint (hw : w.IsSplit) {Z : Type*} [AddCommGroup Z] [Module ℂ Z] {z : W'}
    (B : W →ₛₗ[σ] W' →ₗ[ℂ] Z) (hy : y ∈ sphericalAt π w) (hz : z ∈ sphericalAt π' w)
    (hB : ∀ (g : Gf E n) (x : W) (y' : W'), B (π g x) (π' g y') = B x y') (X : ℂ) :
    B (heckePolyOp π hw X y) z = B y (heckePolyOp π' hw.star (σ X) z) := by
  -- termwise: the adjoint of `T_{w,i}` is `T_{w̄,i}` (`heckeSplit_adjoint`)
  simp [heckePolyOp_apply, ← heckeSplit_adjoint hw _ B hy hz hB]

/-- The Hecke polynomial operators `H_w(X)` and `H_u(Y)` at two split places `w` and `u` commute on
a vector `y` spherical at `w`: `H_w(X) (H_u(Y) y) = H_u(Y) (H_w(X) y)`. The places may be equal or
conjugate. -/
theorem heckePolyOp_comm {u : FinPlace E} (hw : w.IsSplit) (hu : u.IsSplit) (X Y : ℂ)
    (hy : y ∈ sphericalAt π w) :
    heckePolyOp π hw X (heckePolyOp π hu Y y) = heckePolyOp π hu Y (heckePolyOp π hw X y) := by
  -- Both sides are double sums of products of Hecke operators at `w` and `u`, which commute on
  -- `y` since it is spherical at `w` (`heckeSplit_comm`).
  simpa [heckePolyOp_apply, Finset.smul_sum, smul_smul, heckeSplit_comm hw hu _ _ hy,
    mul_comm] using Finset.sum_comm

/-- If `∑_{i ∈ t} U ^ i • b i = Q(U) • ∑_{i ∈ s} U ^ i • a i` for all complex `U`, with `Q(0) = 1`,
then for each `r ∈ s`, `a r` is the coefficient of `X ^ r` in the power series
`Q⁻¹ * ∑_{i ∈ t} X ^ i • b i`. -/
lemma sum_coeff_invOfUnit_smul_eq {R V : Type*} [CommRing R] [Algebra R ℂ] [AddCommGroup V]
    [Module ℂ V] {a b : ℕ → V} {s t : Finset ℕ} {r : ℕ} {Q : R[X]} (hQ : Q.coeff 0 = 1) (hr : r ∈ s)
    (h_rel : ∀ U : ℂ, ∑ i ∈ t, U ^ i • b i = Q.aeval U • ∑ i ∈ s, U ^ i • a i) :
    ∑ i ∈ t,
      algebraMap R ℂ (PowerSeries.coeff r (invOfUnit Q 1 * PowerSeries.X ^ i)) • b i = a r := by
  -- Test with a linear form `f`: the relation becomes an identity of complex polynomials.
  refine Module.eval_apply_injective ℂ (LinearMap.ext fun f ↦ ?_)
  have h_poly : (∑ i ∈ t, f (b i) • .X ^ i : Polynomial ℂ) =
      Q.map (algebraMap R ℂ) * ∑ i ∈ s, f (a i) • .X ^ i := Polynomial.funext fun U ↦ by
    simpa [Polynomial.eval_finsetSum, mul_comm] using congrArg f (h_rel U)
  -- Multiply by the inverse of `Q` as a power series and read the coefficient of `X ^ r`.
  have h_inv : map (algebraMap R ℂ) (invOfUnit Q 1) * map (algebraMap R ℂ) (Q : R⟦X⟧) = 1 := by
    rw [← map_mul, invOfUnit_mul (Q : R⟦X⟧) 1 (hQ), map_one]
  -- The coefficient of `X ^ r` in `Q⁻¹ * X ^ i`, summed against `f (b i)`, is `f (a r)`.
  have h_eq : ∑ i ∈ t,
      algebraMap R ℂ (PowerSeries.coeff r (invOfUnit Q 1 * PowerSeries.X ^ i)) * f (b i) =
        f (a r) :=
    calc _ = PowerSeries.coeff r (map (algebraMap R ℂ) (invOfUnit Q 1) *
          coeToPowerSeries.ringHom (∑ i ∈ t, f (b i) • .X ^ i : Polynomial ℂ)) := by
          simp [mul_sum, mul_comm (f _), ← PowerSeries.coeff_map]
      _ = PowerSeries.coeff r (map (algebraMap R ℂ) (invOfUnit Q 1) *
          coeToPowerSeries.ringHom (Q.map (algebraMap R ℂ) * ∑ i ∈ s, f (a i) • .X ^ i)) := by
          rw [h_poly]
      _ = f (a r) := by simp [← mul_assoc, h_inv, hr]
  simpa [Algebra.smul_def] using h_eq

/-- Let `π` be a complex representation of the finite adelic unitary group `Gf E n` on `W`, and let
`w` be a finite place of the CM field `E` that is split, so `star w ≠ w` (witnessed by `hw`). If a
ℂ-linear subspace `N` of the endomorphisms of `W` contains the Hecke polynomial operator
`heckePolyOp π hw X = ∑ i ≤ n, (-X)^i q^(i choose 2) T_{w,i}` at the integers `X = 0, …, n`,
then `N` contains the Hecke operator `heckeSplit π hw i` (that is, `T_{w,i}`) for every `i`. -/
theorem heckeSplit_mem_of_heckePolyOp (N : Submodule ℂ (Module.End ℂ W))
    (hN_mem : ∀ j : Fin (Fintype.card n + 1), heckePolyOp π hw (j : ℕ) ∈ N) (i : ℕ) :
    heckeSplit π hw i ∈ N := by
  by_cases hi : i ∈ range (Fintype.card n + 1)
  · -- Evaluate at 0, …, n and interpolate the coefficients at the distinct points 0, …, −n.
    have h_coeff : (w.q ^ i.choose 2 : ℂ) • heckeSplit π hw i ∈ N := by
      apply TauCeti.mem_of_forall_sum_range_pow_smul_mem N
        (x := fun j : Fin (Fintype.card n + 1) ↦ -(j.val : ℂ))
        (neg_injective.comp (Nat.cast_injective.comp Fin.val_injective)) _ (Finset.mem_range.mp hi)
      intro j
      simpa [heckePolyOp, heckePolyEval, mul_smul] using hN_mem j
    exact (N.smul_mem_iff (by simp [w.q_bounds] : (w.q ^ i.choose 2 : ℂ) ≠ 0)).1 h_coeff
  · -- for `i > card n` the double coset `basicDoubleCoset` is empty and the operator is zero
    have h_gt : Fintype.card n < i := by simpa [Nat.add_one_le_iff] using hi
    have h_empty : basicDoubleCoset n w i = ∅ :=
      Set.eq_empty_of_forall_notMem fun g hg ↦ (le_card_of_mem_basicDoubleCoset hg).not_gt h_gt
    simp [heckeSplit_eq_heckeFun, h_empty, heckeFun]

/-- The eigenvalue `p` of the Hecke polynomial determines eigenvalues `t i` of the operators `T_i`,
the same for all spherical eigenvectors. -/
theorem exists_heckeSplit_eq_smul (p : ℂ → ℂ) :
    ∃ t : ℕ → ℂ, ∀ y : W, HasHeckePolynomial π hw p y → ∀ i : ℕ, heckeSplit π hw i y = t i • y := by
  -- `N`: the operators that act by a single scalar on all `y` with `HasHeckePolynomial π hw p y`
  let N : Submodule ℂ (Module.End ℂ W) :=
    { carrier := {A | ∃ c : ℂ, ∀ y, HasHeckePolynomial π hw p y → A y = c • y}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨c, hc⟩ ⟨d, hd⟩ ↦ ⟨c + d, by simp +contextual [hc, hd, add_smul]⟩
      smul_mem' := fun a _ ⟨c, hc⟩ ↦ ⟨a * c, by simp +contextual [hc, mul_smul]⟩ }
  choose t ht using heckeSplit_mem_of_heckePolyOp N fun j ↦ ⟨p (j : ℕ), fun _ hy ↦ hy.2 (j : ℕ)⟩
  exact ⟨t, fun y hy i ↦ ht i y hy⟩

end SphericalHecke

end New
