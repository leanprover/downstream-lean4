module

public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.Algebra.Polynomial.Module.FiniteDimensional
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
public import Lib.General.Groups.BesselGroups
public import Lib.General.Groups.CharacterTheory
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Mackey
import TauCeti.LinearAlgebra.Charpoly.Quotient
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Adjunction
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius

/-!
# Hall algebra of class functions: induction product, Mackey formula, Frobenius reciprocity

`New.Hall k` is the space of complex-valued functions on similarity classes of square matrices of
all sizes over a field `k`. For finite `k` it is a commutative ℂ-algebra in which the constant
function `New.Hall.constOne` is invertible. From here on `k` is finite. Let δ denote the block
average `New.Hall.blockAverage` over block triangular matrices. Then δ is multiplicative (Mackey's
formula) and adjoint to the induction product. This yields the adjoint `New.Hall.skew` of
multiplication, a derivation for cuspidal functions, and Frobenius reciprocity along parabolic
subgroups.

## Main definitions and results

* `New.Hall k`: complex-valued functions on `New.SimClass k`. The product is
  `(f * h) g = ∑ W, f (g | W) * h (g | V / W)` over stable `W` (a `finsum`), and `1` is the
  indicator of size `0`. The constant function with value `1` is `New.Hall.constOne`.
* `New.Hall.blockAverage`, `New.Hall.IsCuspidal`: the average over block triangular maps;
  cuspidality.
* `New.Hall.blockAverage_mul`: Mackey's formula, `δ(F * H) = δF * δH`, transported from
  `TauCeti.HallAlgebra.blockAverage_mul` along the equivalence of Hall algebras.
* `New.Hall.rankInner_mul_eq_rankInner_skew`: for `f` supported in dimension `d`,
  `New.Hall.skew d f` is adjoint to multiplication by `f`.
* `New.Hall.skew_mul`: for cuspidal `c` and `d ≠ 0`, `New.Hall.skew d c` is a derivation.
  The Hall equivalence transports this Leibniz rule from `TauCeti.HallAlgebra.mulAdjoint_mul`.
* `New.classInner_evalGL_prod`: the inner product `New.classInner` of a product with a class
  function `Y` is a mean over the group `New.parabolic b` of matrices that are block upper
  triangular for the levels `b : n → ι`; `New.blockHom b a` is the diagonal block of level `a`.

Notions from other files:
* `New.finMean`: the average of a complex function `f` on a finite set `G`: the sum of its values
  divided by the cardinality of `G`.
* `New.classInner f h`: the average over a finite group of `conj (f g) * h g`.

## Relation to the literature

Known; see `Lib.LocalGL.Green.TauFunctions` and `Lib.LocalGL.Green.CuspidalFunctions` for sources.
-/

@[expose] public section

noncomputable section

namespace New

/-!
## Similarity classes of matrices and the induction product

* `New.SimClass k`: similarity classes of square matrices of any size, invertible or not.
  `New.simClassOf g` is the class of an endomorphism `g`, and `New.SimClass.dim` and
  `New.SimClass.charpoly` give its size and characteristic polynomial. The size does not depend on
  the representative (`New.SimClass.dim_mk`).
-/

section HallDefs

open Module Quot

variable (k : Type*) [Field k]

/-- Similarity classes of square matrices over k of all sizes: pairs (n, endomorphism of kⁿ)
modulo intertwining by linear isomorphisms. -/
def SimClass : Type _ :=
  Quot fun a b : Σ n : ℕ, End k (Fin n → k) ↦
    ∃ e : (Fin a.fst → k) ≃ₗ[k] Fin b.fst → k, e.conj a.2 = b.2

/-- The complex-valued functions on similarity classes of square matrices over k of all sizes; the
product is parabolic induction (sum over stable subspaces). -/
@[implicit_reducible]
def Hall : Type _ := SimClass k → ℂ
  deriving AddCommGroup, Module ℂ, TopologicalSpace

variable {k}
  {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V] (g : End k V) (c : SimClass k)

/-! ### The class of an endomorphism; stable subspaces -/

/-- The similarity class of an endomorphism g of a finite-dimensional k-vector space V, obtained
by choosing a basis of V. -/
def simClassOf : SimClass k := Quot.mk _ ⟨finrank k V, (finBasis k V).equivFun.conj g⟩

/-- The similarity class of the representative `c.out.2` is the class `c` itself. -/
@[simp]
lemma simClassOf_out : simClassOf c.out.2 = c := (sound ⟨_, rfl⟩).symm.trans c.out_eq

/-- The subspaces W of V that are stable under the endomorphism g. -/
abbrev StableSubspace : Type _ := {W : Submodule k V // ∀ x ∈ W, g x ∈ W}

variable {g} (W : StableSubspace g) (n : ℕ) (F : Hall k)

/-- The endomorphism of a g-stable subspace W obtained by restricting g. -/
def StableSubspace.endOnSub : End k W := g.restrict W.prop

/-- The endomorphism of the quotient of V by a g-stable subspace W induced by g. -/
def StableSubspace.endOnQuot : V ⧸ (W : Submodule k V) →ₗ[k] V ⧸ (W : Submodule k V) :=
  W.val.mapQ _ g W.prop

/-- The dimension `n` of the space `k ^ n` on which the chosen representative of the class `c` acts.
-/
abbrev SimClass.dim : ℕ := c.out.1

/-- The class of an endomorphism of `k ^ n` has dimension `n`, whichever representative is
chosen. -/
lemma SimClass.dim_mk (a : Σ n : ℕ, End k (Fin n → k)) :
    SimClass.dim (k := k) (Quot.mk _ a) = a.1 := by
  -- The size is constant on classes (similar matrices have the same size), so it descends to a
  -- function `dimOf` on classes; both sides are values of `dimOf`.
  let dimOf : SimClass k → ℕ := Quot.lift (·.1) fun _ _ ⟨e, _⟩ ↦ eq_of_fin_equiv k e
  exact congrArg dimOf (Quot.out_eq (Quot.mk _ a : SimClass k))

/-- The function sending the similarity class of a k-linear endomorphism of k^n to its
characteristic polynomial in k[X]. -/
def SimClass.charpoly : SimClass k → Polynomial k :=
  lift (·.2.charpoly) fun _ _ ⟨_, h⟩ ↦ by simp [← h]

/-- The induction product: `(f * h) c` is the sum, over the subspaces `W` stable under the chosen
representative of `c`, of `f` at its class on `W` times `h` at its class on the quotient by `W`. -/
instance : Mul (Hall k) where
  mul f h := (∑ᶠ W : StableSubspace ·.out.2, f (simClassOf W.endOnSub) * h (simClassOf W.endOnQuot))

/-! ### Particular class functions -/

/-- The complex-valued function on classes of endomorphisms that takes the value 1 on every class,
in every dimension. -/
@[simp]
def Hall.constOne : Hall k := fun _ ↦ 1

/-- The function on similarity classes equal to F on classes of dimension n and zero on the
others. -/
@[simp]
def Hall.rankPart : Hall k := fun c ↦ if c.dim = n then F c else 0

/-- The unit of the induction product: the function that is `1` on the classes of dimension `0`
and `0` elsewhere. -/
instance : One (Hall k) := ⟨.rankPart 0 .constOne⟩

/-- For a complex function F on similarity classes and an invertible matrix g in `GL n k`, indexed
by a finite type n, the value of F at the class of the endomorphism of `n → k` given by g. -/
def Hall.evalGL {n : Type*} [Fintype n] [DecidableEq n] (g : GL n k) :
    ℂ := F (simClassOf g.val.toLin')

end HallDefs

/-!
## The commutative ring of class functions and invertibility of the constant function
-/

section HallAlgebra

open Module StableSubspace Submodule Function Finset LinearMap LinearEquiv Polynomial BilinForm
  AEval' Quot

section

variable {k V V' : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  [AddCommGroup V'] [Module k V'] [Module.Finite k V']
  {g : End k V} {g' : End k V'} {f h : Hall k}

/-! ### Similarity classes and stable subspaces -/

/-- Endomorphisms conjugate by a linear isomorphism `e` (that is, `e ∘ g = g' ∘ e`)
have the same similarity class. -/
lemma simClassOf_eq_of_equiv (e : V ≃ₗ[k] V') (he : ∀ x : V, e (g x) = g' (e x)) :
    simClassOf g = simClassOf g' := by
  unfold simClassOf
  generalize (finBasis k V).equivFun = b, (finBasis k V').equivFun = c
  exact Quot.sound ⟨b.symm ≪≫ₗ e ≪≫ₗ c, by simp [DFunLike.ext_iff, he]⟩

/-- Equivalence between `New.SimClass k` and `TauCeti.SimilarityClass k`. -/
def simClassEquiv : SimClass k ≃ TauCeti.SimilarityClass k where
  toFun := Quot.lift (fun a ↦ TauCeti.SimilarityClass.ofEnd a.2) fun _ _ ⟨e, he⟩ ↦
    TauCeti.SimilarityClass.ofEnd_eq_of_apply_eq e fun x ↦ by simp [← he]
  invFun c := simClassOf c.rep
  left_inv c := Quot.inductionOn c fun a ↦ by
    obtain ⟨e, he⟩ := TauCeti.SimilarityClass.ofEnd_eq_iff.1
      (TauCeti.SimilarityClass.ofEnd_rep (TauCeti.SimilarityClass.ofEnd a.2))
    exact (simClassOf_eq_of_equiv e he).trans (sound ⟨_, rfl⟩).symm
  right_inv c := by
    change TauCeti.SimilarityClass.ofEnd ((finBasis k _).equivFun.conj c.rep) = c
    rw [TauCeti.SimilarityClass.ofEnd_conj, TauCeti.SimilarityClass.ofEnd_rep]

@[simp] lemma simClassEquiv_simClassOf :
    simClassEquiv (simClassOf g) = TauCeti.SimilarityClass.ofEnd g := by
  change TauCeti.SimilarityClass.ofEnd ((finBasis k V).equivFun.conj g) = _
  exact TauCeti.SimilarityClass.ofEnd_conj _ _

/-- Two endomorphisms `g` and `g'` have the same similarity class if and only if a linear
isomorphism intertwines them. -/
lemma simClassOf_eq_iff :
    simClassOf g = simClassOf g' ↔ ∃ e : V ≃ₗ[k] V', ∀ x : V, e (g x) = g' (e x) := by
  rw [← simClassEquiv.injective.eq_iff, simClassEquiv_simClassOf, simClassEquiv_simClassOf,
    TauCeti.SimilarityClass.ofEnd_eq_iff]

/-- The chosen representative of the class of `g`, an endomorphism of `k^d` with `d` the dimension
of `V`, is conjugate to `g` by a linear isomorphism `e : k^d ≃ V`. -/
lemma exists_equiv_simClassOf_out (g : End k V) :
    ∃ e : (Fin (simClassOf g).dim → k) ≃ₗ[k] V, ∀ x : Fin (simClassOf g).dim → k,
      e ((simClassOf g).out.2 x) = g (e x) :=
  simClassOf_eq_iff.mp (simClassOf_out (simClassOf g))

/-- The dimension of `simClassOf g` equals the finite rank of `V` over `k`. -/
@[simp]
lemma dim_simClassOf : (simClassOf g).dim = finrank k V :=
  SimClass.dim_mk (k := k) _

@[simp]
lemma charpoly_simClassOf : (simClassOf g).charpoly = g.charpoly :=
  charpoly_conj (finBasis k V).equivFun g

/-! ### Values of sums and products -/

/-- Two class functions are equal once they agree at the class of every endomorphism of every
`k^n`. -/
@[ext]
lemma Hall.ext (H : ∀ (n : ℕ) (g : End k (Fin n → k)), f (simClassOf g) = h (simClassOf g)) :
    f = h := by
  funext c
  simpa only [simClassOf_out c] using H c.out.fst c.out.snd

/-- The value of the induction product `f * h` at a class `c`, as in its definition. Let g be the
chosen representative of `c`. The value is the finite sum, over the g-stable subspaces W, of `f` at
the class of the restriction of g to W times `h` at the class of the map g induces on the quotient
by W. -/
lemma Hall.mul_apply (c : SimClass k) :
    (f * h) c =
      ∑ᶠ W : StableSubspace c.out.2, f (simClassOf W.endOnSub) * h (simClassOf W.endOnQuot) :=
  rfl

@[simp]
lemma Hall.add_apply (c : SimClass k) : (f + h) c = f c + h c := rfl

@[simp]
lemma Hall.zero_apply (c : SimClass k) : (0 : Hall k) c = 0 := rfl

@[simp]
theorem Hall.neg_apply (c : SimClass k) : (-f) c = -f c := rfl

@[simp]
lemma Hall.smul_apply (a : ℂ) (c : SimClass k) : (a • f) c = a * f c := rfl

@[simp]
lemma Hall.one_apply (c : SimClass k) : (1 : Hall k) c = if c.dim = 0 then 1 else 0 := rfl

/-- The block triangular endomorphism `(w, v) ↦ (b w, x w + a v)` of `V' × V`. -/
abbrev blockTriangularEnd (a : End k V) (b : End k V') (x : V' →ₗ[k] V) : V' × V →ₗ[k] V' × V :=
  (b.prod x).coprod (LinearMap.prod 0 a)

/-- For finite `k`, an endomorphism of a finite-dimensional space has finitely many stable
subspaces. -/
instance fintypeStableSubspace [Finite k] : Fintype (StableSubspace g) :=
  have := @finite_of_finite k V
  .ofFinite _

/-- For finite k, there are finitely many linear maps between two finite-dimensional spaces. -/
instance fintypeLinearHom [Finite k] : Fintype (V →ₗ[k] V') := @.ofFinite _ (finite_of_finite k)

/-- If `p` is surjective with kernel `W` and intertwines `g` and `g'`, then `g` on `V / W` has the
class of `g'`. -/
lemma simClassOf_endOnQuot (p : V →ₗ[k] V') (hp : ∀ x : V, p (g x) = g' (p x))
    (W : StableSubspace g) (h_surj : Surjective p) (h_ker : (W : Submodule k V) = p.ker) :
    simClassOf W.endOnQuot = simClassOf g' := by
  -- `p` induces an isomorphism `e : V ⧸ W ≃ V'`, which sends the class of `v` to `p v`.
  let e : (V ⧸ W.val) ≃ₗ[k] V' :=
    quotEquivOfEq W.val p.ker h_ker ≪≫ₗ p.quotKerEquivOfSurjective h_surj
  refine simClassOf_eq_of_equiv e fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H v => simpa [e, StableSubspace.endOnQuot] using hp v

/-- For a `k`-linear map `p` intertwining `g` and `g'`, the preimage `p⁻¹(U)` of a `g'`-stable
subspace `U`, as a `g`-stable subspace. -/
def StableSubspace.comap (p : V →ₗ[k] V') (hp : ∀ x : V, p (g x) = g' (p x))
    (U : StableSubspace g') : StableSubspace g :=
  ⟨Submodule.comap p U, fun x hx ↦ by simpa [hp] using U.prop (p x) hx⟩

/-- For injective `p` intertwining `g` and `g'` and `U` in the image of `p`, `g` on `p⁻¹(U)` has
the class of `g'` on `U`. -/
@[simp]
lemma simClassOf_endOnSub_comap (p : V →ₗ[k] V') (hp : ∀ x : V, p (g x) = g' (p x))
    (h_ker : p.ker = ⊥) (U : StableSubspace g') (h_le : (U : Submodule k V') ≤ p.range) :
    simClassOf (StableSubspace.comap p hp U).endOnSub = simClassOf U.endOnSub :=
  -- `p` restricts to an isomorphism `p⁻¹(U) ≃ U`; on vectors, the intertwining is `hp`.
  simClassOf_eq_of_equiv (comap_equiv_self_of_inj_of_le (ker_eq_bot.mp h_ker) h_le)
    fun x ↦ Subtype.ext (hp x)

/-- For surjective `p` intertwining `g` and `g'`, `g` on `V / p⁻¹(U)` has the class of `g'` on
`V' / U`. -/
@[simp]
lemma simClassOf_endOnQuot_comap (p : V →ₗ[k] V') (hp : ∀ x : V, p (g x) = g' (p x))
    (h_range : p.range = ⊤) (U : StableSubspace g') :
    simClassOf (StableSubspace.comap p hp U).endOnQuot = simClassOf U.endOnQuot := by
  -- `p` followed by the quotient map is surjective with kernel `p⁻¹(U)`, and intertwines `g` with
  -- the map induced by `g'` on `V' ⧸ U`.
  have h_comm (x : V) : (U.val.mkQ ∘ₗ p) (g x) = U.endOnQuot ((U.val.mkQ ∘ₗ p) x) := by
    simp [hp, StableSubspace.endOnQuot]
  have h_ker : (StableSubspace.comap p hp U).val = (U.val.mkQ ∘ₗ p).ker := by
    simp [StableSubspace.comap, LinearMap.ker_comp]
  exact simClassOf_endOnQuot (U.val.mkQ ∘ₗ p) h_comm _
    (U.val.mkQ_surjective.comp (LinearMap.range_eq_top.mp h_range)) h_ker

@[simp] lemma simClassEquiv_symm_ofEnd :
    simClassEquiv.symm (TauCeti.SimilarityClass.ofEnd g) = simClassOf g :=
  simClassEquiv.injective (by simp)

@[simp] lemma dim_simClassEquiv (c : SimClass k) : (simClassEquiv c).dim = c.dim := by
  rw [← simClassOf_out c, simClassEquiv_simClassOf, TauCeti.SimilarityClass.dim_ofEnd,
    dim_simClassOf]

/-- Equivalence between `New.Hall k` and `TauCeti.HallAlgebra k` induced by `simClassEquiv`. -/
def hallEquiv : Hall k ≃ TauCeti.HallAlgebra k :=
  Equiv.arrowCongr simClassEquiv (Equiv.refl ℂ)

@[simp] lemma hallEquiv_apply (c : TauCeti.SimilarityClass k) :
    hallEquiv f c = f (simClassEquiv.symm c) := rfl
@[simp] lemma hallEquiv_symm_apply (F : TauCeti.HallAlgebra k) (c : SimClass k) :
    hallEquiv.symm F c = F (simClassEquiv c) := rfl
@[simp] lemma hallEquiv_zero : hallEquiv (0 : Hall k) = 0 := rfl
@[simp] lemma hallEquiv_add : hallEquiv (f + h) = hallEquiv f + hallEquiv h := rfl
@[simp] lemma hallEquiv_neg : hallEquiv (-f) = -hallEquiv f := rfl
@[simp] lemma hallEquiv_sub : hallEquiv (f - h) = hallEquiv f - hallEquiv h := rfl
@[simp] lemma hallEquiv_smul (a : ℂ) : hallEquiv (a • f) = a • hallEquiv f := rfl
@[simp] lemma hallEquiv_constOne :
    hallEquiv (Hall.constOne : Hall k) = TauCeti.HallAlgebra.constOne := by ext c; simp
@[simp] lemma hallEquiv_one : hallEquiv (1 : Hall k) = 1 := by ext c; simp [← dim_simClassEquiv]

@[simp]
lemma hallEquiv_mul : hallEquiv (f * h) = hallEquiv f * hallEquiv h := by
  ext c
  obtain ⟨c, rfl⟩ := simClassEquiv.surjective c
  have h_class : simClassEquiv c = TauCeti.SimilarityClass.ofEnd c.out.2 := by
    rw [← simClassEquiv_simClassOf, simClassOf_out]
  rw [hallEquiv_apply, Equiv.symm_apply_apply, Hall.mul_apply, h_class,
    TauCeti.HallAlgebra.mul_ofEnd]
  refine finsum_congr fun W ↦ ?_
  simp [StableSubspace.endOnSub, StableSubspace.endOnQuot, Module.End.invtRestrict_def,
    Module.End.invtQuot_def]

/-- If `f` vanishes in dimensions below `m` and `h` in dimensions below `n`, then the induction
product `f * h` vanishes in dimensions below `m + n`. -/
lemma Hall.mul_apply_eq_zero_of_dim_lt {m n : ℕ} (hf : ∀ c : SimClass k, c.dim < m → f c = 0)
    (hh : ∀ c : SimClass k, c.dim < n → h c = 0) (c : SimClass k) (hc : c.dim < m + n) :
    (f * h) c = 0 := by
  have dim_symm (d : TauCeti.SimilarityClass k) : (simClassEquiv.symm d).dim = d.dim := by
    simpa only [Equiv.apply_symm_apply] using (dim_simClassEquiv (simClassEquiv.symm d)).symm
  have hf' (d : TauCeti.SimilarityClass k) (hd : d.dim < m) : hallEquiv f d = 0 :=
    hf _ (by rwa [dim_symm])
  have hh' (d : TauCeti.SimilarityClass k) (hd : d.dim < n) : hallEquiv h d = 0 :=
    hh _ (by rwa [dim_symm])
  -- Through `hallEquiv`, apply the bound: a subspace and its quotient have dimensions
  -- adding up to `c.dim < m + n`, so one factor vanishes.
  have h_zero := TauCeti.HallAlgebra.mul_apply_eq_zero_of_dim_lt hf' hh' (simClassEquiv c)
    (by simpa only [dim_simClassEquiv] using hc)
  simpa only [← hallEquiv_mul, hallEquiv_apply, Equiv.symm_apply_apply] using h_zero

variable [Finite k]

omit [Finite k] in
/-- The product f * h at the class of an endomorphism g is the sum, over the g-stable subspaces
W, of f at g on W times h at g on V/W. -/
@[local simp]
lemma Hall.mul_simClassOf :
    (f * h) (simClassOf g) =
      ∑ᶠ W : StableSubspace g, f (simClassOf W.endOnSub) * h (simClassOf W.endOnQuot) := by
  calc
    (f * h) (simClassOf g) =
        (hallEquiv f * hallEquiv h) (TauCeti.SimilarityClass.ofEnd g) := by
      rw [← hallEquiv_mul, hallEquiv_apply, simClassEquiv_symm_ofEnd]
    _ = _ := by
      rw [TauCeti.HallAlgebra.mul_ofEnd]
      refine finsum_congr fun W ↦ ?_
      simp only [hallEquiv_apply, simClassEquiv_symm_ofEnd]
      rw [Module.End.invtRestrict_def, Module.End.invtQuot_def]
      rfl

/-- For finite `k`, the induction product makes the class functions a commutative ring. -/
instance : CommRing (Hall k) where
  mul_assoc a b c := hallEquiv.injective (by simp [mul_assoc])
  one_mul a := hallEquiv.injective (by simp)
  mul_one a := hallEquiv.injective (by simp)
  left_distrib a b c := hallEquiv.injective (by simp [mul_add])
  right_distrib a b c := hallEquiv.injective (by simp [add_mul])
  zero_mul a := hallEquiv.injective (by simp)
  mul_zero a := hallEquiv.injective (by simp)
  mul_comm a b := hallEquiv.injective (by simp [mul_comm])

/-! ### The constant function 1 is a unit -/

/-- The m-th power of 1 − 𝟙, where 1 is the unit and 𝟙 the constant function, vanishes in
dimensions below m. -/
lemma Hall.one_sub_constOne_pow_apply_eq_zero (m : ℕ) :
    ∀ c : SimClass k, c.dim < m → ((1 - constOne : Hall k) ^ m) c = 0 := by
  -- `1 - constOne` vanishes in dimension `0`, and such bounds add under products.
  have h_zero (c : SimClass k) (hc : c.dim < 1) : (1 - constOne : Hall k) c = 0 := by
    have h_dim : c.dim = 0 := by omega
    simp [sub_eq_add_neg, h_dim]
  induction m with
  | zero =>
    intro c hc
    exact absurd hc (Nat.not_lt_zero _)
  | succ m ih =>
    intro c hc
    simpa only [pow_succ] using mul_apply_eq_zero_of_dim_lt ih h_zero c hc

/-- The class functions form a `ℂ`-algebra: scalars act pointwise. -/
instance : Algebra ℂ (Hall k) := by
  -- At each class, a scalar comes out of every term of the finite sum defining the product.
  refine Algebra.ofModule ?_ ?_ <;>
    aesop (add simp [mul_sum, finsum_eq_sum_of_fintype]) (add 1% (by ring))

/-- Over a finite field `k`, the constant function `𝟙` on similarity classes of square matrices of
all sizes is invertible for the induction product. -/
lemma Hall.isUnit_constOne : IsUnit (constOne : Hall k) := by
  obtain ⟨g, hg⟩ := (TauCeti.HallAlgebra.isUnit_constOne (k := k)).exists_right_inv
  refine .of_mul_eq_one (hallEquiv.symm g) (hallEquiv.injective ?_)
  simpa only [hallEquiv_mul, hallEquiv_constOne, Equiv.apply_symm_apply, hallEquiv_one] using hg

end

end HallAlgebra

end New

namespace New.Hall

/-!
## Block averages, cuspidality and inner products

* `New.Hall.rankInner`, `New.Hall.skew`: the inner product in rank `n`, and the inner product of `F`
  with the block average of `H` in the second class.
* `New.Hall.brauerLift`, `New.Hall.mulMoebius`, `New.Hall.greenCuspidal`: the sum `β_η` of `η` over
  the eigenvalues, and the function `(β_η · μ) * constOne`, where μ = `New.Hall.moebius` is the
  inverse of `New.Hall.constOne`.
-/

section CoproductDefs

open Module ComplexConjugate Ring

variable {k : Type*} [Field k] [Finite k] (n : ℕ) (F H : Hall k)

/-- For F on similarity classes, the function of two classes a, b averaging F over block upper
triangular endomorphisms with diagonal blocks a, b and arbitrary off-diagonal block. -/
def blockAverage : SimClass k → Hall k :=
  fun a b ↦ finMean fun x ↦ F (simClassOf (blockTriangularEnd a.out.2 b.out.2 x))

/-- The inverse μ of the constant function `New.Hall.constOne` for the induction product. -/
abbrev moebius : Hall k := constOne⁻¹ʳ

/-- The pointwise product F·μ, where μ is the inverse, for the parabolic-induction product, of
the constant class function 1. -/
abbrev mulMoebius : Hall k := fun c ↦ F c * moebius c

/-- F is cuspidal: its average over block triangular endomorphisms with diagonal blocks a, b
vanishes whenever both a and b have nonzero dimension. -/
def IsCuspidal : Prop := ∀ a b : SimClass k, a.dim ≠ 0 → b.dim ≠ 0 → F.blockAverage a b = 0

/-- For n and complex functions F, H on similarity classes, the average over GL_n(k) of the
conjugate of F times H. -/
def rankInner : ℂ :=
  finMean fun g : (End k (Fin n → k))ˣ ↦ conj (F (simClassOf g.val)) * H (simClassOf g.val)

/-- The function sending a class a to the average over b in GL_n(k) of conj F(b) times the block
average `New.Hall.blockAverage` of H at (a, b). -/
def skew : Hall k := fun a ↦ rankInner n F (H.blockAverage a)

variable (k) {K : Type*} [Field K] [Algebra k K] (η : K → ℂ)

/-- The class function β_η sending an endomorphism to the sum of η over the roots in K of its
characteristic polynomial, counted with multiplicity. -/
@[simp]
def brauerLift : Hall k := fun c ↦ ((c.charpoly.aroots K).map η).sum

/-- The class function C_η = (β_η·μ) ∗ 𝟙: the pointwise product of the eigenvalue sum β_η with
the inverse μ of 𝟙, multiplied in the induction product by the constant function 𝟙. -/
def greenCuspidal : Hall k := (brauerLift k η).mulMoebius * constOne

end CoproductDefs

/-! ## Mackey's formula for block averages -/

section MackeyFormula

open Module Submodule.Quotient StableSubspace Free LinearMap Fintype QuotientAddGroup

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

variable [Finite k] [Module.Finite k V] [Module.Finite k W]
  (F H : Hall k) (a : End k V) (b : End k W)

omit [Finite k] in
/-- The block average of `F` at the classes of `a` and `b` is the average of `F` over the block maps
`New.blockTriangularEnd a b x`, the map `(w, v) ↦ (b w, x w + a v)` of `W × V` for `x : W →ₗ[k] V`,
for these representatives `a`, `b` rather than the chosen ones. -/
lemma blockAverage_simClassOf :
    F.blockAverage (simClassOf a) (simClassOf b) =
      finMean fun x : W →ₗ[k] V ↦ F (simClassOf (blockTriangularEnd a b x)) := by
  -- `blockAverage` is defined with the chosen representatives of the two classes; the isomorphisms
  -- `e` and `f` carry them to `a` and `b`, and `f × e` conjugates the block maps.
  obtain ⟨e, he⟩ : ∃ e : (Fin (simClassOf a).out.1 → k) ≃ₗ[k] V,
      ∀ x, e ((simClassOf a).out.2 x) = a (e x) := exists_equiv_simClassOf_out a
  obtain ⟨f, hf⟩ : ∃ f : (Fin (simClassOf b).out.1 → k) ≃ₗ[k] W,
      ∀ x, f ((simClassOf b).out.2 x) = b (f x) := exists_equiv_simClassOf_out b
  refine finMean_equiv (f.arrowCongr e).symm.toEquiv fun x ↦ congrArg F ?_
  exact simClassOf_eq_of_equiv (f.prodCongr e) (by simp [he, hf])

omit [Finite k] in
/-- Block averaging commutes with the equivalence of Hall algebras. -/
lemma hallEquiv_blockAverage [Fintype k] (F : Hall k) (a : SimClass k) :
    hallEquiv (F.blockAverage a) =
      TauCeti.HallAlgebra.blockAverage (hallEquiv F) (simClassEquiv a) :=
  TauCeti.HallAlgebra.ext_ofEnd fun _ _ ↦ by
    rw [hallEquiv_apply, simClassEquiv_symm_ofEnd, ← simClassOf_out a, simClassEquiv_simClassOf,
      blockAverage_simClassOf, TauCeti.HallAlgebra.blockAverage_ofEnd, finMean_eq,
      Fintype.expect_eq_sum_div_card]
    exact congrArg (· / _) <| Finset.sum_congr rfl fun _ _ ↦ by
      rw [hallEquiv_apply, simClassEquiv_symm_ofEnd]
      exact congrArg F <| simClassOf_eq_of_equiv (.prodComm k _ _) fun _ ↦ by
        simp [blockTriangularEnd, Module.End.blockTriangular_apply, add_comm]

/-- Mackey formula for the block averaging map δ = `New.Hall.blockAverage`, where δF(x, y) averages
`F` over block upper triangular endomorphisms with diagonal blocks x, y and arbitrary off-diagonal
block. The claim is that δ(F * H) at the classes of `a` and `b` equals a sum over the `a`-stable
subspaces `A`, with `A.endOnSub` and `A.endOnQuot` the maps `a` induces on `A` and on `V ⧸ A`. Each
term is the Hall product of the functions δF(class of `A.endOnSub`, ·) and δH(class of
`A.endOnQuot`, ·), taken in the second variable and evaluated at the class of `b`.

This is a special case of [Chen, *Hopf algebra and the duality operation for 𝔤𝔩_n(𝔽_q)*
(Proposition 3.2)][chen2024]. -/
lemma blockAverage_mul :
    (F * H).blockAverage (simClassOf a) (simClassOf b) =
      ∑ A : StableSubspace a,
        (F.blockAverage (simClassOf A.endOnSub) * H.blockAverage (simClassOf A.endOnQuot))
          (simClassOf b) := by
  classical
  let _ := Fintype.ofFinite k
  let _ : Fintype a.invtSubmodule := inferInstanceAs (Fintype (StableSubspace a))
  have mackey := TauCeti.HallAlgebra.blockAverage_mul a b (hallEquiv F) (hallEquiv H)
  rw [← hallEquiv_mul, ← simClassEquiv_simClassOf, ← hallEquiv_blockAverage, hallEquiv_apply,
    simClassEquiv_symm_ofEnd, finsum_eq_sum_of_fintype] at mackey
  refine mackey.trans (Finset.sum_congr rfl fun A _ ↦ ?_)
  rw [← simClassEquiv_simClassOf (g := a.invtRestrict A.prop),
    ← simClassEquiv_simClassOf (g := a.invtQuot A.prop),
    ← hallEquiv_blockAverage, ← hallEquiv_blockAverage, ← hallEquiv_mul,
    hallEquiv_apply, simClassEquiv_symm_ofEnd]
  rw [Module.End.invtRestrict_def, Module.End.invtQuot_def]
  rfl

end MackeyFormula

/-!
## Block averages as adjoint of the induction product

* `New.Hall.rankInner_eq_classInner_simClassOf`, `New.Hall.classInner_evalGL`: inner products over
  the automorphisms of any `V`, or over `GL ι k`, depend only on the dimension.
-/

section InductionMean

open Module Pointwise LinearMap GeneralLinearGroup StableSubspace Submodule Finset MulAction

attribute [local instance low] Fintype.ofFinite

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V] [Module.Finite k V]
  {F H : Hall k} {a : End k V}

/-- The chosen representative of the class of `a` is the identity if and only if `a` is. -/
lemma simClassOf_out_eq_one_iff :
    (∀ x : Fin (Quot.out (simClassOf a)).fst → k, (simClassOf a).out.2 x = x) ↔ a = 1 := by
  obtain ⟨e, he⟩ := exists_equiv_simClassOf_out a
  simp [e.surjective.forall, ← he, LinearMap.ext_iff]

/-- The Hall equivalence preserves the inner product in each rank. -/
lemma rankInner_eq_tauCeti [Fintype k] [DecidableEq k] (n : ℕ) (F H : Hall k) :
    rankInner n F H = TauCeti.HallAlgebra.rankInner n (hallEquiv F) (hallEquiv H) := by
  rw [rankInner, TauCeti.HallAlgebra.rankInner_def,
    finMean_equiv Matrix.GeneralLinearGroup.toLin.toEquiv (fun _ ↦ rfl), finMean_eq,
    Fintype.expect_eq_sum_div_card]
  exact congrArg (· / _) <| Finset.sum_congr rfl fun _ _ ↦ by
    rw [hallEquiv_apply, hallEquiv_apply, simClassEquiv_symm_ofEnd]; rfl

variable [Fintype ι]

/-- The pairing `New.Hall.rankInner` in rank `dim V` is the mean over the automorphisms of `V`. -/
lemma rankInner_eq_classInner_simClassOf :
    rankInner (finrank k V) F H =
      classInner (fun g : (End k V)ˣ ↦ F (simClassOf g.val)) fun g : (End k V)ˣ ↦
        H (simClassOf g.val) := by
  -- Conjugate by the coordinates of a basis of `V`; this is how `simClassOf` is defined.
  refine finMean_equiv (congrLinearEquiv (finBasis k V).equivFun).toEquiv fun g ↦ ?_
  congr!
  all_goals exact (Quot.sound ⟨_, rfl⟩).symm

/-- For class functions F, H on matrices over the finite field k, the average over GL_ι(k) of
conj F(g) · H(g) is the inner product `New.Hall.rankInner` of F and H in rank |ι|. -/
lemma classInner_evalGL [DecidableEq ι] :
    classInner (G := GL ι k) F.evalGL H.evalGL = rankInner (Fintype.card ι) F H := by
  simp_rw [← finrank_pi k, rankInner_eq_classInner_simClassOf, classInner,
    finMean_equiv Matrix.GeneralLinearGroup.toLin.toEquiv]
  rfl

private lemma hallEquiv_skew [Fintype k] [DecidableEq k] (d : ℕ) (F H : Hall k) :
    hallEquiv (skew d F H) = TauCeti.HallAlgebra.mulAdjoint d (hallEquiv F) (hallEquiv H) :=
  funext fun _ ↦ by
    simp only [hallEquiv_apply, skew, TauCeti.HallAlgebra.mulAdjoint_apply, rankInner_eq_tauCeti,
      hallEquiv_blockAverage, Equiv.apply_symm_apply]

/-- Cuspidality is preserved by the equivalence with Tau Ceti's Hall algebra. -/
lemma isCuspidal_iff_tauCeti [Fintype k] : F.IsCuspidal ↔ (hallEquiv F).IsCuspidal := by
  rw [IsCuspidal, TauCeti.HallAlgebra.isCuspidal_iff]
  exact ⟨fun h a b ha hb ↦ by
    rw [← simClassEquiv.apply_symm_apply a, ← hallEquiv_blockAverage]
    exact h _ _ (by simpa [← dim_simClassEquiv] using ha) (by simpa [← dim_simClassEquiv] using hb),
  fun h a b ha hb ↦ by
    simpa [← hallEquiv_blockAverage] using
      h (simClassEquiv a) (simClassEquiv b) (by simpa using ha) (by simpa using hb)⟩

end InductionMean

/-!
## Adjoint of multiplication by a class function

* `New.Hall.skew_of_isCuspidal`: for cuspidal `c` and `d ≠ 0`, `New.Hall.skew d f c` is the scalar
  `New.Hall.rankInner d f c` times the unit.
-/

section SkewOperator

open Module Finset

variable {k : Type*} [Field k] {F H c f : Hall k} {d n : ℕ} {o : SimClass k}

/-- The only class of dimension `0` is that of the zero map of the zero space. -/
lemma eq_simClassOf_zero_of_dim_eq_zero (h_dim : o.dim = 0) :
    o = simClassOf (0 : End k (Fin 0 → k)) := by
  -- Both spaces are zero, so any isomorphism intertwines the maps.
  rw [← simClassOf_out o]
  exact simClassOf_eq_of_equiv (.funCongrLeft k k (finCongr h_dim.symm)) (by subsingleton)

variable [Finite k] (hc : c.IsCuspidal) (hd : d ≠ 0)

/-- Here `rankInner m F₁ F₂` is the average over g ∈ GL_m(k) of conj F₁(g)·F₂(g), and `skew d f F`
sends a class a to the average over b ∈ GL_d(k) of conj f(b) times the block average
(`New.Hall.blockAverage`) of `F` at (a, b). Adjunction: if `f` vanishes on the classes of dimension
other than `d`, then `rankInner (d + n) (f * H) F = rankInner n H (skew d f F)`, where `*` is the
parabolic induction product. -/
lemma rankInner_mul_eq_rankInner_skew (hf : ∀ c : SimClass k, c.dim ≠ d → f c = 0) :
    rankInner (d + n) (f * H) F = rankInner n H (skew d f F) := by
  let := Classical.decEq k; let := Fintype.ofFinite k
  rw [rankInner_eq_tauCeti, hallEquiv_mul, rankInner_eq_tauCeti, hallEquiv_skew]
  exact TauCeti.HallAlgebra.rankInner_mul_eq_rankInner_mulAdjoint n
    (fun c hc ↦ hf _ (by simpa only [← dim_simClassEquiv, Equiv.apply_symm_apply] using hc))
    (hallEquiv H) (hallEquiv F)

omit [Finite k] in
@[simp]
lemma mul_apply_of_dim_zero (h_dim : o.dim = 0) : (F * H) o = F o * H o := by
  -- In dimension zero the sum has exactly one stable subspace.
  rw [eq_simClassOf_zero_of_dim_eq_zero h_dim, Hall.mul_simClassOf]
  let g : End k (Fin 0 → k) := 0
  let W : StableSubspace g := ⟨⊥, fun _ _ ↦ by simp [g]⟩
  let : Unique (StableSubspace g) := uniqueOfSubsingleton W
  rw [finsum_unique]
  have hs : simClassOf W.endOnSub = simClassOf g :=
    eq_simClassOf_zero_of_dim_eq_zero (by rw [dim_simClassOf]; exact finrank_zero_of_subsingleton)
  have hq : simClassOf W.endOnQuot = simClassOf g :=
    eq_simClassOf_zero_of_dim_eq_zero (by rw [dim_simClassOf]; exact finrank_zero_of_subsingleton)
  exact congrArg₂ (F · * H ·) hs hq

include hc hd

/-- Take `c` cuspidal in the sense of `New.Hall.IsCuspidal` and `d ≠ 0`. Let `skew d f c` be the
function x ↦ average over y in GL_d(k) of conj f(y) · δc(x, y), with δ the block average
`New.Hall.blockAverage`. Then `skew d f c` equals the unit `1` of the Hall algebra times
`rankInner d f c`, the average over GL_d(k) of conj f · c. -/
lemma skew_of_isCuspidal : skew d f c = rankInner d f c • 1 := by
  let := Classical.decEq k; let := Fintype.ofFinite k
  refine hallEquiv.injective ?_
  simpa only [hallEquiv_skew, hallEquiv_smul, hallEquiv_one, rankInner_eq_tauCeti] using
    TauCeti.HallAlgebra.mulAdjoint_of_isCuspidal (isCuspidal_iff_tauCeti.1 hc) hd (hallEquiv f)

/-- `skew d c` is the map sending `F` to the function x ↦ average over y in GL_d(k) of conj
c(y) · δF(x, y), with δ the block average `New.Hall.blockAverage`. For `c` cuspidal in the sense of
`New.Hall.IsCuspidal` and `d ≠ 0`, this map is a derivation of the Hall algebra:
`skew d c (F * H) = skew d c F * H + F * skew d c H`.

This is the derivation property of the adjoint of multiplication by a cuspidal element, from
Zelevinsky's PSH-algebra structure on class functions of finite general linear groups; only the
Leibniz rule is stated. -/
lemma skew_mul : skew d c (F * H) = skew d c F * H + F * skew d c H := by
  let := Classical.decEq k; let := Fintype.ofFinite k
  refine hallEquiv.injective ?_
  simpa only [hallEquiv_skew, hallEquiv_mul, hallEquiv_add] using
    TauCeti.HallAlgebra.mulAdjoint_mul (isCuspidal_iff_tauCeti.1 hc) hd (hallEquiv F) (hallEquiv H)

end SkewOperator

end New.Hall

/-!
## Frobenius reciprocity along parabolic subgroups

-/

namespace New

open Matrix Function Hall GeneralLinearGroup Finset Fintype Equiv

variable {k m n ι : Type*} [Field k] [Fintype m] [Fintype n] [DecidableEq n]
  [LinearOrder ι] (b : n → ι) (F : ι → Hall k)

/-- Reindexing the rows and columns of a matrix by one bijection does not change its similarity
class. -/
lemma simClassOf_submatrix [DecidableEq m] (e : m ≃ n) (M : Matrix n n k) :
    simClassOf (M.submatrix e e).toLin' = simClassOf M.toLin' :=
  simClassOf_eq_of_equiv (.funCongrLeft k k e.symm) (by
    simp [funext_iff, Matrix.submatrix_mulVec_equiv]; intro _ _; rfl)

/-- Splitting the coordinates identifies the similarity class of a lower block triangular
matrix with that of the endomorphism `(u, v) ↦ (A u, C u + D v)` on the product. -/
lemma simClassOf_fromBlocks_zero₁₂ [DecidableEq m] (A : Matrix m m k) (C : Matrix n m k)
    (D : Matrix n n k) :
    simClassOf (fromBlocks A 0 C D).toLin' =
      simClassOf (blockTriangularEnd D.toLin' A.toLin' C.toLin') := by
  refine simClassOf_eq_of_equiv (LinearEquiv.sumArrowLequivProdArrow _ _ k k) ?_
  intro x
  simp [fromBlocks_mulVec, LinearEquiv.sumArrowLequivProdArrow, Equiv.sumArrowEquivProdArrow]

/-- A function on `GL n k` that is invariant under conjugation is the restriction of a function on
similarity classes. -/
lemma exists_eq_evalGL {Y : GL n k → ℂ} (h_conj : IsClassFunction Y) :
    ∃ X : Hall k, Y = Hall.evalGL X := by
  obtain ⟨X, hX⟩ := TauCeti.HallAlgebra.exists_toClassFunction_eq n
    ⟨Y, TauCeti.ClassFunction.mem_iff.mpr h_conj⟩
  refine ⟨hallEquiv.symm X, funext fun g ↦ ?_⟩
  simpa [Hall.evalGL] using (congrFun (congrArg Subtype.val hX) g).symm

/-- **Frobenius reciprocity.** Let `k` be a finite field. Each `F a` is a complex function on
similarity classes of square matrices over `k` of all sizes, in `Hall k`, whose product is parabolic
induction. Let `s` contain all levels `b i` and let `Y` be a class function on `GL n k`. Restrict
each `F a`, `a ∈ s`, to classes of the size of the block of level `a`, and take the product. The
mean over `GL n k` of conj of this product times `Y` equals the mean over block upper triangular `g`
of `conj (∏ a ∈ s, F a (g_a)) * Y g`. Here `g_a` is the diagonal block of level `a`. -/
lemma classInner_evalGL_prod [Finite k] {s : Finset ι} (hs : ∀ i : n, b i ∈ s) (Y : GL n k → ℂ)
    (hY : IsClassFunction Y) :
    classInner (∏ a ∈ s, (F a).rankPart (Fintype.card {i // b i = a})).evalGL Y =
      classInner (∏ a ∈ s, (F a).evalGL ∘ blockHom b a) fun g : parabolic (R := k) b ↦ Y g.val := by
  let _ := Classical.decEq k
  let _ := Fintype.ofFinite k
  let _ := Fintype.ofFinite (TauCeti.blockTriangularGroup k b)
  let hm : Hall k →* TauCeti.HallAlgebra k :=
    { toFun := hallEquiv
      map_one' := hallEquiv_one
      map_mul' := fun _ _ ↦ hallEquiv_mul }
  have h_prod : hallEquiv (∏ a ∈ s, (F a).rankPart (Fintype.card {i // b i = a})) =
      ∏ a ∈ s, TauCeti.HallAlgebra.rankPart (Fintype.card {i // b i = a}) (hallEquiv (F a)) := by
    change hm _ = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    ext c
    simp [hm, ← dim_simClassEquiv]
  let eP : parabolic (R := k) b ≃ TauCeti.blockTriangularGroup k b :=
    Equiv.subtypeEquivRight fun _ ↦ TauCeti.mem_blockTriangularGroup_iff.symm
  have h_block (a : ι) (g : TauCeti.blockTriangularGroup k b) :
      blockHom b a (eP.symm g) = TauCeti.BlockTriangularGroup.diagBlock b a g :=
    Units.ext (by rw [TauCeti.BlockTriangularGroup.coe_diagBlock]; rfl)
  have h_frob := TauCeti.HallAlgebra.expect_toClassFunction_prod_rankPart b
    (fun a ↦ hallEquiv (F a)) hs ⟨Y, TauCeti.ClassFunction.mem_iff.mpr hY⟩
  rw [classInner, classInner, finMean_equiv eP.symm (fun _ ↦ rfl), finMean_eq, finMean_eq,
    ← Fintype.expect_eq_sum_div_card, ← Fintype.expect_eq_sum_div_card]
  refine (Finset.expect_congr rfl fun g _ ↦ ?_).trans (h_frob.trans
    (Finset.expect_congr rfl fun g _ ↦ ?_))
  · simp only [Hall.evalGL, ← h_prod, TauCeti.HallAlgebra.toClassFunction_apply, hallEquiv_apply,
      simClassEquiv_symm_ofEnd]
  · simp only [Finset.prod_apply, Function.comp_apply, Hall.evalGL, h_block,
      TauCeti.HallAlgebra.toClassFunction_apply, hallEquiv_apply, simClassEquiv_symm_ofEnd]
    rfl

end New

end
