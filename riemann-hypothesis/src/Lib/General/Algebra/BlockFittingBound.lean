module

import TauCeti.RingTheory.DiscreteValuationRing.BlockSolutions
public import Lib.General.Algebra.FittingIdealsAndLengths
public import TauCeti.RingTheory.MatlisDuality.PrincipalIdealRing

/-!
# A matrix of relations with small block determinant valuation

Linear algebra over a discrete valuation ring O (written `DVR O`) with normalized valuation
v = `addVal O` and fraction field K. The valuation of a determinant of relations is bounded by the
length of a module of solutions in K/O.

* `New.Selmer.divQuot`: the map x ↦ x/p from O/p to K/O (`New.Selmer.DivisibleQuot`). For p ≠ 0 it
  is injective with image the p-torsion.
* `New.Selmer.exists_rows_addVal_det_le_of_divisible`: let ψ : A → M_d(O) be onto and N an
  A-submodule of A^ι. If the vectors with entries in K/O killed by ψ(N) lie in a module of length
  at most b, then some square matrix B with rows in N has v(det ψ(B)) ≤ b, with ψ(B) read as a
  block matrix. This is the form that Ribet's lemma uses.

`TauCeti.exists_addVal_det_eq_length_blockSolutions` gives an optimal array: its determinant
valuation is the length of the solution module, which is contained in Z.

## Relation to the literature

General linear algebra over a discrete valuation ring (elementary divisors).
-/

@[expose] public section

open IsDiscreteValuationRing Matrix Module Submodule LinearMap

namespace New.Selmer

variable {O : Type} [CommRing O]

/-- Pointwise application of a coefficient map onto the elements killed by `a` identifies the
image of a submodule of functions with the `a`-torsion of the corresponding submodule. -/
lemma range_restrict_compLeft_eq_torsionBy {O B G I : Type*} [CommRing O] [AddCommMonoid B]
    [Module O B] {a : O} (f : QuotSpan a →ₗ[O] B)
    (onto : ∀ y : B, a • y = 0 → ∃ x, f x = y)
    {W : Submodule O (G → I → QuotSpan a)} {V : Submodule O (G → I → B)}
    (mem : ∀ z, ((f.compLeft I).compLeft G) z ∈ V ↔ z ∈ W) :
    (((f.compLeft I).compLeft G).restrict (fun z hz ↦ (mem z).2 hz)).range = torsionBy O V a := by
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨z, hz⟩
    rw [← hz]
    apply (mem_torsionBy_iff _ _).2
    ext g i
    change a • f (z.val g i) = 0
    rw [← map_smul, smul_quot_eq_zero_of_dvd dvd_rfl, map_zero]
  · intro h
    have hz : a • y = 0 := congrArg Subtype.val ((mem_torsionBy_iff _ _).1 h)
    choose z he using fun g i ↦ onto (y g i) (congrFun₂ hz g i)
    have e : ((f.compLeft I).compLeft G) z = y := funext₂ he
    exact ⟨⟨z, (mem z).1 (e ▸ hy)⟩, Subtype.ext e⟩

/-- Pointwise application of an injective coefficient map onto the `a`-torsion of `B` gives an
`O`-linear equivalence between a submodule `W` of `O / a`-valued functions and the `a`-torsion of
the corresponding submodule `V` of `B`-valued functions; in particular the two modules have equal
length. -/
lemma length_torsionBy_eq_of_compLeft {O B G I : Type*} [CommRing O] [AddCommGroup B]
    [Module O B] {a : O} {f : QuotSpan a →ₗ[O] B} (hf : Function.Injective f)
    (onto : ∀ y : B, a • y = 0 → ∃ x, f x = y)
    {W : Submodule O (G → I → QuotSpan a)} {V : Submodule O (G → I → B)}
    (mem : ∀ z, ((f.compLeft I).compLeft G) z ∈ V ↔ z ∈ W) :
    length O (torsionBy O V a) = length O W := by
  let e := ((f.compLeft I).compLeft G).restrict fun z hz ↦ (mem z).2 hz
  have he : Function.Injective e :=
    fun _ _ h ↦ Subtype.ext (hf.comp_left.comp_left (congrArg Subtype.val h))
  rw [← range_restrict_compLeft_eq_torsionBy f onto mem,
    ← (LinearEquiv.ofInjective e he).length_eq]

variable (O) in
/-- The divisible module K/O, where K = Frac(O). -/
abbrev DivisibleQuot : Type := FractionRing O ⧸ range (Algebra.linearMap O (FractionRing O))

section

variable [IsDomain O]

/-- Division by `a`, from O/a to K/O: the class of t goes to the class of t/a. -/
noncomputable abbrev divQuot (a : O) : QuotSpan a →ₗ[O] DivisibleQuot O :=
  TauCeti.divQuotient a

/-- `divQuot a` is injective whenever `a ≠ 0`. -/
lemma divQuot_injective {a : O} (ha : a ≠ 0) : Function.Injective (divQuot a) :=
  TauCeti.divQuotient_injective ha

/-- An element of K/O killed by `a ≠ 0` is the image of some x in O/a under division by `a`. -/
lemma exists_divQuot_eq {a : O} (ha : a ≠ 0) {y : DivisibleQuot O} (hy : a • y = 0) :
    ∃ x : QuotSpan a, divQuot a x = y := by
  show y ∈ (TauCeti.divQuotient (K := FractionRing O) a).range
  rw [TauCeti.range_divQuotient ha]
  exact hy

/-- A finite family in the fraction field modulo the ring has a common nonzero denominator. -/
lemma exists_common_denominator {ι : Type*} [Finite ι] (x : ι → DivisibleQuot O) :
    ∃ a : O, a ≠ 0 ∧ ∀ i, a • x i = 0 := by
  choose f hf using fun i ↦ Submodule.Quotient.mk_surjective
    (range (Algebra.linearMap O (FractionRing O))) (x i)
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O) f
  refine ⟨a, nonZeroDivisors.coe_ne_zero a, fun i ↦ ?_⟩
  rw [← hf i, ← Submodule.Quotient.mk_smul]
  exact (Submodule.Quotient.mk_eq_zero _).2 (ha i)

end

variable [DVR O]

section TorsionBy

variable {X : Type} [AddCommGroup X] [Module O X] {a : O}

/-- Let `X` be a torsion module over a discrete valuation ring. If the length of the `a`-torsion
is less than the valuation of `a`, then `a` kills all of `X`. -/
lemma torsionBy_eq_top_of_length_lt_addVal (hX : ∀ z : X, ∃ d : O, d ≠ 0 ∧ d • z = 0)
    (h : length O (torsionBy O X a) < addVal O a) : torsionBy O X a = ⊤ :=
  IsDiscreteValuationRing.torsionBy_eq_top_of_length_lt_addVal
    (fun z ↦ let ⟨d, hd, hdz⟩ := hX z; ⟨⟨d, mem_nonZeroDivisors_of_ne_zero hd⟩, hdz⟩) h

/-- Let `X` be a torsion module over a discrete valuation ring. If the length of its `a`-torsion
is less than the valuation of `a`, then `a` kills all of `X`, so `X` has the same length as its
`a`-torsion. -/
lemma length_eq_length_torsionBy_of_lt_addVal (hX : ∀ z : X, ∃ d : O, d ≠ 0 ∧ d • z = 0)
    (h : length O (torsionBy O X a) < addVal O a) :
    length O X = length O (torsionBy O X a) := by
  rw [torsionBy_eq_top_of_length_lt_addVal hX h, length_top]

end TorsionBy

/-- Let O be a discrete valuation ring with normalized valuation v = `addVal O` and fraction field
K, and write `DivisibleQuot O` for K/O. Let ψ : A → M_d(O) be onto and N an A-submodule of A^ι.
If all w in ((K/O)^d)^ι with ∑ j, ψ(t j) • w_j = 0 for every t ∈ N lie in a submodule Z of length
at most b, then some square matrix B with rows in N has v(det ψ(B)) ≤ b, where ψ(B) is read as a
block matrix. A matrix acts on (K/O)^d by multiplication. -/
lemma exists_rows_addVal_det_le_of_divisible {ι A d : Type*} [Fintype ι] [DecidableEq ι] [Ring A]
    [Algebra O A] [Fintype d] [DecidableEq d] (ψ : A →ₐ[O] Matrix d d O)
    (hψ : Function.Surjective ψ) (N : Submodule A (ι → A)) {b : ℕ}
    {Z : Submodule O (ι → d → DivisibleQuot O)} (hZ : length O Z ≤ b)
    (hZ_mem : ∀ w : ι → d → DivisibleQuot O, (∀ t ∈ N, ∑ j : ι, ψ (t j) • w j = 0) → w ∈ Z) :
    ∃ B : Matrix ι ι A,
      (∀ i : ι, B i ∈ N) ∧ addVal O (Matrix.comp ι ι d d O (B.map ψ)).det ≤ b := by
  obtain ⟨B, hB, hdet⟩ :=
    TauCeti.exists_addVal_det_eq_length_blockSolutions (K := FractionRing O) ψ N hψ
  refine ⟨B, hB, hdet.le.trans ((New.length_mono ?_).trans hZ)⟩
  intro w hw
  apply hZ_mem w
  intro t ht
  ext i
  simpa using (TauCeti.mem_blockSolutions ψ N).1 hw t ht i

end New.Selmer
