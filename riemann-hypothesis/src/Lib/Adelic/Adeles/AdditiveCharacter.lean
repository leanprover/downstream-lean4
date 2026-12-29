module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.FundamentalDomain
import TauCeti.NumberTheory.NumberField.Global.Adeles.AddChar
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.BorelSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Linter.Style
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.NumberTheory.NumberField.Global.Adeles.Annihilator
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Instances.Matrix
public import Lib.Adelic.Adeles.Basic
public import Lib.Adelic.QuotientMeasure.Basic
public import Lib.General.Groups.CongruenceSubgroups

/-!
# The additive character, Haar measures and the rational lattice in the adeles

The adeles `New.𝔸` of a number field `E` are one copy of `ℂ` for each infinite place, times the
finite adeles `New.𝔸f`; this is the adele ring when `E` is totally complex. `New.Ô` is the ring of
integral finite adeles. The file defines the standard additive character and the Haar measures
used in Fourier analysis on `New.𝔸`. For a totally complex field `E`, it proves that `E`, embedded
diagonally by `New.toAdele`, is a cocompact lattice of covolume one, and so are vectors and matrices
over `E`. The proof uses a fundamental domain built from a fractional ideal.

## Main definitions and results

* `New.ψf`: Tau Ceti's additive character on the finite adeles. It is trivial on `New.Ô`
  (`New.ψf_eq_one_of_mem`) and is `𝐞 (tr a)` on `a ∈ E` (`New.ψf_coe`).
* `New.stdAddChar`: its product with `𝐞 (-∑_w 2 re x_w)`. Here `x_w` is the component of the adele
  at the infinite place `w`.
* `New.volume_Ô`: `volume` on the finite adeles gives `New.Ô` the mass `New.volÔ`. On a completion
  `New.LocField w`, `volume` gives the local integers mass one (`New.volume_LocInt`). On the adeles
  it is the product with Lebesgue measure on each `ℂ`.
* `New.ratAdeles`, `New.ratVectors`, `New.ratMatrices`: the rational points, vectors and matrices.
* `New.HasFundDomain`: a compact set contains a fundamental domain of volume one.
* `New.IsCovolOneLattice`: a discrete cocompact subgroup whose quotient measure has mass one.

Notions from other files:
* `New.LocField`, `New.LocInt`: The completion E_w of E at the finite place w and its ring of
  integers.
* `New.PlaceEmbedding E`: a choice, for each infinite place `w`, of a complex embedding `Φ w` of
  `E` that induces `w`. The map `New.toAdele` uses these embeddings at the infinite places.

## Relation to the literature

For totally complex `E` the file proves a known result: a number field is a discrete subgroup of its
adeles with compact quotient, here with a measure for which the covolume is one.
-/

@[expose] public section

noncomputable section

/-!
## A fundamental domain for a fractional ideal and its volume

`New.exists_fundDomain_prod` builds a fundamental domain `F ×ˢ O` for a number field `I` acting by
translations on `V × W` (in the applications: infinite part times finite part of adeles), with `F` a
fundamental parallelotope of a fractional ideal, and gives the volume of `F`.
-/

section FundamentalDomain

open MeasureTheory NumberField mixedEmbedding nonZeroDivisors

open scoped Classical in
/-- Let `j : I →+ V × W` be additive on the number field `I`. Assume that the second component of
`j` lies in the subgroup `O` exactly on the fractional ideal `J`, and that `W` is the sum of the
second components and `O`. Assume also that the first component is the Minkowski embedding followed
by a measure-preserving linear isomorphism `e`. Then there is a bounded measurable set `F` in `V`
such that (a) `F` has volume `N(J) 2^(-r₂) √|disc I|`, with `r₂` the number of complex places, and
(b) for each `x` exactly one `a : I` has `j a + x ∈ F ×ˢ O`. The construction transports the
fundamental parallelotope of the lattice `J` along `e`. -/
lemma New.exists_fundDomain_prod {I V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasureSpace V] [BorelSpace V] [AddCommGroup W] [Field I] [NumberField I] (j : I →+ V × W)
    (O : AddSubgroup W) (J : (FractionalIdeal (𝓞 I)⁰ I)ˣ) (hO : ∀ a : I, (j a).2 ∈ O ↔ a ∈ J.val)
    (h_approx : ∀ w : W, ∃ a : I, w - (j a).2 ∈ O)
    (e : mixedSpace I ≃ₗ[ℝ] V) (he : MeasurePreserving e)
    (h_emb : ∀ a : I, e (mixedEmbedding I a) = (j a).1) :
    ∃ F : Set V,
      MeasurableSet F ∧
      Bornology.IsBounded F ∧
      -- (a)
      volume F =
        ENNReal.ofReal J.val.absNorm * (2⁻¹ ^ InfinitePlace.nrComplexPlaces I * ‖discr I‖₊.sqrt) ∧
      -- (b)
      ∀ x : V × W, ∃! a : I, j a + x ∈ F ×ˢ O :=
  NumberField.mixedEmbedding.exists_existsUnique_add_mem_prod j O J hO h_approx e he h_emb

end FundamentalDomain

/-!
## The standard additive character and the Haar measures on adeles

Instances give the topological and measurable structure of the adeles, the finite adeles, the
completions `New.LocField w` and the unitary groups `New.U J` of complex matrices.
-/

section AdditiveCharDefs

open NumberField MeasureTheory Measure FourierTransform Algebra AddChar QuotientAddGroup

namespace New

variable (E : Type*) [Field E] [NumberField E]

/-! ### The standard additive character and the mass of the integral adeles -/

/-- The number 2^{r₂}/√|disc E|, where r₂ is the number of complex places of E. When E is totally
complex and the infinite places carry Lebesgue measure, it is the volume of the integral finite
adeles for which the quotient of the adeles by E has total mass one. -/
def volÔ : NNReal := 2 ^ InfinitePlace.nrComplexPlaces E / ‖NumberField.discr E‖₊.sqrt

/-- The standard additive character of the finite adeles: ψ_f(x) = exp(2πi Tr_{E/ℚ}(a)) for any
a in E with x − a integral. -/
@[no_expose] def ψf : AddChar (𝔸f E) Circle :=
  TauCeti.GlobalNumberFields.finiteAdeleAddChar E

variable {E} in
/-- Continuity holds because `ψf E` is a group character trivial on the open subring
`Ô E`. -/
@[fun_prop]
lemma continuous_ψf : Continuous (ψf E) :=
  TauCeti.GlobalNumberFields.continuous_finiteAdeleAddChar

variable {E} in
/-- Every value of `ψf E` is `exp (2πi q)` for a rational number `q`. -/
lemma exists_ψf_eq_fourierChar (x : 𝔸f E) : ∃ q : ℚ, ψf E x = Real.fourierChar q :=
  TauCeti.GlobalNumberFields.exists_finiteAdeleAddChar_eq_fourierChar x

variable {E} in
/-- The pairing given by `ψf E`, the finite part of the standard additive character, separates
finite adeles: if `ψf E (t * a) = ψf E (t * b)` for all finite adeles `t`, then `a = b`. -/
lemma eq_of_forall_ψf_mul_eq {a b : 𝔸f E} (hab : ∀ t : 𝔸f E, ψf E (t * a) = ψf E (t * b)) :
    a = b := by
  refine eq_of_sub_eq_zero
    (TauCeti.GlobalNumberFields.eq_zero_of_forall_finiteAdeleAddChar_algebraMap_mul_eq_one ?_)
  intro t
  change ψf E ((t : 𝔸f E) * (a - b)) = 1
  rw [mul_sub, map_sub_eq_div, hab (t : 𝔸f E), div_self']

/-- The standard additive character of `New.𝔸 E` (the adele ring when E is totally complex): the
product of exp(−2πi ∑_w 2 Re x_w) over the infinite places and ψ_f of the finite part. -/
def stdAddChar : AddChar (𝔸 E) Circle where
  toFun x := 𝐞 (-∑ w : InfinitePlace E, 2 * (x.1 w).re) * ψf E x.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    simp [mul_add, Finset.sum_add_distrib, map_add_eq_mul]
    grind

variable {E} {n : Type*} (w : FinPlace E) [Fintype n] [DecidableEq n] (J : Matrix n n ℂ)

instance : PolishSpace (U J) where

instance : LocallyCompactSpace (U J) := inferInstance

instance : MeasureSpace (LocField w) where
  -- the Haar measure that gives the local ring of integers mass one
  volume :=
    addHaarMeasure ⟨⟨LocInt w, isCompact_LocInt w⟩,
      (Valued.isOpen_integer (LocField w)).interior_eq.substr (by simp)⟩

instance : IsAddHaarMeasure (volume (α := LocField w)) := isAddHaarMeasure_addHaarMeasure _

/-- The chosen Haar measure on the completion `E_w` gives its ring of integers mass one. -/
@[simp]
lemma volume_LocInt : volume (LocInt w : Set (LocField w)) = 1 := addHaarMeasure_self

/-- The number `volÔ E` is nonzero. -/
@[simp]
lemma volÔ_ne_zero : volÔ E ≠ 0 := by simp [volÔ, discr_ne_zero]

instance : MeasureSpace (𝔸f E) where
  -- the Haar measure that gives `Ô E` the mass `volÔ E`
  volume := volÔ E • addHaarMeasure ⟨⟨Ô E, isCompact_Ô⟩, by simp [isOpen_Ô.interior_eq]⟩

instance : IsAddHaarMeasure (volume (α := 𝔸f E)) := .nnreal_smul _ (by simp)

/-- For the chosen Haar measure on the finite adeles of E, the ring Ô of integral finite adeles
has volume 2^{r₂}/√|disc E|. -/
@[simp]
lemma volume_Ô : volume (Ô E : Set (𝔸f E)) = volÔ E := by
  let K : TopologicalSpace.PositiveCompacts (𝔸f E) :=
    ⟨⟨Ô E, isCompact_Ô⟩, by simp [isOpen_Ô.interior_eq]⟩
  -- unfold the instance that defines `volume`
  change (volÔ E • addHaarMeasure K) (K : Set (𝔸f E)) = volÔ E
  simp [addHaarMeasure_self]

/-! ### The finite character, and further instances -/

/-- On an element `a` of `E` the finite character `ψf` takes the value `exp (2πi Tr_{E/ℚ} a)`. -/
lemma ψf_coe (a : E) : ψf E a = 𝐞 (trace ℚ E a) := by
  rw [ψf, TauCeti.GlobalNumberFields.finiteAdeleAddChar_algebraMap,
    TauCeti.numberFieldTraceChar_apply]

/-- The finite character `ψf` is trivial on the ring `Ô E` of integral finite adeles. -/
lemma ψf_eq_one_of_mem {x : 𝔸f E} (h : x ∈ Ô E) : ψf E x = 1 :=
  TauCeti.GlobalNumberFields.finiteAdeleAddChar_apply_of_mem_integralAdeles h

instance : SigmaFinite (volume (α := 𝔸f E)) := inferInstance

deriving instance T2Space for 𝔸f E

deriving instance SecondCountableTopology, T2Space for 𝔸 E

deriving instance PolishSpace, LocallyCompactSpace, BorelSpace, IsTopologicalRing,
  MeasurableSingletonClass for 𝔸 E

instance : SigmaFinite (volume (α := 𝔸 E)) := inferInstance

/-- The measure `volume` on `New.𝔸 E` (the adeles, when E is totally complex) is an additive Haar
measure. -/
instance isAddHaarMeasure_𝔸 : IsAddHaarMeasure (volume (α := 𝔸 E)) :=
  prod.instIsAddHaarMeasure volume volume

end New

end AdditiveCharDefs

/-! ## Rational points as a cocompact lattice of covolume one -/

section RationalLattice

open NumberField MeasureTheory InfinitePlace IsTotallyComplex Metric Matrix QuotientAddGroup
open scoped Pointwise

namespace New

/-- A complex embedding `φ` is the chosen embedding `Φ` of its place or the conjugate of it. -/
lemma Φ_mk_eq_or_star_eq {E : Type*} [Field E] [PlaceEmbedding E] (φ : E →+* ℂ) :
    Φ (InfinitePlace.mk φ) = φ ∨ star (Φ (InfinitePlace.mk φ)) = φ :=
  mk_eq_iff.mp (mk_Φ _)

/-- If the complex embeddings `φ` and `ψ` induce the same infinite place, the identity or complex
conjugation carries `φ` to `ψ` by a volume-preserving `ℝ`-algebra automorphism of `ℂ`. -/
lemma exists_measurePreserving_algEquiv_of_mk_eq {K : Type*} [Field K] (φ ψ : K →+* ℂ)
    (h : InfinitePlace.mk φ = InfinitePlace.mk ψ) :
    ∃ σ : ℂ ≃ₐ[ℝ] ℂ, MeasurePreserving σ ∧ ∀ x : K, σ (φ x) = ψ x := by
  rcases mk_eq_iff.mp h with h | h
  · exact ⟨AlgEquiv.refl, MeasurePreserving.id _, fun x ↦ DFunLike.congr_fun h x⟩
  · exact ⟨Complex.conjAe, Complex.conjLIE.measurePreserving, fun x ↦ DFunLike.congr_fun h x⟩

variable (E : Type*) [Field E] [PlaceEmbedding E] [NumberField E] (m n : Type*)
  {B I : Type*} [AddCommGroup B] [AddCommGroup I] [TopologicalSpace B]
  (f : I →+ B) (C : Set B) [MeasureSpace B]

/-! ### Rational points, fundamental domains and lattices -/

/-- The image of E in its adeles under the diagonal embedding, as an additive subgroup. -/
def ratAdeles : AddSubgroup (𝔸 E) := (toAdele (E := E)).toAddMonoidHom.range

/-- The additive subgroup of adelic vectors indexed by n that is the image of E^n under the
coordinatewise diagonal embedding. -/
def ratVectors : AddSubgroup (n → 𝔸 E) := ((toAdele (E := E)).toAddMonoidHom.compLeft n).range

/-- The additive subgroup of m×n adelic matrices that is the image of the m×n matrices over E
under the entrywise diagonal embedding. -/
def ratMatrices : AddSubgroup (Matrix m n (𝔸 E)) :=
  (toAdele (E := E)).toAddMonoidHom.mapMatrix (m := m) (n := n).range

/-- For an additive map `f : I →+ B` and a set `C` in `B`: `C` is compact and contains a measurable
set `D` of volume one such that every `x` in `B` has exactly one `a` in `I` with `f a + x ∈ D`. -/
def HasFundDomain : Prop :=
  IsCompact C ∧ ∃ D ⊆ C, MeasurableSet D ∧ volume D = 1 ∧ ∀ x : B, ∃! a : I, f a + x ∈ D

/-- A lattice of covolume one: a discrete subgroup `Λ` of `B` with `B ⧸ Λ` compact and of quotient
measure one, such that the translates of one compact set by `Λ` cover `B`. -/
class IsCovolOneLattice (Λ : AddSubgroup B) extends DiscreteTopology Λ, CompactSpace (B ⧸ Λ),
  IsProbabilityMeasure Λ.quotMeasure where
  /-- Some compact set meets every coset of `Λ`. -/
  exists_compact_cover (Λ) : Λ.IsCocompact

variable {f} in
/-- If the range of `f` is a covolume-one lattice, there is a compact set into which every point
can be translated by the image of an element of the source of `f`. -/
lemma IsCovolOneLattice.exists_compact_cover_of_range (Λ : AddSubgroup B) [IsCovolOneLattice Λ]
    (hf : f.range = Λ) :
    ∃ K : Set B, IsCompact K ∧ ∀ x : B, ∃ y : I, f y + x ∈ K := by
  obtain ⟨K, hK, h_cover⟩ := IsCovolOneLattice.exists_compact_cover Λ
  refine ⟨K, hK, fun x ↦ ?_⟩
  obtain ⟨g, hg, hx⟩ := h_cover x
  obtain ⟨y, rfl⟩ := AddMonoidHom.mem_range.mp (hf.symm ▸ hg)
  exact ⟨y, hx⟩

variable {E m n f C}

/-- A vector of adeles lies in `ratVectors E n` iff every entry lies in `ratAdeles E`. -/
lemma mem_ratVectors {x : n → 𝔸 E} : x ∈ ratVectors E n ↔ ∀ i : n, x i ∈ ratAdeles E := by
  simp [ratVectors, ratAdeles, funext_iff, Classical.skolem]

/-- A matrix of adeles lies in `ratMatrices E m n` iff every entry lies in `ratAdeles E`. -/
lemma mem_ratMatrices {x : Matrix m n (𝔸 E)} :
    x ∈ ratMatrices E m n ↔ ∀ (i : m) (j : n), x i j ∈ ratAdeles E := by
  simp [ratMatrices, ratAdeles, ← ext_iff, Classical.skolem, of.exists_congr_left]

/-- The diagonal adele of `2⁻¹` added to itself equals `1`. -/
@[simp, grind .]
lemma toAdele_half_add_half : toAdele (2⁻¹ : E) + toAdele (2⁻¹ : E) = 1 := by
  norm_num [← map_add]

/-- The diagonal adele of `x⁻¹` times that of `x` equals `1` for any nonzero `x : E`. -/
@[grind .]
lemma toAdele_inv_mul_cancel {x : E} (hx : x ≠ 0) : toAdele x⁻¹ * toAdele x = 1 := by
  simp [← map_mul, hx]

variable [IsTotallyComplex E] [Fintype n] [IsTopologicalAddGroup B]

/-! ### From a fundamental domain to a lattice -/

omit [MeasureSpace B] [IsTopologicalAddGroup B] in
/-- If every point of `B` can be translated by an element of `H` into a compact set `C`, then the
quotient `B ⧸ H` is compact. -/
private lemma compactSpace_quotient_of_exists_add_mem {H : AddSubgroup B} {C : Set B}
    (hC : IsCompact C) (h_cover : ∀ x : B, ∃ γ ∈ H, γ + x ∈ C) : CompactSpace (B ⧸ H) := by
  have h_image : ((↑) : B → B ⧸ H) '' C = Set.univ := top_unique fun q _ ↦
    let ⟨γ, hγ, h_mem⟩ := h_cover q.out
    ⟨γ + q.out, h_mem, by simp [hγ]⟩
  rw [← isCompact_univ_iff, ← h_image]
  exact hC.image continuous_mk

omit [IsTopologicalAddGroup B] in
/-- If a compact set `C` contains a fundamental domain of volume one for `f : I →+ B`
(`HasFundDomain f C`), then for a finite index type `n` the power `C^n` contains one for the
coordinatewise map `(n → I) →+ (n → B)`. -/
lemma HasFundDomain.pi [SigmaFinite (volume : Measure B)] (h : HasFundDomain f C) :
    HasFundDomain (f.compLeft n) (Set.pi Set.univ fun _ : n ↦ C) := by
  -- A power of the fundamental domain `D ⊆ C` is a fundamental domain in the power of `C`.
  obtain ⟨hC, D, hDC, hD_meas, hD_vol, h_uniq⟩ := h
  refine ⟨isCompact_univ_pi fun _ ↦ hC, .pi .univ fun _ ↦ D, Set.pi_mono fun _ _ ↦ hDC,
    .univ_pi fun _ ↦ hD_meas, by simp [volume, hD_vol], fun x ↦ ?_⟩
  choose a ha ha_uniq using fun i : n ↦ h_uniq (x i)
  exact ⟨a, fun i _ ↦ ha i, fun b hb ↦ funext fun i ↦ ha_uniq i (b i) (hb i trivial)⟩

section

variable [SecondCountableTopology B] [LocallyCompactSpace B] [(volume (α := B)).IsAddHaarMeasure]

/-- If `f : I →+ B` has a measurable fundamental domain of volume one (`HasFundDomain f C`), then
its image `f.range` is discrete. -/
private lemma HasFundDomain.discreteTopology_range [BorelSpace B]
    (h : HasFundDomain f C) : DiscreteTopology f.range := by
  obtain ⟨-, D, -, hD_meas, hD_vol, h_uniq⟩ := h
  -- Discreteness: `D - D` is a neighbourhood of `0` (Steinhaus) and meets the image only in `0`.
  have h_nhds : D - D ∈ nhds (0 : B) :=
    volume.sub_mem_nhds_zero_of_addHaar_pos D hD_meas (by simp [hD_vol])
  refine discreteTopology_of_isOpen_singleton_zero ((⊥ : AddSubgroup f.range).isOpen_of_mem_nhds
    ((mem_nhds_induced ((↑) : f.range → B) 0 _).2 ⟨D - D, h_nhds, ?_⟩))
  rintro ⟨_, a, rfl⟩ ⟨x, _, y, _, hxy : x - y = f a⟩
  have ha_mem : f a + y ∈ D := by rwa [← hxy, sub_add_cancel]
  simp [(h_uniq y).unique ha_mem (show f 0 + y ∈ D by simpa)]

variable [T2Space B] in
/-- Let `f : I →+ B` be additive, `B` a second countable locally compact Hausdorff abelian group
with Haar measure. If the compact set `C` contains a measurable `D` of volume one whose translates
by the `f a` partition `B` (`HasFundDomain f C`), then the image of `f` is a lattice of covolume
one: it is discrete and cocompact, with quotient measure of mass one. -/
lemma HasFundDomain.isCovolOneLattice [BorelSpace B]
    (h : HasFundDomain f C) : IsCovolOneLattice f.range := by
  have h_disc : DiscreteTopology f.range := HasFundDomain.discreteTopology_range h
  obtain ⟨hC, D, hDC, hD_meas, hD_vol, h_uniq⟩ := h
  -- Every point is moved into `C` by the image; hence the quotient is the image of `C`.
  have h_cover (x : B) : ∃ γ ∈ f.range, γ + x ∈ C := by
    simpa using (h_uniq x).exists.imp fun a ha ↦ hDC ha
  have h_cpt : CompactSpace (B ⧸ f.range) := compactSpace_quotient_of_exists_add_mem hC h_cover
  -- Each orbit meets `D` exactly once.
  have h_once (x : B) : ∫⁻ γ : f.range, D.indicator 1 (γ +ᵥ x) ∂.count = 1 := by
    obtain ⟨a, ha, ha_uniq⟩ := h_uniq x
    rw [lintegral_count, tsum_eq_single ⟨f a, a, rfl⟩]
    · simp [f.range.vadd_def, ha]
    · rintro ⟨_, b, rfl⟩ hb
      exact Set.indicator_of_notMem (fun h_mem ↦ hb (by simp [ha_uniq b h_mem])) _
  -- Unfolding the integral of the indicator of `D`: the quotient has the volume of `D`.
  have h_mass : f.range.quotMeasure volume Set.univ = 1 := by
    simpa [h_once, hD_meas, Set.univ_inter, hD_vol] using
      lintegral_addOrbitMeasure_lintegral (ν := .count) (H := f.range) (μ := volume)
        (measurable_one.indicator hD_meas)
  exact
    { toDiscreteTopology := h_disc, toCompactSpace := h_cpt,
      toIsProbabilityMeasure := ⟨h_mass⟩, exists_compact_cover := ⟨C, hC, h_cover⟩ }

end

/-! ### The rational points of the adeles and finiteness in compact sets -/

open scoped Classical in
/-- Let `E` be a totally complex number field, with a chosen complex embedding `Φ v` for each
infinite place `v`. Some volume-preserving ℝ-linear isomorphism from the Minkowski space of `E` to
`InfinitePlace E → ℂ` sends the Minkowski embedding of each `x : E` to the family `(Φ v x)_v`. -/
lemma exists_mixedEquiv :
    ∃ e : mixedEmbedding.mixedSpace E ≃ₗ[ℝ] (InfinitePlace E → ℂ),
      MeasurePreserving e ∧ ∀ x : E, e (mixedEmbedding E x) = fun v : InfinitePlace E ↦ Φ v x := by
  -- No real places, so Minkowski space is its complex factor; conjugate at places where needed.
  have : IsEmpty {v : InfinitePlace E // v.IsReal} := ⟨by simp [isComplex]⟩
  choose σ hσ hΦ using fun v : InfinitePlace E ↦
    exists_measurePreserving_algEquiv_of_mk_eq v.embedding (Φ v) (by simp)
  let ι : {v : InfinitePlace E // v.IsComplex} ≃ InfinitePlace E := .subtypeUnivEquiv isComplex
  exact ⟨.uniqueProd ≪≫ₗ .funCongrLeft ℝ ℂ ι.symm ≪≫ₗ .piCongrRight fun v ↦ (σ v).toLinearEquiv,
    (volume_preserving_pi hσ).comp <|
      (volume_preserving_arrowCongr' ι (.refl ℂ) (.id _)).comp ⟨measurable_snd, by simp [volume]⟩,
    fun x ↦ funext fun v ↦ hΦ v x⟩

/-- For a totally complex number field `E`, its integral basis maps under the embeddings `Φ w`
to an `ℝ`-basis of `InfinitePlace E → ℂ`. -/
lemma exists_basis_Φ :
    ∃ d : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 E)) ℝ (InfinitePlace E → ℂ),
      ∀ i, d i = fun w ↦ Φ w (RingOfIntegers.basis E i).val := by
  obtain ⟨e, -, he⟩ := exists_mixedEquiv (E := E)
  exact ⟨(mixedEmbedding.latticeBasis E).map e, by simp [he]⟩

open scoped Classical in
/-- Let `K` be a number field and `φ : K → V` a ring homomorphism. Let `e` be a volume-preserving
ℝ-linear isomorphism from the Minkowski space of `K` to `V` that turns the Minkowski embedding into
`φ`. Then for some `R > 0` the closed ball of radius `R` in `V` times the integral finite adeles
`Ô K` is compact and contains a fundamental domain of volume one (`New.HasFundDomain`) for the map
`K → V × 𝔸f K` given by `φ` and the diagonal embedding into the finite adeles. -/
lemma exists_hasFundDomain {K V : Type*} [NormedRing V] [NormedSpace ℝ V] [ProperSpace V]
    [MeasureSpace V] [BorelSpace V] [Field K] [NumberField K] (φ : K →+* V)
    (e : mixedEmbedding.mixedSpace K ≃ₗ[ℝ] V) (he : MeasurePreserving e)
    (h_emb : ∀ a : K, e (mixedEmbedding K a) = φ a) :
    ∃ R > (0 : ℝ), HasFundDomain (φ.prod (algebraMap K (𝔸f K))).toAddMonoidHom
      (closedBall (0 : V) R ×ˢ Ô K) := by
  -- `exists_fundDomain_prod` for the unit ideal gives a bounded `F` of volume `2 ^ (-r₂) √|disc K|`
  -- with `F ×ˢ Ô K` a fundamental domain.
  have h_integral (a : K) : algebraMap K (𝔸f K) a ∈ Ô K ↔
      a ∈ (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    simp [IsIntegralClosure.isIntegral_iff (A := 𝓞 K)]
  obtain ⟨F, h_meas, h_bounded, h_vol, h_unique⟩ :
      ∃ F : Set V, MeasurableSet F ∧ Bornology.IsBounded F ∧
        volume F = ENNReal.ofReal (1 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K).absNorm *
          (2⁻¹ ^ nrComplexPlaces K * ‖NumberField.discr K‖₊.sqrt) ∧
        ∀ x : V × 𝔸f K, ∃! a : K, (φ a, algebraMap K (𝔸f K) a) + x ∈ F ×ˢ (Ô K : Set (𝔸f K)) :=
    exists_fundDomain_prod (φ.prod (algebraMap K (𝔸f K))).toAddMonoidHom (Ô K).toAddSubgroup 1
      h_integral exists_sub_mem_Ô e he h_emb
  obtain ⟨R, hR, h_ball⟩ := h_bounded.subset_closedBall_lt 0 0
  refine ⟨R, hR, (isCompact_closedBall 0 R).prod isCompact_Ô, F ×ˢ Ô K, Set.prod_mono_left h_ball,
    h_meas.prod isOpen_Ô.measurableSet, ?_, h_unique⟩
  -- The mass `volÔ` of `Ô K` is the inverse of the volume of `F`.
  show volume (F ×ˢ (Ô K : Set (𝔸f K))) = 1
  rw [Measure.volume_eq_prod, Measure.prod_prod, h_vol, volume_Ô]
  simp [← ENNReal.toReal_eq_one_iff, volÔ, field, discr_ne_zero]

open scoped Classical in
/-- Let `E` be a totally complex number field with chosen embeddings at the infinite places. For
some `R > 0`, the closed ball of radius `R` in the infinite part `InfinitePlace E → ℂ` times the
integral finite adeles `Ô E` is compact and contains a fundamental domain of volume one
(`HasFundDomain`) for `E` acting on its adeles through the diagonal embedding `toAdele`. -/
lemma exists_hasFundDomain_toAdele :
    ∃ R > (0 : ℝ), HasFundDomain (toAdele : E →+* 𝔸 E).toAddMonoidHom
      (closedBall (0 : InfinitePlace E → ℂ) R ×ˢ Ô E) := by
  let ⟨e, he, h_emb⟩ := exists_mixedEquiv (E := E)
  exact exists_hasFundDomain (RingHom.pi Φ : E →+* (InfinitePlace E → ℂ)) e he h_emb

/-- For totally complex `E` the rational points `New.ratAdeles E` form a lattice of covolume one in
the adeles of `E`: a discrete subgroup whose compact quotient has measure one. -/
instance isCovolOneLattice_ratAdeles : IsCovolOneLattice (ratAdeles E) := by
  obtain ⟨R, -, h_dom⟩ := exists_hasFundDomain_toAdele (E := E)
  exact h_dom.isCovolOneLattice

/-- For totally complex `E` and finite `n` the rational vectors `New.ratVectors E n` form a lattice
of covolume one in the adelic vectors indexed by `n`. -/
instance isCovolOneLattice_ratVectors : IsCovolOneLattice (ratVectors E n) := by
  obtain ⟨R, -, h_dom⟩ := exists_hasFundDomain_toAdele (E := E)
  exact h_dom.pi.isCovolOneLattice

/-- For totally complex `E` and finite `m`, `n` the rational matrices `New.ratMatrices E m n` form
a lattice of covolume one in the adelic `m × n` matrices. -/
instance isCovolOneLattice_ratMatrices [Fintype m] : IsCovolOneLattice (ratMatrices E m n) := by
  obtain ⟨R, -, h_dom⟩ := exists_hasFundDomain_toAdele (E := E)
  -- a matrix is a family of rows, and its volume is the product volume, so the power is taken twice
  apply HasFundDomain.isCovolOneLattice (f := (toAdele (E := E)).toAddMonoidHom.mapMatrix)
  rw [HasFundDomain, volume_matrix_eq_pi]
  exact h_dom.pi.pi

/-- An injective additive map `f` into a Hausdorff topological group, with discrete image, sends
only finitely many points into a given compact set. -/
lemma finite_preimage_of_discreteTopology_range {B I : Type*} [AddCommGroup B] [AddCommGroup I]
    [TopologicalSpace B] [IsTopologicalAddGroup B] {f : I →+ B} {C : Set B}
    (hf_inj : Function.Injective f) (h_disc : DiscreteTopology f.range) (hC : IsCompact C) :
    (f ⁻¹' C).Finite := by
  -- `f` tends to infinity along the cofinite filter
  simpa using f.tendsto_coe_cofinite_of_isDiscrete hf_inj ⟨h_disc⟩ hC.compl_mem_cocompact

/-- Let `f : I →+ B` be an injective additive map whose image is a lattice of covolume one in `B`
(discrete, with compact quotient of measure one). Then for every compact set `C`, only finitely many
`a` in `I` have `f a ∈ C`. -/
lemma IsCovolOneLattice.finite_preimage (h : IsCovolOneLattice f.range)
    (hf_inj : Function.Injective f) (hC : IsCompact C) : (f ⁻¹' C).Finite :=
  finite_preimage_of_discreteTopology_range hf_inj h.toDiscreteTopology hC

/-- For totally complex `E`, a compact set of adeles contains the diagonal images of only finitely
many elements of `E`. -/
lemma finite_setOf_toAdele_mem {K : Set (𝔸 E)} (hK : IsCompact K) :
    {x : E | toAdele x ∈ K}.Finite :=
  (isCovolOneLattice_ratAdeles (E := E)).finite_preimage (toAdele (E := E)).injective hK

/-- For totally complex `E` and finite `n`, a compact set of adelic vectors indexed by `n` contains
the coordinatewise diagonal images of only finitely many vectors over `E`. -/
lemma isCovolOneLattice_ratVectors.finite_preimage {K : Set (n → 𝔸 E)} (hK : IsCompact K) :
    {ξ : n → E | toAdele ∘ ξ ∈ K}.Finite :=
  IsCovolOneLattice.finite_preimage (isCovolOneLattice_ratVectors (E := E) (n := n))
    (toAdele (E := E)).injective.comp_left hK

/-- For totally complex `E` and finite `m`, `n`, a compact set of adelic `m × n` matrices contains
the entrywise diagonal images of only finitely many matrices over `E`. -/
lemma finite_setOf_map_toAdele_mem [Fintype m] {K : Set (Matrix m n (𝔸 E))} (hK : IsCompact K) :
    {A : Matrix m n E | A.map toAdele ∈ K}.Finite :=
  (isCovolOneLattice_ratMatrices (E := E) (m := m) (n := n)).finite_preimage
    (Matrix.map_injective (toAdele (E := E)).injective) hK

variable [T2Space B] [StarAddMonoid B] [ContinuousStar B]

instance : IsClosed (X := B) (selfAdjoint B) := isClosed_fixedPoints continuous_star

end New

end RationalLattice

end
