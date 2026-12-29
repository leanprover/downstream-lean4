module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.Order.Star.Int
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Algebra.Group.Units -- shake: keep (needed public by an exposed definition)
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
import TauCeti.Analysis.Matrix.Exponential.UnitaryGroupOf
import TauCeti.Data.Finset.Basic
import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic
public import Lib.DiscreteSeries.Haar.CayleyChart

/-!
# Harish-Chandra parameters, c_λ, deg_λ, e_λ and holomorphic discrete series

This file collects the definitions behind the discrete series of `G = New.USign ε`. A Harish-Chandra
parameter `λ` is stored as the integer vector `l = 2λ`, and the root `e_i - e_j` is positive when
`l j < l i`. The file proves elementary identities for `ρ`, `λ + ρ` and `Λ = λ + ρ - 2ρ_c`, and for
the gap condition. It then sets up Borel matrices, weights and holomorphic functions of weight `u`
for the holomorphic discrete series.

## Main definitions and results

* `New.HCParam.HasGap`, `New.HCParam.HasLargeGap`: `λ` is regular, each `λ i` lies in
  `(n - 1) / 2 + ℤ`, and entries of `λ` with opposite signs `ε` are far apart, at least by the gap.
* `New.paramAddRho`, `New.HCParam.lowestKType`, `New.HCParam.casimirValue`, `New.weylDimensionPoly`:
  `λ + ρ`, `λ + ρ - 2ρ_c`, `|λ|² - |ρ|²` and the product of the positive roots at `λ` divided by
  `∏_{i < n} i!`.
* `New.weightMinors`, `New.HCParam.flenstedJensen`, `New.HCParam.dsCoeff`: a product of principal
  minors (`New.principalMinor`), Flensted-Jensen's integral of such products over `K`, and the
  function `c_λ` that it defines.
* `New.HCParam.formalDegree`, `New.HCParam.dsKernel`: `deg_λ = (∫ |c_λ|²)⁻¹` for the measure
  `New.haarU`, and `e_λ = deg_λ * conj c_λ`.
* `New.IsPosFirstOrder`, `New.IsKDominant`, `New.HasHolGap`: the indices of sign `1` come first; a
  weight does not increase within a block; a weight jumps up by at least `γ` from the first block to
  the second.
* `New.HCParam.ofHolWeight`: the doubled parameter `2 w + 2 ρ`; when `w` is `K`-dominant with a
  large gap between the blocks, that of the holomorphic discrete series with lowest `K`-type `w`.
* `New.IsHolOfWeight`: a function on a product of copies of the group extends analytically to the
  products `h * b`, `b` invertible triangular, transforming under `b` by the character of weight
  `u`; an optional second sign vector restricts `h` and `b` to block diagonal matrices.
* `New.mem_blockDiagAlg`, `New.blockDiagPart_eq`, `New.mem_maxCompactU`: elementary
  characterisations of `New.blockDiagAlg ε`, `New.blockDiagPart ε` and `New.maxCompactU ε`, the
  diagonal torus `New.diagTorusK`, and the probability and Haar measure instances on `New.haarK ε`.

Notions from other files:
* `New.USign`: for a vector of signs `ε`, the unitary group `U(J)` of the diagonal matrix
  `J = New.signMatrix ε` with entries `ε i`.
* `New.principalMinor`: the determinant of the square submatrix on the indices with a given
  property.
* `New.haarU`: a measure on `U(J)` obtained from Lebesgue measure by a Cayley chart; a Haar measure
  for a hermitian involution `J`.

## Relation to the literature

The definitions are part of three known results, each treated in another file:
* Flensted-Jensen's function as the coefficient of the lowest K-type of a discrete series, in
  `Lib.DiscreteSeries.FlenstedJensen.PsiKTypes`;
* the lowest K-type and the Casimir value determine a discrete series coefficient, in
  `Lib.DiscreteSeries.Rigidity.HighestVectorsAndFiltration`;
* the highest coefficient of a holomorphic discrete series and its reproducing property, in
  `Lib.DiscreteSeries.Holomorphic.HighestVectorExtension`.
-/

@[expose] public section

noncomputable section

/-!
## Harish-Chandra parameters, discrete series coefficients, formal degrees

* `New.maxCompactU`, `New.haarK`: the subgroup `K = G ∩ U(n)` and its Haar measure of mass one.
-/

section DiscreteSeriesDefs

open Matrix MeasureTheory Finset Fintype Equiv Int ComplexConjugate Norms.Operator

namespace New

variable {n : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ) (l : n → ℤ) (J g : Matrix n n ℂ)

/-! ### The Lie algebra and the exponential map -/

/-- The Lie algebra of `U(J)`: the real vector space of complex matrices `X` with
`Xᴴ * J + J * X = 0`. -/
def unitaryLie : Submodule ℝ (Matrix n n ℂ) where
  carrier := {X : Matrix n n ℂ | Xᴴ * J + J * X = 0}
  add_mem' := by grind [conjTranspose_add, add_mul, mul_add]
  zero_mem' := by simp
  smul_mem' := by simp_all [star_trivial, ← smul_add]

/-- For `X` with `Xᴴ * J + J * X = 0`, the matrix exponential of `X` as an element of the group
`U(J)`. -/
@[simps! coe_val]
def expU {J : Matrix n n ℂ} (X : unitaryLie J) : U J where
  val := X.val.isUnit_exp.unit
  property := by
    let Y : unitaryLieAlgebraOf J :=
      ⟨X.val, mem_unitaryLieAlgebraOf_iff.2 (eq_neg_of_add_eq_zero_left X.property)⟩
    simpa only [mem_unitaryGroupOf_iff, TauCeti.coe_expU, IsUnit.unit_spec] using
      (TauCeti.expU Y).property

/-! ### Parameters and weights -/

/-- The product over all integers `t` of the principal minor of `g` on `{i | t ≤ l i}`, each factor
with `t ≤ 0` divided by `det g`. For invertible `g` almost all factors are `1`. For a dominant
weight `l` it is the coefficient of a highest vector of weight `l`. -/
def weightMinors : ℂ := ∏ᶠ t : ℤ, principalMinor g (fun i ↦ t ≤ l i) / if t ≤ 0 then g.det else 1

/-- The gap `500 n³ + A`, where `n` is the number of indices. -/
abbrev gapThreshold (n : Type*) [Fintype n] (A : ℕ) : ℕ := 500 * Fintype.card n ^ 3 + A

/-- The vector with i-th entry #{j : r(i,j), l_j < l_i} − #{j : r(i,j), l_i < l_j}: the sum of
those roots e_i − e_j selected by r that are positive for l, when r is symmetric. -/
def twoRho (r : n → n → Prop) [DecidableRel r] (i : n) : ℤ :=
  (#{j : n | r i j ∧ l j < l i} - #{j : n | r i j ∧ l i < l j} : ℤ)

omit [DecidableEq n] in
/-- For an integer vector `l`, the sum `2ρ = twoRho l ⊤` of all roots that are positive for `l` has
its entries in the strict order of those of `l`. -/
theorem twoRho_lt_twoRho {l : n → ℤ} {a b : n} (hab : l a < l b) : twoRho l ⊤ a < twoRho l ⊤ b := by
  have h_gap : 2 ≤ twoRho l ⊤ b - twoRho l ⊤ a := by
    simpa [twoRho, TauCeti.twoRhoOn_def] using
      TauCeti.two_le_twoRhoOn_sub_twoRhoOn l (fun _ _ ↦ True) (fun _ ↦ Iff.rfl)
        trivial trivial hab
  omega

/-- The integer vector with entries (l_i + 2ρ_i)/2 rounded down, ρ the half sum of roots
positive for l; it is λ+ρ for a parameter l = 2λ. -/
def paramAddRho (i : n) : ℤ := (l i + twoRho l ⊤ i) / 2

/-- The product of `λ i - λ j` over the pairs with `λ j < λ i`, divided by `∏_{i < card n} i!`, for
`l = 2λ`. -/
def weylDimensionPoly : ℝ :=
  (∏ i : n, ∏ j : n with l j < l i, (l i - l j : ℝ) / 2) /
    ∏ i ∈ Finset.range (Fintype.card n), ↑i.factorial

/-! ### The compact subgroup -/

/-- The subgroup U(diag ε)∩U(n) of U(diag ε), consisting of the elements that are unitary
matrices. -/
def maxCompactU : Subgroup (U (signMatrix ε)) := (U 1).subgroupOf (U (signMatrix ε))

/-- The maximal compact subgroup `maxCompactU ε = U(diag ε) ∩ U(n)` is compact, as a closed
subgroup of the compact unitary group `U 1`. -/
instance : CompactSpace (maxCompactU ε) :=
  ((isClosed_unitaryGroupOf _).isClosedEmbedding_subtypeVal.restrictPreimage _).compactSpace
    (Y := U 1)

/-- The Haar measure of total mass one on the compact group K=U(diag ε)∩U(n). -/
def haarK : Measure (maxCompactU ε) := Measure.haarMeasure ⊤

/-! ### Block diagonal parts, parameters and discrete series coefficients -/

/-- The continuous linear map that keeps the entries `(i, j)` of a matrix with `r i j` and puts `0`
elsewhere. -/
@[simp]
def entryMask {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (r : n → n → Prop)
    [DecidableRel r] : Matrix n n 𝕜 →L[𝕜] Matrix n n 𝕜 :=
  LinearMap.toContinuousLinearMap
    ({ toFun Z := Matrix.of fun i j ↦ if r i j then Z i j else 0
       map_add' := by aesop
       map_smul' := by aesop } : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜)

/-- For signs ε, the continuous linear map that keeps the entries (i, j) of a matrix with ε_i=ε_j
and puts zero elsewhere. -/
def blockDiagPart : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := entryMask fun i j ↦ ε i = ε j

/-- Integer vectors indexed by n, attached to the signs ε; they serve as doubled Harish-Chandra
parameters l = 2λ and as integral weights of U(diag ε). -/
abbrev HCParam {n : Type*} (_ : n → ℤˣ) : Type _ := n → ℤ

/-- The integer vector l, regarded as a doubled parameter or weight for the signs ε. -/
abbrev toHCParam : HCParam ε := l

namespace HCParam

variable {ε : n → ℤˣ} (l : HCParam ε) (g z : Matrix n n ℂ)

/-- The same integer vector l, regarded for the signs all equal to 1, that is for the compact
group U(n). -/
abbrev compactForm : HCParam (1 : n → ℤˣ) := toHCParam 1 l

/-- The integral ∫_K |m_l(k)|² dk over K = U(diag ε)∩U(n) with total mass one, where
m_l = `New.weightMinors l` is the product of principal minors of weight l. -/
abbrev kTypeNormSq : ℝ := ∫ k : maxCompactU ε, ‖weightMinors l k.val‖ ^ 2 ∂haarK ε

/-- The vector `l = 2λ` is a parameter of gap `h`: its entries are distinct and congruent to
`card n - 1` mod 2, and `|λ i - λ j| ≥ h` whenever `ε i ≠ ε j`. -/
class HasGap (h : outParam ℕ) where
  /-- The entries of `l = 2λ` are distinct. -/
  injective : Function.Injective l
  /-- Each entry of `l` has the parity of `card n - 1`, that is, `λ i ∈ (card n - 1) / 2 + ℤ`. -/
  parity (i : n) : Even (l i + Fintype.card n - 1)
  /-- Entries of `λ` with different signs `ε` are at least `h` apart. -/
  gap (i j : n) : ε i ≠ ε j → 2 * h ≤ |l i - l j|

/-- The vector `l = 2λ` is a parameter for the signs `ε` with gap `500 n³ + A`. -/
abbrev HasLargeGap (A : ℕ) : Prop := l.HasGap (gapThreshold n A)

/-- The integer vector `paramAddRho l - 2ρ_c`, where `2ρ_c` is the sum of the compact roots
(`ε i = ε j`) that are positive for `l`. For a parameter `l = 2λ` it is `Λ = λ + ρ - 2ρ_c`, the
highest weight of the lowest K-type. -/
def lowestKType : HCParam ε := fun i ↦ paramAddRho l i - twoRho l (fun i j ↦ ε i = ε j) i

/-- For l = 2λ, the real number κ_λ = |λ|² − |ρ|², ρ the half sum of the roots positive for l. -/
def casimirValue : ℝ := ∑ i : n, (l i ^ 2 - twoRho l ⊤ i ^ 2 : ℝ) / 4

/-- Flensted-Jensen's integral ∫_K m_Λ(gk) conj(m_Λ(k)) / m_{−λ−ρ}(kᴴzk) dk divided by
∫_K |m_Λ|², for l = 2λ, Λ = λ+ρ−2ρ_c and m_w = `New.weightMinors w`. For a parameter l the
factor 1 / ∫_K |m_Λ|² is, by Schur's relations, the dimension of the K-type Λ. -/
def flenstedJensen : ℂ :=
  (∫ k : maxCompactU ε, weightMinors l.lowestKType (g * k.val) *
      conj (weightMinors l.lowestKType k.val) /
      weightMinors (-paramAddRho l) ((k.val : Matrix n n ℂ)ᴴ * z * k.val) ∂haarK ε) /
    l.lowestKType.kTypeNormSq

/-- The function c_λ(g) = Ξ(a, a⁻¹g) of a complex matrix g, with a the block diagonal part of g
and Ξ the normalised integral `New.HCParam.flenstedJensen`. On U(diag ε), for a parameter with a
gap, every splitting g = pzqᴴ with p, q block diagonal and z accretive gives the same value
(`New.dsCoeff_eq_integral_of_eq_mul_mul_conjTranspose`). -/
def dsCoeff : ℂ := l.flenstedJensen (blockDiagPart ε g) ((blockDiagPart ε g)⁻¹ * g)

/-- For signs ε and l=2λ, the reciprocal of the integral of |c_λ|² over U(diag ε) for the
measure `New.haarU`, which is the `volume` of that group. -/
def formalDegree : ℝ := (∫ g : USign ε, ‖l.dsCoeff g‖ ^ 2)⁻¹

/-- The complex function on U(diag ε) given by deg_λ times the complex conjugate of c_λ(g), for
l=2λ. -/
def dsKernel (g : USign ε) : ℂ := l.formalDegree * conj (l.dsCoeff g)

end HCParam

export HCParam (kTypeNormSq HasGap lowestKType flenstedJensen dsCoeff formalDegree dsKernel)

namespace Exchange

variable {α β : Type*} [Fintype α] [Fintype β] (a : α → ℤˣ) {b : β → ℤˣ}

/-! ### Counting negative signs -/

/-- The number of indices `i` with sign `a i = -1`. It is additive over `a ⊕ᵥ b`, the sign vector
`Sum.elim a b` on `α ⊕ β` (`New.Exchange.negCount_sumElim`). -/
@[local simp]
def negCount : ℕ := Fintype.card {x // a x = -1}

/-- The sign vectors `-a` and `a` have, together, as many negative signs as there are indices. -/
lemma negCount_neg_add : negCount (-a) + negCount a = Fintype.card α := by
  simp [← units_ne_iff_eq_neg, card_subtype_le]

/-- The number of negative signs of `a ⊕ᵥ b` is the sum of those of `a` and of `b`. -/
@[simp]
lemma negCount_sumElim : negCount (a ⊕ᵥ b) = negCount a + negCount b :=
  (card_congr subtypeSum).trans card_sum

/-- The constant sign vector `1` has no negative signs. -/
lemma negCount_one : negCount (1 : α → ℤˣ) = 0 := by simp

/-- The constant sign vector `-1` has a negative sign at every index. -/
lemma negCount_neg_one : negCount (-1 : α → ℤˣ) = Fintype.card α := by simp

/-- The sign vector `1` has no negative signs and `-1` has as many as there are indices. -/
@[simp]
lemma negCount_one_and_neg_one :
    negCount (1 : α → ℤˣ) = 0 ∧ negCount (-1 : α → ℤˣ) = Fintype.card α :=
  ⟨negCount_one, negCount_neg_one⟩

/-- Sign vectors on index types of the same size with equally many negative signs (`negCount`, the
number of entries `-1`) differ by a bijection of the indices. -/
lemma _root_.New.exists_equiv_comp_eq_of_negCount_eq {a : α → ℤˣ}
    (h_card : Fintype.card α = Fintype.card β)
    (h_neg : negCount a = negCount b) : ∃ e : α ≃ β, b ∘ e = a := by
  -- The fibres over `-1` have equal size by `h_neg`; by `h_card`, so have their complements.
  have h_pos : negCount (-a) = negCount (-b) := by grind [negCount_neg_add]
  have h_fiber (c : ℤˣ) : card {x // a x = c} = card {x // b x = c} := by
    rcases Int.units_eq_one_or c with rfl | rfl
    · simpa [negCount] using h_pos
    · simpa [negCount] using h_neg
  exact ⟨ofFiberEquiv fun c ↦ equivOfCardEq (h_fiber c), funext (ofFiberEquiv_map _)⟩

end Exchange

end New

end DiscreteSeriesDefs

/-!
## Arithmetic of ρ, λ + ρ, Λ and the gap condition

Elementary facts about `ρ`, and, for a Harish-Chandra parameter `l = 2λ` with signs `ε i = ±1`
(`New.HCParam.HasGap`: distinct entries `≡ n - 1` mod 2, and `|l i - l j| ≥ 2h` whenever
`ε i ≠ ε j`), about `λ + ρ` and `Λ = New.HCParam.lowestKType l`.
-/

section RhoArithmetic

open Finset Fintype

namespace New

variable {n : Type} [Fintype n] {ε : n → ℤˣ} {l : HCParam ε} {h h' : ℕ}

/-- Every entry of `New.twoRho l r`, a difference of two numbers of indices, has absolute value at
most the number of all indices. -/
theorem abs_twoRho_le (r : n → n → Prop) [DecidableRel r] (i : n) (l : n → ℤ) :
    |twoRho l r i| ≤ Fintype.card n := by
  simpa only [twoRho, TauCeti.twoRhoOn_def] using TauCeti.abs_twoRhoOn_le l r i

/-- The vector `New.twoRho l r`, whose `i`-th entry counts the `j` related to `i` by `r` with
`l j < l i` minus those with `l i < l j`, changes sign with `l`. -/
theorem twoRho_neg (r : n → n → Prop) [DecidableRel r] (i : n) (l : n → ℤ) :
    twoRho (-l) r i = -twoRho l r i := by
  simpa only [twoRho, TauCeti.twoRhoOn_def] using TauCeti.twoRhoOn_neg l r i

/-- For injective `l`, the number of indices `j` with `l j < l i`, plus the number of those with
`l i < l j`, plus one for `i` itself, is the number of all indices. -/
theorem card_lt_add_card_gt_add_one {l : n → ℤ} (hl : l.Injective) (i : n) :
    #{j : n | l j < l i} + #{j : n | l i < l j} + 1 = Fintype.card n := by
  simpa [filter_image, card_image_of_injective _ hl] using
    card_filter_lt_add_card_filter_gt_add_one (mem_image_of_mem l (mem_univ i))

variable (hg : l.HasGap h)
include hg

/-- `2(λ + ρ) = l + 2ρ`, where `2ρ = New.twoRho l ⊤` is the sum of the roots positive for `l`: for a
parameter `l = 2λ` of some gap (distinct entries congruent to `n - 1` mod 2) the division by 2 in
`New.paramAddRho l` is exact. -/
theorem two_mul_paramAddRho (i : n) :
    2 * paramAddRho l i = l i + twoRho l ⊤ i := by
  simpa only [paramAddRho, TauCeti.paramAddRho_def, twoRho, TauCeti.twoRhoOn_def, Pi.top_apply,
    Prop.top_eq_true] using TauCeti.two_mul_paramAddRho hg.injective i (hg.parity i)

/-- For a parameter `l = 2λ` of some gap `h` (distinct entries congruent to `n - 1` mod 2, those at
indices with different signs `ε` at least `2h` apart), twice
`Λ = New.HCParam.lowestKType l` is `l + 2ρ_n - 2ρ_c`. Here `ρ_n` and `ρ_c` are the half sums of
the roots `e_i - e_j` with `l j < l i` and with `ε i ≠ ε j`, respectively `ε i = ε j`, and
`New.twoRho l r` is the sum of those roots for the relation `r`. -/
@[local grind .]
theorem two_mul_lowestKType (i : n) :
    2 * l.lowestKType i =
      l i + twoRho l (fun a b : n ↦ ε a ≠ ε b) i - twoRho l (fun a b : n ↦ ε a = ε b) i := by
  -- `twoRho` of all roots is the sum of its parts with equal and with different signs.
  have h_split : twoRho l ⊤ i =
      twoRho l (fun a b : n ↦ ε a = ε b) i + twoRho l (fun a b : n ↦ ε a ≠ ε b) i := by
    simpa only [twoRho, TauCeti.twoRhoOn_def, Pi.top_apply, Prop.top_eq_true] using
      TauCeti.twoRhoOn_top_eq_add l ε i
  rw [lowestKType, mul_sub, two_mul_paramAddRho hg, h_split]
  ring

/-- If `l = 2λ` is a parameter of gap `h` for the signs `ε` (distinct entries congruent to `n - 1`
mod 2, those at indices with different signs at least `2h` apart) and `|l a| ≤ L` for all `a`,
then every entry of `Λ = New.HCParam.lowestKType l`, the vector `λ + ρ - 2ρ_c`, satisfies
`|Λ a| ≤ L + n`, where `n` is the number of indices. -/
theorem abs_lowestKType_le {L : ℕ} (hL : ∀ a : n, |l a| ≤ L) (a : n) :
    |l.lowestKType a| ≤ ↑(L + Fintype.card n) := by
  -- Twice `|Λ a|` is at most `|l a|` plus two terms `|twoRho l r a| ≤ n`.
  have h_two : 2 * l.lowestKType a = l a + twoRho l (fun a b : n ↦ ε a ≠ ε b) a -
      twoRho l (fun a b : n ↦ ε a = ε b) a := two_mul_lowestKType hg a
  have h_ne : |twoRho l (fun a b : n ↦ ε a ≠ ε b) a| ≤ Fintype.card n := abs_twoRho_le _ a l
  have h_eq : |twoRho l (fun a b : n ↦ ε a = ε b) a| ≤ Fintype.card n := abs_twoRho_le _ a l
  grind [hL a]

/-- A parameter of gap `h` is also a parameter of every smaller gap `h'`. -/
theorem HCParam.HasGap.mono (h_le : h' ≤ h) : l.HasGap h' :=
  { hg with gap i j h_ne := by linarith [hg.gap i j h_ne] }

/-- If l = 2λ is a parameter of gap h for the signs ε (distinct entries congruent to n − 1 mod 2,
those at indices with different signs at least 2h apart), then `l.compactForm`, the same vector
for the constant signs +1 (that is, for the compact group U(n)), is a parameter of gap h as
well. -/
theorem HCParam.HasGap.signs_one : l.compactForm.HasGap h :=
  { hg with gap := by simp }

/-- If `l` is a parameter of gap `h`, then so is `-l`. -/
theorem HCParam.HasGap.neg : (-l).HasGap h where
  injective := neg_injective.comp hg.injective
  parity i := by grind [hg.parity i, Pi.neg_apply]
  gap i j h_ne := by simpa [abs_sub_comm, neg_add_eq_sub] using hg.gap i j h_ne

/-- For a parameter `l` with a gap, the lowest K-type vector of `-l` is the negative of that of
`l`. -/
@[simp]
theorem lowestKType_neg : (-l).lowestKType = -l.lowestKType := by
  funext i
  -- Compare `2Λ = l + 2ρ_n - 2ρ_c` for `l` and for `-l`.
  grind [two_mul_lowestKType hg i, two_mul_lowestKType hg.neg i, twoRho_neg, Pi.neg_apply]

end New

end RhoArithmetic

/-!
## Borel matrices, K-dominance and holomorphic functions of weight u

An integer vector `o`, usually injective, orders the indices; weights are integer vectors.

* `New.IsBorelMatrix`, `New.diagChar`, `New.blockDiagAlg`, `New.diagTorus`: the matrices of the
  Borel subgroup for `o`, their characters, the algebra of block diagonal matrices and the map
  from tuples in the circle to diagonal elements of the group.
-/

namespace New

open Matrix Norms.L2Operator

variable {n Φ : Type} [Fintype n] [DecidableEq n] (ε : n → ℤˣ) (o w : n → ℤ) (b : Matrix n n ℂ)
  [Fintype Φ] (u : Φ → n → ℤ)

/-- For an integer vector w and a complex square matrix b, the product over i of the diagonal
entries b_ii raised to the power w_i. -/
def diagChar : ℂ := ∏ i : n, b i i ^ w i

omit [DecidableEq n] in
/-- On a matrix with nonzero diagonal, adding weights multiplies their diagonal characters. -/
theorem diagChar_add (u v : n → ℤ) {b : Matrix n n ℂ} (hb : ∀ i, b i i ≠ 0) :
    diagChar (u + v) b = diagChar u b * diagChar v b := by
  simp [diagChar, zpow_add₀, hb, Finset.prod_mul_distrib]

omit [DecidableEq n] in
/-- A diagonal character is nonzero when all diagonal entries are nonzero. -/
theorem diagChar_ne_zero (w : n → ℤ) {b : Matrix n n ℂ} (hb : ∀ i, b i i ≠ 0) :
    diagChar w b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (hb i)

/-- The matrix b is invertible and block upper triangular for o: b_ij = 0 whenever o_j < o_i. For
injective o it is upper triangular in the order given by o. -/
def IsBorelMatrix : Prop := b.BlockTriangular o ∧ b.det ≠ 0

/-- The weight w is K-dominant for the order o: w_j ≤ w_i whenever ε_i = ε_j and o_i < o_j. -/
def IsKDominant : Prop := ∀ i j : n, ε i = ε j → o i < o j → w j ≤ w i

/-- The order o has distinct values and puts every index of sign +1 before every index of sign
−1. -/
def IsPosFirstOrder : Prop := o.Injective ∧ ∀ i j : n, ε i = 1 → ε j = -1 → o i < o j

/-- The condition on signs ε, integer vector w and natural number γ that w_i + γ ≤ w_j whenever
ε_i = +1 and ε_j = −1. -/
def HasHolGap (γ : ℕ) : Prop := ∀ i j : n, ε i = 1 → ε j = -1 → w i + γ ≤ w j

omit [DecidableEq n] in
/-- The doubled Harish-Chandra parameter `2 w + 2 ρ` for the order `o`, where `2 ρ = twoRho (-o) ⊤`
has entries `#{j | o i < o j} - #{j | o j < o i}`. When `w` is `K`-dominant for `o` with a large gap
between the blocks, it is the parameter of the holomorphic discrete series with lowest `K`-type
`w`. -/
abbrev HCParam.ofHolWeight : HCParam ε := 2 * w + twoRho (-o) ⊤

/-- The algebra of complex matrices commuting with diag(ε), that is the block diagonal matrices
for the signs ε. -/
def blockDiagAlg : Subalgebra ℂ (Matrix n n ℂ) := Subalgebra.centralizer ℂ {signMatrix ε}

/-- F on U(diag ε)^Φ is holomorphic of weight u: some function F' of tuples of matrices is analytic
at all products hb, with F'(hb) = ∏_τ `New.diagChar` (u τ) (b τ) · F(h). Here h is in the group, b
is invertible and o-triangular, and both commute with diag(ε'), which is no condition for the
default ε' = 1. -/
def IsHolOfWeight (F : (Φ → USign ε) → ℂ) (ε' : n → ℤˣ := 1) : Prop :=
  ∃ F' : (Φ → Matrix n n ℂ) → ℂ, ∀ (h : Φ → USign ε) (b : Φ → Matrix n n ℂ),
    (∀ τ : Φ, IsBorelMatrix o (b τ)) →
    (∀ τ : Φ, ↑(h τ : USign ε) ∈ blockDiagAlg ε' ∧ b τ ∈ blockDiagAlg ε') →
    letI z (τ : Φ) := h τ * b τ
    AnalyticAt ℂ F' z ∧ F' z = (∏ τ : Φ, diagChar (u τ) (b τ)) * F h

/-- For signs ε, weight w and matrix b, the quotient m_{w+c}(b)/m_c(b) of products of
principal minors m = `New.weightMinors`, where c_i = 2∑|w_j| if ε_i = +1 and c_i = 0 otherwise. -/
def holMinors : ℂ :=
  letI c (i : n) := if ε i = 1 then 2 * ∑ j : n, |w j| else 0
  weightMinors (fun i ↦ w i + c i) b / weightMinors c b

/-- For weights u_τ and a tuple h in U(diag ε)^Φ, the product over τ of the quotients of minors
`New.holMinors` of weight u_τ at h_τ. -/
def holMinorsPi (h : Φ → USign ε) : ℂ := ∏ τ : Φ, holMinors ε (u τ) (h τ)

/-- For a tuple t of complex numbers of modulus one, the diagonal matrix diag(t) as an element
of U(diag ε). -/
def diagTorus (t : n → Circle) : USign ε :=
  ⟨IsUnit.unit (a := diagonal fun i ↦ t i) (by simp [Pi.isUnit_iff]),
    by simp [mem_unitaryGroupOf_iff, star_eq_conjTranspose, signMatrix, field,
       ← Circle.coe_inv_eq_conj]⟩

end New

/-!
## Maximal compact subgroup and block diagonal matrices

Elementary characterisations of `New.blockDiagAlg ε`, `New.blockDiagPart ε`, `New.maxCompactU ε`,
its diagonal torus `New.diagTorusK`, and the probability Haar measure `New.haarK ε`.
-/

section MaximalCompact

namespace New

open Matrix MeasureTheory Measure DiscreteSeries NormedSpace Norms.L2Operator

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- A matrix lies in `blockDiagAlg ε` iff it commutes with the signature matrix. -/
theorem DiscreteSeries.mem_blockDiagAlg_iff_commute {x : Matrix n n ℂ} :
    x ∈ blockDiagAlg ε ↔ Commute (signMatrix ε) x := by
  simp [blockDiagAlg, Subalgebra.mem_centralizer_iff, commute_iff_eq]

/-- Every diagonal matrix with entries in `ℂ` belongs to the block diagonal algebra. -/
theorem DiscreteSeries.diagonal_mem_blockDiagAlg (d : n → ℂ) : diagonal d ∈ blockDiagAlg ε :=
  mem_blockDiagAlg_iff_commute.mpr (commute_diagonal _ d)

/-- With `J = signMatrix ε`, the diagonal matrix with entries `ε i`, the block diagonal part of `x`,
that is the matrix of the entries `x i j` with `ε i = ε j`, is `(x + J * x * J) / 2`. -/
theorem blockDiagPart_eq (x : Matrix n n ℂ) :
    blockDiagPart ε x = (2⁻¹ : ℂ) • (x + signMatrix ε * x * signMatrix ε) := by
  -- entrywise: `(1 + ε i * ε j) / 2` is `1` if `ε i = ε j` and `0` otherwise
  ext i j
  have h_entry : (signMatrix ε * x * signMatrix ε) i j = (ε i : ℤ) * (ε j : ℤ) * x i j := by
    simp [signMatrix, mul_right_comm]
  rw [Matrix.smul_apply, Matrix.add_apply, h_entry]
  obtain hi | hi := Int.units_eq_one_or (ε i) <;> obtain hj | hj := Int.units_eq_one_or (ε j) <;>
    simp [blockDiagPart, hi, hj, ← two_mul]

/-- A matrix lies in `New.blockDiagAlg ε` exactly when its entry at `(i, j)` vanishes whenever
`ε i ≠ ε j`. -/
@[local simp]
theorem mem_blockDiagAlg {x : Matrix n n ℂ} :
    x ∈ blockDiagAlg ε ↔ ∀ i j : n, ε i ≠ ε j → x i j = 0 := by
  rw [mem_blockDiagAlg_iff_commute, commute_iff_eq]
  simp [← ext_iff, signMatrix, mul_comm, imp_iff_not_or, Units.ext_iff]

/-- For the constant signs `1` there is one block, so every matrix is block diagonal. -/
@[simp]
theorem mem_blockDiagAlg_one {x : Matrix n n ℂ} : x ∈ blockDiagAlg 1 := by simp

/-- The block diagonal projection `blockDiagPart ε x` lies in `blockDiagAlg ε`. -/
theorem blockDiagPart_mem (x : Matrix n n ℂ) : blockDiagPart ε x ∈ blockDiagAlg ε :=
  mem_blockDiagAlg.mpr fun _ _ h_sign ↦ by simp [blockDiagPart, h_sign]

/-- The matrix inverse of an element `g` of `U(diag ε)` is `J * gᴴ * J`, where
`J = signMatrix ε`. -/
theorem U.inv_coe_eq_mul_conjTranspose_mul (g : USign ε) :
    (g : Matrix n n ℂ)⁻¹ = signMatrix ε * (g : Matrix n n ℂ)ᴴ * signMatrix ε := by
  simp [← coe_inv IsHermitianInvolution.mul_self]

/-- Every element `k` of `New.maxCompactU ε` is a unitary matrix (`Matrix.unitaryGroup n ℂ`). -/
theorem maxCompactU.mem_unitaryGroup (k : maxCompactU ε) :
    (k : Matrix n n ℂ) ∈ unitaryGroup n ℂ := by
  let k' : U (1 : Matrix n n ℂ) := ⟨k, Subgroup.mem_subgroupOf.mp k.prop⟩
  exact U_one_mem_unitaryGroup k'

/-- Every element `k` of `New.maxCompactU ε` satisfies `kᴴ * k = 1`. -/
theorem maxCompactU.conjTranspose_mul_self (k : maxCompactU ε) :
    (k : Matrix n n ℂ)ᴴ * (k : Matrix n n ℂ) = 1 :=
  mem_unitaryGroup_iff'.mp (maxCompactU.mem_unitaryGroup k)

/-- The matrix inverse of an element `k` of `New.maxCompactU ε`, the group of unitary matrices in
`U(diag ε)`, is its conjugate transpose. -/
theorem maxCompactU.coe_inv (k : maxCompactU ε) :
    (k : Matrix n n ℂ)⁻¹ = (k : Matrix n n ℂ)ᴴ :=
  inv_eq_left_inv (maxCompactU.conjTranspose_mul_self k)

/-- If `J` is an involution and `A` preserves the form of `J`, that is `Aᴴ * J * A = J`, then `A` is
unitary exactly when it commutes with `J`. -/
theorem conjTranspose_mul_self_eq_one_iff_commute {J A : Matrix n n ℂ} (h_invol : J * J = 1)
    (h_form : Aᴴ * J * A = J) : Aᴴ * A = 1 ↔ Commute J A := by
  constructor
  · intro h_left
    calc J * A = A * Aᴴ * (J * A) := by rw [mul_eq_one_comm.mp h_left, Matrix.one_mul]
      _ = A * (Aᴴ * J * A) := by simp only [Matrix.mul_assoc]
      _ = A * J := by rw [h_form]
  · intro h_comm
    calc Aᴴ * A = Aᴴ * (A * J) * J := by simp only [Matrix.mul_assoc, h_invol, Matrix.mul_one]
      _ = Aᴴ * J * A * J := by rw [← h_comm.eq, ← Matrix.mul_assoc]
      _ = 1 := by rw [h_form, h_invol]

/-- An element `g` of `U(diag ε)` lies in the subgroup `New.maxCompactU ε` of unitary matrices
exactly when it is block diagonal, that is, commutes with `signMatrix ε`. -/
theorem mem_maxCompactU {g : U (signMatrix ε)} :
    g ∈ maxCompactU ε ↔ (g : Matrix n n ℂ) ∈ blockDiagAlg ε := by
  rw [maxCompactU, Subgroup.mem_subgroupOf, mem_unitaryGroupOf_iff, Matrix.mul_one,
      mem_blockDiagAlg_iff_commute]
  exact conjTranspose_mul_self_eq_one_iff_commute (signMatrix_mul_self ε)
      (mem_unitaryGroupOf_iff.mp g.property)

/-- Given unitary matrices `g τ` on the blocks `{i | ε i = τ}`, there is an element `y` of `K` whose
matrix is the block diagonal matrix of the `g τ`, reindexed by `n`. Its diagonal blocks are the
`g τ`. -/
lemma Orbital.exists_maxCompactU_of_blocks
    (g : ∀ τ : ℤˣ, Matrix {i : n // ε i = τ} {i : n // ε i = τ} ℂ)
    (h : ∀ τ : ℤˣ, (g τ)ᴴ * g τ = 1) :
    ∃ y : maxCompactU ε,
      (y : Matrix n n ℂ) = reindex (Equiv.sigmaFiberEquiv ε)
        (Equiv.sigmaFiberEquiv ε) (blockDiagonal' g) ∧
        (y : Matrix n n ℂ).toSquareBlock ε = g := by
  let e : (Σ τ : ℤˣ, {i : n // ε i = τ}) ≃ n := Equiv.sigmaFiberEquiv ε
  let y : Matrix n n ℂ := reindex e e (blockDiagonal' g)
  have h_block : y ∈ blockDiagAlg ε :=
    mem_blockDiagAlg.2 (by simp +contextual [y, e, Equiv.sigmaFiberEquiv, blockDiagonal'_apply_ne])
  -- `y` is unitary and commutes with `signMatrix ε`, so it preserves the form
  have h_unitary : yᴴ * y = 1 := by simp [y, ← blockDiagonal'_mul, h, ← Pi.one_def]
  have h_form : yᴴ * signMatrix ε * y = signMatrix ε := by
    rw [Commute.right_comm (h_block _ rfl), h_unitary, one_mul]
  refine ⟨⟨U.of IsHermitianInvolution.isUnit y h_form, mem_maxCompactU.2 h_block⟩, rfl, ?_⟩
  change (y.submatrix e e).blockDiag' = g
  simp [y]

/-- For a tuple `t` of complex numbers of modulus one, the diagonal matrix `diag(t)` as an element
of the compact group `U(diag ε) ∩ U(n)`. -/
abbrev diagTorusK (t : n → Circle) : maxCompactU ε :=
  (⟨diagTorus ε t, mem_maxCompactU.mpr (diagonal_mem_blockDiagAlg _)⟩ : maxCompactU ε)

/-- The map sending a tuple of complex numbers of modulus one to its diagonal matrix in
`U(diag ε)` is continuous. -/
@[fun_prop]
theorem continuous_diagTorus : Continuous (diagTorus ε) :=
  continuous_U_iff_matrix.mpr (show Continuous fun t : n → Circle ↦ diagonal fun i ↦ (t i : ℂ) by
    fun_prop)

/-- The Haar measure `New.haarK ε` on `New.maxCompactU ε` has total mass one. -/
instance : IsProbabilityMeasure (haarK ε) := ⟨haarMeasure_self⟩

deriving instance IsHaarMeasure for haarK

/-! ### Products with a block diagonal matrix -/

section BlockDiagMul

variable {x : Matrix n n ℂ} (hx : x ∈ blockDiagAlg ε)
include hx

/-- A block diagonal matrix `x`, an element of `blockDiagAlg ε`, is its own block diagonal part. -/
@[simp]
theorem blockDiagPart_of_mem :
    blockDiagPart ε x = x := by
  ext i j
  by_cases h_sign : ε i = ε j <;> simp [blockDiagPart, h_sign, mem_blockDiagAlg.mp hx i j]

/-- Taking the block diagonal part commutes with left multiplication by a block diagonal matrix
`x`. -/
@[simp]
theorem blockDiagPart_mul_left (y : Matrix n n ℂ) :
    blockDiagPart ε (x * y) = x * blockDiagPart ε y := by
  -- `x` commutes with `signMatrix ε`, so it comes out of the formula `blockDiagPart_eq`
  have hx_comm : signMatrix ε * x = x * signMatrix ε := mem_blockDiagAlg_iff_commute.mp hx
  rw [blockDiagPart_eq, blockDiagPart_eq, ← Matrix.mul_assoc (signMatrix ε) x y, hx_comm]
  simp only [Matrix.mul_assoc, mul_smul_comm, mul_add]

/-- Taking the block diagonal part commutes with right multiplication by a block diagonal matrix
`x`. -/
@[simp]
theorem blockDiagPart_mul_right (y : Matrix n n ℂ) :
    blockDiagPart ε (y * x) = blockDiagPart ε y * x := by
  -- `x` commutes with `signMatrix ε`, so it comes out of the formula `blockDiagPart_eq`
  simp only [blockDiagPart_eq, Matrix.mul_assoc, (mem_blockDiagAlg_iff_commute.mp hx).eq,
    smul_mul_assoc, add_mul]

end BlockDiagMul

end New

end MaximalCompact

end
