module

public import New.OneLift.ComparisonOperator.CarrierForm
import Lib.Adelic.AutomorphicForms.Cuspidality
import Lib.Adelic.Unitary.RationalPoints
import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Lib.SiegelWeil.Reproduction
import New.OneLift.ComparisonOperator.FirstFactors

/-!
# The third exchange and its left side as a theta series

The third exchange equates a multiple of a double class sum of kernels with `𝖥_i =
New.Data.choiceFn j i`, the function on `U(W_j)` given by the integral of the carrier form
`φ° = New.Rows.carrierForm` (defined in `New.OneLift.ComparisonOperator.ExchangeData`) against a
theta kernel, and expresses that double class sum as a theta series on `U(W_j)`.

The three exchange pairs (`New.Data.exchangePair`), their Hecke-value product `Γ_j`
(`New.Data.heckeValueProd`), the first two exchanges
(`New.Rows.exists_mul_stdClassSum_eq_carrierForm`), and the rapid decay, level, holomorphy, and
nonvanishing of `New.Rows.carrierForm` (`New.Rows.carrierForm_mem_rapidOfLevel_and_isAdelicHol`)
live in `New.OneLift.ComparisonOperator.CarrierForm` and are re-exported here.

Letters: the twist is ϑ, υ = `upsilonU1` is the splitting character on U(1), and I_m = E^m is the
standard definite space of rank m.

## Main definitions and results

* `New.Data.exists_mul_thirdExchangeLeftSide_eq_choiceFn`,
  `New.Data.thirdExchangeLeftSide_eq_kernelClassSum`: a number times a double class sum of kernels
  is 𝖥_i, and this double sum is a theta series on U(W_j).

Notions from other files:
* `New.Data.chiM`, `New.Data.chiMLocal`: a fixed character χ of U(1)(𝔸) of weight 0 and its tame
  part ω, which is trivial off the chosen places and has order greater than 8m at each of them.
* `New.Data.goodForms`: The good forms on V: the image of the idempotent e₀ of ℂ[𝖦] acting on forms
  of principal level at the chosen places above p₀ and p₁.
* `New.Data.signsW`: Signs ±1 on the indices i in `New.Data.RowIndex` for W_j: −1 when
  `New.Data.basisNumber`(i) ≥ `New.Data.posRank` j, and +1 otherwise.
* `New.Rows.IsAdelicHol`: For every adelic g, the function h ↦ F(g·(h,1)) on the archimedean group
  is holomorphic of the given weight for the given order (`New.IsHolOfWeight`).
* `New.Data.kernelWeight`: The weight `New.staircaseWeight` on W_j for the pair (W_j, V°).

## Relation to the literature

The twisted theta kernel of an indefinite and a definite unitary group of equal rank, summed against
an explicit form, is a non-zero multiple of one fixed non-zero holomorphic, rapidly decreasing form
of level one, for even m. The factor has modulus given by Hecke L-values, so the twist survives only
as a number. Non-vanishing and holomorphy of the stable-range theta lift of a character are known in
the literature. Related work: J.-S. Li, Non-vanishing theorems for the cohomology of certain
arithmetic quotients, 1992; Gan–Qiu–Takeda, The regularized Siegel–Weil formula, 2014; T. Yang,
Theta liftings and Hecke L-functions, 1997.

The theta kernel of two definite unitary groups of the same even rank 2e with determinant data,
summed over the classes of one group, is a non-zero constant whose modulus, up to a fixed factor and
conductor norms, is a product of Hecke L-values at 1,…,e. This is the first step in turning the
twist into a number. It is Rallis's formula at equal rank 2e for a character, whose central value
folds by the functional equation into Hecke L-values at 1,…,e and a conductor power, with the
ramified local data computed explicitly. Related work: Yamana, L-functions and theta correspondence
for classical groups, 2014; C. Li, Geometric and arithmetic theta correspondences (§2.4–2.5), 2024;
Yang, Theta liftings and Hecke L-functions, 1997.

See `New.OneLift.ComparisonOperator.FirstFactors` and `New.OneLift.ComparisonOperator.ProductsSpan`
for related work.
-/

@[expose] public section

noncomputable section

namespace New.Data

/-!
## The third exchange

The exchange identity for the spaces `W = E^{3m} ⊕ W'`, `V″` and `S`, summed over the classes of
`E^{3m}`, equates a double class sum of kernels with the function `𝖥_i = choiceFn j i`, up to a
number whose modulus depends on the twist only through Hecke values and norms. Here `V″` is the
standard definite space on `FirstFactorIndex j`. The characters are `χ' = twistedChiMPow ϑ j`,
`ν″ = firstFactorChar ϑ j` and `ν♭ υ ^ m = carrierChar j`, where `ν♭ = ν″ / χ'` does not depend on
the twist.

The datum of the left side becomes a product at a smaller level. This is stated for rows `w` modulo
`ϖ²` of which the rows of `Λ` are combinations. For the rows of `Λ` stacked above `ϖ • 1`, the
level `rowFixingLevel` is `J_Λ` and `columnDatum` is the datum `Ψ_Λ` on `W_j`.
-/

section LineIdentity

open Function Fintype Matrix Rows WeilData Sum Additive
variable {P : Parameters} {D : Data P}

open NumberField (InfinitePlace)

/-- The quotient `(carrierChar j)⁻¹ / χ'` times `υ ^ (3m + mainPairPoint)`, with `χ'` the character
`twistedChiMPow ϑ j`, is `ϑ⁻¹` divided by `μ_j⁰ υ ^ n`, the character of `exchangePair j none`. Here
`μ_j⁰ = D.untwistedLiftChar j` and `n = j + (t - 11 m - 1) / 2`. -/
private lemma carrierChar_inv_div_twistedChiMPow_mul_upsilonU1_pow (ϑ : D.Twist) (j : D.LiftIndex) :
    (carrierChar j)⁻¹ / twistedChiMPow ϑ.toTameChar j * upsilonU1 ^
      (2 * D.m + D.m + D.mainPairPoint) =
      ϑ.toAutChar⁻¹ / (D.untwistedLiftChar j * upsilonU1 ^ (j.val + (D.t - 11 * D.m - 1) / 2)) := by
  apply_fun ofMul
  simp only [twistedChiMPow, carrierChar, untwistedLiftChar, ofMul_mul, ofMul_div, ofMul_inv,
    ofMul_zpow, ofMul_pow]
  -- compare the exponents of each character
  match_scalars <;> grind [mainPairPoint]

variable (ϑ : D.Twist) (j : D.LiftIndex)

/-- The space `W' = W_j ⊕ (E^j)⁻ ⊕ E^{3m-j} ⊕ W♭` of the third exchange, where `W♭` is the standard
definite space on the `6m + 1` indices `D.FlatIndex`. Its basis is indexed by `FirstFactorIndex j`,
like that of the definite space `V″`, and `padSigns j` gives the signs on the first three
summands. -/
abbrev enlargedSpace : Space D.E (FirstFactorIndex j) (padSigns j ⊕ᵥ 1) :=
  ((D.spaceW j).sum ((stdSpace D.E (Fin j)).neg.sum
    (stdSpace D.E (Fin (2 * D.m + (D.m - j)))))).sum (stdSpace D.E D.FlatIndex)

/-- The point `(g, 1, 1, h♭)` of `U(W')`, with `h♭` the class of the index `i`. -/
abbrev enlargedPoint (i : ChoiceIndex j) (g : New.G D.E (D.signsW j)) :
    New.G D.E (n := FirstFactorIndex j) (padSigns j ⊕ᵥ 1) :=
  .sum (.sum (g, 1), (1, i.rowChoice.classRep))

/-- The map placing the positive, then negative basis vectors of `W = E^{3m} ⊕ W'` is
bijective. -/
lemma bijective_signOrder : Bijective (regroupEquiv j ∘
    Sum.map (D.rowIndexOfNumber ∘ (Fin.val : Fin (D.posRank j) → ℕ)) inr ⊕ᵥ
      inr ∘ inl ∘ negIndex j) := by
  refine (bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · simp [Injective, rowIndexOfNumber, negIndex, regroupEquiv]
    -- different basis numbers give different vectors
    grind [Equiv.injective]
  · -- `↓` counts the indices before they are unfolded
    simp [↓card_rowIndex]
    grind

/-- The list of the positive, then the negative basis vectors of `W = E^{3m} ⊕ W'`. -/
def signOrder : (Fin (D.posRank j) ⊕ AddedIndex j) ⊕ Fin D.m ≃ D.CarrierIndex ⊕ FirstFactorIndex
  j :=
  .ofBijective _ (bijective_signOrder j)

/-- The left side lists the signs of `W = E^{3m} ⊕ W'` with `W' = W_j ⊕ (E^j)⁻ ⊕ E^{3m-j} ⊕ W♭`:
sign `1` on the `3m` indices `D.CarrierIndex` of `E^{3m}`, the signs `padSigns j` on the first three
summands of `W'`, and sign `1` on the definite space `W♭` of rank `6m + 1`. The bijection
`signOrder j` lists the basis of `W` in two blocks, and `blockSigns` is `1` on the first block and
`-1` on the second, which has `m` vectors. So the first block holds the positive and the second the
negative basis vectors. -/
lemma signs_eq_blockSigns_signOrder :
    (1 : D.CarrierIndex → ℤˣ) ⊕ᵥ (padSigns j ⊕ᵥ 1) = blockSigns (signOrder j) := by
  rw [blockSigns, Equiv.eq_comp_symm]
  ext1 ((a | l) | b)
  · -- the first `D.posRank j` basis vectors of `W_j` have sign `1`
    simp [signOrder, signsW, rowIndexOfNumber, regroupEquiv]
    grind
  · rcases l with _ | _ | _ <;> simp [signOrder, regroupEquiv]
  · -- the negative vectors are those of `(E^j)⁻` and the later basis vectors of `W_j`
    simp [signOrder, signsW, rowIndexOfNumber, negIndex, apply_dite (padSigns j)]
    grind

section InvariantTraceChar

variable (Λ : Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
  (x : Matrix (FirstFactorIndex j) D.CarrierIndex (D.twistModulus ϑ 2).ResidueRing)

/-- The invariant trace character `ψ^inv_Λ`: the sum over `γ` in `GL_{3m}` modulo `ϖ²` of the
additive character `traceChar Λ` at `x γ`, for `x` reduced modulo `ϖ²`. -/
def invariantTraceChar : ℂ :=
  ∑ γ : GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing,
    traceChar Λ (x.map (forgetTwist ϑ.toTameChar) * γ.val)

/-- The invariant trace character `ψ^inv_Λ = invariantTraceChar ϑ j Λ` is invariant under right
multiplication of its argument `x` by an invertible matrix `γ` over the residue ring of
`D.twistModulus ϑ 2`. -/
lemma invariantTraceChar_mul (γ : GL D.CarrierIndex (D.twistModulus ϑ 2).ResidueRing) :
    invariantTraceChar ϑ j Λ (x * γ.val) = invariantTraceChar ϑ j Λ x :=
  Finset.sum_equiv (.mulLeft (γ.map (forgetTwist ϑ.toTameChar))) (by simp)
    (by simp [Matrix.mul_assoc])

end InvariantTraceChar

/-- The character of the residue ring modulo `D.twistModulus ϑ 2 = ϖ² Q`, with `ϖ` the product of
the chosen places and `Q` the product of the places of `ϑ`, that comes from the tame part of
`twistedChiMPow ϑ j`, the product `χ' = χ^j ϑ` of the fixed character `D.chiM` and the twist. -/
abbrev twistedChiMod : MulChar (D.twistModulus ϑ 2).ResidueRing ℂ :=
  (D.twistModulus ϑ 2).charOfTamePart (D.liftTamePart ϑ j)

/-- The theta kernel of `(W, V″)` in the third exchange: `W = E^{3m} ⊕ W'`, and `V″` is the standard
definite space on `FirstFactorIndex j`. The characters are `twistedChiMPow ϑ j * carrierChar j` and
`ν″ = firstFactorChar ϑ j`, the character of the `j`-th lift times a power of υ; here
`carrierChar j` is `ν″ υ ^ m / twistedChiMPow ϑ j`, which is free of the twist. The datum is `Ψ`,
and the polynomial is `stackedDetProd` of the constant rows `constantRows` of `i`, read through the
bijection `posEquiv j` between its column indices and the positive part of the basis. It is taken at
the point `(h', g, 1, 1, h♭)` of `U(W)` and the point `h` of `U(V″)`. -/
def thirdExchangeKernel (i : ChoiceIndex j) (g : New.G D.E (D.signsW j))
    (Ψ : Matrix (FirstFactorIndex j) (D.CarrierIndex ⊕ FirstFactorIndex j)
      (D.twistModulus ϑ 2).ResidueRing → ℂ)
    (h' : Gf D.E D.CarrierIndex) (h : Gf D.E (FirstFactorIndex j)) : ℂ :=
  modKernelStdSpace ((stdSpace D.E D.CarrierIndex).sum (enlargedSpace j))
    (twistedChiMPow ϑ j * carrierChar j) (firstFactorChar ϑ j) (D.twistModulus ϑ 2) Ψ
    (renameRowsCols id (signOrder j ∘ inl)
      (stackedDetProd (posEquiv j) (constantRows j i.rowChoice (D.shortRows i.rowChoice))))
    (.sum ((1, h'), enlargedPoint j i g)) h

/-- The left side of the third exchange: the class sum over `U(V″)` of the kernel with the datum
`(x' x″) ↦ χ' (det x″) ψ^inv_Λ (x″⁻¹ x')`, summed over the classes `h'` of `E^{3m}` against the
coefficients `carrierCoeff` at `h'`. -/
def thirdExchangeLeftSide (i : ChoiceIndex j) (g : New.G D.E (D.signsW j)) : ℂ :=
  stdClassSum (stdLevel D.E D.CarrierIndex) fun h' ↦ carrierCoeff D.m (twistedChiMPow ϑ j) h' *
    stdClassSum (stdLevel D.E (FirstFactorIndex j)) (thirdExchangeKernel ϑ j i g (fun x ↦
      twistedChiMod ϑ j x.toCols₂.det *
        invariantTraceChar ϑ j i.matrix (x.toCols₂⁻¹ * x.toCols₁)) h')

/-- The identity `ν″ υ ^ m = χ' (ν♭ υ ^ m)` of characters, with `ν″ = firstFactorChar ϑ j`,
`χ' = twistedChiMPow ϑ j` and `ν♭ υ ^ m = carrierChar j`, a character that does not depend on
`ϑ`. -/
lemma firstFactorChar_mul_upsilonU1_pow :
    firstFactorChar ϑ j * upsilonU1 ^ D.m = twistedChiMPow ϑ j * carrierChar j := by
  apply_fun ofMul
  simp only [firstFactorChar, liftChar, twistedChiMPow, carrierChar, untwistedLiftChar, ofMul_mul,
    ofMul_zpow, ofMul_pow]
  -- compare the exponents of each character
  match_scalars <;> grind

/-- Let `D` be admissible data, `ϑ` a twist and `j` a lift index, `1 ≤ j ≤ m`. Let
`χ' = twistedChiMPow ϑ j = χ^j ϑ`. The character `carrierChar j` does not depend on `ϑ` and has
trivial tame part. The product of the two is tame for `D.twistModulus ϑ 2 = ϖ² Q`, with `ϖ` the
product of the chosen places and `Q` that of the places of `ϑ`: its tame part is non-trivial exactly
at the places of `ϖ² Q ≠ 1` and induces `twistedChiMod ϑ j`, the character of the residue ring given
by the tame part of `χ'`. Its weight at an infinite place `τ` is `m` minus the size of
`DetIndex j τ`, the index set of the determinants at `τ` in the polynomial of the third exchange. -/
lemma isTameFor_twistedChiMPow_mul_carrierChar :
    Exchange.IsTameFor (D.twistModulus ϑ 2) (twistedChiMPow ϑ j * carrierChar j)
      (fun τ : InfinitePlace D.E ↦ card (Fin D.m) - card (DetIndex j τ)) (twistedChiMod ϑ j) := by
  simpa only [Fintype.card_fin, zero_add] using
    (isTameFor_twistedChiMPow (c := 2) j ϑ).mul (carrierChar_hasWeight_sub_card j)

/-- Let `D` be admissible data, `j` a lift index (`1 ≤ j ≤ m`) and `W = E^{3m} ⊕ W'`, where
`W' = W_j ⊕ (E^j)⁻ ⊕ E^{3m-j} ⊕ W♭`: the space `W_j = D.spaceW j`, its padding, and the definite
space `W♭` on the `6m + 1` indices `D.FlatIndex`. The variables at an infinite place `τ` form a
matrix with rows the basis of `W`, listed by sign through `signOrder j`, and `2m` positive and `m`
negative columns. For complex matrices `η_{τ k}` with `2m` rows, `matchedPoly` is the product of a
power of the determinant of the negative block and of the `det (η_{τ k} y_τ)`, with `y_τ` the
positive block. The choice `i` consists of a class of `U(W♭)` and lists `i.rows τ k` of `2m` row
indices, `k < D.reducedHalfGap`. The matrices `constantRows` have as rows either basis vectors of
`W_j` and the padding, or the rows `i.rows τ k` of `D.shortRows i`, an invertible matrix over `E`
with small rows in the lattice of the class, read at `τ` by the embedding `Φ τ`. For them
`matchedPoly` involves only the rows of `W'`: it is `paddedMinorProd j`, a product of minors in the
rows of `W_j` and the padding, times the determinants `flatDetProd i` in the rows of `W♭`. The maps
`renameRowsCols` place each factor in its block of rows. -/
lemma matchedPoly_constantRows (i : D.RowChoice) :
    matchedPoly (.refl (Fin (2 * D.m) ⊕ Fin D.m)) (signOrder j) (constantRows j i (D.shortRows i)) =
      renameRowsCols inr id
        (renameRowsCols inl id (paddedMinorProd j) * renameRowsCols inr id (flatDetProd i)) := by
  simp [signOrder, matchedPoly, flatDetProd, pairedDetProd, variableMinor, ← mul_assoc,
    paddedMinorProd, prod_sigma,
    AlgHom.map_det, Matrix.map, ← Finset.prod_mul_distrib, negIndex, constantRows, regroupEquiv]
  -- What is left: the exponent of the negative minor, the positive minors of `paddedMinorProd`, and
  -- the determinants on `W♭`. The last two agree entry by entry.
  congr! 4
  · omega
  · rw [← Fin.prod_const]
    congr! 3 with τ _ h _
    refine Matrix.ext fun r c ↦ ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, inclMatrix, Matrix.submatrix_apply,
      Matrix.one_apply, id_eq, apply_ite MvPolynomial.C, map_one, map_zero, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, posRowIndex]
    split_ifs <;> rfl
  · simp [← ext_iff, Matrix.mul_apply]

/-- Let `D` be admissible data over the CM field `D.E`, `ϑ` a twist, `j` a lift index, `g` a point
of the adelic group `New.G D.E (D.signsW j)` of `W_j = D.spaceW j`, and `i : ChoiceIndex j` a
choice: a matrix `Λ = i.matrix` modulo `ϖ²` (`ϖ` the product of the chosen places), a class `h♭` of
the definite group `U(W♭)` and lists of rows. The left side integrates, over the unitary group of
the space `S = signedSpace` of signature `(2m, m)` modulo its rational points (`quotMeasure`), the
carrier `carrierForm`, the theta lift of 1 from `U(0, m)`, times the theta kernel `modKernel` of
`S` and `enlargedSpace j = W_j ⊕ (E^j)⁻ ⊕ E^{3m-j} ⊕ W♭` at `enlargedPoint j i g = (g, 1, 1, h♭)`.
Its characters are `υ ^ m`, with `υ = upsilonU1` the splitting character on the norm-one ideles,
and `carrierChar j`, which does not depend on `ϑ`. Its polynomial is the product of minors
`paddedMinorProd j` on the first three summands times the determinants on `W♭` formed with the rows
of `i`. Its finite datum, on matrices modulo `D.twistModulus ϑ 2 = ϖ² Q` (`Q` the product of the
places of `ϑ`), is `ψ^inv_Λ = invariantTraceChar ϑ j Λ`, the sum of the translates of the additive
character `ψ_Λ = traceChar Λ` under `GL_{3m}(𝒪/ϖ²)`. The function `choiceFn j i` is the same
integral with the datum `ψ_Λ` modulo `ϖ²`, and the left side is `#GL_{3m}(𝒪/ϖ²)` times it: the
carrier has full level, so every translate gives the same integral. -/
lemma integral_carrierForm_mul_eq_card_mul_choiceFn (i : ChoiceIndex j)
    (g : New.G D.E (D.signsW j)) :
    ∫ x : New.G D.E (1 ⊕ᵥ -1), carrierForm D.E D.m x *
      modKernel (signedSpace D.E (1 ⊕ᵥ -1)) (enlargedSpace j) (upsilonU1 ^ D.m) (carrierChar j)
        (D.twistModulus ϑ 2) (invariantTraceChar ϑ j i.matrix)
        (renameRowsCols inl id (paddedMinorProd j) * renameRowsCols inr id
          (flatDetProd i.rowChoice))
        x (enlargedPoint j i g) ∂(signedSpace D.E (1 ⊕ᵥ -1)).quotMeasure =
      card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing) * choiceFn j i g := by
  obtain ⟨h_rapid, h_level⟩ :=
    (carrierForm_mem_rapidOfLevel_and_isAdelicHol D.m_even
      (isTameFor_twistedChiMPow (c := 2) j ϑ)).1 1
  have h_full : HasLevel (carrierForm D.E D.m) (stdLevel D.E D.CarrierIndex) := fun k hk ↦ congrFun
    (h_level ⟨k, ((unitModulus D.E).mem_principalLevel_iff (by simp) ⟨k, hk⟩).2 (by subsingleton)⟩)
  unfold invariantTraceChar choiceFn
  exact integral_mul_modKernel_sum_translates (signedSpace D.E (1 ⊕ᵥ -1)) (enlargedSpace j)
    (a := upsilonU1 ^ D.m) (β' := carrierChar j) (carrierChar_hasWeight j) h_rapid
    h_full (𝔪 := D.untwistedModulus 2) (𝔪' := D.twistModulus ϑ 2) levelModulus_ideal_le
    (traceChar i.matrix) _ (enlargedPoint j i g)

/-- The third exchange. There are a constant `C` and numbers `c ϑ`, one for each twist `ϑ`, with two
properties. First, `‖c ϑ‖ ^ 2` is `C` divided by `heckeValueProd j ϑ`, the product over the three
pairs `(ν, z)` of `exchangePair j` of the squared `L`-values at `1, …, z` of `(ν ϑ ^ (± 1))⁻¹`,
without the factors at the chosen places and `ϑ.Q`, and of powers of the norms of these places.
Second, for every choice `i : ChoiceIndex j` and every point `g` of the adelic unitary group of
`W_j = D.spaceW j`, the product of `c ϑ` and `thirdExchangeLeftSide ϑ j i g` is `choiceFn j i g`,
the integral of the carrier `carrierForm` against a theta kernel. -/
lemma exists_mul_thirdExchangeLeftSide_eq_choiceFn : ∃ (C : ℂ) (c : D.Twist → ℂ), ∀ ϑ : D.Twist,
    ‖c ϑ‖ ^ 2 = C / heckeValueProd j ϑ ∧
    ∀ (i : ChoiceIndex j) (g : New.G D.E (D.signsW j)),
      c ϑ * thirdExchangeLeftSide ϑ j i g = choiceFn j i g := by
  -- Apply `exists_mul_stdClassSum_eq_integral_modKernel` to `W = E^{3m} ⊕ W'`, `V″` and the space
  -- of signature `(2m, m)`, and sum it over the classes of `E^{3m}`;
  -- `exists_mul_stdClassSum_eq_carrierForm` turns the square kernel of the latter space into the
  -- carrier. The datum `ψ^inv_Λ` costs the constant `N`.
  have card_V : card (FirstFactorIndex j) = card D.CarrierIndex + 2 * D.mainPairPoint := by
    simp [↓card_rowIndex] -- `↓` counts the indices before they are unfolded
    grind [mainPairPoint]
  have h_large : 2 * card (Fin D.m) + 2 ≤ card (D.CarrierIndex ⊕ FirstFactorIndex j) := by
    grind [card_sum, card_fin]
  choose C₃ c₃ hc₃_norm h_third using
    exists_mul_stdClassSum_eq_integral_modKernel
      ((stdSpace D.E D.CarrierIndex).sum (enlargedSpace j)) (.refl _)
      (signedSpace D.E (1 ⊕ᵥ -1)) 1 (posEquiv j) (signOrder j) (signs_eq_blockSigns_signOrder j)
      card_V h_large (DetIndex j)
  choose C₁₂ c₁₂ hc₁₂_norm h_carrier using exists_mul_stdClassSum_eq_carrierForm D.E D.m_even
  have h_tame (ϑ : D.Twist) : Exchange.IsTameFor (D.twistModulus ϑ 2) (twistedChiMPow ϑ j) 0
    (twistedChiMod ϑ j) :=
    isTameFor_twistedChiMPow (c := 2) j ϑ
  have h_tame₃ (ϑ : D.Twist) := isTameFor_twistedChiMPow_mul_carrierChar ϑ j
  let N : ℕ := card (GL D.CarrierIndex (D.untwistedModulus 2).ResidueRing)
  refine ⟨C₃ * (C₁₂ / N ^ 2),
    fun ϑ ↦ c₃ (h_tame₃ ϑ) * (c₁₂ (h_tame ϑ) / N), fun ϑ ↦ ⟨?_, fun i g ↦ ?_⟩⟩
  · -- the three products of Hecke values are the three factors of `heckeValueProd`
    -- what is left are the characters of the three pairs
    have h_inv : (twistedChiMPow ϑ.toTameChar j)⁻¹ * upsilonU1 ^ D.m =
        ϑ.toAutChar⁻¹ / ((upsilonU1 ^ D.m)⁻¹ * D.chiM ^ j.val) := by
      rw [twistedChiMPow, div_eq_mul_inv ϑ.toAutChar⁻¹, _root_.mul_inv_rev, _root_.mul_inv_rev,
        inv_inv, mul_assoc]
    have h_half : twistedChiMPow ϑ.toTameChar j * upsilonU1 ^ (D.m / 2) =
        ϑ.toAutChar / ((upsilonU1 ^ (D.m / 2))⁻¹ / D.chiM ^ j.val) := by
      rw [twistedChiMPow, div_eq_mul_inv ϑ.toAutChar, inv_div, div_inv_eq_mul, mul_left_comm,
        mul_assoc]
    simp [← Complex.ofReal_pow, mul_pow, div_pow, heckeValueProd, places_twistModulus,
      exchangePair,
      hc₃_norm, hc₁₂_norm, signPoint, ← division_def, div_right_comm _ (_ * _), div_mul_div_comm,
      carrierChar_inv_div_twistedChiMPow_mul_upsilonU1_pow, h_inv, h_half]
  · have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
    suffices h_mul : c₃ (h_tame₃ ϑ) * c₁₂ (h_tame ϑ) * thirdExchangeLeftSide ϑ j i g =
        N * choiceFn j i g by
      simp only [← mul_div_assoc, div_mul_eq_mul_div, h_mul, mul_div_cancel_left₀ _ hN]
    rw [← integral_carrierForm_mul_eq_card_mul_choiceFn ϑ]
    refine mul_stdClassSum_eq_integral_mul_modKernel _ (enlargedSpace j) (h_tame ϑ).1
      (h_carrier (h_tame ϑ))
      (invariantTraceChar_mul ϑ j i.matrix) (K := thirdExchangeKernel ϑ j i g) fun Φ Ψ hΦΨ _ ↦ ?_
    rw [← matchedPoly_constantRows, eq_div_of_mul_eq'' (firstFactorChar_mul_upsilonU1_pow ϑ j)]
    exact h_third (h_tame₃ ϑ) (constantRows j i.rowChoice (D.shortRows i.rowChoice)) hΦΨ _ _

/-- The product datum `Ψ^×` at `x = (x' x″)`, with `x″` square: the datum `columnDatum` of the rows
`w` on the columns of `x″` at `W_j`, times `ψ^inv_Λ (x')` if the other columns of `x″` are those of
`1` (`FixesColsOff`), and `0` otherwise. -/
def productDatum {a : Type}
    (w : Matrix a (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
    (Λ : Matrix D.CarrierIndex (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing)
    (x : Matrix (FirstFactorIndex j) (D.CarrierIndex ⊕ FirstFactorIndex j)
      (D.twistModulus ϑ 2).ResidueRing) : ℂ :=
  columnDatum (twistedChiMod ϑ j) (forgetTwist ϑ.toTameChar) w (.trans .inl .inl)
      (x.toCols₂.submatrix id (inl ∘ inl)) *
    if FixesColsOff (r := D.RowIndex) (.trans .inl .inl) x.toCols₂ then
      invariantTraceChar ϑ j Λ x.toCols₁ else 0

/-- `FixesColsOff e A` holds iff every column of `A` outside the range of `e` agrees with the
corresponding column of the identity matrix. -/
private lemma fixesColsOff_iff {R r N : Type} [CommRing R] [Fintype r]
    [Fintype N] [DecidableEq N] {e : r ↪ N} {A : Matrix N N R} :
    FixesColsOff e A ↔ ∀ a b : N, b ∉ Set.range e → A a b = (1 : Matrix N N R) a b := by
  let P : Matrix N N R := 1 - inclMatrix R e * (inclMatrix R e)ᵀ
  have hP (a b : N) : P a b = if b ∈ Set.range e then 0 else (1 : Matrix N N R) a b := by
    change (1 : Matrix N N R) a b - ∑ r' : r, inclMatrix R e a r' * inclMatrix R e b r' = _
    by_cases hb : b ∈ Set.range e
    · obtain ⟨r₀, rfl⟩ := hb
      have h_sum : ∑ r' : r, inclMatrix R e a r' * inclMatrix R e (e r₀) r' =
          (1 : Matrix N N R) a (e r₀) := by
        rw [Finset.sum_eq_single r₀]
        · simp [inclMatrix, Matrix.one_apply]
        · intro r' _ hr'
          simp [inclMatrix, Matrix.one_apply, e.injective.ne hr'.symm]
        · simp
      simp [h_sum]
    · have h_zero (r' : r) : inclMatrix R e b r' = 0 := by
        simp [inclMatrix, show b ≠ e r' from fun h ↦ hb ⟨r', h.symm⟩]
      simp [hb, h_zero]
  change A * P = P ↔ _
  simp only [← Matrix.ext_iff, Matrix.mul_apply, hP, mul_ite, mul_zero, Matrix.one_apply]
  constructor
  · intro h a b hb
    simpa [hb] using h a b
  · intro h a b
    by_cases hb : b ∈ Set.range e
    · simp [hb]
    · simpa [hb] using h a b hb

/-- Regrouping the point `(h', g, 1, 1, h♭)` of `U(E^{3m} ⊕ W')` along `(regroupEquiv j).symm`
yields the block-diagonal point `(g, 1, (1, h♭, h'))` of `U(W_j ⊕ (E^j)⁻ ⊕ W^add)`. -/
private lemma reindex_regroupEquiv_symm_sum_enlargedPoint (i : ChoiceIndex j)
    (g : New.G D.E (D.signsW j)) (h' : Gf D.E D.CarrierIndex)
    (h_sign : ((1 : D.CarrierIndex → ℤˣ) ⊕ᵥ (padSigns j ⊕ᵥ 1)) ∘ regroupEquiv j =
      D.signsW j ⊕ᵥ (-1 ⊕ᵥ 1)) :
    G.reindex (regroupEquiv j).symm h_sign (.sum ((1, h'), enlargedPoint j i g)) =
      .sum (g, .sum (1, (1, U.blockSumOne (1, U.blockSumOne (i.rowChoice.classRep, h'))))) := by
  apply G.ext_adeleMatrix
  have h_blk : G.adeleMatrix (s := (1 : AddedIndex j → ℤˣ))
        (1, U.blockSumOne (1, U.blockSumOne (i.rowChoice.classRep, h'))) =
      (1 : Matrix (Fin (2 * D.m + (D.m - j))) _ (𝔸 D.E)).fromBlocks 0 0
        ((G.adeleMatrix (s := (1 : D.FlatIndex → ℤˣ)) (1, i.rowChoice.classRep)).fromBlocks 0 0
          (G.adeleMatrix (s := (1 : D.CarrierIndex → ℤˣ)) (1, h'))) := by
    refine Matrix.ext fun a b ↦ Prod.ext (funext fun w ↦ ?_) ?_
    · rcases a with a | a | a <;> rcases b with b | b | b
      all_goals simp [G.adeleMatrix_fst, Matrix.one_apply]
      split_ifs <;> rfl
    · rcases a with a | a | a <;> rcases b with b | b | b
      all_goals first
        | rfl
        | (simp [G.adeleMatrix_snd, U.blockSumOne, U.sum, Matrix.one_apply]
           split_ifs <;> rfl)
  simp only [G.adeleMatrix_reindex, G.adeleMatrix_sum, G.adeleMatrix_one, h_blk]
  refine Matrix.ext fun a b ↦ ?_
  rcases a with a | a | a | a | a <;> rcases b with b | b | b | b | b
  all_goals first
    | rfl
    | (change (1 : Matrix (PadIndex j) (PadIndex j) (𝔸 D.E)) (inl a) (inl b) =
        (1 : Matrix (Fin j) (Fin j) (𝔸 D.E)) a b
       simp only [Matrix.one_apply, inl.injEq])
    | (change (1 : Matrix (PadIndex j) (PadIndex j) (𝔸 D.E)) (inr a) (inr b) =
        (1 : Matrix (Fin (2 * D.m + (D.m - j))) (Fin (2 * D.m + (D.m - j))) (𝔸 D.E)) a b
       simp only [Matrix.one_apply, inr.injEq])

-- Keeps definitional checks from unfolding `Finset.univ`.
seal Finset.univ in
/-- Let `D` be admissible data, `ϑ` a twist, `j` a lift index, `W_j = D.spaceW j`, and `V″` the
standard definite space on `FirstFactorIndex j`, which contains the indices of `W_j` through
`.trans .inl .inl`. Let `w` be a finite family of rows modulo `ϖ²` (`ϖ` the product of the chosen
places) indexed by `FirstFactorIndex j`, and `i` a choice: a matrix `Λ = i.matrix` modulo `ϖ²`, a
class `h♭` and lists of rows. On the left, `thirdExchangeKernel` is the theta kernel of
`(W, V″)`, `W = E^{3m} ⊕ enlargedSpace j`, at `((h', g, 1, 1, h♭), h)`. Its datum `productDatum` at
`(x' x″)` is `columnDatum` of `w`, a function of the columns of `x″` at `W_j`, times
`invariantTraceChar ϑ j Λ x'` if the other columns of `x″` are those of `1`, and `0` otherwise.
It is summed over the classes `h'` of the finite adelic group `Gf` of `E^{3m}`, at the integral
level `stdLevel`, against `carrierCoeff`, a class sum of theta kernels of `(E^m, E^{3m})`. The
result is one theta kernel of `(W_j, V″)` at `(g, h)`. Its characters are `charW` of the descent
pair `D.descentPair ϑ j` (the data of the `j`-th lift) and `firstFactorChar ϑ j` (the character of
that lift times a power of the splitting character), its datum is `columnDatum` of `w`, and its
polynomial is `letterPoly` of the vector `leftSideSeries ϑ j i h` of the Weyl module with column
counts `colsPlus`. The coordinates of this vector are formed from the kernels at `h` of the summands
of `W` other than `W_j`. -/
lemma stdClassSum_thirdExchangeKernel_productDatum {a : Type}
    (w : Matrix a (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing) (i : ChoiceIndex j)
    (g : New.G D.E (D.signsW j)) (h : Gf D.E (FirstFactorIndex j)) :
    stdClassSum (stdLevel D.E D.CarrierIndex) (fun h' : Gf D.E D.CarrierIndex ↦ carrierCoeff D.m
      (twistedChiMPow ϑ j) h' * thirdExchangeKernel ϑ j i g (productDatum ϑ j w i.matrix) h' h) =
    modKernelStdSpace (D.spaceW j) (D.descentPair ϑ j).charW (firstFactorChar ϑ j)
      (D.twistModulus ϑ 2)
      (columnDatum (twistedChiMod ϑ j) (forgetTwist ϑ.toTameChar) w (.trans .inl .inl))
      (letterPoly (D.signsW j) (untwistedDescentPair j).numbering 1
        (untwistedDescentPair j).colsPlus
        (leftSideSeries ϑ j i h)) g h := by
  -- Expand `leftSideSeries` in coordinates. Each term on the right is then one kernel on the index
  -- set of `W_j ⊕ (E^j)⁻ ⊕ W^add`, with `W^add` the definite space on `AddedIndex j`, and
  -- `regroupEquiv j` relabels the left side to match.
  rw [pi_eq_sum_univ' (leftSideSeries ϑ j i h), modKernelStdSpace, ← modKernelBilin_apply]
  simp [thirdExchangeKernel, ← firstFactorChar_mul_upsilonU1_pow, leftSideSeries, modKernelStdSpace,
    mul_classSum,
    ← classSum_sum, mul_left_comm (modKernel ..), mul_assoc, -mul_ite, ← Finset.mul_sum,
    mul_comm (modKernel (.sum ..) ..), ← modKernel_sum_left, Pi.single_apply]
  congr! with h'
  have h_sign : ((1 : D.CarrierIndex → ℤˣ) ⊕ᵥ (padSigns j ⊕ᵥ 1)) ∘ regroupEquiv j =
      D.signsW j ⊕ᵥ (-1 ⊕ᵥ 1) := by
    ext1 (_ | _ | _ | _ | _) <;> rfl
  rw [← modKernel_reindex (regroupEquiv ..).symm h_sign (.refl _) rfl]
  conv_rhs =>
    simp only [← modKernelBilin_apply]
    rw [← map_sum, modKernelBilin_apply]
  -- compare the two kernels argument by argument
  congr 1
  · -- the first spaces
    ext1
    simp [GeneralLinearGroup.ext_iff, Space.reindex, Space.sum, regroupEquiv, Matrix.one_apply]
  · -- the first characters: `W_j` has `m - j` negative signs, and `υ ^ m = υ ^ (m - j) * υ ^ j`
    rw [firstFactorChar, DescentPair.charW, descentPair, negCount_signsW,
      ← mul_assoc (upsilonU1 ^ (D.m - j)), pow_sub_mul_pow _ j.prop.2,
      mul_left_comm (upsilonU1 ^ D.m), mul_comm (upsilonU1 ^ D.m)]
  · -- the finite data
    unfold productDatum
    congr! 2
    simp only [addedDatum, invariantTraceChar, ← ite_and, regroupEquiv]
    congr 1
    rw [fixesColsOff_iff]
    apply propext
    constructor
    · intro h
      refine ⟨Matrix.ext fun a b ↦ ?_, Matrix.ext fun a b ↦ ?_⟩
      · exact h a (inl (inr (inl b))) (by simp)
      · rcases b with b | b
        · exact h a (inl (inr (inr b))) (by simp)
        · exact h a (inr b) (by simp)
    · rintro ⟨h1, h2⟩ a ((r | (p | p)) | f) hne
      · exact absurd ⟨r, rfl⟩ hne
      · exact congrFun (congrFun h1 a) p
      · exact congrFun (congrFun h2 a) (inl p)
      · exact congrFun (congrFun h2 a) (inr f)
  · -- the polynomials: the stacked determinants are the sum over the coordinates of
    -- `paddedMinorProd`
    simpa [signOrder, Prod.map_comp_map, ← comp_assoc] using!
      renameRowsCols_stackedDetProd_eq_sum j _ inl (inr ∘ inr)
  · -- the points, entry by entry
    exact reindex_regroupEquiv_symm_sum_enlargedPoint j i g h' h_sign

/-- Let `D` be admissible data, `ϑ` a twist, `j` a lift index, `W_j = D.spaceW j`, and `V″` the
standard definite space on `FirstFactorIndex j`, which contains the indices of `W_j`. Let `i` be a
choice with matrix `Λ = i.matrix` modulo `ϖ²` (`ϖ` the product of the chosen places), and `w` rows
modulo `ϖ²` of which those of `Λ` are combinations: `u * w = Λ`. Both sides are class sums
`stdClassSum` over `U(V″)` of `thirdExchangeKernel`, the theta kernel of
`(E^{3m} ⊕ enlargedSpace j, V″)` at a point formed from `h'`, `g` and `i`. On the left the level is
the integral level `stdLevel` and the datum is `(x' x″) ↦ χ' (det x″) ψ^inv_Λ (x″⁻¹ x')`, where
`χ' = twistedChiMod ϑ j` is a character of the residue ring and `ψ^inv_Λ = invariantTraceChar ϑ j Λ`
is the sum of the translates of the additive character `traceChar Λ` under `GL_{3m}(𝒪/ϖ²)`. On the
right the level is `rowFixingLevel`, cut out by the matrices that are `1` in the columns outside
`W_j` and fix `w`, and the datum `productDatum` is `columnDatum` of `w` on the columns of `x″` at
`W_j` times `ψ^inv_Λ (x')` if the other columns of `x″` are those of `1`, and `0` otherwise. -/
lemma stdClassSum_thirdExchangeKernel_eq_productDatum {a : Type} [Fintype a]
    {w : Matrix a (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing} {i : ChoiceIndex j}
    {u : Matrix D.CarrierIndex a (D.untwistedModulus 2).ResidueRing} (hw : u * w = i.matrix)
    (g : New.G D.E (D.signsW j)) (h' : Gf D.E D.CarrierIndex) :
    stdClassSum (stdLevel D.E (FirstFactorIndex j)) (thirdExchangeKernel ϑ j i g
      (fun x : Matrix (FirstFactorIndex j) (D.CarrierIndex ⊕ FirstFactorIndex j)
        (D.twistModulus ϑ 2).ResidueRing ↦
        twistedChiMod ϑ j x.toCols₂.det *
          invariantTraceChar ϑ j i.matrix (x.toCols₂⁻¹ * x.toCols₁)) h') =
    stdClassSum (rowFixingLevel (D.levelPlaces ϑ) w (r := D.RowIndex) (.trans .inl .inl))
      (thirdExchangeKernel ϑ j i g (productDatum ϑ j w i.matrix) h') := by
  -- `ψ^inv_Λ` is invariant under the matrices that fix the rows `w`, hence those of `Λ`.
  have h_inv (A : GL (FirstFactorIndex j) (D.twistModulus ϑ 2).ResidueRing)
      (hA : A ∈ rowStabilizer (forgetTwist ϑ.toTameChar) w (r := D.RowIndex) (.trans .inl .inl))
      (x : Matrix (FirstFactorIndex j) D.CarrierIndex (D.twistModulus ϑ 2).ResidueRing) :
      invariantTraceChar ϑ j i.matrix (A.val * x) = invariantTraceChar ϑ j i.matrix x := by
    simp [invariantTraceChar, traceChar, Matrix.mul_assoc, trace_mul_comm (A.val.map _), ← hw, hA.2]
  refine (stdClassSum_rowStabilizer_eq (isTameFor_twistedChiMPow_mul_carrierChar ϑ j) ?_
    (forgetTwist ϑ.toTameChar) w _ h_inv).symm
  rw [signs_eq_blockSigns_signOrder]
  -- the real group of `V″` fixes the polynomial of the kernel
  simpa using! realPairWeil_stackedDetProd (signOrder j) _ rfl (constantRows j i.rowChoice _) 1

/-- If `u * w` is the matrix `Λ` of `i`, the left side of the third exchange is the theta
series `kernelClassSum` on `U(W_j)`: the class sum, at the level cut out by the rows `w`, of kernels
with the vectors `leftSideSeries ϑ j i h`. -/
lemma thirdExchangeLeftSide_eq_kernelClassSum {a : Type} [Fintype a]
    {w : Matrix a (FirstFactorIndex j) (D.untwistedModulus 2).ResidueRing} {i : ChoiceIndex j}
    {u : Matrix D.CarrierIndex a (D.untwistedModulus 2).ResidueRing} (hw : u * w = i.matrix)
    (g : New.G D.E (D.signsW j)) :
    thirdExchangeLeftSide ϑ j i g = kernelClassSum (D.descentPair ϑ j) (firstFactorChar ϑ j) w
      (.trans .inl .inl)
      (leftSideSeries ϑ j i) g := by
  simp_rw [thirdExchangeLeftSide, stdClassSum_thirdExchangeKernel_eq_productDatum ϑ j hw,
    mul_classSum,
    classSum_comm (G := Gf D.E D.CarrierIndex), stdClassSum_thirdExchangeKernel_productDatum]
  rfl

end LineIdentity

/-!
## Level and holomorphy of 𝖥_i

Conventions: `New.Data.spaceW j` is the space W_j, `New.Data.orderW j` its order with positive
vectors first, `New.Data.conjHolomorphicWeight j` the weight of the parameter −`New.Data.paramW`,
and `New.Data.kernelWeight j` the weight of the complementary theta kernel.
-/

section NaturalFormHolomorphic

open Matrix Rows Function
open NumberField (InfinitePlace)
variable {P : Parameters} {D : Data P} {j : D.LiftIndex}

/-- A good form `F` on `W_j`, as a function on `U(W_j)`, lies in `New.Rows.rapidOfLevel` for every
level `a` divisible by `New.Data.piM`: it is automorphic of level `a` and rapidly decreasing. -/
lemma goodForms_mem_rapidOfLevel (F : D.goodForms (D.spaceW j))
    {a : NumberField.RingOfIntegers D.E} (ha : D.piM ∣ a) :
    (F : New.G D.E (D.signsW j) → ℂ) ∈ rapidOfLevel (D.spaceW j) a := by
  obtain ⟨⟨⟨f, hf_form⟩, hf_principal⟩, -⟩ := F
  have h_level : HasLevel f D.chosenLevel := Space.mem_levelSpace_formRep_iff.1 hf_principal
  exact ⟨hf_form.mem_rapidFunctions D.isCuspKernel_typeKernel_paramW,
    fun k ↦ funext (h_level k (D.principalLevel_le_chosenLevel ha k.prop))⟩

/-- Let `D` be admissible data, `j` a lift index, `W_j = D.spaceW j` with signs `D.signsW j`, and
`V″` the standard definite space on `FirstFactorIndex j`. The data of the `j`-th lift at the trivial
twist, `untwistedDescentPair j`, number the basis of `W_j` (`numbering`) and give at each infinite
place `τ` a partition `μ⁺` with `colsPlus τ h` columns of height `h`. Let `ξ` be a vector of the
Weyl module of weight `μ⁺`, in the coordinates `WeylIndexFamily`. The polynomial `letterPoly … ξ` is
that of `ξ` with the variable `(τ, i, h)` replaced by the sum of the variables `(τ, i, a)` over the
basis vectors `a` of `W_j` of sign `+1` and number `h`. Its vector `v = Fock.polyVector` in the Fock
space of `(W_j, V″)`, whose coordinates have the product signs `realSigns (homSigns …)`, lies in
`holomorphicData`: every matrix coefficient `x ↦ ℓ (Ω (x, 1) v)` on the real group of `W_j` is
holomorphic for the order `orderW j` of the basis, of weight `u - u°`. Here
`u = conjHolomorphicWeight j` is the weight of the conjugates of good forms, `u° = kernelWeight j`
that of the complementary theta kernel, and `Ω = realPairWeil γ e` is the real Weil representation
of the pair with the weights `γ τ = negCount (D.signsW j)`, the number of negative signs of `W_j`,
and `e τ = firstFactorCharExp j - D.liftWeight j τ`, the weight of `firstFactorChar` at `τ`. -/
lemma polyVector_letterPoly_mem_holomorphicData (ξ : WeylIndexFamily
    (fun _ : InfinitePlace D.E ↦ FirstFactorIndex j) (untwistedDescentPair j).colsPlus → ℂ) :
    Fock.polyVector (realSigns D.E (homSigns (D.signsW j) (1 : FirstFactorIndex j → ℤˣ)))
        (letterPoly (D.signsW j) (untwistedDescentPair j).numbering 1
          (untwistedDescentPair j).colsPlus ξ) ∈
      holomorphicData (D.signsW j) 1 (orderW j) (conjHolomorphicWeight j - kernelWeight j)
        (fun _ : InfinitePlace D.E ↦ Exchange.negCount (D.signsW j))
        fun τ : InfinitePlace D.E ↦ firstFactorCharExp j + -D.liftWeight j τ := by
  -- The definite group acts on these polynomials by a linear substitution, so their Fock vectors
  -- are holomorphic as soon as that of the highest vector is.
  have h_fit : (D.descentPair TameChar.one j).FitsParams D.paramW :=
    D.fitsParams_descentPair TameChar.one j
  have h_inj : Injective (D.paramW 1) := (h_fit.paramsCorrespond 1).hasGap_left.injective
  simp only [Pi.sub_def, conjHolomorphicWeight_eq_add_kernelWeight, add_sub_cancel_right]
  refine mem_holomorphicData_of_highestVector (e' := 0) (Fock.polyVector _ ∘ₗ letterPoly _ _ _ _)
    (by simp [Injective, Fin.val_inj]) (fun y η ↦ ?_)
    (letterPoly_highestVector_mem_holomorphicData isPosFirstOrder_orderW (paramW_lt_of_orderW_lt 1)
      h_inj
      (h_fit.numbering_eq 1) _ h_fit.colsPlus_eq_zero).2
  simp only [letterPoly, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rw [realPairWeil_fockLetters]
  simp [conjWeylRep, weylRep, star_mulVec, ← mulVec_transpose, comp_def,
    conjTranspose_transpose]

/-- The function `𝖥_i = choiceFn j i` on `U(W_j)` is a multiple of the theta series
`kernelClassSum` for the trivial twist, at the level cut out by the rows of `Λ = i.matrix`. -/
lemma exists_choiceFn_eq_mul_kernelClassSum (i : ChoiceIndex j) :
    ∃ c : ℂ, choiceFn j i = fun g : New.G D.E (D.signsW j) ↦
      c * kernelClassSum (D.descentPair (1 : D.Twist) j) (firstFactorChar (1 : D.Twist) j) i.matrix
        (.trans .inl .inl) (leftSideSeries (1 : D.Twist) j i) g := by
  obtain ⟨_, c, h_third⟩ := exists_mul_thirdExchangeLeftSide_eq_choiceFn j
  refine ⟨c 1, funext fun g ↦ ?_⟩
  rw [← (h_third 1).2 i g, thirdExchangeLeftSide_eq_kernelClassSum 1 j i.matrix.one_mul]

/-- For a good form `F` on `W_j`, the product of `F` with the function `choiceFn j i` on `U(W_j)`
is automorphic of level `D.piM ^ 2` and rapidly decreasing. -/
lemma mul_choiceFn_mem_rapidOfLevel (F : D.goodForms (D.spaceW j)) (i : ChoiceIndex j) :
    (F : New.G D.E (D.signsW j) → ℂ) * choiceFn j i ∈ rapidOfLevel (D.spaceW j) (D.piM ^ 2) := by
  -- `𝖥_i` is a finite combination of kernels of `(W_j, V″)` with data modulo `ϖ²`.
  obtain ⟨_, h_series⟩ := exists_choiceFn_eq_mul_kernelClassSum i
  simp only [h_series, kernelClassSum, classSum, finsum_eq_sum_of_fintype,
    Rat.smul_def, Finset.mul_sum, ← mul_assoc]
  refine mul_sum_mem_rapidOfLevel fun _ ↦ mul_modKernel_mem_rapidOfLevel
    ((mul_one _).trans D.ideal_untwistedModulus_eq_span) (fun v hv ↦ ?_)
    (goodForms_mem_rapidOfLevel F (dvd_pow_self D.piM two_ne_zero)) _ _ _
  -- The tame part of the character of the kernels is trivial off the modulus.
  exact (D.descentPair (1 : D.Twist) j).tame_eq_one v (places_levelModulus.ge.mt hv)

/-- The function `choiceFn j i` on `U(W_j)` is holomorphic for the order `orderW j`, of weight
`u″ = u - u°`. Here `u = conjHolomorphicWeight j` and `u° = kernelWeight j`. -/
lemma isAdelicHol_choiceFn (i : ChoiceIndex j) :
    IsAdelicHol (orderW j) (conjHolomorphicWeight j - kernelWeight j) (choiceFn j i) := by
  -- `𝖥_i` is a finite combination of kernels of `(W_j, V″)` with polynomials in the positive
  -- letters, and each of these kernels is holomorphic.
  obtain ⟨_, h_series⟩ := exists_choiceFn_eq_mul_kernelClassSum i
  simp only [h_series, kernelClassSum, classSum, finsum_eq_sum_of_fintype,
    Rat.smul_def, Finset.mul_sum, ← mul_assoc]
  exact fun g ↦ .sum _ fun _ ↦ isAdelicHol_pairTheta (polyVector_letterPoly_mem_holomorphicData _) g

end NaturalFormHolomorphic

end New.Data

end
