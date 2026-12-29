module

public import Lib.Weil.Periods.DescentVanishing
public import New.OneLift.FalseLifts.BlocksAndCosets
public import New.OneLift.FalseLifts.TranslatedBlockDatum
import Lib.Adelic.AutomorphicForms.AutomorphicAsAlgebraic
import Lib.ClassField.HeckeCharacter.TameModulus

/-!
# The bottom of the tower: from the block datum to all data

Let `O` be a descent pair with spaces `W` and `V`, and let `y` be a form on `V` whose descents to
`W` by the data `v_P ⊗ Ψ_bl ⊗ vac` vanish, where `v_P` is the Fock vector of a polynomial `P` and
`Ψ_bl` is the block datum. Suppose that the characters `χ_w` at the places of `Q` are not trivial
and that the hyperplane sums at the chosen places annihilate `y`. This file proves that the descents
vanish for all data that are the vacuum at the finite places other than the chosen places, the
places of `Q` and their conjugates (`DescentPair.descentsVanish_of_hyperplaneSumsAnnihilate`). By
the descents of `y` we mean those of the matrix coefficient of `y` for a fixed linear form `u`.

It suffices to treat the indicator of a small class around each point `x`. If `x` has an integral
block ratio (`HasIntegralBlockRatio`) at every place of `O`, the mean of the translates of this
indicator under the level group is a multiple of a translate of `Ψ_bl` under `U(W)`. Otherwise an
annihilating row at a place where `x` has no integral block ratio gives integral elements `h_v`
(`rowShear`) that fix the components of `x` at the places of `O` and whose sum annihilates `y`.
Classes are taken modulo `i!` (`factorialIdele`) for large `i`, and the mean is taken over the
finitely many translates under the whole level group.

The pair `O` carries two families of split finite places, the chosen places and the places of `Q`,
indexed by `O.ChosenIndex` and `O.TwistIndex`. The family `O.placeAt` lists all these places, and
`O.places` is their set. The pair also carries the space `W = O.W` of rank `r`, an embedding
`O.incl : r ↪ n` and the residue characters `χ_w = O.tamePart w`. The space `V` is `stdSpace E n`,
and `O.FormV` are the forms on `V` of the level of `O`. The level group `O.levelGroup` consists of
the elements of the maximal level whose reductions fix `(1, 0)ᵀ` at the chosen places and are block
lower triangular at the places of `Q`. For an `n × r` matrix `x` we write `x'` for the square block
of the rows `O.incl` and `x''` for the block of the other rows.

The field `E` is CM and carries Weil data (`WeilData E`): a purely imaginary element, a finite idele
and a splitting character, from which the Weil representation is defined.

Notions from other files:
* `New.Space.lift` for the swapped kernel goes from `U(V)` to `U(W)`; the descent of `y` is the
  conjugate of this lift of the conjugate of `y`.
* `New.Space.schrodingerOp`: for a set `S` of split places, `schrodingerOp V S Ψ f` is the vector of
  the Weil representation with the function `Ψ` of finite adelic vectors above `S` and `f`
  elsewhere; `New.Space.integrated` sets the component at infinity, and `New.Space.vacElem` is the
  vacuum.
* `New.cosetIndicator`: `cosetIndicator S t z` is the indicator function of the `x` such that
  `t⁻¹ (x - z)` is integral at every place of `S`.
* `New.DescentPair.blockDatum` is the vector `Ψ_bl ⊗ vac`. The function `Ψ_bl` of a finite adelic
  `n × r` matrix `x` is `∏_{w ∈ Q} χ_w(det x' mod w)` if `x` is integral at all places of `O` and
  `≡ (1, 0)ᵀ` (`New.inclMatrix`) at the chosen places, and `0` otherwise.
* `New.DescentPair.formAction` is the action `s̄ y` on forms of the product of the groups `GL r`
  over the residue fields of the chosen places.
-/

@[expose] public section

noncomputable section

namespace New

open Matrix NumberField Finset IsLocalRing Space stdLevel Gf SiegelWeil Fock Rows Filter

namespace DescentPair

variable {E r n : Type} [Field E] [CMType E] [DecidableEq n] [Fintype n] [Fintype r] [DecidableEq r]
  {O : DescentPair E r n}

/-- The residue-field family equal to `diag (s (.inl i), 1)` at each chosen place and `1` at each
twist place. -/
private def chosenFirstBlock
    (s : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, GL r (ResField (O.placeAt j))) :
    ∀ j : O.ChosenIndex ⊕ O.TwistIndex, GL n (ResField (O.placeAt j)) :=
  firstBlockHom O.toLevelPlaces O.incl fun i ↦ s (.inl i)

/-- At a twist place `i`, `(O.chosenFirstBlock s)⁻¹ * τ` agrees with `τ`. -/
private lemma inv_chosenFirstBlock_mul_inr
    (τ : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, GL n (ResField (O.placeAt j)))
    (s : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, GL r (ResField (O.placeAt j)))
    (i : O.TwistIndex) :
    ((O.chosenFirstBlock s)⁻¹ * τ) (.inr i) = τ (.inr i) := by
  rw [Pi.mul_apply, Pi.inv_apply, show O.chosenFirstBlock s (.inr i) = 1 from rfl,
    inv_one, one_mul]

/-- If a residue-field family `τ` acts on the image of `O.incl` at each chosen place as `s (.inl i)`
and its transpose acts at each twist place as `(s (.inr i))ᵀ`, then `(O.chosenFirstBlock s)⁻¹ * τ`
lies in `descentResidueLevel O.toLevelPlaces O.incl`. -/
private lemma inv_chosenFirstBlock_mul_mem_descentResidueLevel
    (τ : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, GL n (ResField (O.placeAt j)))
    (s : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, GL r (ResField (O.placeAt j)))
    (h_upper : ∀ i : O.ChosenIndex, (τ (.inl i)).val *
      inclMatrix (ResField (O.placeAt (.inl i))) O.incl =
        inclMatrix (ResField (O.placeAt (.inl i))) O.incl * (s (.inl i)).val)
    (h_lower : ∀ i : O.TwistIndex, (τ (.inr i)).valᵀ *
      inclMatrix (ResField (O.placeAt (.inr i))) O.incl =
        inclMatrix (ResField (O.placeAt (.inr i))) O.incl * (s (.inr i)).valᵀ) :
    (O.chosenFirstBlock s)⁻¹ * τ ∈ descentResidueLevel O.toLevelPlaces O.incl := by
  rintro (i | i) -
  · -- At a chosen place both `τ` and `O.chosenFirstBlock s` send `(1, 0)ᵀ` to its product with `s`.
    let e : Matrix n r (ResField (O.placeAt (.inl i))) := inclMatrix _ O.incl
    have h_eq : (τ (.inl i)).val * e = (O.chosenFirstBlock s (.inl i)).val * e :=
      (h_upper i).trans (extendGL_mul_inclMatrix O.incl (s (.inl i))).symm
    have h_fix : (O.chosenFirstBlock s (.inl i))⁻¹.val * (τ (.inl i)).val * e = e := by
      rw [Matrix.mul_assoc, h_eq, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    exact mem_stabilizer_col_iff.2 h_fix
  · rw [O.inv_chosenFirstBlock_mul_inr τ s i]
    exact (mem_rangeParabolic_iff O.incl).2 fun a b hb ↦
      apply_eq_zero_of_transpose_mul_inclMatrix (h_lower i) a hb

/-- Let `π` be a representation of `Gf E n`, the unitary group in `n` variables over the finite
adeles, and `y` a vector on which the group `O.levelGroup` acts by `O.levelChar`. Let `k` be in the
maximal level `stdLevel E n`, and let its reductions `τ_w` at the places of `O` be block triangular
with first block `s_w`: with `e = (1, 0)ᵀ = inclMatrix _ O.incl`, they are upper triangular at the
chosen places, `τ_w e = e s_w`, and lower triangular at `Q`, `τ_wᵀ e = e s_wᵀ`. Then
`π(k) y = χ(s)⁻¹ s̄ y`. Here the product `χ(s) = ∏ χ_w(det s_w)` is over both families, and `s̄` is
the part of `s` at the chosen places, which `O.chosenGLRep π` lets act by `∏ χ_w(det s_w)` times `π`
of a lift of `diag(s_w, 1)`. -/
lemma smul_chosenGLRep_eq_apply_of_triangular {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (Gf E n) V} (y : levelSpace π O.levelGroup O.levelChar) (k : stdLevel E n)
    (s : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, GL r (ResField (O.placeAt j)))
    (h_upper : ∀ i : O.ChosenIndex, (stdLevel.reduceAt (O.placeAt (.inl i)) k).val *
      inclMatrix (ResField (O.placeAt (.inl i))) O.incl =
        inclMatrix (ResField (O.placeAt (.inl i))) O.incl * (s (.inl i)).val)
    (h_lower : ∀ i : O.TwistIndex, (stdLevel.reduceAt (O.placeAt (.inr i)) k).valᵀ *
      inclMatrix (ResField (O.placeAt (.inr i))) O.incl =
        inclMatrix (ResField (O.placeAt (.inr i))) O.incl * (s (.inr i)).valᵀ) :
    (∏ j : O.ChosenIndex ⊕ O.TwistIndex, (O.tamePart (O.placeAt j))⁻¹ (s j).val.det) •
      (O.chosenGLRep π (fun i : O.ChosenIndex ↦ s (.inl i)) y).val = π k y := by
  -- Let `τ` be the family of reductions of `k`, and let `σ` be `diag (s j, 1)` at the chosen
  -- places and `1` at `Q`. Then `σ⁻¹ * τ` lies in the level, so for the lift `k₀` of `σ` the
  -- element `k₀⁻¹ * k` acts on `y` by the level character.
  let τ : ∀ j, GL n (ResField (O.placeAt j)) := reduceFamily O.placeAt k
  let σ : ∀ j, GL n (ResField (O.placeAt j)) := O.chosenFirstBlock s
  have h_level : σ⁻¹ * τ ∈ descentResidueLevel O.toLevelPlaces O.incl :=
    O.inv_chosenFirstBlock_mul_mem_descentResidueLevel τ s h_upper h_lower
  let k₀ : stdLevel E n := liftResidue σ
  let c : ℂ := ∏ i : O.TwistIndex, (O.tamePart (O.placeAt (.inr i)))⁻¹ (s (.inr i)).val.det
  have h_char : O.residueLevelChar ⟨σ⁻¹ * τ, h_level⟩ = c := by
    refine prod_congr rfl fun i _ ↦ ?_
    have h_first : (τ (.inr i)).val.submatrix O.incl O.incl = (s (.inr i)).val :=
      submatrix_eq_of_transpose_mul_inclMatrix (h_lower i)
    change (O.tamePart (O.placeAt (.inr i)))⁻¹
      (((σ⁻¹ * τ) (.inr i)).val.submatrix O.incl O.incl).det = _
    rw [O.inv_chosenFirstBlock_mul_inr τ s i, h_first]
  have h_act : π (k₀⁻¹ * k).val y = O.residueLevelChar ⟨σ⁻¹ * τ, h_level⟩ • y.val :=
    levelSpace_levelOf_apply y.prop _ _ (by simp [k₀, τ, reduceFamily_liftResidue])
  -- The factors at the chosen places cancel the scalar `d` in the definition of `chosenGLRep`.
  let d : ℂ := ∏ i : O.ChosenIndex, O.tamePart (O.placeAt (.inl i)) (s (.inl i)).val.det
  have h_rep : (O.chosenGLRep π (fun i ↦ s (.inl i)) y).val = d • π k₀ y := rfl
  have h_cancel : (∏ j, (O.tamePart (O.placeAt j))⁻¹ (s j).val.det) * d = c := by
    rw [Fintype.prod_sum_type, mul_right_comm, ← prod_mul_distrib, prod_eq_one, one_mul]
    intro i _
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (s (.inl i)).det_ne_zero.isUnit]
  calc _ = c • π k₀ y := by rw [h_rep, smul_smul, h_cancel]
    _ = π k₀ (π (k₀⁻¹ * k).val y) := by rw [h_act, h_char, map_smul]
    _ = π k y := by simp

/-- The complex conjugate of the matrix coefficient `algFormCoeff 1 u y` of a form `y` on `V`, for a
linear functional `u` on the weight space, is automorphic on `U(V)`. -/
lemma isAutomorphic_star_algFormCoeff (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ) (y : O.FormV) :
    (stdSpace E n).IsAutomorphic (star (algFormCoeff 1 u y.val)) :=
  (isAutomorphic_algFormCoeff y.val).conj

variable [WeilData E] (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
  (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs)

/-- The conjugate of the value at `g` of the descent of the matrix coefficient `u` of a form `y` by
the datum `v_P ⊗ Ψ ⊗ vac`, where `v_P` is the Fock vector of the polynomial `P`. It is linear in
`Ψ` and conjugate linear in `y`; below it is written `B(Ψ, y)`. -/
def descentPairing : ((n × r → 𝔸f E) → ℂ) →ₗ[ℂ] O.FormV →ₗ⋆[ℂ] ℂ :=
  let datum : ((n × r → 𝔸f E) → ℂ) →ₗ[ℂ] 𝒮 (O.W.hom (stdSpace E n)) :=
    ((O.W.hom (stdSpace E n)).integrated (polyVector (realSigns E (homSigns O.signs 1)) P) ∘L
      .apply ℂ (𝒮 (O.W.hom (stdSpace E n))) (vacElem (O.W.hom (stdSpace E n)))).toLinearMap ∘ₗ
      schrodingerOp (O.W.hom (stdSpace E n)) O.places
  let coeff : O.FormV →ₗ⋆[ℂ] (stdSpace E n).rapidFunctions.toSubmodule :=
    .codRestrict (stdSpace E n).rapidFunctions.toSubmodule
      ((starLinearEquiv ℂ).toLinearMap ∘ₛₗ (algFormCoeff 1 u).domRestrict _)
      fun y : O.FormV ↦ (isAutomorphic_star_algFormCoeff u y).mem_rapidFunctions fun _ _ ↦ rfl
  (((pairThetaKer O.W (stdSpace E n) O.charW 1).swap.liftBilin ∘ₗ datum).compr₂ (.proj g)).compl₂
    coeff

/-- The pairing `B(Ψ, y)` is the value at `g` of the theta lift from `U(V)` to `U(W)`, with datum
`v_P ⊗ Ψ ⊗ vac`, of the conjugate of the matrix coefficient `u` of `y`. -/
lemma descentPairing_apply (Ψ : (n × r → 𝔸f E) → ℂ) (y : O.FormV) :
    descentPairing u P g Ψ y = lift (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
      (integrated (O.W.hom (stdSpace E n)) (polyVector (realSigns E (homSigns O.signs 1)) P)
        (schrodingerOp (O.W.hom (stdSpace E n)) O.places Ψ (vacElem (O.W.hom (stdSpace E n)))))
      (star (algFormCoeff 1 u y.val)) g := rfl

/-- The descent to `W` of the matrix coefficient `u` of the form `y` by the datum
`v_P ⊗ Ψ_bl ⊗ vac` vanishes, where `Ψ_bl ⊗ vac` is the block datum `O.blockDatum`. -/
def BlockDescentVanishes (y : O.FormV) : Prop :=
  lift (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
    (integrated (O.W.hom (stdSpace E n)) (polyVector (realSigns E (homSigns O.signs 1)) P)
      O.blockDatum.val) (star (algFormCoeff 1 u y.val)) = 0

/-- Let `O` be a descent pair with spaces `W` and `V`, and `O.FormV` the forms on `V` of weight
`(O.columnCount, O.detExp)` and of the level of `O`. For a linear functional `u` on the values of
these forms, a polynomial `P` and an adelic point `g` of `U(W)`, let
`B(Ψ, y) = descentPairing u P g Ψ y`. It is the conjugate of the value at `g` of the descent of the
matrix coefficient `u` of `y` by a datum: the Fock vector of `P` at infinity, `Ψ` at the places
`O.places`, and the vacuum elsewhere. Let `k` be in the maximal level `stdLevel E n`, let `Ψ` be
Schwartz–Bruhat at `O.places`, and let `y'` be the right translate of `y` by `k` (the action
`algFormRep`). Then `B(Ψ(k⁻¹ ·), y') = B(Ψ, y)`. -/
lemma descentPairing_translate (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs) (k : stdLevel E n)
    (Ψ : (n × r → 𝔸f E) → ℂ) [IsSchwartzBruhat O.places Ψ] {y y' : O.FormV}
    (h_translate : y'.val = algFormRep O.columnCount O.detExp k y.val) :
    descentPairing u P g (fun x : n × r → 𝔸f E ↦ Ψ (leftMul E r n k.val⁻¹ x)) y' =
      descentPairing u P g Ψ y := by
  -- The lift is equivariant under `k`, which moves `Ψ` and fixes `v_P` and the vacuum. The element
  -- `((1, 1), 1, k)` of `U(W) × U(V)` is `k` at the finite places of `U(V)` and `1` elsewhere.
  let K := (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
  let v : fockSpace (realSigns E (homSigns O.signs 1)) := polyVector _ P
  let vac : 𝒮 (O.W.hom (stdSpace E n)) := vacElem _
  have h_form : star (algFormCoeff 1 u y'.val) =
      fun x ↦ star (algFormCoeff 1 u y.val) (x * (1, k.val)) :=
    funext fun x ↦ by simp [h_translate, algFormCoeff_algFormRep]
  have h_vac : pairWeil O.W (stdSpace E n) O.charW 1 ((1, 1), 1, k.val) vac = vac := by
    rw [pairWeil_eq_smul_of_projOn_eq ⊤ (by simp [vac]) (one_mem _) (by simp)]
    simp
  have h_datum : K.ω ((1, k.val), 1) (integrated _ v (schrodingerOp _ O.places Ψ vac)) =
      integrated _ v (schrodingerOp _ O.places (fun x ↦ Ψ (leftMul E r n k.val⁻¹ x)) vac) := by
    change pairWeil O.W (stdSpace E n) O.charW 1 ((1, 1), 1, k.val) _ = _
    rw [pairWeil_integrated_fin, pairWeil_schrodingerOp_of_mem O.isConjDisjoint_places
      (one_mem _) k.prop, h_vac]
    simp [leftMul_apply]
  rw [descentPairing_apply, descentPairing_apply, h_form, ← h_datum,
    ← K.lift_equivariant (isAutomorphic_star_algFormCoeff u y), mul_one]

/-- The rule `B(c Ψ(h⁻¹ ·), y) = B(Ψ, y)` for the pairing `B = descentPairing u P g` and `h` in the
level group. Here `c` is the conjugate of the level character at `h`, and `O.levelTranslate h Ψ` is
the function `c Ψ(h⁻¹ ·)`. -/
lemma descentPairing_levelTranslate (h : O.levelGroup) (Ψ : (n × r → 𝔸f E) → ℂ)
    [IsSchwartzBruhat O.places Ψ] (y : O.FormV) :
    descentPairing u P g (O.levelTranslate h Ψ) y = descentPairing u P g Ψ y := by
  let Ψ' (x : n × r → 𝔸f E) : ℂ := Ψ (leftMul E r n h.val⁻¹ x)
  let k : stdLevel E n := ⟨h, levelOf_le_stdLevel h.prop⟩
  have h_level : (O.levelChar h • y).val = algFormRep O.columnCount O.detExp k y.val :=
    (y.prop h).symm
  calc _ = descentPairing u P g (star (O.levelChar h) • Ψ') y := rfl
    _ = descentPairing u P g Ψ' (O.levelChar h • y) := by simp
    _ = descentPairing u P g Ψ y := descentPairing_translate u P g k Ψ h_level

/-- Let `O` be a descent pair, `W = O.W` its hermitian space of rank `r` and `V = stdSpace E n` the
standard space of rank `n`. The group `U(W) × U(V)` acts by the Weil representation `pairWeil`,
twisted by the character `O.charW` of `U(1)`, on data on `Hom(W, V)`; the argument `((1, A), 1, 1)`
is the finite adelic point `A` of `U(W)`. The block datum `O.blockDatum` is `Ψ_bl ⊗ vac`, that is
`schrodingerOp` of a function `Ψ_bl` of the components at the places of `O` applied to the vacuum
`vacElem`. If `A` is `1` away from these places and their conjugates, it sends `Ψ_bl ⊗ vac` to a
nonzero multiple of `Ψ_bl(· A) ⊗ vac`, with `Ψ_bl(· A) = O.translatedBlockFn A`. -/
lemma exists_pairWeil_blockDatum_eq_smul {A : Gf E r} (hA : A ∈ supportedOn r O.places) :
    ∃ c : ℂ, c ≠ 0 ∧ pairWeil O.W (stdSpace E n) O.charW 1 ((1, A), 1, 1) O.blockDatum.val =
      c • schrodingerOp (O.W.hom (stdSpace E n)) O.places (O.translatedBlockFn A)
        (vacElem (O.W.hom (stdSpace E n))) := by
  have := isSchwartzBruhat_residueDatum_residueBlockDatum (O := O)
  -- The multiple is a character value at `det A` times a power of the idele norm of `det A`.
  refine ⟨(((1 : AutChar E).spaceChar (Fintype.card n)).val (detOn O.places A.val) : ℂ)⁻¹ *
    √(ideleAbs (detOn O.places A.val)) ^ Fintype.card n, by simp, ?_⟩
  rw [blockDatum_val, pairWeil_schrodingerOp_of_mem_supportedOn O.isConjDisjoint_places hA
    (one_mem _)]
  unfold translatedBlockFn
  simp

/-- Let `O` be a descent pair with spaces `W` (rank `r`) and `V` (rank `n`), `u` a linear functional
on the values of the forms on `V`, `P` a polynomial with Fock vector `v_P`, and `g` an adelic point
of `U(W)`. For a form `y` on `V`, the number `B(Ψ, y) = descentPairing u P g Ψ y` is the value at
`g` of the theta lift to `U(W)`, with datum `v_P ⊗ Ψ ⊗ vac` (`vac` is the vacuum), of the conjugate
of the matrix coefficient `algFormCoeff 1 u y`. The function `Ψ_bl` of `O.blockDatum = Ψ_bl ⊗ vac`
is supported on the matrices that are integral at the places of `O` and, at the chosen places,
`≡ (1, 0)ᵀ` (rows `O.incl` the identity, other rows zero). There it is
`∏_{w ∈ Q} χ_w(det x' mod w)`, for `Q` the other places of `O`, `χ_w = O.tamePart w` and `x'` the
rows `O.incl`. Suppose that the lift for `Ψ = Ψ_bl` is zero at all points, and that the finite
adelic point `A` of `U(W)` is `1` away from the places of `O` and their conjugates. Then
`B(Ψ_bl(· A), y) = 0`. -/
lemma descentPairing_translatedBlockFn_eq_zero (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs) {y : O.FormV}
    (h_datum : BlockDescentVanishes u P y) {A : Gf E r} (hA : A ∈ supportedOn r O.places) :
    descentPairing u P g (O.translatedBlockFn A) y = 0 := by
  -- The descent by the block datum at `g A` is a nonzero multiple of `B(Ψ_bl(· A), y)`.
  let K := (pairThetaKer O.W (stdSpace E n) O.charW 1).swap
  let v : fockSpace (realSigns E (homSigns O.signs 1)) := polyVector _ P
  let Y : G E (1 : n → ℤˣ) → ℂ := star (algFormCoeff 1 u y.val)
  obtain ⟨c, hc, h_move⟩ := exists_pairWeil_blockDatum_eq_smul hA
  have h_act : K.ω (1, (1, A)) (integrated _ v O.blockDatum.val) =
      c • integrated _ v (schrodingerOp _ O.places (O.translatedBlockFn A) (vacElem _)) := by
    change pairWeil O.W (stdSpace E n) O.charW 1 ((1, A), 1, 1) _ = _
    rw [pairWeil_integrated_fin, h_move, map_smul]
  refine (mul_eq_zero_iff_left hc).1 ?_
  calc c * descentPairing u P g (O.translatedBlockFn A) y
      = descentPairing u P g (c • O.translatedBlockFn A) y := by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    _ = lift K (K.ω (1, (1, A)) (integrated _ v O.blockDatum.val)) Y g := by
        rw [h_act, descentPairing_apply, map_smul, _root_.smul_apply, map_smul]
    _ = lift K (integrated _ v O.blockDatum.val) Y (g * (1, A)) := by rw [lift_mul_right]
    _ = 0 := congrFun h_datum _

omit [WeilData E] in
/-- If `Ψ` is Schwartz–Bruhat at the places of `O`, its translates under the level group read only
the components at these places; `idem O.places • x` is the part of `x` at these places. -/
lemma levelTranslate_idem_smul (h : O.levelGroup) (Ψ : (n × r → 𝔸f E) → ℂ)
    [IsSchwartzBruhat O.places Ψ] (x : n × r → 𝔸f E) :
    O.levelTranslate h Ψ (idem O.places • x) = O.levelTranslate h Ψ x := by
  rw [levelTranslate_apply, levelTranslate_apply, map_smul, IsSchwartzBruhat.idem_smul (Ψ := Ψ)]

/-- **Points with an integral block ratio at every place.** Let `u` be a linear functional on the
values of the forms on `V`, `P` a polynomial with Fock vector `v_P`, and `g` an adelic point of
`U(W)`, for a descent pair `O` with spaces `W` and `V`. For a form `y`, let
`B(Ψ, y) = descentPairing u P g Ψ y` be the value at `g` of the descent of the conjugate of the
matrix coefficient `u` of `y` by the datum `v_P ⊗ Ψ ⊗ vac`. Suppose that this descent vanishes for
the block datum `Ψ_bl ⊗ vac`. Let `z` have an integral block ratio at every place of `O`: the block
`z'` of the rows `O.incl` is invertible, and for the other rows `z''` the matrix `z'' z'⁻¹` is
integral, and `≡ 0` at the chosen places. Then `B(1_C, y) = 0` for large `i`, where `1_C` is the
indicator of the class `C` of `z` modulo `i!` at the places of `O` and `factorialIdele E i` is the
number `i!` as a finite idele. -/
lemma eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio
    (u : (WeylIndex n O.columnCount → ℂ) →ₗ[ℂ] ℂ)
    (P : MvPolynomial (InfinitePlace E × n × r) ℂ) (g : G E O.signs) {y : O.FormV}
    (h_datum : BlockDescentVanishes u P y) {z : n × r → 𝔸f E}
    (hz : ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
      HasIntegralBlockRatio O.incl j.isLeft (matrixAt (O.placeAt j) z)) :
    ∀ᶠ i : ℕ in atTop,
      descentPairing u P g (cosetIndicator O.places (factorialIdele E i) z) y = 0 := by
  -- Let `A` be `z'⁻¹` as a point of `U(W)`, and `Ψ₀ = Ψ_bl(· A)`. The mean `Ψ₁` of the translates
  -- of `1_C` has `B(Ψ₁, y) = B(1_C, y)` and is a multiple of `Ψ₀`, and `B(Ψ₀, y) = 0`.
  obtain ⟨A, hA_on, hA⟩ : ∃ A ∈ supportedOn r O.places, ∀ j,
      A.atPlace (O.placeAt j) = (GeneralLinearGroup.mk'' _ (hz j).isUnit_det)⁻¹ :=
    exists_atPlace_eq (w := O.placeAt) _
  have h_one : O.translatedBlockFn A z = 1 :=
    translatedBlockFn_eq_one_of_hasIntegralBlockRatio hz fun j ↦ by simp [hA j]
  filter_upwards [IsSchwartzBruhat.eventually_const (S := O.places) (O.translatedBlockFn A) z]
    with i h_const
  let C : (n × r → 𝔸f E) → ℂ := cosetIndicator O.places (factorialIdele E i) z
  obtain ⟨Ψ₁, h_inv, h_mean⟩ : ∃ Ψ₁, (∀ h, O.levelTranslate h Ψ₁ = Ψ₁) ∧
      ∀ (L : _ →ₗ[ℂ] ℂ) (c : ℂ), (∀ h, L (O.levelTranslate h C) = c) → L Ψ₁ = c :=
    exists_fixed_forall_linearMap_eq_of_finite O.levelTranslate (finite_range_levelTranslate i z)
  have h_pairing : descentPairing u P g Ψ₁ y = descentPairing u P g C y :=
    h_mean ((descentPairing u P g).flip y) _ fun h ↦ descentPairing_levelTranslate u P g h C y
  have h_idem (x : n × r → 𝔸f E) : Ψ₁ (idem O.places • x) = Ψ₁ x :=
    sub_eq_zero.1 <| h_mean (.proj (idem O.places • x) - .proj x) 0 fun h ↦
      sub_eq_zero.2 (levelTranslate_idem_smul h C x)
  -- The support of `Ψ₀` contains `C` and is stable under the level group, so it contains the
  -- support of `Ψ₁`.
  have h_supp (x : n × r → 𝔸f E) (hx : O.translatedBlockFn A x = 0) : Ψ₁ x = 0 := by
    refine h_mean (.proj x) 0 fun h ↦ ?_
    have h_zero : O.translatedBlockFn A (leftMul E r n h.val⁻¹ x) = 0 := by
      simpa [hx] using translatedBlockFn_leftMul A h⁻¹ x
    have h_out : leftMul E r n h.val⁻¹ x - z ∉ factorialBox (n × r) O.places i := fun h_mem ↦ by
      simpa [h_zero, h_one] using h_const _ h_mem
    simp only [LinearMap.proj_apply, levelTranslate_apply, C, cosetIndicator_factorialIdele,
      ite_eq_right h_out, mul_zero]
  rw [← h_pairing, eq_smul_translatedBlockFn h_one h_idem h_inv h_supp, map_smul,
    LinearMap.smul_apply, descentPairing_translatedBlockFn_eq_zero u P g h_datum hA_on, smul_zero]

/-- The form `χ(s)⁻¹ s̄ y` for blocks `s` at the chosen places and the places of `Q`, where
`χ(s) = ∏ χ_w(det s_w)` over all these places and `s̄` is the part of `s` at the chosen places. -/
def blockAction (O : DescentPair E r n)
    (s : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, GL r (ResField (O.placeAt j))) (y : O.FormV) :
    O.FormV :=
  (∏ j : O.ChosenIndex ⊕ O.TwistIndex, (O.tamePart (O.placeAt j))⁻¹ (s j).val.det) •
    O.formAction (fun i : O.ChosenIndex ↦ s (Sum.inl i)) y

/-- The hyperplane sums annihilate the form `y`: for rows `λ_w` at the chosen places `w`, not all
zero, the product of the sums `∑ χ_w(det s)⁻¹ s` over the invertible `s = 1 + v λ_w` kills `y`. -/
def HyperplaneSumsAnnihilate (O : DescentPair E r n) [DecidableEq O.ChosenIndex] (y : O.FormV) :
    Prop :=
  ∀ (i : O.ChosenIndex) (l : ∀ j : O.ChosenIndex, r → ResField (O.chosenPlace j)),
    l i ≠ 0 → O.formAction.asAlgebraHom
      (piTensorElem fun j : O.ChosenIndex ↦ hyperplaneSum (O.tamePart (O.chosenPlace j)) (l j)) y =
        0

variable [DecidableEq O.ChosenIndex]
section

omit [WeilData E]

/-- A descent pair `O` has two families of split places, the chosen places and a set `Q`, residue
characters `χ_w = O.tamePart w`, and a space `O.FormV` of forms on its space `V` of rank `n` with a
fixed weight and level. For a row `λ` over the residue field `k_w` of a chosen place `w`, the
hyperplane sum is `∑ χ_w(det s)⁻¹ s` over the group `hyperplaneGroup λ` of the invertible matrices
`s = 1 + v λ`, with `v` any column. The group `∏_w GL_r(k_w)` acts on these forms by
`O.formAction`: `(s_w)` acts as `∏_w χ_w(det s_w)` times right translation by an element of the
maximal level whose reductions are `diag(s_w, 1)` at the chosen places and `1` at `Q`. Suppose that
the product of the hyperplane sums of rows `λ_w`, not all zero, always kills `y`. Then the
hyperplane sum of `l ≠ 0` at the place of index `i` alone kills `y`. -/
lemma sum_formAction_mulSingle_eq_zero {y : O.FormV} (h_sums : O.HyperplaneSumsAnnihilate y)
    (i : O.ChosenIndex) {l : r → ResField (O.chosenPlace i)} (hl : l ≠ 0) :
    ∑ s : hyperplaneGroup l,
      (O.tamePart (O.chosenPlace i))⁻¹ s.val.val.det • O.formAction (Pi.mulSingle i s.val) y =
        0 := by
  -- Take the row `l` at the place `O.chosenPlace i` and the zero row, whose hyperplane sum is `1`,
  -- at the other chosen places.
  let rows : ∀ j : O.ChosenIndex, r → ResField (O.chosenPlace j) := Pi.single i l
  have h_family : (fun j ↦ hyperplaneSum (O.tamePart (O.chosenPlace j)) (rows j)) =
      Pi.mulSingle i (hyperplaneSum (O.tamePart (O.chosenPlace i)) l) := by
    ext1 j
    obtain rfl | hj := eq_or_ne j i <;> simp [rows, hyperplaneSum_zero, *]
  have h_sum : O.formAction.asAlgebraHom
      (piTensorElem fun j ↦ hyperplaneSum (O.tamePart (O.chosenPlace j)) (rows j)) y = 0 :=
    h_sums i rows (by simpa [rows] using hl)
  rwa [h_family, asAlgebraHom_piTensorElem_mulSingle, asAlgebraHom_hyperplaneSum] at h_sum

/-- For a block `s` at the single place `O.placeAt j` of index `j`, `O.blockAction` sends `y` to
`χ_w(det s)⁻¹` times `O.formAction` of the chosen-place part of `Pi.mulSingle j s` applied to `y`,
where `χ_w = O.tamePart (O.placeAt j)`. -/
lemma blockAction_mulSingle [DecidableEq O.TwistIndex] (j : O.ChosenIndex ⊕ O.TwistIndex)
    (s : GL r (ResField (O.placeAt j))) (y : O.FormV) :
    O.blockAction (Pi.mulSingle j s) y = (O.tamePart (O.placeAt j))⁻¹ s.val.det •
      O.formAction (fun i : O.ChosenIndex ↦
        Pi.mulSingle (M := fun j' : O.ChosenIndex ⊕ O.TwistIndex ↦ GL r (ResField (O.placeAt j')))
          j s (Sum.inl i)) y := by
  rw [blockAction, Fintype.prod_eq_single j fun i hi ↦ by simp [Pi.mulSingle_eq_of_ne hi],
    Pi.mulSingle_eq_same]

/-- Let `w = O.placeAt (.inl i)` be the chosen place of index `i`, and `s` in `GL_r` of its residue
field. Then `O.blockAction` of the block `s` at `w` (and `1` elsewhere) on the form `y` is
`χ_w(det s)⁻¹` times `O.formAction` of `s` at `w` on `y`. -/
lemma blockAction_mulSingle_inl [DecidableEq O.TwistIndex] (i : O.ChosenIndex)
    (s : GL r (ResField (O.placeAt (.inl i)))) (y : O.FormV) :
    O.blockAction (Pi.mulSingle (.inl i) s) y =
      (O.tamePart (O.placeAt (.inl i)))⁻¹ s.val.det • O.formAction (Pi.mulSingle i s) y := by
  -- `Pi.mulSingle` is an update of `1`, and updates commute with restriction along `Sum.inl`.
  have h_part : (fun i' : O.ChosenIndex ↦ Pi.mulSingle
      (M := fun j ↦ GL r (ResField (O.placeAt j))) (.inl i) s (.inl i')) = Pi.mulSingle i s :=
    Function.update_comp_eq_of_injective' (β := fun j ↦ GL r (ResField (O.placeAt j))) 1
      Sum.inl_injective i s
  rw [blockAction_mulSingle, h_part]
  rfl

/-- For a block `s` at the place `O.placeAt (.inr i)` of `Q` and the identity at the other places,
`O.blockAction` sends `y` to `(O.tamePart (O.placeAt (.inr i)))⁻¹ (det s) • y`. -/
lemma blockAction_mulSingle_inr [DecidableEq O.TwistIndex] (i : O.TwistIndex)
    (s : GL r (ResField (O.placeAt (.inr i)))) (y : O.FormV) :
    O.blockAction (Pi.mulSingle (.inr i) s) y = (O.tamePart (O.placeAt (.inr i)))⁻¹ s.val.det •
      y := by
  have h_one : (fun i' : O.ChosenIndex ↦ Pi.mulSingle
      (M := fun j ↦ GL r (ResField (O.placeAt j))) (.inr i) s (.inl i')) = (1 : O.ChosenGL r) :=
    funext fun _ ↦ Pi.mulSingle_eq_of_ne Sum.inl_ne_inr _
  rw [blockAction_mulSingle, h_one, map_one, one_apply_eq_self]

/-- Assume `χ_w ≠ 1` for `w ∈ Q`. Assume also `O.HyperplaneSumsAnnihilate y`: for rows `λ_w` at the
chosen places, not all zero, the product of the sums `∑ χ_w(det s)⁻¹ s` kills `y`, with
`s = 1 + v λ_w` invertible and `v` any column. Then at `w = O.placeAt j` and for a row `l ≠ 0`, the
sum of `O.blockAction s y = χ_w(det s)⁻¹ s̄ y` over `s` in `hyperplaneGroup l` is zero. Here `s̄` is
`s` at a chosen place and `1` at a place of `Q`. -/
lemma sum_blockAction_eq_zero {y : O.FormV} [DecidableEq O.TwistIndex]
    (hQ : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    (h_sums : O.HyperplaneSumsAnnihilate y) (j : O.ChosenIndex ⊕ O.TwistIndex)
    {l : r → ResField (O.placeAt j)} (hl : l ≠ 0) :
    ∑ s : hyperplaneGroup l, O.blockAction (Pi.mulSingle j s.val) y = 0 := by
  obtain i | i := j
  · simp_rw [blockAction_mulSingle_inl]
    exact sum_formAction_mulSingle_eq_zero h_sums i hl
  · -- At a place of `Q` a character sum remains.
    have hχ : O.tamePart (O.placeAt (.inr i)) ≠ 1 := hQ i
    simp_rw [blockAction_mulSingle_inr]
    rw [← sum_smul, sum_inv_det_hyperplaneGroup_eq_zero hχ hl, zero_smul]

omit [DecidableEq O.ChosenIndex] in
/-- Given a row `l` at the place `O.placeAt j` and an element `s = 1 + v₀ λ` in its hyperplane
group over the residue field, there is an integral lift `v` of `v₀` and an element `h` of
`stdLevel E n` whose local component is `rowShear O.incl v l` at `O.placeAt j` and `1` at the
other places of `O`, with the corresponding reductions modulo the maximal ideals. -/
private lemma exists_stdLevel_rowShear
    {j : O.ChosenIndex ⊕ O.TwistIndex} {l : n → LocInt (O.placeAt j)}
    {s : GL r (ResField (O.placeAt j))}
    (hs : s ∈ hyperplaneGroup fun b : r ↦ residue (LocInt (O.placeAt j)) (l (O.incl b))) :
    let res : LocInt (O.placeAt j) →+* ResField (O.placeAt j) := residue _
    ∃ (v : r → LocInt (O.placeAt j)) (h : stdLevel E n),
      s.val = 1 + vecMulVec (res ∘ v) ((res ∘ l) ∘ O.incl) ∧
      (h.val.atPlace (O.placeAt j)).val =
        (rowShear O.incl v l).map (LocInt (O.placeAt j)).subtype ∧
      (∀ i : O.ChosenIndex ⊕ O.TwistIndex, i ≠ j → h.val.atPlace (O.placeAt i) = 1) ∧
      (stdLevel.reduceAt (O.placeAt j) h).val = rowShear O.incl (res ∘ v) (res ∘ l) ∧
      ∀ i : O.ChosenIndex ⊕ O.TwistIndex, i ≠ j → stdLevel.reduceAt (O.placeAt i) h = 1 := by
  classical
  intro res
  obtain ⟨v₀, hs⟩ : ∃ v₀, s.val = 1 + vecMulVec v₀ ((res ∘ l) ∘ O.incl) := hs
  obtain ⟨v, rfl⟩ : ∃ v, res ∘ v = v₀ := residue_surjective.comp_left _
  have h_det : res (rowShear O.incl v l).det = s.val.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_rowShear, det_rowShear, hs]
  have h_unit : IsUnit (rowShear O.incl v l).det :=
    (isUnit_map_iff (residue _) _).1 (h_det.trans_ne s.det_ne_zero).isUnit
  let τ : ∀ i, GL n (LocInt (O.placeAt i)) := Pi.mulSingle j (.mk'' (rowShear O.incl v l) h_unit)
  obtain ⟨h, -, h_at⟩ := exists_stdLevel_atPlace_eq (w := O.placeAt) τ
  refine ⟨v, h, hs, ?_, fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · simp [h_at j, τ]
  · simp [h_at i, τ, hi]
  · simp only [reduceAt_eq_of_atPlace (h_at j), τ, Pi.mulSingle_eq_same]
    exact map_rowShear O.incl res v l
  · simp [reduceAt_eq_of_atPlace (h_at i), τ, hi]

/-- Let `l` be an annihilating row for `z` at the place `w` of index `j`: an integral row with
`l z = 0` at `w` whose part `λ`, the entries indexed by `O.incl`, is not `≡ 0`, and whose other
entries are `≡ 0` if `w ∈ Q`. Let `s = 1 + v λ` be invertible over the residue field, for some
column `v`. Then there is an element `h` of the maximal level `stdLevel E n` such that `h z` and `z`
have the same components at the places of `O` and right translation of `y` by `h` gives the form
`O.blockAction s y = χ_w(det s)⁻¹ s̄ y` of `s` at `w`. Here `s̄` is `s`, acting by `O.formAction`,
if `w` is a chosen place, and is `1` if `w ∈ Q`. -/
lemma exists_leftMul_eq_and_blockAction_eq [DecidableEq O.TwistIndex] {z : n × r → 𝔸f E}
    {j : O.ChosenIndex ⊕ O.TwistIndex} {l : n → LocInt (O.placeAt j)}
    (hl : IsAnnihilatingRow O.incl j.isLeft (matrixAt (O.placeAt j) z) l)
    {s : GL r (ResField (O.placeAt j))}
    (hs : s ∈ hyperplaneGroup fun b : r ↦ residue (LocInt (O.placeAt j)) (l (O.incl b)))
    (y : O.FormV) :
    ∃ h : stdLevel E n, idem O.places • leftMul E r n h z = idem O.places • z ∧
      (O.blockAction (Pi.mulSingle j s) y).val = algFormRep O.columnCount O.detExp h y.val := by
  -- Lift the column `v`, and let `h` be the matrix `rowShear O.incl v l` at `w` and `1` at the
  -- other places of `O`.
  obtain ⟨v, h, hs_eq, h_at_self, h_at_ne, h_red_self, h_red_ne⟩ := exists_stdLevel_rowShear hs
  refine ⟨h, idem_smul_eq_of_matrixAt_eq fun i ↦ ?_,
    smul_chosenGLRep_eq_apply_of_triangular y h (Pi.mulSingle j s) (fun i ↦ ?_) fun i ↦ ?_⟩
  · -- The row `l` annihilates the component of `z` at `w`, so the shear fixes it.
    rw [matrixAt_leftMul]
    obtain rfl | hi := eq_or_ne i j
    · rw [h_at_self, map_rowShear]
      exact rowShear_mul_eq_self_of_vecMul_eq_zero O.incl hl.vecMul_eq_zero
    · simp [h_at_ne i hi]
  · -- The reduction of the shear is block upper triangular with first block `s`.
    obtain rfl | hi := eq_or_ne (Sum.inl i) j
    · rw [h_red_self, Pi.mulSingle_eq_same, hs_eq, rowShear_mul_inclMatrix]
    · simp only [h_red_ne _ hi, Pi.mulSingle_eq_of_ne hi, Units.val_one, Matrix.one_mul,
        Matrix.mul_one]
  · -- At a place of `Q` the entries of `l` outside `O.incl` reduce to `0`, so the reduction of the
    -- shear is block lower triangular.
    obtain rfl | hi := eq_or_ne (Sum.inr i) j
    · rw [h_red_self, Pi.mulSingle_eq_same, hs_eq]
      exact transpose_rowShear_mul_inclMatrix _ _ (hl.residue_eq_zero Bool.false_ne_true)
    · simp only [h_red_ne _ hi, Pi.mulSingle_eq_of_ne hi, Units.val_one, transpose_one,
        Matrix.one_mul, Matrix.mul_one]

end

/-- **Points without an integral block ratio.** Let `O` be a descent pair, with spaces `W` and `V`,
chosen places, a second set `Q` of places and residue characters `χ_w`, with `χ_w ≠ 1` for `w ∈ Q`.
Let the hyperplane sums annihilate the form `y` on `V`: for rows `λ_w` over the residue fields of
the chosen places, not all zero, the product of the sums `∑ χ_w(det s)⁻¹ s` over the invertible
`s = 1 + v λ_w` kills `y`. Suppose that at some place `w` of `O` the component of `z` has no
integral block ratio: it is false that its rows `O.incl` form an invertible block `z'` such that,
for the other rows `z''`, the matrix `z'' z'⁻¹` is integral, and `≡ 0` if `w` is chosen. Then
`B(1_C, y) = 0` for the class `C` of `z` modulo any idele `t` at the places of `O`. Here
`B(Ψ, y) = descentPairing u P g Ψ y` is the value at the adelic point `g` of `U(W)` of the theta
lift, by the datum `v_P ⊗ Ψ ⊗ vac`, of the conjugate of the matrix coefficient of `y` for the linear
functional `u`. -/
lemma descentPairing_eq_zero_of_not_hasIntegralBlockRatio {y : O.FormV}
    (hQ : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    (h_sums : O.HyperplaneSumsAnnihilate y) {z : n × r → 𝔸f E} {j : O.ChosenIndex ⊕ O.TwistIndex}
    (hz : ¬HasIntegralBlockRatio O.incl j.isLeft (matrixAt (O.placeAt j) z)) (t : (𝔸f E)ˣ) :
    descentPairing u P g (cosetIndicator O.places t z) y = 0 := by
  classical
  obtain ⟨l, hl⟩ := exists_isAnnihilatingRow_of_not_hasIntegralBlockRatio hz
  let l₀ (b : r) : ResField (O.placeAt j) := residue _ (l (O.incl b))
  let B : O.FormV →ₗ⋆[ℂ] ℂ := descentPairing u P g (cosetIndicator O.places t z)
  -- For each `s = 1 + v λ` some element `h` of the maximal level preserves the class of `z` and
  -- acts on `y` through `s`. So each term of the vanishing sum over `s` pairs as `y` does.
  have h_term (s : hyperplaneGroup l₀) : B (O.blockAction (Pi.mulSingle j s.val) y) = B y := by
    obtain ⟨h, h_fix, h_act⟩ := exists_leftMul_eq_and_blockAction_eq hl s.prop y
    simpa only [cosetIndicator_leftMul_inv_of_fixed t h_fix] using
      descentPairing_translate u P g h (cosetIndicator O.places t z) h_act
  refine (smul_eq_zero_iff_right (Fintype.card_ne_zero (α := hyperplaneGroup l₀))).1 ?_
  calc Fintype.card (hyperplaneGroup l₀) • B y
      = ∑ s : hyperplaneGroup l₀, B (O.blockAction (Pi.mulSingle j s.val) y) := by simp [h_term]
    _ = 0 := by rw [← map_sum, sum_blockAction_eq_zero hQ h_sums j hl.residue_ne_zero, map_zero]

/-- **The bottom of the tower.** Let `O` be a descent pair: spaces `W = O.W` and `V = stdSpace E n`
of ranks `r` and `n`, two families of split places and residue characters `χ_w = O.tamePart w`. Let
`y` be a form on `V` and `u` a linear functional on its values. Assume that `χ_w` is nontrivial for
`w ∈ Q`, and that the hyperplane sums annihilate `y`: for rows `λ_w` at the chosen places, not all
zero, the product of the sums `∑ χ_w(det s)⁻¹ s` over the invertible `s = 1 + v λ_w`, with `v` any
column, kills `y`. Assume that the descents of the conjugate of the matrix coefficient
`algFormCoeff 1 u y` by the data `v_P ⊗ Ψ_bl ⊗ vac` vanish for all polynomials `P`. Then its
descents, for the character `O.charW` of `U(1)` attached to `W`, vanish for all data that are the
vacuum at the finite places other than the chosen places, the places of `Q` and their conjugates. -/
theorem descentsVanish_of_hyperplaneSumsAnnihilate {y : O.FormV}
    (hQ : ∀ i : O.TwistIndex, O.tamePart (O.twistPlace i) ≠ 1)
    (h_sums : O.HyperplaneSumsAnnihilate y)
    (h_datum : ∀ P : MvPolynomial (InfinitePlace E × n × r) ℂ, BlockDescentVanishes u P y) :
    DescentsVanish O.W (stdSpace E n) O.charW O.places.conjClosureᶜ
      (star (algFormCoeff 1 u y.val)) := by
  -- It suffices to treat the data `v_P ⊗ Ψ ⊗ vac`, and then the small classes around each `z`.
  refine .of_schrodingerOp O.isConjDisjoint_places (isAutomorphic_star_algFormCoeff u y)
    fun P Ψ hΨ ↦ funext fun g ↦ ?_
  suffices h_small : ∀ z : n × r → 𝔸f E, Ψ z ≠ 0 → ∀ᶠ i : ℕ in atTop,
      descentPairing u P g (cosetIndicator O.places (factorialIdele E i) z) y = 0 by
    change descentPairing u P g Ψ y = 0
    exact IsSchwartzBruhat.mem_of_eventually_coset (S := O.places) Ψ
      ((descentPairing u P g).flip y).ker h_small
  intro z _
  by_cases! hz : ∀ j, HasIntegralBlockRatio O.incl j.isLeft (matrixAt (O.placeAt j) z)
  · exact eventually_descentPairing_eq_zero_of_hasIntegralBlockRatio u P g (h_datum P) hz
  · obtain ⟨j, hj⟩ := hz
    exact .of_forall fun i ↦ descentPairing_eq_zero_of_not_hasIntegralBlockRatio u P g hQ h_sums hj
      _

end DescentPair

end New

end
