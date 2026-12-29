module

public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import New.OneLift.FalseLifts.BlocksAndCosets
public import New.UpperBound.Objects.AuxiliaryPair

/-!
# Level translates and the translated block datum

Helper lemmas for `New.OneLift.FalseLifts.BottomOfTower` on a descent pair `O`:
* Local matrix coordinates `DescentPair.matrixAt`, the finite adelic right multiplication
  `DescentPair.rightMul` by `U(W)`, and the left action `DescentPair.leftMul` of `U(V)` on `n × r`
  matrices, with local-to-global lifting to `stdLevel` and `O.levelGroup`.
* The right-translated block datum `O.translatedBlockFn A` (`Ψ_bl(· A)`), its equivariance under
  `O.levelGroup` (`translatedBlockFn_leftMul`), and the orbit description of its support
  (`exists_leftMul_eq_of_translatedBlockFn_ne_zero`).
* The twisted level-group translation `O.levelTranslate`, finiteness of its orbits on small coset
  indicators (`finite_range_levelTranslate`), and uniqueness of `O.levelTranslate`-invariant
  functions supported inside the support of `O.translatedBlockFn A` (`eq_smul_translatedBlockFn`,
  `translatedBlockFn_eq_one_of_hasIntegralBlockRatio`).
-/

@[expose] public section

noncomputable section

namespace New

open Matrix Finset IsLocalRing stdLevel Gf

namespace DescentPair

variable {E r n : Type} [Field E] [CMType E]

/-- The component at `w` of a finite adelic `n × r` matrix. -/
def matrixAt (w : FinPlace E) (x : n × r → 𝔸f E) : Matrix n r (LocField w) :=
  (vecToMatrix x).map (evalAt w)

/-- Evaluating `matrixAt w x` at row `a` and column `b` equals `x (a, b) w`. -/
lemma matrixAt_apply (w : FinPlace E) (x : n × r → 𝔸f E) (a : n) (b : r) :
    matrixAt w x a b = x (a, b) w := rfl

/-- Right multiplication `x ↦ x A` of a finite adelic `n × r` matrix by an element `A` of `Gf E r`,
acting on the vectorized coordinates `n × r → 𝔸f E` (companion to `leftMul`). -/
abbrev rightMul [Fintype r] [DecidableEq r] (x : n × r → 𝔸f E) (A : Gf E r) : n × r → 𝔸f E :=
  matrixToVec (vecToMatrix x * (A : Matrix r r (𝔸f E)))

/-- The component of `x A` (`rightMul x A`) at `w` is the product of the components of `x` and
`A`. -/
lemma matrixAt_mul [Fintype r] [DecidableEq r] (w : FinPlace E) (x : n × r → 𝔸f E) (A : Gf E r) :
    matrixAt w (rightMul x A) =
      matrixAt w x * (A.atPlace w).val := Matrix.map_mul

variable [DecidableEq n]

/-- The component of `(1, 0)ᵀ A` at `w` is `(1, 0)ᵀ` times the component of `A`; the rows `ι` carry
the identity block. -/
lemma matrixAt_inclMatrix_mul [Fintype r] [DecidableEq r]
    (w : FinPlace E) (ι : r ↪ n) (A : Gf E r) :
    matrixAt w (rightMul (matrixToVec (inclMatrix (𝔸f E) ι)) A) =
      inclMatrix (LocField w) ι * (A.atPlace w).val := by
  rw [← map_inclMatrix (evalAt w)]
  exact Matrix.map_mul

variable [Fintype n]

variable (E r n) in
/-- The action `x ↦ h x` of the finite adelic points of `U(V)` on finite adelic `n × r` matrices. -/
def leftMul : Representation (𝔸f E) (Gf E n) (n × r → 𝔸f E) where
  toFun h := (LinearEquiv.curry (𝔸f E) (𝔸f E) n r).symm.conj
    (mulLeftLinearMap r (𝔸f E) (h : Matrix n n (𝔸f E)))
  map_one' := LinearMap.ext fun x ↦ congrArg matrixToVec (vecToMatrix x).one_mul
  map_mul' h k := LinearMap.ext fun x ↦ congrArg matrixToVec
    (Matrix.mul_assoc (h : Matrix n n (𝔸f E)) (k : Matrix n n (𝔸f E)) (vecToMatrix x))

/-- `leftMul E r n h x` is `matrixToVec` of the matrix product
`h * vecToMatrix x`. -/
lemma leftMul_apply (h : Gf E n) (x : n × r → 𝔸f E) :
    leftMul E r n h x = matrixToVec ((h : Matrix n n (𝔸f E)) * vecToMatrix x) := rfl

/-- The component of `h x` at `w` is the product of the components of `h` and `x`. -/
lemma matrixAt_leftMul (w : FinPlace E) (h : Gf E n) (x : n × r → 𝔸f E) :
    matrixAt w (leftMul E r n h x) = (h.atPlace w).val * matrixAt w x := Matrix.map_mul

/-- For an element `k` of the maximal level and a matrix `x`, `k x` (left multiplication) is
integral at `S` if and only if `x` is. -/
lemma leftMul_mem_integralBox_iff {S : Set (FinPlace E)} (k : stdLevel E n) {x : n × r → 𝔸f E} :
    leftMul E r n k x ∈ integralBox (n × r) S ↔ x ∈ integralBox (n × r) S := by
  have h_le (k : stdLevel E n) {x : n × r → 𝔸f E} (hx : x ∈ integralBox (n × r) S) :
      leftMul E r n k x ∈ integralBox (n × r) S := by
    have h_int : IsIntMatrix (Ô E) ((k.val : Matrix n n (𝔸f E)) * (idem S • vecToMatrix x)) :=
      IsIntMatrix.mul (mem_stdLevel.1 k.prop) (fun i j ↦ hx (i, j))
    rw [Matrix.mul_smul] at h_int
    exact fun ⟨a, b⟩ ↦ h_int a b
  exact ⟨fun h ↦ by simpa using h_le k⁻¹ h, h_le k⟩

/-- For `k` in the maximal level `stdLevel E n`, the indicator `cosetIndicator S t z` of the class
of `z` modulo `t` at the places of `S`, evaluated at `k⁻¹ x`, equals `cosetIndicator S t (k z)`
evaluated at `x`. -/
lemma cosetIndicator_leftMul_inv {S : Set (FinPlace E)} (t : (𝔸f E)ˣ) (k : stdLevel E n)
    (z x : n × r → 𝔸f E) :
    cosetIndicator S t z (leftMul E r n k.val⁻¹ x) = cosetIndicator S t (leftMul E r n k z) x := by
  classical
  have h_move : leftMul E r n k (t⁻¹.val • (leftMul E r n k.val⁻¹ x - z)) =
      t⁻¹.val • (x - leftMul E r n k z) := by simp
  exact if_congr (by rw [← h_move, leftMul_mem_integralBox_iff]) rfl rfl

/-- An element `k` of the maximal level that fixes the components of `z` at `S` preserves the class
of `z` modulo the idele `t` at the places of `S`. -/
lemma cosetIndicator_leftMul_inv_of_fixed {S : Set (FinPlace E)} (t : (𝔸f E)ˣ) {k : stdLevel E n}
    {z : n × r → 𝔸f E} (h_fix : idem S • leftMul E r n k z = idem S • z) :
    (fun x : n × r → 𝔸f E ↦ cosetIndicator S t z (leftMul E r n k.val⁻¹ x)) =
      cosetIndicator S t z := by
  classical
  refine funext fun x ↦ (cosetIndicator_leftMul_inv t k z x).trans (if_congr ?_ rfl rfl)
  change idem S • t⁻¹.val • (x - leftMul E r n k z) ∈ stdLattice E (n × r) ↔
    idem S • t⁻¹.val • (x - z) ∈ stdLattice E (n × r)
  simp only [smul_comm (idem S) t⁻¹.val, smul_sub (idem S), h_fix]

variable [Fintype r] [DecidableEq r] {O : DescentPair E r n}

/-- An element `k` of the maximal level `stdLevel E n` lies in `O.levelGroup` if its reductions fix
`inclMatrix O.incl = (1, 0)ᵀ` at the chosen places `O.placeAt (.inl i)`, and at the places
`O.placeAt (.inr i)` of `Q` have zero entries in rows `O.incl` outside the columns `O.incl`. -/
lemma mem_levelGroup_of_reduceAt {k : stdLevel E n}
    (h_chosen : ∀ i : O.ChosenIndex, (stdLevel.reduceAt (O.placeAt (.inl i)) k).val *
      inclMatrix (ResField (O.placeAt (.inl i))) O.incl =
        inclMatrix (ResField (O.placeAt (.inl i))) O.incl)
    (h_twist : ∀ (i : O.TwistIndex) (a : r) (b : n), b ∉ Set.range O.incl →
      (stdLevel.reduceAt (O.placeAt (.inr i)) k).val (O.incl a) b = 0) :
    k.val ∈ O.levelGroup := by
  refine mem_levelOf.2 ⟨k.prop, ?_⟩
  rintro (i | i) -
  exacts [mem_stabilizer_col_iff.2 (h_chosen i), (mem_rangeParabolic_iff O.incl).2 (h_twist i)]

/-- The function `Ψ_bl(· A)`: the block datum of `O` as a function of an adelic `n × r` matrix,
translated on the right by `A`. -/
def translatedBlockFn (O : DescentPair E r n) (A : Gf E r) (x : n × r → 𝔸f E) : ℂ :=
  residueDatum O.placeAt O.residueBlockDatum (rightMul x A)

/-- The function `residueDatum O.placeAt O.residueBlockDatum`, the block datum Ψ_bl read on finite
adelic matrices through their reductions at the places `O.placeAt`, is Schwartz–Bruhat above
`O.places`. -/
lemma isSchwartzBruhat_residueDatum_residueBlockDatum :
    IsSchwartzBruhat O.places (residueDatum O.placeAt O.residueBlockDatum) :=
  isSchwartzBruhat_residueDatum O.residueBlockDatum O.apart.star_ne

instance (A : Gf E r) : IsSchwartzBruhat O.places (O.translatedBlockFn A) := by
  -- The map `x ↦ x A` is given by an invertible matrix `T` on the entries of `x`.
  let T : GL (n × r) (𝔸f E) := (G.onHom (s := 1) (s' := (1 : n → ℤˣ)) ((1, A), 1)).2⁻¹.val
  have h_eq (x : n × r → 𝔸f E) :
      residueDatum O.placeAt O.residueBlockDatum (T.val *ᵥ x) = O.translatedBlockFn A x := by
    simp [T, translatedBlockFn, onHom_snd_inv_mulVec]
  simpa only [h_eq] using (isSchwartzBruhat_residueDatum_residueBlockDatum (O := O)).comp_mulVec T

/-- The function `Ψ = O.residueBlockDatum` of families `X` of residue matrices is
`∏_{w ∈ Q} χ_w(det X_w')` if `X_w = (1, 0)ᵀ` at all chosen places, and `0` otherwise. Let `τ` lie in
`descentResidueLevel`: it fixes `(1, 0)ᵀ` at the chosen places and is block lower triangular at `Q`.
Then `Ψ(τ X) = c Ψ(X)`, where `c` is the conjugate of
`O.residueLevelChar τ = ∏_{w ∈ Q} χ_w(det τ_w')⁻¹`, with `τ_w'` the block of `τ_w` of the rows and
columns `O.incl`. -/
lemma residueBlockDatum_mul (τ : descentResidueLevel O.toLevelPlaces O.incl)
    (X : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt j))) :
    (O.residueBlockDatum fun j : O.ChosenIndex ⊕ O.TwistIndex ↦ (τ.val j).val * X j) =
      star (O.residueLevelChar τ) * O.residueBlockDatum X := by
  have h_char : O.residueLevelChar τ⁻¹ = star (O.residueLevelChar τ) := by
    rw [map_inv]
    exact RCLike.inv_eq_conj <|
      (O.residueLevelChar.isOfFinOrder (isOfFinOrder_of_finite τ)).norm_eq_one
  -- Take the right action to be trivial and the left level element to be `τ⁻¹`.
  simpa [h_char, -Sum.elim_inl, -Sum.elim_inr] using
    O.residueBlockDatum_inv_mul_mul (j := τ⁻¹) (k := 1) (k' := (τ⁻¹).val)
      (fun _ ↦ by simp [-Sum.elim_inl]) (fun _ ↦ rfl) X

section

omit [DecidableEq n]

/-- Suppose the component of the adelic matrix `x` at each `O.placeAt j` is a matrix `Z j` over the
local integers. Let `f` be a function of families of residue matrices. Then
`residueDatum O.placeAt f`, which reads `f` on the reductions of a matrix integral at these places,
takes at `x` the value of `f` at the reductions of the `Z j`. -/
lemma residueDatum_of_eq_map {x : n × r → 𝔸f E}
    (f : (∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt j))) → ℂ)
    (Z : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (LocInt (O.placeAt j)))
    (hZ : ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
      matrixAt (O.placeAt j) x = (Z j).map (LocInt (O.placeAt j)).subtype) :
    residueDatum O.placeAt f x =
      f fun j : O.ChosenIndex ⊕ O.TwistIndex ↦ (Z j).map (residue (LocInt (O.placeAt j))) := by
  have h_entry (j : O.ChosenIndex ⊕ O.TwistIndex) (p : n × r) :
      x p (O.placeAt j) = (Z j p.1 p.2).val := by
    rw [← matrixAt_apply, hZ j, Matrix.map_apply, ValuationSubring.subtype_apply]
  rw [residueDatum, ite_eq_left fun j p ↦ by simp [h_entry]]
  congr with j a b
  change residueOrZero (x (a, b) (O.placeAt j)) = residue _ (Z j a b)
  rw [h_entry, residueOrZero_coe]

/-- Two matrices with the same components at the places of `O` have the same product with the adele
`idem O.places`, which is `1` at these places and `0` elsewhere. -/
lemma idem_smul_eq_of_matrixAt_eq {x y : n × r → 𝔸f E}
    (h_eq : ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
      matrixAt (O.placeAt j) x = matrixAt (O.placeAt j) y) :
    idem O.places • x = idem O.places • y := by
  ext ⟨a, b⟩ w : 2
  change idem O.places w * x (a, b) w = idem O.places w * y (a, b) w
  obtain ⟨j, rfl⟩ | hw := Classical.em (w ∈ O.places)
  · rw [← matrixAt_apply, ← matrixAt_apply (x := y), h_eq j]
  · rw [idem_of_notMem hw, zero_mul, zero_mul]

/-- The components of a matrix that is integral at the places of `O` are integral matrices. -/
lemma exists_eq_map_of_mem_integralBox {x : n × r → 𝔸f E} (hx : x ∈ integralBox (n × r) O.places) :
    ∃ Z : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (LocInt (O.placeAt j)),
      ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
        matrixAt (O.placeAt j) x = (Z j).map (LocInt (O.placeAt j)).subtype :=
  ⟨fun j a b ↦ ⟨x (a, b) (O.placeAt j), idem_mul_mem_Ô.1 (hx (a, b)) _ ⟨j, rfl⟩⟩, fun _ ↦ rfl⟩

/-- The function `residueDatum O.placeAt f` vanishes at a matrix `x` that is not integral at some
place of `O`. -/
lemma residueDatum_of_notMem {x : n × r → 𝔸f E}
    (f : (∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (ResField (O.placeAt j))) → ℂ)
    (hx : x ∉ integralBox (n × r) O.places) : residueDatum O.placeAt f x = 0 :=
  ite_eq_right fun h_int ↦ hx fun p ↦ idem_mul_mem_Ô.2 (Set.forall_mem_range.2 fun j ↦ h_int j p)

end

/-- On an integral matrix `u`, left multiplication by `h ∈ O.levelGroup` multiplies
`residueDatum O.placeAt O.residueBlockDatum u` by `star (O.levelChar h)`: at each place of `O`,
`h` lifts to an integral invertible matrix `τ`, so the reduction of `h u` is the reduction of `τ`
times that of `u`, and the reduced block of `τ` contributes `χ_w(det h')⁻¹`, whose product over
the places is `star (O.levelChar h)`. -/
private lemma residueDatum_residueBlockDatum_leftMul_of_mem_integralBox (h : O.levelGroup)
    {u : n × r → 𝔸f E} (hu : u ∈ integralBox (n × r) O.places) :
    residueDatum O.placeAt O.residueBlockDatum (leftMul E r n h u) =
      star (O.levelChar h) * residueDatum O.placeAt O.residueBlockDatum u := by
  let k : stdLevel E n := ⟨h, levelOf_le_stdLevel h.prop⟩
  obtain ⟨Z, hZ⟩ := exists_eq_map_of_mem_integralBox hu
  have h_int (j) : ∃ τ : GL n (LocInt (O.placeAt j)),
      GeneralLinearGroup.map (LocInt (O.placeAt j)).subtype τ = k.val.atPlace (O.placeAt j) :=
    mem_stdLevel_iff.1 k.prop (O.placeAt j)
  choose τ hτ using h_int
  have h_mul (j) : matrixAt (O.placeAt j) (leftMul E r n k u) =
      ((τ j).val * Z j).map (LocInt (O.placeAt j)).subtype := by
    rw [matrixAt_leftMul, hZ, ← hτ, Matrix.map_mul]
    rfl
  let τ₀ : descentResidueLevel O.toLevelPlaces O.incl := levelOf.reduction _ _ h
  have h_red (j) :
      ((τ j).val * Z j).map (residue _) = (τ₀.val j).val * (Z j).map (residue _) := by
    have h_at : τ₀.val j = GeneralLinearGroup.map (residue _) (τ j) :=
      reduceAt_eq_of_atPlace (hτ j).symm
    rw [Matrix.map_mul, h_at]
    rfl
  have h_char : O.levelChar h = O.residueLevelChar τ₀ := rfl
  rw [residueDatum_of_eq_map _ Z hZ, residueDatum_of_eq_map _ _ h_mul, funext h_red, h_char]
  exact residueBlockDatum_mul τ₀ _

/-- Let `Ψ = O.translatedBlockFn A`, that is `Ψ(x) = Ψ_bl(x A)`. For `h` in `O.levelGroup` we have
`Ψ(h x) = c Ψ(x)`, where `leftMul` is the action `x ↦ h x` and `c` is the conjugate of
`O.levelChar h = ∏_{w ∈ Q} χ_w(det h')⁻¹`, with `h'` the block of the rows and columns `O.incl` of
the reduction of `h` at `w`. -/
lemma translatedBlockFn_leftMul (A : Gf E r) (h : O.levelGroup) (x : n × r → 𝔸f E) :
    O.translatedBlockFn A (leftMul E r n h x) = star (O.levelChar h) * O.translatedBlockFn A x := by
  -- Both sides vanish unless `u = x A` is integral at the places of `O`; then the rule holds for
  -- the reductions.
  let u : n × r → 𝔸f E := rightMul x A
  have h_assoc : rightMul (leftMul E r n h x) A = leftMul E r n h u :=
    congrArg matrixToVec (Matrix.mul_assoc _ (vecToMatrix x) _)
  rw [translatedBlockFn, translatedBlockFn, h_assoc]
  by_cases! hu : u ∉ integralBox (n × r) O.places
  · rw [residueDatum_of_notMem _ hu, mul_zero,
      residueDatum_of_notMem _
        ((leftMul_mem_integralBox_iff ⟨h, levelOf_le_stdLevel h.prop⟩).not.2 hu)]
  · exact residueDatum_residueBlockDatum_leftMul_of_mem_integralBox h hu

/-- Let `u j` be integral `n × r` matrices at the places of `O` that reduce to `(1, 0)ᵀ` at the
chosen places and whose completions `completeColumns O.incl (u j) = (u' 0; u'' 1)` are
invertible. Then some element of the level group of `O` has these completions as its components
at the places of `O`. -/
private lemma exists_mem_levelGroup_atPlace_eq_completeColumns
    {u : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (LocInt (O.placeAt j))}
    (h_chosen : ∀ i : O.ChosenIndex, (u (.inl i)).map (residue _) = inclMatrix _ O.incl)
    (h_unit : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, IsUnit (completeColumns O.incl (u j)).det) :
    ∃ h : stdLevel E n, h.val ∈ O.levelGroup ∧ ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
      h.val.atPlace (O.placeAt j) = GeneralLinearGroup.map (LocInt (O.placeAt j)).subtype
        (.mk'' (completeColumns O.incl (u j)) (h_unit j)) := by
  obtain ⟨h, -, h_at⟩ := exists_stdLevel_atPlace_eq (w := O.placeAt) fun j ↦
    .mk'' (completeColumns O.incl (u j)) (h_unit j)
  have h_red (j) :
      (stdLevel.reduceAt (O.placeAt j) h).val =
        completeColumns O.incl ((u j).map (residue _)) := by
    rw [reduceAt_eq_of_atPlace (h_at j)]
    exact map_completeColumns O.incl (residue _) (u j)
  -- The columns `O.incl` of `(u' 0; u'' 1)` are those of `u`, and its upper right block is `0`.
  refine ⟨h, mem_levelGroup_of_reduceAt (fun i ↦ ?_) fun i a b hb ↦ ?_, h_at⟩
  · rw [h_red, h_chosen]
    exact completeColumns_mul_inclMatrix O.incl _
  · rw [h_red, completeColumns_apply_of_notMem _ _ a hb]

/-- If the block datum of `O`, translated on the right by `A` (`translatedBlockFn`), is nonzero at
the finite adelic `n × r` matrix `x`, then at the places of `O` the matrix `x` equals `h ι A⁻¹` for
some `h` in the level group of `O`. Here `ι` is the inclusion matrix of `O.incl`, and
multiplication by `idem O.places` keeps only the components at the places of `O`. -/
lemma exists_leftMul_eq_of_translatedBlockFn_ne_zero {A : Gf E r} {x : n × r → 𝔸f E}
    (hx : O.translatedBlockFn A x ≠ 0) :
    ∃ h : O.levelGroup, idem O.places • x = idem O.places • leftMul E r n h
      (rightMul (matrixToVec (inclMatrix (𝔸f E) O.incl)) A⁻¹) := by
  classical
  -- The point `x A` of the support of the block datum has integral components `u j` at the places
  -- of `O`. They are `≡ (1, 0)ᵀ` at the chosen places, and their upper block `u'` is invertible
  -- modulo the places of `Q`.
  let xA : n × r → 𝔸f E := rightMul x A
  have h_int : xA ∈ integralBox (n × r) O.places :=
    by_contra fun h ↦ hx (residueDatum_of_notMem O.residueBlockDatum h)
  obtain ⟨u, hu⟩ : ∃ u : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, Matrix n r (LocInt (O.placeAt j)),
      ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
        matrixAt (O.placeAt j) xA = (u j).map (LocInt (O.placeAt j)).subtype :=
    exists_eq_map_of_mem_integralBox h_int
  obtain ⟨h_chosen, h_twist⟩ :
      (∀ i : O.ChosenIndex, (u (.inl i)).map (residue _) = inclMatrix _ O.incl) ∧
      ∀ i ∈ (univ : Finset O.TwistIndex), O.tamePart (O.placeAt (.inr i))
        (((u (.inr i)).map (residue _)).submatrix O.incl id).det ≠ 0 := by
    rwa [translatedBlockFn, residueDatum_of_eq_map _ u hu, residueBlockDatum, ite_ne_right_iff,
      prod_ne_zero_iff] at hx
  have h_unit (j) : IsUnit (completeColumns O.incl (u j)).det := by
    rw [det_completeColumns, ← isUnit_map_iff (residue (LocInt _)), RingHom.map_det]
    change IsUnit (((u j).map (residue _)).submatrix O.incl id).det
    obtain i | i := j
    · simp only [h_chosen i, submatrix_inclMatrix, det_one, isUnit_one]
    · exact MulChar.apply_ne_zero_iff.1 (h_twist i (mem_univ i))
  -- Some `h` in the level group has the components `(u' 0; u'' 1)`, so it carries `(1, 0)ᵀ` to
  -- `u j` at each place of `O`.
  obtain ⟨h, h_mem, h_at⟩ := exists_mem_levelGroup_atPlace_eq_completeColumns h_chosen h_unit
  refine ⟨⟨h, h_mem⟩, idem_smul_eq_of_matrixAt_eq fun j ↦ ?_⟩
  have h_comp : (h.val.atPlace (O.placeAt j)).val =
      completeColumns O.incl (matrixAt (O.placeAt j) x * (A.atPlace (O.placeAt j)).val) := by
    rw [← matrixAt_mul, hu j, h_at j]
    exact map_completeColumns O.incl (LocInt (O.placeAt j)).subtype (u j)
  rw [matrixAt_leftMul, matrixAt_inclMatrix_mul, ← Matrix.mul_assoc, h_comp,
    completeColumns_mul_inclMatrix, map_inv, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- The translation `Ψ ↦ c Ψ(h⁻¹ ·)` by an element `h` of the level group of `O`, where `c` is the
conjugate of the level character `O.levelChar h`: the product over the places `w ∈ Q` of
`χ_w(det h_w')⁻¹`, for the first diagonal block `h_w'` of the reduction of `h` at `w`. -/
def levelTranslate (O : DescentPair E r n) :
    Representation ℂ O.levelGroup ((n × r → 𝔸f E) → ℂ) where
  toFun h := star (O.levelChar h) • LinearMap.funLeft ℂ ℂ (leftMul E r n h.val⁻¹)
  map_one' := LinearMap.ext fun Ψ ↦ funext fun x ↦ by simp
  map_mul' h k := LinearMap.ext fun Ψ ↦ funext fun x ↦ by
    simpa [mul_assoc] using mul_left_comm (star (O.levelChar h)) (star (O.levelChar k)) _

lemma levelTranslate_apply (h : O.levelGroup) (Ψ : (n × r → 𝔸f E) → ℂ) (x : n × r → 𝔸f E) :
    O.levelTranslate h Ψ x = star (O.levelChar h) * Ψ (leftMul E r n h.val⁻¹ x) := rfl

/-- The indicator of the class of `z` modulo `i!` at the places of `O` has finitely many translates
under the level group. -/
lemma finite_range_levelTranslate (i : ℕ) (z : n × r → 𝔸f E) :
    (Set.range fun h : O.levelGroup ↦
      O.levelTranslate h (cosetIndicator O.places (factorialIdele E i) z)).Finite := by
  -- The character takes finitely many values, and the class of `k z` is a locally constant
  -- function on the compact group `stdLevel E n`.
  let C (q : n × r → 𝔸f E) : (n × r → 𝔸f E) → ℂ := cosetIndicator O.places (factorialIdele E i) q
  have h_cont : Continuous fun k : stdLevel E n ↦ leftMul E r n k z := by
    refine continuous_pi fun p ↦ ?_
    simp only [leftMul_apply, matrixToVec, Matrix.mul_apply]
    fun_prop
  have : CompactSpace (stdLevel E n) := isCompact_iff_compactSpace.1 isCompact_stdLevel
  have h_class : (Set.range fun k : stdLevel E n ↦ C (leftMul E r n k z)).Finite :=
    ((isLocallyConstant_cosetIndicator_factorialIdele i).comp_continuous h_cont).range_finite
  refine ((Set.finite_range O.residueLevelChar).image2 (fun c Ψ ↦ star c • Ψ) h_class).subset
    (Set.range_subset_iff.2 fun h ↦ ?_)
  let k : stdLevel E n := ⟨h, levelOf_le_stdLevel h.prop⟩
  have h_translate : O.levelTranslate h (C z) = star (O.levelChar h) • C (leftMul E r n k z) :=
    funext fun x ↦ congrArg (star (O.levelChar h) * ·) (cosetIndicator_leftMul_inv _ k z x)
  rw [h_translate]
  exact Set.mem_image2_of_mem ⟨levelOf.reduction _ _ h, rfl⟩ (Set.mem_range_self k)

/-- Let `Ψ₀ = O.translatedBlockFn A = Ψ_bl(· A)` be the block datum of the descent pair `O`,
translated on the right by `A`. Let the function `Ψ` of finite adelic `n × r` matrices depend only
on the components at the places of `O` and vanish wherever `Ψ₀` does. Let it be fixed by the twisted
translations `O.levelTranslate h : Ψ ↦ c Ψ(h⁻¹ ·)` for `h` in the level group, where `c` is the
conjugate of the level character `O.levelChar h`. If `Ψ₀ z = 1`, then `Ψ = Ψ z • Ψ₀`. -/
lemma eq_smul_translatedBlockFn {A : Gf E r} {Ψ : (n × r → 𝔸f E) → ℂ} {z : n × r → 𝔸f E}
    (hz : O.translatedBlockFn A z = 1) (h_idem : ∀ x : n × r → 𝔸f E, Ψ (idem O.places • x) = Ψ x)
    (h_inv : ∀ h : O.levelGroup, O.levelTranslate h Ψ = Ψ)
    (h_supp : ∀ x : n × r → 𝔸f E, O.translatedBlockFn A x = 0 → Ψ x = 0) :
    Ψ = Ψ z • O.translatedBlockFn A := by
  -- Both functions read only the components at the places of `O`. There the orbit of
  -- `base = (1, 0)ᵀ A⁻¹` contains the support of `Ψ₀`, and both functions follow the same rule
  -- on it.
  let base : n × r → 𝔸f E := rightMul (matrixToVec (inclMatrix (𝔸f E) O.incl)) A⁻¹
  have h_orbit (x : n × r → 𝔸f E) (hx : O.translatedBlockFn A x ≠ 0) :
      ∃ c : ℂ, Ψ x = c * Ψ base ∧ O.translatedBlockFn A x = c * O.translatedBlockFn A base := by
    obtain ⟨h, h_eq⟩ := exists_leftMul_eq_of_translatedBlockFn_ne_zero hx
    refine ⟨star (O.levelChar h), ?_, ?_⟩
    · calc Ψ x = O.levelTranslate h Ψ (leftMul E r n h base) := by
            rw [h_inv, ← h_idem x, h_eq, h_idem]
        _ = star (O.levelChar h) * Ψ base := by simp [levelTranslate_apply]
    · have h_idem₀ := IsSchwartzBruhat.idem_smul (S := O.places) (Ψ := O.translatedBlockFn A)
      rw [← h_idem₀ x, h_eq, h_idem₀, translatedBlockFn_leftMul]
  ext x
  by_cases hx : O.translatedBlockFn A x = 0
  · simp [hx, h_supp x hx]
  obtain ⟨c, hΨx, hΨ₀x⟩ := h_orbit x hx
  obtain ⟨d, hΨz, hΨ₀z⟩ := h_orbit z (hz.trans_ne one_ne_zero)
  calc Ψ x = c * Ψ base * O.translatedBlockFn A z := by rw [hz, mul_one, hΨx]
    _ = Ψ z * O.translatedBlockFn A x := by simp only [hΨ₀z, hΨz, hΨ₀x, mul_assoc, mul_left_comm]

/-- Let `z'` be the block of the rows `O.incl` of `z` and `z''` the block of the other rows. Let `z`
have an integral block ratio at every place of `O`: there `z'` is invertible and `z'' z'⁻¹` is
integral, and `≡ 0` at the chosen places (`j.isLeft`). If `A` has the components `z'⁻¹` at the
places of `O`, then the block datum takes the value `1` at `z A`, whose components there are
`(1, z'' z'⁻¹)ᵀ`. -/
lemma translatedBlockFn_eq_one_of_hasIntegralBlockRatio {A : Gf E r} {z : n × r → 𝔸f E}
    (hz : ∀ j : O.ChosenIndex ⊕ O.TwistIndex,
      HasIntegralBlockRatio O.incl j.isLeft (matrixAt (O.placeAt j) z))
    (hA : ∀ j : O.ChosenIndex ⊕ O.TwistIndex, (A.atPlace (O.placeAt j)).val =
      ((matrixAt (O.placeAt j) z).submatrix O.incl id)⁻¹) :
    O.translatedBlockFn A z = 1 := by
  -- The components `y j` of `z A` have upper block `1` and are integral matrices `u j`.
  let y (j) : Matrix n r (LocField (O.placeAt j)) :=
    matrixAt (O.placeAt j) z * ((matrixAt (O.placeAt j) z).submatrix O.incl id)⁻¹
  have h_top (j) : (y j).submatrix O.incl id = 1 := mul_nonsing_inv _ (hz j).isUnit_det
  have h_int (j) (a : n) (b : r) : y j a b ∈ LocInt (O.placeAt j) := by
    obtain ⟨c, rfl⟩ | ha := Classical.em (a ∈ Set.range O.incl)
    · have h_entry : y j (O.incl c) b = if c = b then 1 else 0 := congrFun₂ (h_top j) c b
      simp [h_entry, ite_mem]
    · exact (hz j).valuation_le_one a ha b
  let u (j) : Matrix n r (LocInt (O.placeAt j)) := .of fun a b ↦ ⟨y j a b, h_int j a b⟩
  have hu (j) : matrixAt (O.placeAt j) (rightMul z A) =
      (u j).map (LocInt (O.placeAt j)).subtype := by
    rw [matrixAt_mul, hA j]
    rfl
  have h_res_top (j) : ((u j).map (residue _)).submatrix O.incl id = 1 := by
    have h_one : (u j).submatrix O.incl id = 1 :=
      Matrix.map_injective (LocInt (O.placeAt j)).subtype_injective ((h_top j).trans (by simp))
    simp [submatrix_map, h_one]
  -- At a chosen place the lower block is `≡ 0`, so the reduction is `(1, 0)ᵀ`.
  have h_low (i) (a : n) (ha : a ∉ Set.range O.incl) (b : r) :
      (u (.inl i)).map (residue _) a b = 0 := by
    rw [Matrix.map_apply, ← residueOrZero_coe, residueOrZero_eq_zero]
    exact ((hz (.inl i)).valuation_lt_one rfl a ha b).ne
  have h_chosen (i) : (u (.inl i)).map (residue _) = inclMatrix (ResField _) O.incl := by
    rw [(eq_inclMatrix_mul_iff O.incl).2 (h_low i), h_res_top]
    exact Matrix.mul_one _
  rw [translatedBlockFn, residueDatum_of_eq_map _ u hu, residueBlockDatum, ite_eq_left h_chosen]
  exact prod_eq_one fun i _ ↦ by rw [h_res_top, det_one, map_one]

end DescentPair

end New

end
