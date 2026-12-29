module

public import Lib.General.LinearAlgebra.BlockEmbeddings
public import Lib.LocalGL.Green.TauFunctions
public import Lib.Weil.MixedModel.SchwartzBruhat

/-!
# Block matrices, hyperplane sums, block ratios and small cosets

Helper lemmas for `New.OneLift.FalseLifts.BottomOfTower`:
* Block-matrix shears `rowShear` along an embedding `ι : r ↪ n`.
* Hyperplane groups `hyperplaneGroup` and sums `hyperplaneSum` over finite fields.
* Local integral block ratios (`HasIntegralBlockRatio`) and annihilating rows
  (`IsAnnihilatingRow`), showing that any matrix without an integral block ratio admits an
  annihilating row (`exists_isAnnihilatingRow_of_not_hasIntegralBlockRatio`).
* Averaging a vector with finitely many group translates
  (`exists_fixed_forall_linearMap_eq_of_finite`).
* Small adelic classes modulo `i!` (`factorialIdele`, `factorialBox`) and locally constant
  coset indicators for Schwartz–Bruhat functions (`IsSchwartzBruhat.mem_of_eventually_coset`).
-/

@[expose] public section

noncomputable section

namespace New

open Matrix Finset IsLocalRing Valued Filter

section Blocks

variable {R R' r n : Type} [CommRing R] [CommRing R'] [DecidableEq n] (ι : r ↪ n)
  [Fintype r] [Fintype n]

/-- The matrix `h_v = (1 + v λ, v λ'; 0, 1)` of a column `v` and a row `l = (λ, λ')`, where `λ` has
the entries of `l` indexed by `ι` and `λ'` has the other entries. -/
def rowShear (v : r → R) (l : n → R) : Matrix n n R := 1 + vecMulVec (inclMatrix R ι *ᵥ v) l

/-- When `l ᵥ* x = 0`, left-multiplying `x` by `rowShear ι v l` leaves `x`
unchanged. -/
lemma rowShear_mul_eq_self_of_vecMul_eq_zero {v : r → R} {l : n → R} {x : Matrix n r R}
    (hlx : l ᵥ* x = 0) :
    rowShear ι v l * x = x := by
  ext a b
  simp [rowShear, Matrix.add_mul, vecMulVec_mul, hlx]

/-- The matrix `rowShear ι v l` is block upper triangular with first block `1 + v λ`, where
`λ = l ∘ ι`. -/
lemma rowShear_mul_inclMatrix [DecidableEq r] (v : r → R) (l : n → R) :
    rowShear ι v l * inclMatrix R ι = inclMatrix R ι * (1 + vecMulVec v (l ∘ ι)) := by
  simp [rowShear, Matrix.add_mul, Matrix.mul_add, vecMulVec_mul, mul_vecMulVec, vecMul_inclMatrix]

/-- The matrix `rowShear ι v l` is `1 + (v, 0)ᵀ l`, the identity plus the product of the column `v`,
extended by zero along `ι`, with the row `l`. If `l` vanishes outside the range of `ι`, it is block
lower triangular with first block `1 + v λ`, where `λ = l ∘ ι` and `inclMatrix R ι = (1, 0)ᵀ`. -/
lemma transpose_rowShear_mul_inclMatrix [DecidableEq r] (v : r → R) {l : n → R}
    (hl : ∀ a : n, a ∉ Set.range ι → l a = 0) :
    (rowShear ι v l)ᵀ * inclMatrix R ι = inclMatrix R ι * (1 + vecMulVec v (l ∘ ι))ᵀ := by
  have h_row : inclMatrix R ι *ᵥ (l ∘ ι) = l := by
    have h_ext : replicateCol Unit l = inclMatrix R ι * replicateCol Unit (l ∘ ι) :=
      (eq_inclMatrix_mul_iff ι).2 fun i hi _ ↦ hl i hi
    exact congrArg (fun M ↦ M.col ()) h_ext.symm
  have h_col : (inclMatrix R ι *ᵥ v) ∘ ι = v := funext (inclMatrix_mulVec_apply_embedding ι v)
  simpa [rowShear, h_row, h_col] using
    rowShear_mul_inclMatrix ι (l ∘ ι) (inclMatrix R ι *ᵥ v)

/-- The determinant of `rowShear ι v l` is that of its first block `1 + v λ`, where `λ = l ∘ ι`. -/
lemma det_rowShear [DecidableEq r] (v : r → R) (l : n → R) :
    (rowShear ι v l).det = (1 + vecMulVec v (l ∘ ι)).det := by
  simp [rowShear, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, dotProduct_mulVec,
    vecMul_inclMatrix]

omit [Fintype n] in
/-- Applying a ring homomorphism `f` entrywise to `rowShear ι v l` gives
`rowShear ι (f ∘ v) (f ∘ l)`. -/
lemma map_rowShear (f : R →+* R') (v : r → R) (l : n → R) :
    (rowShear ι v l).map f = rowShear ι (f ∘ v) (f ∘ l) := by
  ext a b
  simp [rowShear, RingHom.map_mulVec, map_inclMatrix,
      vecMulVec_apply, Matrix.one_apply, apply_ite f]

end Blocks

section Hyperplane

variable {k r : Type} [Field k] [Fintype r] [DecidableEq r]

/-- An element `s : GL r k` lies in `hyperplaneGroup l` if and only if
`(s : Matrix r r k)` has the form `1 + vecMulVec v l` for some `v`. -/
lemma mem_hyperplaneGroup {l : r → k} {s : GL r k} :
    s ∈ hyperplaneGroup l ↔ ∃ v : r → k, (s : Matrix r r k) = 1 + vecMulVec v l := .rfl

/-- Over a finite field the group of the invertible `1 + v λ` is finite. -/
instance [Finite k] (l : r → k) : Fintype (hyperplaneGroup l) := .ofFinite _

/-- If the row `λ = l` is not zero and `χ ≠ 1`, the sum of `χ(det s)⁻¹` over the invertible matrices
`s = 1 + v λ` is zero. -/
lemma sum_inv_det_hyperplaneGroup_eq_zero [Finite k] {χ : MulChar k ℂ} (hχ : χ ≠ 1) {l : r → k}
    (hl : l ≠ 0) : ∑ s : hyperplaneGroup l, χ⁻¹ ((s : GL r k) : Matrix r r k).det = 0 := by
  -- The determinant `1 + λ v` is a homomorphism onto `kˣ`, so `χ⁻¹ ∘ det` is not trivial.
  let f : hyperplaneGroup l →* ℂ := χ⁻¹.toMonoidHom.comp
    (detMonoidHom.comp ((Units.coeHom (Matrix r r k)).comp (hyperplaneGroup l).subtype))
  have f_apply (s : hyperplaneGroup l) : f s = χ⁻¹ ((s : GL r k) : Matrix r r k).det := rfl
  refine sum_hom_units_eq_zero f fun hf : f = 1 ↦ ?_
  obtain ⟨τ, hτ⟩ : ∃ τ : kˣ, χ⁻¹ τ ≠ 1 := MulChar.ne_one_iff.1 (inv_ne_one.2 hχ)
  obtain ⟨b, hb⟩ : ∃ b : r, l b ≠ 0 := Function.ne_iff.1 hl
  let v : r → k := Pi.single b ((τ.val - 1) / l b)
  have h_det : (1 + vecMulVec v l).det = τ := by
    simp [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, v, mul_div_cancel₀ _ hb]
  let s : hyperplaneGroup l := ⟨.mk'' (1 + vecMulVec v l) (by simp [h_det]), v, rfl⟩
  have hs : f s = χ⁻¹ τ := by rw [f_apply, GeneralLinearGroup.val_mk'', h_det]
  exact hτ (by simp [← hs, hf])

open scoped Classical in
/-- The hyperplane sum `hyperplaneSum χ l` has the coefficient `χ(det s)⁻¹` at the invertible
matrices `s = 1 + v λ` for the row `λ = l`, and `0` elsewhere. -/
lemma coeff_hyperplaneSum_eq_ite [Finite k] (χ : MulChar k ℂ) (l : r → k) (s : GL r k) :
    (hyperplaneSum χ l).coeff s =
      if s ∈ hyperplaneGroup l then χ⁻¹ (s : Matrix r r k).det else 0 := by
  simp [hyperplaneSum, mem_hyperplaneGroup]

/-- The hyperplane sum `∑ χ(det s)⁻¹ s` over the invertible `s = 1 + v λ` is `1` for the zero row
`λ = 0`. -/
lemma hyperplaneSum_zero [Finite k] (χ : MulChar k ℂ) : hyperplaneSum χ (0 : r → k) = 1 := by
  ext s
  obtain rfl | hs := eq_or_ne s 1
  · simp [hyperplaneSum]
  · simp [hyperplaneSum, hs, MonoidAlgebra.one_def]

/-- In a representation `σ`, the hyperplane sum of a row `λ = l` acts as `∑ χ(det s)⁻¹ σ(s)` over
the invertible matrices `s = 1 + v λ`. -/
lemma asAlgebraHom_hyperplaneSum [Finite k] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL r k) V) (χ : MulChar k ℂ) (l : r → k) (y : V) :
    σ.asAlgebraHom (hyperplaneSum χ l) y =
      ∑ s : hyperplaneGroup l, χ⁻¹ ((s : GL r k) : Matrix r r k).det • σ (s : GL r k) y := by
  classical
  let : Fintype (GL r k) := .ofFinite _
  calc _ = ∑ s : GL r k, (hyperplaneSum χ l).coeff s • σ s y := by
        simp [Representation.asAlgebraHom_eq_sum]
    _ = ∑ s : GL r k with s ∈ hyperplaneGroup l, χ⁻¹ (s : Matrix r r k).det • σ s y := by
      simp [coeff_hyperplaneSum_eq_ite, sum_filter]
    _ = _ := sum_subtype _ (fun s ↦ mem_filter_univ s) _

end Hyperplane

section Covered

variable {E r n : Type} [Field E] [NumberField E] [Fintype r] [DecidableEq r] [Fintype n]
  [DecidableEq n] {w : FinPlace E} {ι : r ↪ n} {chosen : Prop} {x : Matrix n r (LocField w)}

/-- Let `x'` be the square block of the rows `ι` of `x`, and `x''` the block of the other rows. The
matrix `x` has an integral block ratio if `x'` is invertible and `x'' x'⁻¹` is integral, and also
`≡ 0` modulo `w` if the proposition `chosen` holds. In the applications `chosen` says that `w` is a
chosen place. Here `v` is the valuation at `w`. -/
structure HasIntegralBlockRatio (ι : r ↪ n) (chosen : Prop) (x : Matrix n r (LocField w)) :
  Prop where
  /-- The block `x'` is invertible. -/
  isUnit_det : IsUnit (x.submatrix ι id).det
  /-- The matrix `x'' x'⁻¹` is integral. -/
  valuation_le_one : ∀ a : n, a ∉ Set.range ι → ∀ b : r, v ((x * (x.submatrix ι id)⁻¹) a b) ≤ 1
  /-- At a chosen place `x'' x'⁻¹` is `≡ 0` modulo `w`. -/
  valuation_lt_one : chosen → ∀ a : n, a ∉ Set.range ι → ∀ b : r,
    v ((x * (x.submatrix ι id)⁻¹) a b) < 1

/-- An integral row `l = (λ, λ')` with `λ x' + λ' x'' = 0`, with `λ ≢ 0` modulo `w`, and with
`λ' ≡ 0` modulo `w` unless `chosen` holds. Here `λ` and `x'` are the entries of `l` and the rows of
`x` indexed by `ι`, and `λ'` and `x''` are the others. -/
structure IsAnnihilatingRow (ι : r ↪ n) (chosen : Prop) (x : Matrix n r (LocField w))
    (l : n → LocInt w) : Prop where
  /-- The row annihilates `x`. -/
  vecMul_eq_zero : (fun a : n ↦ (l a).val) ᵥ* x = 0
  /-- The part `λ` of the row is not zero modulo `w`. -/
  residue_ne_zero : (fun b : r ↦ residue (LocInt w) (l (ι b))) ≠ 0
  /-- At a place that is not chosen the part `λ'` of the row is zero modulo `w`. -/
  residue_eq_zero : ¬chosen → ∀ a : n, a ∉ Set.range ι → residue (LocInt w) (l a) = 0

omit [Fintype r] [DecidableEq r] [DecidableEq n] in
/-- Let a row `μ` annihilate `x` and have a nonzero entry of largest modulus at an index `ι b`,
strictly larger than the entries outside `ι` unless `chosen` holds; the modulus is the valuation
`v` at `w`. Dividing `μ` by this entry gives an annihilating row: an integral row `l` with
`l x = 0`, nonzero modulo `w` on `ι`, and zero modulo `w` outside `ι` unless `chosen` holds. -/
lemma exists_isAnnihilatingRow_of_max {μ : n → LocField w} (hμ : μ ᵥ* x = 0) {b : r}
    (h_ne : μ (ι b) ≠ 0) (h_max : ∀ a : n, v (μ a) ≤ v (μ (ι b)))
    (h_lt : ¬chosen → ∀ a : n, a ∉ Set.range ι → v (μ a) < v (μ (ι b))) :
    ∃ l : n → LocInt w, IsAnnihilatingRow ι chosen x l := by
  have h_pos : 0 < v (μ (ι b)) := (Valuation.pos_iff _).2 h_ne
  let l (a : n) : LocInt w := ⟨μ a / μ (ι b), by simp [mem_LocInt, div_le_one₀ h_pos, h_max]⟩
  refine ⟨l, ?_, fun h_zero ↦ ?_, fun h_not a ha ↦ ?_⟩
  · have h_row : (fun a : n ↦ (l a).val) = (μ (ι b))⁻¹ • μ := funext fun a ↦ div_eq_inv_mul _ _
    rw [h_row, smul_vecMul, hμ, smul_zero]
  · have h_one : l (ι b) = 1 := Subtype.ext (div_self h_ne)
    simpa [h_one] using congrFun h_zero b
  · have h_small : v (l a).val < 1 := by simpa [l, div_lt_one₀ h_pos] using h_lt h_not a ha
    rw [← residueOrZero_coe, residueOrZero_eq_zero.2 h_small.ne]

omit [DecidableEq n] in
/-- If the block `x'` of the rows `ι` of `x` is singular, then `x` has an annihilating row: an
integral row `l` with `l x = 0`, nonzero modulo `w` on `ι`, and zero modulo `w` outside `ι` unless
`chosen` holds. -/
lemma exists_isAnnihilatingRow_of_det_eq_zero (h_det : (x.submatrix ι id).det = 0) :
    ∃ l : n → LocInt w, IsAnnihilatingRow ι chosen x l := by
  let : DecidableEq n := Classical.decEq n
  -- Take the row `(λ, 0)` with `λ ≠ 0` and `λ x' = 0`, and an entry of `λ` of largest modulus.
  obtain ⟨lam, h_ne, h_ann⟩ : ∃ lam : r → LocField w, lam ≠ 0 ∧ lam ᵥ* x.submatrix ι id = 0 :=
    exists_vecMul_eq_zero_iff.2 h_det
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : r, lam b₀ ≠ 0 := Function.ne_iff.1 h_ne
  have : Nonempty r := ⟨b₀⟩
  obtain ⟨b, h_max⟩ : ∃ b : r, ∀ c : r, v (lam c) ≤ v (lam b) := Finite.exists_max _
  have h_pos : 0 < v (lam b) := ((Valuation.pos_iff _).2 hb₀).trans_le (h_max b₀)
  let μ : n → LocField w := inclMatrix (LocField w) ι *ᵥ lam
  have μ_apply (c : r) : μ (ι c) = lam c := inclMatrix_mulVec_apply_embedding ι lam c
  have μ_lt (a : n) (ha : a ∉ Set.range ι) : v (μ a) < v (μ (ι b)) := by
    simpa [μ_apply, μ, inclMatrix_mulVec_apply_of_notMem_range ι lam ha] using h_pos
  refine exists_isAnnihilatingRow_of_max (by rw [inclMatrix_mulVec_vecMul, h_ann]) ?_
    (fun a ↦ ?_) fun _ ↦ μ_lt
  · simpa only [μ_apply] using (Valuation.pos_iff _).1 h_pos
  · grind

omit [DecidableEq n] in
/-- Let the block `x'` of the rows `ι` of `x` be invertible, and let `x x'⁻¹` have, in a row `a`
outside `ι`, an entry of valuation `v ≥ 1` at `w`, and `v > 1` unless `chosen` holds. Then `x` has
an annihilating row: an integral row `l` with `l x = 0`, nonzero modulo `w` on `ι`, and zero modulo
`w` outside `ι` unless `chosen` holds. -/
lemma exists_isAnnihilatingRow_of_one_le (h_unit : IsUnit (x.submatrix ι id).det) {a : n}
    (ha : a ∉ Set.range ι) {b₀ : r} (h_ge : 1 ≤ v ((x * (x.submatrix ι id)⁻¹) a b₀))
    (h_gt : ¬chosen → 1 < v ((x * (x.submatrix ι id)⁻¹) a b₀)) :
    ∃ l : n → LocInt w, IsAnnihilatingRow ι chosen x l := by
  let : DecidableEq n := Classical.decEq n
  -- The row `a` of the matrix `(x'' x'⁻¹, -1)` annihilates `x`, and it has an entry of largest
  -- modulus in the first block.
  let y : Matrix n r (LocField w) := x * (x.submatrix ι id)⁻¹
  have : Nonempty r := ⟨b₀⟩
  obtain ⟨b, h_max⟩ : ∃ b : r, ∀ c : r, v (y a c) ≤ v (y a b) := Finite.exists_max _
  replace h_ge : 1 ≤ v (y a b) := h_ge.trans (h_max b₀)
  replace h_gt (h_not : ¬chosen) : 1 < v (y a b) := (h_gt h_not).trans_le (h_max b₀)
  let μ : n → LocField w := inclMatrix (LocField w) ι *ᵥ y a - Pi.single a 1
  have hμ : μ ᵥ* x = 0 := by
    have h_mul : y * x.submatrix ι id = x := nonsing_inv_mul_cancel_right _ x h_unit
    rw [sub_vecMul, inclMatrix_mulVec_vecMul, single_one_vecMul, sub_eq_zero]
    exact congrFun h_mul a
  have μ_apply (c : r) : μ (ι c) = y a c := by
    have h_ne : ι c ≠ a := fun h ↦ ha ⟨c, h⟩
    simp [μ, inclMatrix_mulVec_apply_embedding, h_ne]
  have μ_le (c : n) (hc : c ∉ Set.range ι) : v (μ c) ≤ 1 := by
    obtain rfl | h := eq_or_ne c a <;> simp [μ, inclMatrix_mulVec_apply_of_notMem_range ι _ hc, *]
  refine exists_isAnnihilatingRow_of_max (b := b) hμ ?_ (fun c ↦ ?_) fun h_not c hc ↦ ?_
  · simpa only [μ_apply] using (Valuation.pos_iff _).1 (zero_lt_one.trans_le h_ge)
  · grind
  · simpa only [μ_apply] using (μ_le c hc).trans_lt (h_gt h_not)

omit [DecidableEq n] in
/-- **Points without an integral block ratio.** If `x` has no integral block ratio, there is an
integral row `(λ, λ')` with `λ x' + λ' x'' = 0`, `λ ≢ 0` modulo `w`, and `λ' ≡ 0` modulo `w` unless
`chosen` holds. -/
lemma exists_isAnnihilatingRow_of_not_hasIntegralBlockRatio
    (hx : ¬HasIntegralBlockRatio ι chosen x) :
    ∃ l : n → LocInt w, IsAnnihilatingRow ι chosen x l := by
  by_cases h_det : (x.submatrix ι id).det = 0
  · exact exists_isAnnihilatingRow_of_det_eq_zero h_det
  let y : Matrix n r (LocField w) := x * (x.submatrix ι id)⁻¹
  by_cases! h_int : ∀ a : n, a ∉ Set.range ι → ∀ b : r, v (y a b) ≤ 1
  · -- The matrix `x'' x'⁻¹` is integral, so `w` is chosen and some entry has modulus `≥ 1`.
    obtain ⟨h_chosen, a, ha, b, h_ge⟩ :
        chosen ∧ ∃ a : n, a ∉ Set.range ι ∧ ∃ b : r, 1 ≤ v (y a b) := by
      by_contra! h_small
      exact hx ⟨Ne.isUnit h_det, h_int, h_small⟩
    exact exists_isAnnihilatingRow_of_one_le (Ne.isUnit h_det) ha h_ge (absurd h_chosen)
  · obtain ⟨a, ha, b, h_gt⟩ := h_int
    exact exists_isAnnihilatingRow_of_one_le (Ne.isUnit h_det) ha h_gt.le fun _ ↦ h_gt

end Covered

/-- Let a vector `f` in a module over a field `k` of characteristic zero have finitely many
translates under a group `J`. There is a vector `f₁`, the mean of these translates, that is
invariant under `J` and such that `L f₁ = c` for every `k`-linear form `L` with the constant value
`c` on the translates. -/
lemma exists_fixed_forall_linearMap_eq_of_finite {k J V : Type*} [Field k] [CharZero k] [Group J]
    [AddCommMonoid V] [Module k V] (ρ : Representation k J V) {f : V}
    (h_fin : (Set.range fun h : J ↦ ρ h f).Finite) :
    ∃ f₁ : V, (∀ h : J, ρ h f₁ = f₁) ∧
      ∀ (L : V →ₗ[k] k) (c : k), (∀ h : J, L (ρ h f) = c) → L f₁ = c := by
  let T : Finset V := h_fin.toFinset
  have mem_T {u : V} : u ∈ T ↔ ∃ h : J, ρ h f = u := h_fin.mem_toFinset
  have h_card : (#T : k) ≠ 0 := mod_cast card_ne_zero.2 ⟨ρ 1 f, mem_T.2 ⟨1, rfl⟩⟩
  have h_maps (g : J) : ∀ u ∈ T, ρ g u ∈ T := by
    simpa [mem_T] using fun j : J ↦ ⟨g * j, by simp⟩
  refine ⟨(#T : k)⁻¹ • ∑ u ∈ T, u, fun h ↦ ?_, fun L c hL ↦ ?_⟩
  · -- `ρ h` permutes the translates, with inverse `ρ h⁻¹`.
    have h_perm : ∑ u ∈ T, ρ h u = ∑ u ∈ T, u :=
      sum_nbij' (ρ h) (ρ h⁻¹) (h_maps h) (h_maps h⁻¹) (by simp) (by simp) (by simp)
    rw [map_smul, map_sum, h_perm]
  · have h_term : ∀ u ∈ T, L u = c := by simpa [mem_T] using hL
    simp [map_sum, sum_eq_card_nsmul h_term, h_card]

section SmallCosets

variable {E m : Type} [Field E] [CMType E] {S : Set (FinPlace E)}

variable (E) in
/-- The finite idele `i!`. The quotient of each of these ideles by the one before is integral, and
they tend to `0` at every finite place, like the powers of a uniformiser at one place. -/
def factorialIdele (i : ℕ) : (𝔸f E)ˣ := (isUnit_natCast_finAdele (E := E) i.factorial_ne_zero).unit

variable (m S) in
/-- The finite adelic vectors `x` that are `≡ 0` modulo `i!` at the places of `S`, that is, such
that `(i!)⁻¹ x` lies in `integralBox m S`, the vectors integral at these places. -/
def factorialBox (i : ℕ) : AddSubgroup (m → 𝔸f E) :=
  scaledIntegralBox m S (factorialIdele E i)

/-- A vector `x` is `≡ 0` modulo `i!` at `S` if and only if `(i!)⁻¹ x` lies in `integralBox m S`,
the group of the vectors that are integral at every place of `S`. -/
lemma mem_factorialBox {i : ℕ} {x : m → 𝔸f E} :
    x ∈ factorialBox m S i ↔ (factorialIdele E i)⁻¹.val • x ∈ integralBox m S := .rfl

/-- The set `factorialBox m S i` is open in `m → 𝔸f E`. -/
lemma isOpen_factorialBox [Fintype m] (i : ℕ) : IsOpen (factorialBox m S i : Set (m → 𝔸f E)) :=
  (isOpen_integralBox (S := S)).preimage (continuous_const_smul (factorialIdele E i)⁻¹.val)

open scoped Classical in
/-- The function `cosetIndicator S (i!) x` is the indicator of the class of `x` modulo `i!` at the
places of `S`. -/
lemma cosetIndicator_factorialIdele (i : ℕ) (x : m → 𝔸f E) :
    cosetIndicator S (factorialIdele E i) x =
      fun y : m → 𝔸f E ↦ if y - x ∈ factorialBox m S i then 1 else 0 :=
  funext fun _ ↦ if_congr mem_factorialBox.symm rfl rfl

/-- The indicator of the class of `q` modulo `i!` at the places of `S` depends on `q` in a locally
constant way. -/
lemma isLocallyConstant_cosetIndicator_factorialIdele [Fintype m] (i : ℕ) :
    IsLocallyConstant fun q : m → 𝔸f E ↦ cosetIndicator S (factorialIdele E i) q := by
  classical
  have := QuotientAddGroup.discreteTopology (isOpen_factorialBox (m := m) (S := S) i)
  let f (q : (m → 𝔸f E) ⧸ factorialBox m S i) (y : m → 𝔸f E) : ℂ :=
    if (y : (m → 𝔸f E) ⧸ factorialBox m S i) = q then 1 else 0
  simpa only [Function.comp_def, f, QuotientAddGroup.eq_iff_sub_mem, cosetIndicator_factorialIdele]
    using (IsLocallyConstant.of_discrete f).comp_continuous QuotientAddGroup.continuous_mk

end SmallCosets

namespace IsSchwartzBruhat

variable {E m : Type} [Field E] [CMType E]

/-- Let `Ψ` be a Schwartz–Bruhat function of the components at `S`. For large `i` it is constant on
the class `x + factorialBox m S i` of `x` modulo `i!` at the places of `S`. -/
lemma eventually_const {S : Set (FinPlace E)}
    (Ψ : (m → 𝔸f E) → ℂ) [hΨ : IsSchwartzBruhat S Ψ] (x : m → 𝔸f E) :
    ∀ᶠ i : ℕ in atTop, ∀ y : m → 𝔸f E, y - x ∈ factorialBox m S i → Ψ y = Ψ x :=
  eventually_eq_on_factorial_coset (S := S) (Ψ := Ψ) x

variable [Fintype m] {S : Set (FinPlace E)}
  (Ψ : (m → 𝔸f E) → ℂ) [hΨ : IsSchwartzBruhat S Ψ]

/-- Let `P` be a subspace of functions. If for each point `x` in the support of `Ψ` the indicator
of the class of `x` modulo `i!` at the places of `S` lies in `P` for large `i`, then `P`
contains `Ψ`. -/
lemma mem_of_eventually_coset (P : Submodule ℂ ((m → 𝔸f E) → ℂ))
    (h_small : ∀ x : m → 𝔸f E, Ψ x ≠ 0 → ∀ᶠ i : ℕ in atTop,
      cosetIndicator S (factorialIdele E i) x ∈ P) :
    Ψ ∈ P :=
  mem_of_factorial_cosets_on_support P hΨ.compact_support (eventually_const Ψ) fun x hx ↦
    (h_small x hx).frequently

end IsSchwartzBruhat

end New

end
