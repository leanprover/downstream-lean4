module

public import New.Spanning.Unfolding.Climbing

/-!
# Common vectors of two frames modulo a place above `M`

For an element of the stabilizer of the lattice whose reduction agrees (`New.Filling.Agrees`), the
coefficients at one index of a common vector of the two flags modulo a place `w` above `M` are also
the coefficients at the next index of some common vector, and so up to the last index. Here `M` is
the product of the two level primes, and a place above `M` is a pair of a chosen place and a Boolean
that is true for its conjugate.

Take an integral adelic element `k` whose reduction modulo `M` agrees, and two integral vectors
orthogonal, in the standard form, to all vectors of `f` and `k f` but the last of each (`f` is the
frame). If the determinant `δ` of their products with these two last vectors is a finite idele, the
norm of the product of the primes over `M` where the span of `f` meets that of `k f` is at most the
index of `δ Ô` in `Ô` (`New.Filling.meetNorm_le_genIndex_det`).

This module publicly imports `New.Spanning.Unfolding.Climbing`, which defines `New.Filling.MeetsAt`
and `New.Filling.meetNorm`.

## Main definitions and results

* `New.Filling.actionAt_reduction`: the action of a reduced stabilizer element at a place above `M`.
* `New.Filling.exists_pairOccursInColumnsAt_top_of_meetsAt`: when the characters agree, modulo a
  place above `M` where the flags meet, some pair not both zero occurs at the top index.
* `New.Filling.meetNorm_le_genIndex_det`, `New.Filling.le_genIndex_det_of_le_meetNorm`: lower bound
  for the determinant index in terms of `New.Filling.meetNorm`.

## Relation to the literature

See `New.Spanning.Unfolding.Climbing` for the over-`E` climbing lemmas and related work.
-/

@[expose] public section

noncomputable section

namespace New.Filling

open Matrix Fin Nat Function intGL Units IsAdelic

section
variable {E : Type} {𝔰 : Shape} [Field E] [CMType E] {S : Filling E 𝔰}

/-- For `w`, a chosen place of norm `S.levelPrime i` together with a Boolean that says whether to
conjugate first, `S.actionAt (S.reduction k) w` is the integral matrix of `k` reduced entrywise by
`S.reduceAboveM w`. -/
lemma actionAt_reduction (k : S.latticeStabilizer) (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    S.actionAt (S.reduction k) w =
      (intGL.map (S.reduceAboveM w) ⟨k.val.val, k.property⟩).val := by
  rw [actionAt, ← intGL_map_reduceAboveM]

/-- The action modulo a place `w` above `M` is multiplicative. -/
lemma actionAt_mul (s t : S.ResidueGL) (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    S.actionAt (s * t) w = S.actionAt s w * S.actionAt t w := by
  simp [actionAt]

/-- Two elements `s`, `t` of `S.ResidueGL` are equal if `S.actionAt s (q, b) = S.actionAt t (q, b)`
for every chosen place `q`. Here `b` is fixed: either `b = false` (modulo the chosen places) or
`b = true` (modulo their conjugates). -/
lemma eq_of_forall_actionAt_eq (b : Bool) {s t : S.ResidueGL}
    (h_action : ∀ q : Σ i : Fin 2, S.chosenPlaces i,
      S.actionAt s (q, b) = S.actionAt t (q, b)) : s = t :=
  funext₂ fun i v ↦ (S.idOrInvAdjoint b).injective (Units.ext (h_action ⟨i, v⟩))

/-- Conjugation exchanges the reductions at a chosen place and at its conjugate. -/
lemma reduceAboveM_star (q : Σ i : Fin 2, S.chosenPlaces i) (b : Bool) (z : Ô E) :
    S.reduceAboveM (q, b) (star z) = S.reduceAboveM (q, !b) z := by
  cases b <;> simp [reduceAboveM, starRingEnd_apply]

/-- Let `w` be a place above `M`, the product of the two level primes: a chosen place, or its
conjugate if the Boolean is true. Residues at `w` lift to integral adeles, `0` to `0`, that vanish
at all other places above `M`. -/
lemma exists_lift_reduceAboveM_eq (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) :
    ∃ lift : ResField (w.1.snd : FinPlace E) → Ô E,
      lift 0 = 0 ∧
      (∀ t : ResField (w.1.snd : FinPlace E), S.reduceAboveM w (lift t) = t) ∧
      ∀ w' ≠ w, ∀ t : ResField (w.1.snd : FinPlace E), S.reduceAboveM w' (lift t) = 0 := by
  classical
  choose l hl using exists_reduceAboveM_eq (S := S)
  exact ⟨fun t ↦ l (Pi.single w t) - l 0, by simp, by simp [hl], fun w' hw' ↦ by simp [hl, hw']⟩

end

variable {E W : Type} {𝔰 : Shape} [Field E] [CMType E] [HasEnoughRootsOfUnity E 5040]
  {S : Filling E 𝔰}

/-- Let the coordinates `x` in the frame vanish from `a` on, and let the linear form `m` kill the
frame vectors below `a`; both are integral, and so is `r`. Then some `u` in the stabilizer of the
lattice, an Eichler map, lies in the Bessel unipotent group, and the sum of its superdiagonal
entries on the frame is `r` times the value of `m` on `x` shifted up by one index. Modulo a place
`w` above `M` that divides `star x`, it is `1 + r (f x) m`, where `f x = frameImage 1 *ᵥ x` is the
vector with coordinates `x`. -/
lemma exists_eichler_mem_latticeStabilizer (a : Fin (𝔰.ϱ + 1)) (r : Ô E) (x : Fin (𝔰.ϱ + 1) → Ô E)
    (m : 𝔰.BesselIndex → Ô E) (hx : ∀ b ≥ a, x b = 0) (hm : ∀ b < a, m (𝔰.besselFrame b) = 0) :
    ∃ u : S.latticeStabilizer, u.val ∈ besselU ∧
      simpleRootSum u.val = r * (m ∘ 𝔰.besselFrame ⬝ᵥ cons 0 (init x) : Ô E) ∧
      ∀ w : (Σ i : Fin 2, S.chosenPlaces i) × Bool,
        (∀ i : Fin (𝔰.ϱ + 1), S.reduceAboveM w (star (x i)) = 0) →
        (intGL.map (S.reduceAboveM w) ⟨u, u.property⟩).val =
          1 + S.reduceAboveM w r •
            vecMulVec (frameImage 1 *ᵥ S.reduceAboveM w ∘ x) (S.reduceAboveM w ∘ m) := by
  -- Take the Eichler map over `Ô` for the vector `v` with `h(v, ·) = m` and an integral `τ` of
  -- trace `1`, and push it into the finite adeles.
  obtain ⟨v, hv⟩ := exists_star_vecMul_eq (S.latticeMiddle (Ô E)).splitGram m
  obtain ⟨-, -, τ, hτ_mem, -, -, hτ⟩ := exists_skew_unit (A := 𝔸f E)
  let : Floors.TraceOne (Ô E) := ⟨⟨τ, hτ_mem⟩, Subtype.ext hτ⟩
  obtain ⟨u, hu, hu_sum, hu_eq⟩ := exists_mem_besselU_eq_eichlerMap a x r hv hx hm
  let u' : S.GFin := U.map (Ô E).subtype (by simp) (map_splitGram_latticeMiddle _) u
  have hu'_sum : simpleRootSum u' = (simpleRootSum u : Ô E) := (map_sum (Ô E).subtype _ _).symm
  refine ⟨⟨u', _, rfl⟩, hu.map_mem_agreeWithOneOn _, by rw [hu'_sum, hu_sum, Subring.coe_mul],
    fun w hw ↦ ?_⟩
  change u.val.val.map (S.reduceAboveM w) = _
  -- The last term of `eichlerMap` carries the factor `star x`, so it vanishes modulo `w`.
  have h_x : S.reduceAboveM w ∘ star (r • frameImage 1 *ᵥ x) = 0 := by
    funext k
    simp only [Function.comp_apply, Pi.star_apply, Pi.smul_apply, frameImage_one_mulVec]
    rcases k with k | ((k | k) | k) <;> simp [Fin.init, hw]
  have h_mul : S.reduceAboveM w ∘
      (star (r • frameImage 1 *ᵥ x) ᵥ* (S.latticeMiddle (Ô E)).splitGram) = 0 := by
    funext j; rw [Function.comp_apply, RingHom.map_vecMul, h_x, zero_vecMul]
  have h_frame : S.reduceAboveM w ∘ (r • frameImage 1 *ᵥ x) =
      S.reduceAboveM w r • (frameImage 1 *ᵥ S.reduceAboveM w ∘ x) := by
    funext i
    simp [RingHom.map_mulVec, frameImage, ← submatrix_map, ← RingHom.mapMatrix_apply]
  have map_vmv (a b : 𝔰.BesselIndex → Ô E) :
      (vecMulVec a b).map (S.reduceAboveM w) =
        vecMulVec (S.reduceAboveM w ∘ a) (S.reduceAboveM w ∘ b) := by
    ext i j; exact (S.reduceAboveM w).map_mul _ _
  rw [hu_eq, eichlerMap, hv, Matrix.map_sub _ (S.reduceAboveM w).map_sub,
    Matrix.map_add _ (S.reduceAboveM w).map_add,
    Matrix.map_one _ (S.reduceAboveM w).map_zero (S.reduceAboveM w).map_one,
    map_vmv, map_vmv, h_mul, Matrix.vecMulVec_zero, sub_zero, h_frame, Matrix.smul_vecMulVec]

/-- The lifted pairing `lift ∘ (m ᵥ* frameImage g) ⬝ᵥ cons 0 (init (lift ∘ z))` in `Ô E`. -/
private abbrev liftedFramePairing {p : Σ i : Fin 2, S.chosenPlaces i}
    (lift : ResField p.2.val → Ô E) (m : 𝔰.BesselIndex → ResField p.2.val)
    (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField p.2.val))
    (z : Fin (𝔰.ϱ + 1) → ResField p.2.val) : Ô E :=
  lift ∘ (m ᵥ* frameImage g) ⬝ᵥ cons 0 (init (lift ∘ z))

/-- Given a lift `lift : ResField p.2.val → Ô E` supported at `(p, b)` with `lift 0 = 0`, a vector
`z` vanishing at `c ≥ a`, and a linear form `m ᵥ* frameImage g` vanishing at `c < a`, there is an
Eichler element `u ∈ S.latticeStabilizer` in `besselU` whose `simpleRootSum` is
`r * liftedFramePairing lift m g z`, whose action at `(p, b)` is
`1 + reduceAboveM (p, b) r • vecMulVec (frameImage 1 *ᵥ z) (m ᵥ* g)`, and whose action at `(q, b)`
for `q ≠ p` is `1`. -/
private lemma exists_eichler_of_lift {p : Σ i : Fin 2, S.chosenPlaces i} {b : Bool}
    {a : Fin (𝔰.ϱ + 1)} {lift : ResField p.2.val → Ô E}
    (lift_zero : lift 0 = 0)
    (h_lift : ∀ t : ResField p.2.val, S.reduceAboveM (p, b) (lift t) = t)
    (h_lift_ne : ∀ w' ≠ (p, b), ∀ t : ResField p.2.val, S.reduceAboveM w' (lift t) = 0)
    (r : Ô E) (m : 𝔰.BesselIndex → ResField p.2.val)
    (g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField p.2.val))
    (z : Fin (𝔰.ϱ + 1) → ResField p.2.val) (hz : ∀ c ≥ a, z c = 0)
    (hm_g : ∀ c < a, (m ᵥ* frameImage g) c = 0) :
    ∃ u : S.latticeStabilizer, u.val ∈ besselU ∧
      simpleRootSum u.val = r * liftedFramePairing lift m g z ∧
      S.actionAt (S.reduction u) (p, b) =
        1 + S.reduceAboveM (p, b) r • vecMulVec (frameImage 1 *ᵥ z) (m ᵥ* g) ∧
      ∀ q ≠ p, S.actionAt (S.reduction u) (q, b) = 1 := by
  have h_star (q : Σ i : Fin 2, S.chosenPlaces i) (t : ResField p.2.val) :
      S.reduceAboveM (q, b) (star (lift t)) = 0 := by
    rw [reduceAboveM_star, h_lift_ne (q, !b) (by simp) t]
  obtain ⟨u, hu, hu_sum, hu_red⟩ := exists_eichler_mem_latticeStabilizer a r (lift ∘ z)
    (lift ∘ (m ᵥ* g))
    (fun c hc ↦ (congrArg lift (hz c hc)).trans lift_zero)
    fun c hc ↦ (congrArg lift (hm_g c hc)).trans lift_zero
  refine ⟨u, hu, hu_sum, ?_, fun q hq ↦ ?_⟩
  · simp [actionAt_reduction, hu_red _ fun c ↦ h_star p (z c), comp_def, h_lift]
  · simp [actionAt_reduction, hu_red _ fun c ↦ h_star q (z c), comp_def,
      h_lift_ne (q, b) (by simpa using hq), ← Pi.zero_def]

omit [HasEnoughRootsOfUnity E 5040] in
/-- Two lattice stabilizers `u`, `u'` that act as `1 + c (f x) m` and `1 + c (f y) (m γ)` at
`(p, b)` and trivially at other places `(q, b)` intertwine `k` modulo `M` whenever
`f x = γ f y`, where `γ = S.actionAt (S.reduction k) (p, b)`. -/
private lemma reduction_mul_eq_mul_reduction_of_actionAt {k u u' : S.latticeStabilizer}
    {p : Σ i : Fin 2, S.chosenPlaces i} {b : Bool} {c : ResField p.2.val}
    {m : 𝔰.BesselIndex → ResField p.2.val}
    {x y : Fin (𝔰.ϱ + 1) → ResField p.2.val}
    (hxy : frameImage 1 *ᵥ x = frameImage (S.actionAt (S.reduction k) (p, b)) *ᵥ y)
    (hu_at : S.actionAt (S.reduction u) (p, b) =
      1 + c • vecMulVec (frameImage 1 *ᵥ x) (m ᵥ* 1))
    (hu'_at : S.actionAt (S.reduction u') (p, b) =
      1 + c • vecMulVec (frameImage 1 *ᵥ y) (m ᵥ* S.actionAt (S.reduction k) (p, b)))
    (hu_ne : ∀ q ≠ p, S.actionAt (S.reduction u) (q, b) = 1)
    (hu'_ne : ∀ q ≠ p, S.actionAt (S.reduction u') (q, b) = 1) :
    S.reduction u * S.reduction k = S.reduction k * S.reduction u' := by
  refine eq_of_forall_actionAt_eq b fun q ↦ ?_
  obtain rfl | hq := eq_or_ne q p
  · -- Both sides are `γ + c (f x) (m γ)`.
    have h_vec : S.actionAt (S.reduction k) (q, b) *ᵥ frameImage 1 *ᵥ y = frameImage 1 *ᵥ x := by
      rw [hxy, ← frameImage_mulVec]
    simp [actionAt_mul, hu_at, hu'_at, add_mul, mul_add, vecMulVec_mul, mul_vecMulVec, h_vec]
  · simp [actionAt_mul, hu_ne q hq, hu'_ne q hq]

/-- Work modulo a place `w` above `M`. Let `k` stabilize the lattice, let its reduction agree, and
write `γ` for `S.actionAt (S.reduction k) w`, the matrix of `k` modulo `w`. Suppose that
`f x = γ f y` for the frame `f`, where the coordinates `x` and `y` vanish from `a` on, and let the
linear form `m` kill `f_c` and `γ f_c` for `c < a`. Then `m` takes the same value on the two vectors
obtained by shifting the coordinates up by one index. -/
lemma vecMul_frameImage_dotProduct_cons_init_eq_of_agrees {k : S.latticeStabilizer}
    (hk : S.Agrees (S.reduction k))
    (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) {a : Fin (𝔰.ϱ + 1)}
    {m : 𝔰.BesselIndex → ResField (w.1.snd : FinPlace E)}
    {x y : Fin (𝔰.ϱ + 1) → ResField (w.1.snd : FinPlace E)}
    (hxy : frameImage 1 *ᵥ x = frameImage (S.actionAt (S.reduction k) w) *ᵥ y)
    (hx : ∀ c ≥ a, x c = 0) (hy : ∀ c ≥ a, y c = 0)
    (hm_frame : ∀ c < a, (m ᵥ* frameImage 1) c = 0)
    (hm_image : ∀ c < a, (m ᵥ* frameImage (S.actionAt (S.reduction k) w)) c = 0) :
    m ᵥ* frameImage 1 ⬝ᵥ cons 0 (init x) =
      m ᵥ* frameImage (S.actionAt (S.reduction k) w) ⬝ᵥ cons 0 (init y) := by
  -- Lift the data to `Ô` and compare the unipotent character on two Eichler maps `u`, `u'` with
  -- `u k ≡ k u'` modulo `M`.
  obtain ⟨p, b⟩ := w
  obtain ⟨lift, lift_zero, h_lift, h_lift_ne⟩ : ∃ lift : ResField p.2.val → Ô E, lift 0 = 0 ∧
      (∀ t : ResField p.2.val, S.reduceAboveM (p, b) (lift t) = t) ∧
      ∀ w' ≠ (p, b), ∀ t : ResField p.2.val, S.reduceAboveM w' (lift t) = 0 :=
    exists_lift_reduceAboveM_eq (p, b)
  set γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (ResField p.2.val) :=
    S.actionAt (S.reduction k) (p, b)
  -- `liftPairing 1 x` and `liftPairing γ y` lift the two sides to `Ô`; it suffices that `M` divides
  -- their difference.
  let liftPairing := liftedFramePairing lift m
  suffices h_dvd : S.ideleM⁻¹ • (liftPairing 1 x - liftPairing γ y).val ∈ Ô E by
    simpa [liftPairing, liftedFramePairing, dotProduct, sum_univ_succ, init, h_lift,
      sub_eq_zero] using (S.inv_ideleM_smul_mem_iff _).1 h_dvd (p, b)
  -- `Ô` is self-dual for `S.selfDualChar`, so we test against every `r ∈ Ô`.
  refine (S.forall_selfDualChar_mul_eq_one_iff _).1 fun r ↦ ?_
  -- The Eichler maps along `r` times the lifts of `x` and `y` for the forms `m` and `m γ`.
  obtain ⟨u, hu, hu_sum, hu_at, hu_ne⟩ :=
    exists_eichler_of_lift lift_zero h_lift h_lift_ne r m 1 x hx hm_frame
  obtain ⟨u', hu', hu'_sum, hu'_at, hu'_ne⟩ :=
    exists_eichler_of_lift lift_zero h_lift h_lift_ne r m γ y hy hm_image
  have h_red : S.reduction u * S.reduction k = S.reduction k * S.reduction u' :=
    reduction_mul_eq_mul_reduction_of_actionAt hxy hu_at hu'_at hu_ne hu'_ne
  have h_char : S.selfDualChar (S.ideleM⁻¹.val * (r * liftPairing 1 x)) =
      S.selfDualChar (S.ideleM⁻¹.val * (r * liftPairing γ y)) := by
    simpa only [unipotentChar, hu_sum, hu'_sum] using hk u u' hu hu' h_red
  simpa [smul_def, mul_sub, mul_left_comm r.val, AddChar.map_sub_eq_div,
    (S.selfDualChar.val_isUnit _).div_eq_one_iff_eq] using h_char

/-- One step up modulo a place above `M = p₀ p₁`, the product of the two level primes. Here `w` is a
chosen place, of norm `p₀` or `p₁`, with a Boolean that picks this place or its conjugate. Let `k`
stabilize the lattice, and let its reduction `S.reduction k` agree: integral unipotent `u`, `u'`
with `u k ≡ k u'` modulo `M` have the same unipotent character. Let
`s = S.actionAt (S.reduction k) w` be the matrix of `k` modulo the picked place. Let `A_{≤j}` be the
span of the frame vectors `(e₁,…,e_ϱ,z)` of index at most `j`. If `μ`, `μ'` are the coefficients at
`j` of a vector of `A_{≤j} ∩ s A_{≤j}`, they are also the coefficients at `j + 1` of some vector of
`A_{≤j+1} ∩ s A_{≤j+1}`. -/
lemma pairOccursInColumnsAt_succ_of_agree {k : S.latticeStabilizer} (hk : S.Agrees (S.reduction k))
    (w : (Σ i : Fin 2, S.chosenPlaces i) × Bool) {μ μ' : ResField (w.1.snd : FinPlace E)}
    (j : Fin 𝔰.ϱ)
    (h_occurs : PairOccursInColumnsAt (frameImage 1) (frameImage (S.actionAt (S.reduction k) w))
      μ μ' j.castSucc) :
    PairOccursInColumnsAt (frameImage 1) (frameImage (S.actionAt (S.reduction k) w)) μ μ'
      j.succ := by
  simp only [PairOccursInColumnsAt, forall_and] at h_occurs
  obtain ⟨x, y, hxy, rfl, rfl, hx, hy⟩ := h_occurs
  exact pairOccursInColumnsAt_succ_of_shifted_pairings_eq hx hy
    (vecMul_frameImage_dotProduct_cons_init_eq_of_agrees hk w hxy hx hy)

/-- Let `s` be the reduction `S.reduction k` of an element `k` of the lattice stabilizer, and let
`s` agree: the unipotent character takes equal values on integral unipotent `u`, `u'` with
`u s = s u'` after reduction. Here `w` is a chosen place above `M = p₀ p₁`, the product of the two
level primes, with a Boolean that picks this place or its conjugate. Suppose the span of the frame
`f = (e₁,…,e_ϱ,z)` and that of `s f` share a nonzero vector modulo this place. Then `f x = s f y`
modulo it for some `x`, `y` whose entries `μ`, `μ'` at the last index `𝔰.top` are not both `0`. -/
lemma exists_pairOccursInColumnsAt_top_of_meetsAt {k : S.latticeStabilizer}
    (hk : S.Agrees (S.reduction k))
    {w : (Σ i : Fin 2, S.chosenPlaces i) × Bool} (h_meet : S.MeetsAt (S.reduction k) w) :
    ∃ μ μ' : ResField (w.1.snd : FinPlace E),
      (μ ≠ 0 ∨ μ' ≠ 0) ∧
      PairOccursInColumnsAt (frameImage 1) (frameImage (S.actionAt (S.reduction k) w)) μ μ'
        𝔰.top := by
  -- Start at the top index of the shared vector and go up to the last index.
  obtain ⟨x, y, hx, hxy⟩ := h_meet
  obtain ⟨j, h_top⟩ := exists_isTopIndex x y
  exact ⟨x j, y j, h_top.ne_zero_or_ne_zero hx,
    PairOccursInColumnsAt.of_le (pairOccursInColumnsAt_succ_of_agree hk w)
    ⟨x, y, hxy, rfl, rfl, h_top.1⟩ j.le_last⟩

/-- Let `s : S.ResidueGL` be a tuple of invertible matrices over the residue fields at the places
`S.chosenPlaces i` (of norm p₀ or p₁). Let `δ : Ô E` have conjugate a unit of `𝔸f E`, and let
`S.reduceAboveM w δ = 0` (reduction modulo `w`, after conjugation if the Boolean of `w` is true) at
each chosen `w` where `s` meets: modulo `w`, the span of the frame (e₁,…,e_ϱ,z) and its image under
`s` share a nonzero vector. Then `S.meetNorm s`, the norm of the product of these places, is at most
the generalised index of the conjugate of `δ`: the inverse of the factor by which it scales Haar
measure, here the order of `Ô / δ Ô`. -/
lemma meetNorm_le_genIndex_star {s : S.ResidueGL} {δ : Ô E} (h_unit : IsUnit (star (δ : 𝔸f E)))
    (h_vanish : ∀ w : (Σ i : Fin 2, S.chosenPlaces i) × Bool,
      S.MeetsAt s w → S.reduceAboveM w δ = 0) :
    (S.meetNorm s : ℝ) ≤ genIndex (star (δ : 𝔸f E)) := by
  classical
  -- The index is `|Ô / δ|`, and `Ô / δ` maps onto the product of the residue fields at the set `A`
  -- of places where `s` meets.
  have h_index : genIndex (star (δ : 𝔸f E)) = Nat.card (Ô E ⧸ Ideal.span {δ}) := by
    simpa using genIndex_eq_card isOpen_Ô isCompact_Ô δ.property (by simpa using h_unit)
  have h_finite : Finite (Ô E ⧸ Ideal.span {δ}) := finite_of_card_ne_zero
    (Nat.cast_ne_zero.1 (h_index.symm.trans_ne (genIndex_pos h_unit.unit).ne'))
  let A : Finset ((Σ i : Fin 2, S.chosenPlaces i) × Bool) := {w | S.MeetsAt s w}
  let π : Ô E →+* ∀ w : A, ResField w.val.1.snd.val := RingHom.pi fun w ↦ S.reduceAboveM w.val
  have h_onto : Surjective π := fun t ↦ by
    obtain ⟨y, hy⟩ := S.exists_reduceAboveM_eq fun w ↦ if h : w ∈ A then t ⟨w, h⟩ else 0
    exact ⟨y, funext fun w ↦ by simp [π, hy]⟩
  have h_ker : Ideal.span {δ} ≤ RingHom.ker π := by simpa [π, A, funext_iff] using h_vanish
  rw [h_index, Nat.cast_le]
  calc S.meetNorm s = ∏ w ∈ A, S.levelPrime w.1.fst := rfl
    _ = Nat.card (∀ w : A, ResField w.val.1.snd.val) := by
      simp [card_pi, card_resField_eq_levelPrime, ← A.prod_attach]
    _ ≤ Nat.card (Ô E ⧸ Ideal.span {δ}) :=
      card_le_card_of_surjective _ (Ideal.Quotient.lift_surjective_of_surjective _ h_ker h_onto)

variable (𝔰) in
/-- The two indices of the pair of frames `(f | k f)` that belong to the last vector of `f` and to
the last vector of `k f`, listed along the bijection `ρ` of `W` with a set of two elements. -/
def lastIndices (ρ : W ≃ Unit ⊕ Unit) : W → Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1) :=
  Sum.map (fun _ : Unit ↦ 𝔰.top) (fun _ : Unit ↦ 𝔰.top) ∘ ρ

/-- Let `w` be a chosen place of `E`, with a Boolean that says whether to conjugate first. Let the
reduction of `k` agree: integral unipotent `u`, `u'` with `u k ≡ k u'` have the same unipotent
character. Let `f = (e₁, …, e_ϱ, z)` be the frame, and let the spans of `f` and `k f` share a
nonzero vector modulo `w`. Let `K` be the matrix of `k` over `Ô`, and let `Q = T (f | K f)` for an
integral matrix `T` whose two rows are indexed by `W`. Suppose all columns of `Q` vanish except the
two at the last index of `f` and of `K f`, which `lastIndices 𝔰 ρ` lists. Then the determinant of
these two columns vanishes modulo `w`. -/
lemma reduceAboveM_det_eq_zero_of_meetsAt {k : S.latticeStabilizer} (hk : S.Agrees (S.reduction k))
    {w : (Σ i : Fin 2, S.chosenPlaces i) × Bool} (h_meet : S.MeetsAt (S.reduction k) w)
    [Fintype W] [DecidableEq W] (ρ : W ≃ Unit ⊕ Unit) {T : Matrix W 𝔰.BesselIndex (Ô E)}
    {K : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E)}
    (hK : K.map (Ô E).subtype = (k : S.GFin).val.val)
    {Q : Matrix W (Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)) (Ô E)}
    (hQ : Q = T * (frameImage 1).fromCols (frameImage K))
    (h_left : ∀ (a : Fin 𝔰.ϱ) (j : W), Q j (Sum.inl a.castSucc) = 0)
    (h_right : ∀ (a : Fin 𝔰.ϱ) (j : W), Q j (Sum.inr a.castSucc) = 0) :
    S.reduceAboveM w (Q.submatrix id (lastIndices 𝔰 ρ)).det = 0 := by
  by_contra
  obtain ⟨μ, μ', h_not_both, x, y, hxy, rfl, rfl, -⟩ :
      ∃ μ μ' : ResField (w.1.snd : FinPlace E), (μ ≠ 0 ∨ μ' ≠ 0) ∧
        PairOccursInColumnsAt (frameImage 1) (frameImage (S.actionAt (S.reduction k) w)) μ μ'
          𝔰.top :=
    exists_pairOccursInColumnsAt_top_of_meetsAt hk h_meet
  have h_red : S.actionAt (S.reduction k) w = K.map (S.reduceAboveM w) := by
    rw [actionAt_reduction]
    ext a b
    exact congrArg (S.reduceAboveM w) (Subtype.ext (congrFun₂ hK a b).symm)
  rw [h_red] at hxy
  -- Modulo `w`, `Q` kills `(x, -y)`, and only the two last columns of `Q` take part in the product.
  have h_ker : Q.map (S.reduceAboveM w) *ᵥ (x ⊕ᵥ -y) = 0 := by
    simp [hQ, ← mulVec_mulVec, ← submatrix_map, mulVec_neg, hxy, fromCols_map,
      -Bool.cond_eq_ite]
  have h_ker_last : (S.reduceAboveM w).mapMatrix (Q.submatrix id (lastIndices 𝔰 ρ)) *ᵥ
      ((x ⊕ᵥ -y) ∘ lastIndices 𝔰 ρ) = 0 := by
    simpa [funext_iff, mulVec_eq_sum, sum_univ_castSucc, reindex_equiv ρ.symm, lastIndices, h_left,
      h_right] using h_ker
  have h_last : x 𝔰.top = 0 ∧ y 𝔰.top = 0 := by
    simpa [lastIndices, funext_iff, reindex_equiv ρ.symm] using
      eq_zero_of_mulVec_eq_zero (by rwa [← RingHom.map_det]) h_ker_last
  exact not_and_or.2 h_not_both h_last

/-- Let `k` stabilize the lattice, and let its reduction agree: integral unipotent `u`, `u'` with
`u k ≡ k u'` modulo `M`, the product of the two level primes, have the same unipotent character. Let
`t` be an integral matrix whose two columns are indexed by `W`. Let `P = (f | k f)ᴴ t`, where
`framePair k` is the matrix `(f | k f)` of the frame `f = (e₁, …, e_ϱ, z)` and its image. Suppose
all rows of `P` vanish except the two at the last index of `f` and of `k f`, which `lastIndices 𝔰 ρ`
lists, and that their determinant is a unit of the finite adeles. Then `meetNorm`, the norm of the
product of the places above `M` modulo which the spans of `f` and `k f` share a nonzero vector, is
at most the generalised index `genIndex` of the determinant: the inverse of the factor by which it
scales Haar measure. -/
lemma meetNorm_le_genIndex_det {k : S.latticeStabilizer} (hk : S.Agrees (S.reduction k))
    [Fintype W] [DecidableEq W] {t : Matrix 𝔰.BesselIndex W (𝔸f E)} (ht : IsIntMatrix (Ô E) t)
    (h_zero : ((framePair k.val)ᴴ * t).submatrix (Sum.map castSucc castSucc) id = 0)
    (ρ : W ≃ Unit ⊕ Unit)
    (h_unit : IsUnit (((framePair k.val)ᴴ * t).submatrix (lastIndices 𝔰 ρ) id).det) :
    (S.meetNorm (S.reduction k) : ℝ) ≤
      genIndex (((framePair k.val)ᴴ * t).submatrix (lastIndices 𝔰 ρ) id).det := by
  -- The determinant is the conjugate of an integral `δ` that vanishes at each place where the
  -- frames meet. `T`, `K` and `Q` are `tᴴ`, `k` and `Pᴴ = tᴴ (f | k f)` as matrices over `Ô`.
  let T : Matrix W 𝔰.BesselIndex (Ô E) := of fun i j ↦ ⟨tᴴ i j, ht.conjTranspose i j⟩
  let K : Matrix 𝔰.BesselIndex 𝔰.BesselIndex (Ô E) :=
    (map (RingHom.id (Ô E)) ⟨k.val.val, k.property⟩).val
  let Q : Matrix W (Fin (𝔰.ϱ + 1) ⊕ Fin (𝔰.ϱ + 1)) (Ô E) :=
    T * (frameImage 1).fromCols (frameImage K)
  have hT : T.map (Ô E).subtype = tᴴ := rfl
  have hK : K.map (Ô E).subtype = k.val.val.val := rfl
  have hP : (framePair k.val)ᴴ * t = (Q.map (Ô E).subtype)ᴴ := by
    rw [← conjTranspose_conjTranspose t, ← conjTranspose_mul, Matrix.map_mul, hT, fromCols_map,
      ← submatrix_map, ← submatrix_map, hK, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [hP] at h_zero h_unit ⊢
  obtain ⟨h_left, h_right⟩ : (∀ (a : Fin 𝔰.ϱ) (j : W), Q j (Sum.inl a.castSucc) = 0) ∧
      ∀ (a : Fin 𝔰.ϱ) (j : W), Q j (Sum.inr a.castSucc) = 0 := by
    simpa [← ext_iff] using h_zero
  let δ : Ô E := (Q.submatrix id (lastIndices 𝔰 ρ)).det
  have h_det : ((Q.map (Ô E).subtype)ᴴ.submatrix (lastIndices 𝔰 ρ) id).det = star (δ : 𝔸f E) := by
    rw [← conjTranspose_submatrix, det_conjTranspose, submatrix_map, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, Subring.subtype_apply]
  rw [h_det] at h_unit ⊢
  exact meetNorm_le_genIndex_star h_unit fun w h_meet ↦
    reduceAboveM_det_eq_zero_of_meetsAt hk h_meet ρ hK rfl h_left h_right

/-- Let `k` stabilize the lattice, and let its reduction agree. Let `t` be an integral matrix with
two columns, and let `P = (f | k f)ᴴ t` for the frame `f`. Suppose all rows of `P` vanish except the
two at the last index of `f` and of `k f`, which `lastIndices 𝔰 ρ` lists, and that their determinant
is a unit of the finite adeles. Let `x` be at most `meetNorm`, the norm of the product of the places
above `M` modulo which the spans of `f` and `k f` share a nonzero vector. Then `x` is at most the
generalised index of the determinant. -/
lemma le_genIndex_det_of_le_meetNorm {k : S.latticeStabilizer} {x : ℕ}
    (hk : S.Agrees (S.reduction k))
    [Fintype W] [DecidableEq W] {t : Matrix 𝔰.BesselIndex W (𝔸f E)} (ht : IsIntMatrix (Ô E) t)
    (h_zero : ((framePair k.val)ᴴ * t).submatrix (Sum.map castSucc castSucc) id = 0)
    (ρ : W ≃ Unit ⊕ Unit)
    (h_unit : IsUnit (((framePair k.val)ᴴ * t).submatrix (lastIndices 𝔰 ρ) id).det)
    (h_le : x ≤ S.meetNorm (S.reduction k)) :
    (x : ℝ) ≤ genIndex (((framePair k.val)ᴴ * t).submatrix (lastIndices 𝔰 ρ) id).det :=
  (Nat.cast_le.2 h_le).trans (meetNorm_le_genIndex_det hk ht h_zero ρ h_unit)

end New.Filling

end
