module

public import Lib.Adelic.Reduction.FrameNormalization
public import Lib.Weil.MixedModel.IsotropicSplitting
public import Lib.DiscreteSeries.FlenstedJensen.Defs
import Lib.Adelic.Landherr
import Lib.Adelic.Unitary.RationalPoints
import Lib.Adelic.Witt.WittTheorem
import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign

/-!
# Maximal compact subgroup, splittings of isotropic frames and the Iwasawa decomposition

The file concerns the adelic unitary group `New.G E s` of a CM field `E` and its maximal compact
subgroup `New.maxCompact E s`, and the stabiliser of the span of k for a splitting of a hermitian
space along dual isotropic frames k, l. After the first section `E` carries a CM type and, for the
most part, Weil data (`New.WeilData`: roots of unity of order 5040, a purely imaginary element `j`
and further choices).

## Main definitions and results

* `New.Space.exists_splitting`: every isotropic frame `k` of a hermitian space `V` is part of a
  splitting `V = range l ⊕ V₀ ⊕ range k` (`New.Space.Splitting`, a Witt decomposition). The proof
  compares `V` with the sum of a hyperbolic space and a standard space by Landherr's theorem
  (`New.Space.landherr`) and moves the frame by Witt's theorem (`New.Space.witt`).
* `New.Space.Splitting.radicalCenter`: the centre of the radical, parametrised additively by adelic
  matrices M through M − M*; it sends rational matrices to rational points.
* `New.Space.Splitting.centerCoeff`: the Fourier coefficients of a function along this centre.
* `New.Space.Splitting.iwasawa`: the Iwasawa decomposition for the maximal compact subgroup
  `New.maxCompact`. The proof normalises an adelic frame by a block triangular change of basis
  and uses Witt's theorem to move between normalised isotropic frames.
* `New.Space.Splitting.exists_eq_radicalElement_mul_levi_mul_isAdapted`: every element is a product
  of an element of the radical, a Levi element and an element adapted to the splitting.

Notions from other files:
* `New.G E s`: the adelic unitary group of the form ε (`New.stdForm`) that is diag(s) at the
  infinite places and the identity at the finite places; `g.adeleMatrix` is the adelic matrix of
  `g`.
* `New.Space`: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸) with
  xᴴJx = ε; `W.Γ` is the group of rational points in `New.G E s`.
* `New.U A`: the unitary group of a matrix A.
* `New.parabolic`: the invertible matrices that are block upper triangular for a level function.

## Relation to the literature

Known results: Witt's extension theorem for hermitian forms and for unimodular hermitian lattices,
and the Iwasawa decomposition. Witt's theorem is imported: over fields with a nontrivial involution
for invertible hermitian forms (`New.witt`), and over the integral finite adeles only for primitive
frames of the identity form over a CM field containing the roots of unity of order 5040
(`New.witt_Ô`). Its form in the maximal compact subgroup at an infinite place is deduced here: an
isotropic subspace is the graph of an isometry between the coordinates of the two signs. Source: U.
A. First, Witt's extension theorem for quadratic spaces over semiperfect rings, J. Pure Appl.
Algebra 219 (2015), Cor. 4.9 (for fields, Dieudonné, La géométrie des groupes classiques, 1955; for
lattices, Jacobowitz, Amer. J. Math. 84 (1962)). For the Iwasawa decomposition at the finite places:
J. Tits, Reductive groups over local fields, Proc. Sympos. Pure Math. 33 (1979), part 1, 3.3.2 and
3.8.1.
-/

@[expose] public section

noncomputable section

/-!
## The maximal compact subgroup of the adelic unitary group

`New.G E s` is the adelic unitary group of the CM field `E`: one complex unitary group of the sign
matrix `New.signMatrix s` for each infinite place, times the unitary group of the identity matrix
over the finite adeles.
-/

section MaximalCompact

variable (E : Type*) {n : Type} [Field E] [NumberField E] [NumberField.IsCMField E] [Fintype n]
  [DecidableEq n] (s : n → ℤˣ)

/-- The subgroup K_∞K₀ of G: elements that are unitary matrices at each infinite place and lie
in GL_n(Ô) at the finite places. -/
noncomputable def New.maxCompact : Subgroup (G E s) :=
  Subgroup.prod (Subgroup.pi Set.univ fun _ : NumberField.InfinitePlace E ↦ maxCompactU s)
    (stdLevel E n)

variable {E s}

/-- The maximal compact subgroup `maxCompact E s` is compact in `G E s`. -/
lemma New.isCompact_maxCompact : IsCompact (maxCompact E s : Set (G E s)) := by
  -- It is a product of copies of the compact group U(diag s) ∩ U(n) with the compact group
  -- `stdLevel`.
  have h_inf : IsCompact (maxCompactU s : Set (USign s)) :=
    isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace (maxCompactU s)))
  exact (isCompact_univ_pi fun _ ↦ h_inf).prod isCompact_stdLevel

/-- The maximal compact subgroup is closed, so `locallyCompactSpace_of_isClosed` applies. -/
instance New.isClosed_maxCompact : IsClosed (maxCompact E s : Set (G E s)) :=
  isCompact_maxCompact.isClosed

/-- An element of the adelic unitary group lies in the maximal compact subgroup exactly when its
matrix has orthonormal columns at every infinite place and integral finite entries
(`New.Exchange.IsOrthoIntegral`). -/
lemma New.mem_maxCompact_iff_isOrthoIntegral_adeleMatrix {g : G E s} :
    g ∈ maxCompact E s ↔ Exchange.IsOrthoIntegral g.adeleMatrix := by
  have h_inf (w : NumberField.InfinitePlace E) : g.fst w ∈ maxCompactU s ↔
      (g.adeleMatrix.map (evalInf w)).conjTranspose * g.adeleMatrix.map (evalInf w) = 1 := by
    rw [maxCompactU, Subgroup.mem_subgroupOf, Matrix.mem_unitaryGroupOf_iff, Matrix.mul_one]
    rfl
  rw [maxCompact, Subgroup.mem_prod, Subgroup.mem_pi, mem_stdLevel]
  simp only [Set.mem_univ, forall_const, h_inf, Exchange.IsOrthoIntegral, G.adeleMatrix_snd]

end MaximalCompact

/-! ## Existence of splittings of isotropic frames -/

section SplittingExists

open Matrix ComplexOrder New Exchange Fintype

section IsotropicRank

namespace New

variable {n p : Type*} [Fintype n] [DecidableEq n] {s : n → ℤˣ} {X : Matrix n p ℂ}
  (h_iso : Xᴴ * signMatrix s * X = 0) (ε : ℤˣ)
include h_iso

/-- Each sign contributes half of the ordinary Gram matrix of an isotropic frame. -/
private lemma twice_gram_signRows :
    let Y := X.submatrix (fun i : {i // s i = ε} ↦ i.val) id
    (2 : ℂ) • Yᴴ * Y = Xᴴ * X := by
  calc
    _ = Xᴴ * X + (ε : ℂ) • (Xᴴ * signMatrix s * X) := by
      ext a b
      simp only [signMatrix, ↓ Matrix.mul_diagonal, Matrix.mul_apply, Matrix.add_apply,
        Matrix.smul_apply, conjTranspose_apply, submatrix_apply, id, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      rw [← Finset.sum_subtype (Finset.univ.filter (s · = ε)) (by simp)
        fun i ↦ 2 * star (X i a) * X i b, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        rcases Int.units_eq_one_or (s i) with h | h <;> simp [h, two_mul, add_mul]
    _ = _ := by rw [h_iso, smul_zero, add_zero]

open scoped Classical in
/-- If a complex matrix `X` is isotropic for the form diag(s), then its rank is at most the number
of coordinates `i` with `s i = ε`, for either sign `ε`. -/
lemma rank_le_card_preimage_of_isotropic [Finite p] :
    X.rank ≤ card (s ⁻¹' {ε}) := by
  exact TauCeti.rank_le_card_preimage_of_isotropic (s := s) h_iso ε

end New

end IsotropicRank

open scoped Classical in
/-- If each sign occurs at least `card p` times in `s`, then the coordinates can be numbered by
`(p ⊕ p) ⊕ Fin m` so that the first copy of `p` has sign 1 and the second sign -1: the signs become
`hyperbolicSigns p` (1 on the first copy, -1 on the second) joined with some `s₀` on `Fin m`. -/
lemma New.exists_equiv_hyperbolicSigns {n p : Type*} [Fintype n] [Fintype p] {s : n → ℤˣ}
    (h_card : ∀ ε : ℤˣ, card p ≤ card (s ⁻¹' {ε})) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (e : (p ⊕ p) ⊕ Fin m ≃ n), s ∘ e = hyperbolicSigns p ⊕ᵥ s₀ :=
  TauCeti.exists_equiv_comp_eq_sumElim_one_neg_one h_card

open scoped Classical in
/-- If the columns of a left invertible matrix `k` span an isotropic subspace of `V`, then each
sign occurs among the signs `s` of `V` at least as often as `k` has columns. -/
lemma New.Space.card_le_card_preimage_of_isotropic {E : Type*} [Field E] [CMType E] {n p : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] {s : n → ℤˣ} (V : Space E n s)
    {k : Matrix n p E} (hk : HasLeftInv k) (h_iso : kᴴ * V.J * k = 0) (ε : ℤˣ) :
    card p ≤ card (s ⁻¹' {ε}) := by
  -- At an infinite place `w`, `k` in standard coordinates gives a full-rank isotropic matrix `X`.
  let w : NumberField.InfinitePlace E := Classical.ofNonempty
  let X : Matrix n p ℂ := (V.x⁻¹.val * k.map toAdele).map (evalInf w)
  obtain ⟨l, hl⟩ := hk
  refine le_trans ?_ (rank_le_card_preimage_of_isotropic (X := X) ?_ ε)
  · simpa [X, ← Matrix.map_mul, Matrix.mul_assoc, hl] using
      Matrix.rank_mul_le_right ((l.map toAdele * V.x.val).map (evalInf w)) X
  · rw [Matrix.mul_assoc, conjTranspose_map_evalInf_mul_signMatrix_mul, ← Matrix.mul_assoc,
      V.gram_at_point_eq_map, h_iso]
    simp

/-- Let `k` be a left invertible `n × p` matrix over `E` whose columns span an isotropic subspace of
`V`, that is, `kᴴ J k = 0` for the Gram matrix `J`. Then `k` is the frame `D.k` of a splitting `D`
of `V` (dual isotropic frames `D.k`, `D.l` and a copy of `V₀` orthogonal to both) over some space
`V₀` with coordinates indexed by `Fin m`. -/
lemma New.Space.exists_splitting {E : Type} [Field E] [CMType E] [WeilData E] {n : Type*}
    [Fintype n] [DecidableEq n] {s : n → ℤˣ} {p : Type} [Fintype p] [DecidableEq p]
    (V : Space E n s) {k : Matrix n p E} (hk : HasLeftInv k) (h_iso : kᴴ * V.J * k = 0) :
    ∃ (m : ℕ) (s₀ : Fin m → ℤˣ) (V₀ : Space E (Fin m) s₀) (D : V.Splitting V₀ p), D.k = k := by
  -- Each sign occurs at least `card p` times, so coordinates split into hyperbolic signs + `s₀`.
  obtain ⟨m, s₀, e, h_signs⟩ :=
    exists_equiv_hyperbolicSigns (V.card_le_card_preimage_of_isotropic hk h_iso)
  let V₀ := signedSpace E s₀
  have h_dim : card n = card (Fin m) + 2 * card p := by simp +arith [← card_congr e]
  -- Landherr gives an isometry from hyperbolic space plus `V₀` onto `V`, yielding a splitting `D`.
  obtain ⟨a, ha⟩ :=
    V.landherr ((hyperbolicSum p V₀).reindex e ((Equiv.comp_symm_eq e _ _).2 h_signs.symm))
  let D : V.Splitting V₀ p := splittingOfGram (a.val.submatrix id e)
    (Eq.trans (b := (a.valᴴ * V.J * a.val).submatrix e e)
      (Matrix.ext fun i j ↦ by simp [Matrix.mul_apply]) (by simp [ha])) h_dim
  -- Witt moves the isotropic frame `D.k` to `k`; apply the same isometry to all of `D`.
  obtain ⟨g, hg⟩ := V.witt ⟨D.lᴴ * V.J, D.gram_lk⟩ hk (D.gram_kk.trans h_iso.symm)
  let M := (D.l.fromCols D.k).fromCols D.i
  refine ⟨m, s₀, V₀, splittingOfGram (g.val.val * M)
    ((U.gram_invariant g M M).trans D.gram_eq_hyperbolicSum) h_dim, ?_⟩
  change (g.val.val * M).toCols₁.toCols₂ = k
  simpa [M, mul_fromCols] using hg

variable {E : Type*} [Field E] [CMType E] {n n₀ p : Type*} [Fintype n] [DecidableEq n]
  [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}

end SplittingExists

/-!
## Adapted elements, the centre of the radical and the Iwasawa decomposition

H is a splitting of W over W₀ (`New.Space.Splitting`): dual isotropic frames k, l and a copy of W₀
orthogonal to both. In standard adelic coordinates k is `New.Space.Splitting.kAdelic`; the
stabiliser of its span has a unipotent radical with elements `New.Space.Splitting.radicalElement`
and a Levi subgroup parametrised by `New.Space.Splitting.levi`.
-/

namespace New.Space.Splitting

open Matrix WeilData ComplexOrder G

variable {E : Type*} [Field E] [CMType E] [WeilData E]
  {n n₀ p : Type _} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {W : Space E n s} {W₀ : Space E n₀ s₀}
  (H : W.Splitting W₀ p)

/-! ### Adapted elements -/

variable {H} in
omit [WeilData E] in
/-- An element adapted to the splitting `H` and the basis `γ` (its frame `H.frameAt h γ`, the matrix
h⁻¹ (l (γ⁻¹)ᴴ, k γ, ι) built from the frames `H.lAdelic`, `H.kAdelic` and the embedding `H.iAdelic`,
has orthonormal columns at the infinite places and is integral) stays adapted after right
multiplication by an element of the maximal compact subgroup. -/
lemma IsAdapted.mul_of_mem_maxCompact {h κ : G E s} {γ : GL p (𝔸 E)} (h_adapted : H.IsAdapted h γ)
    (hκ : κ ∈ maxCompact E s) : H.IsAdapted (h * κ) γ := by
  have h_frame : H.frameAt (h * κ) γ = κ⁻¹.adeleMatrix * H.frameAt h γ := by
    rw [frameAt, frameAt, _root_.mul_inv_rev, G.adeleMatrix_mul, Matrix.mul_assoc]
  rw [IsAdapted, h_frame]
  exact (mem_maxCompact_iff_isOrthoIntegral_adeleMatrix.1 (inv_mem hκ)).mul h_adapted

/-! ### The centre of the radical -/

/-- For an adelic p×p matrix M, the element 1 + k(M − M*)k*ε (k*ε is `H.lCoord`) of the centre of
the unipotent radical of the stabiliser of the span of the isotropic frame k. -/
def radicalCenter : AddChar (Matrix p p (𝔸 E)) (G E s) where
  toFun M := H.radicalElement 0 (-toAdele (j * 2 : E) • M)
  map_zero_eq_one' := ext_adeleMatrix (by simp [radicalElement])
  map_add_eq_mul' := by simp [radicalElement_mul]

/-- The adelic matrix of `H.radicalCenter M` is `1 + H.kAdelic * (M - Mᴴ) * H.lCoord`. -/
@[simp]
lemma adeleMatrix_radicalCenter (M : Matrix p p (𝔸 E)) :
    (H.radicalCenter M).adeleMatrix = 1 + H.kAdelic * (M - Mᴴ) * H.lCoord := by
  -- The scalars cancel because `star j = -j`.
  simp [radicalCenter, radicalElement, smul_smul, ← map_mul, j_ne_zero, Matrix.mul_add,
    Matrix.add_mul, sub_eq_add_neg, add_comm]

/-- If `g` acts on the isotropic frame k of the splitting by the matrix `c`, that is `g k = k c`,
then conjugation by `g` carries the element 1 + k(M − Mᴴ)kᴴε of the centre of the radical to the
element given by `c * M * cᴴ`. -/
lemma mul_radicalCenter {g : G E s} {c : Matrix p p (𝔸 E)} (h : H.ActsOnFrame g c)
    (M : Matrix p p (𝔸 E)) :
    g * H.radicalCenter M = H.radicalCenter (c * M * cᴴ) * g := by
  -- As `g` preserves the form, `g k = k c` gives the adjoint relation `cᴴ lCoord g = lCoord`.
  have h_adj : cᴴ * (H.lCoord * g.adeleMatrix) = H.lCoord := by
    rw [← Matrix.mul_assoc, ← H.lCoord_mul_inv_adeleMatrix h, Matrix.mul_assoc,
      ← G.adeleMatrix_mul, inv_mul_cancel, G.adeleMatrix_one, Matrix.mul_one]
  -- With `N = M - Mᴴ`, both sides have the matrix `g + k c N lCoord` (`adeleMatrix_radicalCenter`).
  apply G.ext_adeleMatrix
  simp [← g.adeleMatrix.mul_assoc, h, h_adj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_add, Matrix.add_mul]

/-- If `M` is a rational matrix (`M ∈ ratMatrices E p p`), then `H.radicalCenter M` lies in the
arithmetic group `W.Γ`. -/
@[simp]
lemma radicalCenter_mem {M : Matrix p p (𝔸 E)} (hM : M ∈ ratMatrices E p p) :
    H.radicalCenter M ∈ W.Γ := by
  obtain ⟨a, rfl⟩ := hM
  change H.radicalElement 0 (-toAdele (j * 2 : E) • a.map toAdele) ∈ W.Γ
  simpa only [Matrix.map_zero _ (map_zero _), Matrix.mul_zero] using
    H.radicalElement_mem_Gamma 0 ⟨-(j * 2 : E) • a, Matrix.ext fun i k ↦ by simp⟩

/-- The map `H.radicalCenter` from `Matrix p p (𝔸 E)` to `G E s` is continuous. -/
@[fun_prop]
lemma continuous_radicalCenter : Continuous H.radicalCenter := by
  change Continuous fun M : Matrix p p (𝔸 E) ↦ H.radicalElement 0 (-toAdele (j * 2 : E) • M)
  fun_prop

/-- The Fourier coefficient at T of a function D at g: the mean of ψ(tr TM)·D(z(M)g) over adelic
matrices M modulo rational ones, z = `New.Space.Splitting.radicalCenter`. -/
def centerCoeff (T : Matrix p p E) (D : G E s → ℂ) (g : G E s) : ℂ :=
  quotMean (ratMatrices E p p) fun M : Matrix p p (𝔸 E) ↦
    stdAddChar E (T.map toAdele * M).trace * D (H.radicalCenter M * g)

/-! ### The Iwasawa decomposition -/

omit [WeilData E] in
/-- The Iwasawa decomposition in one component `f : 𝔸 E →+* S` of the adeles, where `A` stands for
the form: `H.lCoord` maps to (k*)A for the image k of the isotropic frame `H.kAdelic` (hypothesis
`h_form`). Let `P` be a class of frames such that every left invertible frame is brought into `P`
by an invertible matrix that is block triangular for `wt`, and any two isotropic frames in `P`
differ by an element of `C`. Then for each isometry `u` of `A` there is `κ ∈ C` such that `u * κ`
acts on k by such a block triangular matrix. -/
lemma iwasawa_of_witt {wt : p → ℕ} {S : Type*} [CommRing S] [StarRing S] {A : Matrix n n S}
    {P : Matrix n p S → Prop} {C : Set (U A)} (f : 𝔸 E →+* S) (u : U A)
    (h_triangular : ∀ {X : Matrix n p S}, HasLeftInv X →
      ∃ b ∈ (parabolic wt : Subgroup (GL p S)), P (X * b.val))
    (h_witt : ∀ {X Y : Matrix n p S}, P X → P Y → Xᴴ * A * X = 0 → Yᴴ * A * Y = 0 →
      ∃ κ ∈ C, (κ : Matrix n n S) * X = Y)
    (h_form : H.lCoord.map f = (H.kAdelic.map f)ᴴ * A) :
    ∃ κ ∈ C, ∃ b ∈ (parabolic wt : Subgroup (GL p S)),
      ((u * κ : U A) : Matrix n n S) * H.kAdelic.map f = H.kAdelic.map f * b.val := by
  -- For g = 1 and g = u, bring the frame g⁻¹ k into the class `P` by a block triangular change of
  -- basis `b g`. Both new frames are isotropic, so some κ in `C` carries the first to the second.
  let k : Matrix n p S := H.kAdelic.map f
  have hk_iso : kᴴ * A * k = 0 := by simp [k, ← h_form, ← Matrix.map_mul]
  have h_inv (g : U A) : HasLeftInv (g⁻¹.val.val * k) :=
    ⟨H.kCoord.map f * g.val.val, by simp [k, ← Matrix.map_mul, Matrix.mul_assoc]⟩
  choose b hb h_class using fun g : U A ↦ h_triangular (h_inv g)
  have h_iso (g : U A) :
      (g⁻¹.val.val * k * (b g).val)ᴴ * A * (g⁻¹.val.val * k * (b g).val) = 0 := by
    rw [gram_mul, U.gram_invariant, hk_iso, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨κ, hκ, h_eq⟩ := h_witt (h_class 1) (h_class u) (h_iso 1) (h_iso u)
  have h_frames : κ.val.val * (k * (b 1).val) = u⁻¹.val.val * (k * (b u).val) := by
    simpa [Matrix.mul_assoc] using h_eq
  -- κ k b₁ = u⁻¹ k b_u gives u κ k = k b_u b₁⁻¹.
  refine ⟨κ, hκ, b u * (b 1)⁻¹, mul_mem (hb u) (inv_mem (hb 1)), ?_⟩
  calc (u * κ).val.val * k
      = u.val.val * (κ.val.val * (k * (b 1).val)) * (b 1)⁻¹.val := by simp [Matrix.mul_assoc]
    _ = k * (b u * (b 1)⁻¹).val := by simp [h_frames, Matrix.mul_assoc]

omit [Fintype p] [DecidableEq p] in
/-- For a block-diagonal matrix `M ∈ blockDiagAlg s` and any matrix `A : Matrix n p ℂ`, the
submatrix of `M * A` on the rows of sign `ε` equals the `ε`-block of `M` times the submatrix of
`A` on the rows of sign `ε`. -/
private lemma submatrix_mul_eq_toSquareBlock_mul {M : Matrix n n ℂ} (hM : M ∈ blockDiagAlg s)
    (A : Matrix n p ℂ) (ε : ℤˣ) :
    (M * A).submatrix (fun i : {i : n // s i = ε} ↦ (i : n)) id =
      M.toSquareBlock s ε * A.submatrix (↑) id := by
  apply submatrix_mul_of_eq_zero_outside _ _ _ _ _ Subtype.val_injective
  intro i j t ht
  have h_ne : s i ≠ s t := by simpa [i.property, eq_comm] using ht
  rw [mem_blockDiagAlg.1 hM _ _ h_ne, zero_mul]

/-- For orthonormal frames `A` and `B` isotropic for `signMatrix s`, on the rows of sign `ε`
there is a unitary matrix carrying the `ε`-rows of `A` to those of `B`. -/
private lemma exists_unitary_signRows_mul_eq {A B : Matrix n p ℂ} (hA : Aᴴ * A = 1)
    (hB : Bᴴ * B = 1) (hA₀ : Aᴴ * (signMatrix s : Matrix n n ℂ) * A = 0)
    (hB₀ : Bᴴ * (signMatrix s : Matrix n n ℂ) * B = 0) (ε : ℤˣ) :
    ∃ g : U (1 : Matrix {i : n // s i = ε} {i : n // s i = ε} ℂ),
      g.val.val * A.submatrix (↑) id = B.submatrix (↑) id := by
  -- An isotropic subspace is the graph of an isometry between the coordinates of sign 1 and those
  -- of sign -1: the rows of either sign of such a frame have the Gram matrix ½.
  have ha := (twice_gram_signRows hA₀ ε).trans hA
  have hb := (twice_gram_signRows hB₀ ε).trans hB
  refine witt ⟨.I, by simp⟩ (by simp) isUnit_one ⟨_, ha⟩ ⟨_, hb⟩ ?_
  simpa [Matrix.smul_mul, smul_right_inj (two_ne_zero' ℂ)] using ha.trans hb.symm

/-- Witt's theorem in K = U(diag s) ∩ U(n): two frames that are orthonormal and isotropic for
diag s differ by an element of K. -/
lemma exists_unitary_mul_eq_of_isotropic {A B : Matrix n p ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1)
    (hA₀ : Aᴴ * (signMatrix s : Matrix n n ℂ) * A = 0)
    (hB₀ : Bᴴ * (signMatrix s : Matrix n n ℂ) * B = 0) :
    ∃ κ ∈ (maxCompactU s : Set (USign s)), (κ : Matrix n n ℂ) * A = B := by
  let rows (ε : ℤˣ) (X : Matrix n p ℂ) : Matrix {i : n // s i = ε} p ℂ := X.submatrix (↑) id
  -- For each sign a unitary matrix carries the rows of A to the rows of B.
  choose g hg using exists_unitary_signRows_mul_eq hA hB hA₀ hB₀
  -- The two matrices are the diagonal blocks of κ.
  obtain ⟨κ, -, h_blocks⟩ := Orbital.exists_maxCompactU_of_blocks (ε := s) (fun ε ↦ (g ε).val.val)
    fun ε ↦ by simpa [star_eq_conjTranspose] using mem_unitaryGroupOf_iff.1 (g ε).prop
  -- On the rows of sign ε, multiplication by κ is multiplication by its block g ε.
  have h_rows (ε : ℤˣ) : rows ε ((κ : Matrix n n ℂ) * A) = rows ε B := by
    dsimp only [rows]
    rw [submatrix_mul_eq_toSquareBlock_mul (mem_maxCompactU.1 κ.property) A ε, h_blocks, hg]
  exact ⟨κ.val, κ.property, Matrix.ext fun i j ↦ congrFun₂ (h_rows (s i)) ⟨i, rfl⟩ j⟩

omit [WeilData E] [Fintype p] [DecidableEq p] in
/-- An adelic frame isotropic for `stdForm E s` is isotropic for `signMatrix s` at every infinite
place `w`. -/
private lemma map_evalInf_isotropic {Z : Matrix n p (𝔸 E)} (hZ : Zᴴ * stdForm E s * Z = 0)
    (w : NumberField.InfinitePlace E) :
    (Z.map (evalInf w))ᴴ * signMatrix s * Z.map (evalInf w) = 0 := by
  rw [Matrix.mul_assoc, conjTranspose_map_evalInf_mul_signMatrix_mul, ← Matrix.mul_assoc, hZ]
  simp

omit [WeilData E] [Fintype p] [DecidableEq p] in
/-- An adelic frame isotropic for `stdForm E s` is isotropic for the identity form over the finite
adeles. -/
private lemma map_fin_isotropic {Z : Matrix n p (𝔸 E)} (hZ : Zᴴ * stdForm E s * Z = 0) :
    (Z.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)))ᴴ *
      Z.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) = 0 := by
  let fin := RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)
  have hs : (stdForm E s).map fin = 1 := by simp [stdForm, fin]
  simpa only [Matrix.map_mul, conjTranspose_map fin (fun _ ↦ rfl), hs, Matrix.mul_one,
    Matrix.map_zero _ (map_zero _)] using congrArg (fun M ↦ Matrix.map M fin) hZ

/-- Two normalised adelic frames isotropic for the signed standard form are carried to one
another by the maximal compact subgroup of the adelic unitary group. -/
lemma exists_mem_maxCompact_mul_eq_of_isotropic {X Y : Matrix n p (𝔸 E)}
    (hX : IsNormalizedAdelicFrame X) (hY : IsNormalizedAdelicFrame Y)
    (hX₀ : Xᴴ * stdForm E s * X = 0) (hY₀ : Yᴴ * stdForm E s * Y = 0) :
    ∃ κ ∈ maxCompact E s, κ.adeleMatrix * X = Y := by
  choose a ha h_inf using fun w ↦ exists_unitary_mul_eq_of_isotropic (hX.orthonormal w)
    (hY.orthonormal w) (map_evalInf_isotropic hX₀ w) (map_evalInf_isotropic hY₀ w)
  obtain ⟨c, hc, h_fin⟩ := witt_Ô hX.primitive hY.primitive
    ((map_fin_isotropic hX₀).trans (map_fin_isotropic hY₀).symm)
  refine ⟨(a, c), ⟨fun w _ ↦ ha w, hc⟩, matrix_ext_𝔸 (fun w ↦ ?_) ?_⟩
  · rw [Matrix.map_mul]
    exact h_inf w
  · rw [Matrix.map_mul]
    exact h_fin

/-- For a Witt decomposition `H` of `W` with isotropic frame `k`, every `g` in the adelic unitary
group `G E s` of `W` has a right translate `g * κ`. Here `κ` lies in the maximal compact subgroup
K_∞K₀, and `g * κ` acts on `k` by some `b` in GL_p(𝔸) (`H.ActsOnFrame`: g κ k = k b). This `b` is
block triangular for the weights `wt : p → ℕ`. -/
lemma exists_mem_maxCompact_actsOnFrame (g : G E s) (wt : p → ℕ) :
    ∃ κ ∈ maxCompact E s, ∃ b : GL p (𝔸 E),
      b.val.BlockTriangular wt ∧ H.ActsOnFrame (g * κ) b.val := by
  -- Normalise the adelic frames, then use compact transitivity on normalised isotropic frames.
  obtain ⟨κ, hκ, b, hb, h_frame⟩ := H.iwasawa_of_witt (P := IsNormalizedAdelicFrame)
    (C := {u | G.toUnitary.symm u ∈ maxCompact E s}) (RingHom.id _) g.toUnitary
    (fun hX ↦ exists_blockTriangular_normalizedFrame hX wt)
    (fun hX hY hX₀ hY₀ ↦ by
      obtain ⟨k, hk, h⟩ := exists_mem_maxCompact_mul_eq_of_isotropic hX hY hX₀ hY₀
      exact ⟨k.toUnitary, by simpa, h⟩)
    (by simp [lCoord])
  refine ⟨G.toUnitary.symm κ, hκ, b, hb, ?_⟩
  simpa [ActsOnFrame, G.adeleMatrix] using h_frame

/-- The Iwasawa decomposition. Every `g` has a right translate `g * κ`, with `κ` in the maximal
compact subgroup, that acts on the isotropic frame by a matrix `b`, block triangular for the
weights `wt` (`H.ActsOnFrame`), and is therefore the product of a unipotent element
`H.radicalElement c z`, with adelic matrices `c`, `z`, and the Levi element `H.levi (b, u)`, where
`u` is in the unitary group of the smaller space. For the first part alone see
`New.Space.Splitting.exists_mem_maxCompact_actsOnFrame`.

This is an adelic form of the Iwasawa decomposition G = PK (Bruhat–Tits at the finite places) for
this unitary group and the stabilisers of isotropic flags. -/
lemma iwasawa (g : G E s) (wt : p → ℕ) :
    ∃ κ ∈ maxCompact E s, ∃ b : GL p (𝔸 E),
      b.val.BlockTriangular wt ∧
      H.ActsOnFrame (g * κ) b.val ∧
      ∃ (c : Matrix n₀ p (𝔸 E)) (z : Matrix p p (𝔸 E)) (u : G E s₀),
        g * κ = H.radicalElement c z * H.levi (b, u) := by
  obtain ⟨κ, hκ, b, h_triangular, h_frame⟩ := H.exists_mem_maxCompact_actsOnFrame g wt
  -- An element that stabilises the span of the frame is a radical element times a Levi element.
  obtain ⟨c, z, t, u, h_eq, ht : t.val = b.val, -⟩ := H.exists_eq_radicalElement_mul_levi h_frame
  obtain rfl : t = b := Units.ext ht
  exact ⟨κ, hκ, t, h_triangular, h_frame, c, z, u, h_eq⟩

/-- The Iwasawa decomposition with an adapted factor: every `g` is an element of the radical times a
Levi element times an element `h` adapted to the splitting `H` and the basis `1`. -/
lemma exists_eq_radicalElement_mul_levi_mul_isAdapted {E n n₀ p : Type} [Field E] [CMType E]
    [WeilData E] [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
    [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ}
    {W : Space E n s} {W₀ : Space E n₀ s₀} (H : W.Splitting W₀ p) (g : G E s) :
    ∃ (c : Matrix n₀ p (𝔸 E)) (b : Matrix p p (𝔸 E)) (a : GL p (𝔸 E)) (g₀ : G E s₀) (h : G E s),
      H.IsAdapted h 1 ∧
      g = H.radicalElement c b * H.levi (a, g₀) * h := by
  -- Write `g = q κ⁻¹` and an adapted `h₁ = q₁ κ₁⁻¹` with `q`, `q₁` parabolic and `κ`, `κ₁` compact.
  obtain ⟨h₁, h_adapted : H.IsAdapted h₁ 1, -⟩ := H.exists_isAdapted_and_frame_eq 1
  obtain ⟨κ, hκ, a, -, ha⟩ := H.exists_mem_maxCompact_actsOnFrame g (wt := 0)
  obtain ⟨κ₁, hκ₁, a₁, -, ha₁⟩ := H.exists_mem_maxCompact_actsOnFrame h₁ (wt := 0)
  have h_parabolic : H.ActsOnFrame (g * κ * (h₁ * κ₁)⁻¹) (a.val * a₁⁻¹.val) := by
    rw [ActsOnFrame, G.adeleMatrix_mul, Matrix.mul_assoc, ActsOnFrame.inv H ha₁,
      ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  obtain ⟨c, b, t, g₀, h_eq : g * κ * (h₁ * κ₁)⁻¹ = H.radicalElement c b * H.levi (t, g₀), -⟩ :=
    H.exists_eq_radicalElement_mul_levi h_parabolic
  refine ⟨c, b, t, g₀, h₁ * (κ₁ * κ⁻¹),
    h_adapted.mul_of_mem_maxCompact (mul_mem hκ₁ (inv_mem hκ)), ?_⟩
  rw [← h_eq]
  group

end New.Space.Splitting

end
