module

import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.Topology.Algebra.Group.Units
public import Lib.SiegelWeil.Tower.LineGaussSums
import Lib.Adelic.Landherr
import Lib.Adelic.Witt.WittTheorem
import Lib.ClassField.HeckeCharacter.TameModulus
import Lib.Weil.DualPair.ThetaIntegrals
import New.Determinant.Exchange.MatchingPartners

/-!
# Criteria for a function with a matched function to lie in a stable space; vanishing of lifts

Let χ be tame (`New.TameLocalChar`), and let P be a GL_n(F)-stable space of Schwartz–Bruhat
functions on n × b matrices. Let Ψ be a locally constant function that has a matched function
(`New.AreMatched`). The file gives two criteria for Ψ ∈ P in terms of the standard data
`New.stdColDatum χ s`, the function y ↦ χ⁻¹(det s y) for integral y with det s y a unit of O, and 0
otherwise.

## Main definitions and results

* `New.Exchange.match_mem_of_stdColDatum`: if P contains a standard datum multiplied by an ℕ-valued
  function that is non-zero at a suitable point, then Ψ ∈ P; the proof averages over GL_n(O).
* `New.Exchange.IntegralFrame.match_mem_of_isPrimitiveMatrix_vanishing`: if a space M contains the
  shears of a standard datum and P contains what certain functionals kill in M, then Ψ ∈ P; a Gauss
  sum of the shears lies in P, and `New.Exchange.match_mem_of_stdColDatum` applies to it.
* `New.Exchange.IsEquivariantLift.shearInvariant_stdColDatum`: the partial means
  (`New.Space.Splitting.partialMean`) of the coefficients of the image of the standard datum of the
  frame are invariant under the local shears along one more isotropic line.
* `New.Exchange.IsSelfDualTestPair`, `New.Space.Splitting.VanishesAtSelfDual`: the pairs of an index
  and a Levi component at which vanishing at self-dual lattices is tested, and that vanishing.
* `New.Exchange.IsEquivariantLift.apply_eq_zero_of_areMatched`: `𝒟` vanishes on every locally
  constant datum with a matched function, once the image of the standard datum of the frame vanishes
  at self-dual lattices.

Notions from other files:
* `New.SemilocalField`: Conditions met by a finite product of non-archimedean local fields: a
  locally compact ring with Haar measure, compact open subring O of volume one, a topologically
  nilpotent invertible ϖ in O, and `New.IsValuationPair O`.
* `New.schwartzBruhat`: The space of locally constant, compactly supported complex functions that
  vanish outside a given set.
* `New.HasIntegralConductor`: The additive character ψ is continuous and has conductor O: ψ is
  trivial on tO exactly when t lies in O.
* `New.Exchange.IntegralFrame.stdDatum`: For a function G, the function equal to G(x·(K I)) at
  integral x and 0 elsewhere, with K and I two of the column blocks K, I, L of the frame.
* `New.Space.Splitting.partialMean`: the mean of a Fourier coefficient over the shifts of one more
  isotropic vector; `New.Space.Splitting.ShearInvariant` is its invariance under local shears.
-/

@[expose] public section

/-! ## Stable spaces containing a standard datum -/

namespace New.Exchange

open Matrix MeasureTheory SemilocalField schwartzBruhat IsIntMatrix Finset Function

variable {F a b m n : Type} [V : SemilocalField F] [Fintype a] [Fintype b] [DecidableEq b]
  [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {χ : MulChar F ℂ}
  {P : Submodule ℂ (Matrix n b F → ℂ)} {Φ : Matrix a n F → ℂ} {Ψ : Matrix n b F → ℂ}
  [hχ : TameLocalChar χ] {e : b ⊕ a ≃ n} {U : Set (Matrix n b F)}

/-- Let χ be tame, let A be an integral frame (an integral basis of Fⁿ with column blocks L, K, I,
whose integral inverse has row blocks L', K', I'), and let σ order the n rows as L', K', I'. The row
datum `stdRowDatum σ χ A.dualL` sends x to χ⁻¹ of the determinant of the square matrix with rows L'
and x, ordered by σ, if that matrix is in GL_n(O), and to 0 otherwise. It equals c · χ⁻¹(det x (K
I)) at integral x with det x (K I) a unit of O, and 0 elsewhere, for a constant c of modulus 1. -/
lemma IntegralFrame.exists_stdRowDatum_eq_stdDatum (A : IntegralFrame F n m b) (σ : b ⊕ b ⊕ m ≃ n) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ stdRowDatum σ χ A.dualL =
      A.stdDatum fun x : Matrix (b ⊕ m) (b ⊕ m) F ↦ c * invOnUnits χ x.det := by
  classical
  -- Multiply `(dualL; x)` by the integral basis `P = (L K I)`, of unit determinant: the product is
  -- block triangular with diagonal blocks `1` and `x * (K I)`. The constant is `χ (det P)`.
  obtain ⟨hL', hI', hK, hL, hK', hI, hK'K, hI'K, hL'K, hK'I, hI'I, hL'I, hK'L, hI'L, hL'L⟩ :=
    A.blockRelations
  let P : Matrix n n F := (A.L.fromCols (A.K.fromCols A.I)).submatrix id σ.symm
  let Q : Matrix n n F := (A.dualL.fromRows (A.dualK.fromRows A.dualI)).submatrix σ.symm id
  have hP : IsIntMatrix O P := fun i ↦ σ.surjective.forall.2 (by simp [P, hL i, hK i, hI i])
  have hQ : IsIntMatrix O Q := σ.surjective.forall.2 (by simpa [Q] using ⟨hL', hK', hI'⟩)
  have hQP : Q * P = 1 := by simp [P, Q, ↓fromRows_mul_fromCols, ← submatrix_mul, *]
  have h_unit : IsIntegralUnit P.det :=
    (isPrimitiveMatrix_iff_int_and_unit_det.1 ⟨hP, Q, hQ, hQP⟩).2
  refine ⟨χ P.det, hχ.norm_eq_one h_unit, funext fun x ↦ if_congr ?_ ?_ rfl⟩
  · -- the square matrix with rows `dualL` and `x` is integral exactly when `x` is
    exact σ.surjective.forall.trans (by simp [IsIntMatrix, hL' _])
  · -- its determinant times `det P` is `det (x * (K I))`
    rw [invOnUnits_eq_mul_of_unit h_unit]
    simp [P, hL'K, hL'I, hL'L, ↓fromRows_mul_fromCols, ← det_mul, ← submatrix_mul]

omit [DecidableEq b] in
/-- Let χ be tame (χ⁻¹ on the units of O is a primitive character of the finite ring O/ϖO) and let Ψ
be locally constant with a matched function Φ for χ over O (`AreMatched`: for k in GL_n(O), Φ at the
rows a of k⁻¹ is χ(det k) times Ψ at the columns b of k, in the order e, and both vanish
elsewhere). Then for some c, the function Ψ is invariant under translation by ϖ ^ c times integral
matrices. -/
lemma exists_pow_smul_add_eq (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched V.O e χ Φ Ψ) :
    ∃ c : ℕ, ∀ t : Matrix n b F, IsIntMatrix O t →
      ∀ y : Matrix n b F, Ψ (V.ϖ ^ c • t + y) = Ψ y := by
  classical
  -- `Ψ` is locally constant with compact support, so the `t` that fix it form an open set. It
  -- contains `0`; the integral matrices are compact and `ϖ ^ c` tends to `0`.
  obtain ⟨-, hΨ_mem, -⟩ := mem_sameSectionPairs_iff.1 (hΦΨ.mem_sameSectionPairs hχ hΨ)
  have h_translate : IsLocallyConstant fun t y : Matrix n b F ↦ Ψ (t + y) :=
    isLocallyConstant_curry hΨ_mem (· + ·) (-· + ·) neg_add_cancel_left
  have h_maps : ∀ᶠ c : ℕ in .atTop, Set.MapsTo (V.ϖ.val ^ c • ContinuousMap.id (Matrix n b F))
      (SetLike.coe V.O).matrix {t | (fun y ↦ Ψ (t + y)) = Ψ} :=
    (V.isTopologicallyNilpotent_ϖ.smul_const (ContinuousMap.id _)).eventually <|
      ContinuousMap.eventually_mapsTo isCompact_O.matrix (h_translate.isOpen_fiber Ψ)
        (by simp_intro _ _)
  exact h_maps.exists.imp fun c hc t ht ↦ congrFun (hc ht)

omit [Fintype a] in
/-- Let χ be tame (χ⁻¹ on the units of O is a primitive character of the finite ring O/ϖO), let Φ be
a matched function of Ψ for χ over O (`AreMatched`: Φ at the rows a of k⁻¹ is χ(det k) times Ψ at
the columns b of k, for k in GL_n(O), the n indices being split as b ⊕ a by e, and both vanish
elsewhere), and let p = r · `stdColDatum χ s` with r an ℕ-valued function and s an integral matrix;
the standard datum `stdColDatum χ s` is χ⁻¹(det s y) at integral y with det s y a unit of O, and 0
elsewhere. Let x be integral with s x = 1, let Ψ be invariant under translation by ϖ ^ c times
integral matrices, and let d = ϖ ^ (-c) (1 - x (s - ϖ ^ c s)). Then Ψ(k⁻¹ x) p(d k y) =
|p(d k y)| Ψ(y) for k in GL_n(O). -/
lemma match_mul_stdColDatum_translate (hΦΨ : AreMatched V.O e χ Φ Ψ) {p : Matrix n b F → ℂ}
    {x : Matrix n b F} {s : Matrix b n F} (hx : IsIntMatrix O x) (hs : IsIntMatrix O s)
    (hsx : s * x = 1) {r : Matrix n b F → ℕ}
    (hp_eq : ∀ y : Matrix n b F, p y = r y • stdColDatum χ s y) {c : ℕ}
    (hc : ∀ t : Matrix n b F, IsIntMatrix O t → ∀ y : Matrix n b F, Ψ (V.ϖ ^ c • t + y) = Ψ y)
    {d : GL n F} (hd : d.val = (V.ϖ ^ c)⁻¹ • (1 - x * (s - V.ϖ ^ c • s)))
    (k : intGL n V.O) (y : Matrix n b F) :
    Ψ ((↑k⁻¹ : GL n F).val * x) * p ((d * k : GL n F).val * y) =
      ‖p ((d * k : GL n F).val * y)‖ * Ψ y := by
  set z : Matrix n b F := (d * k : GL n F).val * y with hz
  set k' : Matrix n n F := (↑k⁻¹ : GL n F).val with hk'
  by_cases h_zero : stdColDatum χ s z = 0
  · simp [hp_eq, h_zero]
  obtain ⟨hz_int : IsIntMatrix O z, h_prim : IsPrimitiveMatrix O (s * z)⟩ :=
    isIntMatrix_of_stdColDatum_ne_zero hs h_zero
  obtain ⟨g, hg : g ∈ intGL b O, hg_eq : g.val = s * z⟩ := isPrimitiveMatrix_iff.1 h_prim
  have h_unit : IsIntegralUnit g.val.det := isIntegralUnit_det_of_mem_intGL hg
  -- `y` is congruent to `k⁻¹ * x * g` mod `ϖ ^ c`, where `g = s * z`, so `Ψ` agrees on the two.
  have h_congr : V.ϖ ^ c • (k' * (z - x * g.val)) + k' * x * g.val = y := by
    simp [hd, hz, hk', hg_eq, hsx, smul_sub, ← Matrix.mul_assoc, sub_sub, Matrix.mul_sub,
      Matrix.sub_mul]
  have h_int : IsIntMatrix O (k' * (z - x * g.val)) :=
    k⁻¹.prop.isIntMatrix.mul (hz_int.sub (hx.mul hg.isIntMatrix))
  have hΨy : Ψ (k' * x) = Ψ y * χ g.val.det := by
    rw [← h_congr, hc _ h_int, hΦΨ.right_mul _ hg]
  have h_value : p z = r z * (χ g.val.det)⁻¹ := by
    rw [hp_eq, stdColDatum, ite_eq_left hz_int, ← hg_eq, invOnUnits, ite_eq_left h_unit,
      nsmul_eq_mul]
  have h_norm : ‖χ g.val.det‖ = 1 := hχ.norm_eq_one h_unit
  have h_ne : χ g.val.det ≠ 0 := by simp [← norm_ne_zero_iff, h_norm]
  rw [hΨy, h_value]
  simp [h_norm, field]

/-- The Haar integral `∫ k : intGL n V.O, ‖p ((d * k).val * y)‖` of a dilated matrix function. -/
private noncomputable abbrev normHaarAvg [CompactSpace (intGL n V.O)] (d : GL n F)
    (p : Matrix n b F → ℂ) (y : Matrix n b F) : ℝ :=
  ∫ k : intGL n V.O, ‖p ((d * k : GL n F).val * y)‖ ∂.haar

omit [Fintype a] [Fintype b] hχ in
/-- `normHaarAvg d p` takes a single value on the support of a matched function `Ψ`: each point `y`
there is `firstCols e l` for some `l` in `GL_n(O)`, and so is `x`, and right translation by an
element of `GL_n(O)` does not change the Haar integral. -/
private lemma normHaarAvg_eq_of_ne_zero [CompactSpace (intGL n V.O)]
    (hΦΨ : AreMatched V.O e χ Φ Ψ) {p : Matrix n b F → ℂ} {x : Matrix n b F} {s : Matrix b n F}
    {d : GL n F} (hx : IsIntMatrix O x) (hs : IsIntMatrix O s) (hsx : s * x = 1)
    {y : Matrix n b F} (hy : Ψ y ≠ 0) :
    normHaarAvg d p y = normHaarAvg d p x := by
  obtain ⟨l, hl, rfl⟩ := hΦΨ.supp_right y hy
  -- `x` is integral with an integral left inverse, so it is a column block of some `j` too.
  obtain ⟨j, hj, rfl⟩ := (isValuationPair.exists_firstCols_iff e).2 ⟨hx, s, hs, hsx⟩
  -- Substitute `k * (j / l)` for `k`: the Haar measure is right invariant.
  let q : intGL n V.O := ⟨j / l, div_mem hj hl⟩
  calc normHaarAvg d p (firstCols e l)
      = ∫ k : intGL n V.O, ‖p ((d * ↑(k * q) : GL n F).val * firstCols e l)‖ ∂.haar :=
        (integral_mul_right_eq_self _ _).symm
    _ = normHaarAvg d p (firstCols e j) := by
        simp [normHaarAvg, q, mul_firstCols, Matrix.mul_assoc]

omit [Fintype a] hχ in
/-- `normHaarAvg d p x` is positive: the integrand is continuous and nonnegative in `k`, and at
`k = 1` it is `r x ≠ 0`, because `d * x = x` and `s * x = 1`. -/
private lemma normHaarAvg_pos [CompactSpace (intGL n V.O)] {p : Matrix n b F → ℂ}
    {x : Matrix n b F} {s : Matrix b n F} {c : ℕ} {d : GL n F} (hx : IsIntMatrix O x)
    (hsx : s * x = 1) {r : Matrix n b F → ℕ}
    (hp_eq : ∀ y : Matrix n b F, p y = r y • stdColDatum χ s y) (hr : r x ≠ 0)
    (hd : d.val = (V.ϖ ^ c)⁻¹ • (1 - x * (s - V.ϖ ^ c • s)))
    (h_translates : IsLocallyConstant fun (k : intGL n V.O) (y : Matrix n b F) ↦
      p ((d * k : GL n F).val * y)) :
    0 < normHaarAvg d p x := by
  have h_one : p ((d * (1 : intGL n V.O) : GL n F).val * x) ≠ 0 := by
    -- the value is `r x`, as `d * x = x` and `s * x = 1`
    simp [hd, hp_eq, hsx, hx, hr, invOnUnits, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      stdColDatum]
  have h_cont := (h_translates.comp fun f ↦ ‖f x‖).continuous
  exact h_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _)
    (fun _ ↦ norm_nonneg _) (norm_ne_zero_iff.2 h_one)

/-- Let χ be tame and let P be a GL_n(F)-stable space of functions on n × b matrices.
Suppose that P contains a locally constant, compactly supported function p = r · `stdColDatum χ s`.
The standard datum of the integral matrix s is χ⁻¹(det s y) at integral y with det s y a unit of O,
and 0 elsewhere.
Assume r is ℕ-valued with r(x) ≠ 0 at an integral x with s x = 1. Then P contains every locally
constant Ψ that has a matched function Φ for χ over O. With the n indices split as b ⊕ a by e, Φ
at the rows a of k⁻¹ is χ(det k) times Ψ at the columns b of k, for k in GL_n(O), and both vanish
elsewhere. -/
lemma match_mem_of_stdColDatum
    (hP_stable : ∀ g : GL n F, ∀ f ∈ P, (fun y : Matrix n b F ↦ f (g.val * y)) ∈ P)
    (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched V.O e χ Φ Ψ)
    {p : Matrix n b F → ℂ} {x : Matrix n b F} {s : Matrix b n F} (hp : p ∈ P)
    (hp_const : IsLocallyConstant p) (hp_compact : HasCompactSupport p)
    (hx : IsIntMatrix O x) (hs : IsIntMatrix O s) (hsx : s * x = 1) (r : Matrix n b F → ℕ)
    (hp_eq : ∀ y : Matrix n b F, p y = r y • stdColDatum χ s y) (hr : r x ≠ 0) : Ψ ∈ P := by
  -- Average the translates `p (d * k * ·)` over `k` in `intGL n O` with weights `Ψ (k⁻¹ * x)`. Here
  -- `d` fixes `x` and expands the kernel of `s` by `ϖ ^ (-c)`, where `Ψ` is invariant mod `ϖ ^ c`.
  -- The average lies in `P` and is a positive multiple of `Ψ`.
  obtain ⟨c, hc⟩ := exists_pow_smul_add_eq hΨ hΦΨ
  obtain ⟨d, hd⟩ : ∃ d : GL n F, d.val = (V.ϖ ^ c)⁻¹ • (1 - x * (s - V.ϖ ^ c • s)) :=
    ⟨(V.ϖ ^ c)⁻¹ • GeneralLinearGroup.mk'' (1 - x * (s - V.ϖ ^ c • s))
      (by simp [↓det_one_sub_mul_comm x, hsx, Matrix.sub_mul]), rfl⟩
  have : CompactSpace (intGL n V.O) := isCompact_iff_compactSpace.1 (isCompact_intGL isCompact_O)
  have h_translates :
      IsLocallyConstant fun (k : intGL n V.O) (y : Matrix n b F) ↦ p ((d * k : GL n F).val * y) :=
    isLocallyConstant_curry (s := Set.univ) ⟨hp_const, hp_compact, Set.subset_univ _⟩
      (fun (k : intGL n V.O) y ↦ d.val * (k : GL n F).val * y)
      (fun k y ↦ (k : GL n F).inv * d.inv * y) (fun k y ↦ by simp [Matrix.mul_assoc])
      (hg := by simp only [Units.inv_eq_val_inv]; fun_prop)
  -- The integral `normHaarAvg d p y` over `k` is constant where `Ψ y ≠ 0`: these `y` are in the
  -- orbit of `x`. It is positive at `x`.
  have h_orbit (y : Matrix n b F) (hy : Ψ y ≠ 0) : normHaarAvg d p y = normHaarAvg d p x :=
    normHaarAvg_eq_of_ne_zero hΦΨ hx hs hsx hy
  have h_pos : 0 < normHaarAvg d p x := normHaarAvg_pos hx hsx hp_eq hr hd h_translates
  -- The weighted translate is a nonnegative multiple of `Ψ`, point by point.
  have key_eq (k : intGL n V.O) (y : Matrix n b F) :
      Ψ ((↑k⁻¹ : GL n F).val * x) * p ((d * k : GL n F).val * y) =
        ‖p ((d * k : GL n F).val * y)‖ * Ψ y :=
    match_mul_stdColDatum_translate hΦΨ hx hs hsx hp_eq hc hd k y
  have h_mem (k : intGL n V.O) : (fun y ↦ ‖p ((d * k : GL n F).val * y)‖ * Ψ y) ∈ P := by
    simpa only [← key_eq, Pi.smul_def, smul_eq_mul] using P.smul_mem _ (hP_stable (d * k) p hp)
  -- The average over `k` equals `normHaarAvg d p x • Ψ` and lies in `P`.
  have h_eq : (fun y ↦ ∫ k : intGL n V.O, (‖p ((d * k : GL n F).val * y)‖ * Ψ y : ℂ) ∂.haar) =
      normHaarAvg d p x • Ψ := by
    funext y
    rw [integral_mul_const, integral_complex_ofReal]
    obtain hy | hy := eq_or_ne (Ψ y) 0
    · simp [hy]
    · rw [Pi.smul_apply, ← h_orbit y hy, Complex.real_smul]
  rw [← P.smul_mem_iff h_pos.ne', ← h_eq]
  exact integral_mem_of_isLocallyConstant .haar
    (h_translates.comp fun f y ↦ (‖f y‖ * Ψ y : ℂ)) h_mem

omit [TameLocalChar χ] in
/-- An integral frame A is an integral n × n basis cut into column blocks K, I, L (K and L are
n × b), with integral inverse cut into row blocks K', I', L'; thus K' K = L' L = 1 and
K' L = L' K = 0. The shear y ↦ y + L z K' y by an integral z fixes the standard datum of K', which
is χ⁻¹(det K' y) at integral y with det K' y a unit of O, and 0 elsewhere. -/
lemma IntegralFrame.stdColDatum_shear_of_isIntMatrix (A : IntegralFrame F n m b)
    {z : Matrix b b F} (hz : IsIntMatrix O z) :
    (fun y : Matrix n b F ↦ stdColDatum χ A.dualK (y + A.L * z * (A.dualK * y))) =
      stdColDatum χ A.dualK := by
  classical
  have h_blocks := A.blockRelations
  funext y
  -- `dualK` does not see the shear, as `dualK * L = 0`, and the added term is integral when
  -- `dualK * y` is.
  have hK'y : A.dualK * (y + A.L * z * (A.dualK * y)) = A.dualK * y := by
    simp [Matrix.mul_add, ← Matrix.mul_assoc, h_blocks.dualK_mul_L]
  have h_add (v : Matrix n b F) (hv : IsIntMatrix O v) : IsIntMatrix O (A.L * z * (A.dualK * v)) :=
    (h_blocks.isIntMatrix_L.mul hz).mul (h_blocks.isIntMatrix_dualK.mul hv)
  have h_int : IsIntMatrix O (y + A.L * z * (A.dualK * y)) ↔ IsIntMatrix O y :=
    ⟨fun hy ↦ by simpa [hK'y] using hy.sub (h_add _ hy), fun hy ↦ hy.add (h_add y hy)⟩
  simp only [stdColDatum, hK'y]
  exact if_congr h_int rfl rfl

/-- Let π : O → R be a homomorphism to a finite ring, η a primitive character of R, φ a primitive
additive character of R with φ(π x) = ψ(ϖ⁻¹ x), and l a section of the reduction of matrices by π.
If η vanishes at the determinant of the reduction of T, then the sum over b × b matrices r over R of
η(det r) ψ(ϖ⁻¹ trace(T l(r))) is zero. -/
lemma sum_mul_addChar_lift_eq_zero {R : Type} [CommRing R] [Fintype R]
    {π : V.O →+* R} {η : MulChar R ℂ} (h_prim : IsPrimitiveMulChar η)
    {φ : AddChar R ℂ} (hφ : φ.IsPrimitive) {ψ : AddChar F ℂ}
    (hφπ : ∀ x : V.O, φ (π x) = ψ (V.ϖ⁻¹.val * x)) {l : Matrix b b R → Matrix b b V.O}
    (hl : ∀ r : Matrix b b R, (l r).map π = r) {T : Matrix b b V.O}
    (h_det : η (T.map π).det = 0) :
    ∑ r : Matrix b b R, η r.det * ψ (↑V.ϖ⁻¹ * (T.map Subtype.val * (l r).map Subtype.val).trace) =
      0 := by
  classical
  obtain ⟨γ, -, h_fourier⟩ := exists_matrixFourier_eq_mul_inv_det (a := b) hφ h_prim
  calc
    _ = matrixFourier φ (fun r ↦ η r.det) (T.map π) := by
      refine sum_congr rfl fun r _ ↦ congrArg _ ?_
      -- the pairing of `T` with the lift of `r` reduces to that of `T.map π` with `r`
      simpa [trace, Matrix.mul_apply, ← congrFun₂ (hl r)] using (hφπ (T * l r).trace).symm
    -- The transform at `T.map π` is a constant times `η⁻¹ (det (T.map π))`.
    _ = 0 := by simp [h_fourier _, MulChar.inv_apply_eq_inv', h_det]

/-- For tame χ with reduction π and residue character η, and a matrix N over O, the value of χ⁻¹,
cut off to the units of O, at det N is η(det π(N)). -/
lemma invOnUnits_det_eq_resChar_det (N : Matrix b b V.O) :
    invOnUnits χ (N.map Subtype.val).det = hχ.resChar (N.map hχ.reduction).det := by
  simpa [RingHom.map_det, ← V.O.subtype_apply, -Subring.subtype_apply] using
    hχ.isPrimitive_resChar_and_invOnUnits_eq.right N.det

/-- Let χ be tame: there are a reduction π of O onto a finite ring with kernel ϖO and a primitive
character η of that ring with η ∘ π equal to χ⁻¹ on units and 0 on the rest of O. Let A be an
integral frame (an integral basis with column blocks K, I, L, whose integral inverse has row blocks
K', I', L'), so that L' L = 1 and K' L = 0. The standard datum `stdColDatum χ s` of a matrix s is
χ⁻¹(det s y) at integral y with det s y a unit of O, and 0 elsewhere. For r over O and x integral,
the standard datum of L' at L r K' x - ϖ x is η(det π(r)) times the standard datum of K' at x. -/
lemma IntegralFrame.stdColDatum_mul_sub_smul (A : IntegralFrame F n m b) (r : Matrix b b V.O)
    {x : Matrix n b F} (hx : IsIntMatrix O x) :
    stdColDatum χ A.dualL (A.L * (r.map Subtype.val * (A.dualK * x)) - V.ϖ.val • x) =
      hχ.resChar (r.map hχ.reduction).det * stdColDatum χ A.dualK x := by
  have h_blocks := A.blockRelations
  set y : Matrix n b F := A.L * (r.map Subtype.val * (A.dualK * x)) - V.ϖ.val • x with hy
  have hy_int : IsIntMatrix O y :=
    (h_blocks.isIntMatrix_L.mul
      (.mul (fun i j ↦ (r i j).property) (h_blocks.isIntMatrix_dualK.mul hx))).sub (hx.smul ϖ_mem)
  -- With `k`, `u` the lifts of `A.dualK * x`, `A.dualL * x` to `O`, `A.dualL * y` is
  -- `r * k - ϖ • u`.
  obtain ⟨k, hk⟩ := (h_blocks.isIntMatrix_dualK.mul hx).exists_integral_lift
  obtain ⟨u, hu⟩ := (h_blocks.isIntMatrix_dualL.mul hx).exists_integral_lift
  let N : Matrix b b V.O := r * k - (⟨V.ϖ.val, ϖ_mem⟩ : V.O) • u
  have hN : A.dualL * y = N.map Subtype.val := by
    simp [N, hy, ← Matrix.mul_assoc, h_blocks.dualL_mul_L, ← hk, ← hu, ← Matrix.ext_iff,
      Matrix.mul_apply, Matrix.mul_sub]
  have hϖ : hχ.reduction ⟨V.ϖ.val, ϖ_mem⟩ = 0 :=
    (hχ.reduction_surjective_and_eq_zero_iff.right _).2 (by simp)
  have hN_red : N.map hχ.reduction = r.map hχ.reduction * k.map hχ.reduction := by
    simp [N, Matrix.map_sub, Matrix.map_smul', hϖ]
  calc stdColDatum χ A.dualL y = hχ.resChar (N.map hχ.reduction).det := by
        simp [hy_int, hN, invOnUnits_det_eq_resChar_det, stdColDatum]
    _ = hχ.resChar (r.map hχ.reduction).det * stdColDatum χ A.dualK x := by
        simp [hx, ← hk, invOnUnits_det_eq_resChar_det, hN_red, stdColDatum]

/-- For each matrix `z`, let `S z` be the sheared datum
`y ↦ stdColDatum χ A.dualK (y + A.L * z * (A.dualK * y))`. Averaging the shears `S (ϖ⁻¹ • l r)`
against `hχ.resChar r.det` over the residue ring produces a function in `P`. Every functional `Λ`
that transforms under shears by `ψ (tr (T z))` and kills `stdColDatum χ A.dualK` when `T` is
primitive must kill this sum, because `T` is forced to be integral and non-unimodular so the matrix
Gauss sum vanishes. -/
private lemma IntegralFrame.sum_resChar_smul_shear_mem (A : IntegralFrame F n m b)
    [Fintype hχ.ResidueRing] {l : Matrix b b hχ.ResidueRing → Matrix b b V.O}
    (hl : ∀ r : Matrix b b hχ.ResidueRing, (l r).map hχ.reduction = r)
    {ψ : AddChar F ℂ} {M : Submodule ℂ (Matrix n b F → ℂ)} (hψ : HasIntegralConductor ψ)
    (h_shear_mem : ∀ z : Matrix b b F,
      (fun y : Matrix n b F ↦ stdColDatum χ A.dualK (y + A.L * z * (A.dualK * y))) ∈ M)
    (h_kill : ∀ f ∈ M, (∀ (T : Matrix b b F) (Λ : (Matrix n b F → ℂ) →ₗ[ℂ] ℂ),
      (∀ z : Matrix b b F, Λ (fun y : Matrix n b F ↦
        stdColDatum χ A.dualK (y + A.L * z * (A.dualK * y))) =
        ψ (T * z).trace • Λ (stdColDatum χ A.dualK)) →
      (IsPrimitiveMatrix O T → Λ (stdColDatum χ A.dualK) = 0) → Λ f = 0) → f ∈ P) :
    ∑ r : Matrix b b hχ.ResidueRing,
      hχ.resChar r.det • (fun y : Matrix n b F ↦
        stdColDatum χ A.dualK
          (y + A.L * (V.ϖ.inv • (l r).map Subtype.val) * (A.dualK * y))) ∈ P := by
  classical
  let S (z : Matrix b b F) (y : Matrix n b F) : ℂ :=
    stdColDatum χ A.dualK (y + A.L * z * (A.dualK * y))
  change ∑ r, hχ.resChar r.det • S (V.ϖ.inv • (l r).map Subtype.val) ∈ P
  -- `x ↦ ψ (ϖ⁻¹ x)` descends to a primitive character `φ` of the residue ring.
  obtain ⟨φ, hφ, hφπ⟩ :
      ∃ φ : AddChar hχ.ResidueRing ℂ,
        φ.IsPrimitive ∧ ∀ x : V.O, φ (hχ.reduction x) = ψ (V.ϖ⁻¹.val * x) :=
    exists_primitive_residue_addChar hχ.reduction_surjective_and_eq_zero_iff hψ.right
  refine h_kill _ (sum_mem fun r _ ↦ M.smul_mem _ (h_shear_mem _)) ?_
  intro T Λ (hΛ : ∀ z : Matrix b b F, Λ (S z) = ψ (T * z).trace • Λ (stdColDatum χ A.dualK))
    h_unit
  by_contra h_ne
  obtain ⟨h_sum, h_std⟩ :
      ∑ r, hχ.resChar r.det * ψ (↑V.ϖ⁻¹ * (T * (l r).map Subtype.val).trace) ≠ 0 ∧
        Λ (stdColDatum χ A.dualK) ≠ 0 := by
    simpa [hΛ, ← mul_assoc, ← sum_mul] using h_ne
  -- `T` is integral, because `S z` is the standard datum itself for integral `z`.
  have hT : IsIntMatrix O T := by
    refine fun i j ↦ (hψ.2 (T i j)).1 fun a ha ↦ ?_
    have h_single : IsIntMatrix O (single j i a) := fun _ _ ↦ by simp [single_apply, ite_mem, ha]
    simpa [S, A.stdColDatum_shear_of_isIntMatrix h_single, h_std, trace_mul_single] using
      hΛ (single j i a)
  obtain ⟨T₀, rfl⟩ := hT.exists_integral_lift
  -- `T` is not unimodular, so the Gauss sum of index `T` is zero.
  have h_det : hχ.resChar (T₀.map hχ.reduction).det = 0 := by
    rw [← invOnUnits_det_eq_resChar_det, invOnUnits,
      ite_eq_right fun h ↦ h_std (h_unit (isPrimitiveMatrix_iff_int_and_unit_det.2 ⟨hT, h⟩))]
  exact h_sum (sum_mul_addChar_lift_eq_zero hχ.isPrimitive_resChar_and_invOnUnits_eq.left hφ hφπ
    hl h_det)

/-- Let `S z` be the sheared datum `y ↦ stdColDatum χ A.dualK (y + A.L * z * (A.dualK * y))`. At
`-ϖ⁻¹ • y`, every nonzero term `hχ.resChar r.det * S (ϖ⁻¹ • l_r) (-ϖ⁻¹ • y)` of the Gauss-sum
average equals `stdColDatum χ A.dualL y`: solving the sheared argument for `y` reduces the identity
to `IntegralFrame.stdColDatum_mul_sub_smul`. -/
private lemma IntegralFrame.resChar_smul_shear_eq_stdColDatum (A : IntegralFrame F n m b)
    {r : Matrix b b hχ.ResidueRing} {l_r : Matrix b b V.O} (hl : l_r.map hχ.reduction = r)
    (y : Matrix n b F)
    (hr : hχ.resChar r.det * stdColDatum χ A.dualK
      ((-V.ϖ⁻¹ • (1 : GL n F)).val * y +
        A.L * (V.ϖ.inv • l_r.map Subtype.val) *
          (A.dualK * ((-V.ϖ⁻¹ • (1 : GL n F)).val * y))) ≠ 0) :
    hχ.resChar r.det * stdColDatum χ A.dualK
      ((-V.ϖ⁻¹ • (1 : GL n F)).val * y +
        A.L * (V.ϖ.inv • l_r.map Subtype.val) *
          (A.dualK * ((-V.ϖ⁻¹ • (1 : GL n F)).val * y))) = stdColDatum χ A.dualL y := by
  classical
  let g : GL n F := -V.ϖ⁻¹ • 1
  let x : Matrix n b F :=
    g.val * y + A.L * (V.ϖ.inv • l_r.map Subtype.val) * (A.dualK * (g.val * y))
  have hx_int : IsIntMatrix O x := (ite_ne_right_iff.1 (right_ne_zero_of_mul hr)).1
  -- `A.dualK * x = A.dualK * (g * y)` as `A.dualK * A.L = 0`; solve the definition of `x` for `y`.
  have hy : y = A.L * (l_r.map Subtype.val * (A.dualK * x)) - V.ϖ.val • x := by
    simp [x, g, ← Matrix.mul_assoc, A.blockRelations.dualK_mul_L, Units.smul_def, smul_smul,
      Matrix.mul_add]
  calc hχ.resChar r.det * stdColDatum χ A.dualK x
    _ = stdColDatum χ A.dualL y := by rw [hy, A.stdColDatum_mul_sub_smul l_r hx_int, hl]

/-- Let χ be tame, let ψ have conductor O, and let P be a GL_n(F)-stable space of locally constant,
compactly supported functions on n × b matrices that vanish outside a set U. The standard datum of
K' is the function S₀(y) = χ⁻¹(det K' y) at integral y with det K' y a unit of O, 0 elsewhere, and S
z is its shear y ↦ S₀(y + L z K' y), with L a block of the integral frame A and K' a block of its
inverse. Let M be a space of functions that contains all S z (`h_shear_mem`). Suppose that P
contains every f ∈ M with Λ f = 0 for all matrices T and functionals Λ such that Λ(S z) = ψ(tr T z)
Λ(S₀) for all z, and Λ(S₀) = 0 in case T is primitive, that is, integral with an integral left
inverse; for the square matrix T this means T ∈ GL_b(O) (`h_kill`). Then P contains every locally
constant Ψ that has a matched function Φ for χ over O. -/
lemma IntegralFrame.match_mem_of_isPrimitiveMatrix_vanishing
    (hP_stable : ∀ g : GL n F, ∀ f ∈ P, (fun y : Matrix n b F ↦ f (g.val * y)) ∈ P)
    (hP_le : P ≤ schwartzBruhat U) (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched V.O e χ Φ Ψ)
    (A : IntegralFrame F n m b) {ψ : AddChar F ℂ} {M : Submodule ℂ (Matrix n b F → ℂ)}
    (hψ : HasIntegralConductor ψ)
    (h_shear_mem : ∀ z : Matrix b b F,
      (fun y : Matrix n b F ↦ stdColDatum χ A.dualK (y + A.L * z * (A.dualK * y))) ∈ M)
    (h_kill : ∀ f ∈ M, (∀ (T : Matrix b b F) (Λ : (Matrix n b F → ℂ) →ₗ[ℂ] ℂ),
      (∀ z : Matrix b b F, Λ (fun y : Matrix n b F ↦
        stdColDatum χ A.dualK (y + A.L * z * (A.dualK * y))) =
        ψ (T * z).trace • Λ (stdColDatum χ A.dualK)) →
      (IsPrimitiveMatrix O T → Λ (stdColDatum χ A.dualK) = 0) → Λ f = 0) → f ∈ P) :
    Ψ ∈ P := by
  classical
  -- Sum the `S z` over `z = ϖ⁻¹ r`, `r` a matrix over the residue ring (lifted to `O`), against
  -- `hχ.resChar r.det`. The functionals `Λ` kill this sum (a Gauss sum that vanishes off the
  -- units), so it lies in `P`. Its value at `-ϖ⁻¹ • y` is `stdColDatum χ A.dualL y` times the
  -- number of terms that do not vanish there; that number is not zero for `y = A.L - ϖ • A.K`, so
  -- `match_mem_of_stdColDatum` applies.
  let S (z : Matrix b b F) (y : Matrix n b F) : ℂ :=
    stdColDatum χ A.dualK (y + A.L * z * (A.dualK * y))
  -- `hχ.reduction : O → R` is the residue map, and `hχ.resChar ∘ hχ.reduction` is `χ⁻¹` on units
  -- and zero elsewhere.
  let R : Type := hχ.ResidueRing
  let π : V.O →+* R := hχ.reduction
  have h_surj : Surjective π := hχ.reduction_surjective_and_eq_zero_iff.left
  let : Fintype R := Fintype.ofFinite R
  obtain ⟨hL', -, hK, hL, -, -, hK'K, -, hL'K, -, -, -, hK'L, -, hL'L⟩ := A.blockRelations
  -- `l r` is a lift of `r` to `O`, with `l 1 = 1`.
  let l (r : Matrix b b R) : Matrix b b V.O := if r = 1 then 1 else r.map (surjInv h_surj)
  have hl (r : Matrix b b R) : (l r).map π = r := by
    ext i j
    by_cases hr : r = 1 <;> simp [l, hr, Matrix.one_apply, surjInv_eq h_surj]
  let f (r : Matrix b b R) : Matrix n b F → ℂ :=
    hχ.resChar r.det • S (V.ϖ.inv • (l r).map Subtype.val)
  have h_avg : ∑ r, f r ∈ P := A.sum_resChar_smul_shear_mem hl hψ h_shear_mem h_kill
  let g : GL n F := -V.ϖ⁻¹ • 1
  -- The sum translated by `g` is a multiple of `stdColDatum χ A.dualL`, non-zero at
  -- `A.L - ϖ • A.K`.
  have h_ne_one : f 1 (g.val * (A.L - V.ϖ.val • A.K)) ≠ 0 := by
    -- the term `r = 1` is `stdColDatum χ A.dualK A.K = 1` there
    simp [f, g, l, ← Units.smul_def, S, invOnUnits, hK, hK'K, hK'L, stdColDatum,
      Matrix.mul_add, Matrix.mul_sub]
  have h_translated := hP_stable g _ h_avg
  have h_translated_sb := hP_le h_translated
  refine match_mem_of_stdColDatum hP_stable hΨ hΦΨ h_translated
    h_translated_sb.1 h_translated_sb.2.1 (hL.sub (hK.smul ϖ_mem)) hL'
    (by simp [hL'K, hL'L, Matrix.mul_sub]) (fun y ↦ #{r | f r (g.val * y) ≠ 0}) (fun y ↦ ?_)
    (card_ne_zero.2 ⟨1, by simpa using h_ne_one⟩)
  rw [Finset.sum_apply, ← sum_filter_ne_zero]
  refine sum_eq_card_nsmul fun r hr ↦ ?_
  exact A.resChar_smul_shear_eq_stdColDatum (hl r) y (mem_filter.1 hr).2

end New.Exchange

/-!
## Vanishing of an equivariant lift on the data with a matched function

`New.Exchange.IsEquivariantLift` says that `𝒟` maps local data at the places `𝔠.ramifiedPlaces`
equivariantly to automorphic functions. `New.Space.Splitting.centerCoeff` is the Fourier coefficient
along the centre of the unipotent radical of the parabolic subgroup attached to a splitting
`New.Space.Splitting`. The standard datum of the frame of a splitting `D` is `New.stdColDatum` of
the dual block `dualL` of `adaptedFrame 𝔠.readsAt D`.
-/

section StandardCoefficients

open Matrix Prod New Exchange SemilocalField G Space Splitting Gf RingHom WeilData

variable {E : Type} [Field E] [CMType E] [H : WeilData E] {n a b m : Type} [Fintype n]
  [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype m]
  [DecidableEq m] {s : n → ℤˣ} {t : a → ℤˣ} {r : m → ℤˣ} {μ : NumberField.InfinitePlace E → ℤ}
  {𝔠 : SplitTameChar E μ} {X : Space E m r} {W₁ : Space E n s} {W : Space E a t}
  {M : Submodule ℂ (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ)}
  {𝒟 : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] G E r → ℂ}

/-- For a splitting `D : X.Splitting W₁ b`, an automorphic function `φ : G E r → ℂ`, and a point
`x : G E r`, if the center Fourier coefficient `D.centerCoeff T φ x` vanishes for every
skew-hermitian rational matrix `T : Matrix b b E` (`Tᴴ = -T`), then `φ x = 0`. -/
private lemma eq_zero_of_forall_centerCoeff_eq_zero (D : X.Splitting W₁ b) {φ : G E r → ℂ}
    (hφ : Continuous φ ∧ X.Γ.FixesLeft φ) (x : G E r)
    (h_coeff : ∀ T : Matrix b b E, Tᴴ = -T → D.centerCoeff T φ x = 0) :
    φ x = 0 := by
  suffices h_centre : φ (D.radicalCenter 0 * x) = 0 by simpa using h_centre
  refine IsDualFamily.eq_zero_of_quotMean_mul_eq_zero
    (D.isContPeriodic_radicalCentre hφ x) (fun T h_per ↦ ?_) 0
  -- Hermitian matrices are periods of `D.radicalCenter`, so only skew-hermitian `T` are to be
  -- tested.
  have hT : Tᴴ + T = 0 := by
    refine isDualFamily_ratMatrices.eq_zero_of_forall_eq_one _ fun Z ↦ ?_
    have h_period (y : Matrix b b (𝔸 E)) : D.radicalCenter (y + (Zᴴ + Z)) = D.radicalCenter y :=
      ext_adeleMatrix (by simp [add_sub_add_comm])
    have h_one : (stdAddChar E (T.map toAdele * (Zᴴ + Z)).trace : ℂ) = 1 :=
      h_per (Zᴴ + Z) 1 (by simp [h_period])
    simpa [↓isDualFamily_ratMatrices.add_left, ↓isDualFamily_ratMatrices.add_right,
      ← stdAddChar_inv_two_mul_add_star (trace _), ← trace_conjTranspose, add_comm,
      Z.trace_mul_comm, Zᴴ.trace_mul_comm] using h_one
  exact h_coeff T (eq_neg_of_add_eq_zero_left hT)

/-- Let `𝒟` be an equivariant lift on `M`: a linear map from functions of `m × b` matrices over the
completions at the ramified places `S = 𝔠.ramifiedPlaces` of the character `𝔠` to functions on
`U(X)` which, on the space `M` of locally constant compactly supported such functions, has
automorphic values, turns translation by the group at `S` into right translation up to a character
of the determinant, and has values right invariant under the standard level away from `S`. Let `D`
split `X` as `W₁` plus hyperbolic planes along `b` lines and be adapted (its adelic frame is
orthonormal at infinity and integral at the finite places; `adaptedFrame 𝔠.readsAt D` is this frame
read in the completions at `S`). Let `O` be the product of the rings of integers at `S`, and let
`Ψ₀ ∈ M` be the standard datum of the dual block `dualL` of that frame, the function
`y ↦ χ⁻¹(det (dualL y))` at integral `y` where this determinant is a unit, 0 elsewhere, with
`χ = 𝔠.semilocalChar`. Suppose that the Fourier coefficient `D.centerCoeff T` of `𝒟 Ψ₀` along the
centre of the unipotent radical of the parabolic of `D`, at a skew-hermitian index `T`, vanishes at
every point `(1, g)`, with `g` trivial at `S`, whenever `(invDifferentIdele E)⁻¹ • T` lies in
`GL_b(O)` at `S`. Then `𝒟` kills every locally constant datum `Ψ` that has a matched function
`Φ`. -/
lemma New.Exchange.IsEquivariantLift.apply_eq_zero_of_centreCoeff_eq_zero
    (h_lift : IsEquivariantLift 𝔠 X M 𝒟) (D : X.Splitting W₁ b) [IsBaseAdapted D]
    (h_frame : stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL ∈ M)
    {p : Type} [Fintype p] {σ : b ⊕ p ≃ m} {Φ : Matrix p m (LocProd 𝔠.ramifiedPlaces) → ℂ}
    {Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched O σ 𝔠.semilocalChar Φ Ψ)
    (h_coeff : ∀ T : Matrix b b E, Tᴴ = -T →
      IsPrimitiveMatrix O (((invDifferentIdele E)⁻¹.val • T.map toAdele).map (componentsAt 𝔠)) →
      ∀ g ∈ Gf.trivialOn m 𝔠.ramifiedPlaces,
        D.centerCoeff T (𝒟 (stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL)) (1, g) =
          0) :
    𝒟 Ψ = 0 := by
  -- Apply `IntegralFrame.match_mem_of_isPrimitiveMatrix_vanishing` to `M ⊓ ker 𝒟`. Its functionals
  -- are the coefficients: `Λ T x` agrees on `M` with the `T`-th coefficient of `𝒟` at `x`, and a
  -- shear along the frame at `x` multiplies it by a value of the additive character.
  choose Λ hΛ using h_lift.exists_linear_centreCoeff D
  let Ψ₀ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ :=
    stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL
  let τ (T : Matrix b b E) : Matrix b b (LocProd 𝔠.ramifiedPlaces) :=
    ((invDifferentIdele E)⁻¹.val • T.map toAdele).map (componentsAt 𝔠)
  have hΛ_eq (T : Matrix b b E) (x : G E r) {f : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hf : f ∈ M) :
      Λ T x f = D.centerCoeff T (𝒟 f) x := (hΛ T x f hf).1
  have hΛ_shear (T : Matrix b b E) (x : G E r) (w : Matrix b b (LocProd 𝔠.ramifiedPlaces)) :
      let Ψ' (y : Matrix m b (LocProd 𝔠.ramifiedPlaces)) : ℂ :=
        Ψ₀ (y + (x⁻¹.adeleMatrix * D.kAdelic).map
        (componentsAt 𝔠) * w * ((D.lCoord * x.adeleMatrix).map (componentsAt 𝔠) * y))
      Ψ' ∈ M ∧ Λ T x Ψ' = 𝔠.readsAt.ψ (τ T * w).trace • Λ T x Ψ₀ := (hΛ T x _ h_frame).2 w
  refine ((adaptedFrame 𝔠.readsAt D.symm).match_mem_of_isPrimitiveMatrix_vanishing
    h_lift.comp_mul_mem_ker (fun _ hf ↦ h_lift.le_schwartzBruhat hf.1) hΨ hΦΨ
    𝔠.readsAt.hasIntegralConductor_psi (M := M) (fun w ↦ ?_) (fun f hf h_kill ↦ ⟨hf, ?_⟩)).2
  · -- The shears of the standard datum lie in `M`. The frame of `D.symm` is that of `D` with its
    -- two isotropic parts exchanged.
    simpa [Ψ₀] using! (hΛ_shear 0 1 w).1
  -- By weak approximation it suffices that `𝒟 f` vanishes at `(1, g)`, `g` trivial at
  -- `𝔠.ramifiedPlaces`, and for that, that its coefficients vanish there.
  obtain ⟨h_cont, h_left⟩ := h_lift.isAutFunction hf
  refine funext ((X.weak_approximation 𝔠.ramifiedPlaces.finite_toSet).eq (fun ⟨γ, g, hg⟩ ↦ ?_)
    h_cont)
  rw [h_left γ.val γ.property]
  refine eq_zero_of_forall_centerCoeff_eq_zero D ⟨h_cont, h_left⟩ (1, g) fun T hT ↦ ?_
  refine (hΛ_eq T _ hf).symm.trans (h_kill (τ T) _ (fun w ↦ ?_) fun hP ↦ ?_)
  · -- `(1, g)` is `1` at `𝔠.ramifiedPlaces`, so the frame there is that of `D`.
    have h_components (x : G E r) :
        (adeleMatrix x).map (componentsAt 𝔠) = (atPlaces 𝔠.ramifiedPlaces x.2).val := rfl
    simpa [Ψ₀, atPlaces_eq_one_of_mem_trivialOn hg, h_components] using! (hΛ_shear T (1, g) w).2
  · exact (hΛ_eq T _ h_frame).trans (h_coeff T hT hP g hg)

omit H in
variable (𝔠) in
/-- Let `e` be the idempotent adele `idemAdele S.conjClosure`, which is `1` on `S` and its
conjugate and `0` elsewhere. Suppose `S` and its conjugate cover all finite places
outside `𝔠.ramifiedPlaces` and its conjugate. If `P` is integral on `S` and its conjugate, and
the hermitian `Q` is integral on `𝔠.ramifiedPlaces`, then `e • P + (1 - e) • Q` has integral
finite part. -/
lemma New.Exchange.SplitTameChar.isIntMatrix_glue_hermitian {ι : Type*}
    {S : Set (FinPlace E)} (hS : (𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ ⊆ S.conjClosure)
    {P Q : Matrix ι ι (𝔸 E)} (hQ : Qᴴ = Q) (P_int : IsIntMatrix (closureIntegers S) P)
    (Q_int : IsIntMatrix O (Q.map (componentsAt 𝔠))) :
    let e : 𝔸 E := idemAdele S.conjClosure
    IsIntMatrix (Ô E) ((e • P + (1 - e) • Q).map Prod.snd) := by
  intro e i j
  -- at a place conjugate to one of `𝔠.ramifiedPlaces`, the entry `Q i j` is the conjugate of
  -- `Q j i`
  have entry_int (v : FinPlace E)
      (hv : v ∉ S.conjClosure) :
      Valued.v ((Q i j).snd v) ≤ 1 := by
    obtain hv | hv : v ∈ 𝔠.ramifiedPlaces ∨ star v ∈ 𝔠.ramifiedPlaces :=
      Set.notMem_compl_iff.1 fun h ↦ hv (hS h)
    · exact Q_int i j ⟨v, hv⟩ trivial
    · rw [← hQ]
      exact (v_star_apply ..).trans_le (Q_int j i ⟨star v, hv⟩ trivial)
  exact add_mem (P_int i j)
    (by simpa [e, ← idem_compl, idem_mul_mem_Ô, or_iff_not_imp_left] using entry_int)

/-- The pairs `(T, q)` of an index `T` and a point `q` of `GL_b(𝔸)` at which vanishing at self-dual
lattices is tested, for a hermitian space `V'` over the CM field `E` with form `V'.J`, signs `t'`
and adelic frame `V'.x`. Either (a) `T = V'.J` and `q = scaleIdele E • V'.x * Y` (`scaleIdele E` is
the idele of `WeilData E` that makes `Ô` self-dual), where the finite part of `Y` times some
`k ∈ GL_b(Ô)` is unitary for the form `1` (`U 1`), so that the columns of `V'.x * Y` span a lattice
that is self-dual for `T`; or (b) `T` is invertible and not of the form `aᴴ diag(t') a` at some
infinite place, and `q` is arbitrary. -/
def New.Exchange.IsSelfDualTestPair {t' : b → ℤˣ} (V' : Space E b t') (T : Matrix b b E)
    (q : GL b (𝔸 E)) : Prop :=
  (∃ Y : GL b (𝔸 E), ∃ k ∈ intGL b (Ô E),
    scaleIdele E • V'.x * Y = q ∧
      Y.map (RingHom.snd (NumberField.InfinitePlace E → ℂ) (𝔸f E)) * k ∈ U 1 ∧ V'.J = T) ∨
  IsUnit T ∧ ¬RepresentedBy t' (T.map toAdele)

/-- Let `D` be a splitting of the space `X` (indices `m`, signs `r`) as `W₁` (indices `n`, signs
`s`) plus hyperbolic planes along `b` lines. A function `f` on `U(X)` vanishes at self-dual lattices
if its Fourier coefficient along the centre of the unipotent radical of the parabolic of `D`, at the
index `j • T` (`j` is the fixed skew element of `WeilData E`), vanishes at each point
`D.radicalElement c z * D.levi (q, g)` of that parabolic (a radical element times the Levi element
of `q ∈ GL_b(𝔸)` and `g ∈ U(W₁)`) for which `(T, q)` is a test pair for `V'`
(`IsSelfDualTestPair`). -/
def New.Space.Splitting.VanishesAtSelfDual
    (D : X.Splitting W₁ b) {t' : b → ℤˣ} (V' : Space E b t') (f : G E r → ℂ) : Prop :=
  ∀ (T : Matrix b b E) (c : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (q : GL b (𝔸 E))
      (g : G E s),
    IsSelfDualTestPair V' T q → D.centerCoeff (H.j • T) f (D.radicalElement c z * D.levi (q, g)) = 0

/-- Let `D` be a splitting of `X` over `W₁` along `b` lines, let `j` be the fixed skew element of
`WeilData E` and `scaleIdele E` its idele that makes `Ô` self-dual. Let `f` be an automorphic
function that vanishes at self-dual lattices, tested on the pairs of a hermitian space `V'` with
Gram matrix `V'.J`, adelic frame `V'.x` and signs `t'`: its Fourier coefficient `D.centerCoeff`
along the centre of the unipotent radical, at the index `j • T`, vanishes at the points
`D.radicalElement c z * D.levi (q, g)` if (a) `T = V'.J` and `q = scaleIdele E • V'.x * Y`, where
the finite part of `Y` times some `k ∈ GL_b(Ô)` is unitary, or (b) `T` is invertible and at some
infinite place not of the form `aᴴ diag(t') a`. Let `det β ≠ 0`, and let the columns of `q * k`,
with `k ∈ GL_b(Ô)`, be orthonormal for `β` at the finite places. Then the coefficient at `j • β`
vanishes at `D.radicalElement l z * D.levi (scaleIdele E • q, g)`. -/
lemma New.Space.Splitting.centreCoeff_eq_zero_of_orthonormal (D : X.Splitting W₁ b)
    {t' : b → ℤˣ} (V' : Space E b t') {f : G E r → ℂ} (h_aut : IsAutFunction X f)
    (h_van : D.VanishesAtSelfDual V' f) {β : Matrix b b E} (hdet : β.det ≠ 0) {q : GL b (𝔸 E)}
    {k : GL b (𝔸f E)} (k_int : k ∈ intGL b (Ô E))
    (h_orth : k.valᴴ * ((q.valᴴ * (β.map toAdele * q.val)).map Prod.snd * k.val) = 1)
    (l : Matrix n b (𝔸 E)) (z : Matrix b b (𝔸 E)) (g : G E s) :
    D.centerCoeff (H.j • β) f (D.radicalElement l z * D.levi (scaleIdele E • q, g)) = 0 := by
  have hβ : IsUnit β := by simpa [isUnit_iff_isUnit_det] using hdet
  obtain h_real | h_real := em' (RepresentedBy t' (β.map toAdele))
  · -- case (b) of a test pair
    exact h_van _ _ _ _ _ (.inr ⟨hβ, h_real⟩)
  -- Now `β` has frames of signs `t'` at infinity and the orthonormal frame `q * k` at the finite
  -- places. By Landherr's theorem `β = cᴴ * V'.J * c` for a rational `c`, and the adelic frame of
  -- `β` is `c⁻¹ * V'.x * w` with `w` unitary (`hw`).
  choose a ha using h_real
  have a_unit (v : NumberField.InfinitePlace E) : IsUnit (a v) :=
    isUnit_of_mul_isUnit_right ((ha v).substr (hβ.map (mapMatrix _)))
  have h_infinite (v : NumberField.InfinitePlace E) :
      ((a_unit v).unit⁻¹).valᴴ * atRealPlace (β.map toAdele) v * ((a_unit v).unit⁻¹).val =
        signMatrix t' := gram_inv_of_gram_eq (ha v)
  have h_finite : (q.map (.snd ..) * k).valᴴ * β.map (↑) * (q.map (.snd ..) * k).val = 1 := by
    simpa [← coe_snd, mul_assoc] using! h_orth
  obtain ⟨c, w, rfl : _ = β, hw, -⟩ :=
    V'.exists_x_eq_and_ratEmbed_conj_eq ⟨β, _, gram_mkAdelicGL h_infinite h_finite⟩
  -- Move `c` from the index to the point (`centreCoeff_rat_mul` for the rational point
  -- `D.levi (c, 1)`), then commute that point past the radical: the new Levi part is
  -- `scaleIdele E • (c * q)`.
  rw [← smul_mul, ← mul_smul_comm,
    ← centreCoeff_rat_mul _ h_aut _ (levi_mem_Gamma _ _ (one_mem _)) _ (actsOnFrame_levi ..),
    ← mul_assoc, levi_conj_radicalElement, mul_assoc, ← map_mul]
  refine h_van _ _ _ _ _
    (.inl ⟨V'.x⁻¹ * (c.map toAdele * q), k, k_int, Units.ext (by simp), ?_, rfl⟩)
  -- The finite part of `V'.x⁻¹ * c * q * k` is that of the unitary point `w`, which is in `U 1`.
  have h_snd := congrArg (GeneralLinearGroup.map (.snd _ (𝔸f E))) (inv_mul_eq_of_eq_mul hw)
  convert w.2.property
  simpa [mul_assoc] using! h_snd

/-- Let `𝒟` be an equivariant lift on `M` and let `ν ∈ U(X)` have matrix `1 + e u c - ē N`, with
`c u = 0`, `e` the idempotent of `𝔠.ramifiedPlaces` and `N` any matrix, so that `ν` is `1 + u c` at
`𝔠.ramifiedPlaces`. Let `A` split one isotropic line off `X`, leaving `W₀`, let `B` split `b` planes
off `W₀`, leaving `W`, and let `D` split `X` over `W₁`. For `Ψ ∈ M`, let `Ψ' y = Ψ (g y)`, with `g`
the component of `x⁻¹ ν x` at `𝔠.ramifiedPlaces`. Then `Ψ' ∈ M`, and the partial mean of `𝒟 Ψ'` at
`x` equals that of `𝒟 Ψ` at `ν⁻¹ x`. -/
lemma New.Exchange.IsEquivariantLift.partialMean_shear
    (h_lift : IsEquivariantLift 𝔠 X M 𝒟) {W₀ : Space E ((b ⊕ b) ⊕ a) (hyperbolicSigns b ⊕ᵥ t)}
    (A : X.Splitting W₀ Unit) (B : W₀.Splitting W b) (D : X.Splitting W₁ b) (T : Matrix b b E)
    {Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ} (hΨ : Ψ ∈ M) {ν : G E r}
    {u : Matrix m Unit (𝔸 E)} {c : Matrix Unit m (𝔸 E)} {N : Matrix m m (𝔸 E)}
    (hν : ν.adeleMatrix = 1 + ((idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • (u * c) -
      star (idemAdele 𝔠.ramifiedPlaces : 𝔸 E) • N))
    (hc : c * u = 0) (x : G E r) :
    let Ψ' (y : Matrix m b (LocProd 𝔠.ramifiedPlaces)) : ℂ :=
      Ψ (y + (x⁻¹.adeleMatrix * u).map (componentsAt 𝔠) *
        ((c * x.adeleMatrix).map (componentsAt 𝔠) * y))
    Ψ' ∈ M ∧ A.partialMean B D T (𝒟 Ψ') x = A.partialMean B D T (𝒟 Ψ) (ν⁻¹ * x) := by
  intro Ψ'
  obtain ⟨h_mem, h_shift⟩ : Ψ' ∈ M ∧ ∀ y : G E r, 𝒟 Ψ' (y * x) = 𝒟 Ψ (y * (ν⁻¹ * x)) :=
    h_lift.apply_shear hΨ hν hc x
  exact ⟨h_mem, by simp only [partialMean, centerCoeff, ← mul_assoc, h_shift]⟩

/-- Let `𝒟` be an equivariant lift on `M`. Let `A` split one isotropic line off `X`, `B` split `b`
planes off what remains and `D` split `X` over `W₁`, and let the adelic isotropic frame `kAdelic` of
`D` be the image under the embedding `A.iAdelic` of that of `B`. At each point `x`, the map
`Ψ ↦ A.partialMean B D T (𝒟 Ψ) x` on `M` is the restriction of a linear form `L`, and `L` is
invariant on `M` under composition with `y ↦ y + u w l y` for all rows `w`. Here `u` and `l` are the
components at the ramified places of `x⁻¹ A.kAdelic` (the isotropic vector of `A`) and of
`D.lCoord x`. -/
lemma New.Exchange.IsEquivariantLift.exists_linear_partialMean
    (h_lift : IsEquivariantLift 𝔠 X M 𝒟) {W₀ : Space E ((b ⊕ b) ⊕ a) (hyperbolicSigns b ⊕ᵥ t)}
    {A : X.Splitting W₀ Unit} {B : W₀.Splitting W b} {D : X.Splitting W₁ b}
    (hD : D.kAdelic = A.iAdelic * B.kAdelic) (T : Matrix b b E) (x : G E r) :
    ∃ L : (Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) →ₗ[ℂ] ℂ, ∀ Ψ ∈ M,
      L Ψ = A.partialMean B D T (𝒟 Ψ) x ∧
      ∀ w : Matrix Unit b (LocProd 𝔠.ramifiedPlaces),
        L (fun y : Matrix m b (LocProd 𝔠.ramifiedPlaces) ↦
          Ψ (y + (x⁻¹.adeleMatrix * A.kAdelic).map (componentsAt 𝔠) *
            (w * ((D.lCoord * x.adeleMatrix).map (componentsAt 𝔠) * y)))) = L Ψ := by
  let e : 𝔸 E := idemAdele 𝔠.ramifiedPlaces
  have h_coord : D.lCoord = B.lCoord * A.iCoord := lCoord_eq_lCoord_mul_iCoord hD
  -- The shift `ν N = A.symm.lineShift B (e • N)` induces the shear on the datum and fixes the
  -- partial mean.
  have hν (N : Matrix Unit b (𝔸 E)) :
      (A.symm.lineShift B (e • N)).adeleMatrix =
        1 + (e • (A.kAdelic * (N * D.lCoord)) - star e • (D.kAdelic * (Nᴴ * A.lCoord))) := by
    simp only [adeleMatrix_lineShift, hD, h_coord, Matrix.mul_smul, Matrix.smul_mul,
      conjTranspose_smul, Matrix.mul_assoc]
    rfl
  obtain ⟨L, hL⟩ := h_lift.exists_linear_shear (A.partialMean B D T) x
    (fun hf hg ↦ partialMean_add hD hf hg x)
    (fun c _ ↦ by simp [partialMean, centerCoeff, mul_left_comm])
    (fun h ↦ by simp only [partialMean, centerCoeff, ← mul_assoc, h])
    A.kAdelic D.lCoord (by simp [h_coord, Matrix.mul_assoc]) (fun N ↦ A.symm.lineShift B (e • N))
    (fun N ↦ D.kAdelic * (Nᴴ * A.lCoord)) hν (fun _ ↦ 1)
    (fun hf N ↦ by
      rw [one_smul, ← partialMean_lineShift_symm_mul hD hf (e • N) (_ * x), mul_inv_cancel_left])
  exact ⟨L, fun Ψ hΨ ↦ ⟨(hL Ψ hΨ).1, fun w ↦ by simpa using ((hL Ψ hΨ).2 w).2⟩⟩

open scoped Pointwise in
/-- Let `g` fix the frame of the adapted splitting `D` at all places outside `S`, the set of finite
places outside `𝔠.ramifiedPlaces` and its conjugate, and let `ν` have matrix `1 + u c` at
`𝔠.ramifiedPlaces`, where `u` is the isotropic vector of `A`. Suppose that
`D.lCoord = (removePlanes b W).lCoord * A.iCoord` (`h_coord`). Then the dual block of the frame
`D` read at the ramified places is the components there of `D.lCoord * (ν * g)`. -/
private lemma dualL_adaptedFrame_eq_map_lCoord_mul (D : X.Splitting W₁ b) [IsBaseAdapted D]
    (A : X.Splitting (hyperbolicSum b W) Unit)
    (hA : D.kAdelic = A.iAdelic * (removePlanes b W).kAdelic)
    (h_coord : D.lCoord = (removePlanes b W).lCoord * A.iCoord)
    {S : Set (FinPlace E)} (hS : S = (𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ)
    {g ν : G E r} (hg : g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure))
    {c : Matrix Unit m (𝔸 E)} {N : Matrix m m (𝔸 E)}
    (hν : ν.adeleMatrix =
      1 + (star (idemAdele (star (𝔠.ramifiedPlaces : Set (FinPlace E))) : 𝔸 E) •
        (A.kAdelic * c :) - (idemAdele (star (𝔠.ramifiedPlaces : Set (FinPlace E))) : 𝔸 E) • N)) :
    (adaptedFrame 𝔠.readsAt D).dualL =
      (D.lCoord * (ν * g).adeleMatrix).map (componentsAt 𝔠) := by
  let e : 𝔸 E := idemAdele S.conjClosure
  have lCoord_g : (1 - e) • D.lCoord = (1 - e) • (D.lCoord * g.adeleMatrix) := by
    -- conjugate-transpose `g * (1 - e) • k = (1 - e) • k` and use that `g` is unitary
    have h_conj : (g.adeleMatrix * (1 - e) • D.kAdelic)ᴴ * (stdForm E r * g.adeleMatrix) =
        ((1 - e) • D.kAdelic)ᴴ * (stdForm E r * g.adeleMatrix) := by
      rw [mem_frameStabilizer.1 hg]
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g.adeleMatrixᴴ,
      conjTranspose_adeleMatrix_mul_stdForm_mul_adeleMatrix] at h_conj
    simpa only [e, conjTranspose_smul, star_sub, star_one, star_idemAdele_conjClosure,
      Matrix.smul_mul,
      ← Matrix.mul_assoc, lCoord] using h_conj
  rw [h_coord]
  funext i j ⟨u, hu⟩
  have h_entry : (D.lCoord i j).2 u = ((D.lCoord * g.adeleMatrix) i j).2 u := by
    simpa [e, hS, 𝔠.star_notMem, hu] using congrArg (fun Y ↦ (Y i j).2 u) lCoord_g
  -- at `u` the matrix of `ν` is `1 + A.kAdelic * c`, and `A.iCoord * A.kAdelic = 0`
  simpa [lCoord.eq_1 D, componentsAt, adaptedFrame, 𝔠.star_notMem, hu, hν, hA,
    Matrix.mul_assoc, add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub] using h_entry

open scoped Pointwise in
/-- Invariance under shears. Let `𝒟` be an equivariant lift on `M` and `f = 𝒟 Ψ₀`, where `Ψ₀ ∈ M` is
the standard datum of the adapted splitting `D` (frame orthonormal at infinity and integral at the
finite places): `y ↦ χ⁻¹(det (dualL y))` on integral `y` with unit determinant, 0 elsewhere, for the
dual block `dualL` of the frame of `D` read at the ramified places and `χ = 𝔠.semilocalChar`. Let
`A` split one isotropic line off `X`, leaving the sum `hyperbolicSum b W` of `b` hyperbolic planes
and `W`, so that the frame of `D` is the image under `A` of the frame of the tautological splitting
`removePlanes b W` of those planes (`hA`). Let `S` be the set of finite places outside
`𝔠.ramifiedPlaces` and its conjugate (`hS`), and let `g` fix the frame of `D` at all places outside
`S`. Then, for every `T`, the partial mean of `f` takes the same value at `g` and `ν * g`, for each
`ν` that is `1 + u c` at `𝔠.ramifiedPlaces` and `1` away from `𝔠.ramifiedPlaces` and its conjugate,
where `u` is the isotropic vector of `A` and `c u = 0`. -/
lemma New.Exchange.IsEquivariantLift.shearInvariant_stdColDatum
    (h_lift : IsEquivariantLift 𝔠 X M 𝒟) (D : X.Splitting W₁ b) [IsBaseAdapted D]
    (h_frame : stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL ∈ M) (T : Matrix b b E)
    (A : X.Splitting (hyperbolicSum b W) Unit)
    (hA : D.kAdelic = A.iAdelic * (removePlanes b W).kAdelic)
    {S : Set (FinPlace E)} (hS : S = (𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ) (g : G E r)
    (hg : g ∈ D.frameStabilizer (1 - idemAdele S.conjClosure)) :
    A.ShearInvariant (removePlanes b W) D T
      (𝒟 (stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL))
      (idemAdele (star (𝔠.ramifiedPlaces : Set (FinPlace E)))) g := by
  -- The partial mean at `ν * g` is a linear form `Λ` in the datum, and `ν` acts on the datum by a
  -- shear. The maps `y ↦ y + k w dualL y` along the line `k` of `A` fix `Λ`, so the shear fixes its
  -- value at `Ψ` (`map_shear_stdColDatum_eq`).
  intro ν c N hc hν
  have h_coord : D.lCoord = (removePlanes b W).lCoord * A.iCoord := lCoord_eq_lCoord_mul_iCoord hA
  -- At `𝔠.ramifiedPlaces`, neither `g` nor `ν` changes the coordinates that the datum reads.
  have L'_eq :
      (adaptedFrame 𝔠.readsAt D).dualL = (D.lCoord * (ν * g).adeleMatrix).map (componentsAt 𝔠) :=
    dualL_adaptedFrame_eq_map_lCoord_mul D A hA h_coord hS hg hν
  let Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ :=
    stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL
  let k : Matrix m Unit (LocProd 𝔠.ramifiedPlaces) :=
    ((ν * g)⁻¹.adeleMatrix * A.kAdelic).map (componentsAt 𝔠)
  let Ψ' (y : Matrix m b (LocProd 𝔠.ramifiedPlaces)) : ℂ :=
    Ψ (y + k * ((c * (ν * g).adeleMatrix).map (componentsAt 𝔠) * y))
  obtain ⟨Λ, hΛ⟩ := h_lift.exists_linear_partialMean hA T (ν * g)
  obtain ⟨Ψ'_mem : Ψ' ∈ M, mean_shear⟩ :=
    h_lift.partialMean_shear A (removePlanes b W) D T h_frame
      (by simpa [Prod.star_def, star_idem] using hν) hc (ν * g)
  have Λ_translate (Φ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ) (hΦ : Φ ∈ M)
      (w : Matrix Unit b (LocProd 𝔠.ramifiedPlaces)) :
      Λ (fun y ↦ Φ (y + k * (w * ((adaptedFrame 𝔠.readsAt D).dualL * y)))) = Λ Φ := by
    simpa only [L'_eq] using (hΛ Φ hΦ).2 w
  obtain ⟨L'_mul_k, c_mul_k⟩ : (adaptedFrame 𝔠.readsAt D).dualL * k = 0 ∧
      (c * (ν * g).adeleMatrix).map (componentsAt 𝔠) * k = 0 := by
    simp [k, L'_eq, h_coord, hc, ← Matrix.map_mul, ← adeleMatrix_mul, ← (adeleMatrix _).mul_assoc,
      Matrix.mul_assoc]
  have Λ_shear : Λ Ψ' = Λ Ψ :=
    map_shear_stdColDatum_eq (adaptedFrame 𝔠.readsAt D).blockRelations.isIntMatrix_dualL L'_mul_k
      c_mul_k
      h_lift.le_schwartzBruhat Λ_translate h_frame Ψ'_mem
  calc A.partialMean (removePlanes b W) D T (𝒟 Ψ) (ν * g)
      = Λ Ψ' := by rw [Λ_shear, (hΛ Ψ h_frame).1]
    _ = A.partialMean (removePlanes b W) D T (𝒟 Ψ') (ν * g) := (hΛ Ψ' Ψ'_mem).1
    _ = A.partialMean (removePlanes b W) D T (𝒟 Ψ) (ν⁻¹ * (ν * g)) := mean_shear
    _ = _ := by rw [inv_mul_cancel_left]

variable (𝔠) in
/-- For a CM field `E` with `WeilData E`, weights `μ : NumberField.InfinitePlace E → ℤ` at the
infinite places, a split tame character `𝔠 : SplitTameChar E μ`, a splitting `D` of a
hermitian space `X` (indices `m`, signs `r`) over `W₁` (indices `n`, signs `s`) along `b` hyperbolic
planes, and a hermitian space `V'` of index `b` and signs `t'`, let `f` be an automorphic function
on `U(X)` that vanishes at self-dual lattices for `V'` (`D.VanishesAtSelfDual V' f`). Let
`T : Matrix b b E` be skew-hermitian (`Tᴴ = -T`) with `T.det ≠ 0` such that
`(invDifferentIdele E)⁻¹ • T` is primitive at `𝔠.ramifiedPlaces`. Write `S` for the complement of
the conjugation closure of `𝔠.ramifiedPlaces`. If a point `x : G E r` acts on the frame of `D` by
`idemAdele S.conjClosure • γ + (1 - idemAdele S.conjClosure) • 1` for a matrix
`γ : Matrix b b (𝔸 E)` whose Gram matrix `siegelBracket T γ` is primitive over
`closureIntegers S`, then the Fourier coefficient `D.centerCoeff T f x` vanishes. -/
private lemma centreCoeff_eq_zero_of_unimodular_on_compl (D : X.Splitting W₁ b)
    {t' : b → ℤˣ} (V' : Space E b t') {f : G E r → ℂ} (h_aut : IsAutFunction X f)
    (h_van : D.VanishesAtSelfDual V' f) {T : Matrix b b E} (hT : Tᴴ = -T) (hdet : T.det ≠ 0)
    (hP : IsPrimitiveMatrix O (((invDifferentIdele E)⁻¹.val • T.map toAdele).map (componentsAt 𝔠)))
    {x : G E r} {γ : Matrix b b (𝔸 E)}
    (hx : D.ActsOnFrame x
      (idemAdele ((𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ).conjClosure • γ +
        (1 - idemAdele ((𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ).conjClosure) • 1))
    (hγ : IsPrimitiveMatrix (closureIntegers (𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ)
      (siegelBracket T γ)) :
    D.centerCoeff T f x = 0 := by
  set S : Set (FinPlace E) := (𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ
  obtain ⟨C_int, C', C'_int, hC'⟩ := hγ
  -- Let `τ` be the normalised index `invDifferentIdele⁻¹ T`, and write `x` as a point
  -- `D.radicalElement l z * D.levi (q₀, g)` of the parabolic.
  let τ : GL b (𝔸 E) :=
    (invDifferentIdele E)⁻¹ • (GeneralLinearGroup.mkOfDetNeZero T hdet).map toAdele
  have hτ : τ.valᴴ = τ := by simp [τ, hT, Units.smul_def, star_invDifferentIdele_inv,
    Matrix.map_neg]
  obtain ⟨l, z, q₀, g, rfl, hq₀, -⟩ := D.exists_eq_radicalElement_mul_levi hx
  -- The Gram matrix `siegelBracket T q₀` is `siegelBracket T γ` on `S` and `τ` off `S`, so it is
  -- unimodular at all finite places.
  let e : 𝔸 E := idemAdele S.conjClosure
  let Q : Matrix b b (𝔸 E) := e • siegelBracket T γ + (1 - e) • τ.val
  have Q_prim : IsPrimitiveMatrix (Ô E) (Q.map snd) := by
    have τ_inv_int := ((isPrimitiveMatrix_iff_mem_intGL (τ.map _)).1 hP).isIntMatrix_inv
    have h_cover : (𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ ⊆ S.conjClosure :=
      fun _ h ↦ Or.inl h
    refine ⟨𝔠.isIntMatrix_glue_hermitian h_cover hτ C_int hP.1, _,
        𝔠.isIntMatrix_glue_hermitian h_cover ?_ C'_int τ_inv_int, ?_⟩
    -- the inverse glues `C'` and `τ⁻¹`: show that `τ⁻¹` is hermitian and compute the product
    · simp [hτ, conjTranspose_nonsing_inv]
    · simp [Q, e, ← coe_snd, ← Matrix.map_mul, sub_mul, hC', mul_add, add_mul, smul_smul, mul_sub]
  have Q_eq : Q = siegelBracket T q₀.val := by
    simp [Q, e, S, hq₀, siegelBracket, τ, mul_comm, smul_smul, Units.smul_def, mul_sub, add_mul,
      mul_add]
  have Q_herm : (Q.map snd)ᴴ = Q.map snd := by
    simp [Q, e, ← conjTranspose_map _ snd_star, siegelBracket, hτ, hT, mul_assoc,
      star_invDifferentIdele_inv, Matrix.map_neg]
  -- a unimodular hermitian matrix over `Ô E` has an integral orthonormal basis `k`
  obtain ⟨k, k_int, h_orth⟩ := exists_orthonormal_Ô ⟨Q_herm, isPrimitiveMatrix_iff.1 Q_prim⟩
  -- With `T = j • β` and `q₀ = scaleIdele • q`, the columns of `q * k` are orthonormal for `β`.
  obtain ⟨β, rfl⟩ : ∃ β : Matrix b b E, H.j • β = T := MulAction.surjective₀ H.j_ne_zero T
  obtain ⟨q, rfl⟩ : ∃ q : GL b (𝔸 E), scaleIdele E • q = q₀ := MulAction.surjective _ q₀
  have δ_eq : (scaleIdele E).1 * (toAdele H.j * star (scaleIdele E).1) = invDifferentIdele E := by
    simp [invDifferentIdele, mul_left_comm, mul_assoc]
  have hβ_det : β.det ≠ 0 := by simpa [j_ne_zero] using hdet
  have h_orth_β : k.valᴴ * ((q.valᴴ * (β.map toAdele * q.val)).map Prod.snd * k.val) = 1 := by
    simpa [Q_eq, siegelBracket, δ_eq, Units.smul_def, map_smul', smul_smul, mul_assoc] using h_orth
  exact D.centreCoeff_eq_zero_of_orthonormal V' h_aut h_van hβ_det k_int h_orth_β l z g

/-- Self-dual lattices suffice. Let `𝒟` be an equivariant lift on `M` (a linear map from data at the
ramified places `S = 𝔠.ramifiedPlaces` to functions on `U(X)`, automorphic and `S`-equivariant on
`M`). Let `D` and `D₁` be adapted splittings of `X` over `W₁` along `b` lines and of `W₁` over `W`
along one line; the extra line `D₁` gives the shears under which the partial means are invariant.
Let `f = 𝒟 Ψ₀` for the standard datum `Ψ₀ ∈ M`: `y ↦ χ⁻¹(det (dualL y))` at integral `y` with unit
determinant, 0 elsewhere, for the dual block `dualL` of the frame of `D` read at `S` and
`χ = 𝔠.semilocalChar`. Suppose that `f` vanishes at self-dual lattices along `D`, tested on the
pairs of the hermitian space `V'` with form `V'.J`. Then `𝒟` maps to zero every locally constant
datum `Ψ` that has a matched function `Φ`. -/
theorem New.Exchange.IsEquivariantLift.apply_eq_zero_of_areMatched
    (h_lift : IsEquivariantLift 𝔠 X M 𝒟) (D : X.Splitting W₁ b) (D₁ : W₁.Splitting W Unit)
    [IsBaseAdapted D] [IsBaseAdapted D₁] {t' : b → ℤˣ} (V' : Space E b t')
    (h_van : D.VanishesAtSelfDual V'
      (𝒟 (stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL)))
    (h_frame : stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL ∈ M)
    {p : Type} [Fintype p] {σ : b ⊕ p ≃ m} {Φ : Matrix p m (LocProd 𝔠.ramifiedPlaces) → ℂ}
    {Ψ : Matrix m b (LocProd 𝔠.ramifiedPlaces) → ℂ}
    (hΨ : IsLocallyConstant Ψ) (hΦΨ : AreMatched O σ 𝔠.semilocalChar Φ Ψ) :
    𝒟 Ψ = 0 := by
  -- It is enough that the coefficients along `D` of the image under `𝒟` of the standard datum of
  -- the frame vanish at the indices `T` for which `invDifferentIdele⁻¹ T` is unimodular at
  -- `𝔠.ramifiedPlaces`.
  refine h_lift.apply_eq_zero_of_centreCoeff_eq_zero D h_frame hΨ hΦΨ fun T hT hP g₀ hg₀ ↦ ?_
  let f : G E r → ℂ := 𝒟 (stdColDatum 𝔠.semilocalChar (adaptedFrame 𝔠.readsAt D).dualL)
  have h_aut : IsAutFunction X f := h_lift.isAutFunction h_frame
  -- The index is skew-hermitian and invertible. By the invariance under shears it suffices to
  -- show vanishing at the points of the parabolic where the Gram matrix is unimodular; there
  -- `centreCoeff_eq_zero_of_orthonormal` applies.
  obtain ⟨-, hdet_unit⟩ := isPrimitiveMatrix_iff_int_and_unit_det.1 hP
  have hdet : T.det ≠ 0 := fun h_zero ↦ by
    simp [← mapMatrix_apply, ← map_det, h_zero] at hdet_unit
  -- Remove the extra line first: `A` splits `X` over `W` plus `b` planes, and the
  -- frame of `D` is that of these planes.
  obtain ⟨A : X.Splitting (hyperbolicSum b W) Unit, hA, hA_comp, -⟩ :=
    exists_isBaseAdapted_comp_removePlanes (D.comp D₁) (.sumComm ..)
  have hD_frame : D.kAdelic = A.iAdelic * (removePlanes b W).kAdelic := by
    have h_cols : (A.comp (removePlanes b W)).kAdelic =
        (D.comp D₁).kAdelic.submatrix _root_.id (Equiv.sumComm Unit b) := by
      rw [kAdelic, hA_comp]; rfl
    simp only [comp_kAdelic] at h_cols
    exact (congrArg toCols₂ h_cols).symm
  -- Take for `S` the places outside `𝔠.ramifiedPlaces` and its conjugate, and the shears for
  -- `star 𝔠.ramifiedPlaces`.
  set S : Set (FinPlace E) := (𝔠.ramifiedPlaces : Set (FinPlace E)).conjClosureᶜ
  have h_level : HasLevel f (stdLevel E m ⊓ supportedOn m S) :=
    supportedOn_compl.substr (h_lift.invariant_off _ h_frame)
  have hg₀_supp : g₀ ∈ supportedOn m S := supportedOn_compl.ge hg₀
  exact centreCoeff_eq_zero_of_unimodular h_level h_aut A _ hD_frame hdet (.star 𝔠.nonempty)
    (h_lift.shearInvariant_stdColDatum D h_frame T A hD_frame rfl)
    (h_lift.shearInvariant_stdColDatum D h_frame T A.symm hD_frame rfl)
    (fun _ _ hx hγ ↦ centreCoeff_eq_zero_of_unimodular_on_compl 𝔠 D V' h_aut h_van hT hdet hP hx hγ)
    (mem_frameStabilizer_of_mem_supportedOn hg₀_supp)

end StandardCoefficients
