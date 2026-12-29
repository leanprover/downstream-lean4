module

public import Lib.Adelic.AutomorphicForms.PAdicGauge
public import New.Determinant.Exchange.MatchingPartners
public import Lib.ClassField.HeckeCharacter.TameModulus
public import Lib.Weil.DualPair.WeilAction
import Lib.Adelic.AutomorphicForms.RealConvolution
import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Lib.GLn.SchurModule.SchurNorm
import Lib.General.LinearAlgebra.BlockEmbeddings
import Lib.Weil.DualPair.HolomorphicData

/-!
# One exchange, and class sums at the level of a row stabilizer

The exchange identity compares class sums of theta kernels on a definite space `E^n` with integrals
over `[U(V')]`. For `W = E^b ⊕ W'` and an invariant datum it confines the twist to the kernel of
`(V', E^b)`, two spaces of equal rank. (`E^b` is the standard definite space with basis indexed by
`b`.) If `F` is invariant under a row stabilizer, the datum is a product for `z` in the stabilizer,
and the class sum at full level unfolds to the class sum of this product at the level of the
stabilizer.

## Main definitions and results

* `New.Rows.rowStabilizer`: the invertible A with the columns of 1 off e and w · φ(A) = w.
* `New.Rows.columnDatum`: the factor that depends only on the columns e.
* `New.Rows.columnDatum_mul_ite_eq_ite_mem_rowStabilizer`: for F left invariant under
  `New.Rows.rowStabilizer`, the function χ(det z) F(z⁻¹ y), cut down to z in the stabilizer, is a
  product.
* `New.Rows.integrable_and_mul_stdClassSum_eq_integral_mul`: from the exchange identity for matched
  data on `E^b ⊕ W'`, with the constant `c`: for an invariant datum `Ψ'`, `c` times the class sum
  of the kernel of `χ (det x'') Ψ' (x''⁻¹ x')` is the integral of the kernel of `(V', E^b)` with
  datum `χ ∘ det` times the kernel of `(V', W')` with datum `Ψ'`.
  `New.Rows.mul_stdClassSum_eq_integral_mul_modKernel` sums this over the classes of `U(E^b)`.
* `New.Rows.stdClassSum_rowStabilizer_eq`: a class sum at full level equals a class sum at the level
  of a row stabilizer, with a datum supported on matrices of a special shape.

Notions from other files:
* `New.AutChar`: an automorphic circle-valued character of U(1)(𝔸). `HasWeight` e ψ gives its
  exponents e at the infinite places and its tame parts ψ at the finite places.
* `New.modKernelStdSpace` W α β 𝔪 Ψ P g h: the theta kernel of the pair of W and the standard
  definite space, with the twisting characters α and β, the datum Ψ modulo 𝔪 and the polynomial P,
  at the adelic point g and at the point with real part 1 and finite part h.
* `New.stdLevel`: the level K₀, the stabilizer of the standard lattice.
* `New.Fock.polyVector` ε P: the Fock vector P(ζ(x)) exp(-|x|²/2), where ζ conjugates the
  coordinates of positive sign. For a pair with signs s and t, `homSigns` s t gives the products of
  the signs as those of the coordinates, and `realSigns` repeats them at every infinite place.
* `New.Modulus`: a modulus, a nonzero ideal 𝔪 of O_E prime to its complex conjugate, that is, never
  divisible by both w and w̄; `New.Modulus.ResidueRing` is the residue ring O_E/𝔪.
* `New.Exchange.IsTameFor`: `IsTameFor 𝔪 ν e χ` says that 𝔪 ≠ (1), that ν has weight e and that its
  tame part is ramified exactly at the places dividing 𝔪 and gives the character χ modulo 𝔪.
* `New.Rows.liftMod`: a chosen lift of g ∈ GL_n(O_E/𝔪) to K₀, with component 1 outside the places
  dividing 𝔪 and their conjugates.
* `New.Space` E n s: a hermitian space with a point, given by a matrix J over E and x in GL_n(𝔸)
  with xᴴJx equal to diag(s) at the infinite places and 1 at the finite places.
* `New.G` E s: the adelic unitary group G = G_∞ × G_f for signs s at the infinite places and the
  identity matrix at the finite places; `New.Gf` E n is G_f.

## Relation to the literature

See `New.OneLift.ComparisonOperator.FirstFactors`, `New.OneLift.ComparisonOperator.GluingMaps`
and `New.Determinant.Exchange.ExplicitMatching` for related work.
-/

@[expose] public section

noncomputable section

/-!
## The function χ(det z) F(z⁻¹ y) on a row stabilizer as a product

`New.inclMatrix R e` is the N × r matrix whose column j is the unit vector e j.
-/

section RowStabilizer

open Matrix MulAction

namespace New.Rows

variable {R S r a c N : Type} [CommRing R] [CommRing S] [Fintype r] [DecidableEq r] [Fintype N]
  [DecidableEq N] {K : Type*} [CommMonoidWithZero K] (χ : MulChar R K) (φ : R →+* S)
  (w : Matrix c N S)

/-- The columns of the square matrix z outside the image of e are those of the identity matrix. -/
abbrev FixesColsOff (e : r ↪ N) (z : Matrix N N R) : Prop :=
  z * (1 - inclMatrix R e * (inclMatrix R e)ᵀ) = 1 - inclMatrix R e * (inclMatrix R e)ᵀ

/-- The subgroup of the A in GL_N(R) such that (a) the columns of A outside the image of e are those
of 1, and (b) w · φ(A) = w. Condition (a) says that A fixes the projection
`1 - inclMatrix R e * (inclMatrix R e)ᵀ` under left multiplication. Condition (b) says that φ(A)
fixes w under right multiplication, hence the passage through the opposite group. -/
def rowStabilizer (e : r ↪ N) : Subgroup (GL N R) :=
  -- the set is the intersection of two stabilizers, for left and for right multiplication
  Subgroup.copy (s := {A : GL N R | FixesColsOff e A.val ∧ w * A.val.map φ = w})
    (stabilizer (GL N R) (1 - inclMatrix R e * (inclMatrix R e)ᵀ) ⊓
      ((stabilizer (Matrix N N S)ᵐᵒᵖˣ w.row).comap Units.opEquiv.symm.toMonoidHom).unop.comap
        (GeneralLinearGroup.map φ))
    rfl

open scoped Classical in
/-- The function of an N×r matrix σ equal to χ(det of the rows e of σ) if
`w * σ.map φ = w * inclMatrix S e`, and 0 otherwise. -/
def columnDatum (e : r ↪ N) (σ : Matrix N r R) : K :=
  if w * map σ φ = w * inclMatrix S e then χ (submatrix σ e id).det else 0

open scoped Classical in
/-- If the columns of `z` outside the image of `e` are those of the identity, the datum on the
selected columns is `χ z.det` when `w * z.map φ = w`, and zero otherwise. -/
lemma columnDatum_submatrix_of_fixesColsOff {e : r ↪ N} {z : Matrix N N R} (hz : FixesColsOff e z) :
    columnDatum χ φ w e (z.submatrix id e) = if w * z.map φ = w then χ z.det else 0 := by
  -- Completing the selected columns recovers `z`, since it fixes all other columns.
  obtain ⟨σ, rfl⟩ : ∃ σ, z = completeColumns e σ := ⟨z.submatrix id e, by
    rw [completeColumns, ← mul_inclMatrix, Matrix.sub_mul, Matrix.mul_assoc]
    linear_combination (norm := noncomm_ring [Matrix.mul_assoc]) hz⟩
  -- The rows are fixed exactly when they agree on the selected columns.
  have h_w : w * completeColumns e (σ.map φ) = w ↔ w * σ.map φ = w * inclMatrix S e := by
    simp [completeColumns, Matrix.mul_add, ← w.mul_assoc, Matrix.mul_sub,
      (mul_left_injective_of_inv _ _ (inclMatrix_transpose_mul_self e)).eq_iff'
        (Matrix.zero_mul _), sub_eq_zero]
  rw [← mul_inclMatrix, completeColumns_mul_inclMatrix, columnDatum, det_completeColumns,
    map_completeColumns, h_w]

open scoped Classical in
/-- Let H = `rowStabilizer φ w e` be the group of the invertible A that have the columns of 1 off
the image of e and satisfy w · φ(A) = w, let F be left invariant under H, and let z be an N × N
matrix. Then `columnDatum` of the columns e of z, times F(y) if z has the columns of 1 off e and 0
otherwise, equals χ(det z) F(z⁻¹ y) if z lies in H, and 0 otherwise. -/
lemma columnDatum_mul_ite_eq_ite_mem_rowStabilizer (e : r ↪ N) {F : Matrix N a R → K}
    (hF : ∀ A ∈ rowStabilizer φ w e, ∀ y : Matrix N a R, F (A.val * y) = F y) (y : Matrix N a R)
    (z : Matrix N N R) :
    columnDatum χ φ w e (z.submatrix id e) * (if FixesColsOff e z then F y else 0) =
      if ∃ Z ∈ rowStabilizer φ w e, Z.val = z then χ z.det * F (z⁻¹ * y) else 0 := by
  have h_mem (Z : GL N R) :
      Z ∈ rowStabilizer φ w e ↔ FixesColsOff e Z.val ∧ w * Z.val.map φ = w := .rfl
  split_ifs with h_fixes hz hz
  · obtain ⟨Z, hZ, rfl⟩ := hz
    have hF_inv : F (Z.val⁻¹ * y) = F y := by simpa [coe_units_inv] using hF Z⁻¹ (inv_mem hZ) y
    rw [columnDatum_submatrix_of_fixesColsOff χ φ w h_fixes,
      ite_eq_left ((h_mem Z).1 hZ).right, hF_inv]
  · -- If `z` satisfies both conditions without being in the group, it is not invertible.
    have h_det (h_rows : w * z.map φ = w) : χ z.det = 0 := χ.map_nonunit fun h_unit ↦ by
      obtain ⟨Z, rfl⟩ := (isUnit_iff_isUnit_det z).2 h_unit
      exact hz ⟨Z, (h_mem Z).2 ⟨h_fixes, h_rows⟩, rfl⟩
    simp +contextual [columnDatum_submatrix_of_fixesColsOff χ φ w h_fixes, h_det]
  · obtain ⟨Z, hZ, rfl⟩ := hz
    exact absurd ((h_mem Z).1 hZ).left h_fixes
  · exact mul_zero _

end New.Rows

end RowStabilizer

/-!
## Rapid decay of kernels, one exchange, and class sums at row stabilizers

`New.modKernel S T a b 𝔪 Ψ P` is the theta kernel of the pair `(S, T)` for a function `Ψ` on
matrices modulo `𝔪` and a polynomial `P`; `New.stdClassSum K` is the class sum of level `K` on the
standard definite space `stdSpace`.
-/

namespace New.Rows

open NumberField Matrix Finset MeasureTheory Ideal.Quotient Exchange Subgroup IsLevel Fock Space

variable {E n b : Type} [Field E] [CMType E] [WeilData E] [Fintype n] [DecidableEq n] [Fintype b]
  [DecidableEq b] {s : n → ℤˣ} {𝔪 : Modulus E}
variable {t : b → ℤˣ}

/-- Let `S` and `V` be hermitian spaces with signs `s` and `t` at the infinite places. If some place
divides the modulus `𝔪` and the function `Ψ` on matrices modulo `𝔪` is supported on matrices with a
left inverse, the theta kernel `modKernel` of `(S, V)` for `Ψ`, the polynomial `P` and the twisting
characters `a`, `β` has rapid decay in the adelic point `g` of `U(S)`: its product with any power of
the height is bounded. -/
lemma isRapid_modKernel (S : Space E n s)
    (V : Space E b t) (a β : AutChar E) (h𝔪 : Nonempty 𝔪.places)
    {Ψ : Matrix b n 𝔪.ResidueRing → ℂ}
    (hΨ : ∀ y : Matrix b n 𝔪.ResidueRing, Ψ y ≠ 0 → HasLeftInv y)
    (P : MvPolynomial (NumberField.InfinitePlace E × b × n) ℂ) (h : G E t) :
    S.IsRapid fun g : G E s ↦ modKernel S V a β 𝔪 Ψ P g h := by
  intro M
  -- `decay`: |θ(g, h)| ht(g)^M ≤ C · (N-th moment of the Fock vector) · ht(h)^B, for all `g`
  obtain ⟨B, N, C, decay⟩ := pairTheta_modDatum_decay S V a β h𝔪 hΨ M
  exact ⟨_, fun g ↦ decay _ h g (Fock.fockMoment_polyVector_ne_top N P)⟩

/-- A matrix `y` with rows indexed by `m ⊕ k` whose top block `y.toRows₁` (the rows in `m`) has unit
determinant has a left inverse (`HasLeftInv`), namely `(y.toRows₁⁻¹ 0)`. -/
lemma hasLeftInv_of_isUnit_det_toRows₁ {R m k : Type*} [CommRing R] [Fintype m] [DecidableEq m]
    [Fintype k] {y : Matrix (m ⊕ k) m R} (hy : IsUnit y.toRows₁.det) :
    HasLeftInv y := by
  refine ⟨fromCols y.toRows₁⁻¹ 0, ?_⟩
  rw [← y.fromRows_toRows, fromCols_mul_fromRows]
  simp [hy]

omit [WeilData E] in
/-- Let `Ψ'` be a function on matrices modulo `𝔪` that is invariant under right multiplication by
invertible matrices. Then the functions `Φ x = χ (det x'') Ψ' (x''⁻¹ x')` of `x = (x' x'')` and
`Ψ y = χ (det y') Ψ' (y'')` of `y = (y'; y'')` are matched for `χ⁻¹` (`AreMatched`). -/
lemma areMatched_det_mul (χ : MulChar 𝔪.ResidueRing ℂ)
    {Ψ' : Matrix n b 𝔪.ResidueRing → ℂ}
    (hΨ' : ∀ (y : Matrix n b 𝔪.ResidueRing) (γ : GL b 𝔪.ResidueRing), Ψ' (y * γ.val) = Ψ' y) :
    AreMatched ⊤ (.refl (b ⊕ n)) χ⁻¹
      (fun x : Matrix n (b ⊕ n) 𝔪.ResidueRing ↦ χ x.toCols₂.det * Ψ' (x.toCols₂⁻¹ * x.toCols₁))
      (fun y : Matrix (b ⊕ n) b 𝔪.ResidueRing ↦ χ y.toRows₁.det * Ψ' y.toRows₂) := by
  -- `areMatched_block` gives the matched function `χ (det y') Ψ' (-y'' y'⁻¹)`, and the invariance
  -- of `Ψ'` removes the factor `-y'⁻¹`.
  have h_row : (fun x : Matrix n (b ⊕ n) 𝔪.ResidueRing ↦
      χ x.toCols₂.det * Ψ' (x.toCols₂⁻¹ * x.toCols₁)) = blockRowDatum (.refl (b ⊕ n)) χ⁻¹ Ψ' := by
    simp [funext_iff, blockRowDatum]
  have h_col : (fun y : Matrix (b ⊕ n) b 𝔪.ResidueRing ↦ χ y.toRows₁.det * Ψ' y.toRows₂) =
      blockColDatum (.refl (b ⊕ n)) χ⁻¹ Ψ' := funext fun y ↦ by
    by_cases hy : IsUnit y.toRows₁.det
    · rw [← hΨ' _ (-(GeneralLinearGroup.mk'' _ hy)⁻¹)]
      simp [blockColDatum]
    · simp [blockColDatum, χ.map_nonunit hy]
  rw [h_row, h_col]
  exact areMatched_block (.refl (b ⊕ n)) χ⁻¹ Ψ'

section

variable (V' : Space E b t) (W' : Space E n s)

/-- One exchange. Let `V'` and `W'` be hermitian spaces with bases indexed by `b` and `n` and signs
`t` and `s` at the infinite places, with adelic unitary groups `G E t` and `G E s`. Let `E^b` be the
standard definite space (`stdSpace`), `W = E^b ⊕ W'`, and let `.sum ((1, h'), g)` be the point of
`U(W)` with blocks `h'` and `g`. Let `𝔪 ≠ (1)` be a modulus and `χ` a character of `𝒪 / 𝔪`. For a
function `Φ` on matrices modulo `𝔪`, `K Φ` is a function on the finite points of `U(E^n)`. We assume
the exchange identity: for matched `Φ`, `Ψ` (`AreMatched`), `c` times the class sum of `K Φ` at full
level is the integral over the automorphic quotient of `U(V')` of the theta kernel of `(V', W)` with
datum `Ψ` and the polynomial `P` in the variables of `W'`. Let `Ψ'` be invariant under right
multiplication by `GL_b (𝒪 / 𝔪)`. Then the product of the kernel of `(V', E^b)` at `h'` and the
kernel of `(V', W')` at `g` is integrable, and its integral is `c` times the class sum of `K Φ` for
`Φ (x' x'') = χ (det x'') Ψ' (x''⁻¹ x')`. -/
lemma integrable_and_mul_stdClassSum_eq_integral_mul {a β β' : AutChar E}
    (h𝔪 : Nonempty 𝔪.places) (χ : MulChar 𝔪.ResidueRing ℂ) {Ψ' : Matrix n b 𝔪.ResidueRing → ℂ}
    (hΨ' : ∀ (y : Matrix n b 𝔪.ResidueRing) (γ : GL b 𝔪.ResidueRing), Ψ' (y * γ.val) = Ψ' y)
    {P : MvPolynomial (InfinitePlace E × n × b) ℂ} {h' : Gf E b} {g : G E s}
    {K : (Matrix n (b ⊕ n) 𝔪.ResidueRing → ℂ) → Gf E n → ℂ} {c : ℂ}
    (h_exchange : ∀ (Φ : Matrix n (b ⊕ n) 𝔪.ResidueRing → ℂ)
      (Ψ : Matrix (b ⊕ n) b 𝔪.ResidueRing → ℂ),
      AreMatched ⊤ (.refl (b ⊕ n)) χ⁻¹ Φ Ψ →
      c * stdClassSum (stdLevel E n) (K Φ) =
        ∫ x : G E t, modKernel V' ((stdSpace E b).sum W') a (β * β') 𝔪 Ψ
          (renameRowsCols .inr id P) x (.sum ((1, h'), g)) ∂V'.quotMeasure) :
    Integrable (fun x : G E t ↦
      modKernelStdSpace V' a β 𝔪 (fun y : Matrix b b 𝔪.ResidueRing ↦ χ y.det) 1 x h' *
      modKernel V' W' a β' 𝔪 Ψ' P x g) V'.quotMeasure ∧
    c * stdClassSum (stdLevel E n)
      (K fun x : Matrix n (b ⊕ n) 𝔪.ResidueRing ↦ χ x.toCols₂.det * Ψ' (x.toCols₂⁻¹ * x.toCols₁)) =
      ∫ x : G E t, modKernelStdSpace V' a β 𝔪 (fun y : Matrix b b 𝔪.ResidueRing ↦ χ y.det) 1 x h' *
        modKernel V' W' a β' 𝔪 Ψ' P x g ∂V'.quotMeasure := by
  -- The function matched with `χ (det x'') Ψ' (x''⁻¹ x')` is the product `χ (det y') Ψ' (y'')`, so
  -- its kernel factors along `E^b ⊕ W'`.
  let Ψ (y : Matrix (b ⊕ n) b 𝔪.ResidueRing) : ℂ := χ y.toRows₁.det * Ψ' y.toRows₂
  have h_factor : (fun x ↦ modKernel V' ((stdSpace E b).sum W') a (β * β') 𝔪 Ψ
      (renameRowsCols .inr id P) x (.sum ((1, h'), g))) = fun x : G E t ↦
      modKernelStdSpace V' a β 𝔪 (fun y ↦ χ y.det) 1 x h' * modKernel V' W' a β' 𝔪 Ψ' P x g := by
    simp [Ψ, ← modKernel_sum_right]
  -- The integral converges, as `y'` is invertible on the support.
  have Ψ_supp (y : Matrix (b ⊕ n) b 𝔪.ResidueRing) (hy : Ψ y ≠ 0) : HasLeftInv y :=
    hasLeftInv_of_isUnit_det_toRows₁ (χ.apply_ne_zero_iff.1 (left_ne_zero_of_mul hy))
  rw [← h_factor]
  exact ⟨(isRapid_modKernel V' _ a (β * β') h𝔪 Ψ_supp _ _).integrable (by fun_prop [modKernel]),
    h_exchange _ Ψ (areMatched_det_mul χ hΨ')⟩

/-- One exchange, summed over the classes of `U(E^b)`. Let `V'` and `W'` be hermitian spaces with
bases indexed by `b` and `n` and signs `t` and `s` at the infinite places, with adelic unitary
groups `G E t` and `G E s`; let `E^b` be the standard definite space, `𝔪 ≠ (1)` a modulus and `χ` a
character of `𝒪 / 𝔪`. Suppose that `c₀` times the class sum over the finite points `h'` of `U(E^b)`
of `coef h'` times the theta kernel of `(V', E^b)` at `(x, h')` is `F x`. Suppose that the functions
`K Φ h'` on the finite points of `U(E^n)` satisfy the exchange identity: for matched data `Φ`, `Ψ`
modulo `𝔪` (`AreMatched`), `c` times the class sum of `K Φ h'` is the integral over the automorphic
quotient of `U(V')` of the kernel of `(V', E^b ⊕ W')` with datum `Ψ` and the polynomial `P` in the
variables of `W'`, at the point `.sum ((1, h'), g)` with blocks `h'` (real part `1`) and `g`. Let
`Ψ'` be invariant under right multiplication by `GL_b (𝒪 / 𝔪)`. Then `c c₀` times the class sum over
`h'` of `coef h'` times the class sum of `K Φ h'`, for `Φ (x' x'') = χ (det x'') Ψ' (x''⁻¹ x')`, is
the integral of `F` times the kernel of `(V', W')` at `g` with datum `Ψ'` and polynomial `P`. -/
lemma mul_stdClassSum_eq_integral_mul_modKernel {a β β' : AutChar E}
    (h𝔪 : Nonempty 𝔪.places) {χ : MulChar 𝔪.ResidueRing ℂ} {coef : Gf E b → ℂ} {F : G E t → ℂ}
    {c₀ : ℂ} (hF : ∀ x : G E t, c₀ * stdClassSum (stdLevel E b) (fun h' : Gf E b ↦ coef h' *
      modKernelStdSpace V' a β 𝔪 (fun y : Matrix b b 𝔪.ResidueRing ↦ χ y.det) 1 x h') = F x)
    {Ψ' : Matrix n b 𝔪.ResidueRing → ℂ}
    (hΨ' : ∀ (y : Matrix n b 𝔪.ResidueRing) (γ : GL b 𝔪.ResidueRing), Ψ' (y * γ.val) = Ψ' y)
    {P : MvPolynomial (InfinitePlace E × n × b) ℂ} {g : G E s}
    {K : (Matrix n (b ⊕ n) 𝔪.ResidueRing → ℂ) → Gf E b → Gf E n → ℂ} {c : ℂ}
    (h_exchange : ∀ (Φ : Matrix n (b ⊕ n) 𝔪.ResidueRing → ℂ)
      (Ψ : Matrix (b ⊕ n) b 𝔪.ResidueRing → ℂ),
      AreMatched ⊤ (.refl (b ⊕ n)) χ⁻¹ Φ Ψ → ∀ h' : Gf E b,
      c * stdClassSum (stdLevel E n) (K Φ h') =
        ∫ x : G E t, modKernel V' ((stdSpace E b).sum W') a (β * β') 𝔪 Ψ
          (renameRowsCols .inr id P) x (.sum ((1, h'), g)) ∂V'.quotMeasure) :
    c * c₀ * stdClassSum (stdLevel E b) (fun h' : Gf E b ↦ coef h' * stdClassSum (stdLevel E n) (K
        (fun x : Matrix n (b ⊕ n) 𝔪.ResidueRing ↦ χ x.toCols₂.det * Ψ' (x.toCols₂⁻¹ * x.toCols₁))
          h')) =
      ∫ x : G E t, F x * modKernel V' W' a β' 𝔪 Ψ' P x g ∂V'.quotMeasure := by
  let θ (h' : Gf E b) (x : G E t) : ℂ :=
    modKernelStdSpace V' a β 𝔪 (fun y ↦ χ y.det) 1 x h' * modKernel V' W' a β' 𝔪 Ψ' P x g
  have h_one (h' : Gf E b) : Integrable (θ h') V'.quotMeasure ∧
      c * stdClassSum (stdLevel E n) (K (fun x : Matrix n (b ⊕ n) 𝔪.ResidueRing ↦
        χ x.toCols₂.det * Ψ' (x.toCols₂⁻¹ * x.toCols₁)) h') = ∫ x, θ h' x ∂V'.quotMeasure :=
    integrable_and_mul_stdClassSum_eq_integral_mul V' W' h𝔪 χ hΨ' (K := (K · h')) fun Φ Ψ hΦΨ ↦
      h_exchange Φ Ψ hΦΨ h'
  have h_mul (x : G E t) : F x * modKernel V' W' a β' 𝔪 Ψ' P x g =
      c₀ * stdClassSum (stdLevel E b) fun h' ↦ coef h' * θ h' x := by
    simp [← hF, θ, mul_assoc]
  -- The class sum is finite, so it commutes with the integral.
  have h_comm : ∫ x, stdClassSum (stdLevel E b) (fun h' ↦ coef h' * θ h' x) ∂V'.quotMeasure =
      stdClassSum (stdLevel E b) fun h' ↦ coef h' * ∫ x, θ h' x ∂V'.quotMeasure := by
    simp [classSum, ↓finsum_eq_sum_of_fintype, Rat.smul_def, ← mul_assoc, integral_finsetSum,
      Integrable.const_mul, h_one, integral_const_mul]
  simp_rw [h_mul, integral_const_mul, h_comm]
  rw [mul_classSum, mul_classSum]
  congr 1 with h'
  linear_combination c₀ * coef h' * (h_one h').right

/-- For a character `β'` with trivial tame part, right-translating the finite datum `ψ` of
`modKernel V' W' a β' 𝔪 ψ P` by `γ ∈ GL_b (𝒪 / 𝔪)` equals right-translating the first argument `x`
by the finite lift `(1, (liftMod γ).val)`. -/
private lemma modKernel_translate_right (a : AutChar E) {β' : AutChar E} {wt : InfinitePlace E → ℤ}
    (hβ' : β'.HasWeight wt 1) (ψ : Matrix n b 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n × b) ℂ) (x : G E t) (g : G E s)
    (γ : GL b 𝔪.ResidueRing) :
    modKernel V' W' a β' 𝔪 (fun y ↦ ψ (y * γ.val)) P x g =
      modKernel V' W' a β' 𝔪 ψ P (x * (1, (liftMod γ).val)) g := by
  have h_char : (β'.val (detFin t (liftMod γ).val) : ℂ) = 1 := by
    rw [hβ'.apply_det_eq_charOfTamePart (𝔪 := 𝔪) (by simp)]
    exact finprod_eq_one_of_forall_eq_one fun w ↦
      MulChar.one_apply (((isUnit_iff_isUnit_det _).1 (Units.isUnit _)).map _)
  simp [modKernel_mul_stdLevel_left, h_char]

/-- Right translating the finite modulus datum `ψ` by `γ ∈ GL_b (𝒪 / 𝔪)` leaves the quotient
integral of `F * modKernel V' W' a β' 𝔪 ψ P · g` unchanged and preserves integrability, when `F`
is rapidly decreasing of full level `stdLevel` and `β'` has trivial tame part. -/
private lemma integral_mul_modKernel_translate_right (a : AutChar E) {β' : AutChar E}
    {wt : InfinitePlace E → ℤ}
    (hβ' : β'.HasWeight wt 1) {F : G E t → ℂ} (hF : F ∈ V'.rapidFunctions)
    (hF_level : HasLevel F (stdLevel E b)) (ψ : Matrix n b 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n × b) ℂ) (g : G E s) (γ : GL b 𝔪.ResidueRing) :
    ∫ x : G E t, F x * modKernel V' W' a β' 𝔪 (fun y ↦ ψ (y * γ.val)) P x g ∂V'.quotMeasure =
        ∫ x : G E t, F x * modKernel V' W' a β' 𝔪 ψ P x g ∂V'.quotMeasure ∧
      Integrable (fun x : G E t ↦ F x * modKernel V' W' a β' 𝔪 (fun y ↦ ψ (y * γ.val)) P x g)
        V'.quotMeasure := by
  let I (ψ₀ : Matrix n b 𝔪.ResidueRing → ℂ) (x : G E t) : ℂ := F x * modKernel V' W' a β' 𝔪 ψ₀ P x g
  have I_mem : I ψ ∈ V'.rapidFunctions := mul_modKernel_mem_rapidFunctions hβ' (by simp) hF ψ P g
  have I_cont : Continuous (I ψ) := I_mem.1.continuous
  have I_rat : V'.Γ.FixesLeft (I ψ) := I_mem.1.rat_mul
  have I_rapid : V'.IsRapid (I ψ) := I_mem.2
  -- The integrand for `ψ (· γ)` is that for `ψ`, translated by a lift of `γ`.
  have I_translate : I (fun y ↦ ψ (y * γ.val)) = fun x ↦ I ψ (x * (1, (liftMod γ).val)) := by
    ext x
    simp [I, modKernel_translate_right V' W' a hβ', hF_level _ (liftMod γ).property]
  simpa [I, I_translate, I_rapid.integrable I_cont] using
    V'.integral_comp_mul_right (1, (liftMod γ).val) I_rat I_cont

/-- Let `V'` and `W'` be hermitian spaces, and let `F` on the adelic unitary group of `V'` be
automorphic, rapidly decreasing (`rapidFunctions`) and right invariant under the full level
`stdLevel`. Let `β'`, the character that twists the action of `U(V')` in the theta kernel of
`(V', W')`, have weight `wt` and trivial tame part (`HasWeight wt 1`); `a` is the other twist. In
the integral of `F` against the kernel over the quotient by rational points (`quotMeasure`), all
right translates `ψ (· γ)` of a datum `ψ` modulo `𝔪` by `γ` in `GL (𝒪 / 𝔪)` give the same value. So
their sum, read modulo a multiple `𝔪'` of `𝔪`, gives the number of the `γ` times the integral for
`ψ`. -/
lemma integral_mul_modKernel_sum_translates {a β' : AutChar E} {wt : InfinitePlace E → ℤ}
    (hβ' : β'.HasWeight wt 1) {F : G E t → ℂ}
    (hF : F ∈ V'.rapidFunctions) (hF_level : HasLevel F (stdLevel E b)) {𝔪' : Modulus E}
    (h_le : 𝔪'.ideal ≤ 𝔪.ideal) (ψ : Matrix n b 𝔪.ResidueRing → ℂ)
    (P : MvPolynomial (InfinitePlace E × n × b) ℂ) (g : G E s) :
    ∫ x : G E t, F x * modKernel V' W' a β' 𝔪' (fun y : Matrix n b 𝔪'.ResidueRing ↦
        ∑ γ : GL b 𝔪.ResidueRing, ψ (y.map (factor h_le) * γ.val)) P x g ∂V'.quotMeasure =
      Fintype.card (GL b 𝔪.ResidueRing) *
        ∫ x : G E t, F x * modKernel V' W' a β' 𝔪 ψ P x g ∂V'.quotMeasure := by
  have h_same (γ : GL b 𝔪.ResidueRing) :
      ∫ x : G E t, F x * modKernel V' W' a β' 𝔪 (fun y ↦ ψ (y * γ.val)) P x g ∂V'.quotMeasure =
        ∫ x : G E t, F x * modKernel V' W' a β' 𝔪 ψ P x g ∂V'.quotMeasure ∧
      Integrable (fun x : G E t ↦ F x * modKernel V' W' a β' 𝔪 (fun y ↦ ψ (y * γ.val)) P x g)
        V'.quotMeasure :=
    integral_mul_modKernel_translate_right V' W' a hβ' hF hF_level ψ P g γ
  calc _ = ∫ x, ∑ γ : GL b 𝔪.ResidueRing,
          F x * modKernel V' W' a β' 𝔪 (fun y ↦ ψ (y * γ.val)) P x g ∂V'.quotMeasure := by
        simp [← modKernel_factor h_le, ← Finset.sum_fn, ← modKernelBilin_apply, mul_sum]
    _ = _ := by simp [integral_finsetSum, h_same]

end

open scoped Classical in
omit [WeilData E] in
/-- The tower property of class sums. Let `f₀` be left invariant under the rational points `Γf` and
right invariant (`rightStabilizer`) under `levelOfSubgroup H`, the elements of the full level
`stdLevel` that reduce modulo `𝔪` into the subgroup `H`, and let `f`, of full level, be the sum of
the right translates of `f₀` by lifts of coset representatives of `H`. Then the class sum of `f₀` at
that level is the class sum of `f` at full level. -/
lemma stdClassSum_tower (H : Subgroup (GL b 𝔪.ResidueRing)) {f f₀ : Gf E b → ℂ}
    (right_inv : stdLevel E b ≤ rightStabilizer f) (left_inv₀ : (stdSpace E b).Γf.FixesLeft f₀)
    (right_inv₀ : 𝔪.levelOfSubgroup H ≤ rightStabilizer f₀)
    (sum_eq : ∀ h : Gf E b, f h = ∑ q : GL b 𝔪.ResidueRing ⧸ H, f₀ (h * (liftMod q.out).val)) :
    stdClassSum (𝔪.levelOfSubgroup H) f₀ = stdClassSum (stdLevel E b) f := by
  refine .symm ?_
  calc _ = classIntegral (stdSpace E b).Γf (stdLevel E b) f :=
        (classIntegral_eq_classSum right_inv).symm
    _ = ∑ q : GL b 𝔪.ResidueRing ⧸ H, classIntegral (stdSpace E b).Γf (stdLevel E b) f₀ :=
      classIntegral_sum univ (fun _ ↦ .id ℂ) _
        (fun _ ↦ ⟨left_inv₀, isOpen_mono right_inv₀ isOpen⟩) sum_eq
    -- The number of cosets cancels the index of the level.
    _ = _ := by simp [classIntegral_eq_inv_smul_classSum left_inv₀ right_inv₀ le, Rat.smul_def,
        𝔪.stdLevelIndex_levelOfSubgroup, index_eq_card]

variable (s) in
/-- The substitution `x_τ ↦ c_τᵀ x_τ` in the columns `j` with `s j = 1` and `x_τ ↦ d_τ x_τ` in the
other columns, on complex polynomials in the entries of `b × n` matrices `x_τ`, one for each
infinite place `τ`. -/
abbrev signedRowSubst (c d : InfinitePlace E → Matrix b b ℂ) :
    MvPolynomial (InfinitePlace E × b × n) ℂ →ₐ[ℂ] MvPolynomial (InfinitePlace E × b × n) ℂ :=
  MvPolynomial.aeval fun ((τ, k, j) : InfinitePlace E × b × n) ↦
    ∑ i : b, (if s j = 1 then c τ i k else d τ k i) • MvPolynomial.X (τ, i, j)

omit [WeilData E] in
/-- Let `δ` be a rational point of the unitary group of the standard definite space `E^b`, paired
with a space of signs `s`. Let `polyVector` of a polynomial `P` be its Fock vector
`P (ζ x) exp (-|x|²/2)` for the signs of the pair. The real part of `δ⁻¹` acts on it (by
`realPairWeil γ 0`, the real Weil action twisted by `det ^ γ`) as the substitution
`x_τ ↦ (δ⁻¹)ᵀ x_τ` in the columns of sign `1` and `x_τ ↦ δ x_τ` in those of sign `-1`, times
`∏ τ, (det δ) ^ (q - γ τ)`, where `q` (`negCount s`) is the number of signs `-1`. At the place `τ`,
`δ` is read in the complex embedding `Φ τ` that the CM type chooses. -/
lemma realPairWeil_ratEmbed_inv_polyVector (γ : InfinitePlace E → ℤ)
    (δ : U (stdSpace E b).J) (P : MvPolynomial (InfinitePlace E × b × n) ℂ) :
    realPairWeil (s := s) (s' := 1) γ 0 (1, ((stdSpace E b).ratEmbed δ⁻¹).1)
        (polyVector (realSigns E (homSigns s 1)) P) =
      (∏ τ : InfinitePlace E, Φ τ (δ : Matrix b b E).det ^ ((negCount s : ℤ) - γ τ)) •
        polyVector (realSigns E (homSigns s 1))
          (signedRowSubst s (fun τ : InfinitePlace E ↦ (↑δ⁻¹ : Matrix b b E).map (Φ τ))
            (fun τ : InfinitePlace E ↦ (δ : Matrix b b E).map (Φ τ)) P) := by
  -- The point `(1, u)` is block diagonal (the space `E^b` is definite), so it acts by a
  -- substitution times a character of the vacuum (`realPairWeil_polyVector` with `x = 1`).
  let u : GInf E (1 : b → ℤˣ) := ((stdSpace E b).ratEmbed δ⁻¹).1
  have hu_mat (τ : InfinitePlace E) : (u τ : GL b ℂ).val = (Φ τ).mapMatrix (↑δ⁻¹ : Matrix b b E) :=
    stdSpace_ratEmbed_apply δ⁻¹ τ
  have hu_inv (τ : InfinitePlace E) :
      ((↑(u τ)⁻¹ : GL b ℂ) : Matrix b b ℂ) = (Φ τ).mapMatrix (δ : Matrix b b E) := by
    simp [u, ← stdSpace_ratEmbed_apply δ τ]
  rw [realPairWeil_polyVector γ 0 (y := u) (by simp) (by simp) P]
  simp only [hu_mat, hu_inv]
  congr 1
  · -- The principal minors of the identity, and that of `u` on no rows, are `1`; the one of `u`
    -- on all rows is `det δ⁻¹`.
    simp [negCount, ← RingHom.map_det, -RingHom.mapMatrix_apply, principalMinor_of_forall,
      DiscreteSeries.principalMinor_of_forall_not]
  · simp [Matrix.one_apply, eq_comm (a := (1 : ℤˣ)), signedRowSubst, ite_smul,
      Finset.sum_ite_irrel]

/-- Let `W` be a hermitian space with signs `s`, definite or not. The kernel of `(W, E^b)` is that
of a function `Ψ` on matrices modulo the ideal `𝔪` and a polynomial `P`; the automorphic characters
`α` and `β` twist the actions of `U(E^b)` and `U(W)`. Let `α` have exponents `γ` at the infinite
places, and let `δ` be a rational point of `U(E^b)`. The kernel at the adelic point `g` and the
finite point `δ h` is `∏ τ, (det δ) ^ (q - γ τ)`, with `q` the number of signs `-1`, times the
kernel at `(g, h)` of the polynomial obtained from `P` by `x_τ ↦ (δ⁻¹)ᵀ x_τ` in the columns of sign
`1` and `x_τ ↦ δ x_τ` in those of sign `-1`. -/
lemma modKernelStdSpace_stdEmbFin_mul {α β : AutChar E}
    {γ : InfinitePlace E → ℤ} {ψ : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (hα : α.HasWeight γ ψ) (W : Space E n s)
    (Ψ : Matrix b n 𝔪.ResidueRing → ℂ) (P : MvPolynomial (InfinitePlace E × b × n) ℂ)
    (δ : U (stdSpace E b).J) (g : G E s) (h : Gf E b) :
    modKernelStdSpace W α β 𝔪 Ψ P g (stdEmbFin δ * h) =
      (∏ τ : InfinitePlace E, Φ τ (δ : Matrix b b E).det ^ ((negCount s : ℤ) - γ τ)) *
        modKernelStdSpace W α β 𝔪 Ψ
          (signedRowSubst s (fun τ : InfinitePlace E ↦ (↑δ⁻¹ : Matrix b b E).map (Φ τ))
            (fun τ : InfinitePlace E ↦ (δ : Matrix b b E).map (Φ τ)) P) g h := by
  -- The kernel is invariant under the rational point `δ⁻¹`. It cancels the finite translation and
  -- leaves the real part `u` of `δ⁻¹`, which acts on the Fock vector alone.
  let T : Space E b 1 := stdSpace E b
  let u : GInf E (1 : b → ℤˣ) := (T.ratEmbed δ⁻¹).1
  let c : ℂ := ∏ τ : InfinitePlace E, Φ τ (δ : Matrix b b E).det ^ ((negCount s : ℤ) - γ τ)
  let Q : MvPolynomial (InfinitePlace E × b × n) ℂ :=
    signedRowSubst s (fun τ : InfinitePlace E ↦ (↑δ⁻¹ : Matrix b b E).map (Φ τ))
      (fun τ : InfinitePlace E ↦ (δ : Matrix b b E).map (Φ τ)) P
  have h_point : T.ratEmbed δ⁻¹ * (1, stdEmbFin δ * h) = (u, h) := T.ratEmbed_inv_mul_embFin δ h
  have h_split : ((g, u, h) : G E s × G E _) = (g, 1, h) * (1, u, 1) := by simp [Prod.mul_def]
  have h_inv (f : 𝒮 (W.hom T)) :
      pairTheta W T α β f (g, 1, stdEmbFin δ * h) = pairTheta W T α β f (g, u, h) := by
    simpa [← h_point, pairTheta] using
      ((pairThetaKer W T α β).rat_mul (one_mem _) ⟨δ⁻¹, rfl⟩ g (1, stdEmbFin δ * h) f).symm
  calc modKernelStdSpace W α β 𝔪 Ψ P g (stdEmbFin δ * h)
      = pairTheta W T α β (modDatum W T 𝔪 Ψ (polyVector _ P)) (g, u, h) := h_inv _
    _ = pairTheta W T α β
          (modDatum W T 𝔪 Ψ (realPairWeil γ 0 (1, u) (polyVector _ P))) (g, 1, h) := by
        rw [h_split, pairTheta_mul, modDatum, modDatum, pairWeil_integrated_right α β (ha := hα) u]
    -- `u` substitutes in `P` and multiplies it by `c`, and the kernel is linear in the Fock vector.
    _ = c * modKernelStdSpace W α β 𝔪 Ψ Q g h := by
      rw [realPairWeil_ratEmbed_inv_polyVector]
      simp [modKernelStdSpace, modKernel, modDatum, pairTheta, T, c, Q]

/-- Consider the theta kernel `modKernelStdSpace` of a hermitian space `W` and the standard definite
space `E^b`, for a function `Ψ` on matrices modulo the ideal `𝔪`, a polynomial `P` and automorphic
characters `α`, `β` that twist the actions of `U(E^b)` and `U(W)`, at an adelic point `g` of `U(W)`.
Let `α` be tame for `𝔪` (`IsTameFor`): `𝔪 ≠ (1)`, `α` has exponents `γ` at the infinite places, and
its residue characters are nontrivial exactly at the primes dividing `𝔪`, with product `χ` on
`𝒪 / 𝔪`. Let the Fock vector of `P` be fixed by the real group of `E^b`. Then the kernel, as a
function of the finite point of `U(E^b)`, is left invariant under the rational points. -/
lemma fixesLeft_modKernelStdSpace {α β : AutChar E}
    {γ : InfinitePlace E → ℤ} {χ : MulChar 𝔪.ResidueRing ℂ}
    {P : MvPolynomial (InfinitePlace E × b × n) ℂ} {g : G E s}
    {W : Space E n s} (hα : IsTameFor 𝔪 α γ χ)
    (hP : ∀ u : GInf E (1 : b → ℤˣ), realPairWeil (s := s) (s' := 1) γ 0 (1, u)
      (polyVector (realSigns E (homSigns s 1)) P) = polyVector (realSigns E (homSigns s 1)) P)
    (Ψ : Matrix b n 𝔪.ResidueRing → ℂ) :
    (stdSpace E b).Γf.FixesLeft (modKernelStdSpace W α β 𝔪 Ψ P g) := by
  rintro _ ⟨δ, rfl⟩ h
  obtain ⟨-, ψ, h_weight, -⟩ := hα
  -- The real part of δ⁻¹ fixes the Fock vector, hence also its defining polynomial.
  have h_fixed := hP ((stdSpace E b).ratEmbed δ⁻¹).1
  rw [realPairWeil_ratEmbed_inv_polyVector, ← map_smul] at h_fixed
  rw [modKernelStdSpace_stdEmbFin_mul h_weight]
  simpa only [map_smul, smul_eq_mul, modKernelBilin_apply] using
    congrArg (modKernelBilin W (stdSpace E b) α β 𝔪 g (1, h) Ψ) (polyVector_injective h_fixed)

section

variable {R S r a c : Type} {K : Type*} [CommRing R] [CommRing S] [CommSemiring K]
  [Fintype r] [DecidableEq r] (χ : MulChar R K)

/-- The twisted left translate `x ↦ χ (det A) * Ψ (A⁻¹ * x)` of a function `Ψ` on `b × a` matrices
over `R` by an invertible matrix `A` in `GL_b(R)`. -/
private def twistedTranslate (A : GL b R) (Ψ : Matrix b a R → K) :
    Matrix b a R → K :=
  χ A.val.det • fun x ↦ Ψ (A⁻¹.val * x)

/-- The matrix datum `x ↦ χ (det x″) * F (x″⁻¹ * x′)` for a block matrix `x = (x′ | x″)` with
`x′ : Matrix b a R` and `x″ : Matrix b b R`. -/
private def fullDatum (F : Matrix b a R → K) (x : Matrix b (a ⊕ b) R) : K :=
  χ x.toCols₂.det * F (x.toCols₂⁻¹ * x.toCols₁)

/-- The restricted matrix datum for a block matrix `x = (x′ | x″)`: with `σ` the columns `e` of
`x″`, its value is `columnDatum χ φ w e σ * F x′` if `x″` has the columns of `1` outside the image
of `e`, and `0` otherwise. -/
private def rowStabilizerDatum [DecidableEq R] (φ : R →+* S) (w : Matrix c b S)
    (e : r ↪ b) (F : Matrix b a R → K) (x : Matrix b (a ⊕ b) R) : K :=
  columnDatum χ φ w e (x.toCols₂.submatrix id e) *
    if FixesColsOff e x.toCols₂ then F x.toCols₁ else 0

/-- The full datum `fullDatum χ F` is invariant under `twistedTranslate χ A` for every `A` in
`GL_b(R)`. -/
private lemma twistedTranslate_fullDatum (F : Matrix b a R → K) (A : GL b R) :
    twistedTranslate χ A (fullDatum χ F) = fullDatum χ F := by
  -- The twist cancels the factor `χ (det A)⁻¹` that the translation adds to `χ (det x″)`.
  ext x
  rw [← x.fromCols_toCols]
  generalize x.toCols₂ = y
  simp [twistedTranslate, fullDatum, ← mul_assoc (χ _), ← map_mul, ← det_mul,
    Matrix.mul_inv_rev, Matrix.mul_assoc]

section RowStabilizerDatum

variable [DecidableEq R] {φ : R →+* S} {w : Matrix c b S} {e : r ↪ b} {F : Matrix b a R → K}
  (hF : ∀ A ∈ rowStabilizer φ w e, ∀ y : Matrix b a R, F (A.val * y) = F y)
include hF

open scoped Classical in
/-- If `F` is left invariant under `H = rowStabilizer φ w e`, then `twistedTranslate χ A` of
`rowStabilizerDatum χ φ w e F` at `x = (x′ | x″)` equals `fullDatum χ F x` when `x″` is the matrix
of an element `Z` in `GL_b(R)` with `A⁻¹ * Z ∈ H`, and `0` otherwise. -/
private lemma twistedTranslate_rowStabilizerDatum (A : GL b R) (x : Matrix b (a ⊕ b) R) :
    twistedTranslate χ A (rowStabilizerDatum χ φ w e F) x =
      if ∃ Z : GL b R, A⁻¹ * Z ∈ rowStabilizer φ w e ∧ Z.val = x.toCols₂ then
        fullDatum χ F x
      else 0 := by
  have Φ₀_eq (z : Matrix b (a ⊕ b) R) :
      rowStabilizerDatum χ φ w e F z =
        if ∃ Z ∈ rowStabilizer φ w e, Z.val = z.toCols₂ then fullDatum χ F z else 0 := by
    simp only [rowStabilizerDatum, fullDatum]
    convert columnDatum_mul_ite_eq_ite_mem_rowStabilizer χ φ w e hF z.toCols₁ z.toCols₂
  have shift : (∃ Z ∈ rowStabilizer φ w e, Z.val = A⁻¹.val * x.toCols₂) ↔
      ∃ Z : GL b R, A⁻¹ * Z ∈ rowStabilizer φ w e ∧ Z.val = x.toCols₂ :=
    (Equiv.mulLeft A).exists_congr fun Z ↦ by simp [← Units.eq_inv_mul_iff_mul_eq]
  rw [← twistedTranslate_fullDatum χ F A, ← x.fromCols_toCols]
  simp only [twistedTranslate, Pi.smul_apply, Φ₀_eq, smul_ite, smul_zero, mul_fromCols,
    toCols₂_fromCols, shift]

/-- If `F` is left invariant under `rowStabilizer φ w e`, then `rowStabilizerDatum χ φ w e F` is
invariant under `twistedTranslate χ A` for every `A` in `rowStabilizer φ w e`. -/
private lemma twistedTranslate_rowStabilizerDatum_of_mem {A : GL b R}
    (hA : A ∈ rowStabilizer φ w e) :
    twistedTranslate χ A (rowStabilizerDatum χ φ w e F) = rowStabilizerDatum χ φ w e F := by
  classical
  ext x
  have h1 : rowStabilizerDatum χ φ w e F x =
      if ∃ Z ∈ rowStabilizer φ w e, Z.val = x.toCols₂ then fullDatum χ F x else 0 := by
    simpa [twistedTranslate, Matrix.one_mul] using twistedTranslate_rowStabilizerDatum χ hF 1 x
  rw [twistedTranslate_rowStabilizerDatum χ hF A x, h1]
  simp [(rowStabilizer φ w e).mul_mem_cancel_left (inv_mem hA)]

/-- If `H = rowStabilizer φ w e` has finite index in `GL_b(R)` and `F` is left invariant under
`H`, then `fullDatum χ F` equals the sum of
`twistedTranslate χ q.out (rowStabilizerDatum χ φ w e F)` over all cosets `q` in
`GL_b(R) ⧸ H`. -/
private lemma fullDatum_eq_sum_twistedTranslate [Fintype (GL b R ⧸ rowStabilizer φ w e)] :
    fullDatum χ F =
      ∑ q : GL b R ⧸ rowStabilizer φ w e,
        twistedTranslate χ q.out (rowStabilizerDatum χ φ w e F) := by
  -- An invertible `x″` lies in exactly one coset; at any other `x″`, all terms vanish.
  classical
  ext x
  rcases em (IsUnit x.toCols₂) with ⟨y, hy⟩ | hx
  · simp [twistedTranslate_rowStabilizerDatum χ hF, ← hy, -coe_units_inv, Units.val_inj,
      ← QuotientGroup.eq]
  · simp [twistedTranslate_rowStabilizerDatum χ hF, fullDatum,
      χ.map_nonunit ((isUnit_iff_isUnit_det _).not.1 hx)]

end RowStabilizerDatum

end

/-- Let the automorphic character `α` be tame for the ideal `𝔪` (`IsTameFor`): `𝔪 ≠ (1)`, `α` has
exponents `γ` at the infinite places, and its residue characters are nontrivial exactly at the
primes dividing `𝔪`, with product `χ` on `𝒪 / 𝔪`. Let `β` be the second twisting character, and let
the Fock vector of the polynomial `P` be fixed by the real group of the standard definite space
`E^b`. Let `F` be left invariant under the group `H` (`rowStabilizer`) of the invertible `A` modulo
`𝔪` with `w · φ(A) = w` and the columns of `1` off `e`. Write `x = (x′ | x″)`. Then the class sum at
full level of the kernel with datum `χ (det x″) F (x″⁻¹ x′)` equals the class sum, at the level
`levelOfSubgroup H` of the elements that reduce modulo `𝔪` into `H`, of the kernel with this datum
restricted to `x″` in `H`. With `σ` the columns `e` of `x″`, the restricted datum is
`columnDatum χ φ w e σ` times `F x′` if `x″` has the columns of `1` off `e`; else it is 0. -/
lemma stdClassSum_rowStabilizer_eq {r c S : Type} [Fintype r] [DecidableEq r]
    [CommRing S] {ε : n ⊕ b → ℤˣ} {α β : AutChar E} {γ : InfinitePlace E → ℤ}
    {χ : MulChar 𝔪.ResidueRing ℂ}
    {P : MvPolynomial (InfinitePlace E × b × (n ⊕ b)) ℂ} {g : G E ε} {W : Space E (n ⊕ b) ε}
    (hα : IsTameFor 𝔪 α γ χ)
    (hP : ∀ u : GInf E (1 : b → ℤˣ), realPairWeil (s := ε) (s' := 1) γ 0 (1, u)
      (polyVector (realSigns E (homSigns ε 1)) P) = polyVector (realSigns E (homSigns ε 1)) P)
    (φ : 𝔪.ResidueRing →+* S) (w : Matrix c b S) (e : r ↪ b) {F : Matrix b n 𝔪.ResidueRing → ℂ}
    (hF : ∀ A ∈ rowStabilizer φ w e, ∀ y : Matrix b n 𝔪.ResidueRing, F (A.val * y) = F y) :
    stdClassSum (𝔪.levelOfSubgroup (rowStabilizer φ w e))
        (modKernelStdSpace W α β 𝔪 (fun x : Matrix b (n ⊕ b) 𝔪.ResidueRing ↦
          columnDatum χ φ w e (x.toCols₂.submatrix id e) *
            if FixesColsOff e x.toCols₂ then F x.toCols₁ else 0) P g) =
      stdClassSum (stdLevel E b) (modKernelStdSpace W α β 𝔪
        (fun x : Matrix b (n ⊕ b) 𝔪.ResidueRing ↦
        χ x.toCols₂.det * F (x.toCols₂⁻¹ * x.toCols₁)) P g) := by
  classical
  -- With x = (x′ | x″), the datum `Φ₀` on the left is `Φ` cut down to x″ ∈ `H`. The twisted
  -- translates of `Φ₀` by coset representatives of `H` add up to `Φ`, and their kernels are
  -- right translates of the kernel of `Φ₀`.
  let H : Subgroup (GL b 𝔪.ResidueRing) := rowStabilizer φ w e
  let Φ : Matrix b (n ⊕ b) 𝔪.ResidueRing → ℂ := fullDatum χ F
  let Φ₀ : Matrix b (n ⊕ b) 𝔪.ResidueRing → ℂ := rowStabilizerDatum χ φ w e F
  let θ (Ψ : Matrix b (n ⊕ b) 𝔪.ResidueRing → ℂ) : Gf E b → ℂ := modKernelStdSpace W α β 𝔪 Ψ P g
  -- Right translation of the kernel by `k` is the twisted translation of the datum.
  have θ_tr (Ψ : Matrix b (n ⊕ b) 𝔪.ResidueRing → ℂ) (k : stdLevel E b) (h : Gf E b) :
      θ Ψ (h * k.val) = θ (twistedTranslate χ (𝔪.reductionGL k) Ψ) h := by
    simp only [θ, twistedTranslate, ↓modKernel_mul_stdLevel_right, hα.apply_det]
  have right_inv : stdLevel E b ≤ rightStabilizer (θ Φ) :=
    fun k hk h ↦ by simpa [Φ, twistedTranslate_fullDatum] using θ_tr Φ ⟨k, hk⟩ h
  have right_inv₀ : 𝔪.levelOfSubgroup H ≤ rightStabilizer (θ Φ₀) := by
    rintro _ ⟨k, hk, rfl : k.val = _⟩ h
    simpa [Φ₀, twistedTranslate_rowStabilizerDatum_of_mem χ hF hk] using θ_tr Φ₀ k h
  have θ_sum (h : Gf E b) :
      θ Φ h = ∑ q : GL b 𝔪.ResidueRing ⧸ H, θ Φ₀ (h * (liftMod q.out).1) := by
    simpa [θ_tr, Φ, Φ₀, θ, ← modKernelBilin_apply] using
      congrArg (θ · h) (fullDatum_eq_sum_twistedTranslate χ hF)
  exact stdClassSum_tower H right_inv (fixesLeft_modKernelStdSpace hα hP Φ₀) right_inv₀ θ_sum

end New.Rows

end
