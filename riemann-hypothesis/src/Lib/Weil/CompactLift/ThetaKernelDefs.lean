module

public import Lib.Weil.DualPair.WeilAction
public import Lib.Adelic.Reduction.DefiniteClassSums -- shake: keep (needed public by an exposed definition)
import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The jet matrix of a definite pair is a kernel for algebraic forms

An abstract theta kernel is an action of `G × G'` on a space of data, with a jet matrix for each
datum that is equivariant for the rational points. Such a kernel lifts algebraic forms from rank `n`
to rank `n'`.

* `New.IsLiftWeight`: the condition on ranks and weights under which the lift exists.
* `New.FitsRanks.sum_diagramWeight_eq_boxes`: under `New.FitsRanks`, the row lengths
  `diagramWeight` over all places and the first `card n` rows sum to `boxes κ (card n')`.
* `New.Kernel`: the abstract theta kernel.
* `New.Kernel.lift`, `New.Kernel.lift_equivariant`: the theta lift of a kernel and its equivariance
  under `G × G'`.
* `New.schurCoeffPoly`: the polynomial `Aᵀ S(z) ξ`, with `S = schur κ`.
  `New.dotProduct_schurJet_mulVec` writes the entries of the jet matrix as jets along it.
  `New.realPairWeil_schurCoeffPoly` gives the action of the real points on it, and
  `New.theta_pairWeil_schurCoeffPoly` its theta function as a coefficient of the jet matrix.
* `New.thetaKernel`: the kernel of the definite pair, which sends `f` to
  `schurJet κ (jetSeries _ c f)`.

Notions from other files:
* `New.𝒮`: The Banach space 𝒮(V) of integrable functions c on 𝔸^n with c(x) = ∫ c(y)β(y,x)e(x−y) dy,
  under the L¹ norm; β is the adelic bicharacter and e the vacuum function `New.vacuumFn`.
* `New.Space.finitePart`: The finite part 𝒮_f: the subspace of 𝒮(V) spanned by the translates of the
  vacuum under the finite Heisenberg operators `New.Space.finHeisenbergOp`.
* `New.rightStabilizer`: The subgroup of k in G with f(gk) = f(g) for all g.
* `New.AlgForm`: Smooth algebraic forms of weight (κ, e): functions φ on G_f with values in vectors
  indexed by `New.WeylIndex n κ`, with φ(γg) = ρ(γ)φ(g) for rational γ and an open stabiliser.
* `New.schurJet`: The matrix of jets of a power series along the entries of `schur κ`.

## Relation to the literature

Known; see `Lib.Weil.CompactLift.DefiniteThetaLift` for sources.
-/

@[expose] public section

noncomputable section

namespace New

open NumberField Matrix MvPolynomial Space Fock Finset GeneralLinearGroup G Fintype Subgroup

/-- A polynomial over a cancellative commutative semiring of characteristic zero is homogeneous of
degree `d` if and only if multiplying the variables by any `t ≠ 0` multiplies it by `t ^ d`. -/
lemma isHomogeneous_iff_aeval_smul_X {R σ : Type*} [CommSemiring R] [IsCancelMulZero R]
    [CharZero R] {Q : MvPolynomial σ R} {d : ℕ} :
    Q.IsHomogeneous d ↔ ∀ t : R, t ≠ 0 → Q.aeval (fun x : σ ↦ t • X x) = t ^ d • Q := by
  refine ⟨fun hQ t _ ↦ ?_, fun hQ ↦ ?_⟩
  · simpa [aeval_X_left_apply, Pi.smul_def] using hQ.aeval_smul t (X (R := R))
  · -- Scaling by 2 distinguishes the degrees of all monomials.
    have h_inj : Function.Injective fun n : ℕ ↦ (2 : R) ^ n := by
      simpa [Function.comp_def] using
        (Nat.cast_injective (R := R)).comp (Nat.pow_right_injective (by decide : 2 ≤ 2))
    apply isWeightedHomogeneous_of_aeval_C_pow_mul_X_eq h_inj
    simpa only [Pi.one_apply, pow_one, C_mul'] using hQ 2 (by simp)

/-- The weight `(κ, e)` of rank `n` goes up to rank `n'` along the exponent `eb`. Here `κ τ h` is
the number of columns of height `h` at the place `τ`. There are three conditions: no column has
height strictly between `card n` and `card n'`, and `card n ≤ card n'` (`New.FitsRanks`); the
rank grows, `card n < card n'`; and `e τ = eb τ + κ τ (card n)`, since in rank `n` the columns of
height `card n` give a power of the determinant, whose exponent is added to `eb τ`. -/
def IsLiftWeight {Φ : Type} (n n' : Type) [Fintype n] [Fintype n'] (κ : Φ → ℕ → ℕ) (eb e : Φ → ℤ) :
    Prop :=
  -- `FitsRanks`: no column has a height strictly between the two ranks, and `card n ≤ card n'`.
  FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ ∧
  Fintype.card n < Fintype.card n' ∧
  -- The columns of height `card n` are added to the exponent of the determinant.
  e = fun τ ↦ eb τ + κ τ (Fintype.card n)

/-- Let `κ τ h` count the columns of height `h` at the place `τ`. If `κ` fits the ranks `card n` and
`card n'` (`New.FitsRanks`: no column has height strictly between them), then the row lengths
`diagramWeight` of the diagram formed by the columns of height below `card n'`, summed over all
places and the first `card n` rows, add up to the number of boxes of that diagram. -/
lemma FitsRanks.sum_diagramWeight_eq_boxes {n n' Φ : Type} [Fintype n] [Fintype n']
    [Fintype Φ] {κ : Φ → ℕ → ℕ}
    (hκ : FitsRanks (fun _ : Φ ↦ n) (fun _ : Φ ↦ n') κ) :
    ∑ x : Φ × Fin (Fintype.card n), diagramWeight (rankAt fun _ : Φ ↦ n') κ (x.1, x.2) =
      boxes κ (Fintype.card n') := by
  simp only [sum_prod_type, diagramWeight_apply]
  refine sum_congr rfl fun τ _ ↦ ?_
  -- Exchange the sums: a column of height `k` meets the rows `i < k`, and there are `k` of them
  -- in `Fin (card n)` unless `κ τ k = 0`.
  calc ∑ i : Fin (card n), ∑ k ∈ Ioo (i : ℕ) (card n'), κ τ k
    _ = ∑ k ∈ range (card n'), ∑ _i ∈ {i : Fin (card n) | i < k}, κ τ k := sum_comm' (by grind)
    _ = ∑ k ∈ range (card n'), k * κ τ k := by
        refine sum_congr rfl fun k hk ↦ ?_
        have h_height : k ≤ card n ∨ κ τ k = 0 := by grind [FitsRanks]
        simpa [Fin.card_filter_val_lt] using h_height

section

variable {E n n' : Type} [Field E] [CMType E] [WeilData E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {κ : InfinitePlace E → ℕ → ℕ} {eb e : InfinitePlace E → ℤ}
  (V : Space E n s) (T : Space E n' s') (a b : AutChar E) (ea : InfinitePlace E → ℤ)
  (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ)

/-! ### The Fock polynomial and the finite Weil representation -/

/-- For a covector A and a vector ξ, the polynomial Aᵀ S_κ(z) ξ in the entries of the n′ × n
matrices z_τ, one for each infinite place τ, where S_κ = `schur κ`. S_κ(z) has rows indexed by
`WeylIndex n' κ` and columns by `WeylIndex n κ`, and its entries are polynomials in the z_τ. -/
def schurCoeffPoly {E : Type} [Field E] [NumberField E] {κ : InfinitePlace E → ℕ → ℕ}
    (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ) : MvPolynomial (InfinitePlace E × n' × n) ℂ :=
  C ∘ A ⬝ᵥ schur κ (fun τ : InfinitePlace E ↦ of fun (b : n') (c : n) ↦ X (τ, b, c)) *ᵥ C ∘ ξ

/-- The finite Heisenberg operator `New.Space.finHeisenbergOp` of a vector x over the finite adeles,
restricted to the finite part 𝒮_f of 𝒮(V). -/
@[simps! apply_coe]
def Space.heisenbergFinPart (x : n → 𝔸f E) : Module.End ℂ V.finitePart :=
  LinearMap.restrict (V.finHeisenbergOp x) fun _ ↦ finHeisenbergOp_mem_finitePart x

/-- The Weil representation `pairWeil V T a b` at the finite points, restricted to the finite part
of 𝒮(Hom(V, T)). -/
@[simps! apply_apply_coe]
def pairWeilFinite : Gf E n × Gf E n' →* Module.End ℂ (V.hom T).finitePart where
  toFun p :=
    LinearMap.restrict (pairWeil V T a b ((1, p.1), 1, p.2)).toLinearMap fun f hf ↦ by
      -- Up to a scalar, `pairWeil` is `ω` at a point whose infinite part is trivial (`onHom_fin`).
      refine (finitePart _).smul_mem _ ?_
      rw [onHom_fin]
      exact omega_mem_finitePart _ hf
  map_one' := by
    ext
    simp [Prod.mk_one_one]
  map_mul' p q := by
    ext f : 2
    change _ = pairWeil V T a b _ (pairWeil V T a b _ f)
    simp [rep_apply_apply]

variable (n n' κ e) in
/-- An abstract theta kernel with data in S. It consists of a representation ω of G_f × G'_f on S,
and a linear map `jetMap` from S to linear maps from functions on `WeylIndex n κ` to functions on
`WeylIndex n' κ`, equivariant for the rational points Γ × Γ' in weight e on the source and ea on
the target; every datum has an open stabiliser. The subgroup K does not enter the fields: it is the
level at which `New.Kernel.lift` integrates. -/
structure Kernel (K : Subgroup (Gf E n)) (S : Type*) [AddCommGroup S] [Module ℂ S] where
  /-- The action of the finite points `G_f × G'_f` on the data. -/
  ω : Representation ℂ (Gf E n × Gf E n') S
  /-- The jet map of a datum, a linear map from vectors of rank `n` to vectors of rank `n'`. -/
  jetMap : S →ₗ[ℂ] (WeylIndex n κ → ℂ) →ₗ[ℂ] WeylIndex n' κ → ℂ
  /-- The jet map is equivariant for the rational points `Γ × Γ'`:
  `jetMap (ω (γ, δ) Φ) (weightRep κ e γ v) = weightRep κ ea δ (jetMap Φ v)`. -/
  equivariant (γ : U (stdSpace E n).J) (δ : U (stdSpace E n').J) (Φ : S) (v : WeylIndex n κ → ℂ) :
      jetMap (ω (stdEmbFin γ, stdEmbFin δ) Φ) ((stdSpace E n).weightRep κ e γ v) =
        (stdSpace E n').weightRep κ ea δ (jetMap Φ v)
  /-- Every datum Φ has an open stabiliser: `g ↦ ω g Φ` is invariant under an open subgroup. -/
  isOpen_stabilizer (Φ : S) : (rightStabilizer (ω · Φ)).IsOpen

end

variable {E n n' : Type} [Field E] [CMType E] [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {κ : InfinitePlace E → ℕ → ℕ}
  {eb e ea : InfinitePlace E → ℤ}

namespace Kernel

variable {K : Subgroup (Gf E n)} {S : Type*} [AddCommGroup S] [Module ℂ S]
  (k : Kernel n n' κ e ea K S)

/-- The representation `k.ω` of `Gf E n × Gf E n'` on `S` is multiplicative. -/
@[local simp]
lemma omega_omega (p q : Gf E n × Gf E n') (Φ : S) : k.ω p (k.ω q Φ) = k.ω (p * q) Φ := by
  simp

/-- Let `k` be an abstract theta kernel (`New.Kernel`) over a CM field `E`, with a representation
`ω` of `G_f × G'_f` on the data `S` and a jet map `jetMap` from data to linear maps from functions
on `WeylIndex n κ` to functions on `WeylIndex n' κ`. For a datum `Φ`, an algebraic form `φ` of
weight `(κ, e)` and `h ∈ G'_f`, the integrand `g ↦ jetMap(ω(g, h)Φ)(φ(g))` of the theta lift lies in
`New.smoothInvariants stdRatPoints`. In words, it is left invariant under the rational points
`U_n(E)`, and its stabiliser under right translation is open. -/
@[simp]
lemma integrand_mem_smoothInvariants (Φ : S) (φ : AlgForm n κ e) (h : Gf E n') :
    (fun g : Gf E n ↦ k.jetMap (k.ω (g, h) Φ) (φ.val g)) ∈ smoothInvariants stdRatPoints := by
  -- Left invariance follows from `equivariant` at `(γ, 1)`; openness from intersecting stabilisers.
  refine ⟨?_, (rightStabilizer φ.val ⊓
      comap (.inl _ _) (rightStabilizer fun g ↦ k.ω g Φ)).isOpen_mono
    (fun a ⟨ha_φ, ha_Φ⟩ ↦ mem_rightStabilizer.2 fun g ↦ by
      simpa [mem_rightStabilizer.1 ha_φ g] using
        congrArg (k.jetMap · (φ.val g)) (mem_rightStabilizer.1 (mem_comap.1 ha_Φ) (g, h)))
    (.inter φ.property.1 ((k.isOpen_stabilizer Φ).preimage (.prodMk_left 1)))⟩
  rintro _ ⟨γ, rfl⟩ g
  simpa [φ.property.2 γ] using k.equivariant γ 1 (k.ω (g, h) Φ) (φ.val g)

variable [IsLevel K]

/-- The theta lift with datum Φ. An algebraic form φ of weight (κ, e) goes to the algebraic form
h ↦ ∫ jetMap(ω(g,h)Φ)(φ(g)) dg of weight (κ, ea). The integral is over Γ\G_f, Γ the rational
points, for the Haar measure with vol K = 1 (`New.classIntegral`). -/
def lift : S →ₗ[ℂ] AlgForm n κ e →ₗ[ℂ] AlgForm n' κ ea := by
  refine LinearMap.mk₂ ℂ
    (fun Φ φ ↦
      ⟨fun h ↦ classIntegral stdRatPoints K fun g ↦ k.jetMap (k.ω (g, h) Φ) (φ.val g), ?_,
        fun γ h ↦ ?_⟩)
    (fun Φ Φ' φ ↦ ?addDatum) (fun c Φ φ ↦ ?smulDatum)
    (fun Φ φ φ' ↦ ?addForm) fun c Φ φ ↦ ?smulForm
  · -- Smoothness: the lift is fixed by the open subgroup of the `a` with `(1, a)` fixing `Φ`.
    refine (comap (.inr _ _) (rightStabilizer fun g ↦ k.ω g Φ)).isOpen_mono (fun a ha h ↦ ?_)
      ((k.isOpen_stabilizer Φ).preimage (.prodMk_right 1))
    simp [← (ha ⟨·, h⟩)]
  · -- Equivariance: the action of `γ` commutes with the integral, and `equivariant` at `(1, γ)`
    -- moves it into `k.ω`.
    exact classIntegral_map_mul_right (weightRep κ ea _ γ).toAddMonoidHom 1
      (k.integrand_mem_smoothInvariants Φ φ h) (by simp [← k.equivariant 1])
  case addDatum | addForm =>
    ext : 2
    simp [classIntegral_add, ← Pi.add_def]
  case smulDatum | smulForm =>
    ext h : 2
    exact classIntegral_map_mul_right (DistribSMul.toAddMonoidHom _ c) 1
      (k.integrand_mem_smoothInvariants Φ φ h) (by simp)

/-- Equivariance of the theta lift: the lift with datum ω(a,b)Φ of the right translate of φ by a
is the right translate by b of the lift of φ with datum Φ. -/
lemma lift_equivariant (a : Gf E n) (b : Gf E n') (Φ : S) (φ : AlgForm n κ e) :
    k.lift (k.ω (a, b) Φ) (algFormRep κ e a φ) = algFormRep κ ea b (k.lift Φ φ) := by
  -- The integral over `g` is invariant under the right translation `g ↦ g * a`.
  ext h : 2
  have h_shift (g : Gf E n) : k.jetMap (k.ω (g, h) (k.ω (a, b) Φ))
      ((algFormRep κ e a φ).val g) = k.jetMap (k.ω (g * a, h * b) Φ) (φ.val (g * a)) := by simp
  exact classIntegral_map_mul_right (.id _) a (k.integrand_mem_smoothInvariants Φ φ (h * b)) h_shift

end Kernel

/-- For a unitary matrix `u ∈ USign 1`, the entrywise complex conjugate of `u⁻¹` equals `uᵀ`. -/
lemma coe_map_conj_inv_eq_transpose (u : USign (1 : n → ℤˣ)) :
    (u.val⁻¹.map (starRingEnd ℂ)).val = uᵀ := by
  -- For the identity form the inverse of `u` is its conjugate transpose.
  have h_inv : ((u.val⁻¹ : GL n ℂ) : Matrix n n ℂ) = ((u.val : GL n ℂ) : Matrix n n ℂ)ᴴ := by
    simpa [signMatrix_one] using U.form_mul_inv_eq u
  change ((u.val⁻¹ : GL n ℂ) : Matrix n n ℂ)ᴴᵀ = uᵀ
  rw [h_inv, conjTranspose_conjTranspose]

omit [DecidableEq n] [DecidableEq n'] in
/-- For a covector A, a vector ξ and a power series F, A paired with the Schur jet matrix of F
applied to ξ is the jet of F along the polynomial Aᵀ S_κ(z) ξ. -/
lemma dotProduct_schurJet_mulVec {E : Type} [Field E] [NumberField E]
    {κ : InfinitePlace E → ℕ → ℕ} (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ)
    (F : MvPowerSeries (InfinitePlace E × n' × n) ℂ) :
    A ⬝ᵥ schurJet κ F *ᵥ ξ = jetPairing (schurCoeffPoly A ξ) F := by
  simp [schurCoeffPoly, schurJet, dotProduct, mulVec, C_mul', mul_comm]

/-- Rewriting the double sum `∑ i, ∑ j, A i b * (B c j * W i j)` as the `(b, c)` entry of
`Aᵀ * (of W * Bᵀ)`. -/
private lemma of_sum_mul_mul_eq_transpose_mul_transpose {R : Type*} [CommSemiring R]
    {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix m₁ m₁ R) (B : Matrix m₂ m₂ R) (W : m₁ → m₂ → R) :
    (of fun (b : m₁) (c : m₂) ↦ ∑ i : m₁, ∑ j : m₂, A i b * (B c j * W i j)) =
      Aᵀ * (of W * Bᵀ) := by
  ext b c
  simp only [of_apply, Matrix.mul_apply, transpose_apply, Finset.mul_sum, mul_comm]

/-- When the diagram fits both ranks, evaluating `schurCoeffPoly A ξ` at z gives Aᵀ S_κ(z) ξ,
where z_τ has entries z(τ, b, c). -/
lemma eval_schurCoeffPoly {E n n' : Type} [Field E] [NumberField E] [Fintype n] [Fintype n']
    {κ : InfinitePlace E → ℕ → ℕ} (hκ : FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ)
    (z : InfinitePlace E × n' × n → ℂ) (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ) :
    eval z (schurCoeffPoly A ξ) =
      A ⬝ᵥ schur κ (fun τ : InfinitePlace E ↦ of fun (b : n') (c : n) ↦ z ⟨τ, b, c⟩) *ᵥ ξ := by
  classical
  simp [schurCoeffPoly, dotProduct, mulVec, map_schur hκ]

section LiftWeight

variable (hκ : IsLiftWeight n n' κ eb e)
include hκ

/-- Let `E` be a CM field, and assume `IsLiftWeight n n' κ eb e`: `card n < card n'`,
no column has height strictly between them, and `e τ = eb τ + κ τ (card n)`. For real points `x` of
U(n) and `y` of U(n') (signs `1`), the real Weil representation `realPairWeil ea eb` acts by
`∏_w (det y_w)^{ea_w} (det x_w)^{−eb_w}` times the Fock operator of `z ↦ y z x⁻¹`, and it sends
`schurCoeffPoly A ξ = Aᵀ S_κ(z) ξ` to `schurCoeffPoly (A ᵥ* conjWeylMatrix κ ea y⁻¹) (conjWeylRep κ
e x ξ)`. That is, `y⁻¹` acts on the covector `A` and `x` acts on the vector `ξ` by the conjugate
Weyl representations of weights `(κ, ea)` and `(κ, e)`. -/
lemma realPairWeil_schurCoeffPoly (x : GInf E (1 : n → ℤˣ)) (y : GInf E (1 : n' → ℤˣ))
    (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ) :
    realPairWeil (s := 1) (s' := 1) ea eb (x, y) (schurCoeffPoly A ξ) =
      schurCoeffPoly (A ᵥ* conjWeylMatrix κ ea y⁻¹) (conjWeylRep κ e x ξ) := by
  -- By `realPairWeil_polyVector`, `(x⁻¹, y)` substitutes `yᵀ z xᵀ` for `z`, times powers of `det x`
  -- and `det y`; `schur κ` turns this product into the actions on `A` and on `ξ`.
  obtain ⟨x, rfl⟩ := inv_surjective x
  have h_parts : FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ ∧ card n < card n' ∧
      e = fun τ ↦ eb τ + κ τ (card n) := hκ
  obtain ⟨h_fits, h_lt, rfl⟩ := h_parts
  -- `schur_mul_right`, with its exponent of `det (g τ)` computed from `card n < card n'`.
  have h_schur_mul (z : InfinitePlace E → Matrix n' n ℂ) (g : InfinitePlace E → Matrix n n ℂ) :
      schur κ (fun τ ↦ z τ * g τ) = (∏ τ, (g τ).det ^ κ τ (card n)) • (schur κ z * schur κ g) := by
    simpa [schurDetExp, h_lt] using schur_mul_right h_fits z g
  ext w
  -- Evaluate both polynomials at `w` and collect the Schur matrices on the right into one;
  -- determinants of transposes are left for the next step. `aeval_def` must act first (`↓`):
  -- otherwise the substitution stays unexpanded. Without `-map_inv` and `-val_map_apply` the
  -- conjugated inverses leave the form that `coe_map_conj_inv_eq_transpose` rewrites.
  simp [realPairWeil_polyVector, ↓aeval_def, ← eval_assoc, eval_schurCoeffPoly hκ.1,
    conjWeylRep, weylRep, -map_inv, mul_smul, coe_map_conj_inv_eq_transpose, Units.smul_def,
    -val_map_apply, _root_.zpow_add, -det_transpose, -map_smul, dotProduct_mulVec,
    ← h_schur_mul, prod_mul_distrib, principalMinor_of_forall,
    DiscreteSeries.principalMinor_of_forall_not]
  -- Both sides are now the same multiple of `Aᵀ S_κ(yᵀ w xᵀ) ξ`.
  simp [fun (u : InfinitePlace E × n' × n → ℂ) (τ : InfinitePlace E) ↦
    of_sum_mul_mul_eq_transpose_mul_transpose ((y τ : GL n' ℂ) : Matrix n' n' ℂ)
      ((x τ : GL n ℂ) : Matrix n n ℂ) (fun i j ↦ u (τ, i, j)),
    vecMul_smul, field, ← schur_mul_left h_fits]

end LiftWeight

variable [WeilData E]

omit [DecidableEq n] [DecidableEq n'] in
/-- If the ranks fit `κ` (`New.FitsRanks`), scaling the entries of the variable matrices `z τ` by
`c` multiplies each entry of `schur κ z` by `c` to the number of boxes in the columns of height
below `card n'`. -/
lemma aeval_smul_X_schur {Φ : Type} [Fintype Φ] [DecidableEq Φ] {κ : Φ → ℕ → ℕ}
    (h_fits : FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ) (c : ℂ) (i' : WeylIndex n' κ)
    (i : WeylIndex n κ) :
    aeval (R := ℂ) (fun x : Φ × n' × n ↦ c • X (R := ℂ) x)
        (schur κ (fun τ : Φ ↦ of fun (b : n') (a : n) ↦ X (τ, b, a)) i' i) =
      c ^ boxes κ (card n') •
        schur κ (fun τ : Φ ↦ of fun (b : n') (a : n) ↦ X (τ, b, a)) i' i := by
  classical
  let R : Type := MvPolynomial (Φ × n' × n) ℂ
  have h_smul : schur κ (fun τ ↦ (C c : R) • of fun (b : n') (a : n) ↦ (X (τ, b, a) : R)) =
      (C c : R) ^ boxes κ (card n') • schur κ fun τ ↦ of fun b a ↦ (X (τ, b, a) : R) := by
    rw [schur_smul h_fits, prod_pow_eq_pow_sum]
  simpa [map_schur h_fits, ← C_mul', smul_of, Pi.smul_def] using congrFun₂ h_smul i' i

omit [DecidableEq n] [DecidableEq n'] in
/-- If the ranks fit `κ` (`New.FitsRanks`), the entries of `schur κ z` are homogeneous polynomials
in the entries of the variable matrices `z τ`. The degree is the number of boxes in the columns of
height below `card n'`. -/
lemma isHomogeneous_schur {Φ : Type} [Fintype Φ] [DecidableEq Φ] {κ : Φ → ℕ → ℕ}
    (h_fits : FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ) (i' : WeylIndex n' κ) (i : WeylIndex n κ) :
    (schur κ (fun τ : Φ ↦ of fun (b : n') (a : n) ↦ X (τ, b, a)) i' i :
      MvPolynomial (Φ × n' × n) ℂ).IsHomogeneous (boxes κ (card n')) :=
  isHomogeneous_iff_aeval_smul_X.2 fun c _ ↦ aeval_smul_X_schur h_fits c i' i

/-- If the ranks fit `κ` (`New.FitsRanks`), scaling the variables of the Taylor series of `f` by
`c` multiplies its Schur jet matrix by `c` to the number of boxes in the columns of height below
`card n'`. -/
lemma schurJet_jetSeries_eq_smul (hκ : FitsRanks (fun _ ↦ n) (fun _ ↦ n') κ) (c : ℂ)
    (f : 𝒮 ((stdSpace E n).hom (stdSpace E n'))) :
    schurJet κ (jetSeries ((stdSpace E n).hom (stdSpace E n')) c f) =
      c ^ boxes κ (Fintype.card n') •
        schurJet κ (jetSeries ((stdSpace E n).hom (stdSpace E n')) 1 f) := by
  -- An entry of the jet matrix is the theta functional at the Fock vector of an entry of
  -- `schur κ (c • z)`, and `c` comes out of that entry.
  ext i' i
  simp [schurJet, aeval_smul_X_schur hκ c, aeval_X_left_apply]

/-- The theta function of a Schur coefficient is a matrix coefficient of the jet matrix. Assume
`IsLiftWeight n n' κ eb e`, and let the characters `a`, `b` have weights `ea`, `eb`, with ψ, ψ' the
attached characters of the residue fields at the finite places. Let `v` be the Fock vector of
`schurCoeffPoly A ξ`, and move `v ⊗ f` by the adelic points `(x, g)` and `(y, h)`. The theta
functional of the result, times `c` to the number of boxes, is `Aᵀ y⁻¹ k x ξ`. Here `k` is the jet
matrix at the scale `c` of the translate of `f` by the finite parts `(g, h)`, and the real parts
`x`, `y` act in the weights `(κ, e)`, `(κ, ea)`. -/
lemma theta_pairWeil_schurCoeffPoly (hκ : IsLiftWeight n n' κ eb e) (c : ℂ) {a b : AutChar E}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ') (x : GInf E (1 : n → ℤˣ)) (g : Gf E n) (y : GInf E (1 : n' → ℤˣ))
    (h : Gf E n') (A : WeylIndex n' κ → ℂ) (ξ : WeylIndex n κ → ℂ)
    (f : 𝒮 ((stdSpace E n).hom (stdSpace E n'))) :
    c ^ boxes κ (card n') * ((stdSpace E n).hom (stdSpace E n')).θ
        (pairWeil (stdSpace E n) (stdSpace E n') a b ((x, g), y, h)
          (integrated ((stdSpace E n).hom (stdSpace E n'))
            (polyVector (realSigns E (homSigns 1 1)) (schurCoeffPoly A ξ)) f)) =
      A ⬝ᵥ conjWeylRep κ ea y⁻¹
        (schurJet κ (jetSeries ((stdSpace E n).hom (stdSpace E n')) c
          (pairWeil (stdSpace E n) (stdSpace E n') a b ((1, g), 1, h) f)) *ᵥ
            conjWeylRep κ e x ξ) := by
  -- The real parts act on the polynomial through `A` and `ξ`, the finite parts act on `f`, and the
  -- theta functional of a polynomial tensored with a datum is a jet of its Taylor series.
  rw [pairWeil_integrated_all, realPairWeil_schurCoeffPoly hκ, schurJet_jetSeries_eq_smul hκ.1 c]
  simp [conjWeylRep, dotProduct_mulVec, ↓dotProduct_schurJet_mulVec, -mulVec_mulVec, smul_mulVec,
    aeval_X_left_apply]

/-- Coefficient identity for rational equivariance of the jet matrix: pairing a covector `A` with
the jet matrix of `f` translated by rational points `(γ, γ')` gives the same value as at `(1, 1)`,
since both sides equal `c ^ boxes κ (card n')` times the theta function of `schurCoeffPoly A v`
tensored with `f`. -/
lemma dotProduct_conjWeylRep_schurJet_pairWeil (hκ : IsLiftWeight n n' κ eb e) (c : ℂ)
    {a b : AutChar E} {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ}
    (ha : a.HasWeight ea ψ) (hb : b.HasWeight eb ψ')
    (γ : U (stdSpace E n).J) (γ' : U (stdSpace E n').J)
    (A : WeylIndex n' κ → ℂ) (v : WeylIndex n κ → ℂ)
    (f : ((stdSpace E n).hom (stdSpace E n')).finitePart) :
    A ⬝ᵥ conjWeylRep κ ea ((stdSpace E n').ratEmbed γ').1⁻¹
        (schurJet κ (((stdSpace E n).hom (stdSpace E n')).jetSeries c
          (pairWeil (stdSpace E n) (stdSpace E n') a b ((1, stdEmbFin γ), 1, stdEmbFin γ') f.val))
          *ᵥ conjWeylRep κ e ((stdSpace E n).ratEmbed γ).1 v) =
      A ⬝ᵥ schurJet κ (((stdSpace E n).hom (stdSpace E n')).jetSeries c f.val) *ᵥ v := by
  let V : Space E (n' × n) (homSigns 1 1) := (stdSpace E n).hom (stdSpace E n')
  let F : 𝒮 V := V.integrated (polyVector (realSigns E (homSigns 1 1)) (schurCoeffPoly A v)) f
  have h_inv :
      V.θ (pairWeil (stdSpace E n) (stdSpace E n') a b
        ((stdSpace E n).ratEmbed γ, (stdSpace E n').ratEmbed γ') F) = V.θ F := by
    simpa using pairWeil_of_mem_Gamma _ _ a b ⟨γ, rfl⟩ ⟨γ', rfl⟩ F 0
  calc
    _ = c ^ boxes κ (card n') * V.θ (pairWeil (stdSpace E n) (stdSpace E n') a b
          ((stdSpace E n).ratEmbed γ, (stdSpace E n').ratEmbed γ') F) :=
      (theta_pairWeil_schurCoeffPoly hκ c ha hb ((stdSpace E n).ratEmbed γ).1 (stdEmbFin γ)
        ((stdSpace E n').ratEmbed γ').1 (stdEmbFin γ') A v f).symm
    _ = c ^ boxes κ (card n') * V.θ F := by rw [h_inv]
    _ = _ := by
      simpa only [Prod.mk_one_one, map_one, inv_one, one_apply_eq_self]
        using theta_pairWeil_schurCoeffPoly hκ c ha hb 1 1 1 1 A v f

/-- The theta kernel of the definite pair `stdSpace E n`, `stdSpace E n'`, for characters `a`, `b`
of weights `ea`, `eb` and a subgroup `K` of the finite points. The data are the finite part of
𝒮(Hom), with the action `pairWeilFinite (stdSpace E n) (stdSpace E n') a b` of the finite points. A
datum `f` gives a linear map from vectors of weight `(κ, e)` in rank `n` to those of weight
`(κ, ea)` in rank `n'`. Its matrix is `schurJet κ (jetSeries _ c f)`: the jets along `schur κ` of
the Taylor series of the theta function of `f`, with derivatives scaled by `c`. -/
def thetaKernel (hκ : IsLiftWeight n n' κ eb e) (c : ℂ) {a b : AutChar E}
    {ψ ψ' : (w : FinPlace E) → MulChar (ResField w) ℂ} (ha : a.HasWeight ea ψ)
    (hb : b.HasWeight eb ψ') (K : Subgroup (Gf E n)) :
    Kernel n n' κ e ea K ((stdSpace E n).hom (stdSpace E n')).finitePart where
  ω := pairWeilFinite (stdSpace E n) (stdSpace E n') a b
  jetMap := Matrix.toLin'.1 ∘ₗ schurJet κ ∘ₗ jetSeries ((stdSpace E n).hom (stdSpace E n')) c ∘ₗ
    (finitePart ((stdSpace E n).hom (stdSpace E n'))).subtype
  equivariant γ γ' f v := by
    -- Pair both sides with a covector `A`. By `dotProduct_conjWeylRep_schurJet_pairWeil`, the
    -- coefficients at `(γ, γ')` and at `(1, 1)` agree because `γ` and `γ'` are rational.
    let V : Space E (n' × n) (homSigns 1 1) := (stdSpace E n).hom (stdSpace E n')
    let x : GInf E (1 : n → ℤˣ) := ((stdSpace E n).ratEmbed γ).1
    let y : GInf E (1 : n' → ℤˣ) := ((stdSpace E n').ratEmbed γ').1
    let f' : 𝒮 V :=
      pairWeil (stdSpace E n) (stdSpace E n') a b ((1, stdEmbFin γ), 1, stdEmbFin γ') f.val
    change schurJet κ (V.jetSeries c f') *ᵥ conjWeylRep κ e x v =
      conjWeylRep κ ea y (schurJet κ (V.jetSeries c f.val) *ᵥ v)
    have h_eq : conjWeylRep κ ea y⁻¹ (schurJet κ (V.jetSeries c f') *ᵥ conjWeylRep κ e x v) =
        schurJet κ (V.jetSeries c f.val) *ᵥ v :=
      dotProduct_eq _ _ fun A ↦ by
        rw [dotProduct_comm,
          dotProduct_conjWeylRep_schurJet_pairWeil hκ c ha hb γ γ' A v f, dotProduct_comm]
    rw [← h_eq, Representation.self_inv_apply]
  isOpen_stabilizer f := by
    -- The stabiliser of `f` contains an open subgroup `L × L'`.
    obtain ⟨L, L', h_fix⟩ := exists_level_pairWeil a b f.property
    refine isOpen_mono ?_ (L.prod L').isOpen'
    simp_all [LE.le, mem_prod, Subtype.ext_iff]

end New

end
