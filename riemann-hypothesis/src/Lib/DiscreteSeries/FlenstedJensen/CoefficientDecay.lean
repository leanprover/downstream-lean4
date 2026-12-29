module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
public import Lib.DiscreteSeries.FlenstedJensen.CasimirEigenfunction
import Lib.DiscreteSeries.FlenstedJensen.PsiKTypes
import Lib.DiscreteSeries.Holomorphic.HighestVectorExtension
import Lib.DiscreteSeries.Holomorphic.MaximalCompactMinors
import Lib.General.LinearAlgebra.PolarDecomposition

/-!
# Determinant bounds and decay of the discrete series coefficient c_λ

Let `G = New.USign ε` be the unitary group of `diag ε`, let `l = 2λ` be a parameter, and let
`c_λ = New.HCParam.dsCoeff l` be its discrete series matrix coefficient. Norms of matrices are
operator norms on Euclidean space, and `a_g = New.blockDiagPart ε g` is the block diagonal part of
`g`. When `l` has gap `h`, Fischer's inequality gives `|c_λ(g)|² |det a_g|^h ≤ 1`, and the lower
bound `(‖g‖/2)² ≤ |det a_g|` turns this into polynomial decay of `c_λ`.

## Main definitions and results

* `New.DiscreteSeries.norm_dsCoeff_le_pow`: if `l` has gap `h` (`New.HCParam.HasGap`) and `n` is
  nonempty, then |c_λ(g)| ≤ (2/‖g‖)^c for natural numbers c ≤ h.
-/

@[expose] public section

noncomputable section

namespace New

/-!
## The determinant of the block diagonal part a_g

* `New.norm_det_blockDiagPart`: `|det a_g|` is the square of the absolute value of the minor on the
  indices of either sign; so the principal minor of g ∈ U(diag ε) on {i | ε i = σ}, for either sign
  σ, is nonzero (`New.U.principalMinor_sign_ne_zero`).
-/

section BlockDiagonalDet

open Matrix Norms.L2Operator MatrixOrder CStarAlgebra Finset Real Unitary Complex U CStarRing

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- For `g` in `U(diag ε)` and either sign `σ`, the determinant of the block diagonal part of `g`
(its entries `g i j` with `ε i = ε j`, zero elsewhere) has absolute value the square of that of the
principal minor of `g` on `{i | ε i = σ}` (the determinant of the submatrix on these indices). -/
theorem norm_det_blockDiagPart (σ : ℤˣ) (g : USign ε) :
    ‖(blockDiagPart ε g).det‖ = ‖principalMinor g (ε · = σ)‖ ^ 2 := by
  -- `blockDiagPart ε g` is block diagonal with the two principal blocks of `g`, whose minors have
  -- equal norm.
  have h_zero : ∀ i : n, ¬ε i = σ → ∀ j : n, ε j = σ → blockDiagPart ε g i j = 0 := by
    aesop (add simp blockDiagPart)
  -- there are only two signs, so `ε` is constant on the complement of `{i | ε i = σ}` as well
  have h_block (p : n → Prop) (hp : ∀ i j : n, p i → p j → ε i = ε j) :
      (blockDiagPart ε g).toBlock p p = g.val.val.toBlock p p :=
    ext fun i j ↦ ite_eq_left (hp i j i.prop j.prop)
  calc
    _ = ‖principalMinor g (ε · = σ)‖ * ‖principalMinor g (¬ε · = σ)‖ := by
      simp [twoBlockTriangular_det _ _ h_zero, principalMinor, h_block (ε · = σ) (by grind),
        h_block (¬ε · = σ) (by simp +contextual [Int.units_ne_iff_eq_neg])]
    _ = ‖principalMinor g (ε · = σ)‖ ^ 2 := by simp [principalMinor_compl, sq]

@[simp]
theorem U.principalMinor_sign_ne_zero (σ : ℤˣ) (g : USign ε) : principalMinor g (ε · = σ) ≠ 0 := by
  -- if the minor vanished, so would the determinant of the invertible matrix `blockDiagPart ε g`
  intro h_zero
  simpa [h_zero] using norm_det_blockDiagPart σ g

/-- For `k ∈ maxCompactU ε` and hermitian `z ∈ USign ε`, the determinant of
`blockDiagPart ε (k * z)` has norm `∏ x, 2⁻¹ * |ev x + (ev x)⁻¹|`, where `ev` are the eigenvalues
of `z`. -/
private lemma norm_det_blockDiagPart_mul_of_isHermitian (k : maxCompactU ε) (z : USign ε)
    (hz : z.val.val.IsHermitian) :
    ‖(blockDiagPart ε (k * z : USign ε)).det‖ =
      ∏ x : n, 2⁻¹ * |hz.eigenvalues x + (hz.eigenvalues x)⁻¹| := by
  have h_block : blockDiagPart ε z = hz.cfc fun x : ℝ ↦ 2⁻¹ * (x + x⁻¹) := by
    rw [← hz.cfc_eq, cfc_const_mul .., cfc_add .., cfc_id' .., cfc_inv_id _]
    -- with `J = signMatrix ε`: the left side is `(z + J z J) / 2`, and `z⁻¹ = J zᴴ J = J z J`
    simp [blockDiagPart_eq, inv_coe_eq_mul_conjTranspose_mul, hz.eq, ← ext_iff]
  -- the excluded simp lemmas would rewrite the conjugation and casts before `det` is evaluated
  simp [← mem_maxCompactU, h_block, IsHermitian.cfc, -conjStarAlgAut_apply, -ofReal_mul]

open ComplexOrder in
/-- For a positive definite matrix `z ∈ USign ε` on a nonempty index set, both `‖z‖` and `‖z‖⁻¹`
appear among the eigenvalues of `z`. -/
private lemma norm_and_inv_mem_range_eigenvalues [Nonempty n] (z : USign ε)
    (hz : z.val.val.PosDef) :
    ‖z.val.val‖ ∈ Set.range hz.1.eigenvalues ∧ ‖z.val.val‖⁻¹ ∈ Set.range hz.1.eigenvalues := by
  have h_spec : spectrum ℝ z.val.val = Set.range hz.1.eigenvalues :=
    hz.1.spectrum_real_eq_range_eigenvalues
  -- stated once, so that the default `cfc_tac` does not search for it twice below
  have hz_nonneg : (0 : Matrix n n ℂ) ≤ z.val.val := hz.posSemidef.nonneg
  refine ⟨h_spec.le (norm_mem_spectrum_of_nonneg _ hz_nonneg), ?_⟩
  -- `‖z⁻¹‖ = ‖z‖` lies in the spectrum of `z⁻¹`
  rw [← h_spec, ← norm_inv z]
  exact spectrum.inv₀_mem
    (norm_mem_spectrum_of_nonneg _ (CFC.inv_nonneg_of_nonneg _ hz_nonneg))

/-- For `g` in `U(diag ε)`, the determinant of the block diagonal part of `g` has absolute value at
least `(‖g‖ / 2)²`, where `‖g‖` is the L² operator norm. -/
theorem sq_le_norm_det_blockDiagPart (g : USign ε) [Nonempty n] :
    (‖g.val.val‖ / 2) ^ 2 ≤ ‖(blockDiagPart ε g).det‖ := by
  -- Write `g = k * z` with `k` in `maxCompactU ε` and `z` positive definite. The block diagonal
  -- part of `z` is `(z + z⁻¹) / 2`, so its determinant is the product of `(x + x⁻¹) / 2` over the
  -- eigenvalues `x` of `z`. Each factor is at least 1, and `‖z‖`, `‖z‖⁻¹` are eigenvalues.
  obtain ⟨k, z, hz, rfl, -⟩ := exists_polar g
  let ev : n → ℝ := hz.1.eigenvalues
  -- the unitary factor `k` changes neither side
  have h_norm : ‖(k * z : USign ε).val.val‖ = ‖z.val.val‖ :=
    norm_mem_unitary_mul z.val.val (maxCompactU.mem_unitaryGroup k)
  obtain ⟨⟨i, _⟩, ⟨j, _⟩⟩ := norm_and_inv_mem_range_eigenvalues z hz
  have h_factor (x : n) : 1 ≤ 2⁻¹ * |ev x + (ev x)⁻¹| := by
    -- `(x + x⁻¹) / 2 = cosh (log x) ≥ 1` for the positive eigenvalue `x`
    have h_cosh := one_le_cosh (log (ev x))
    rw [cosh_log (hz.eigenvalues_pos x)] at h_cosh
    rwa [abs_of_nonneg (by linarith), inv_mul_eq_div]
  rw [h_norm, norm_det_blockDiagPart_mul_of_isHermitian k z hz.1]
  calc
    (‖z.val.val‖ / 2) ^ 2 ≤ ((‖z.val.val‖ + ‖z.val.val‖⁻¹) / 2) ^ 2 := by bound
    _ = ∏ x ∈ {i, j}, 2⁻¹ * |ev x + (ev x)⁻¹| := by
      -- if `i = j`, then `‖z‖ = ‖z‖⁻¹` and both sides are `1`
      rcases eq_or_ne i j with rfl | _ <;> grind [Finset.prod_pair]
    _ ≤ ∏ x, 2⁻¹ * |ev x + (ev x)⁻¹| :=
      Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
        (fun x _ ↦ zero_le_one.trans (h_factor x)) fun x _ _ ↦ h_factor x

end BlockDiagonalDet

/-!
## Decay bounds for c_λ

* `New.norm_dsCoeff_sq_mul_det_pow_le_one`: if `l` has gap `h` (`New.HCParam.HasGap`), then
  |c_λ(g)|² · |det a_g|^c ≤ 1 for natural numbers c ≤ h.
-/

section PsiDecay

open Matrix MeasureTheory Finset Real ComplexOrder Norms.L2Operator PosDef U

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {l : HCParam ε}

/-- For a positive definite matrix z and an integer vector w, the product `weightMinors w z` of
principal minors of z (divided by powers of det z) is positive. -/
theorem weightMinors_pos {z : Matrix n n ℂ} (hz : z.PosDef) (w : n → ℤ) : 0 < weightMinors w z := by
  -- Each factor is a principal minor of `z`, possibly divided by `det z`; all are positive.
  refine finprod_induction _ one_pos (fun _ _ ↦ mul_pos) fun t ↦ ?_
  simp [principalMinor, det_pos, hz, hz.submatrix, apply_ite]

/-- The block diagonal part of a positive definite element of `U(diag ε)` is positive definite. -/
private lemma blockDiagPart_posDef {g : USign ε} (hg_pos : g.val.val.PosDef) :
    (blockDiagPart ε g).PosDef := by
  -- The block diagonal part is the mean of `g` and `g⁻¹`.
  rw [← hg_pos.isHermitian]
  simp [blockDiagPart_eq, ← inv_coe_eq_mul_conjTranspose_mul, hg_pos, PosDef.add, PosDef.smul]

/-- Let `g` in U(diag ε) be positive definite with block diagonal part `a`. Suppose the indices
where `t ≤ μ i` are contained in those where `t ≤ v i`, and the added indices all have the same
sign. Then |Δ_{t≤v}(a)| ≤ |Δ_{t≤μ}(a)| · |Δ_{t≤μ}(g)| · |Δ_{v<t}(g)|, where Δ is the principal
minor on the indicated indices. -/
theorem norm_principalMinor_blockDiagPart_le {μ v : n → ℤ} (t : ℤ)
    (h_subset : ∀ i : n, t ≤ μ i → t ≤ v i)
    (h_sign : ∀ i j : n, μ i < t → t ≤ v i → μ j < t → t ≤ v j → ε i = ε j) {g : USign ε}
    (hg_pos : g.val.val.PosDef) :
    ‖principalMinor (blockDiagPart ε g) (t ≤ v ·)‖ ≤
      ‖principalMinor (blockDiagPart ε g) (t ≤ μ ·)‖ *
        (‖principalMinor g (t ≤ μ ·)‖ * ‖principalMinor g (v · < t)‖) := by
  -- Off `p` all signs agree, so there the block diagonal part coincides with `g`.
  let p (i : n) : Prop := t ≤ μ i ∨ v i < t
  have h_block : principalMinor (blockDiagPart ε g) (¬p ·) = principalMinor g (¬p ·) :=
    congrArg Matrix.det (ext fun i j ↦ ite_eq_left (by grind))
  -- Fischer's inequality for `a`, the passage to the complement, Fischer's inequality for `g`.
  calc
    _ ≤ ‖principalMinor (blockDiagPart ε g) (t ≤ μ ·)‖ *
          ‖principalMinor (blockDiagPart ε g) (¬p ·)‖ :=
      fischer_inequality (blockDiagPart_posDef hg_pos).posSemidef _ _ (by grind) (by grind)
    _ = ‖principalMinor (blockDiagPart ε g) (t ≤ μ ·)‖ * ‖principalMinor g p‖ := by
      simp [h_block, principalMinor_compl]
    _ ≤ _ := by grw [fischer_inequality hg_pos.posSemidef _ _ (by grind) fun _ ↦ .rfl]

/-- Let `l = 2λ` be a parameter of gap h (entries distinct and congruent to `card n - 1` mod 2, with
|λ i - λ j| ≥ h whenever ε i ≠ ε j), let c ≤ h be a natural number, and let `g` be a positive
definite element of U(diag ε) with block diagonal part `a` (the entries (i, j) with ε i = ε j). Then
`|det a| ^ c ≤ |m_{-λ-ρ}(g)|²`. Here λ + ρ is `paramAddRho l`, with ρ the half sum of all roots
positive for l, and m_w = `weightMinors w` is the product over integers t of the principal minors of
g on {i | t ≤ w_i}, each factor with t ≤ 0 divided by det g. -/
theorem norm_det_blockDiagPart_pow_le {h : ℕ} (hg : l.HasGap h) {c : ℕ} (hc : c ≤ h) (g : USign ε)
    (hg_pos : g.val.val.PosDef) :
    ‖(blockDiagPart ε g).det‖ ^ c ≤ ‖weightMinors (-paramAddRho l) g‖ ^ 2 := by
  -- With `μ = λ + ρ` and `v = μ + c` one has `m_v = m_μ · det ^ c`. The claim then reads
  -- `|m_v(a)| ≤ |m_μ(a) m_μ(g) m_v(g⁻¹)|`, which is proved factor by factor.
  -- (The form `ite True c 0` is the one that `weightMinors_add_ite` rewrites.)
  let a : Matrix n n ℂ := blockDiagPart ε g
  let μ : n → ℤ := paramAddRho l
  let v (i : n) : ℤ := μ i + (if True then ↑c else 0)
  have ha_pos : (blockDiagPart ε g).PosDef := blockDiagPart_posDef hg_pos
  suffices ‖weightMinors v a‖ ≤ ‖weightMinors μ a * weightMinors μ g * weightMinors v g⁻¹‖ by
    -- cancel `|m_μ(a)|`, using `m_v = m_μ · det ^ c` and `m_μ(g⁻¹) = m_{-μ}(g) = conj m_μ(g)`
    simpa [a, μ, v, principalMinor_of_forall, ↓weightMinors_add_ite, weightMinors_neg,
      weightMinors_unitary_inv, ha_pos.isAccretive, field, GeneralLinearGroup.det_ne_zero]
  -- Write each `weightMinors` as a product of minors over `-B < t ≤ B`; by
  -- `jacobi_complementary_minor` and `|det g| = 1`, a minor of `g⁻¹` has the norm of the
  -- complementary minor of `g`.
  obtain ⟨B, h_bounds⟩ : ∃ B : ℤ, ∀ i : n, (-B ≤ μ i ∧ μ i ≤ B) ∧ (-B ≤ v i ∧ v i ≤ B) := by
    simpa [abs_le] using Finite.exists_le (|μ| ⊔ |v|)
  have h_prod : (∏ t ∈ Ioc (-B) B, ‖principalMinor a (t ≤ v ·)‖) ≤
      ∏ t ∈ Ioc (-B) B, ‖principalMinor a (t ≤ μ ·)‖ *
        (‖principalMinor g (t ≤ μ ·)‖ * ‖principalMinor g (v · < t)‖) := by
    refine prod_le_prod₀ (fun t _ ↦ norm_nonneg _) fun t _ ↦
      norm_principalMinor_blockDiagPart_le t (fun i hi ↦ hi.trans (by simp [v])) ?_ hg_pos
    -- Where `μ < t ≤ μ + c` all signs agree, by the gap.
    grind [paramAddRho, HasGap, hg.mono hc]
  -- both sides of the goal are now `(|det a| ^ B)⁻¹` times the two sides of `h_prod`
  simpa [a, h_bounds, jacobi_complementary_minor, weightMinors_eq_det_zpow_mul_prod _ (-B) B,
    mul_assoc, ← prod_mul_distrib, GeneralLinearGroup.det_ne_zero] using
    mul_le_mul_of_nonneg_left h_prod (show (0 : ℝ) ≤ (‖a.det‖ ^ B)⁻¹ by positivity)

/-- The squared modulus `k ↦ ‖weightMinors μ k‖ ^ 2` is integrable on the compact group
`maxCompactU ε`. -/
lemma integrable_norm_weightMinors_sq (μ : n → ℤ) :
    Integrable (fun k : maxCompactU ε ↦ ‖weightMinors μ k‖ ^ 2) (haarK ε) :=
  DiscreteSeries.integrable_of_compactSpace
    (by fun_prop (disch := simp [GeneralLinearGroup.det_ne_zero]))

/-- For a parameter l = 2λ of gap h (entries of λ with different signs are at least h apart), a
natural number c ≤ h, and g in U(diag ε): |c_λ(g)|²·|det a_g|^c ≤ 1, where c_λ = `l.dsCoeff` is the
discrete series coefficient and a_g is the block diagonal part of g. -/
theorem norm_dsCoeff_sq_mul_det_pow_le_one {h : ℕ} (hg : l.HasGap h) {c : ℕ} (hc : c ≤ h)
    (g : USign ε) : ‖l.dsCoeff g‖ ^ 2 * ‖(blockDiagPart ε g).det‖ ^ c ≤ 1 := by
  -- In `dsCoeff_polar`, bound the denominator below by `norm_det_blockDiagPart_pow_le` and the
  -- numerator by `2 |a b| ≤ |a|² + |b|²`; both squares integrate to `kTypeNormSq`.
  obtain ⟨k, z, hz, h_polar, -⟩ := exists_polar g
  set D : ℝ := ‖(blockDiagPart ε g).det‖ ^ c with hD
  have hD_pos : 0 < D := by simp [hD]
  let f (u : maxCompactU ε) : ℝ := ‖weightMinors l.lowestKType u.val‖ ^ 2
  have h_int : Integrable f (haarK ε) := integrable_norm_weightMinors_sq l.lowestKType
  -- Factors from `K` on either side do not change `|det a|`, `a` the block diagonal part; so
  -- `g = k * z` and `u⁻¹ * z * u` have the same `D`.
  have h_denom (u : maxCompactU ε) :
      √D ≤ ‖weightMinors (-paramAddRho l) (u.val.val.valᴴ * z * u)‖ := by
    have h_conj_pos : (u⁻¹ * z * u : USign ε).val.val.PosDef := by
      simp [maxCompactU.coe_inv, hz.conjTranspose_mul_mul_same, mulVec_injective_of_isUnit]
    simpa [← mem_maxCompactU, sqrt_le_iff, hD, h_polar, ← maxCompactU.coe_inv] using
      norm_det_blockDiagPart_pow_le hg hc (u⁻¹ * z * u) h_conj_pos
  let F (u : maxCompactU ε) : ℂ :=
    weightMinors l.lowestKType (k * u.val) * starRingEnd ℂ (weightMinors l.lowestKType u) /
      weightMinors (-paramAddRho l) (u.val.val.valᴴ * z * u)
  have h_point (u : maxCompactU ε) : ‖F u‖ ≤ (f (k * u) + f u) / 2 / √D := by
    grw [norm_div, norm_mul, RCLike.norm_conj, ← h_denom u, ← two_mul_le_add_sq]
    simp [mul_assoc]
  have h_psi : ‖l.dsCoeff g‖ ≤ 1 / √D := by
    have h_formula : l.dsCoeff g = (∫ u, F u ∂haarK ε) / l.lowestKType.kTypeNormSq := by
      simpa [F, ← h_polar] using dsCoeff_polar hg k 1 hz
    grw [h_formula, norm_div, norm_integral_le_of_norm_le _ (.of_forall h_point)]
    · -- the two squares have the same integral `kTypeNormSq`, by invariance of `haarK`
      simp only [integral_div, integral_add (h_int.comp_mul_left k) h_int, add_self_div_two,
        integral_mul_left_eq_self f k, f]
      simp [field, abs_of_pos (kTypeNormSq_pos ..), div_self_le_one]
    · exact (((h_int.comp_mul_left k).add h_int).div_const 2).div_const _
  grw [h_psi, div_pow, sq_sqrt hD_pos.le, one_pow, one_div_mul_cancel hD_pos.ne']

/-- For nonempty n, a parameter l = 2λ of gap h, a natural number c ≤ h and g in U(diag ε):
|c_λ(g)| ≤ (2/‖g‖)^c, with the operator norm. -/
theorem DiscreteSeries.norm_dsCoeff_le_pow {h : ℕ} (hg : l.HasGap h) {c : ℕ} (hc : c ≤ h)
    (g : USign ε) [Nonempty n] : ‖l.dsCoeff g‖ ≤ (2 / ‖g.val.val‖) ^ c := by
  -- Use `(‖g‖ / 2)² ≤ |det a|`, `a` the block diagonal part of `g`, in the previous bound.
  have h_sq : (‖l.dsCoeff g‖ * (‖g.val.val‖ / 2) ^ c) ^ 2 ≤ 1 := by
    grw [mul_pow, pow_right_comm, sq_le_norm_det_blockDiagPart,
      norm_dsCoeff_sq_mul_det_pow_le_one hg hc]
  rwa [← inv_div, inv_pow, ← one_div, le_div_iff₀ (by simp), ← sq_le_one_iff₀ (by positivity)]

end PsiDecay

end New

end
