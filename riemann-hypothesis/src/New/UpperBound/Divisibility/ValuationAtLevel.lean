module

import Mathlib.Data.Rat.Cast.OfScientific
import TauCeti.NumberTheory.Padics.Complex.Basic
public import New.UpperBound.Divisibility.SetupAtLevel
public import New.UpperBound.Kernels.ThetaLiftGauge
import Lib.ClassField.HeckeCharacter.AlgebraicValues
import Lib.ClassField.HeckeCharacter.TameModulus
import Lib.General.Algebra.LevelModulus
import New.Derivatives.Vacuum.JetIntegrality
import New.UpperBound.Divisibility.ChainDatumExpansion
import New.UpperBound.Divisibility.ChainValuation
import New.UpperBound.Objects.CharactersAtLevel

/-!
# N-adic valuation of the lifts between the X_j at the level prime N

This file bounds how many powers of `N` the lifts between the `X_j` lose at the level prime `p = N`.
It first bounds the values of the lift characters at `N` and the loss of the direct datum on the
standard lattices. The lifts with data at `Σ_N` obey the rules of `IsSplitLevel.LiftLaw`. So on
ramified source forms the chain of glued double lifts is a scalar of bounded valuation times the
chain of direct lifts after `Up ^ (m / 2)`. Each direct lift loses at most `f b` powers of `N`. The
main result is that on ramified source forms `φ` with `Up ^ (m / 2) φ` integral for `L_0`, the
composite lift loses at most `2 m f b` powers of `N`.

Notions from other files:
* `Σ_N` is `D.nonInducedPlaces`, the places above `N` conjugate to the induced places;
* `diagN n S` is `diag (1, …, 1, N)` at the places in `S` and `1` at the others, and
  `δ_j = D.diagPointN j` is this matrix on `X_j` for `S` the set `D.piNPlaces` of places dividing
  `π`. It takes the standard lattice to `L_j` at `Σ_N`: if `e` is the last standard basis vector,
  the last vector of the basis of `L_j` is `N e` or `e` at each place, a unit times `π e`. The unit
  is the same for all `j`, and the direct datum and `Up` do not depend on it;
* `ιₚ` is the chosen embedding of `ℂ` into `ℂ_N`, and `D.chainChar ϑ i` is the character of lift
  `i`, from `X_{i-1}` to `X_i`;
* `schrodingerOpAt Ψ v` puts the function `Ψ` of matrices at `Σ_N` on the finite datum `v` of a
  lift;
* `directDatum` is the indicator of the integral matrices whose last column is the last basis vector
  modulo `N`, and `Up` is the operator `upOperator`;
* the data in `k.raises d d' C` give lifts that raise gauges from `d` to `d'` by a factor at most
  `C`.

## Relation to the literature

Denominators at the level prime N are traded for the operator `Up`. Related work: Z. Liu, Test
Schwartz functions at p for theta lifts of Hida families, arXiv 2510.21644, 2025; S. Rallis,
Langlands' functoriality and the Weil representation, 1982.
-/

@[expose] public section

namespace New.Data

/-! ## Values of the lift characters, and the direct datum on the standard lattices -/

section DirectDatum

open NumberField Finset Parameters Seesaw Ideal Quotient Space Kernel QuadField Real Matrix
  IsSplitLevel

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) [PadicPlace D.N]

open scoped Classical in
/-- Let `N` be the level prime, `b` the weight and `m` the number of lifts of `D`, let
`g = diagPoint j S` and let `i ≤ 2 m`. At an infinite place `τ`, the component `(det g)_τ` (the
finite part of `det (1, g)` sent to `ℂ_[N]` by `adeleExtension (ιₚ.comp (Φ τ))`) is `N⁻¹` if the
conjugate induced prime `star (D.inducedPlace τ)` lies in `S` and `1` otherwise. As
`D.liftWeight i τ ≤ 2 b`, the norm of `(det g)_τ` raised to `D.liftWeight i τ` is at most
`N ^ (2 b)` in the first case and at most `1` in the second. -/
lemma norm_adeleExtension_det_diagPoint_zpow_le {i : ℕ} (hi : i ≤ 2 * D.m) (j : ℕ)
    (S : Finset (FinPlace D.E)) (τ : D.Φ) :
    ‖adeleExtension (ιₚ.comp (Φ τ)) (G.det (s := 1) (1, D.diagPoint j S)).val.2‖ ^
      (D.liftWeight i τ : ℤ) ≤
      if star (D.inducedPlace τ) ∈ S then (D.N : ℝ) ^ (2 * D.b) else 1 := by
  have h_det : adeleExtension (ιₚ.comp (Φ τ)) (G.det (s := 1) (1, D.diagPoint j S)).val.2 =
      ((diagGL fun l : D.X j ↦ if l.isLeft then 1
        else if star (D.inducedPlace τ) ∈ S then .mk0 ↑D.N NeZero.out else 1)⁻¹).val.det := by
    -- `g` is unitary, so `det g` at `τ` is `det g⁻¹` at the conjugate embedding. The rewriting is
    -- using the determinant formula for the unitary group.
    rw [G.det_snd, ← star_star (det _), adeleExtension_star, ← det_conjTranspose,
      ← U.inv_val_eq_conjTranspose, RingHom.map_det]
    exact congrArg (fun g : GL (D.X j) ℂ_[D.N] ↦ g⁻¹.1.det) (D.map_adeleExtension_diagPoint j S τ)
  rw [h_det]
  split
  · grw [← D.liftWeight_le_two_mul_b hi τ] <;> simp [norm_p_eq_inv, NeZero.one_le]
  · simp

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.univ in
open scoped Classical in
/-- Let `E` be the CM field, `N` the level prime, `b` the weight and `m` the number of lifts of the
admissible data `D`, and let `ιₚ : ℂ →+* ℂ_[N]` be the chosen embedding. Each infinite place
`τ : D.Φ` of `E` induces through `ιₚ` a prime `D.inducedPlace τ` above `N`; their complex conjugates
form `Σ_N = D.nonInducedPlaces`. Let `χ` be the base change to `E` of the character
`D.chainChar ϑ i` of `U(1)`, the `i`-th character attached to the tame character `ϑ`, with
`i ≤ 2 m`. Let `g` be the matrix of size `n_j` that is `diag (1, …, 1, N)` at the places of `Σ_N` in
`S` and `1` at the other places of `Σ_N`. Then the `N`-adic absolute value of
`χ (det g) |det g| ^ (-k / 2)` is at most the product of one factor `N ^ (2 b)` for each `τ` whose
conjugate induced prime lies in `S`. -/
lemma norm_detCharAt_diagN_le {i : ℕ} (hi : i ≤ 2 * D.m) (k j : ℕ) (S : Finset (FinPlace D.E)) :
    ‖ιₚ (detCharAt (D.chainChar ϑ i).baseChange k
      (diagN (P := D.nonInducedPlaces) (N := D.N) (D.InitIndex j) S))‖ ≤
      ∏ τ : D.Φ, if star (D.inducedPlace τ) ∈ S then (D.N : ℝ) ^ (2 * D.b) else 1 := by
  -- It suffices to take `k = 0`, where the character is `χ` at the determinant of the finite point.
  -- As `χ` has weight `D.liftWeight i`, its norm there is the product over the infinite places `τ`
  -- of `‖(det g)_τ‖ ^ D.liftWeight i τ`, where `g = diagPoint j S`; each factor is bounded in
  -- `norm_adeleExtension_det_diagPoint_zpow_le`.
  grw [norm_detCharAt_diagN_anti (n' := D.InitIndex j) bot_le,
      ← atPlaces_embedGL (diagN (N := D.N) ..)]
  suffices ‖ιₚ ((D.chainChar ϑ i).baseChange.1 (detOn D.nonInducedPlaces (D.diagPoint j S).1))‖ ≤
      ∏ τ : D.Φ, if star (D.inducedPlace τ) ∈ S then (D.N : ℝ) ^ (2 * D.b) else 1 by
    simpa [detCharAt, -atPlaces_embedGL, -prod_ite_mem] using this
  have h_detFin :
      G.det (s := (1 : D.X j → ℤˣ)) (1, D.diagPoint j S) =
        divStar (detOn D.nonInducedPlaces (D.diagPoint j S).val) :=
    G.detFin_of_mem_supportedOn isConjDisjoint (embedGL_mem_supportedOn _)
  change ‖ιₚ ((D.chainChar ϑ i).val
    (divStar (detOn D.nonInducedPlaces (D.diagPoint j S).val)))‖ ≤ _
  rw [← h_detFin]
  have h_arch : (G.det (s := (1 : D.X j → ℤˣ)) (1, D.diagPoint j S) : 𝔸 D.E).fst = 1 := by
    ext w
    simp [det_fst]
  refine (D.hasWeight_liftChar.norm_padic_eq_prod ιₚ _ h_arch).le.trans ?_
  exact prod_le_prod₀ (by simp) fun τ _ ↦ by
    simpa using D.norm_adeleExtension_det_diagPoint_zpow_le hi j S τ

/-- Let `K = ℚ(√(-d))` with `d = P.d`, let `E ⊇ K` be the CM field and `N` the level prime of the
admissible data `D` for `P`, and let `ιₚ : ℂ →+* ℂ_[N]` be the chosen embedding. There is an
integer `δ` of `K` with `1 ≤ ‖ιₚ (δ̄ d)‖` that lies in every prime `D.inducedPlace σ` of `E`, the
prime above `N` induced by `ιₚ` and the infinite place `σ : D.Φ` of `E`. -/
lemma exists_mem_inducedPlace_one_le_norm : ∃ δ : 𝓞 P.K, 1 ≤ ‖ιₚ (star ↑δ * P.d)‖ ∧
    ∀ σ : D.Φ, algebraMap (𝓞 P.K) (𝓞 D.E) δ ∈ (D.inducedPlace σ).asIdeal := by
  -- At the split prime, choose an integer of norm N ^ h whose conjugate is a unit.
  obtain ⟨h, α, hh, ⟨δ, rfl⟩, hpow, hunit⟩ :=
    exists_mul_conj_eq_pow (Parameters.chiK_eq_one_of_modEq_one D.N_modEq_one)
  have hd : ¬ D.N ∣ P.d := fun hd ↦
    not_dvd_q₁_mul_d_of_modEq_one D.N_modEq_one (dvd_mul_of_dvd_right hd _)
  have hd_unit : ‖(P.d : ℂ_[D.N])‖ = 1 :=
    (Nat.Prime.coprime_iff_not_dvd (Fact.out : D.N.Prime)).2 hd |>.norm_natCast_eq_one _
  refine ⟨δ, ?_, fun σ ↦ ?_⟩
  · simpa [map_mul, norm_mul, hd_unit] using hunit.ge
  · change _ ∈ (placeOfEmb (ιₚ.comp (Φ σ))).asIdeal
    apply (mem_placeOfEmb _ _).2
    change ‖ιₚ (Φ σ (algebraMap P.K D.E (δ : P.K)))‖ < 1
    rw [phi_algebraMap]
    -- Taking norms of δ * conj δ = N ^ h gives strict inequality at each induced place.
    have hval := congrArg (fun z : ℂ ↦ ‖ιₚ z‖) hpow
    simp only [map_mul, norm_mul, hunit, mul_one, map_pow, map_natCast, norm_pow] at hval
    exact hval.trans_lt (pow_lt_one₀ (norm_nonneg _) (PadicComplex.norm_p_lt_one _) hh)

/-- Let `x = (x_j)` be a tuple of finite adelic matrices, and let `D.translateDatum x j` be the
Heisenberg translate by `x_j` of the integral vacuum of the hermitian space
`D.homX j = Hom (X_j, X_{j+1})`. Let `𝔪` be a modulus whose places are those of
`Σ_N = D.nonInducedPlaces`, one from each conjugate pair of places above `N`, so that `projOn` is
the projection on the vacuum at all places above `N`. For every integer `δ` of `K`, the projection
lies in `standardData`, the span over the `N`-integral complex numbers of the translates of the
integral vacuum by the points `z` with `δ z` integral above `N`. -/
lemma projOn_translateDatum_mem_standardData (x : D.Translations) (j : ℕ) (δ : 𝓞 P.K)
    {𝔪 : Modulus D.E} (h_places : 𝔪.places = Set.range ((↑) : D.nonInducedPlaces → FinPlace D.E)) :
    (D.homX j).projOn 𝔪.places (D.translateDatum x j).val ∈
      Parameters.standardData (p := D.N) (D.homX j) δ := by
  change (D.homX j).projOn 𝔪.places
    ((D.homX j).finHeisenbergOp (x j) (P.intVacuum (D.homX j))) ∈ _
  rw [projOn_finHeisenbergOp _ (by simp [intVacuum]), boxIndicator_apply]
  split_ifs
  · rw [one_smul]
    refine Submodule.subset_span ⟨_, fun l w hw ↦ ?_, rfl⟩
    -- Every place above `N` is in the box on which `x j` is integral.
    have hw_box : w ∈ 𝔪.places.conjClosure := by
      simp_all [D.isSplitLevel_nonInducedPlaces.natCast_mem_iff]
    have hx_box : idem 𝔪.places.conjClosure * x j l ∈ Ô D.E := by tauto
    exact mul_mem (w.coe_algebraMap_mem _ _ (algebraMap (𝓞 P.K) (𝓞 D.E) δ))
      (idem_mul_mem_Ô.1 hx_box w hw_box)
  · simp

/-- Let `δ` in the integers of `K` lie in every induced place above `N`, and let `Θ` be the
function `directDatum` put at the places above `N` on the translate `D.translateDatum x j`.
Then `c • Θ`, with `c` the norm of `N` to the power the number of entries of `Hom (X_j, X_{j+1})`,
is a standard datum for `δ`. -/
private lemma smul_schrodingerOpAt_directDatum_mem_standardData (x : D.Translations) (j : ℕ)
    {δ : 𝓞 P.K}
    (hδ_mem : ∀ σ : D.Φ, algebraMap (𝓞 P.K) (𝓞 D.E) δ ∈ (D.inducedPlace σ).asIdeal) :
    ((absNorm (span {(D.N : 𝓞 D.E)}) ^ Fintype.card (D.X (j + 1) × D.X j) : ℕ) : ℂ) •
        (schrodingerOpAt (P := D.nonInducedPlaces) directDatum (D.translateDatum x j)).val ∈
      Parameters.standardData (D.homX j) δ := by
  -- By Fourier expansion modulo `N`, `c • Θ` is an integral combination of translates whose poles
  -- above `N` are cleared by `δ`.
  obtain ⟨𝔪, hS, h𝔪⟩ : ∃ 𝔪 : Modulus D.E,
      𝔪.places = Set.range ((↑) : D.nonInducedPlaces → FinPlace D.E) ∧
      (univ.inf fun w : D.nonInducedPlaces ↦ w.val.asIdeal) ≤ 𝔪.ideal :=
    exists_modulus_places_eq (by simp [star_notMem])
  set Θ := schrodingerOpAt (P := D.nonInducedPlaces) directDatum (D.translateDatum x j)
  let c : ℕ := absNorm (span {(D.N : 𝓞 D.E)}) ^ Fintype.card (D.X (j + 1) × D.X j)
  let δ' : 𝓞 D.E := star (algebraMap (𝓞 P.K) (𝓞 D.E) δ)
  have hN_mem : (D.N : 𝓞 D.E) * (1 : ℕ) ∈ 𝔪.ideal := h𝔪 (by simpa using natCast_level_mem)
  have hδ'_mem : δ' ∈ 𝔪.ideal := by
    suffices ∀ w ∈ D.nonInducedPlaces, δ' ∈ w.asIdeal from h𝔪 (by simpa)
    simpa [δ', nonInducedPlaces] using hδ_mem
  -- `Θ` is given by the function `Ψ` modulo `𝔪` that tests the last column at each place.
  let Ψ : (D.X (j + 1) × D.X j → 𝔪.ResidueRing) → ℂ := fun T ↦
    if (fun (a : D.X (j + 1)) (w : D.nonInducedPlaces) ↦ residueEquiv w
      (Rows.modulusResidue 𝔪 (hS.ge ⟨w, rfl⟩) (vecToMatrix T a (.inr ())))) = lastBasisVector
    then 1 else 0
  have hΘ : (D.homX j).schrodingerOp 𝔪.places (𝔪.liftFn Ψ) (D.translateDatum x j).val = Θ.val := by
    simp only [Θ, IsSplitLevel.schrodingerOpAt, directDatum, lastColDatum]
    simp [Ψ, liftFn_eq_residueDatum, ← Rows.liftFn_eq_residueDatum hS, hS]
    rfl
  have hΨ (T : D.X (j + 1) × D.X j → 𝔪.ResidueRing) : Ψ T ∈ integralAway 1 := by
    unfold Ψ
    split_ifs
    exacts [one_mem _, zero_mem _]
  have h_translate (z : D.X (j + 1) × D.X j → 𝔸f D.E)
      (hz : z ∈ translations (D.X (j + 1) × D.X j) 1 (star (δ' : 𝔸f D.E))) :
      (D.homX j).finHeisenbergOp z ((D.homX j).projOn 𝔪.places (D.translateDatum x j).val) ∈
        Parameters.standardData (D.homX j) δ :=
    -- `hz` is the integrality condition up to the definition of `translations`, hence `using!`.
    finHeisenbergOp_mem_standardData (fun l w _ ↦ by simpa [δ', one_notMem] using! hz l w)
      (D.projOn_translateDatum_mem_standardData x j δ hS)
  have h_std : (c : ℂ) • Θ.val ∈ Parameters.standardData (D.homX j) δ := by
    rw [← hΘ]
    exact (isAdmissibleCombination_schrodingerOp_of_reduction _ 𝔪 (B := 0) hN_mem hΨ id rfl
      (d := algebraMap _ _ δ') (by simpa using eq_zero_iff_mem.2 hδ'_mem)).smul_mem (by simp)
      h_translate
  exact h_std

/-- Let `j < m`, and let `D.liftKernel ϑ j` be the theta kernel from `X_j` to `X_{j+1}` for the tame
character `ϑ`. Take the Heisenberg translate `D.translateDatum x j` of the integral vacuum of
`Hom (X_j, X_{j+1})`, and put on it (`schrodingerOpAt`), at the set `Σ_N = D.nonInducedPlaces` of
places above `N`, the function `directDatum`: the indicator of the integral matrices whose last
column is the last basis vector modulo `N`. The kernel of this datum multiplies the `N`-adic gauge
(`weylGauge`, the largest absolute value of a coordinate) by at most `N ^ (f b)`, where `f` is the
number of infinite places of `E` and `b` the weight. -/
lemma schrodingerOpAt_directDatum_mem_raises (x : D.Translations) {j : ℕ} (hj : j < D.m) :
    schrodingerOpAt (P := D.nonInducedPlaces) directDatum (D.translateDatum x j) ∈
      (D.liftKernel ϑ j).raises (p := D.N) (1 : Gf D.E (D.X j)) (1 : Gf D.E (D.X (j + 1)))
        (D.N ^ (D.f * D.b)) := by
  -- By Fourier expansion modulo `N`, `c = N ^ (2 f n_{j+1} n_j)` times the datum `Θ` is an integral
  -- combination of translates whose poles above `N` are simple and lie at the induced places. These
  -- are cleared by a `δ` with `1 ≤ ‖ιₚ (δ̄ d)‖`, so `c • Θ` is a standard datum for `δ`. It loses
  -- nothing, because the loss of such a datum is at most a power of `‖ιₚ (δ̄ d)‖⁻¹`.
  obtain ⟨δ, hδ_norm, hδ_mem⟩ := D.exists_mem_inducedPlace_one_le_norm
  set Θ := schrodingerOpAt (P := D.nonInducedPlaces) directDatum (D.translateDatum x j)
  let c : ℕ := absNorm (span {(D.N : 𝓞 D.E)}) ^ Fintype.card (D.X (j + 1) × D.X j)
  have hδ_ne : δ ≠ 0 := fun hδ ↦ by norm_num [hδ] at hδ_norm
  rw [← inv_smul_smul₀ (a := (c : ℂ)) (by simp [c, NeZero.ne]) Θ]
  refine smul_mem_raises _ (mem_raises_of_standardData hδ_ne
    (D.smul_schrodingerOpAt_directDatum_mem_standardData x j hδ_mem)) ?_
  -- The exponent `2 f n_{j+1} n_j` is at most `2 f n_m² ≤ f b`.
  unfold c
  grw [norm_star_piMBar_le_one, ← hδ_norm, absNorm_span_natCast_eq_pow_numInfPlaces, ← pow_mul]
  suffices 2 * (D.f : ℝ) * (D.n (j + 1) * D.n j) ≤ D.f * D.b by
    -- `↓card_X` counts the rows and columns before `simp` unfolds their index types.
    simpa [norm_p_eq_inv, ← rpow_natCast, ↓card_X, D.N_prime.one_lt]
  grw [D.n_mono hj, D.n_mono hj.le]
  exact D.le_of_hasLogBound

end DirectDatum

/-! ## Reduction of all lifts to direct lifts at N -/

section ChainAtLevel

open Finset Real IsSplitLevel SemilocalField

variable {P : Parameters} (D : Data P) (ϑ : D.TameChar) [PadicPlace D.N]

/-- The character `g ↦ χ (det g) |det g| ^ (-r / 2)` of `GL n` over the product of the completions
at `Σ_N`, for the base change `χ` of the character `chainChar ϑ i` of lift `i`. -/
noncomputable abbrev liftCharAtN {n : Type} [Fintype n] [DecidableEq n] (i r : ℕ) :
    GL n (LocProd D.nonInducedPlaces) →* ℂˣ :=
  detCharAt (D.chainChar ϑ i).baseChange r

/-- Let `φ` be an algebraic form on the definite space `X_j` of rank `n_j = D.n j`, and let `v` be a
vector of the finite part of the Weil representation of `Hom (X_j, X_{j+1})`. For a function `Ψ` of
matrices over `LocProd Σ_N`, the product of the completions at `Σ_N = D.nonInducedPlaces`, write
`θ Ψ` for the theta lift (`D.liftKernel ϑ j`) from `X_j` to `X_{j+1}` by `schrodingerOpAt Ψ v`. Let
`Ψ = liftFn f` be a function `f` of matrices modulo `N`, read on integral matrices and extended by
zero. Let `g`, `k` act on forms by right translation (`smoothFormRep`) through `embedGL`. Then `θ
(T ↦ Ψ (k⁻¹ T g)) φ = (χ_{n_{j+1}} g / χ_{n_j} k) • k (θ Ψ (g⁻¹ φ))`, where
`χ_r = D.liftCharAtN ϑ (j + 1) r` is `χ (det ·) |det ·| ^ (-r / 2)` for the base change `χ` of the
character of this lift. -/
lemma lift_schrodingerOpAt_comp (j : ℕ) (v : (D.homX j).finitePart)
    (f : Matrix (D.X (j + 1)) (D.X j) (D.nonInducedPlaces → ZMod D.N) → ℂ)
    (g : GL (D.X j) (LocProd D.nonInducedPlaces))
    (k : GL (D.X (j + 1)) (LocProd D.nonInducedPlaces)) (φ : D.FormX j) :
    (D.liftKernel ϑ j).lift (schrodingerOpAt (P := D.nonInducedPlaces)
        (fun T : Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces) ↦
          liftFn f (k⁻¹.val * T * g.val)) v) φ =
      (D.liftCharAtN ϑ (j + 1) (D.n (j + 1)) g / D.liftCharAtN ϑ (j + 1) (D.n j) k) •
        smoothFormRep (stdSpace D.E (D.X (j + 1))).embFin _ (embedGL k)
          ((D.liftKernel ϑ j).lift (schrodingerOpAt (liftFn f) v)
            (smoothFormRep (stdSpace D.E (D.X j)).embFin _ (embedGL g)⁻¹ φ)) := by
  have h_datum : schrodingerOpAt (P := D.nonInducedPlaces)
      (fun T ↦ liftFn f (k⁻¹.val * T * g.val)) v =
      (D.liftCharAtN ϑ (j + 1) (D.n (j + 1)) g / D.liftCharAtN ϑ (j + 1) (D.n j) k) •
        (D.liftKernel ϑ j).ω (embedGL g, embedGL k) (schrodingerOpAt (liftFn f) v) := by
    -- The two `↓` lemmas have to apply before `simp` unfolds the characters and the index types.
    simp only [Matrix.coe_units_inv, liftKernel_ω, pairWeilFinite_schrodingerOpAt,
      ↓spaceChar_rankTwist, ↓card_X, smul_smul, div_mul_mul_cancel, mul_inv_cancel, one_smul]
  rw [h_datum, ← (D.liftKernel ϑ j).lift_equivariant (embedGL g)]
  simp [Units.smul_def]

section LiftAtN

variable (j : ℕ) (v : (D.homX j).finitePart)

/-- Put a function `Ψ` of matrices at `Σ_N`, written in bases of `L_j` and `L_{j+1}`, on a finite
datum. -/
noncomputable def schrodingerOpAtN
    (Ψ : Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces) → ℂ) :
    Module.End ℂ (D.homX j).finitePart :=
  (D.liftKernel ϑ j).ω (D.diagPointN j, D.diagPointN (j + 1)) ∘ₗ schrodingerOpAt Ψ

/-- The lift from `X_j` to `X_{j+1}` by `v` with the function `Ψ` at `Σ_N`, written in bases of
`L_j` and `L_{j+1}`, as a linear map in `Ψ`. -/
noncomputable def liftAtN :
    (Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces) → ℂ) →ₗ[ℂ]
      D.FormX j →ₗ[ℂ] D.FormX (j + 1) :=
  (D.liftKernel ϑ j).lift ∘ₗ (D.liftKernel ϑ j).ω (D.diagPointN j, D.diagPointN (j + 1)) ∘ₗ
    LinearMap.applyₗ v ∘ₗ schrodingerOpAt

/-- `D.liftAtN ϑ j v Ψ φ` is computed in three steps. First translate `φ` on the right
(`smoothFormRep`) by `δ_j⁻¹`. Then apply the lift of the kernel `D.liftKernel ϑ j` by
`schrodingerOpAt Ψ v`. Finally translate on the right by `δ_{j+1} = D.diagPointN (j + 1)`. -/
lemma liftAtN_apply
    (Ψ : Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces) → ℂ) (φ : D.FormX j) :
    D.liftAtN ϑ j v Ψ φ = smoothFormRep (stdSpace D.E (D.X (j + 1))).embFin _ (D.diagPointN (j + 1))
      ((D.liftKernel ϑ j).lift (schrodingerOpAt Ψ v)
        (smoothFormRep (stdSpace D.E (D.X j)).embFin _ (D.diagPointN j)⁻¹ φ)) := by
  simp only [liftAtN, LinearMap.coe_comp, Function.comp_apply, LinearMap.applyₗ_apply_apply,
    ← (D.liftKernel ϑ j).lift_equivariant (D.diagPointN j), Representation.self_inv_apply]

/-- The factor by which `Up` moves through the direct lift from `X_j` to `X_{j+1}`: the ratio of the
values of `liftCharAtN` at `diag (1, …, 1, N)` on `X_j` and on `X_{j+1}`. -/
noncomputable def upCommutationFactor : ℂˣ :=
  D.liftCharAtN ϑ (j + 1) (D.n (j + 1)) (diagN (N := D.N) (D.InitIndex j) D.nonInducedPlaces) /
    D.liftCharAtN ϑ (j + 1) (D.n j) (diagN (N := D.N) (D.InitIndex (j + 1)) D.nonInducedPlaces)

/-- Let `v` be in the finite part of the Weil representation of `Hom (X_j, X_{j+1})`, and let
`L Ψ = D.liftAtN ϑ j v Ψ` be the theta lift, for the tame character `ϑ`, from forms on `X_j` to
forms on `X_{j+1}` by `v` with the function `Ψ` of matrices at `Σ_N = D.nonInducedPlaces`. Then the
two rules of `LiftLaw` hold:
* `b ∘ L (liftFn (T ↦ f (b T a))) ∘ a = L (liftFn f)` for integral invertible `a`, `b` and every
  function `f` of matrices modulo `N`;
* `d ∘ L lastRowDatum = γ • L directDatum ∘ d`, where `d = diagNInv = diag (1, …, 1, N⁻¹)`,
  `γ = D.upCommutationFactor ϑ j`, and the two data are the indicators of the integral matrices
  whose last row, respectively last column, is the last basis vector modulo `N`. -/
lemma liftLaw_liftAtN :
    LiftLaw (D.formRepAtN j) (D.formRepAtN (j + 1)) (D.liftAtN ϑ j v)
      (D.upCommutationFactor ϑ j) where
  integral_equivariant a b f φ := by
    -- The characters are unramified above `N`, so trivial on integral matrices.
    have h_unr {n : Type} [Fintype n] [DecidableEq n] (r : ℕ) (g : GL n O) :
        D.liftCharAtN ϑ (j + 1) r (inclGL g) = 1 := by
      rw [liftCharAtN, ← D.spaceChar_rankTwist ϑ 0]
      exact detCharAt_inclGL _ (fun w hw ↦
        D.charUnramifiedAt_rankTwist_of_N_mem _ _ _ w (natCast_level_mem _ hw)) _ r g
    rw [liftAtN_apply, liftAtN_apply, liftFn_comp_mul, ← inv_inv (inclGL b),
      D.lift_schrodingerOpAt_comp]
    simp only [conjEmbedGL, MulEquiv.toMonoidHom_eq_coe, inv_inv, MonoidHom.coe_comp,
      MonoidHom.coe_ofClass, Function.comp_apply, MulAut.conj_apply, map_mul, h_unr, map_inv,
      inv_one, div_self', mul_apply_eq_comp, Representation.inv_self_apply, one_smul,
      Representation.self_inv_apply]
  diagNInv_lastRowDatum φ := by
    rw [liftAtN_apply, liftAtN_apply, ← funext lastRowDatum_conj_diagNInv]
    simp only [lastRowDatum, D.lift_schrodingerOpAt_comp]
    simp only [conjEmbedGL, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, MonoidHom.coe_ofClass,
      Function.comp_apply, map_inv, MulAut.conj_apply, _root_.mul_inv_rev, map_mul,
      mul_apply_eq_comp, Representation.inv_self_apply, upCommutationFactor,
      Units.val_div_eq_div_val, div_inv_eq_mul, inv_inv, Representation.self_inv_apply,
      Units.smul_def, Units.val_mul, Units.val_inv_eq_inv_val, map_smul, smul_smul,
      div_mul_eq_mul_div, ne_eq, Units.ne_zero, not_false_eq_true, mul_inv_cancel_left₀, div_self,
      one_smul]

end LiftAtN

open scoped Classical in
/-- The factor for rewriting the glued datum of `X_{2i} → X_{2i+1} → X_{2i+2}` in bases of `L_{2i}`
and `L_{2i+2}^∨`: the product of the values of `liftCharAtN` at `diag (1, …, 1, N)`, taken on
`X_{2i+2}` at the places of `Σ_N` prime to `π` and on `X_{2i}` at those dividing `π`. -/
noncomputable def gluedFactor (i : ℕ) : ℂˣ :=
  D.liftCharAtN ϑ (2 * i + 2) (D.n (2 * i + 1))
      (diagN (N := D.N) (D.InitIndex (2 * i + 2)) (D.nonInducedPlaces \ D.piNPlaces)) *
    D.liftCharAtN ϑ (2 * i + 1) (D.n (2 * i + 1))
        (diagN (N := D.N) (D.InitIndex (2 * i)) D.piNPlaces)

/-- For `i ≤ ϱ`, where `m = 2 (ϱ + 1)`, each place of `Σ_N` contributes one character value to
`gluedFactor`, so this factor loses at most `2 f b` powers of `N`. -/
lemma norm_gluedFactor_le {i : ℕ} (hi : i ≤ D.ϱ) :
    ‖ιₚ (D.gluedFactor ϑ i)‖ ≤ D.N ^ (2 * D.f * D.b) := by
  have hm := D.m_eq_two_mul_varrho_add_two
  grw [gluedFactor, Units.val_mul, map_mul, norm_mul, D.norm_detCharAt_diagN_le ϑ (by lia),
    D.norm_detCharAt_diagN_le ϑ (by lia), ← prod_mul_distrib]
  calc _ = ∏ _τ : D.Φ, (D.N : ℝ) ^ (2 * D.b) := prod_congr rfl fun τ _ ↦ by
        by_cases hτ : star (D.inducedPlace τ) ∈ D.piNPlaces <;> simp [nonInducedPlaces, hτ]
    _ ≤ (D.N : ℝ) ^ (2 * D.f * D.b) := by
      rw [mul_right_comm, rpow_mul_natCast (Nat.cast_nonneg _), prod_const, card_univ]

/-- Pulling right multiplication by `diag (1, …, 1, N)` at `D.piNPlaces` out of the Schrödinger
operator in the even step `2 * i` produces a `liftCharAtN` scalar and shifts the result by the
inverse of `D.diagPointN (2 * i + 1)`. -/
private lemma lift_schrodingerOpAt_mul_diagN (i : ℕ) (v : (D.homX (2 * i)).finitePart)
    (f : Matrix (D.X (2 * i + 1)) (D.X (2 * i)) (D.nonInducedPlaces → ZMod D.N) → ℂ)
    (φ : D.FormX (2 * i)) :
    (D.liftKernel ϑ (2 * i)).lift (schrodingerOpAt (P := D.nonInducedPlaces) (fun T ↦ liftFn f
        (T * (diagN (P := D.nonInducedPlaces) (N := D.N) (D.InitIndex (2 * i)) D.piNPlaces).val))
        v) φ =
      D.liftCharAtN ϑ (2 * i + 1) (D.n (2 * i + 1))
        (diagN (N := D.N) (D.InitIndex (2 * i)) D.piNPlaces) •
        smoothFormRep (stdSpace D.E (D.X (2 * i + 1))).embFin _ (D.diagPointN (2 * i + 1))⁻¹
          (D.liftAtN ϑ (2 * i) v (liftFn f) φ) := by
  let ρ : Representation ℂ (Gf D.E (D.X (2 * i + 1))) (D.FormX (2 * i + 1)) :=
    smoothFormRep (stdSpace D.E (D.X (2 * i + 1))).embFin _
  have h := D.lift_schrodingerOpAt_comp ϑ (2 * i) v f (diagN (N := D.N) _ D.piNPlaces) 1 φ
  simp only [inv_one, Units.val_one, Matrix.one_mul, map_one, div_one, one_apply_eq_self] at h
  -- Rewriting with `h` matches its two sides argument by argument; `exact h` would compare the
  -- two scalar multiples of forms through their values.
  rw [h, liftAtN_apply, ρ.inv_self_apply]

open scoped Classical in
/-- Pulling left multiplication by `diag (1, …, 1, N)` at `Σ_N \ D.piNPlaces` out of the
Schrödinger operator in the odd step `2 * i + 1` produces a `liftCharAtN` scalar, an action of
`diagNInv` on the target, and shifts the input by `D.diagPointN (2 * i + 1)`. -/
private lemma lift_schrodingerOpAt_diagN_mul (i : ℕ) (v : (D.homX (2 * i + 1)).finitePart)
    (f : Matrix (D.X (2 * i + 1 + 1)) (D.X (2 * i + 1)) (D.nonInducedPlaces → ZMod D.N) → ℂ)
    (ψ : D.FormX (2 * i + 1)) :
    (D.liftKernel ϑ (2 * i + 1)).lift (schrodingerOpAt (P := D.nonInducedPlaces)
        (fun R ↦ liftFn f ((diagN (P := D.nonInducedPlaces) (N := D.N) (D.InitIndex (2 * i + 1 + 1))
          (D.nonInducedPlaces \ D.piNPlaces)).val * R)) v) ψ =
      D.liftCharAtN ϑ (2 * i + 2) (D.n (2 * i + 1))
          (diagN (P := D.nonInducedPlaces) (N := D.N) (D.InitIndex (2 * i + 1 + 1))
            (D.nonInducedPlaces \ D.piNPlaces)) •
        (D.formRepAtN (2 * i + 1 + 1)).ρ (diagNInv (N := D.N))
          (D.liftAtN ϑ (2 * i + 1) v (liftFn f)
            (smoothFormRep (stdSpace D.E (D.X (2 * i + 1))).embFin _ (D.diagPointN (2 * i + 1))
              ψ)) := by
  let k₂ : GL (D.X (2 * i + 1 + 1)) (LocProd D.nonInducedPlaces) :=
    diagN (N := D.N) (D.InitIndex (2 * i + 1 + 1)) (D.nonInducedPlaces \ D.piNPlaces)
  -- The matrix `diagN` for all of `Σ_N` is the one moved here times the one of `δ_{2i+2}`.
  have h := D.lift_schrodingerOpAt_comp ϑ (2 * i + 1) v f 1 k₂⁻¹ ψ
  simp only [conjEmbedGL, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    MonoidHom.coe_ofClass, Function.comp_apply, map_inv,
    diagN_eq_sdiff_mul (N := D.N) (P := D.nonInducedPlaces) D.piNPlaces, map_mul,
    mul_inv_rev, MulAut.conj_apply, mul_inv_cancel_left, liftAtN_apply,
    Representation.inv_self_apply, mul_apply_eq_comp, inv_inv, Units.val_one, Matrix.mul_one,
    map_one, div_inv_eq_mul, one_mul, inv_one, one_apply_eq_self, k₂] at h ⊢
  rw [h]

open scoped Classical in
/-- Let `D.liftKernel ϑ j` be the theta kernel from `X_j` to `X_{j+1}` for the tame character `ϑ`,
and let `v j` be in the finite part of the Weil representation of `Hom (X_j, X_{j+1})`. Let `π` be
the integer of `E` with `π π̄ = N`. The places `D.piNPlaces` dividing `π`, like those of
`Σ_N = D.nonInducedPlaces`, give with their conjugates all places above `N`. Project the `v j` on
the vacuum at these places (`vacuumProjFinPart`), glue `v (2 i)` and `v (2 i + 1)` to one tensor
(`gluedDoubleLiftDatum`), and take the double lift `X_{2i} → X_{2i+1} → X_{2i+2}`: `liftInPairs`
sends a pure tensor to the composite of the two lifts. The result is `gluedFactor`, a product of two
values of the lift characters at matrices `diag (1, …, 1, N)`, times a sum over the vectors `y`
modulo `N` at `Σ_N`, followed by the action of `diagNInv = diag (1, …, 1, N⁻¹)`. The term for `y` is
the lift `liftAtN` by `lastColDatum y`, the indicator of the integral matrices with last column `y`
modulo `N`, followed by the lift by `charDatum y`, the character `ψ_N` of the last row paired with
`y`. -/
lemma liftInPairs_gluedDoubleLiftDatum (v : ∀ j : ℕ, (D.homX j).finitePart) (i : ℕ) :
    TensorChain.liftInPairs (fun j : ℕ ↦ (D.liftKernel ϑ j).lift) i
        (D.gluedDoubleLiftDatum (fun j : ℕ ↦ (D.homX j).vacuumProjFinPart D.piNPlaces (v j)) i) =
      (D.gluedFactor ϑ i : ℂ) • (D.formRepAtN (2 * i + 1 + 1)).ρ (diagNInv (N := D.N)) ∘ₗ
        ∑ y : D.X (2 * i + 1) → D.nonInducedPlaces → ZMod D.N,
          D.liftAtN ϑ (2 * i + 1) (v (2 * i + 1)) (charDatum y) ∘ₗ
          D.liftAtN ϑ (2 * i) (v (2 * i)) (lastColDatum y) := by
  -- Move the two matrices `diagN` out of the data, at the cost of one character value each. The
  -- points `δ_{2i+1}` then cancel between the two lifts.
  refine LinearMap.ext fun φ ↦ ?_
  rw [gluedDoubleLiftDatum,
    D.isSplitLevel_nonInducedPlaces.doubleLiftGluing_eq_sum_schrodingerOpAt
      D.isSplitLevel_piNPlaces]
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_sum,
    TensorChain.liftInPairs_tmul, lastColDatum, charDatum,
    D.lift_schrodingerOpAt_mul_diagN ϑ i (v (2 * i))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [D.lift_schrodingerOpAt_diagN_mul ϑ i (v (2 * i + 1))]
  simp only [Representation.self_inv_apply, smul_smul, Units.smul_def, map_smul, gluedFactor,
    Units.val_mul, MonoidHom.coe_comp, Function.comp_apply, map_inv]

/-- **All lifts become direct.** Let `m = 2 (ϱ + 1)` be the number of lifts, `f` the number of
infinite places of `E` and `b` the weight of the data `D`. There is a scalar `c` with
`‖ιₚ c‖ ≤ N ^ (m f b)` such that the following holds for all finite data `v j` of
`Hom (X_j, X_{j+1})` and all forms `φ` on `X_0` of level `levelX 0` that are ramified. The composite
`doubleLiftChain` of the `ϱ + 1` double lifts, whose data are glued from the projections of the
`v j` on the vacuum above `N`, sends `φ` to `c` times the image of `Up ^ (ϱ + 1) φ` under the
composite `chain` of the `m` direct lifts. -/
lemma doubleLiftChain_gluedDoubleLiftDatum_eq_smul_chain : ∃ c : ℂ,
    ‖ιₚ c‖ ≤ D.N ^ (D.m * D.f * D.b) ∧
    ∀ (v : ∀ j : ℕ, (D.homX j).finitePart) (φ : D.SourceForm), φ ∈ D.ramifiedSourceForms →
      doubleLiftChain (D.liftKernel ϑ)
          (D.gluedDoubleLiftDatum fun j : ℕ ↦ Space.vacuumProjFinPart (homX j) D.piNPlaces (v j))
            (D.ϱ + 1) φ =
        c • chain (D.liftKernel ϑ) (fun j : ℕ ↦ D.schrodingerOpAtN ϑ j directDatum (v j))
          (2 * (D.ϱ + 1))
          ((upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)) φ) := by
  refine ⟨∏ i ∈ range (D.ϱ + 1), D.gluedFactor ϑ i *
    #(primitiveVectors (P := D.nonInducedPlaces) (N := D.N) (D.X (2 * i + 1))) •
      ∏ l ∈ range (2 * i + 2), (D.upCommutationFactor ϑ l : ℂ), ?_, fun v φ h_ram ↦ ?_⟩
  · -- Only the numbers `gluedFactor` can have negative valuation.
    have h_upCommutationFactor_le (j : ℕ) : ‖ιₚ (D.upCommutationFactor ϑ j)‖ ≤ 1 := by
      simpa [upCommutationFactor, div_le_one₀, field] using
        norm_detCharAt_diagN_anti (D.n_mono j.le_succ)
    have h_gluedFactor_le (i : ℕ) (hi : i ∈ range (D.ϱ + 1)) :
        ‖ιₚ (D.gluedFactor ϑ i)‖ ≤ D.N ^ (2 * D.f * D.b) :=
      D.norm_gluedFactor_le ϑ (mem_range_succ_iff.1 hi)
    have h_exp : (D.m : ℝ) * D.f * D.b = 2 * D.f * D.b * (D.ϱ + 1) := by
      push_cast [D.m_eq_two_mul_varrho_add_two]
      ring
    simp only [map_prod, map_mul, norm_prod, norm_mul, nsmul_eq_mul, map_natCast]
    grw [h_gluedFactor_le _ (by assumption), IsUltrametricDist.norm_natCast_le_one,
      h_upCommutationFactor_le]
    simp [h_exp, ← rpow_mul_natCast]
  · simp only [doubleLiftChain, D.liftInPairs_gluedDoubleLiftDatum ϑ v]
    rw [compUpTo_gluedLift_eq_smul D.formRepAtN (fun j ↦ D.liftLaw_liftAtN ϑ j (v j))
      (D.mem_ramified_of_mem_ramifiedSourceForms h_ram) (D.ϱ + 1)]
    -- The direct lifts are the lifts `D.liftAtN ϑ j (v j) directDatum` by definition.
    rfl

end ChainAtLevel

section ValuationAtLevel

open Real Matrix GeneralLinearGroup IsSplitLevel Function

variable {P : Parameters} (D : Data P) [PadicPlace D.N]

/-- Let `π` be the integer of `E` with `π π̄ = N`, and let `ω` be the Weil action of the finite
unitary groups of `X_j` and `X_{j+1}` on the finite data `v` of the theta kernel
`D.liftKernel ϑ j`. The operator `D.schrodingerOpAtN ϑ j directDatum` puts on `v`, at
`Σ_N = D.nonInducedPlaces`, the indicator of the integral matrices whose last column is the last
basis vector modulo `N`, in bases of the lattices `L_j`, `L_{j+1}` of integral vectors with last
coordinate divisible by `π`. It commutes with `ω (a, b)` for `a`, `b` in the levels `levelX` of
`X_j` and `X_{j+1}`, whose elements have last row congruent to `(0, …, 0, 1)` modulo `π`. -/
lemma omega_schrodingerOpAtN_directDatum (ϑ : D.TameChar) (j : ℕ) (v : (D.homX j).finitePart)
    (a : D.levelX j) (b : D.levelX (j + 1)) :
    (D.liftKernel ϑ j).ω (a, b) (D.schrodingerOpAtN ϑ j directDatum v) =
      D.schrodingerOpAtN ϑ j directDatum ((D.liftKernel ϑ j).ω (a, b) v) := by
  -- In bases of `L_j` and `L_{j+1}`, the parts `part a` and `part b` of `a` and `b` at `Σ_N`
  -- stabilise the standard marked lattices, so they fix the direct datum.
  let part {i : ℕ} (k : D.levelX i) : GL (D.X i) (LocProd D.nonInducedPlaces) :=
    atPlaces D.nonInducedPlaces ((D.diagPointN i)⁻¹ * k.val * D.diagPointN i)
  have h_fix (S : Matrix (D.X (j + 1)) (D.X j) (LocProd D.nonInducedPlaces)) :
      directDatum ((part b)⁻¹.val * S * (part a).val) = directDatum S :=
    directDatum_mul_mul_of_mem_mirabolic (D.atPlaces_conj_mem_mirabolic a)
      (D.atPlaces_conj_mem_mirabolic b) S
  -- Move the points `δ_j = diagPointN j` and `δ_{j+1}` into the function; the factor is the same
  -- on both sides. After `simp` the goal is an equation of two operators applied to `v`.
  ext1
  simp only [liftKernel_ω, schrodingerOpAtN, directDatum, lastColDatum, LinearMap.coe_comp,
    Function.comp_apply, pairWeilFinite_schrodingerOpAt, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unique, LinearMap.map_smul_of_tower, SetLike.val_smul_of_tower,
    pairWeilFinite_apply_apply_coe, smul_left_cancel_iff]
  dsimp [schrodingerOpAt, comp_def]
  -- The integral pair `(a, b)` passes through the operator and acts on its function.
  rw [pairWeil_schrodingerOp_of_mem isConjDisjoint (hΨ := isSchwartzBruhat_liftFn_mul ..)
    (D.isLevel_levelX.le a.property) (D.isLevel_levelX.le b.property)]
  refine congrArg (Space.schrodingerOp _ _ · _)
    (funext fun x ↦ .trans (congrArg directDatum ?_) (h_fix _))
  have h_left : (b.val.val.val)⁻¹.map (evalPlaces D.nonInducedPlaces) =
      (atPlaces D.nonInducedPlaces b.val).val⁻¹ := by
    rw [← coe_units_inv (atPlaces _ _), ← map_inv, ← coe_units_inv b.val.val]
    rfl
  have h_right : a.val.val.val.map (evalPlaces _) = (atPlaces D.nonInducedPlaces a.val).val := rfl
  simp only [coe_units_inv, Gf.coe_inv, Matrix.mul_assoc, vecToMatrix_matrixToVec, Matrix.map_mul,
    h_left, h_right, map_mul, map_inv, atPlaces_embedGL, _root_.mul_inv_rev, inv_inv, Units.val_mul,
    isUnits_det_units, mul_nonsing_inv_cancel_left, part]

/-- **Direct lifts lose little.** For `j < m`, the direct datum at `Σ_N`, in bases of `L_j` and
`L_{j+1}`, on a translate of the integral vacuum raises `N`-adic gauges from
`δ_j = D.diagPointN j` to `δ_{j+1}` by a factor at most `N ^ (f b)`. -/
lemma schrodingerOpAtN_directDatum_mem_raises (ϑ : D.TameChar) (x : D.Translations) {j : ℕ}
    (hj : j < D.m) :
    D.schrodingerOpAtN ϑ j directDatum (D.translateDatum x j) ∈
      (D.liftKernel ϑ j).raises (p := D.N) (D.diagPointN j) (D.diagPointN (j + 1))
        (D.N ^ (D.f * D.b)) := by
  -- The datum is the translate by `(δ_j, δ_{j+1})` of one that raises gauges from `1` to `1`.
  rw [← mul_one (D.diagPointN j), ← mul_one (D.diagPointN (j + 1)), schrodingerOpAtN,
    LinearMap.comp_apply,
    Kernel.omega_mem_raises_iff]
  exact D.schrodingerOpAt_directDatum_mem_raises ϑ x hj

/-- Rewrite the composite lift of a ramified source form `φ` by a finitely supported function `Ψ`
supported on admissible translations as `D.restrictToY` of a scalar multiple of a direct-lift
chain combination applied to `ψ = Up ^ (ϱ + 1) φ`, with `‖ιₚ c‖ ≤ N ^ (m f b)`. -/
private lemma exists_compositeLift_eq_restrictToY_smul_direct {ϑ : D.Twist}
    {Ψ : D.Translations →₀ ℂ} (hΨ : ∀ x ∈ Ψ.support, x ∈ D.admissibleTranslations ϑ.normQ)
    {φ : D.SourceForm} (hφ_ramified : φ ∈ D.ramifiedSourceForms)
    (h_source : (upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)) φ ∈ D.SourceForm) :
    let ψ : D.SourceForm := ⟨(upOperator (D.formRepAtN 0) ^ (D.ϱ + 1)) φ, h_source⟩
    let direct (x : D.Translations) (j : ℕ) : (D.homX j).finitePart :=
      D.schrodingerOpAtN ϑ j directDatum (D.translateDatum x j)
    ∃ c : ℂ, ‖ιₚ c‖ ≤ D.N ^ (D.m * D.f * D.b) ∧
      compositeLift ϑ Ψ φ = D.restrictToY (c • chainCombination ϑ Ψ direct D.m ψ) := by
  intro ψ direct
  -- All lifts become direct, at the cost of a scalar `c` and of replacing `φ` by `ψ`.
  obtain ⟨c, hc, h_chain⟩ := D.doubleLiftChain_gluedDoubleLiftDatum_eq_smul_chain ϑ
  have h_term (x : D.Translations) (hx : x ∈ Ψ.support) :
      chainOfTensor ϑ φ (D.gluedVacuum x) =
        c • chain (D.liftKernel ϑ) (direct x) (2 * (D.ϱ + 1)) ψ := by
    rw [← h_chain (D.translateDatum x) φ hφ_ramified,
      funext (D.vacuumProjFinPart_translateDatum ϑ (hΨ x hx)),
      gluedVacuum, TensorChain.lift_pure]
    dsimp only [doubleLiftChain]
  have h_sum : chainOfTensor ϑ φ (gluedTensor Ψ) =
      c • chainCombination ϑ Ψ direct (2 * (D.ϱ + 1)) ψ := by
    simp +contextual only [gluedTensor, Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, Finset.smul_sum, smul_comm c, h_term]
  refine ⟨c, hc, ?_⟩
  rw [compositeLift, h_sum]
  exact restrictToYOfEq_apply (l := 2 * (D.ϱ + 1)) _ fun j ↦ c • chainCombination ϑ Ψ direct j ψ

/-- **The prime `N`, valuation.** Let `m` be the number of lifts, `f` the number of infinite places
of `E`, `b` the weight and `M` the principal level of the data `D`. Let `ϑ` be a twist, a character
of `U(1)` of weight `0` whose tame part is non-trivial exactly on the finite set `ϑ.Q` of places,
and let `q` be the product of their norms. Let `Ψ` be a chain datum for `ϑ`: a finitely supported
function on the tuples of finite adelic matrices by which the integral vacua of the
`Hom (X_j, X_{j+1})` are translated, supported on admissible tuples that vanish at the places prime
to `M q`, with values integral away from `q` (and bounded in size if `ϑ.Q` is empty), whose glued
tensor is fixed by the levels of `X_0, …, X_{m-1}`. Let `φ` be a ramified source form on `X_0` in
`upIntegralForms`: `Up ^ (m / 2) φ`, for the operator `Up = upOperator`, is a source form with
values integral for the lattice `L_0`. The composite lift of `φ` is the chain of double lifts by the
glued tensor of `Ψ`, restricted from `X_m` to `Y_m`. Then at every point `g` its value, moved by
`g⁻¹`, has coordinates of `N`-adic absolute value at most `N ^ (2 m f b)`. -/
lemma gaugeLe_compositeLift_at_N {ϑ : D.Twist} {Ψ : D.Translations →₀ ℂ} (hΨ : IsChainDatum ϑ Ψ)
    {φ : D.SourceForm} (hφ_ramified : φ ∈ D.ramifiedSourceForms)
    (hφ_integral : φ.val ∈ D.upIntegralForms) :
    GaugeLe (p := D.N) 1 (D.N ^ (2 * D.m * D.f * D.b)) (compositeLift ϑ Ψ φ) := by
  have h_eq := D.exists_compositeLift_eq_restrictToY_smul_direct
    (fun _ hx ↦ hΨ.mem_admissibleTranslations hx) hφ_ramified hφ_integral.1
  extract_lets ψ direct at h_eq
  obtain ⟨c, hc, h_compositeLift_eq⟩ := h_eq
  -- Each of the `m` direct lifts loses at most `f b`.
  have h_direct : GaugeLe (D.diagPointN D.m) (D.N ^ ∑ _ ∈ Finset.range D.m, D.f * D.b)
      (chainCombination ϑ Ψ direct D.m ψ) :=
    hΨ.isWeakChainDatum.gaugeLe_chain ϑ.coprime.coprime_mul_left
      (fun j ↦ D.schrodingerOpAtN ϑ j directDatum)
      (fun j _ _ a b hb ↦ D.omega_schrodingerOpAtN_directDatum ϑ j _ a ⟨b, hb⟩) D.diagPointN
      (fun x _ _ hj ↦ D.schrodingerOpAtN_directDatum_mem_raises ϑ x hj) hφ_integral.2
  -- A bound at `D.diagPointN D.m`, which is `D.diagPoint D.m D.piNPlaces` as the `calc` writes it,
  -- gives the same bound for the restriction at `1`: the change of lattice cancels the normalising
  -- division in the restriction map.
  rw [h_compositeLift_eq]
  refine GaugeLe.restrictToY_of_diag D (D.map_adeleExtension_diagPoint _ _) fun g ↦ ?_
  calc _ = ‖ιₚ c‖ * weylGauge _ (D.lastEntry D.m) (g * D.diagPoint D.m D.piNPlaces)
          ((chainCombination ϑ Ψ direct D.m ψ).val g) := weylGauge_smul ..
    _ ≤ D.N ^ (D.m * D.f * D.b) * D.N ^ ∑ _ ∈ Finset.range D.m, D.f * D.b := by
      grw [h_direct g, hc]
    _ = D.N ^ (2 * D.m * D.f * D.b) := by
      simp [← rpow_add (Nat.cast_pos.2 D.N_prime.pos), two_mul, add_mul, mul_assoc]

end ValuationAtLevel

end New.Data
