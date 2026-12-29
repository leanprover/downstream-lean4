module

import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.AdicEndomorphism
import TauCeti.LinearAlgebra.Matrix.Determinant.SeparatingRows
import TauCeti.LinearAlgebra.Matrix.FrobeniusKernel
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.SemilinearTransport
import TauCeti.LinearAlgebra.Matrix.SolutionFactorization
import TauCeti.LinearAlgebra.Matrix.Valuation.Kernel
public import Lib.PadicHodge.Kisin.PeriodMatrixBasis

/-!
# The frame theorem for a period matrix, with Frobenius and Galois action on the frame

The frame theorem `New.Lift.Chart.IsPeriodMatrix.exists_frame` for a period matrix `U`
(`New.Lift.Chart.IsPeriodMatrix`) over a chart with ring `S ⊂ A_inf`: the basis `Q`, `Z` of
`New.Lift.Chart.IsPeriodMatrix.exists_basis` is completed by partial inverses of `Q` and `Z`, a
Frobenius matrix `B` over `S`, and the Galois action on `Z`. The key point is `p ∤ det Q`; it rests
on

* `Matrix.exists_map_det_ne_zero_and_mulVec_eq_linearMap` (from Tau Ceti): a nonzero determinant
  from a separating set of rows;
* `Matrix.exists_mulVec_eq_zero_and_forall_comp_eq_of_det_eq_zero` (from Tau Ceti): Artin's minimal
  support argument over a valuation ring, applied to the reduction of `Q` modulo `p` over `O^♭`.

Here `π` is `WittVector.constantCoeff`, the reduction `A_inf → O^♭` modulo `p`, `ainfToBPlus` is the
map `A_inf → B⁺`, and `(n, g)` in `New.Period.FrobGal` acts as `φ ^ n g`.

Notions from other files:
* `New.Lift.Chart.E`: The image in S of the series X^e A + p; it equals ξ times a unit of A_inf.
* `New.Lift.Chart.bicommutant`: The S-subalgebra S_B of those y in B⁺ whose multiplication commutes
  with every S-linear endomorphism of B⁺ that maps `New.Period.amaxImage` into itself.
* `New.Period.tau`: The element τ = [ε^{1/p}] − 1 of A_inf, where the brackets denote the
  Teichmüller lift.
* `New.Lift.Chart.S`: For a chart, the Λ-subalgebra S of A_inf that is the image of the chart's map
  Λ[[X]] → A_inf.
* `New.Lift.Chart`: A chart: a Λ-algebra map Λ[[X]] → A_inf, Λ = W(F_{p^f}), sending X to a non-unit
  Teichmüller lift z = [u] and a series X^e A + p, A a unit, to ξ times a unit.

## Relation to the literature

Known result: Kisin lattice (Breuil–Kisin module) of a crystalline lattice. Only existence is proved
here, of a frame over A_inf with a Frobenius matrix over S, which spans the crystalline periods up
to powers of E. Finite height is not stated, and there is no equivalence of categories. The proof
works directly by linear retractions onto the Breuil–Kisin ring, without slope theory or étale
φ-modules. Source: M. Kisin, Crystalline representations and F-crystals, Progr. Math. 253 (2006),
459–496; Bhatt–Morrow–Scholze, Integral p-adic Hodge theory, Publ. IHÉS 128 (2018), 4.26–4.34;
Cais–Liu, On F-crystalline representations, Doc. Math. 21 (2016).
-/

@[expose] public section

namespace New.Lift.Chart

open Period BPlus Algebra Matrix MulSemiringAction Function Witt RingHom Ideal Quotient PreTilt
open WittVector renaming constantCoeff → π

variable {p : ℕ} [ThePrime p] {d : Type _} {c : Chart} [Fintype d]
  {Q : Matrix d d Ainf} {U Z : Matrix d d BPlus} {B : Matrix d d c.S} {h : ℕ} {v : Ainfˣ}

/-- Let `m ∈ FrobGal` and `C = ρ m(Q)` for matrices over `A_inf`. Then `m` maps the kernel of the
reduction of `Q` modulo `p` into the kernel of the reduction of `C`: if `π(Q) a = 0` then
`π(C) m(a) = 0`. -/
lemma map_mulVec_comp_eq_zero_of_eq_mul_smul {ρ C : Matrix d d Ainf} {m : FrobGal}
    {a : d → OFlat} (hC : C = ρ * m • Q) (ha : Q.map π *ᵥ a = 0) :
    C.map π *ᵥ toRingHom FrobGal OFlat m ∘ a = 0 := by
  exact mulVec_comp_eq_zero_of_eq_mul_map (by rw [hC, Matrix.map_mul]; rfl) ha

/-- Apply `m` to `U Z = E ^ h Q`, given `ρ m(U) = U F` and `w m(E) = E r`: then
`U w ^ h F m(Z) = E ^ h r ^ h ρ m(Q)`. Here `m` in `FrobGal` acts entrywise on matrices. -/
lemma mul_smul_mul_smul_eq_smul_map_of_mul_eq
    (hUZ : U * Z = c.E.val ^ h • Q.map ainfToBPlus) (m : FrobGal) (ρ : Matrix d d Ainf)
    (F : Matrix d d BPlus) (w : BPlus) (r : Ainf) (hU : ρ.map ainfToBPlus * m • U = U * F)
    (hE : w * ainfToBPlus (m • c.E.val) = ainfToBPlus (c.E.val * r)) :
    U * w ^ h • (F * m • Z) = c.E.val ^ h • (r ^ h • ρ * m • Q).map ainfToBPlus := by
  rw [smul_mul_assoc, ← algebraMap_smul BPlus (c.E.val ^ h), map_pow]
  exact mul_smul_mul_map_eq_smul_map_of_mul_eq ainfToBPlus (toRingHom FrobGal Ainf m)
    (toRingHom FrobGal BPlus m) (smul_algebraMap_eq_algebraMap_smul m)
    (by rw [← map_pow, algebraMap_smul]; exact hUZ) hU hE

variable [DecidableEq d]

/-- If every `c.adicBasis`-coordinate of `a ∈ A_inf` vanishes modulo `p`, then `p ∣ a`. -/
private lemma p_dvd_of_forall_coord_eq_zero {a : Ainf}
    (ha : ∀ i : c.adicBasis.Index, π (c.adicBasis.coord i a).val = 0) : (p : Ainf) ∣ a := by
  -- `O^♭` is separated for the `π z`-adic topology, as `z = seriesMap X` is not a unit.
  have h_haus : IsHausdorff (span {π (c.seriesMap PowerSeries.X)}) OFlat :=
    OFlat.isHausdorff_span_singleton_of_not_isUnit
      (mt WittVector.isUnit_iff_isUnit_coeff_zero.mpr c.not_isUnit_z)
  -- So `a` lies in `maxIdeal ^ n` modulo `ker π`, and `π a` is divisible by every `(π z) ^ n`.
  refine p_dvd_iff.mpr (h_haus.haus' _ fun n ↦ ?_)
  refine SModEq.zero.mpr <| mem_comap.mp <| (Submodule.restrictScalars_mem ..).mp <|
    c.adicBasis.mem_of_coord (n := n) ?_ fun i ↦ mul_mem_right _ _ (ker_le_comap π (ha i))
  simp [Ideal.map_pow, ← map_le_iff_le_comap, map_span, Chart.z]

/-- For a chart `c` (a Λ-algebra map Λ[[X]] → `A_inf`, Λ = `WittFq f`, sending X to z = [ϖ^♭]), let
`S = c.S` be its subring of `A_inf`, with `c.adicBasis` a (p, z)-adic topological basis of `A_inf`
over `S` whose `S`-linear coordinates are `c.adicBasis.coord i`. Let `Q` be a matrix over `A_inf`
such that, for `t` over `S`, `p` divides every entry of `Q t` only if `p` divides every entry of `t`
(`π (t i) = 0`). Then there are `N` over `S` with `p ∤ det N`, and `σ`, `τ`, such that `(N t) k` is
the coordinate `σ k` of entry `τ k` of `Q t`. -/
lemma exists_det_ne_zero_and_mulVec_eq_coord
    (hsat : ∀ t : d → c.S,
      (∀ j : d, ↑p ∣ (Q *ᵥ fun i : d ↦ (t i : Ainf)) j) → ∀ i : d, π (t i).val = 0) :
    ∃ (N : Matrix d d c.S) (σ : d → c.adicBasis.Index) (τ : d → d),
      π N.det.val ≠ 0 ∧
      ∀ (k : d) (t : d → c.S),
        (N *ᵥ t) k = c.adicBasis.coord (σ k) ((Q *ᵥ fun i : d ↦ (t i : Ainf)) (τ k)) := by
  exact exists_map_det_ne_zero_and_mulVec_eq_linearMap (π.domRestrict c.S) c.adicBasis.coord Q
    fun t ht ↦ hsat t fun j ↦ p_dvd_of_forall_coord_eq_zero fun i ↦ ht i j

/-- If `s` over `c.S` matches component `M` of `a` at component `M + n` (with `a ν = 1`),
`π(Q) (π(C) a ^ p ^ n) = 0`, and `N` extracts `c.adicBasis` coordinates of `Q` on vectors over
`c.S`, then component `M + n` of `π(det (N * C))` vanishes. -/
private lemma coeff_det_mul_eq_zero_of_mulVec_pow_eq_zero {N C : Matrix d d c.S}
    {σ : d → c.adicBasis.Index} {τ : d → d}
    (hNQ : ∀ (k : d) (t : d → c.S),
      (N *ᵥ t) k = c.adicBasis.coord (σ k) ((Q *ᵥ fun i : d ↦ (t i : Ainf)) (τ k)))
    {a : d → OFlat} {ν : d} (haν : a ν = 1) {M n : ℕ} {s : d → c.S}
    (hs : ∀ i : d, coeff M (a i) = coeff (M + n) (π (s i).val))
    (hCa : Q.map π *ᵥ C.map ((π : Ainf →+* OFlat).domRestrict c.S) *ᵥ a ^ p ^ n = 0) :
    coeff (M + n) (((π : Ainf →+* OFlat).domRestrict c.S) (N * C).det) = 0 := by
  -- Let `ψ` be the component `M + n` of the reduction, that is `θ ∘ φ ^ (-(M + n))` modulo `p`.
  -- This component of `Q C s` vanishes; by `exists_frobE_dvd_sub_of_dvd` the vanishing passes
  -- through `S`-linear maps `A_inf → S`, so `ψ` kills `N C s`.
  have hR_apply (x : c.S) : (π.domRestrict c.S) x = (x : Ainf).coeff 0 := rfl
  let ψ : c.S →+* ModP OC p := (coeff (M + n)).comp (π.domRestrict c.S)
  have hNCs (k : d) : ψ (((N * C) *ᵥ s) k) = 0 := by
    have hdvd : thetaPhiInv (M + n) (p : c.S).val ∣
        thetaPhiInv (M + n) ((Q *ᵥ fun i : d ↦ (C *ᵥ s) i) (τ k)) := by
      simpa [OFlat, ← eq_zero_iff_dvd, mk_thetaPhiInv_eq_coeff, mulVec_eq_sum, hs,
        ← iterate_frobenius, hR_apply] using congrArg (coeff (M + n)) (congrFun hCa (τ k))
    obtain ⟨x, y, hx⟩ :
        ∃ x : c.S,
          c.frobE (M + n) ∣ c.adicBasis.coord (σ k) ((Q *ᵥ fun i : d ↦ (C *ᵥ s) i) (τ k)) - p * x :=
      c.exists_frobE_dvd_sub_of_dvd _ (c.adicBasis.coord (σ k)) p _ hdvd
    have hψ_apply (x : c.S) : ψ x = coeff (M + n) (π x.val) := rfl
    rw [hψ_apply, ← mulVec_mulVec, hNQ, ← mk_thetaPhiInv_eq_coeff, eq_add_of_sub_eq hx]
    simp [CharP.cast_eq_zero, frobE_dvd_iff.mp dvd_rfl]
  -- As `ψ (s ν) = 1`, it kills `det (N C)`.
  have hψ_s : ψ (s ν) = 1 := by simpa [ψ, hR_apply, haν] using (hs ν).symm
  exact ψ.map_det_eq_zero_of_map_mulVec_eq_zero hNCs (by rw [hψ_s]; exact one_mem _)

/-- Let `Q` over `Ainf` be `p`-saturated over `S` (`p` divides every entry of `Q t`, for `t` over
`S`, only if `p` divides every entry of `t`), with `Q B` a left multiple of the Frobenius twist of
`Q`, `p ∤ det B`, and `Q` a left multiple of `(1, g) • Q` for each `g` in `Gp p` fixing `S` (`g`
acts on `A_inf` as `(1, g)` in `FrobGal`). Then `p ∤ det Q`. -/
lemma not_dvd_det_of_frobenius {ρ : Matrix d d Ainf}
    (hsat : ∀ t : d → c.S,
      (∀ j : d, ↑p ∣ (Q *ᵥ fun i : d ↦ (t i : Ainf)) j) → ∀ i : d, π (t i).val = 0)
    (hφ : Q * B.map (↑) = ρ * ((Multiplicative.ofAdd 1, 1) : FrobGal) • Q) (hB : π B.det.val ≠ 0)
    (hgal : ∀ g : Gp p, (∀ s : c.S, g • s.val = s) → ∃ ρ' : Matrix d d Ainf,
       Q = ρ' * ((1, g) : FrobGal) • Q) :
    ¬↑p ∣ Q.det := by
  -- Otherwise the reduction of `Q` kills a vector `a` fixed by the fixer of `S`, so approximable
  -- from `S`. This forces every component of `K = det B · det N ≠ 0` (mod `p`) to vanish.
  intro hp
  let R : c.S →+* OFlat := π.domRestrict c.S
  obtain ⟨N, σ, τ, hN, hNQ⟩ := exists_det_ne_zero_and_mulVec_eq_coord hsat
  -- `a`: a kernel vector of `π(Q)` with `a ν = 1`, fixed by every ring map `g` with
  -- `π(Q) (g ∘ a) = 0`
  obtain ⟨a, ν, haν, ha, hfix⟩ :=
    exists_mulVec_eq_zero_and_forall_comp_eq_of_det_eq_zero (M := Q.map π)
      ((π.map_det Q).symm.trans (p_dvd_iff.mp hp))
  have hga (g : Gp p) (hg : ∀ s : c.S, g • s.val = s) (i : d) : g • a i = a i := by
    obtain ⟨ρ', hρ'⟩ := hgal g hg
    exact congrFun (hfix _ (map_zero _) (map_one _)
      (map_mulVec_comp_eq_zero_of_eq_mul_smul hρ' ha)) i
  let K : OFlat := R B.det * R N.det
  refine mul_ne_zero hB hN (Perfection.ext (f := K) fun M ↦ ?_)
  -- Component `M` of the fixed vector `a` is component `M + n` of a vector `s` over `S`.
  have h_eventually : ∀ᶠ m in Filter.atTop, ∀ i : d, ∃ s : c.S,
      coeff M (a i) = coeff m (π s.val) :=
    Filter.eventually_all.mpr fun i ↦
      c.eventually_exists_coeff_eq_of_fixed (fun g hg ↦ hga g hg i) M
  have approx : ∃ n : ℕ, ∀ i : d, ∃ s : c.S, coeff M (a i) = coeff (M + n) (π s.val) :=
    ((add_right_injective M).nat_tendsto_atTop.eventually h_eventually).exists
  choose n s hs using approx
  -- `C` carries `a ^ p ^ n` to the kernel, with `π(det B) · π(det C) ∣ π(det B) ^ p ^ n`.
  obtain ⟨C, hCB, hCa⟩ := exists_dvd_pow_and_mulVec_mulVec_pow_eq_zero
    (i := c.S.val.toRingHom) (π := π) (φA := frobEnd) OFlat.frobEnd_apply (fun _ ↦ rfl) hφ ha n
  have hCK : K * R C.det ∣ K ^ p ^ n := by
    rw [mul_pow, mul_right_comm]
    exact mul_dvd_mul hCB (dvd_pow_self _ (pow_ne_zero n (NeZero.ne p)))
  -- Component `M + n` kills `det (N C)`, hence `K ^ p ^ n`, whose image is component `M` of `K`.
  have h_NC : coeff (M + n) (R N.det) * coeff (M + n) (R C.det) = 0 := by
    simpa only [det_mul, map_mul] using coeff_det_mul_eq_zero_of_mulVec_pow_eq_zero hNQ haν hs hCa
  have h_zero : coeff (M + n) (K * R C.det) = 0 := by simp [K, mul_assoc, h_NC]
  have h_pow : coeff (M + n) (K ^ p ^ n) = coeff M K := by simp [OFlat, ← iterate_frobenius]
  have h_map : coeff (M + n) (K * R C.det) ∣ coeff (M + n) (K ^ p ^ n) := map_dvd _ hCK
  rw [h_zero, zero_dvd_iff, h_pow] at h_map
  exact h_map.trans (map_zero _).symm

/-- Let `c` be a chart, let `E` be the image of its series X^e A + p (ξ times a unit),
`τ = [ε^{1/p}] - 1`, and `B⁺ = A_max[1/p]`. Let `U`, `U'` over `B⁺` satisfy `U U' = (E τ) ^ h`. If
every solution of `U Y = E ^ h X` with `X` over `A_inf` and `Y` over `B⁺` has `X = Q L` for some `L`
over `A_inf`, then `Q L = τ ^ h` for some `L` and `Q` divides `U` over `B⁺`. -/
lemma exists_mul_eq_tau_pow_and_map_dvd {U' : Matrix d d BPlus}
    (hUU' : U * U' = (c.E * tau) ^ h • 1)
    (hQ : ∀ {X : Matrix d d Ainf} {Y : Matrix d d BPlus},
      U * Y = c.E.val ^ h • X.map ainfToBPlus → ∃ L : Matrix d d Ainf, Q * L = X) :
    ∃ L : Matrix d d Ainf, Q * L = tau ^ h • 1 ∧ Q.map ainfToBPlus ∣ U := by
  obtain ⟨t, ht⟩ : ∃ t : Ainf, mu = c.E * tau * t := c.associated_E_mul_tau_mu.dvd
  obtain ⟨q, -, hqp⟩ : ∃ q ∈ c.bicommutant, q * p = 1 := c.exists_bicommutant_mul_p_eq_one
  refine ainfToBPlus.exists_mul_eq_and_map_dvd (e := c.E.val ^ h) (τ := tau ^ h) (t := t ^ h)
    (p := (p : Ainf)) (q := q) (by rw [map_natCast]; exact hqp)
    (by rw [← mul_pow, algebraMap_smul]; exact hUU')
    (fun hY ↦ hQ (by rw [← algebraMap_smul BPlus]; exact hY)) fun i j ↦ ?_
  obtain ⟨m, a, w, -, hka⟩ := (U i j).exists_Ainf_approx 0 h
  exact ⟨m, a, w, by
    rw [map_natCast, ← mul_pow, ← mul_pow, ← ht, map_pow, ← add_zero m]; exact hka⟩

/-- If `det Q ≠ 0` and `φ Q = v Q B` with `v` a unit and `B` over `S`, then `p ∤ det B`. -/
lemma constantCoeff_det_ne_zero
    (hQ₀ : Q.det ≠ 0) (hB : Q.map frobEnd = v • (Q * B.map (↑))) :
    π B.det.val ≠ 0 := by
  refine fun hB₀ ↦ not_dvd_det_of_map_eq_mul (φ := frobEnd) (p := (p : Ainf)) (C := (v : Ainf) • 1)
    (fun n x hx ↦ (map_dvd_iff (RingEquiv.ofBijective frobEnd frobEnd_bijective)).mp
      (by rw [map_pow, map_natCast]; exact hx))
    hQ₀ (by rw [smul_mul_assoc, one_mul, ← Units.smul_def, hB]) ?_
  exact (show B.det.val = (B.map (↑)).det from c.S.val.toRingHom.map_det B) ▸ p_dvd_iff.mpr hB₀

/-- Frobenius step of the frame theorem. Let `U Z = E ^ h Q` with `Z` over `S_B`, let every `x`
over `A_inf` with `U y = E ^ h x` for some `y` over `S_B` be `Q s` with `s` over `S` (`hspan`), let
`φ(U) = v U F` with `F` over `S_B`, and let `u ∈ S_B` invert `φ(E)`. Then `Q B = v⁻¹ φ(Q)` for a
matrix `B` over `S`; here `(ofAdd 1, 1)` in `FrobGal` acts as the Frobenius `φ`. -/
lemma exists_mul_map_eq_frobenius_smul {F : Matrix d d BPlus} {u : BPlus}
    (hZ : ∀ i j : d, Z i j ∈ c.bicommutant)
    (hUZ : U * Z = c.E.val ^ h • Q.map ainfToBPlus)
    (hspan : ∀ (x : d → Ainf) (y : d → BPlus), (∀ i : d, y i ∈ c.bicommutant) →
      U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x → ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x)
    (hF : ∀ i j : d, F i j ∈ c.bicommutant) (hφU : U.map frobEnd = v • (U * F))
    (hu : u ∈ c.bicommutant) (huE : u * ainfToBPlus (c.φ c.E) = 1) :
    ∃ B : Matrix d d c.S, Q * B.map (↑) = (v⁻¹ • 1) * ((.ofAdd 1, 1) : FrobGal) • Q := by
  have hU_frob : (v⁻¹ • 1 : Matrix d d Ainf).map ainfToBPlus * U.map frobEnd = U * F := by
    rw [hφU, Units.smul_def, Matrix.map_smul_one, smul_mul_assoc, one_mul, algebraMap_smul,
      ← Units.smul_def, inv_smul_smul]
  have hE_frob : (ainfToBPlus c.E.val * u) ^ h * ainfToBPlus (frobEnd (c.E.val ^ h)) =
      ainfToBPlus (c.E.val ^ h * 1) := by
    rw [map_pow, map_pow, ← mul_pow, mul_assoc, show frobEnd c.E.val = (c.φ c.E).val from rfl,
      huE, mul_one, mul_one, map_pow]
  obtain ⟨B, hB⟩ := c.S.val.toRingHom.exists_mul_map_eq_smul_of_spanning ainfToBPlus
    frobEnd_algebraMap c.bicommutant (fun _ ↦ c.frobEnd_mem_bicommutant) hZ hF
    (pow_mem (mul_mem (ainfToBPlus_mem_bicommutant _) hu) h)
    (by rw [algebraMap_smul]; exact hUZ) hU_frob hE_frob
    (fun x y hy hxy ↦ hspan x y hy (by rw [← algebraMap_smul BPlus]; exact hxy))
  exact ⟨B, hB.trans (one_smul _ _)⟩

/-- Galois step of the frame theorem. Let `U` be a period matrix of height `h` with `U Z = E ^ h Q`.
For `g` satisfying `c.FixesThetaZ` (this holds when `g` fixes `S` pointwise; the Frobenius factor
`v` is not used) there is `ρ` over `A_inf` with `U g(Z) = E ^ h ρ g(Q)`; here `(1, g)` in `FrobGal`
acts as `g`. -/
lemma IsPeriodMatrix.exists_mul_smul_eq_of_fixesThetaZ (hU : c.IsPeriodMatrix U h v)
    (hUZ : U * Z = c.E.val ^ h • Q.map ainfToBPlus) {g : Gp p} (hg : c.FixesThetaZ g) :
    ∃ ρ : Matrix d d Ainf,
      U * g • Z = c.E.val ^ h • (ρ * ((1, g) : FrobGal) • Q).map ainfToBPlus := by
  -- `g` acts on `U` through `ρ` (`exists_gal`) and multiplies `E` by a unit `r`
  -- (`associated_smul_E`); apply it to `U Z = E ^ h Q` with
  -- `mul_smul_mul_smul_eq_smul_map_of_mul_eq`.
  obtain ⟨ρ, hρ⟩ := hU.exists_gal g hg
  obtain ⟨r, hr⟩ := c.associated_smul_E g
  have hact : U * ((1, g) : FrobGal) • Z =
      c.E.val ^ h • ((r : Ainf) ^ h • ρ * ((1, g) : FrobGal) • Q).map ainfToBPlus := by
    simpa only [one_pow, one_smul, one_mul] using mul_smul_mul_smul_eq_smul_map_of_mul_eq hUZ (1, g)
      ρ 1 1 r
      (hρ.trans (mul_one U).symm) ((one_mul _).trans (congrArg ainfToBPlus hr.symm))
  exact ⟨(r : Ainf) ^ h • ρ, hact⟩

/-- Saturation step of the frame theorem. Let `det Q ≠ 0`, `U Z = E ^ h Q` with `Z` over `S_B`,
let `hspan` be as in `exists_basis`, and let `q ∈ S_B` invert `p`. If `p` divides every entry of
`Q s` for `s` over `S`, then `p` divides every entry of `s`: `π (s i) = 0`. -/
lemma constantCoeff_eq_zero_of_p_dvd_mulVec {q : BPlus} (hQ₀ : Q.det ≠ 0)
    (hUZ : U * Z = c.E.val ^ h • Q.map ainfToBPlus)
    (hspan : ∀ (x : d → Ainf) (y : d → BPlus), (∀ i : d, y i ∈ c.bicommutant) →
      U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x → ∃ s : d → c.S, Q *ᵥ (↑) ∘ s = x)
    (hZ : ∀ i j : d, Z i j ∈ c.bicommutant) (hq : q ∈ c.bicommutant) (hqp : q * p = 1)
    (s : d → c.S) (hs : ∀ j : d, ↑p ∣ (Q *ᵥ fun i : d ↦ (s i : Ainf)) j) (i : d) :
    π (s i).val = 0 := by
  obtain ⟨s', hs'⟩ := c.S.val.toRingHom.exists_map_eq_mul_of_dvd_mulVec_of_spanning ainfToBPlus
    c.bicommutant (e := ainfToBPlus (c.E.val ^ h)) (p := (p : c.S))
    (mulVec_injective_of_det_ne_zero hQ₀) (by rw [algebraMap_smul]; exact hUZ) hZ
    ainfToBPlus_mem_bicommutant hq (by rw [map_natCast, map_natCast]; exact hqp)
    (fun x y hy hxy ↦ hspan x y hy (by rw [← algebraMap_smul BPlus]; exact hxy)) hs
  exact p_dvd_iff.mp ⟨s' i, (hs' i).trans (by rw [map_mul, map_natCast]; rfl)⟩

/-- Galois step for `p ∤ det Q`. Let `U Z = E ^ h Q` with `Z` over `S_B` for a period matrix `U`.
For an element `g` of `G_p` that fixes `S` pointwise there is `ρ` over `A_inf` with `Q = ρ g(Q)`;
here `(1, g)` in `FrobGal` acts as `g`. -/
lemma IsPeriodMatrix.exists_eq_mul_smul_of_forall_smul_eq (hU : c.IsPeriodMatrix U h v)
    (hZ : ∀ i j : d, Z i j ∈ c.bicommutant) (hUZ : U * Z = c.E.val ^ h • Q.map ainfToBPlus)
    (g : Gp p) (hg : ∀ s : c.S, g • s.val = s) :
    ∃ ρ : Matrix d d Ainf, Q = ρ * ((1, g) : FrobGal) • Q := by
  -- `g` is an `S`-linear map that keeps `amaxImage`, so it commutes with `S_B` and fixes `Z`.
  have hgZ : g • Z = Z := by
    ext i j
    let gLin : BPlus →ₗ[c.S] BPlus :=
      ⟨(toRingHom _ _ g).toAddHom, by simp [c.S.smul_def, smul_def, hg]⟩
    -- evaluate at `1`: `g (Z i j) = Z i j * g 1 = Z i j`
    simpa [gLin] using LinearMap.congr_fun (hZ i j gLin smul_mem_amaxImage :
      gLin * lmul c.S BPlus (Z i j) = lmul c.S BPlus (Z i j) * gLin) 1
  -- The constants and `z` lie in `S`, so `g` satisfies `FixesThetaZ`; cancel `E ^ h` in
  -- `exists_mul_smul_eq_of_fixesThetaZ`.
  have hg_fixes : c.FixesThetaZ g := by simp [← theta_smul, FixesThetaZ, FixesLambda, hg ⟨_, _⟩]
  obtain ⟨ρ, hact⟩ := hU.exists_mul_smul_eq_of_fixesThetaZ hUZ hg_fixes
  rw [hgZ, hUZ] at hact
  -- `hact` reads `E ^ h Q = E ^ h ρ g(Q)` over `B⁺`; cancel `E ^ h ≠ 0` and the injective map
  -- `A_inf → B⁺`, entry by entry.
  refine ⟨ρ, Matrix.ext fun i j ↦ ?_⟩
  simpa [smul_def, c.E_ne_zero, -Matrix.map_mul] using congrFun (congrFun hact i) j

/-- Span step of the frame theorem. Let `p ∤ det Q` and let `hdvd` be as in
`exists_basis`. Then every solution of `U Y = E ^ h X` with `X` over `A_inf` has `X = Q L` for
some `L` over `A_inf`. -/
lemma exists_mul_eq_of_mul_eq_smul
    (hdvd : ∀ (x : d → Ainf) (y : d → BPlus), U *ᵥ y = c.E.val ^ h • ainfToBPlus ∘ x →
      ∀ (δ : Ainf) (l g : d → Ainf), ¬↑p ∣ δ → l ᵥ* Q = δ • g → δ ∣ l ⬝ᵥ x)
    (hp : ¬↑p ∣ Q.det) {X : Matrix d d Ainf} {Y : Matrix d d BPlus}
    (hY : U * Y = c.E.val ^ h • X.map ainfToBPlus) :
    ∃ L : Matrix d d Ainf, Q * L = X := by
  exact (exists_mul_eq_iff_forall_vecMul_eq_smul_dvd
    (mem_nonZeroDivisors_of_ne_zero fun h ↦ hp (h ▸ dvd_zero _))).mpr fun l g hlg j ↦
    hdvd _ _ (congrFun (congrArg col hY) j) _ l g hp hlg

/-- If `Q` over `A_inf` has nonzero determinant (`Q.det ≠ 0`) and `Q * Y * Z = a • Q` over `B⁺`,
then cancelling `Q` gives `Y * Z = a • 1`. -/
private lemma mul_eq_smul_one_of_map_mul_mul {Q : Matrix d d Ainf} {Y Z : Matrix d d BPlus}
    {a : Ainf} (hQ₀ : Q.det ≠ 0) (hUZ : Q.map ainfToBPlus * Y * Z = a • Q.map ainfToBPlus) :
    Y * Z = a • 1 := by
  -- Cancel `Q` in `Q Y Z = a Q`, as `det Q ≠ 0`.
  have h_det_eq : (Q.map ainfToBPlus).det = ainfToBPlus Q.det := (ainfToBPlus.map_det Q).symm
  have h_regular : IsLeftRegular (Q.map ainfToBPlus).det := by
    rw [h_det_eq]
    exact mul_right_injective₀ (by simpa using hQ₀)
  have h_QYZ : Q.map ainfToBPlus * (Y * Z) = Q.map ainfToBPlus * (a • 1) := by
    simp [hUZ, ← mul_assoc]
  exact (isRegular_of_isLeftRegular_det h_regular).left h_QYZ

omit [DecidableEq d] in
/-- If `U.mulVec` is injective, `U * Z = a • Q`, `U * Z' = a • ρ`, and `Q * G = ρ`, then
`U * Z' = a • (Q * G) = U * (Z * G)`, so cancelling `U` gives `Z' = Z * G`. -/
private lemma eq_mul_map_of_mul_eq_smul_mul {U Z Z' : Matrix d d BPlus}
    {Q G ρ : Matrix d d Ainf} {a : Ainf} (hU_inj : Function.Injective U.mulVec)
    (hUZ : U * Z = a • Q.map ainfToBPlus)
    (hZ' : U * Z' = a • ρ.map ainfToBPlus) (hG : Q * G = ρ) :
    Z' = Z * G.map ainfToBPlus := by
  have h_eq : U * Z' = U * (Z * G.map ainfToBPlus) := by
    rw [hZ', ← hG, Matrix.map_mul, ← smul_mul_assoc, ← hUZ, Matrix.mul_assoc]
  exact isLeftRegular_iff_mulVec_injective.mpr hU_inj h_eq

/-- The frame theorem. Let `U` be a period matrix of height `h` with Frobenius factor `v`; among
other things, `U` over `B⁺` divides `(E τ) ^ h` with τ = [ε^{1/p}] − 1, and `φ U = v U F` with `F`
over `S_B` = `c.bicommutant`. There are `Q`, `L` over `A_inf`, `Z`, `Z'` over `B⁺` and `B` over `S`
such that: (a) `Q L = τ ^ h`; (b) `Z` has entries in `S_B`; (c) `U Z = E ^ h Q`; (d) `Z' Z = E ^ h`;
(e) `φ Q = v Q B`; (f) if `g` satisfies `c.FixesThetaZ` (fixes Λ and θ(z)), then `g(Z) = Z G` for
some `G` over `A_inf`. Scalars stand for scalar matrices.

This proves the case of Kisin's theorem on the φ-module of a crystalline lattice over the
Breuil–Kisin ring that is used: it is stated for matrices, starts from a given period matrix over
`B⁺`, and says nothing on finite height. -/
lemma IsPeriodMatrix.exists_frame (hU : c.IsPeriodMatrix U h v) :
    ∃ (Q L : Matrix d d Ainf) (Z Z' : Matrix d d BPlus) (B : Matrix d d c.S),
      Q * L = tau ^ h • 1 ∧
      (∀ (i : d) (j : d), Z i j ∈ c.bicommutant) ∧
      U * Z = c.E.val ^ h • Q.map ainfToBPlus ∧
      Z' * Z = c.E.val ^ h • 1 ∧
      Q.map frobEnd = v • (Q * B.map (↑)) ∧
      ∀ g : Gp p, c.FixesThetaZ g → ∃ G : Matrix d d Ainf,
        g • Z = Z * Matrix.map G ainfToBPlus := by
  -- Take the basis `Q`, `Z` of `exists_basis`. Frobenius gives `B`; the key point is `p ∤ det Q`,
  -- after which every solution of `U Y = E ^ h X` has `X` in the span of `Q` over `Ainf`.
  -- `hspan`: if `U y = E ^ h x` with `y` over `S_B`, then `x ∈ Q S ^ d`.
  -- `hdvd`: if `U y = E ^ h x`, `p ∤ δ` and `δ` divides the row `l Q`, then `δ ∣ l ⬝ᵥ x`.
  obtain ⟨Q, Z, hQ₀, hZ, hUZ, hspan, hdvd⟩ := hU.exists_basis
  obtain ⟨U', hUU'⟩ := hU.exists_mul_eq_smul_one
  -- `hφU : φ U = v U F` with `F` over `S_B`
  obtain ⟨F, -, hF, -, hφU⟩ := hU.exists_frob
  -- `φ E` and `p` have inverses `u`, `q` in `S_B`.
  obtain ⟨u, hu, huE⟩ := c.exists_bicommutant_mul_phi_E_eq_one
  obtain ⟨q, hq, hqp⟩ := c.exists_bicommutant_mul_p_eq_one
  -- `hφ : Q B = v⁻¹ φ(Q)` with `B` over `S`
  obtain ⟨B, hφ⟩ := exists_mul_map_eq_frobenius_smul hZ hUZ hspan hF hφU hu huE
  have h_smul_Q : ((.ofAdd 1, 1) : FrobGal) • Q = Q.map frobEnd := rfl
  have hB : Q.map frobEnd = v • (Q * B.map (↑)) := by simp [hφ, ← h_smul_Q]
  have hB₀ : π B.det.val ≠ 0 := constantCoeff_det_ne_zero hQ₀ hB
  have hp : ¬↑p ∣ Q.det :=
    not_dvd_det_of_frobenius
      (constantCoeff_eq_zero_of_p_dvd_mulVec hQ₀ hUZ hspan hZ hq hqp) hφ hB₀
      (hU.exists_eq_mul_smul_of_forall_smul_eq hZ hUZ)
  -- Every solution of `U Y = E ^ h X` has `X = Q L` over `Ainf`, by `hdvd` and `p ∤ det Q`.
  have hQ {X : Matrix d d Ainf} {Y : Matrix d d BPlus}
      (hY : U * Y = c.E.val ^ h • X.map ainfToBPlus) : ∃ L : Matrix d d Ainf, Q * L = X :=
    exists_mul_eq_of_mul_eq_smul hdvd hp hY
  obtain ⟨L, hL, Y, rfl⟩ := exists_mul_eq_tau_pow_and_map_dvd hUU' hQ
  have hYZ : Y * Z = c.E.val ^ h • 1 := mul_eq_smul_one_of_map_mul_mul hQ₀ hUZ
  refine ⟨Q, L, Z, Y, B, hL, hZ, hUZ, hYZ, hB, fun g hg ↦ ?_⟩
  obtain ⟨ρ, hact⟩ := hU.exists_mul_smul_eq_of_fixesThetaZ hUZ hg
  obtain ⟨G, hG⟩ := hQ hact
  exact ⟨G, eq_mul_map_of_mul_eq_smul_mul hU.mulVec_injective hUZ hact hG⟩

end New.Lift.Chart
