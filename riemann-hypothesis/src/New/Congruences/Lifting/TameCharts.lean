module

import TauCeti.GroupTheory.Index.DvdPow
public import New.Congruences.Lifting.KisinCokernelBound
public import Lib.PadicComparison.Descent.TestCategory
import Lib.ClassField.Places.TameInertia
import Lib.PadicHodge.Crystalline.Regularity
import Lib.PadicHodge.Kisin.FrameTheorem
import New.Congruences.Lifting.HodgeExpansion

/-!
# Tame Kummer charts and the power of p that kills cokernels of Kisin modules

A tame chart `New.Lift.TameChart` is a Kummer chart `New.Lift.KummerChart`, with coordinate `z` and
exponent `e`, together with an element `s` of inertia. The power `s ^ k` multiplies `z` by `ξ ^ k`,
for some `ξ` in Λ = W(𝔽_{p^f}) that is a primitive e-th root of unity modulo `p`. The degree of a
polynomial that kills the operator induced by `s` bounds the power of `p` that kills the cokernel of
the map of Kisin modules attached to an extension of a trivial lattice `C` by a lattice `Y`. The
file also shows that, if Γ maps onto G_p, tame charts exist for each ramification index e dividing
p^f − 1, when p does not divide f.

## Main definitions and results

* `New.Lift.TameChart.exists_z_smul_eq_sum_tameGen`: if a polynomial `q` over `ℤ_p` kills the
  operator β induced by `s`, then `q(s)` maps the Kisin module into `z` times
  `New.Lift.KummerChart.JumpLattice.kisinAinf`.
* `New.Lift.TameChart.killsCokernel_of_isKilledBy`: if `Y` is potentially crystalline and a monic
  `q` kills β on `Y`, then `p ^ κ` kills the cokernel, that is, multiplies the constants of `C` into
  the image, as soon as `m (deg q + 1) ≤ κ`, `e ≤ p ^ m` and `p` is large against `κ` and the jumps.
* `New.Lift.exists_tameChart`: tame charts exist.

Notions from other files:
* `New.Lift.WittFq`: The ring Λ = W(𝔽_{p^f}) of constants, 𝔽_{p^f} taken inside the tilt O^♭.
* `New.Period.linearFrob`: For s in inertia, `linearFrob ρ s 0` is the B-linear operator β on B ⊗ T
  (B = `Bmax`) that acts as s on the vectors fixed by the elements of Γ near 1.
* `New.Lift.KummerChart.Letter`: A letter is a unit i of 𝔽_{p^f}. The coefficient ring O carries an
  element ζ with ζ^{p^f−1} = 1, and the letter-i part of W(C^♭) ⊗ L is where ζ acts as [i].

## Relation to the literature

See `New.Congruences.Lifting.CupOrthogonalityBounds` for related work.
-/

@[expose] public section

namespace New.Lift

/-!
## Tame charts and the power of p killing the cokernel of Kisin modules

Idea of the proof of `New.Lift.TameChart.killsCokernel_of_isKilledBy`: start from a power `z ^ ν`,
`ν < e`, in the ideal of multipliers and lower the exponent one step at a time.
-/

section TameKiller

open KummerChart JumpLattice Period WittVector Submodule FrobGroup Module Finset Polynomial
  LinearMap PairingSide algebraMap

/-- A tame Kummer chart for `Γ → G_p`. A Kummer chart gives constants `Λ = W(𝔽_{p^f})`, a
coordinate `z = chart.z ∈ A_inf`, an exponent `e` and a subgroup `Γ'` of `Γ` that fixes `Λ` and
`θ(z)`. A tame chart has `Γ'` normal and `p ∤ e`, an element `ϖ ∈ ℚ̄_p` fixed by `Γ'` with
`ϖ ^ e = p`, and an element `s ∈ Γ` with image in inertia (`IsWeilPair (toGp s) 0`) whose powers fix
`Λ` pointwise in `A_inf` (`FixesLambda`), such that `s ^ k` multiplies `z` by `ξ ^ k`. Here `ξ ∈ Λ`
is, modulo `p`, a primitive `e`-th root of unity. -/
class TameChart {p : outParam ℕ} [ThePrime p] (Γ : outParam (GroupOverGp p)) extends
    KummerChart Γ where
  /-- The element ξ of Λ = W(𝔽_{p^f}) by which the tame generator multiplies z. -/
  tameMultiplier : WittFq f
  /-- The tame generator s, an element of Γ. -/
  tameGen : Γ
  /-- Modulo p, ξ is a primitive e-th root of unity, e the exponent of the chart. -/
  isPrimitiveRoot_tameMultiplier : IsPrimitiveRoot (tameMultiplier.coeff 0) e
  /-- s^k z = ξ^k z. -/
  tameGen_pow_smul_z (k : ℕ) : toGp (tameGen ^ k) • chart.z.val = ↑(tameMultiplier ^ k) * chart.z
  /-- s lies in inertia. -/
  isWeilPair_tameGen : IsWeilPair (toGp tameGen) 0
  /-- Every power of s fixes Λ. -/
  fixesLambda_tameGen_pow (k : ℕ) : FixesLambda f (toGp (tameGen ^ k))
  /-- An element ϖ, an e-th root of p. -/
  ϖ : PadicAlgCl p
  /-- Every element of Γ' fixes ϖ. -/
  apply_varpi (g : subgroup) : toGp g.val ϖ = ϖ
  /-- ϖ^e = p. -/
  varpi_pow_eq : ϖ ^ e = p
  /-- p does not divide e. -/
  tame : ¬p ∣ e
  /-- Γ' is normal in Γ. -/
  [normal : subgroup.Normal]

namespace TameChart

open scoped TensorProduct

variable {p : ℕ} [ThePrime p] [Γ : GroupOverGp p] {d : TameChart Γ}

/-- Let `Γ` be a group with a map to `G_p = Gal(ℚ̄_p/ℚ_p)` of open image, and let `d` be a tame
chart for it. In particular, `d` gives a normal subgroup `Γ'` of `Γ` of index prime to `p`. Let `O`
be a finite free `ℤ_p`-algebra and `L` a finite free `O`-module with an action of `Γ` whose
restriction to `Γ'` is crystalline. Let `μ : W(C^♭) ⊗ L → B_dR` be a crystalline form: it is
`A_inf`-linear, `Γ'`-equivariant on `1 ⊗ L`, and its values on `1 ⊗ L` come from a `ℤ_p`-linear map
`L → Bmax`. Then its conjugate `x ↦ g⁻¹ μ(g x)` by `g ∈ Γ` is a crystalline form. -/
lemma conjForm_mem_crysForms {O : d.Coeffs} {L : d.JumpLattice O}
    {μ : L.Functional} (hμ : μ ∈ L.crysForms) (g : Γ) : conjForm μ g ∈ L.crysForms := by
  obtain ⟨h_equiv, l, hl⟩ := hμ
  -- The values of the conjugate form on `1 ⊗ L` come from the conjugate `t ↦ g⁻¹ l(g t)` of `l`.
  exact ⟨conjForm_mem_forms (fun h hh ↦ d.normal.conj_mem h hh g) h_equiv,
    DistribSMul.toLinearMap ℤ_[p] Bmax (toGp g)⁻¹ ∘ₗ l ∘ₗ overZp L.ρ g, fun t ↦ by simp [hl]⟩

/-- The `Bmax`-linear extension to `Bmax ⊗ L` of the `g`-conjugate `t ↦ g⁻¹ • l (g t)` of a
`ℤ_p`-linear map `l : L → Bmax`. -/
private noncomputable def conjBmaxForm {O : d.Coeffs} {L : d.JumpLattice O}
    (l : L.Carrier →ₗ[ℤ_[p]] Bmax) (g : Γ) : Bmax ⊗[ℤ_[p]] L.Carrier →ₗ[Bmax] Bmax :=
  (DistribSMul.toLinearMap ℤ_[p] Bmax (toGp g)⁻¹ ∘ₗ l ∘ₗ overZp L.ρ g).liftBaseChange Bmax

/-- On a vector of `Bmax ⊗ L` fixed near `1`, applying `conjBmaxForm l 1` after the linearised
inertia operator for `s ^ k` equals `conjBmaxForm l (s ^ k)`: on such a vector `linearFrob` for
`s ^ k` acts as `s ^ k`, which moves `conjBmaxForm l 1` to `conjBmaxForm l (s ^ k)` up to the
scalar `s ^ k`, and that scalar acts trivially because the value is fixed near `1`. -/
private lemma conjBmaxForm_one_linearFrob_tameGen_pow {O : d.Coeffs} {L : d.JumpLattice O}
    {μ : L.Functional} (hμ_equiv : μ ∈ L.forms) {l : L.Carrier →ₗ[ℤ_[p]] Bmax}
    (hl : ∀ t : L.Carrier, μ (DiagTensor.mk 1 t) = algebraMap Bmax BdR (l t))
    {y : Bmax ⊗[ℤ_[p]] L.Carrier}
    (hy : ∀ᶠ g in nearOne Γ, tensorAction Bmax (toGp g) (L.ρ g) y = y) (k : ℕ) :
    conjBmaxForm l 1 (linearFrob L.ρ (d.tameGen ^ k) 0 y) = conjBmaxForm l (d.tameGen ^ k) y := by
  have h_crys : IsPotentiallyCrystalline L.ρ := L.inClass.isPotentiallyCrystalline
  have hℓ_act (g g' : Γ) (z : Bmax ⊗[ℤ_[p]] L.Carrier) :
      conjBmaxForm l g' (tensorAction Bmax (toGp g) (L.ρ g) z) =
        toGp g • conjBmaxForm l (g' * g) z := by
    induction z with
    | tmul b t => simp [conjBmaxForm, tensorAction, mul_smul]
    | add z z' hz hz' => simp only [map_add, smul_add, hz, hz']
  have hℓ_coset (u : Γ) (g : d.subgroup) : conjBmaxForm l (u * g) = conjBmaxForm l u := by
    ext t
    have h_equiv : conjForm μ u (DiagTensor.mk 1 (L.ρ g t)) =
        toGp g.val • conjForm μ u (DiagTensor.mk 1 t) :=
      conjForm_mem_forms (fun h hh ↦ d.normal.conj_mem h hh u) hμ_equiv t g
    simpa [conjBmaxForm, hl, mul_smul, inv_smul_eq_iff, -map_pow] using h_equiv
  have h_fixed (u : Γ) : ∀ᶠ g in nearOne Γ, toGp g • conjBmaxForm l u y = conjBmaxForm l u y := by
    -- It suffices to consider `g ∈ Γ'`, since `Γ'` contains the elements near `1`.
    refine Filter.Eventually.mp hy (d.nearOne_le fun g hg ↦ ?_)
    calc toGp g.val • conjBmaxForm l u y
        = conjBmaxForm l u (tensorAction Bmax (toGp g.val) (L.ρ g) y) := by rw [hℓ_act, hℓ_coset]
      _ = conjBmaxForm l u y := congrArg (conjBmaxForm l u) hg
  have hs : IsWeilPair (toGp (d.tameGen ^ k)) 0 := d.isWeilPair_tameGen.pow k
  have h_frob : linearFrob L.ρ (d.tameGen ^ k) 0 y =
      tensorAction Bmax (toGp (d.tameGen ^ k)) (L.ρ (d.tameGen ^ k)) y :=
    linearFrob_apply h_crys hs hy
  calc conjBmaxForm l 1 (linearFrob L.ρ (d.tameGen ^ k) 0 y)
      = toGp (d.tameGen ^ k) • conjBmaxForm l (d.tameGen ^ k) y := by rw [h_frob, hℓ_act, one_mul]
    _ = conjBmaxForm l (d.tameGen ^ k) y := hs.smul_eq_of_fixed_nearOne (h_fixed (d.tameGen ^ k))

/-- If `q` kills `β = linearFrob L.ρ d.tameGen 0`, and `l : L → Bmax` represents a `Γ'`-equivariant
form `μ` on `1 ⊗ L`, then the conjugate `Bmax`-linear forms satisfy
`∑ q_k • conjBmaxForm l (d.tameGen ^ k) = 0`. -/
private lemma sum_coeff_smul_conjBmaxForm_eq_zero {O : d.Coeffs} {L : d.JumpLattice O}
    {q : ℤ_[p][X]} (hq_kills : aeval (linearFrob L.ρ d.tameGen 0) q = 0)
    {μ : L.Functional} (hμ_equiv : μ ∈ L.forms) {l : L.Carrier →ₗ[ℤ_[p]] Bmax}
    (hl : ∀ t : L.Carrier, μ (DiagTensor.mk 1 t) = algebraMap Bmax BdR (l t)) :
    ∑ k ∈ range (q.natDegree + 1), q.coeff k • conjBmaxForm l (d.tameGen ^ k) = 0 := by
  have h_crys : IsPotentiallyCrystalline L.ρ := L.inClass.isPotentiallyCrystalline
  -- The relation is tested on the vectors `y` fixed near `1`, which span.
  refine ext_on h_crys fun y hy ↦ ?_
  -- `conjBmaxForm l (s ^ k) y` is fixed near `1`, hence by the inertia element `s ^ k`.
  have h_beta (k : ℕ) :
      conjBmaxForm l 1 (linearFrob L.ρ (d.tameGen ^ k) 0 y) = conjBmaxForm l (d.tameGen ^ k) y :=
    conjBmaxForm_one_linearFrob_tameGen_pow hμ_equiv hl hy k
  have h_eval : conjBmaxForm l 1 (aeval (linearFrob L.ρ d.tameGen 0) q y) = 0 := by simp [hq_kills]
  simpa [h_beta, ← linearFrob_pow h_crys d.isWeilPair_tameGen, aeval_eq_sum_range] using h_eval

/-- Let `d` be a tame chart for a group `Γ → G_p`, with subgroup `Γ'` and inertia element
`s = d.tameGen`. Let `O` be a finite free `ℤ_p`-algebra and `L` a finite free `O`-module with an
action of `Γ` that is crystalline over `Γ'`.
* `β = linearFrob L.ρ s 0` is the `Bmax`-linear operator on `Bmax ⊗ L` that acts as `s` on the
  vectors fixed by the elements of `Γ` near `1`, and `q = ∑ q_k X ^ k` is a polynomial over `ℤ_p`
  with `q(β) = 0`.
* `μ : W(C^♭) ⊗ L → B_dR` is a crystalline form: it is `A_inf`-linear, `Γ'`-equivariant on `1 ⊗ L`,
  and its values on `1 ⊗ L` come from a `ℤ_p`-linear map `L → Bmax`.
* `x` lies in `L.kisinAinf`: it lies in `A_inf[1/τ] ⊗ L`, `τ = [ε^{1/p}] - 1`, and every
  `A_inf`-linear map to `B_dR` that is `Γ'`-equivariant on `1 ⊗ L` sends `φ ^ n x` into `B_dR⁺` for
  all `n ≥ 1`, with `φ` the Frobenius.

Then `∑ q_k • μ_k x = 0`, where `μ_k = conjForm μ (s ^ k)` is the conjugate `y ↦ s⁻ᵏ μ(sᵏ y)`. -/
lemma sum_coeff_smul_conjForm_apply_eq_zero {O : d.Coeffs} {L : d.JumpLattice O}
    {q : ℤ_[p][X]} (hq_kills : aeval (linearFrob L.ρ d.tameGen 0) q = 0)
    {μ : L.Functional} (hμ_crys : μ ∈ L.crysForms)
    {x : L.Ambient} (hx_mem : x ∈ L.kisinAinf) :
    ∑ k ∈ range (q.natDegree + 1), q.coeff k • conjForm μ (d.tameGen ^ k) x = 0 := by
  -- The conjugates of `μ` induce `Bmax`-linear forms `conjBmaxForm l g` satisfying the relation
  -- `hℓ_rel`; carrying it back to `1 ⊗ L` gives agreement on `kisinAinf`.
  obtain ⟨hμ_equiv, l, hl⟩ := hμ_crys
  have hℓ_rel : ∑ k ∈ range (q.natDegree + 1), q.coeff k • conjBmaxForm l (d.tameGen ^ k) = 0 :=
    sum_coeff_smul_conjBmaxForm_eq_zero hq_kills hμ_equiv hl
  have hℓ_tmul (g : Γ) (t : L.Carrier) :
      algebraMap Bmax BdR (conjBmaxForm l g (1 ⊗ₜ t)) = conjForm μ g (DiagTensor.mk 1 t) := by
    simp [conjBmaxForm, hl]
  -- Forms that agree on `1 ⊗ L` agree on `kisinAinf`.
  have h_values :
      basisValues (∑ k ∈ range (q.natDegree + 1), q.coeff k • conjForm μ (d.tameGen ^ k)) =
        basisValues 0 := by
    ext i
    simpa [basisValues, algebraMap.smul, hℓ_tmul] using
      congrArg (algebraMap Bmax BdR) (LinearMap.congr_fun hℓ_rel (1 ⊗ₜ _))
  simpa using apply_eq_of_mem_fracSpan _ 0 h_values (kisinAinf_le_fracSpan hx_mem)

/-- Let `Γ` be a group over `G_p = Gal(ℚ̄_p/ℚ_p)` with a tame chart `d`: this gives an element
`z = d.z` of `A_inf`, a subgroup `Γ'` of `Γ`, and an element `s = d.tameGen` with image in inertia
that multiplies `z` by a constant. Let `L` be a finite free module over a finite free `ℤ_p`-algebra,
with an action of `Γ` that is crystalline over `Γ'`. Let `q` over `ℤ_p` kill the operator
`β = linearFrob L.ρ s 0` that `s` induces on `Bmax ⊗ L`.

The `A_inf`-module `L.kisinAinf` consists of the `y` in `A_inf[1/τ] ⊗ L`, `τ = [ε^{1/p}] - 1`, such
that every `Γ'`-equivariant form sends `φ ^ n y` into `B_dR⁺` for all `n ≥ 1`, with `φ` the
Frobenius. Such a `y` is in `L.kisinModule` if, moreover, these forms take at `y` values in the
subfield `valueField 0` of `B_dR`, which the chart generates over the field fixed by `Γ'`.

Then, for `x` in `L.kisinModule`, `∑ q_k • s ^ k • x` is `z` times an element of `L.kisinAinf`. -/
lemma exists_z_smul_eq_sum_tameGen {O : d.Coeffs} {L : d.JumpLattice O}
    {q : ℤ_[p][X]} (hq_kills : aeval (linearFrob L.ρ d.tameGen 0) q = 0)
    {x : L.Ambient} (hx : x ∈ L.kisinModule) :
    ∃ y ∈ L.kisinAinf,
      d.z.val • y =
        ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k • FrobGroup.inr (d.tameGen ^ k) • x := by
  -- Write `μ_k` for the conjugate by `s ^ k` of a crystalline form `μ`. As `∑ q_k • μ_k x = 0`, the
  -- value of `μ` on the sum is `∑ q_k • (s ^ k - 1) (μ_k x)`, and `s ^ k - 1` produces a factor `z`
  -- once the denominators, powers of `E`, are cleared.
  have hx_ainf : x ∈ L.kisinAinf := hx.1
  obtain ⟨-, n, h_denominators⟩ := mem_kisinModule_iff_crysForms.mp hx
  set w : L.Ambient := ∑ k ∈ range (q.natDegree + 1), q.coeff k • inr (d.tameGen ^ k) • x with hw
  have hw_mem : w ∈ L.kisinAinf := sum_mem fun k _ ↦ smul_of_tower_mem _ (q.coeff k) <|
    smul_mem_kisinAinf (fun h hh ↦ d.normal.conj_mem h hh _) hx_ainf
  rw [← mem_smul_pointwise_iff_exists]
  refine mem_smul_kisinAinf_of_crysForms d.z_dvd_of_dvd_E_pow_mul hw_mem (n := 2 * n)
    fun μ hμ ↦ ?_
  have h_term (k : ℕ) :
      d.E.val ^ (2 * n) •
          (toGp (d.tameGen ^ k) • conjForm μ (d.tameGen ^ k) x - conjForm μ (d.tameGen ^ k) x) ∈
        BPlus ∙ algebraMap Ainf BdR d.z.val :=
    pow_smul_gal_sub_mem_span_of_dvd (d.z_dvd_sub (d.fixesLambda_tameGen_pow k))
      (h_denominators _ (conjForm_mem_crysForms hμ _))
  have h_value :
      μ w = ∑ k ∈ range (q.natDegree + 1), q.coeff k •
        (toGp (d.tameGen ^ k) • conjForm μ (d.tameGen ^ k) x - conjForm μ (d.tameGen ^ k) x) := by
    simp only [smul_sub, sum_sub_distrib,
      sum_coeff_smul_conjForm_apply_eq_zero hq_kills hμ hx_ainf]
    simp [hw]
  simpa only [h_value, smul_sum, smul_comm (d.E.val ^ (2 * n))] using
    sum_mem fun k _ ↦ smul_of_tower_mem _ (q.coeff k) (h_term k)

/-- Let `Γ` be a group over `G_p = Gal(ℚ̄_p/ℚ_p)`, `d` a tame chart for it, with tame generator `s`,
and `O` a finite free `ℤ_p`-algebra. A pairing side `S` consists of two lattices `Y` and `C` over
`O` with actions of `Γ` and an `O`-linear map from `C` to the crystalline cocycles of `Y`. It gives
the extension `Ỹ = S.extensionLattice` of `C`, with trivial action, by `Y`.

The hypothesis `IsKilledBy` says that `Y` is potentially crystalline and that `q`, a polynomial over
`ℤ_p` read over `O`, kills the operator `β` induced by `s` on `Bmax ⊗ Y`. Then `q * (X - 1)` kills
the operator `β` on `Bmax ⊗ Ỹ`. -/
lemma aeval_linearFrob_extensionLattice_eq_zero {O : d.Coeffs} {q : ℤ_[p][X]}
    {S : d.PairingSide O}
    (hY_killed : IsKilledBy S.ρ d.tameGen 0 (q.map (algebraMap ℤ_[p] O))) :
    aeval (linearFrob S.extensionLattice.ρ d.tameGen 0) (q * (X - 1)) = 0 := by
  -- `β - 1` maps into `Bmax ⊗ Y`, as `β = 1` on the trivial quotient; and there `q(β) = 0`.
  obtain ⟨hY_crys, hq_zero⟩ := hY_killed
  have h_crys : IsPotentiallyCrystalline S.extensionLattice.ρ :=
    S.extensionLattice.inClass.isPotentiallyCrystalline
  set β : End Bmax (Bmax ⊗[ℤ_[p]] S.extensionLattice.Carrier) :=
    linearFrob S.extensionLattice.ρ d.tameGen 0
  let ι : S.Carrier →ₗ[ℤ_[p]] S.extensionLattice.Carrier :=
    LinearMap.inl ℤ_[p] S.Carrier S.paramLattice
  let π : S.extensionLattice.Carrier →ₗ[ℤ_[p]] S.trivialLattice.Carrier :=
    LinearMap.snd ℤ_[p] S.Carrier S.paramLattice
  refine LinearMap.ext fun y ↦ ?_
  have h_triv : linearFrob S.trivialLattice.ρ d.tameGen 0 = 1 := by
    simp [IsCrystalline.linearFrob_eq_one, isAdmissible_of_cyclotomicGp_zpow 0, isWeilPair_tameGen]
  have h_quot : π.baseChange Bmax (β y - y) = 0 := by
    simp [baseChange_linearFrob h_crys d.isWeilPair_tameGen
      S.trivialLattice.inClass.isPotentiallyCrystalline π (by simp [π, extensionRep]), h_triv, β]
  obtain ⟨x, hx⟩ : ∃ x : Bmax ⊗[ℤ_[p]] S.Carrier, ι.baseChange Bmax x = β y - y :=
    (lTensor_exact Bmax .inl_snd snd_surjective _).1 h_quot
  -- The inclusion of `Y` commutes with `β`, hence with its powers.
  have h_comm : Function.Semiconj (ι.baseChange Bmax) (linearFrob S.ρ d.tameGen 0) β :=
    baseChange_linearFrob hY_crys d.isWeilPair_tameGen h_crys ι (by simp [ι, extensionRep])
  have hqY : aeval (linearFrob S.ρ d.tameGen 0) q = 0 := by
    simpa [eval₂_map, coeffEnd, aeval_def, ← AlgHom.toRingHom_eq_ofClass] using hq_zero
  calc aeval β (q * (X - 1)) y
      = aeval β q (ι.baseChange Bmax x) := by simp [hx]
    _ = ι.baseChange Bmax (aeval (linearFrob S.ρ d.tameGen 0) q x) := by
      simp [aeval_eq_sum_range, pow_apply_eq_iterate, h_comm.iterate_right _ x]
    _ = 0 := by simp [hqY]

/-- A tame chart `d` has an exponent `e`, prime to `p`, and an element `ξ = d.tameMultiplier` of
`Λ = W(𝔽_{p^f})` whose residue in `𝔽_{p^f}`, its `constantCoeff`, is a primitive `e`-th root of
unity. So, for a monic polynomial `Q` over `ℤ_p` and `ν ≤ e`, at most `deg Q` of the `k < ν` make
the residue of `Q(ξ ^ k) ∈ Λ` zero. -/
lemma count_constantCoeff_aeval_tameMultiplier_pow_le {Q : ℤ_[p][X]}
    (hQ : Q.Monic) {ν : ℕ} (hν : ν ≤ d.e)
    [DecidablePred fun k : ℕ ↦ constantCoeff (aeval (d.tameMultiplier ^ k) Q) = 0] :
    ν.count (fun k : ℕ ↦ constantCoeff (aeval (d.tameMultiplier ^ k) Q) = 0) ≤ Q.natDegree := by
  classical
  let red : ℤ_[p] →+* flatFq d.f := constantCoeff.comp (algebraMap ℤ_[p] (WittFq d.f))
  let bad : Finset ℕ := {k ∈ range ν | constantCoeff (aeval (d.tameMultiplier ^ k) Q) = 0}
  have h_roots : ∀ k ∈ bad, d.tameMultiplier.coeff 0 ^ k ∈ (Q.map red).roots := by
    simp +contextual [bad, red, aeval_def, hom_eval₂, eval_map, map_monic_ne_zero hQ,
      ← WittVector.constantCoeff_apply]
  have h_inj : Set.InjOn (fun k : ℕ ↦ d.tameMultiplier.coeff 0 ^ k) bad :=
    d.isPrimitiveRoot_tameMultiplier.injOn_pow.mono
      (coe_subset.2 ((filter_subset _ _).trans (range_mono hν)))
  calc ν.count (fun k : ℕ ↦ constantCoeff (aeval (d.tameMultiplier ^ k) Q) = 0)
      = #(bad.image fun k : ℕ ↦ d.tameMultiplier.coeff 0 ^ k) := by
        rw [Nat.count_eq_card_filter_range, card_image_of_injOn h_inj]
    _ ≤ (Q.map red).natDegree := card_le_degree_of_subset_roots (forall_mem_image.2 h_roots)
    _ ≤ Q.natDegree := natDegree_map_le

omit Γ in
/-- If `Q` is a polynomial over `ℤ_p` with `Q(1) = 0`, then in any commutative `ℤ_p`-algebra `A`
the weighted sum `∑ j, Q.coeff j • (p ^ t * (ξ ^ j * z) ^ (k + 1) - r • (w' + z * v' j))`
factors out `z` because the constant terms `w'` cancel. -/
private lemma sum_coeff_smul_eq_mul_of_eval_one {A : Type*} [CommRing A] [Algebra ℤ_[p] A]
    {Q : ℤ_[p][X]} (hQ_one : Q.eval 1 = 0) (ξ z w' : A) (v' : ℕ → A) (r t k : ℕ) :
    ∑ j ∈ range (Q.natDegree + 1),
        Q.coeff j • (p ^ t * (ξ ^ j * z) ^ (k + 1) - r • (w' + z * v' j)) =
      z * (aeval (ξ ^ (k + 1)) Q * (p ^ t * z ^ k) -
        r • ∑ j ∈ range (Q.natDegree + 1), Q.coeff j • v' j) := by
  have h_coeff : ∑ j ∈ range (Q.natDegree + 1), Q.coeff j = 0 := by
    simpa [eval_eq_sum_range] using hQ_one
  calc ∑ j ∈ range (Q.natDegree + 1),
          Q.coeff j • (p ^ t * (ξ ^ j * z) ^ (k + 1) - r • (w' + z * v' j))
      = ∑ j ∈ range (Q.natDegree + 1),
          (z * (Q.coeff j • (ξ ^ (k + 1)) ^ j * (p ^ t * z ^ k) -
            r • Q.coeff j • v' j) - Q.coeff j • r • w') := by
        refine sum_congr rfl fun j _ ↦ ?_
        simp only [Algebra.smul_def]
        ring
    _ = z * (aeval (ξ ^ (k + 1)) Q * (p ^ t * z ^ k) -
          r • ∑ j ∈ range (Q.natDegree + 1), Q.coeff j • v' j) := by
        simp [← mul_sum, ← sum_smul, h_coeff, aeval_eq_sum_range, sum_mul, smul_sum, -nsmul_eq_mul]

/-- If `d` is a tame chart for a group `Γ` over `G_p` (for a prime `p`, with structure map
`toGp`) with coordinate `z = d.z` and tame generator `s = d.tameGen`, `S` is a pairing side over
a coefficient ring `O`, and `Q` is a polynomial over `ℤ_p` killing
`linearFrob S.extensionLattice.ρ s 0`, then for any letter `i`, element `c` of `S.paramLattice`,
scalars `m, b ∈ A_inf`, and `x ∈ S.extensionLattice.stdOrdersPart 0 i` satisfying
`S.projTrivial.wittMap x = m • S.constantAt i c` and
`∑ j ∈ range (Q.natDegree + 1), Q.coeff j • (toGp (s ^ j) • m) = z * b`, there exists
`y ∈ S.extensionLattice.withOrders i (stdOrders 0)` with
`S.projTrivial.wittMap y = b • S.constantAt i c`. -/
private lemma exists_withOrders_wittMap_eq_of_sum_smul {O : d.Coeffs} {Q : ℤ_[p][X]}
    {S : d.PairingSide O}
    (hQ_kills : aeval (linearFrob S.extensionLattice.ρ d.tameGen 0) Q = 0)
    {i : d.Letter} {c : S.paramLattice.Carrier} {m b : Ainf}
    {x : S.extensionLattice.Ambient} (hx_std : x ∈ S.extensionLattice.stdOrdersPart 0 i)
    (hx_proj : S.projTrivial.wittMap x = m • S.constantAt i c)
    (h_sum : ∑ j ∈ range (Q.natDegree + 1), Q.coeff j • (toGp (d.tameGen ^ j) • m) = d.z * b) :
    ∃ y ∈ S.extensionLattice.withOrders i (stdOrders 0),
      S.projTrivial.wittMap y = b • S.constantAt i c := by
  have hx : x ∈ S.extensionLattice.kisinModule := by
    simpa only [frobKisinAinf_zero] using
      (mem_valueFieldPoints_and_letterPart_of_mem_stdOrdersPart hx_std).1
  -- `z • y` is the image of `x` under `Q(s)`.
  obtain ⟨y, hy, hzy⟩ := exists_z_smul_eq_sum_tameGen hQ_kills hx
  -- `s ^ j` fixes the constant `c`, so it acts on the projection through `m`.
  have h_act (j : ℕ) :
      S.trivialLattice.letterProj i (S.projTrivial.wittMap (FrobGroup.inr (d.tameGen ^ j) • x)) =
        (toGp (d.tameGen ^ j) • m) • S.constantAt i c := by
    have h_fix : FrobGroup.inr (d.tameGen ^ j) • S.constantAt i c = S.constantAt i c :=
      smul_constantAt (m := inr _) (d.fixesLambda_tameGen_pow j _) c
    have h_letter : S.trivialLattice.letterProj i (S.constantAt i c) = S.constantAt i c :=
      mem_letterPart_iff_letterProj.1 letterProj_mem_letterPart
    simp [hx_proj, frobGroup_smul_smul, h_fix, h_letter, -map_pow]
  refine ⟨S.extensionLattice.letterProj i y, letterProj_mem_withOrders (frobKisinAinf_zero.ge hy),
    ?_⟩
  -- Cancel `z`, which is a unit of `W(C^♭)`.
  suffices h : d.z.val • S.projTrivial.wittMap (S.extensionLattice.letterProj i y) =
      d.z.val • b • S.constantAt i c from
    (isUnit_algebraMap_wittCFlat_of_not_p_dvd d.not_p_dvd_z).smul_left_cancel.1
      (by simpa using h)
  calc d.z.val • S.projTrivial.wittMap (S.extensionLattice.letterProj i y)
      = S.trivialLattice.letterProj i (S.projTrivial.wittMap (d.z.val • y)) := by simp
    _ = (∑ j ∈ range (Q.natDegree + 1), Q.coeff j • (toGp (d.tameGen ^ j) • m)) •
          S.constantAt i c := by
      simp only [hzy, map_sum, LinearMap.map_smul_of_tower, h_act, sum_smul, smul_assoc]
    _ = d.z.val • b • S.constantAt i c := by simp [h_sum, mul_smul, -map_pow]

/-- Let `d` be a tame chart. It gives a coordinate `z = d.z ∈ A_inf` and a tame generator `s`, an
element of inertia that multiplies `z` by the constant
`ξ = d.tameMultiplier ∈ W(𝔽_{p^f}) = WittFq d.f`. Let `Ỹ` be the extension of `C` by `Y` given by
the pairing side `S`, and let `Q` over `ℤ_p`, with `Q(1) = 0`, kill the operator induced by `s` on
`Bmax ⊗ Ỹ`.

The ideal `S.liftIdeal r 0 i` of `A_inf` is generated by the natural number `r` and by the elements
that multiply the letter-`i` part of `A_inf ⊗ C` into the image of the letter-`i` part of
`S.extensionLattice.kisinAinf`, the Kisin module of `Ỹ` over `A_inf`: this consists of the elements
of `A_inf[1/τ] ⊗ Ỹ`, `τ = [ε^{1/p}] - 1`, whose images by all positive powers of Frobenius are sent
into `B_dR⁺` by the equivariant forms.

If `p ^ t * z ^ (k + 1)` lies in this ideal, then so does `Q(ξ ^ (k + 1)) * p ^ t * z ^ k`. -/
lemma aeval_tameMultiplier_pow_mul_mem_liftIdeal {O : d.Coeffs} {Q : ℤ_[p][X]}
    {S : d.PairingSide O}
    (hQ_kills : aeval (linearFrob S.extensionLattice.ρ d.tameGen 0) Q = 0) (hQ_one : Q.eval 1 = 0)
    {r t k : ℕ} {i : d.Letter} (h_mem : p ^ t * d.z.val ^ (k + 1) ∈ S.liftIdeal r 0 i) :
    algebraMap (WittFq d.f) Ainf (aeval (d.tameMultiplier ^ (k + 1)) Q) * (p ^ t * d.z.val ^ k) ∈
      S.liftIdeal r 0 i := by
  -- Lift `(p ^ t * z ^ (k + 1) - r * u) * c` to the extension and divide by `z` via
  -- `exists_withOrders_wittMap_eq_of_sum_smul`.
  obtain ⟨u, hu⟩ := S.exists_lift_of_mem_liftIdeal (f := p ^ t * d.z ^ (k + 1)) h_mem
  -- Write `u = w + z * v` with `w ∈ Λ`; then `s ^ j` sends `u` to `w + ξ ^ j * z * s ^ j v`.
  obtain ⟨w, v, rfl⟩ := d.exists_eq_const_add_z_mul u
  let ξ : Ainf := algebraMap (WittFq d.f) Ainf d.tameMultiplier
  let w' : Ainf := algebraMap (WittFq d.f) Ainf w
  -- `a j` is the image of the multiplier under `s ^ j`, and `Q(s)` sends the multiplier to `z * b`.
  let v' (j : ℕ) : Ainf := toGp (d.tameGen ^ j) • v.val * ξ ^ j
  let a (j : ℕ) : Ainf := p ^ t * (ξ ^ j * d.z) ^ (k + 1) - r • (w' + d.z * v' j)
  let b : Ainf :=
    algebraMap (WittFq d.f) Ainf (aeval (d.tameMultiplier ^ (k + 1)) Q) * (p ^ t * d.z.val ^ k) -
      r • ∑ j ∈ range (Q.natDegree + 1), Q.coeff j • v' j
  -- `s ^ j` fixes `w` and multiplies `z` by `ξ ^ j`.
  have h_scalar (j : ℕ) : toGp (d.tameGen ^ j) •
      (p ^ t * d.z ^ (k + 1) - r • (algebraMap (WittFq d.f) d.S w + d.z * v)).val = a j := by
    have hz : toGp (d.tameGen ^ j) • d.z.val = ξ ^ j * d.z := by
      simpa [ξ, -map_pow, ← map_pow (algebraMap (WittFq d.f) Ainf)] using
        d.tameGen_pow_smul_z j
    simp [a, v', w', -map_pow, hz, fixesLambda_tameGen_pow, smul_sub, mul_assoc, mul_comm]
  -- The terms in `w` cancel because `Q(1) = 0`.
  have h_sum : ∑ j ∈ range (Q.natDegree + 1), Q.coeff j • a j = d.z * b := by
    simpa [a, b, ξ, aeval_eq_sum_range, algebraMap.smul, -nsmul_eq_mul] using
      sum_coeff_smul_eq_mul_of_eval_one hQ_one ξ d.z.val w' v' r t k
  refine mem_liftIdeal_iff.2 ⟨∑ j ∈ range (Q.natDegree + 1), Q.coeff j • v' j, fun c ↦ ?_⟩
  obtain ⟨x, hx_std, hx_proj⟩ := hu _ (constantAt_mem_stdOrdersPart c)
  -- Transfer the lift of `(p ^ t * z ^ (k + 1) - r * u) * c` to a lift of `b * c`.
  exact exists_withOrders_wittMap_eq_of_sum_smul hQ_kills hx_std hx_proj
    (by simpa only [h_scalar] using h_sum)

/-- If `d` is a tame chart for a group `Γ` over `G_p` (for a prime `p`) with coordinate
`z = d.z ∈ A_inf`, exponent `e = d.e ≤ p ^ m`, tame generator `s = d.tameGen`, and multiplier
`ξ = d.tameMultiplier ∈ W(𝔽_{p^f})`, `S` is a pairing side over a coefficient ring `O`, and
`Q` is a polynomial over `ℤ_p` with `Q(1) = 0` killing `linearFrob S.extensionLattice.ρ s 0`,
then `S.KillsCokernel i κ 0` holds whenever `k < e`,
`p ^ t * z ^ k ∈ S.liftIdeal (p ^ (κ + 1)) 0 i` for a letter `i`, and `m * c + t ≤ κ`, where
`c` is the number of `j ≤ k` with `constantCoeff (aeval (ξ ^ j) Q) = 0`. -/
private lemma killsCokernel_of_p_pow_mul_z_pow_mem_liftIdeal {O : d.Coeffs} {S : d.PairingSide O}
    {Q : ℤ_[p][X]} {m κ k t : ℕ} {i : d.Letter}
    (hQ_kills : aeval (linearFrob S.extensionLattice.ρ d.tameGen 0) Q = 0)
    (hQ_one : Q.eval 1 = 0) (he_le : d.e ≤ p ^ m) (hk : k < d.e)
    [DecidablePred fun j : ℕ ↦ constantCoeff (aeval (d.tameMultiplier ^ j) Q) = 0]
    (ht : m * (k + 1).count
        (fun j : ℕ ↦ constantCoeff (aeval (d.tameMultiplier ^ j) Q) = 0) + t ≤ κ)
    (h_ideal : p ^ t * d.z.val ^ k ∈ S.liftIdeal (p ^ (κ + 1)) 0 i) :
    S.KillsCokernel i κ 0 := by
  -- Lower the exponent `k` one step at a time: the step from `k + 1` is free if
  -- `Q(tameMultiplier ^ (k + 1))` is a unit and costs a factor `p ^ m` otherwise.
  induction k generalizing t with
  | zero =>
    -- As `t ≤ κ`, `p ^ κ` lies in the ideal, and Nakayama's lemma removes the modulus.
    refine killsCokernel_of_p_pow_mem_liftIdeal (by
      simpa using p_pow_mul_z_pow_mem_liftIdeal_mono (le_of_add_le_right ht) le_rfl h_ideal)
  | succ k ih =>
    rw [Nat.count_succ] at ht
    split_ifs at ht with h_bad
    · -- Costly step: going down from `z ^ (k + 1)` to `z ^ k` costs `v_p(k + 1) + 1` factors `p`,
      -- at most `m` since `k + 1 < p ^ m`.
      have h_val : padicValNat p (k + 1) < m :=
        Nat.padicValNat_def (p := p) ▸ (multiplicity_le_nat_log (k + 1)).trans_lt
          (Nat.log_lt_of_lt_pow (by simp) (hk.trans_le he_le))
      have h_down : p ^ (t + padicValNat p (k + 1) + 1) * d.z.val ^ k ∈
          S.liftIdeal (p ^ (κ + 1)) 0 i :=
        p_pow_mul_z_pow_pred_mem_liftIdeal k.succ_pos h_ideal
      have h_lower : p ^ (t + m) * d.z.val ^ k ∈ S.liftIdeal (p ^ (κ + 1)) 0 i :=
        p_pow_mul_z_pow_mem_liftIdeal_mono (by omega) le_rfl h_down
      exact ih hk.le (t := t + m) (by lia) h_lower
    · -- Free step: `Q(tameMultiplier ^ (k + 1))` is a unit.
      have h_unit : IsUnit (algebraMap (WittFq d.f) Ainf (aeval (d.tameMultiplier ^ (k + 1)) Q)) :=
        (isUnit_of_coeff_zero_ne_zero _ h_bad).map _
      exact ih hk.le (t := t) ht <| (Ideal.unit_mul_mem_iff_mem _ h_unit).1 <|
        aeval_tameMultiplier_pow_mul_mem_liftIdeal hQ_kills hQ_one h_ideal

/-- Let `Γ` be a group over `G_p = Gal(ℚ̄_p/ℚ_p)`. Let `d` be a tame chart for it: a coordinate
`z ∈ A_inf` of exponent `e` prime to `p`, with an element `s` of inertia that multiplies `z` by a
constant `ξ`, a primitive `e`-th root of unity modulo `p`. Let `O` be a finite free `ℤ_p`-algebra
with its element `O.ζ`, `ζ ^ (p ^ f - 1) = 1`. Let `S` be a pairing side over `O`: lattices `Y`, `C`
with a map from `C` to the crystalline cocycles of `Y`, hence an extension `Ỹ` of the trivial
lattice `C` by `Y`. For a letter `i ∈ 𝔽_{p^f}ˣ`, the finite set `S.jumpSet i` holds the jumps of the
Hodge filtration of `Y` at the embeddings of `O` that send `O.ζ` to the Teichmüller lift of `i`.

Suppose that all these jumps are `≤ n`, that `Y` is potentially crystalline and that a monic `q`
over `ℤ_p` kills the operator induced by `s` on `Bmax ⊗ Y`; the last two conditions are
`IsKilledBy`, whose `0` is the power of Frobenius composed with `s`. If `e ≤ p ^ m`,
`m (deg q + 1) ≤ κ` and `n + κ + 2 < p`, then `S.KillsCokernel i κ 0`: multiplication by
`p ^ κ * E ^ 0 = p ^ κ`, `E` the generator of `ker θ`, kills the cokernel at `i`. -/
lemma killsCokernel_of_isKilledBy {O : d.Coeffs} {n m : ℕ} {q : ℤ_[p][X]} {S : d.PairingSide O}
    (hY_killed : IsKilledBy S.ρ d.tameGen 0 (q.map (algebraMap ℤ_[p] O)))
    (h_jumps : ∀ i : d.Letter, ∀ u ∈ S.jumpSet i, u ≤ n) (hq_monic : q.Monic)
    (he_le : d.e ≤ p ^ m) {κ : ℕ} {i : d.Letter} (h_small : n + κ + 2 < p)
    (h_cost : m * (q.natDegree + 1) ≤ κ) :
    S.KillsCokernel i κ 0 := by
  classical
  -- Start from `z ^ ν`, `ν < e`, in the ideal of modulus `p ^ (κ + 1)`, bound the costly steps
  -- for `Q = q * (X - 1)` by `deg Q`, and descend via
  -- `killsCokernel_of_p_pow_mul_z_pow_mem_liftIdeal`.
  obtain ⟨ν, hzν, hν_le⟩ := exists_z_pow_mem_liftIdeal h_jumps κ
  have hν : ν < d.e := by nlinarith [NeZero.pos d.e, (by omega : n + κ < p - 1)]
  let Q : ℤ_[p][X] := q * (X - Polynomial.C 1)
  have hQ_kills : aeval (linearFrob S.extensionLattice.ρ d.tameGen 0) Q = 0 := by
    simpa only [Q, C_1] using aeval_linearFrob_extensionLattice_eq_zero hY_killed
  let bad (k : ℕ) : Prop := constantCoeff (aeval (d.tameMultiplier ^ k) Q) = 0
  have h_count : m * (ν + 1).count bad ≤ κ := by
    have h_deg : (ν + 1).count bad ≤ Q.natDegree :=
      count_constantCoeff_aeval_tameMultiplier_pow_le (hq_monic.mul (monic_X_sub_C 1)) hν
    grw [h_deg, natDegree_mul_le, natDegree_X_sub_C, h_cost]
  exact killsCokernel_of_p_pow_mul_z_pow_mem_liftIdeal hQ_kills (eval_mul_X_sub_C 1) he_le
    hν (t := 0) h_count (by simpa using hzν i)

end TameChart

end TameKiller

/-!
## Existence of tame Kummer charts of given ramification index
-/

section TameChartExists

open Period WittVector Selmer NeZero Function PadicComplex QuotientGroup

variable {p : ℕ} [hp : ThePrime p]

/-- If `g : Gp p` fixes every `N`-th root of unity in `PadicAlgCl p` and
`(g ϖ / ϖ) ^ N = 1`, then `g ^ N` fixes `ϖ`. For nonzero `ϖ`, each application of `g`
multiplies `ϖ` by the `g`-invariant root of unity `g ϖ / ϖ`. -/
private lemma pow_apply_eq_self_of_fixes_roots {N : ℕ} {g : Gp p} {ϖ : PadicAlgCl p}
    (h_quot : (g ϖ / ϖ) ^ N = 1)
    (hg : ∀ ζ : PadicAlgCl p, ζ ^ N = 1 → g ζ = ζ) : (g ^ N) ϖ = ϖ := by
  by_cases ϖ_eq : ϖ = 0
  · simp [ϖ_eq]
  · have hpow : ∀ n, (g ^ n) ϖ = (g ϖ / ϖ) ^ n * ϖ := Nat.rec (by simp) fun n ih ↦ by
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hg _ h_quot,
        pow_succ, mul_assoc, div_mul_cancel₀ _ ϖ_eq]
    rw [hpow, h_quot, one_mul]

/-- Every `g : Gp p` raises each `(p ^ f - 1)`-th root of unity `ζ` in `PadicAlgCl p` to some power
`p ^ n`, and `p ^ f ≡ 1` modulo `p ^ f - 1`, so `g ^ f` fixes `ζ`. -/
private lemma pow_apply_eq_self_of_pow_sub_one {f : ℕ+} (hN : ¬p ∣ p ^ f.val - 1) (g : Gp p)
    {ζ : PadicAlgCl p} (hζ : ζ ^ (p ^ f.val - 1) = 1) : (g ^ f.val) ζ = ζ := by
  obtain ⟨n, hn⟩ := exists_apply_eq_pow hN hζ g
  have hpow : ∀ j, (g ^ j) ζ = ζ ^ (p ^ j) ^ n := Nat.rec (by simp) fun j ih ↦ by
    rw [pow_succ, AlgEquiv.mul_apply, hn, map_pow, ih, ← pow_mul, pow_succ, mul_pow]
  rw [hpow, pow_eq_pow_of_modEq ((Nat.modEq_sub one_le).pow n) hζ, one_pow, pow_one]

/-- Let `f` be a positive integer prime to `p`, let `e` divide `p ^ f - 1`, and let `ϖ ^ e = p` in
`ℚ̄_p`. The elements of `Gp p = Gal(ℚ̄_p/ℚ_p)` that fix `ϖ` and the image of the Witt vectors
`W(𝔽_{p^f})` in `A_inf` (`FixesLambda f`) form an open normal subgroup of index prime to `p`. -/
lemma exists_normal_fixer_index_coprime {e : ℕ} {f : ℕ+} (hf : ¬p ∣ f)
    (he : e ∣ p ^ f.val - 1) {ϖ : PadicAlgCl p} (hϖ : ϖ ^ e = p) :
    ∃ U : OpenSubgroup (Gp p),
      (∀ g : Gp p, g ∈ U ↔ FixesLambda f g ∧ g ϖ = ϖ) ∧ U.Normal ∧ U.index.Coprime p := by
  -- `U` is the stabiliser of `ϖ` in the fixer `V` of the `N`-th roots of unity, `N = p ^ f - 1`.
  -- The exponent of `G_p / U` divides `f * N`, which is prime to `p`.
  set N : ℕ := p ^ f.val - 1
  have hN : ¬p ∣ N := not_dvd_pow_sub_one
  have ϖ_ne : ϖ ≠ 0 :=
    ne_zero_pow (ne_zero_of_dvd_ne_zero (NeZero.ne _) he) (hϖ.trans_ne (NeZero.ne _))
  have quot_pow (g : Gp p) : (g ϖ / ϖ) ^ N = 1 := by
    obtain ⟨m, hm⟩ := he
    simp [hm, hϖ, pow_mul, div_pow, ← map_pow, hp.out.ne_zero]
  let V : Subgroup (Gp p) := (cyclotomicCharMod (Γ := Gp p) (PadicAlgCl p) N).ker
  have mem_V {g : Gp p} : g ∈ V ↔ ∀ ζ : PadicAlgCl p, ζ ^ N = 1 → g ζ = ζ := by
    simpa [V, Units.val_eq_one] using
      cyclotomicCharMod_eq_iff (Ω := PadicAlgCl p) (N := N) (g := g) (a := 1)
  let U : OpenSubgroup (Gp p) := ⟨V, isOpen_ker_cyclotomicCharMod.out⟩ ⊓
    ⟨MulAction.stabilizer (Gp p) ϖ, isLocalGalois_padic.isOpen_stabilizer ϖ⟩
  have mem_U {g : Gp p} : g ∈ U ↔ g ∈ V ∧ g ϖ = ϖ := .rfl
  -- An element `n` of `U` fixes `ϖ` and the root of unity `g⁻¹ ϖ / ϖ`, so it fixes `g⁻¹ ϖ`.
  have U_normal : U.Normal := ⟨fun n hn g ↦ mem_U.mpr
    ⟨(MonoidHom.normal_ker _).conj_mem n hn.1 g, by
      simpa [← g.eq_symm_apply, (mem_U.mp hn).2, ϖ_ne] using
        mem_V.mp hn.1 _ (quot_pow g.symm)⟩⟩
  -- An element of `V` multiplies `ϖ` by the root of unity `g ϖ / ϖ`, which it fixes.
  have pow_mem_U {g : Gp p} (hg : g ∈ V) : g ^ N ∈ U :=
    mem_U.mpr ⟨pow_mem hg N, pow_apply_eq_self_of_fixes_roots (quot_pow g) (mem_V.mp hg)⟩
  -- Every `g` raises a root of unity `ζ` to some power `p ^ n`, and `p ^ f ≡ 1`, so `g ^ f ∈ V`.
  have pow_mem_V (g : Gp p) : g ^ f.val ∈ V :=
    mem_V.mpr fun _ hζ ↦ pow_apply_eq_self_of_pow_sub_one hN g hζ
  -- Every (f * N)-th power lies in U, so its index divides a power of f * N.
  have : U.toSubgroup.FiniteIndex := ⟨Subgroup.index_ne_zero_of_finite⟩
  obtain ⟨m, hm⟩ : ∃ m, U.index ∣ (f * N) ^ m :=
    U.toSubgroup.exists_index_dvd_pow_of_forall_exists_pow_pow_mem fun g ↦
      ⟨1, by rw [pow_one, pow_mul]; exact pow_mem_U (pow_mem_V g)⟩
  exact ⟨U, fun g ↦ by rw [mem_U, mem_V, fixes_roots_iff_fixesLambda], U_normal, .of_dvd_left hm
    ((hp.out.coprime_iff_not_dvd.2 (hp.out.not_dvd_mul hf hN)).symm.pow_left m)⟩

/-- A chart is given by constants `W(𝔽_{p^f})`, an exponent `e` and an element `ϖ^♭` of the tilt of
`O_{ℂ_p}`, with coordinate `z = [ϖ^♭]`. If `ϖ ^ e = p`, some chart with the given `f` and `e` has
a `ϖ^♭` that untilts to `ϖ`. -/
lemma exists_chart_untilt_varpiFlat_eq {e : ℕ} (f : ℕ+) {ϖ : OC} (hϖ : ϖ ^ e = p) :
    ∃ c : Chart, c.f = f ∧ c.e = e ∧ c.varpiFlat.untilt = ϖ := by
  obtain ⟨_, -, charts⟩ := exists_chart_of_pow_mul_eq_neg f (x := ϖ) (e := e) (-1) (by simp [hϖ])
  obtain ⟨c, hc_f, -, hc_untilt, hc_e, -⟩ := charts (-1) (by simp)
  exact ⟨c, hc_f, hc_e, hc_untilt⟩

/-- Inertia is transitive on towers of roots of `p`: if `ϖ^♭` of a chart `c` (with coordinate
`z = [ϖ^♭]`) and `x` both untilt to `e`-th roots of `p`, an element of inertia maps `z` to `[x]`. -/
lemma exists_inertia_smul_z_eq_teichmuller (c : Chart)
    (hc_untilt_pow : c.varpiFlat.untilt ^ c.e = p) {x : OFlat}
    (hx_untilt_pow : x.untilt ^ c.e = p) :
    ∃ s ∈ inertiaGroup (Gp p) (intQpBar p), s • c.z.val = teichmuller p x := by
  have h_trans {a b : PadicAlgCl p} {n : ℕ} (ha : a ^ n = p) (hb : b ^ n = a ^ n) :
      ∃ g ∈ inertiaGroup (Gp p) (intQpBar p), g • a = b :=
    isLocalGalois_padic.exists_inertia_smul_eq_of_pow_eq isUniformizer_ell (by simpa) hb
  rw [c.z_eq_teichmuller]
  exact exists_smul_teichmuller_eq _ h_trans c.varpiFlat x c.e (by simp [hc_untilt_pow])
    (hx_untilt_pow.trans hc_untilt_pow.symm)

/-- An element of inertia fixes the constants `W(𝔽_{p^f})`. -/
lemma fixesLambda_of_mem_inertiaGroup (f : ℕ+) {g : Gp p}
    (hg : g ∈ inertiaGroup (Gp p) (intQpBar p)) : FixesLambda f g :=
  (fixes_roots_iff_fixesLambda g).1 (apply_eq_self_of_mem_inertiaGroup not_dvd_pow_sub_one hg)

/-- Let `ϖ^♭` of the chart `c` (with coordinate `z = [ϖ^♭]` and exponent `e`) untilt to an `e`-th
root of `p`, and let `a ∈ 𝔽_{p^f}` be an `e`-th root of unity. Then an element of inertia multiplies
`z` by the constant `[a]`. -/
lemma exists_inertia_smul_z_eq_teichmuller_mul (c : Chart)
    (hc_untilt_pow : c.varpiFlat.untilt ^ c.e = p) {a : flatFq c.f} (ha : a ^ c.e = 1) :
    ∃ s ∈ inertiaGroup (Gp p) (intQpBar p),
      s • c.z.val = algebraMap (WittFq c.f) Ainf (teichmuller p a) * c.z.val := by
  have h_root : (a * c.varpiFlat : OFlat).untilt ^ c.e = p := by
    simp [← hc_untilt_pow, ← map_pow, mul_pow, ← Subring.coe_pow, ha]
  have h_teich :
      algebraMap (WittFq c.f) Ainf (teichmuller p a) = teichmuller p (a : OFlat) := by
    change _ = teichmuller p (algebraMap (flatFq c.f) OFlat a)
    simp [RingHom.algebraMap_toAlgebra]
  simpa [h_teich, map_mul, c.z_eq_teichmuller] using
    exists_inertia_smul_z_eq_teichmuller c hc_untilt_pow h_root

/-- If `g` fixes the constants `W(𝔽_{p^f})` of the chart `c` and multiplies its coordinate `z` by a
constant `ξ`, then `g ^ n` multiplies `z` by `ξ ^ n`. -/
lemma pow_smul_z_eq_pow_mul {c : Chart} {g : Gp p} {ξ : WittFq c.f}
    (hg : FixesLambda c.f g) (hz : g • c.z.val = algebraMap (WittFq c.f) Ainf ξ * c.z.val)
    (n : ℕ) : g ^ n • c.z.val = algebraMap (WittFq c.f) Ainf (ξ ^ n) * c.z.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_smul, ih, smul_mul', hg, hz, pow_succ, map_mul, mul_assoc]

/-- An `e`-th root `ϖ` of `p` in `ℚ̄_p` belongs to the ring of integers of `ℂ_p`.
The exponent is nonzero because `p` has norm less than one. -/
lemma exists_coe_eq_of_pow_eq_p {e : ℕ} {ϖ : PadicAlgCl p}
    (hϖ : ϖ ^ e = p) : ∃ ϖ' : OC, ϖ'.val = ϖ ∧ ϖ' ^ e = p := by
  have he : e ≠ 0 := by
    rintro rfl
    have hp_one : (p : PadicAlgCl p) = 1 := by simpa using hϖ.symm
    simpa [hp_one] using PadicAlgCl.norm_p_lt_one p
  have h_norm : ‖ϖ‖ ≤ 1 := by
    simpa [← pow_le_one_iff_of_nonneg (norm_nonneg ϖ) he, ← norm_pow, hϖ] using
      (PadicAlgCl.norm_p_lt_one p).le
  exact ⟨⟨ϖ, by simpa using h_norm⟩, rfl, Subtype.ext (by simp [coe_eq, ← map_pow, hϖ])⟩

/-- Given a chart `c` whose `ϖ^♭` untilts to an `e`-th root of `p`, and an open subgroup `U ≤ G_p`
of index prime to `p` cutting out `c.FixesThetaZ`, pulling `U` back along a surjection `Γ → G_p`
produces a `KummerChart Γ`. -/
@[instance_reducible]
private noncomputable def kummerChartOfFixer [Γ : GroupOverGp p]
    (hsurj : Surjective Γ.overGp.toGp) (c : Chart)
    (hc_untilt_pow : c.varpiFlat.untilt ^ c.e = p) (U : OpenSubgroup (Gp p))
    (hU : ∀ g : Gp p, g ∈ U ↔ c.FixesThetaZ g) (hindex : U.index.Coprime p) :
    KummerChart Γ where
  chart := c
  subgroup := .comap toGp U
  index_coprime := by rwa [U.index_comap_of_surjective hsurj]
  fixes g := (hU _).1 g.property
  isChartOf := hsurj.forall.2 fun g hg ↦ ⟨⟨g, (hU _).2 hg⟩, rfl⟩
  nearOne_le := by
    rw [Filter.map_top, Filter.le_principal_iff, Subgroup.coe_subtype, Subtype.range_coe]
    exact Filter.preimage_mem_comap U.mem_nhds_one
  exists_smul_z l := by
    obtain ⟨t, ht_in, ht⟩ := hsurj.exists.1 (exists_inertia_smul_z_eq_teichmuller c
      hc_untilt_pow (x := epsTilt ^ l * c.varpiFlat) (by simp [hc_untilt_pow]))
    have ht' : toGp t • c.z.val = teichmuller p epsTilt ^ l * c.z :=
      ht.trans (by simp [c.z_eq_teichmuller])
    exact ⟨⟨t, (hU _).2 ⟨fixesLambda_of_mem_inertiaGroup c.f ht_in,
      by simp [← theta_smul, ht']⟩⟩, ht'⟩

/-- Let the structure map `Γ → G_p = Gal(ℚ̄_p/ℚ_p)` be surjective and `f` a positive integer prime
to `p`. Let `e` divide `p ^ f - 1`, so that `𝔽_{p^f}` contains a primitive `e`-th root of unity.
Then there is a tame chart for `Γ` of exponent (ramification index) `e`. -/
lemma exists_tameChart {e : ℕ} [Γ : GroupOverGp p]
    (hsurj : Surjective Γ.overGp.toGp) (f : ℕ+) (hf : ¬p ∣ f) (he : e ∣ p ^ f.val - 1) :
    ∃ d : TameChart Γ, d.e = e := by
  -- Take the chart at a root `ϖ` of `X ^ e - p` and let `U` be the fixer of `ϖ` and the constants.
  -- Inertia permutes the towers of roots of `p`, giving the Kummer elements and tame generator `s`.
  have : NeZero e := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne (p ^ f.val - 1)) he⟩
  obtain ⟨ϖ, hϖ⟩ := IsSepClosed.exists_pow_nat_eq (p : PadicAlgCl p) e
  obtain ⟨a, ha⟩ := (HasEnoughRootsOfUnity.of_dvd (flatFq f) he).prim
  obtain ⟨U, hU, U_normal, index_coprime⟩ := exists_normal_fixer_index_coprime hf he hϖ
  obtain ⟨ϖ', h_coe, hϖ'⟩ := exists_coe_eq_of_pow_eq_p hϖ
  obtain ⟨c, rfl, rfl, h_untilt⟩ := exists_chart_untilt_varpiFlat_eq f hϖ'
  have hc_untilt_pow : c.varpiFlat.untilt ^ c.e = p := h_untilt ▸ hϖ'
  have mem_U {g : Gp p} : g ∈ U ↔ c.FixesThetaZ g :=
    (hU g).trans (and_congr_right' (by simp [c.z_eq_teichmuller, h_untilt, h_coe, Subtype.ext_iff]))
  -- The tame generator `s` multiplies `z` by the root of unity `[a]` of order `e`.
  obtain ⟨s, hs_inertia, hz⟩ := hsurj.exists.1
    (exists_inertia_smul_z_eq_teichmuller_mul c hc_untilt_pow ha.pow_eq_one)
  refine ⟨{
    toKummerChart := kummerChartOfFixer hsurj c hc_untilt_pow U (fun _ ↦ mem_U) index_coprime
    tameMultiplier := teichmuller p a
    tameGen := s
    isPrimitiveRoot_tameMultiplier := ha
    tameGen_pow_smul_z n := by
      rw [map_pow]
      exact pow_smul_z_eq_pow_mul (fixesLambda_of_mem_inertiaGroup c.f hs_inertia) hz n
    isWeilPair_tameGen := isWeilPair_zero_iff.2 hs_inertia
    fixesLambda_tameGen_pow n := by
      rw [map_pow]
      exact fixesLambda_of_mem_inertiaGroup c.f (pow_mem hs_inertia n)
    ϖ := ϖ
    apply_varpi g := ((hU (toGp g.val)).1 g.property).2
    varpi_pow_eq := hϖ
    tame h := not_dvd_pow_sub_one (h.trans he)
    normal := U_normal.comap _ }, rfl⟩

end TameChartExists

end New.Lift
