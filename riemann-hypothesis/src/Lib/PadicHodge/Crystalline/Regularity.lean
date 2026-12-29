module

public import Aesop.BuiltinRules
import TauCeti.Algebra.Polynomial.SeparableKer
import TauCeti.LinearAlgebra.Basis.FixedBySemilinear
import TauCeti.LinearAlgebra.BilinearMap.Adjoint
import TauCeti.LinearAlgebra.BilinearMap.BaseChange
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.Submodule.FixedBySemilinear
import TauCeti.LinearAlgebra.TensorProduct.Retraction
public import Lib.PadicHodge.Crystalline.Basic
import Lib.ClassField.GaloisCohomology.KummerCyclicClasses
import Lib.ClassField.Places.TameInertia
import Lib.PadicHodge.Crystalline.FixedRatios
import Lib.PadicHodge.Kisin.KummerChartExistence

/-!
# Regularity of B_max, closure of admissibility, and crystalline descent from inertia

This file proves the regularity of the period ring `B = New.Period.Bmax` and shows that
representations admissible along a filter have bases of fixed elements. It proves closure
properties of crystalline and potentially crystalline representations under subobjects, quotients
of tensor products and twisted duals. It also shows that a potentially crystalline representation
is crystalline when the linear Frobenius operators are trivial on inertia.

## Main definitions and results

* `New.Period.fontaine_regularity`, `New.Period.IsAdmissible.exists_basis`: regularity of `B`; bases
  of fixed elements.
* `New.Period.IsAdmissible.of_jointly_injective`, `New.Period.IsKilledBy.of_jointly_injective`:
  subobjects of finite sums.
* `New.Period.linearFrob_apply`, `New.Period.linearFrob_mul`,
  `New.Period.linearFrob_twist_cyclotomicGp`,
  `New.Period.IsPotentiallyCrystalline.eventually_linearFrob_eq_one`: the operators are
  multiplicative and change by a power of `p` under Tate twists. They are trivial on inertia near
  `1` if `T` is finite free.
* `New.Period.IsAdmissible.of_bilinear`, `New.Period.linearFrob_baseChangePairing`: quotients of
  tensor products.
* `New.Period.IsAdmissible.of_pairing`: twisted duals.
* `New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: descent from inertia.

Notions from other files:
* `New.Period.BPlus`, `New.Period.Bmax`: B⁺ = A_max[1/p] and B = B⁺[1/μ], μ = [ε] − 1.
* `New.Period.nearOne`: The filter 'near 1' on Γ: the pull-back along j: Γ → G_p of the filter of
  neighbourhoods of the identity.
* `New.Period.IsWeilPair`: (s, m) is a Weil pair if s acts on the residue field of the integers of
  Q̄_p as x ↦ x^(1/p^m); m = 0 means that s is in inertia.

## Relation to the literature

Known result: Potentially crystalline representations, Hodge–Tate weights and Weil–Deligne
Frobenius. Here the representations are abstract modules over any p-adic coefficient ring, with
Colmez's B_max as period ring and "crystalline" defined by the invariants spanning. Polynomials
killing one linear Frobenius replace the Weil–Deligne representation. Source: J.-M. Fontaine,
Représentations p-adiques semi-stables (Exp. III §1, §5) and Représentations l-adiques
potentiellement semi-stables (Exp. VIII 2.3), Astérisque 223 (1994); O. Brinon, B. Conrad, CMI
Summer School notes on p-adic Hodge theory (2009), 2.3.1, 5.2.1, 6.3, 9.1–9.3.

See also `Lib.PadicHodge.PeriodRings.DeRhamPeriods` and `Lib.PadicHodge.Kisin.PeriodMatrixFrame`.
-/

@[expose] public section

/-!
## Closure properties of admissible representations

Closure properties of admissible representations for the period ring `B = New.Period.Bmax`. The
group `Γ` comes with a map `toGp` to `G_p` with open image (`New.Period.OverGp`).
`New.Period.fixedPeriods ρ B F` is the set of elements of `B ⊗ T` fixed by `g` along the filter `F`.
`New.Period.IsAdmissible` says that these elements span: this is crystalline for `F = ⊤` and
potentially crystalline (`New.Period.IsPotentiallyCrystalline`) for `F = nearOne Γ`. For a Weil pair
`(s, m)` (`New.Period.IsWeilPair`), `New.Period.linearFrob` is the operator `β` that extends
`φ ^ m s` linearly. `New.Period.IsKilledBy` says that `T` is potentially crystalline and `P(β) = 0`.
-/

namespace New.Period

open TensorProduct Filter Submodule Finsupp Module LinearMap Function Polynomial Lift Free
  Bmax Multiplicative

attribute [local instance low] Fintype.ofFinite

variable {p : ℕ} [ThePrime p]
  {Γ R' : Type*} [Group Γ] [CommRing R'] [Algebra ℤ_[p] R'] [𝒥 : OverGp Γ p]
  {F : Filter Γ} (hF : nearOne Γ ≤ F) {s t : Γ} {m k : ℕ} {R T T' : Type _}
  {T'' : Type} [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R] [Module ℤ_[p] T]
  [IsScalarTower ℤ_[p] R T] [AddCommGroup T'] [Module R' T'] [Module ℤ_[p] T']
  [IsScalarTower ℤ_[p] R' T']
  {ρ σ : Representation R Γ T} {ρ' : Representation R' Γ T'} {ι κ : Type*}
  (h : IsPotentiallyCrystalline ρ) (hs : IsWeilPair (𝒥.toGp s) m) [Finite κ]
  {S : κ → Type _} [∀ i, AddCommGroup (S i)] [∀ i, Module R (S i)] [∀ i, Module ℤ_[p] (S i)]
  [∀ i, IsScalarTower ℤ_[p] R (S i)]
  {τ : ∀ i : κ, Representation R Γ (S i)} {P : R[X]} (hA : ∀ i : κ, IsAdmissible (τ i) F)
  (f : ∀ i : κ, T' →ₗ[ℤ_[p]] S i)
  (hf : ∀ i : κ, ∀ᶠ g : Γ in F, ∀ x : T', f i (ρ' g x) = τ i g (f i x))
  (hi : ∀ x : T', (∀ i : κ, f i x = 0) → x = 0)

/-- Let `x i` (`i : ι`) be elements of `Bmax ⊗ T` fixed along the filter `F` for the representation
`ρ` of `Γ` on `T`, and let `a : ι →₀ Bmax`. Then along `F` the group acts on `∑ a i • x i` through
the coefficients: `g` sends it to `∑ (toGp g • a i) • x i`. -/
lemma eventually_tensorAction_eq {x : ι → Bmax ⊗[ℤ_[p]] T}
    (hx : ∀ i : ι, x i ∈ fixedPeriods ρ Bmax F) (a : ι →₀ Bmax) :
    ∀ᶠ g : Γ in F,
      tensorAction Bmax (toGp g) (ρ g) (linearCombination Bmax x a) =
        linearCombination Bmax x (toGp g • a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' ha ha' => filter_upwards [ha, ha'] with g _ _ using by simp_all
  | single i b => filter_upwards [hx i] with g hg using by simp_all [tensorAction_smul]

@[simp]
lemma coeffEnd_tmul (a : R) (b : Bmax) (x : T) : coeffEnd R T a (b ⊗ₜ x) = b ⊗ₜ (a • x) := rfl

/-- Let K be algebraically closed of characteristic 0 and φ: K[X] → A a ring homomorphism with
φ(X)^n = 1 for some n > 0. If φ(Q) = 0, then φ(P) = 0 for every P vanishing at all roots of
Q. -/
lemma map_eq_zero_of_roots {K A : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Ring A]
    (φ : K[X] →+* A) {P Q : K[X]} (h_unity : ∃ n > (0 : ℕ), φ X ^ n = 1) (hQ : φ Q = 0)
    (h_roots : ∀ x : K, Q.IsRoot x → P.IsRoot x) :
    φ P = 0 := by
  obtain ⟨_, hn, hX⟩ := h_unity
  exact φ.map_eq_zero_of_isRoot_of_map_X_pow_eq_one (Nat.cast_ne_zero.mpr hn.ne')
    (IsAlgClosed.splits _) hX hQ h_roots

/-- If `(toGp s, 0)` is a Weil pair, that is, `toGp s` lies in inertia, then so is
`(toGp s⁻¹, 0)`. -/
lemma IsWeilPair.inv : IsWeilPair (toGp s) 0 → IsWeilPair (toGp s⁻¹) 0 := by
  simp [isWeilPair_zero_iff]

/-- Let `f i : T' → S i` (`i : κ`, `κ` finite) be `ℤ_[p]`-linear maps that are jointly injective:
only `0` is sent to `0` by all of them. Then the family of base changes `Bmax ⊗ T' → Bmax ⊗ S i`
has a `Bmax`-linear left inverse. -/
lemma exists_leftInverse_baseChange
    (h_inj : ∀ x : T', (∀ i : κ, f i x = 0) → x = 0) :
    ∃ Ψ : ((i : κ) → Bmax ⊗[ℤ_[p]] S i) →ₗ[Bmax] Bmax ⊗[ℤ_[p]] T',
      LeftInverse Ψ fun (x : Bmax ⊗[ℤ_[p]] T') (i : κ) ↦ (f i).baseChange Bmax x := by
  exact TauCeti.exists_leftInverse_pi_baseChange_of_flat ℚ_[p] f <|
    (injective_iff_map_eq_zero _).mpr fun x hx ↦ h_inj x (congrFun hx)

section

/-! ### Regularity, bases of fixed elements, subobjects

In this section `hF : nearOne Γ ≤ F`: every property that holds along `F` holds for all `g` with
`toGp g` near `1`. -/

/-- If the fraction `a / b` in `Bmax` is fixed along `F`, its denominator divides its numerator. -/
private lemma dvd_of_fixed_ratio (hF : nearOne Γ ≤ F) ⦃a b : Bmax⦄ (hb : b ≠ 0)
    (h : ∀ᶠ g : Γ in F, (toGp g • a) * b = a * (toGp g • b)) : b ∣ a := by
  -- Multiplying by a power of `p` gives `b` times a Witt vector, and `p` is a unit in `Bmax`.
  obtain ⟨f, n, c, hc⟩ := exists_witt_ratio hb <| nhds_one_le_map_nearOne Γ <|
    hF (h.mono fun _ hg ↦ (mul_comm _ _).trans (hg.trans (mul_comm _ _)))
  exact ((BPlus.isUnit_p.pow n).map (algebraMap BPlus Bmax)).dvd_mul_left.mp (by simp [hc])

/-- Part of Fontaine's regularity of `B = Bmax` (fixed fractions lie in `B`). Let
`nearOne Γ ≤ F`, let `w : ι →₀ Bmax` and `b ≠ 0` in `Bmax`. If the fraction `w / b` is fixed
along `F`, in the sense that `b • g w = (g b) • w` for `F`-almost all `g` (acting through
`toGp`), then `w = b • a` for some `a` fixed by `F`-almost all `g`. -/
lemma fontaine_regularity (hF : nearOne Γ ≤ F) {b : Bmax} (w : ι →₀ Bmax) (hb : b ≠ 0)
    (h_ratio : ∀ᶠ g : Γ in F, b • toGp g • w = (toGp g • b) • w) :
    ∃ a : ι →₀ Bmax, w = b • a ∧ ∀ᶠ g : Γ in F, toGp g • a = a := by
  obtain ⟨a, rfl, -⟩ := TauCeti.exists_smul_eq_of_eventually_mapRange_eq
    (ρ := fun g ↦ MulSemiringAction.toRingHom (Gp p) Bmax (toGp g))
    (dvd_of_fixed_ratio hF) w hb h_ratio
  refine ⟨a, rfl, h_ratio.mono fun g hg ↦ Finsupp.ext fun i ↦ ?_⟩
  -- Cancel `b` and `toGp g • b` in `hg`, coordinate by coordinate.
  have hgb : toGp g • b ≠ 0 := (smul_ne_zero_iff_ne _).mpr hb
  have hg_i : b * (toGp g • b * toGp g • a i) = b * (toGp g • b * a i) := by
    simpa [mul_left_comm b] using DFunLike.congr_fun hg i
  simpa [hb, hgb] using hg_i

include hF in
/-- Let `hF : nearOne Γ ≤ F`. Let `W` be a submodule of the free `Bmax`-module `ι →₀ Bmax` that is
saturated (`b • w ∈ W` with `b ≠ 0` implies `w ∈ W`) and stable along `F` (`toGp g • v ∈ W`
for `F`-almost all `g`, for each `v ∈ W`). If every element of `W` fixed along `F` lies in
`W'`, then `W ≤ W'`. -/
lemma le_of_fixed_mem_of_saturated {W W' : Submodule Bmax (ι →₀ Bmax)}
    (h_sat : ∀ b ≠ (0 : Bmax), ∀ w : ι →₀ Bmax, b • w ∈ W → w ∈ W)
    (h_stable : ∀ v ∈ W, ∀ᶠ g : Γ in F, toGp g • v ∈ W)
    (h_fixed : ∀ w ∈ W, (∀ᶠ g : Γ in F, toGp g • w = w) → w ∈ W') :
    W ≤ W' := by
  exact TauCeti.le_of_fixed_mem_of_saturated
    (ρ := fun g ↦ MulSemiringAction.toRingHom (Gp p) Bmax (toGp g))
    (dvd_of_fixed_ratio hF) (fun _ hb _ ↦ h_sat _ hb _) h_stable h_fixed

/-- The diagonal action `New.Period.tensorAction` on `Bmax ⊗[ℤ_[p]] T` as a `Bmax`-semilinear
map over `MulSemiringAction.toRingHom (Gp p) Bmax (toGp g)`. -/
noncomputable def tensorActionSemilinear (ρ : Representation R Γ T) (g : Γ) :
    (Bmax ⊗[ℤ_[p]] T) →ₛₗ[MulSemiringAction.toRingHom (Gp p) Bmax (toGp g)]
      (Bmax ⊗[ℤ_[p]] T) where
  toFun := tensorAction Bmax (toGp g) (ρ g)
  map_add' := map_add _
  map_smul' b x := tensorAction_smul _ _ b x

/-- Let `nearOne Γ ≤ F` (`nearOne Γ`: the filter of `g` with `toGp g` near `1`). If `ρ` is
admissible along `F`, that is, the elements of `Bmax ⊗ T` fixed by `F`-almost all `g` span it over
`Bmax`, then `Bmax ⊗ T` has a `Bmax`-basis of such fixed elements.

A form, over `Bmax` and for invariants along `F`, of the statement in Fontaine's admissibility
formalism that the period module of an admissible representation has a basis of invariant
elements.

This is a special case of [Brinon and Conrad, *CMI Summer School notes on p-adic Hodge theory
(preliminary version)* (Theorem 5.2.1(1), p. 68)][brinon-conrad2009]; [Fontaine, *Représentations
p-adiques semi-stables* (Exposé III, Proposition 1.4.2, p. 123)][fontaine1994-semistables]. -/
lemma IsAdmissible.exists_basis (hF : nearOne Γ ≤ F) (h : IsAdmissible ρ F) :
    ∃ s : Set (fixedPeriods ρ Bmax F), ∃ v : Basis s Bmax (Bmax ⊗[ℤ_[p]] T), ∀ i : s,
      v i ∈ fixedPeriods ρ Bmax F := by
  obtain ⟨s, b, hb⟩ := TauCeti.exists_basis_forall_eventually_apply_eq
    (σ := tensorActionSemilinear ρ) (dvd_of_fixed_ratio hF) h
  let f : s → fixedPeriods ρ Bmax F := fun i ↦ ⟨b i, hb i⟩
  have hf : Function.Injective f := fun i j hij ↦ b.injective (congrArg Subtype.val hij)
  exact ⟨Set.range f, b.reindex (Equiv.ofInjective f hf),
    fun i ↦ by rw [Basis.reindex_apply]; exact hb ((Equiv.ofInjective f hf).symm i)⟩

/-- Let `F` be a filter on `Γ` with `nearOne Γ ≤ F`, where `nearOne Γ` is the pull-back along `toGp`
of the neighbourhoods of `1` in Gal(Q̄_p/Q_p). Let finitely many representations `τ i` on `S i` be
admissible along `F` (`hA`): the elements of `Bmax ⊗ S i` fixed by `toGp g ⊗ τ i g` for `F`-almost
all `g` span `Bmax ⊗ S i` over `Bmax`. Let `Bmax`-linear maps `Φ i : Bmax ⊗ T' → Bmax ⊗ S i`
commute, for `F`-almost all `g`, with the diagonal actions `b ⊗ x ↦ (toGp g • b) ⊗ ρ' g x` and
`b ⊗ y ↦ (toGp g • b) ⊗ τ i g y`; if `LinearMap.pi Φ` also has a `Bmax`-linear left inverse `Ψ`,
then `ρ'` is admissible along `F` in the same sense. -/
lemma IsAdmissible.of_retraction (hF : nearOne Γ ≤ F) (hA : ∀ i : κ, IsAdmissible (τ i) F)
    (Φ : ∀ i : κ, Bmax ⊗[ℤ_[p]] T' →ₗ[Bmax] Bmax ⊗ S i)
    (hΦ : ∀ i : κ, ∀ᶠ g : Γ in F, ∀ x : Bmax ⊗[ℤ_[p]] T',
      Φ i (tensorAction Bmax (toGp g) (ρ' g) x) = tensorAction Bmax (toGp g) (τ i g) (Φ i x))
    (Ψ : (∀ i : κ, Bmax ⊗ S i) →ₗ[Bmax] Bmax ⊗[ℤ_[p]] T') (hΨ : LeftInverse Ψ (LinearMap.pi Φ)) :
    IsAdmissible ρ' F := by
  exact TauCeti.span_fixed_eq_top_of_retraction (σ := tensorActionSemilinear ρ')
    (τ := fun i ↦ tensorActionSemilinear (τ i)) (dvd_of_fixed_ratio hF) hA Φ
    (fun i x ↦ (hΦ i).mono fun _ hg ↦ hg x) Ψ hΨ

include hF hA hf hi in
/-- Let `Γ` come with a homomorphism `j : Γ → Gp p` of open image (`OverGp`), and let every set in
the filter `F` contain the preimage under `j` of a neighbourhood of `1` (`hF : nearOne Γ ≤ F`). A
representation `ρ` on `T` is admissible along `F` when the elements of `Bmax ⊗ T` fixed by
`j(g) ⊗ ρ(g)` for `F`-almost all `g` span `Bmax ⊗ T` over `Bmax`. If each `τ i` is admissible along
`F` (`hA`) and finitely many `ℤ_[p]`-linear maps `f i : T' → S i` are jointly injective (`hi`) and
equivariant for `F`-almost all `g` (`hf`), then `ρ'` is admissible along `F`.

A form of Fontaine's stability of admissible representations under finite direct sums and
subrepresentations.

This is a special case of [Brinon and Conrad, *CMI Summer School notes on p-adic Hodge theory
(preliminary version)* (Theorem 5.2.1(2), p. 68)][brinon-conrad2009]. -/
lemma IsAdmissible.of_jointly_injective : IsAdmissible ρ' F := by
  obtain ⟨Ψ, hΨ⟩ := exists_leftInverse_baseChange f hi
  refine .of_retraction hF hA (fun i ↦ (f i).baseChange Bmax) (fun i ↦ ?_) Ψ hΨ
  filter_upwards [hf i] with g hg x using (tensorAction_periodTensorMap hg _ x).symm

end

/-- The action of `g` in `G_p` on `Bmax ⊗ T` is the action of the pair `(1, g)` of `FrobGal`. -/
private lemma tensorAction_gp_eq_tensorAction_frobGal (g : Gp p) (f : End R T)
    (x : Bmax ⊗[ℤ_[p]] T) :
    tensorAction Bmax g f x = tensorAction Bmax ((1, g) : FrobGal) f x := rfl

section

/-! ### The operators attached to Weil pairs

Here `hs : IsWeilPair (toGp s) m` says that `(toGp s, m)` is a Weil pair: `toGp s` acts on the
residue field of the integers of `Q̄_p` as `x ↦ x ^ (1 / p ^ m)`. -/

/-- Let `(toGp s, m)` be a Weil pair. If `b` in `Bmax` is fixed by `toGp g` for all `g` near `1`,
then `φ ^ m` composed with `toGp s`, the action of the pair `(ofAdd m, toGp s)` of `FrobGal`,
fixes `b`. -/
lemma IsWeilPair.smul_eq_of_fixed_nearOne (hs : IsWeilPair (toGp s) m) {b : Bmax}
    (h_fixed : ∀ᶠ g : Γ in nearOne Γ, toGp g • b = b) :
    (ofAdd m, toGp s) • b = b := by
  -- By `exists_witt_ratio` with denominator `1`, `p ^ n * b` is a Witt vector `w` over a finite
  -- field.
  have h_near : ∀ᶠ g : Gp p in map toGp (nearOne Γ), (1 : Bmax) * g • b = g • (1 : Bmax) * b := by
    simpa using h_fixed
  obtain ⟨f, n, w, hw⟩ := exists_witt_ratio one_ne_zero (nhds_one_le_map_nearOne Γ h_near)
  -- `(ofAdd m, toGp s)` maps `w` to such a vector `w'` with the same reduction (for a Weil pair,
  -- `φ ^ m ∘ toGp s` acts trivially on reductions), and these vectors are determined by their
  -- reductions.
  obtain ⟨w', hw'⟩ := w.exists_smul_algebraMap_eq (ofAdd m, toGp s)
  have h_red : toWittResidue (algebraMap _ _ w') = toWittResidue (algebraMap _ _ w) := by
    rw [← hw', toWittResidue_smul_of_isFrob hs]
  obtain rfl : w' = w := wittFq_map_residue_injective h_red
  have h_fix : (ofAdd m, toGp s) • (p ^ n * b) = p ^ n * b := by
    rw [hw, mul_one, smul_algebraMap_eq_algebraMap_smul, hw']
  -- Cancel `p ^ n`, which is fixed and not zero.
  simpa [(NeZero.of_faithfulSMul ℚ_[p] Bmax p).out] using h_fix

include h hs in
/-- Let `ρ` be potentially crystalline (`h`) and let `(toGp s, m)` be a Weil pair (`hs`), meaning
`toGp s` acts on the residue field of the valuation ring of Q̄_p as `x ↦ x ^ (1 / p ^ m)`. On
`Dpcris ρ`, the set of elements of `Bmax ⊗ T` fixed by `toGp g ⊗ ρ g` for all `g` near `1`, the map
`linearFrob ρ s m` acts as `φ ^ m s ⊗ ρ s`. Here the pair `(ofAdd m, toGp s)` of `FrobGal` acts on
`Bmax` as `φ ^ m ∘ toGp s`, `φ` being Frobenius, and `ρ s` acts on `T`. -/
@[local simp] lemma linearFrob_apply {d : Bmax ⊗[ℤ_[p]] T} (hd : d ∈ Dpcris ρ) :
    linearFrob ρ s m d = tensorAction Bmax ((ofAdd m, toGp s) : FrobGal) (ρ s) d := by
  -- Potential crystallinity supplies a basis of fixed periods. Prescribe the linear extension
  -- on that basis, then prove agreement on every fixed period to justify the choice.
  obtain ⟨I, v, hv⟩ := h.exists_basis le_rfl
  let β : End Bmax (Bmax ⊗[ℤ_[p]] T) :=
    v.constr ℕ fun i ↦ tensorAction Bmax (ofAdd m, toGp s) (ρ s) (v i)
  refine linearFrob_eq_tensorAction_of_exists ρ s m ⟨β, fun y hy ↦ ?_⟩ d hd
  -- Coordinates of a fixed period in the fixed basis are themselves fixed near `1`.
  -- The Weil-pair condition makes the combined Frobenius and Galois action fix these
  -- scalars, which is why the otherwise semilinear action agrees with the linear extension.
  have h_coef (i : I) : (ofAdd m, toGp s) • v.repr y i = v.repr y i :=
    hs.smul_eq_of_fixed_nearOne ((v.eventually_forall_apply_repr_eq (F := nearOne Γ)
      (σ := tensorActionSemilinear ρ) hv hy).mono fun _ h ↦ h i)
  calc β y = tensorAction Bmax (ofAdd m, toGp s) (ρ s) (linearCombination Bmax v (v.repr y)) := by
        simp [β, linearCombination, Finsupp.sum, h_coef, v.constr_apply, tensorAction_smul]
    _ = tensorAction Bmax (ofAdd m, toGp s) (ρ s) y := by rw [v.linearCombination_repr]

/-- Let `ρ` be potentially crystalline and `toGp s` in inertia (`(toGp s, 0)` a Weil pair). On
`Dpcris ρ`, the elements fixed by all `g` near `1`, the map `linearFrob ρ s 0` is the action of
`s`. -/
lemma linearFrob_zero_apply (h : IsPotentiallyCrystalline ρ) (hs : IsWeilPair (toGp s) 0)
    {d : Bmax ⊗[ℤ_[p]] T} (hd : d ∈ Dpcris ρ) :
    linearFrob ρ s 0 d = tensorAction Bmax (toGp s) (ρ s) d :=
  (linearFrob_apply h hs hd).trans (tensorAction_gp_eq_tensorAction_frobGal ..).symm

/-- The period submodule `Dpcris ρ` is stable under the Galois action composed with any
nonnegative power of Frobenius. Conjugation by the Galois element preserves the near-identity filter
used to define the fixed periods. -/
lemma tensorAction_mem_Dpcris (n : ℕ) (t : Γ) {d : Bmax ⊗[ℤ_[p]] T}
    (hd : d ∈ Dpcris ρ) : tensorAction Bmax (ofAdd n, toGp t) (ρ t) d ∈ Dpcris ρ := by
  have h_conj : Tendsto (fun g ↦ t⁻¹ * g * t) (nearOne Γ) (nearOne Γ) := by
    simpa [nearOne, tendsto_comap_iff, comp_def] using
      ((tendsto_comap (f := toGp) (x := nhds 1)).const_mul (toGp t)⁻¹).mul_const (toGp t)
  filter_upwards [h_conj.eventually hd] with g hg
  calc tensorAction Bmax (toGp g) (ρ g) (tensorAction Bmax (ofAdd n, toGp t) (ρ t) d)
      = tensorAction Bmax (ofAdd n, toGp t) (ρ t)
          (tensorAction Bmax (toGp (t⁻¹ * g * t)) (ρ (t⁻¹ * g * t)) d) := by
        rw [tensorAction_gp_eq_tensorAction_frobGal, tensorAction_gp_eq_tensorAction_frobGal,
          tensorAction_tensorAction, tensorAction_tensorAction]
        simp [← map_mul, mul_assoc]
    _ = tensorAction Bmax (ofAdd n, toGp t) (ρ t) d := congrArg _ hg

section LinearFrobProps

include h hs

/-- Multiplicativity of the linear Frobenius: for `ρ` potentially crystalline (`h`) and Weil pairs
`(toGp s, m)` (`hs`) and `(toGp t, k)` (`ht`), one has `β_{st, m+k} = β_{s,m} β_{t,k}`, where
`β_{s,m}` is `linearFrob ρ s m`. -/
lemma linearFrob_mul (ht : IsWeilPair (toGp t) k) :
    linearFrob ρ (s * t) (m + k) = linearFrob ρ s m * linearFrob ρ t k := by
  -- Both sides are linear, and the fixed periods span, so compare their actions there.
  refine ext_on h fun d hd ↦ ?_
  rw [mul_apply_eq_comp, linearFrob_apply h (hs.mul ht) hd, linearFrob_apply h ht hd,
    linearFrob_apply h hs (tensorAction_mem_Dpcris k t hd), tensorAction_tensorAction]
  simp

/-- For `ρ` potentially crystalline (`h`) and `(toGp s, m)` a Weil pair (`hs`),
`β_{s^n, n m} = β_{s,m}^n` for every natural number `n`, where `β_{s,m}` is `linearFrob ρ s m`. -/
lemma linearFrob_pow (n : ℕ) : linearFrob ρ (s ^ n) (n * m) = linearFrob ρ s m ^ n := by
  induction n with
  | zero =>
    -- An element of `Dpcris ρ` is fixed by all `g` near `1`, in particular by `1`.
    refine ext_on h fun d hd ↦ ?_
    have h_weil : IsWeilPair (toGp (1 : Γ)) 0 := by simp [isWeilPair_zero_iff]
    rw [pow_zero, zero_mul, pow_zero, one_apply_eq_self, linearFrob_zero_apply h h_weil hd]
    exact mem_of_mem_nhds (mem_comap'.mp hd) toGp.map_one
  | succ n ih => rw [pow_succ s n, add_one_mul, linearFrob_mul h (hs.pow n) hs, ih, pow_succ]

/-- Let `ρ`, `ρ'` be potentially crystalline (`h`, `h'`) and let `(toGp s, m)` be a Weil pair
(`hs`), meaning `toGp s` acts on the residue field of Q̄_p's valuation ring as
`x ↦ x ^ (1 / p ^ m)`. Here `linearFrob ρ s m` is the `Bmax`-linear endomorphism of `Bmax ⊗ T` that
equals `φ ^ m s ⊗ ρ s` on `Dpcris ρ` (the elements of `Bmax ⊗ T` fixed by `toGp g ⊗ ρ g` for all `g`
near `1`; potentially crystalline means that they span over `Bmax`), where `φ` is Frobenius. The
claim: if a `ℤ_[p]`-linear map `f : T → T'` satisfies `f ∘ ρ g = ρ' g ∘ f` for all `g` near `1` and
for `g = s` (`hf`), then its base change to `Bmax` intertwines `linearFrob ρ s m` and
`linearFrob ρ' s m`. -/
lemma baseChange_linearFrob (h' : IsPotentiallyCrystalline ρ') (f : T →ₗ[ℤ_[p]] T')
    (hf : ∀ᶠ g : Γ in nearOne Γ ⊔ pure s, ∀ x : T, f (ρ g x) = ρ' g (f x)) (x : Bmax ⊗[ℤ_[p]] T) :
    f.baseChange Bmax (linearFrob ρ s m x) = linearFrob ρ' s m (f.baseChange Bmax x) := by
  -- Both sides are linear in `x`, and on `Dpcris ρ`, which spans, `linearFrob` is given by
  -- `linearFrob_apply`.
  obtain ⟨hf_near, hf_s⟩ := eventually_sup.mp hf
  refine LinearMap.congr_fun (ext_on h (f := f.baseChange Bmax ∘ₗ linearFrob ρ s m)
    (g := linearFrob ρ' s m ∘ₗ f.baseChange Bmax) fun d _ ↦ ?_) x
  simp_all [fixedPeriods.periodTensorMap_mem hf_near, tensorAction_periodTensorMap hf_s,
    baseChange_eq_periodTensorMap]

/-- For `ρ` potentially crystalline (`h`) and `(toGp s, m)` a Weil pair (`hs`), the action of `a` in
`R` on `Bmax ⊗ T` (`coeffEnd`) commutes with `linearFrob ρ s m`. -/
lemma commute_coeffEnd_linearFrob (a : R) : Commute (coeffEnd R T a) (linearFrob ρ s m) :=
  ext (baseChange_linearFrob h hs h _ (by simp))

/-- Let `ρ` be potentially crystalline (`h`), `(toGp s, m)` a Weil pair (`hs`), and let `σ` be the
twist of `ρ` by the power `-d` of the cyclotomic character `χ = cyclotomicGp ∘ toGp` (`hσ`). Then
the operator `β_{s,m} = linearFrob σ s m` of `σ` equals `p ^ (m d)` times that of `ρ`. -/
lemma linearFrob_twist_cyclotomicGp (d : ℕ)
    (hσ : ∀ (g : Γ) (x : T), σ g x = ((χ g ^ (-d : ℤ) : ℤ_[p]ˣ) : ℤ_[p]) • ρ g x) :
    linearFrob σ s m = (p : Bmax) ^ (m * d) • linearFrob ρ s m := by
  -- Multiplication by the unit `u` of `exists_tate_twist_unit` carries `Dpcris ρ` into `Dpcris σ`,
  -- and `(ofAdd m, toGp s)` acting on `u • y` produces the factor `p ^ (m * d)`.
  obtain ⟨u, hu⟩ := exists_tate_twist_unit _ hσ
  refine ext_on h fun y hy ↦ ?_
  have h_mem : (u : Bmax) • y ∈ Dpcris σ := by
    filter_upwards [hy.out] with g hg
    refine (hu 0 g y).trans ?_
    simp [← tensorAction_gp_eq_tensorAction_frobGal, hg]
  have h_beta : linearFrob σ s m ((u : Bmax) • y) =
      ((u * Bmax.pUnit ^ (m * -(-d : ℤ)) : Bmaxˣ) : Bmax) •
        tensorAction Bmax (ofAdd m, toGp s) (ρ s) y :=
    (linearFrob_apply (h.tate_twist _ hσ) hs h_mem).trans (hu m s y)
  -- Cancel the unit `u` on both sides; `Bmax.pUnit` is `p`.
  change linearFrob σ s m y = (p : Bmax) ^ (m * d) • linearFrob ρ s m y
  simpa [mul_smul, zpow_mul, pow_mul, Bmax.coe_pUnit, h, hs, hy] using h_beta

end LinearFrobProps

end

include hs hf hi in
/-- Let `(toGp s, m)` be a Weil pair (`hs`), and let `F` be a filter with `nearOne Γ ⊔ pure s ≤ F`.
Let finitely many `ℤ_[p]`-linear maps `f i : T' → S i` be jointly injective (`hi`), semilinear along
`φ : R' → R` (`hφ`), and equivariant along `F` (`hf`). If the image `P` of `Q` under `φ` kills
`(s, m)` on every `S i` (`IsKilledBy`: the representation is potentially crystalline and
`P(β_{s,m}) = 0`), then `Q` kills `(s, m)` on `T'`.

A form of the exactness of Fontaine's Weil–Deligne functor, for subobjects. -/
lemma IsKilledBy.of_jointly_injective (h_le : nearOne Γ ⊔ pure s ≤ F)
    (h : ∀ i : κ, IsKilledBy (τ i) s m P) {φ : R' →+* R} {Q : R'[X]}
    (hP : Polynomial.map φ Q = P) (hφ : ∀ (i : κ) (a : R') (x : T'), f i (a • x) = φ a • f i x) :
    IsKilledBy ρ' s m Q := by
  have h_pcr : IsPotentiallyCrystalline ρ' := IsAdmissible.of_jointly_injective le_rfl
    (fun i ↦ (h i).1) f (fun i ↦ (hf i).filter_mono (le_sup_left.trans h_le)) hi
  obtain ⟨Ψ, hΨ⟩ := exists_leftInverse_baseChange f hi
  -- The jointly injective maps `1 ⊗ f i` carry the polynomial action to the one killed by
  -- `P = φ(Q)`.
  exact ⟨h_pcr, Q.eval₂_eq_zero_of_trivial_common_kernel (fun i ↦ (f i).baseChange Bmax)
    (fun x hx ↦ hΨ.injective (funext fun i ↦ (hx i).trans (map_zero _).symm))
    (fun i ↦ ext (baseChange_linearFrob h_pcr hs (h i).1 (f i) (h_le (hf i))))
    (fun i a ↦ by ext x; simp [hφ]) (fun i ↦ hP ▸ (h i).2)⟩

/-- Let `ρ` be crystalline and let `toGp s` lie in inertia, that is, `(toGp s, 0)` is a Weil pair,
so `toGp s` acts trivially on the residue field of Q̄_p's valuation ring. Then `linearFrob ρ s 0` is
the identity. This is the `Bmax`-linear endomorphism of `Bmax ⊗ T` that agrees with `toGp s ⊗ ρ s`
on `Dpcris ρ`.

This is one direction of Fontaine's criterion that a potentially crystalline representation is
crystalline exactly when inertia acts trivially on its Weil–Deligne representation.

This is a special case of [Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*
(Exposé VIII, 2.3.3 (c), p. 337)][fontaine1994-potentiellement]. -/
lemma IsCrystalline.linearFrob_eq_one (h : IsCrystalline ρ) (hs : IsWeilPair (toGp s) 0) :
    linearFrob ρ s 0 = 1 := by
  refine ext_on h fun d hd ↦ ?_
  have hd_all : ∀ g : Γ, tensorAction Bmax (toGp g) (ρ g) d = d := eventually_top.mp hd
  have hd_near : d ∈ Dpcris ρ := Eventually.of_forall (f := nearOne Γ) hd_all
  rw [linearFrob_zero_apply h.isPotentiallyCrystalline hs hd_near, hd_all, one_apply_eq_self]

variable [AddCommGroup T''] [Module R T''] [Module ℤ_[p] T''] [IsScalarTower ℤ_[p] R T''] (c : ℤ)
  {σ : Representation R Γ T''}
  (v : IsPotentiallyCrystalline σ) (B : (T'' →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] T' : Type))
  (hB_equiv : ∀ (g : Γ) (x : T'') (y : T), B (σ g x) (ρ g y) = ρ' g (B x y))

/-- Let `T` be finite and free over `R` and `ρ` potentially crystalline. Then for all `g` with
`toGp g` close enough to `1` (along `nearOne Γ`) and in inertia (`IsWeilPair (toGp g) 0`),
`β_{g,0} = linearFrob ρ g 0` is the identity of `Bmax ⊗ T`. This operator is the `Bmax`-linear
endomorphism of `Bmax ⊗ T` that agrees on `Dpcris ρ` with `toGp g ⊗ ρ g`.

This is a form of the finiteness of the inertia action on Fontaine's Weil–Deligne representation. -/
lemma IsPotentiallyCrystalline.eventually_linearFrob_eq_one [Module.Finite R T] [Free.{0} R T]
    (h : IsPotentiallyCrystalline ρ) :
    ∀ᶠ g : Γ in nearOne Γ, IsWeilPair (toGp g) 0 → linearFrob ρ g 0 = 1 := by
  -- Write the `1 ⊗ v l`, for a basis `v` of `T`, through finitely many fixed elements `d l i`,
  -- and take `g` that fixes all of them.
  let v : Basis (ChooseBasisIndex R T) R T := chooseBasis R T
  have h_span (l : ChooseBasisIndex R T) : ∃ (n : ℕ) (a : Fin n → Bmax) (d : Fin n → Dpcris ρ),
      ∑ i, a i • (d i : Bmax ⊗[ℤ_[p]] T) = 1 ⊗ₜ v l :=
    mem_span_set'.mp (h.ge (x := 1 ⊗ₜ v l) trivial)
  choose n a d hd using h_span
  filter_upwards [eventually_all.mpr fun l ↦ eventually_all.mpr fun i ↦ (d l i).prop]
    with g h_fix hg
  have beta_fixed (l : ChooseBasisIndex R T) (i : Fin (n l)) : linearFrob ρ g 0 (d l i) = d l i :=
    (linearFrob_zero_apply h hg (d l i).prop).trans (h_fix l i)
  have beta_basis (l : ChooseBasisIndex R T) : linearFrob ρ g 0 (1 ⊗ₜ v l) = 1 ⊗ₜ v l := by
    simp [← hd, beta_fixed]
  -- `linearFrob` is linear over `Bmax` and commutes with the action of `R` (`coeffEnd`), and the
  -- `1 ⊗ v l` generate `Bmax ⊗ T` over `Bmax` and `R`.
  have h_term (l : ChooseBasisIndex R T) (r : R) :
      linearFrob ρ g 0 (coeffEnd R T r (1 ⊗ₜ v l)) = coeffEnd R T r (1 ⊗ₜ v l) := by
    rw [← mul_apply_eq_comp, ← (commute_coeffEnd_linearFrob h hg r).eq, mul_apply_eq_comp,
      beta_basis]
  ext x
  have h_expand : (1 : Bmax) ⊗ₜ[ℤ_[p]] x = ∑ l, coeffEnd R T (v.repr x l) (1 ⊗ₜ v l) := by
    simp [← tmul_sum, v.sum_repr]
  change linearFrob ρ g 0 ((1 : Bmax) ⊗ₜ[ℤ_[p]] x) = (1 : Bmax) ⊗ₜ[ℤ_[p]] x
  simp only [h_expand, map_sum, h_term]

include hB_equiv

/-- Pairing with a fixed period in the second variable intertwines the actions along `F`. -/
lemma baseChangePairing_map_of_mem_fixedPeriods {y : Bmax ⊗[ℤ_[p]] T}
    (hy : y ∈ fixedPeriods ρ Bmax F) :
    ∀ᶠ g in F, ∀ x : Bmax ⊗[ℤ_[p]] T'', baseChangePairing B (tensorAction Bmax (toGp g) (σ g) x) y =
      tensorAction Bmax (toGp g) (ρ' g) (baseChangePairing B x y) := by
  filter_upwards [hy] with g hg x
  conv_lhs => rw [← hg]
  exact baseChangePairing_map B (hB_equiv g) x y (smul_mul' (toGp g))

/-- For `B` equivariant (`hB_equiv`), the base change of `B` to `Bmax` sends a pair of elements
fixed along `F` to an element fixed along `F`, for the actions `toGp g ⊗ σ g`, `toGp g ⊗ ρ g`,
`toGp g ⊗ ρ' g` on `Bmax ⊗ T''`, `Bmax ⊗ T`, `Bmax ⊗ T'`. -/
lemma baseChangePairing_mem_fixedPeriods {x : Bmax ⊗[ℤ_[p]] T''} {y : Bmax ⊗[ℤ_[p]] T} :
    x ∈ fixedPeriods σ Bmax F →
    y ∈ fixedPeriods ρ Bmax F →
    baseChangePairing B x y ∈ fixedPeriods ρ' Bmax F := by
  intro hx hy
  filter_upwards [hx, baseChangePairing_map_of_mem_fixedPeriods B hB_equiv hy] with g hxg h_map
  simpa only [hxg] using (h_map x).symm

/-- Let `B : T'' → T → T'` be a `ℤ_[p]`-bilinear map, equivariant for `σ`, `ρ`, `ρ'` (`hB_equiv`),
whose values span `T'` over `ℤ_[p]` (`h_surj`). If `σ` and `ρ` are admissible along `F` (the
elements of `Bmax ⊗ T''` and `Bmax ⊗ T` fixed along `F` span them over `Bmax`), then so is `ρ'`.

A form of the stability of admissible representations under tensor products and quotients in
Fontaine's formalism.

This is a special case of [Brinon and Conrad, *CMI Summer School notes on p-adic Hodge theory
(preliminary version)* (Theorem 5.2.1(2), (3), p. 68)][brinon-conrad2009]. -/
lemma IsAdmissible.of_bilinear (hσ : IsAdmissible σ F) (hρ : IsAdmissible ρ F)
    (h_surj : Surjective (TensorProduct.lift B)) :
    IsAdmissible ρ' F := by
  -- Products of invariants are invariant, so the span of the invariants of `ρ'` contains the
  -- product `1 ⊗ B x y` of `1 ⊗ x` and `1 ⊗ y`, which are both spanned by invariants.
  have h_fixed_pair : ∀ x ∈ fixedPeriods σ Bmax F, ∀ y ∈ fixedPeriods ρ Bmax F,
      baseChangePairing B x y ∈ span Bmax (fixedPeriods ρ' Bmax F) :=
    fun x hx y hy ↦ subset_span (baseChangePairing_mem_fixedPeriods B hB_equiv hx hy)
  have h_pure (x : T'') (y : T) : (1 : Bmax) ⊗ₜ B x y ∈ span Bmax (fixedPeriods ρ' Bmax F) := by
    simpa [baseChangePairing] using BilinMap.apply_apply_mem_of_mem_span _ _ _
      (baseChangePairing B) h_fixed_pair (1 ⊗ₜ x) (1 ⊗ₜ y) (hσ.ge trivial) (hρ.ge trivial)
  refine isAdmissible_of_one_tmul_mem_span (h_surj.forall.mpr fun z ↦ ?_)
  induction z with
  | tmul x y => simpa using h_pure x y
  | add z z' hz hz' => simpa [tmul_add] using add_mem hz hz'

include h hs v in
/-- Let toGp have open image, let (toGp s, m) be a Weil pair, and let B: T'' × T → T' be an
equivariant ℤ_p-bilinear map of potentially crystalline representations. Its base change satisfies
B(β_{s,m}x, β_{s,m}y) = β_{s,m}B(x, y), where β_{s,m} is `linearFrob σ s m`, `linearFrob ρ s m`,
`linearFrob ρ' s m` on Bmax ⊗ T'', Bmax ⊗ T, Bmax ⊗ T' respectively.

Proves the form of the compatibility of the Weil–Deligne functor with tensor products that is used
here, for bilinear maps only. -/
lemma linearFrob_baseChangePairing (hρ' : IsPotentiallyCrystalline ρ') :
    (baseChangePairing B).compl₁₂ (linearFrob σ s m) (linearFrob ρ s m) =
      (baseChangePairing B).compr₂ (linearFrob ρ' s m) := by
  -- Check on fixed elements, where each `linearFrob` is the action of `(ofAdd m, toGp s)` by
  -- `linearFrob_apply`; the product of two fixed elements is fixed, and `baseChangePairing` is
  -- equivariant by `hB_equiv`.
  refine ext_on v fun x hx ↦ ext_on h fun y hy ↦ ?_
  simp only [compl₁₂_apply, compr₂_apply, linearFrob_apply v hs hx, linearFrob_apply h hs hy,
    linearFrob_apply hρ' hs (baseChangePairing_mem_fixedPeriods B hB_equiv hx hy)]
  exact baseChangePairing_map B (hB_equiv s) x y (smul_mul' (ofAdd m, toGp s))

omit hB_equiv

include v in
/-- Let `toGp` have open image, let `b` identify `T''` equivariantly with `Hom_R(T, R(c))` where
`R(c)` has the `c`-th power of the cyclotomic character, and suppose `e : ι → T` gives pairings on
`Bmax ⊗ T''` admitting a retraction `Ψ` (`hΨ`) agreeing with `baseChangePairing` on `1 ⊗ y`
(`h_pair_one`), while `R(c)` is crystalline (`adm_char`). If `σ` is potentially crystalline (`v`)
and `s` is in inertia (`(toGp s, 0)` a Weil pair), any polynomial `Q : R[X]` that kills `s` on `T`
kills `s⁻¹` on `T''`. -/
private lemma isKilledBy_inv_of_pairing
    (b : T'' ≃ₗ[R] T →ₗ[R] R)
    (h_equiv : ∀ (g : Γ) (x : T'') (y : T), b (σ g x) (ρ g y) = (χ g ^ c).val • b x y)
    {ι : Type} (e : ι → T) {Ψ : (ι → Bmax ⊗[ℤ_[p]] R) →ₗ[Bmax] Bmax ⊗[ℤ_[p]] T''}
    (hΨ : Function.LeftInverse Ψ
      (LinearMap.pi fun l ↦ ((b.restrictScalars₁₂ ℤ_[p] ℤ_[p]).flip (e l)).baseChange Bmax))
    (h_pair_one : ∀ y : T, (baseChangePairing (b.restrictScalars₁₂ ℤ_[p] ℤ_[p])).flip (1 ⊗ₜ y) =
      ((b.restrictScalars₁₂ ℤ_[p] ℤ_[p]).flip y).baseChange Bmax)
    (adm_char : IsAdmissible (charRep R (χ ^ c)) (⊤ : Filter Γ))
    {s : Γ} {Q : R[X]} (hs : IsWeilPair (toGp s) 0) (h_killed : IsKilledBy ρ s 0 Q) :
    IsKilledBy σ s⁻¹ 0 Q := by
  obtain ⟨hρ, hQ⟩ := h_killed
  let B : T'' →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] R := b.restrictScalars₁₂ ℤ_[p] ℤ_[p]
  -- As the pairings with the `1 ⊗ e l` have the left inverse `Ψ`, they are jointly injective, so it
  -- suffices to check the pairings with the `1 ⊗ e l`.
  refine ⟨v, ext fun x ↦ hΨ.injective (funext fun l ↦ ?_)⟩
  -- On inertia `linearFrob` is `1` for `χ ^ c`, so `linearFrob σ s⁻¹ 0` is adjoint to
  -- `linearFrob ρ s 0`.
  have h_adj (u : Bmax ⊗[ℤ_[p]] T'') (w : Bmax ⊗[ℤ_[p]] T) :
      baseChangePairing B (linearFrob σ s⁻¹ 0 u) w =
        baseChangePairing B u (linearFrob ρ s 0 w) := by
    have hpair := LinearMap.congr_fun₂ (linearFrob_baseChangePairing hρ hs v B
      (ρ' := charRep R (χ ^ c)) h_equiv (adm_char.mono le_top)) (linearFrob σ s⁻¹ 0 u) w
    have h1 := linearFrob_pow v hs 0
    rw [pow_zero, zero_mul, pow_zero] at h1
    rw [compl₁₂_apply, compr₂_apply, ← mul_apply_eq_comp,
      ← linearFrob_mul v hs hs.inv, mul_inv_cancel, add_zero, h1,
      IsCrystalline.linearFrob_eq_one adm_char hs, one_apply_eq_self, one_apply_eq_self] at hpair
    exact hpair.symm
  rw [LinearMap.zero_apply, map_zero, Pi.zero_apply, LinearMap.pi_apply, ← h_pair_one, flip_apply,
    LinearMap.eval₂_adjoint_of_pairing (baseChangePairing B) (coeffEnd R T'') (coeffEnd R T)
      (linearFrob σ s⁻¹ 0) (linearFrob ρ s 0)
      (fun r ↦ B.liftBaseChange_baseChange_adjoint _ _ (fun _ _ ↦ by simp [B]))
      h_adj (commute_coeffEnd_linearFrob hρ hs) Q x (1 ⊗ₜ e l), hQ, LinearMap.zero_apply,
    map_zero]

include hF
/-- Let `toGp` have open image and `nearOne Γ ≤ F`. Let `T` be finite free over `R` and admissible
along `F`, meaning the elements of `Bmax ⊗ T` fixed by `toGp g ⊗ ρ g` for `F`-almost all `g` span
`Bmax ⊗ T` over `Bmax`. Let the pairing `b` identify `T''` equivariantly with `Hom_R(T, R(c))`,
where `R(c)` is `R` with `Γ` acting through the power `χ ^ c` of the cyclotomic character. Then
`T''` is admissible along `F`. Moreover, for `s` in inertia (`(toGp s, 0)` a Weil pair), a
polynomial that kills `s` on `T` (its value at `linearFrob ρ s 0` vanishes on `Bmax ⊗ T`) kills
`s⁻¹` on `T''`.

Proves the form of Fontaine's stability of admissible representations under twisted duals that is
used here, and, for inertia only, of the compatibility of Weil–Deligne representations with duals
and Tate twists.

This is a special case of [Brinon and Conrad, *CMI Summer School notes on p-adic Hodge theory
(preliminary version)* (Theorem 5.2.1(3), p. 68)][brinon-conrad2009]. -/
lemma IsAdmissible.of_pairing [Module.Finite R T] [Free.{0} R T]
    (h_adm : IsAdmissible ρ F) (b : T'' ≃ₗ[R] T →ₗ[R] R)
    (h_equiv : ∀ (g : Γ) (x : T'') (y : T), b (σ g x) (ρ g y) = (χ g ^ c).val • b x y) :
    IsAdmissible σ F ∧
    ∀ (s : Γ) (Q : R[X]), IsWeilPair (toGp s) 0 → IsKilledBy ρ s 0 Q → IsKilledBy σ s⁻¹ 0 Q := by
  let B : T'' →ₗ[ℤ_[p]] T →ₗ[ℤ_[p]] R := b.restrictScalars₁₂ ℤ_[p] ℤ_[p]
  let v : Basis (ChooseBasisIndex R T) R T := chooseBasis R T
  have adm_char {F : Filter Γ} : IsAdmissible (charRep R (χ ^ c)) F :=
    isAdmissible_of_cyclotomicGp_zpow c fun _ _ ↦ rfl
  -- Pairing with the basis vectors `v l` of `T` is jointly injective on `T''`, so has a retraction.
  obtain ⟨Ψ, hΨ⟩ :=
    exists_leftInverse_baseChange (fun l ↦ B.flip (v l)) fun x hx ↦ b.map_eq_zero_iff.1 (v.ext hx)
  have h_pair_one (y : T) : (baseChangePairing B).flip (1 ⊗ₜ y) = (B.flip y).baseChange Bmax := by
    ext x; simp [baseChangePairing]
  -- Write `1 ⊗ v l = ∑ k, a l k • d l k` with `d l k` invariant; pairing with the `d l k` maps
  -- equivariantly to copies of the character `χ ^ c` and also has a retraction.
  have h_span (l : ChooseBasisIndex R T) : ∃ (n : ℕ) (a : Fin n → Bmax)
      (d : Fin n → fixedPeriods ρ Bmax F), ∑ i, a i • (d i : Bmax ⊗[ℤ_[p]] T) = 1 ⊗ₜ v l :=
    mem_span_set'.1 (h_adm.ge (x := 1 ⊗ₜ v l) trivial)
  choose n a d hd using h_span
  have hσ : IsAdmissible σ F := by
    refine of_retraction hF (fun _ ↦ adm_char)
      (fun i : Σ l, Fin (n l) ↦ (baseChangePairing B).flip (d i.fst i.snd)) (fun i ↦ ?_)
      (Ψ ∘ₗ pi fun l ↦ ∑ k, a l k • proj ⟨l, k⟩) fun x ↦ ?_
    · exact baseChangePairing_map_of_mem_fixedPeriods B h_equiv (d i.fst i.snd).prop
    · rw [LinearMap.comp_apply]
      exact (congrArg Ψ (funext fun l ↦ by simp [← hd, ← h_pair_one])).trans (hΨ x)
  exact ⟨hσ, fun s Q hs h_killed ↦ isKilledBy_inv_of_pairing c (hσ.mono hF) b h_equiv v hΨ
    h_pair_one adm_char hs h_killed⟩

end New.Period

/-!
## Crystalline descent from inertia

`New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes`: if `ρ` is potentially
crystalline (`New.Period.IsPotentiallyCrystalline`) and `New.Period.linearFrob ρ s 0 = 1` for every
`s` with `toGp s` in inertia, then `ρ` is crystalline (`New.Period.IsCrystalline`).
-/

section CrystallineDescent

open Submodule Subgroup IsIntegral Module.End NonarchimedeanGroup

/-- Let `U` be an open subgroup of `Gp p` containing the inertia group. Any element `s : Gp p` that
fixes every element of `integralClosure ℚ_[p] Bmax` fixed by `U` belongs to `U`. The chart of `U`
is unramified, and its constants are integral over `ℤ_[p]` and fixed by `U`. -/
private lemma New.Period.mem_of_smul_eq_of_inertiaGroup_le {p : ℕ} [ThePrime p]
    (U : OpenSubgroup (Gp p))
    (hI : inertiaGroup (Gp p) (intQpBar p) ≤ U.toSubgroup) {s : Gp p}
    (hs : ∀ x : MulAction.fixedPoints U.toSubgroup (integralClosure ℚ_[p] Bmax),
      s • x.val = x.val) :
    s ∈ U := by
  -- The chart `c` of `U`: `U` fixes its constants `WittFq c.f` (`h_fix`), and `E = z + p` because
  -- `U` contains inertia (`h_unram`).
  obtain ⟨c, h_fix, -, h_unram, -⟩ := Lift.exists_kummerChart U.toSubgroup
    (𝒥 := ⟨U.toSubgroup.subtype, ⟨by simpa using U.isOpen⟩⟩)
  let L : Subalgebra ℚ_[p] Bmax := integralClosure ℚ_[p] Bmax
  -- The constants are integral over `ℤ_[p]` and fixed by `U`, so `s` fixes them.
  have h_const : Lift.FixesLambda c.f s := by
    intro a
    let a' : Ainf := algebraMap (Lift.WittFq c.f) Ainf a
    let b : L := ⟨algebraMap Ainf Bmax a', (of_finite ℤ_[p] a).algebraMap.algebraMap.tower_top⟩
    have hb_fix (u : U.toSubgroup) : u • b = b := by
      have ha' : (u : Gp p) • a' = a' := (h_fix u).left a
      have h_val : (u : Gp p) • algebraMap Ainf Bmax a' = algebraMap Ainf Bmax a' := by
        rw [smul_algebraMap_eq_algebraMap_smul, ha']
      exact Subtype.ext h_val
    have hsb_val : s • algebraMap Ainf Bmax a' = algebraMap Ainf Bmax a' :=
      congrArg Subtype.val (hs ⟨b, hb_fix⟩)
    rw [smul_algebraMap_eq_algebraMap_smul] at hsb_val
    simpa using injective_BPlus_Bmax hsb_val
  -- As `U` contains inertia, `E = z + p`, so `θ z = -p` is fixed by `s`.
  obtain ⟨hE : c.E = c.z + p, -, -⟩ := h_unram (hI.trans U.toSubgroup.range_subtype.ge)
  have hz : s • theta c.z = theta c.z := by simp [← sub_eq_of_eq_add hE, c.theta_E]
  -- What fixes the constants and `θ z` lies in `U`.
  exact U.toSubgroup.range_subtype.le (c.chart_isChartOf s ⟨h_const, hz⟩)

/-- Descent: let `ρ` be a potentially crystalline representation of `Γ`, where `toGp : Γ → Gp p` has
open image. Suppose that for every `s` with `toGp s` in inertia (`IsWeilPair (toGp s) 0`),
`linearFrob ρ s 0` is the identity; this map is the `Bmax`-linear endomorphism of `Bmax ⊗ T` that
agrees with `toGp s ⊗ ρ s` on `Dpcris ρ`. Then `ρ` is crystalline, i.e. the elements of `Bmax ⊗ T`
fixed by all of `Γ` span it over `Bmax`. The field fixed by inertia and by a small open subgroup is
unramified, so its integers are Witt vectors, which lie in `Bmax`.

A variant of the criterion that a potentially crystalline representation is crystalline when inertia
fixes its D_pcris. -/
lemma New.Period.IsPotentiallyCrystalline.isCrystalline_of_inertia_fixes {p : ℕ} [ThePrime p]
    {Γ R T : Type*} [Group Γ] [CommRing R] [AddCommGroup T] [Module R T] [Algebra ℤ_[p] R]
    [Module ℤ_[p] T] [IsScalarTower ℤ_[p] R T] [𝒥 : OverGp Γ p] {ρ : Representation R Γ T}
    (h : IsPotentiallyCrystalline ρ)
    (hI : ∀ s : Γ, IsWeilPair (toGp s) 0 → linearFrob ρ s 0 = 1) :
    IsCrystalline ρ := by
  -- A period `y` fixed near `1` is fixed by the preimage of the open subgroup `U` generated by
  -- inertia and a small open `V`. Galois descent from `U` over the field `L` of algebraic elements
  -- of `Bmax` uses `mem_of_smul_eq_of_inertiaGroup_le`.
  refine eq_top_mono (span_le.mpr fun y hy ↦ ?_) h
  -- Every element of the open subgroup `V` is `toGp t` for some `t` that fixes `y`.
  obtain ⟨V, hV⟩ := is_nonarchimedean _ (nhds_one_le_map_nearOne Γ (Filter.image_mem_map hy))
  have inertia_normal : (inertiaGroup (Gp p) (intQpBar p)).Normal :=
    ⟨fun _ hs g ↦
      conj_mem_inertiaGroup_of_mem_decompGroup (isLocalGalois_padic.mem_decompGroup g) hs⟩
  let U : OpenSubgroup (Gp p) :=
    ⟨inertiaGroup (Gp p) (intQpBar p) ⊔ V, isOpen_mono le_sup_right V.isOpen⟩
  have quotient_finite : Finite (Gp p ⧸ U.toSubgroup) := quotient_finite_of_isOpen _ U.isOpen
  let L : Subalgebra ℚ_[p] Bmax := integralClosure ℚ_[p] Bmax
  let fieldL : Field L := (isField_of_isIntegral_of_isField' (Field.toIsField ℚ_[p])).toField
  refine span_subset_span L _ _
    (mem_span_fixed (A := L) 𝒥.toGp (U := U) (.tprod (actionRep _ Bmax toGp) (overZp ρ))
      (fun g a x ↦ by
        rw [Representation.tprod_apply]
        exact tensorAction_smul (m := toGp g) (g := ρ g) (a : Bmax) x)
      (fun g hg ↦ ?_) fun _ hs ↦ mem_of_smul_eq_of_inertiaGroup_le U le_sup_left hs)
  -- Write `toGp g = i * toGp t` with `i` in inertia and `toGp t ∈ V`; both `t` and `g / t` fix
  -- `y`.
  obtain ⟨i, _, v, hv, h_eq⟩ := mem_sup_of_normal_left.mp hg
  obtain ⟨t, ht, rfl⟩ := hV hv
  have h_weil : IsWeilPair (toGp (g / t)) 0 := by simpa [isWeilPair_zero_iff, ← h_eq]
  have h_t : tensorAction Bmax (toGp t) (ρ t) y = y := ht
  -- `g / t` lies in inertia, where `linearFrob ρ (g / t) 0 = 1` by `hI`.
  have h_gt : tensorAction Bmax (toGp (g / t)) (ρ (g / t)) y = y := by
    rw [← linearFrob_zero_apply h h_weil hy, hI _ h_weil, one_apply_eq_self]
  change tensorAction Bmax (toGp g) (ρ g) y = y
  rw [← div_mul_cancel g t, map_mul, map_mul, ← tensorAction_tensorAction, h_t, h_gt]

end CrystallineDescent
