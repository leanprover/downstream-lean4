module

import TauCeti.RingTheory.AdicCompletion.Bijective
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism
import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal
import TauCeti.RingTheory.DividedPowers.Padic.KoszulExact
import TauCeti.RingTheory.DividedPowers.RationalPreEnvelope.Basis
import TauCeti.RingTheory.DividedPowers.RationalPreEnvelope.Envelope
public import Lib.PadicComparison.Completion
public import Lib.PadicComparison.ToricTower

/-!
# Divided power envelopes, lifts modulo divided powers, and one divided power variable

For a prime `p` (fixed by the class `New.ThePrime p`) and a `p`-torsion-free, `p`-adically
complete ring `S` (`New.Variety.IsCompleteTorsionFree`), `New.Variety.pdIdeal S` is the ideal of the
`x` with `n ! ∣ x ^ n` for all `n`. The file proves lifting results along `S → S ⧸ pdIdeal S`. It
then constructs the divided power envelope of a subset `J` of `T` and proves its universal property.
Finally it treats one divided power variable `z = t - v`.

## Main definitions and results

* `New.Variety.IsCompleteTorsionFree.monoidHom_lift_bijective`,
  `New.Variety.IsCompleteTorsionFree.existsUnique_witt_lift`: multiplicative maps from a perfect
  monoid, and ring maps from a perfect ring via its Witt vectors, lift uniquely from `S ⧸ pdIdeal S`
  to `S`.
* `New.Variety.IsCompletionBijective.comp_bijective`: maps to a `p`-complete ring extend uniquely
  along a map that is bijective modulo every power of `p` (`New.Variety.IsCompletionBijective`).
* `New.Variety.preEnvelope`, `New.Variety.Envelope`: adjoin the `x ^ n / n !`, `x ∈ J`, inside
  `T ⊗ ℚ`, then complete; `New.Variety.Envelope.existsUnique_lift` is the universal property.
* `New.Variety.exists_preEnvelope_basis`: if `T` has the `B`-basis `u a * v ^ n`, the uncompleted
  envelope of `z = t - v` has the basis `u a * z ^ n / n !`.
* `New.Variety.koszulExact_pd_line`: take an endomorphism `γ` that scales the unit `v` by `1 + q`
  with `p ^ 3 ∣ q`. It must also scale each `u a` with `a ≠ 0` by `1 + η` with `p * η ∣ q`, and
  `u 0 = 1`. Then the sequence `0 → B → E → E → 0` given by `γ - 1` is exact after a base change
  that inverts `q`. The proof uses a shift `S` of the basis such that `(γ - 1) S` is `q * v` times
  `1 - p W` for an endomorphism `W`.

Notions from other files:
* `New.Variety.CrysTest`: the category of `p`-torsion-free, `p`-adically complete `S`-algebras
  (`New.Variety.IsCompleteTorsionFree`); an object `E` is read as its underlying ring.
* `New.Variety.KoszulExact`: for a map `i` and an endomorphism `g`, the map `i` is injective, every
  fixed point of `g` lies in the image of `i`, and `z ↦ g z - z` is onto.

## Relation to the literature

Known; see `Lib.PadicComparison.Crystalline.ComparisonMap` for sources.
-/

@[expose] public section

noncomputable section

/-! ## Lifts modulo divided powers and the divided power envelope -/

section DividedPowerEnvelope

open CategoryTheory CommAlgCat Ideal Quotient Nat Function Algebra TensorProduct
  WittVector IsScalarTower AlgHom

namespace New.Variety

variable {p : ℕ} [hp : ThePrime p] {S : Type}
  {T : Type _} [CommRing S] [CommRing T] [Algebra S T] {x : T}
  {M : Type*} [CommMonoid M] [PerfectRing M p] (E : CrysTest S)

/-! ### Lifting modulo the divided power ideal -/

/-- For p not a unit in S, the ring homomorphism S/𝔡(S) → S/p induced by x ↦ x^p, where 𝔡(S) is
the ideal of elements with divided powers. -/
def frobModPd [Fact ¬IsUnit (p : S)] : S ⧸ pdIdeal S →+* ModP S p :=
  -- The `p`-th power of `x ∈ pdIdeal S` vanishes modulo `p`, because `p ∣ p ! ∣ x ^ p`.
  Ideal.Quotient.lift (pdIdeal S) ((frobenius _ p).comp (mk _)) fun _ hx ↦
    (eq_zero_iff_dvd ..).2 ((dvd_factorial Fin.pos' le_rfl).natCast.trans (hx p))

/-- The `p`-th power of an element of the divided power ideal vanishes modulo `p`. -/
private lemma pow_mem_span_of_mem_pdIdeal {x : S} (hx : x ∈ pdIdeal S) :
    x ^ p ∈ span {(p : S)} :=
  TauCeti.pow_mem_span_natCast_of_mem_factorialDvdPowIdeal
    (TauCeti.mem_factorialDvdPowIdeal.mpr hx) hp.out.ne_zero

/-- In a `p`-torsion-free, `p`-complete ring `S`, `p` has divided powers: `n !` divides `p ^ n`. -/
lemma IsCompleteTorsionFree.p_mem_pdIdeal (h : IsCompleteTorsionFree S) : ↑p ∈ pdIdeal S :=
  TauCeti.mem_factorialDvdPowIdeal.mp <| TauCeti.natCast_mem_factorialDvdPowIdeal
    (h.complete.le_jacobson _ (mem_span_singleton_self _))

/-- If `S` is `p`-torsion-free and `p`-complete, the quotient map `S → S ⧸ pdIdeal S` is a local
homomorphism: an element whose class is a unit is a unit. -/
lemma IsCompleteTorsionFree.isLocalHom_pdQuotientMk (h : IsCompleteTorsionFree S) :
    IsLocalHom (pdQuotientMk S) :=
  isLocalHom_of_le_jacobson fun _ hx ↦
    TauCeti.factorialDvdPowIdeal_le_jacobson hp.out.ne_zero
      (h.complete.le_jacobson _ (mem_span_singleton_self _))
      (TauCeti.mem_factorialDvdPowIdeal.mpr hx)

/-- Let `S` be `p`-torsion-free and `p`-complete, and `M` a commutative monoid on which `x ↦ x ^ p`
is bijective. Composition with the quotient map `S → S ⧸ pdIdeal S` is a bijection from `M →* S`
to `M →* S ⧸ pdIdeal S`. -/
lemma IsCompleteTorsionFree.monoidHom_lift_bijective (h : IsCompleteTorsionFree S) :
    Bijective ((pdQuotientMk S).toMonoidHom.comp : (M →* S) → (M →* S ⧸ pdIdeal S)) := by
  have : IsAdicComplete (span {(p : S)}) S := h.complete
  exact IsAdicComplete.bijective_mk_comp_monoidHom (I := span {(p : S)}) h.p_mem_pdIdeal
    ((span_singleton_le_iff_mem _).mpr h.p_mem_pdIdeal) fun _ ↦ pow_mem_span_of_mem_pdIdeal

/-- Let `S` be `p`-torsion-free and `p`-complete, and `b` a perfect ring with `p = 0`. Each ring
map `f : b → S ⧸ pdIdeal S` has a unique lift `g : W(b) → S`: the class of `g x` modulo
`pdIdeal S` is `f` of the zeroth Witt coefficient of `x`, for every Witt vector `x`. -/
lemma IsCompleteTorsionFree.existsUnique_witt_lift (h : IsCompleteTorsionFree S) {b : Type*}
    [CommRing b] [PerfectRing b p] (hp_zero : (p : b) = 0) (f : b →+* S ⧸ pdIdeal S) :
    ∃! g : WittVector p b →+* S, ∀ x : WittVector p b, pdQuotientMk S (g x) = f (x.coeff 0) := by
  have h_complete : IsAdicComplete (span {(p : S)}) S := h.complete
  by_cases! h_sub : Subsingleton S
  · -- Over the zero ring the constant map is the only ring map.
    use .mk' 1 ?_
    · simp [nontriviality, RingHom.ext_iff]
    · simp [nontriviality]
  have h_nontrivial : Nontrivial b := (frobModPd.comp f).domain_nontrivial
  have h_charP : CharP b p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hp_zero
  have h_span : span {(p : S)} ≤ pdIdeal S := (span_singleton_le_iff_mem _).mpr h.p_mem_pdIdeal
  simpa only [RingHom.ext_iff, RingHom.comp_apply, constantCoeff_apply, pdQuotientMk] using
    TauCeti.WittVector.existsUnique_mk_comp_eq_comp_constantCoeff h_span
      (fun _ ↦ pow_mem_span_of_mem_pdIdeal) f

omit [ThePrime p] in
/-- If a map κ: C → W of S-algebras is bijective modulo every power of p and the S-algebra X is
p-adically complete, then composition with κ is a bijection Hom(W, X) → Hom(C, X). -/
lemma IsCompletionBijective.comp_bijective {C W X : CommAlg S} (κ : C ⟶ W)
    (hκ : IsCompletionBijective p κ.hom.toLinearMap) (hX : IsAdicComplete (span {(p : X)}) X) :
    Bijective (fun g : W ⟶ X ↦ κ ≫ g : (W ⟶ X) → (C ⟶ X)) := by
  have : IsAdicComplete (span {(p : S)}) X := isAdicComplete_over_base (S := S) hX
  obtain ⟨h_inj, h_surj⟩ := AdicCompletion.bijective_algHom_comp_of_map_bijective (C := X) hκ
  exact ⟨fun _ _ h ↦ hom_ext (h_inj (congrArg Hom.hom h)),
    fun f ↦ let ⟨g, hg⟩ := h_surj f.hom; ⟨ofHom g, hom_ext hg⟩⟩

/-- A test object is read as its underlying type. -/
instance : CoeSort (CrysTest S) Type := ⟨(·.obj)⟩

/-- A `p`-torsion-free `p`-complete algebra has no additive torsion: `n` divides `p ^ n` there. -/
instance : HasUniqueDiv E where
  nsmul_right_injective :=
    have := TauCeti.isTorsionFree_int_of_isSMulRegular
      (E.property.complete.le_jacobson _ (mem_span_singleton_self _))
      (E.property.isSMulRegular_natCast (S := E))
    (HasUniqueDiv.of_isTorsionFree ℤ E).nsmul_right_injective

/-- In a `p`-torsion-free `p`-complete algebra `E`, `p` vanishes modulo `pdIdeal E`. -/
lemma CrysTest.p_eq_zero_mod_pdIdeal : (p : E ⧸ pdIdeal E) = 0 :=
  eq_zero_iff_mem.mpr E.property.p_mem_pdIdeal

variable (S) (J : Set T)

/-! ### The divided power envelope -/

/-- For a subset J of T, the T-subalgebra of T ⊗_ℤ ℚ generated by the divided powers x^n/n! with
x in J and n ≥ 0. -/
def preEnvelope : Subalgebra T (T ⊗[ℤ] ℚ) := adjoin T {(x ^ n) ⊗ₜ[ℤ] (n ! : ℚ)⁻¹ | (x ∈ J) (n : ℕ)}

/-- The rational pre-envelope is the subalgebra generated by the same divided powers. -/
private lemma preEnvelope_eq_rationalPDPreEnvelope :
    preEnvelope J = TauCeti.rationalPDPreEnvelope T J :=
  (TauCeti.rationalPDPreEnvelope_def T J).symm

/-- The divided power envelope of T along J: the p-adic completion of `New.Variety.preEnvelope`, as
a p-torsion-free p-complete S-algebra. -/
abbrev Envelope : CrysTest S where
  obj := CommAlgCat.of S (PrincipalCompletion (preEnvelope J) p)
  property := isCompleteTorsionFree_completion <| by
    rw [preEnvelope_eq_rationalPDPreEnvelope]
    exact (HasUniqueDiv.of_isTorsionFree ℤ _).nsmul_right_injective hp.out.ne_zero

/-- Universal property of the envelope: an S-algebra map h from T to a p-torsion-free p-complete
S-algebra B that sends J into the elements with divided powers factors uniquely through the
canonical map from T to the envelope of J. -/
lemma Envelope.existsUnique_lift {B : CrysTest S} (h : T →ₐ[S] B.obj)
    (hJ : ∀ x ∈ J, h x ∈ pdIdeal B.obj) :
    ∃! g : Envelope S J ⟶ B, g.hom.hom.comp (toAlgHom S T (Envelope S J).obj) = h := by
  have : IsAdicComplete (span {(p : B.obj)}) B.obj := B.property.complete
  suffices ∃! g : PrincipalCompletion (preEnvelope J) p →ₐ[S] B.obj,
      g.comp (toAlgHom S T (PrincipalCompletion (preEnvelope J) p)) = h by
    obtain ⟨g, hg, huniq⟩ := this
    exact ⟨⟨ofHom g⟩, hg, fun ⟨g'⟩ hg' ↦ congrArg _ (hom_ext (huniq g'.hom hg'))⟩
  rw [preEnvelope_eq_rationalPDPreEnvelope]
  have hof : toAlgHom S T (TauCeti.completedPDEnvelope p J) = TauCeti.completedPDEnvelope.of :=
    AlgHom.ext fun x ↦ (TauCeti.completedPDEnvelope.of_apply x).symm
  rw [hof]
  exact h.existsUnique_lift_completedPDEnvelope (B.property.isSMulRegular_natCast (S := B.obj))
    fun x hx ↦ TauCeti.mem_factorialDvdPowIdeal.mpr (hJ x hx)

/-- For a subset J of the S-algebra T and x in J, the image of x in the envelope E of T along J
lies in the ideal 𝔡(E) = `New.Variety.pdIdeal` E: n! divides its n-th power for every n. -/
lemma Envelope.algebraMap_mem_pdIdeal (hx : x ∈ J) :
    algebraMap T (Envelope S J) x ∈ pdIdeal (Envelope S J) := by
  apply pdIdeal_le_comap (algebraMap (preEnvelope J) _)
  change algebraMap T (preEnvelope J) x ∈ pdIdeal (preEnvelope J)
  rw [preEnvelope_eq_rationalPDPreEnvelope]
  exact TauCeti.mem_factorialDvdPowIdeal.mp
    (TauCeti.rationalPDPreEnvelope.algebraMap_mem_factorialDvdPowIdeal hx)

end New.Variety

end DividedPowerEnvelope

/-! ## A basis of the envelope of one element and exactness of γ − 1 -/

section DividedPowerLine

open Module Nat Function algebraMap

namespace New.Variety

variable {p : ℕ} [ThePrime p] {A : Type} [CommRing A] (B : CrysTest A)
  {T I : Type*} [CommRing T] [Algebra B T]

/-- Let B be a p-torsion-free, p-adically complete A-algebra (`New.Variety.CrysTest`), T a
B-algebra with a B-basis b indexed by I × ℕ with b(a, n) = u a * v ^ n, and z = t − v with t in B.
Then the subalgebra `New.Variety.preEnvelope {z}` of T ⊗ ℚ, generated over T by the z ^ n / n!,
contains elements y n with z ^ n = n! * y n, and the u a * y n form a B-basis c of it. -/
lemma exists_preEnvelope_basis (z : T) (b : Basis (I × ℕ) B T) (u : I → T) {v : T} {t : B}
    (hb : ∀ (a : I) (n : ℕ), b (a, n) = u a * v ^ n) (hz : t - v = z) :
    ∃ (y : ℕ → preEnvelope {z}) (c : Basis (I × ℕ) B (preEnvelope {z})),
      -- (a) the basis consists of the `u a * y n`
      (∀ (a : I) (n : ℕ), c (a, n) = u a * y n) ∧
      -- (b) the `y n` are the divided powers of `z`
      ∀ n : ℕ, z ^ n = n ! * y n := by
  rw [preEnvelope_eq_rationalPDPreEnvelope]
  exact ⟨fun n ↦ TauCeti.rationalPDPreEnvelope.dpowGen (Set.mem_singleton_self z) n,
    TauCeti.rationalPDPreEnvelope.basisOfShift b u z hb hz,
    TauCeti.rationalPDPreEnvelope.basisOfShift_apply b u z hb hz,
    fun n ↦ (TauCeti.rationalPDPreEnvelope.factorial_mul_dpowGen (Set.mem_singleton_self z) n).symm⟩

/-- If the B-algebra E is p-torsion-free and p-adically complete, then 1 − p • W is bijective for
every B-linear endomorphism W of E. -/
lemma IsCompleteTorsionFree.bijective_one_sub_smul {E : Type} [CommRing E] [Algebra B E]
    (hE : IsCompleteTorsionFree E) (W : End B E) :
    Bijective (1 - (p : B) • W : End B E) := by
  have : IsAdicComplete (Ideal.span {(p : B)}) E := isAdicComplete_over_base hE.complete
  exact TauCeti.IsDerivedComplete.of_isAdicComplete.bijective_one_sub_smul
    (Ideal.mem_span_singleton_self _) W

/-- A criterion for Koszul exactness (`New.Variety.KoszulExact`) of a linear map `i` and an
endomorphism `g` with `g ∘ i = i`: it suffices that `i` has a left inverse, that `g ∘ S - S` is
bijective for some `S`, and that `i ∘ ρ - V = S ∘ G` for some `ρ`, `G` and some bijective `V`. -/
lemma koszulExact_of_bijective_comp_sub {R M N : Type*} [Semiring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {i : M →ₗ[R] N} {g : N →ₗ[R] N} {κ ρ : N →ₗ[R] M}
    {S G V : N →ₗ[R] N} (hκ : κ ∘ₗ i = .id) (hg : g ∘ₗ i = i) (hS : Bijective (g ∘ₗ S - S))
    (hV : Bijective V) (hG : i ∘ₗ ρ - V = S ∘ₗ G) : KoszulExact i g := by
  refine ⟨LeftInverse.injective (g := κ) fun x ↦ LinearMap.congr_fun hκ x,
    fun z hz ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hV.surjective z
    have hx : S (G x) = i (ρ x) - V x := (LinearMap.congr_fun hG x).symm
    have hm : g (i (ρ x)) = i (ρ x) := LinearMap.congr_fun hg _
    have hG_zero : G x = 0 := hS.injective (by simp [hx, hm, hz.eq])
    exact ⟨ρ x, sub_eq_zero.mp (by simpa [hG_zero] using hx.symm)⟩
  · obtain ⟨x, hx⟩ := hS.surjective z
    exact ⟨S x, hx⟩

/-- Let `B → E` be `p`-torsion-free, `p`-complete `A`-algebras, where `E` has the topological
`B`-basis `u a * y n` (via `j`), `y n = (t - v) ^ n / n !`, `v` a unit, `u 0 = 1`. Let `p ^ 3 ∣ q`
with `q` a unit in `K`, and let `γ` scale `v` by `q + 1` and each `u a` (`a ≠ 0`) by `η + 1` with
`p η ∣ q`. Then `K ⊗ B → K ⊗ E` and `γ` are Koszul-exact: injective, fixed points in the image,
`γ - 1` onto. `ULift` only moves the modules to universe `1`. -/
lemma koszulExact_pd_line {K : Type} [CommRing K] [Algebra A K] (E : CrysTest A) [Algebra B E]
    [IsScalarTower A B E] [Zero I] {b : Basis (I × ℕ) B T} {j : T →ₗ[B] E}
    (hj : IsCompletionBijective p j) {u : I → E} {y : ℕ → E} {v : E.obj} {t : B.obj} {q : A}
    (hb : ∀ (a : I) (n : ℕ), j (b (a, n)) = u a * y n)
    (hy : ∀ n : ℕ, (algebraMap B E t - v) ^ n = n ! * y n) (hv_unit : IsUnit v) (hu_zero : u 0 = 1)
    (hq_dvd : (p : A) ^ 3 ∣ q) (hq_unit : IsUnit (algebraMap A K q)) (γ : E →ₐ[B] E)
    (hγv : γ v = (q + 1) • v)
    (hγu : ∀ a : I, a ≠ 0 → ∃ η : A, γ (u a) = (η + 1) • u a ∧ p * η ∣ q) :
    KoszulExact (ULift.map.{0, _, 1, 1} (((Algebra.linearMap B E).restrictScalars A).baseChange K))
      (ULift.map ((γ.toLinearMap.restrictScalars A).baseChange K)) := by
  have : IsAdicComplete (Ideal.span {(p : B)}) B := B.property.complete
  have : IsAdicComplete (Ideal.span {(p : E)}) E := E.property.complete
  obtain ⟨h_inj, h_exact, h_surj⟩ :=
    (E.property.isSMulRegular_natCast (S := E)).exact_baseChange_dividedPowerLine
      hj hb hy hv_unit hu_zero hq_dvd hq_unit γ hγv hγu
  refine ⟨ULift.up_injective.comp (h_inj.comp ULift.down_injective), ?_, ?_⟩
  · rintro ⟨x⟩ hx
    obtain ⟨y, hy⟩ := (h_exact x).mp (sub_eq_zero.mpr (congrArg ULift.down hx))
    exact ⟨⟨y⟩, congrArg ULift.up hy⟩
  · rintro ⟨x⟩
    obtain ⟨y, hy⟩ := h_surj x
    exact ⟨⟨y⟩, congrArg ULift.up hy⟩

end New.Variety

end DividedPowerLine

end
