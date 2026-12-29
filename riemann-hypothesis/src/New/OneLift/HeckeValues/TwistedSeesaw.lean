module

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import New.OneLift.ComparisonOperator.ThreeExchanges
public import New.OneLift.HeckeValues.AlgebraicPartSize
import Lib.SiegelWeil.Mass
import New.Congruences.GaloisRepresentations.SelmerHypotheses
import New.OneLift.FalseLifts.PeriodsOfFalseLifts
import New.OneLift.HeckeValues.CentralAction

/-!
# Twisted class sums and seesaw test forms for Hecke values

This file builds a test form (`New.DescentPair.IsTestForm`: integral above `ℓ` and orthogonal to the
false lifts) from class sums on four blocks of indices. Its pairing with the lift of a main pair has
small valuation at `ℓ`; combined in `New.OneLift.HeckeValues.TwistedValueHeights` with the bound for
the denominators of the projections to the line of the lift, this bounds the valuation of the
squared norm of the twisted lift from above.

Helper lemmas for `New.OneLift.HeckeValues.TwistedValueHeights`:
* Local class-sum and integrality bounds (`New.exists_norm_le_norm_twisted_classSum`,
  `New.Data.pointForm_mem_integralForms`, `New.Data.CriticalPair.trivialLiftClassSum`).
* The seesaw pairing and test-form construction (`New.Data.inner_pointForm_kernelForm`,
  `New.Data.isTestForm_trivialLiftClassSum_pointForm`,
  `New.Data.exists_isTestForm_inner_kernelForm_eq`).
-/

@[expose] public section

noncomputable section

namespace New.Data

open Matrix Fintype Real Finset IsUltrametricDist Rows LValueData Submodule CriticalPair Exchange
  AutChar

variable {P : Parameters} {D : Data P}

/-- The finite component of a norm-one adele, viewed as a rank-one unitary matrix. -/
def _root_.New.unitaryFinitePart {E : Type} [Field E] [CMType E] :
    unitary (𝔸 E) →* Gf E Unit :=
  (scalarFin Unit).comp (Unitary.map ⟨MonoidHom.snd _ _, by simp⟩).toMonoidHom

lemma _root_.New.unitaryFinitePart_entry {E : Type} [Field E] [CMType E]
    (u : unitary (𝔸 E)) (i j : Unit) : (unitaryFinitePart u).val i j = (u : 𝔸 E).2 := rfl

/-- Let `u` be a norm-one adele, rational or with integral finite part congruent to `1` at the
places of `S`, or a product of such. Let `Γ` contain the rational points of `U(1)`, and let `K`
contain the principal level at places `w i ∈ S`. Then the finite part of `u`, as a `1 × 1` matrix,
lies in `Γ ⊔ K`. -/
lemma _root_.New.rationalU1_sup_integralU1_le_comap {E κ : Type} [Field E] [CMType E]
    {w : κ → FinPlace E} {S : Finset (FinPlace E)} (hS : ∀ i : κ, w i ∈ S)
    {Γ K : Subgroup (Gf E Unit)} (hΓ : stdRatPoints ≤ Γ) (hK : levelOf w ⊥ ≤ K) :
    rationalU1 ⊔ integralU1 S ≤ (Γ ⊔ K).comap unitaryFinitePart := by
  refine sup_le ?_ ?_
  · rintro u ⟨γ, hγ⟩
    refine Γ.mem_sup_left (hΓ (mem_stdRatPoints_iff.2 fun i j ↦ ⟨γ, ?_⟩))
    exact (congrArg Prod.snd hγ).trans (unitaryFinitePart_entry u i j).symm
  · rintro u ⟨_, h_one⟩
    have h_mem : unitaryFinitePart u ∈ stdLevel E Unit :=
      mem_stdLevel.2 fun i j ↦ by rwa [unitaryFinitePart_entry]
    refine Γ.mem_sup_right (hK (mem_levelOf.2 ⟨h_mem, ?_⟩))
    have h_red (i : κ) :
        reduceAt (w i) ⟨(unitaryFinitePart u).val () (), mem_stdLevel.1 h_mem () ()⟩ = 1 := by
      simpa only [unitaryFinitePart_entry] using h_one (w i) (hS i)
    ext i
    simpa using! h_red i

open QuotientGroup DoubleCoset IsMulCommutative in
/-- Orthogonality of characters on the classes of `U(1)(𝔸_f) = Gf E Unit`. Let `Γ` contain the
rational points, let `K` contain the principal level at the places `w i ∈ S`, let `K` be compact
open and `Γ \ U(1)(𝔸_f) / K` finite (`HasFiniteType`), and let all stabilisers be trivial, so that
`classSum Γ K` is the sum over chosen representatives of the classes. Let `l` be a prime and
`ι : ℂ → ℂ_l` an embedding. Then for every function `s` there are a translation `z` and a character
`χ` of weight zero, with tame part trivial off `S`, such that the class sum of
`g ↦ χ(det(g z)) · s(g z)`, divided by the class sum of `1`, has norm under `ι` at least that of
`s 1`. -/
theorem _root_.New.exists_norm_le_norm_twisted_classSum {l : ℕ} [Fact l.Prime] {E κ : Type}
    [Field E] [CMType E] (w : κ → FinPlace E)
    (S : Finset (FinPlace E)) (hS : ∀ i : κ, w i ∈ S) (ι : ℂ →+* ℂ_[l]) (s : Gf E Unit → ℂ)
    {Γ K : Subgroup (Gf E Unit)} (hΓ : stdRatPoints ≤ Γ) (hK : levelOf w ⊥ ≤ K) [HasFiniteType Γ K]
    (h_aut : ∀ g : Gf E Unit, classAut Γ K g = ⊥) :
    ∃ z : Gf E Unit, ∃ χ : tameChars S,
      ‖ι (s 1)‖ ≤ ‖ι
          (classSum Γ K (fun g : Gf E Unit ↦ χ.val.1.val (detFin 1 (g * z)) * s (g * z)) /
            classSum Γ K 1)‖ := by
  classical
  -- The group is commutative, so the double cosets are the cosets of `Γ ⊔ K`.
  have h_setoid : setoid Γ K = leftRel (Γ ⊔ K) := by
    ext x
    simp only [rel_iff, eq_comm, leftRel_apply, Γ.mem_sup, mul_left_comm x, eq_inv_mul_iff_mul_eq,
      mul_assoc]
  have : Finite (_root_.Quotient (leftRel (Γ ⊔ K))) := by
    rw [← h_setoid]
    exact HasFiniteType.finite_classes
  let : Fintype (Gf E Unit ⧸ Γ ⊔ K) := ofFinite (_root_.Quotient _)
  have h_sum (f : Gf E Unit → ℂ) : classSum Γ K f = ∑ o : Gf E Unit ⧸ Γ ⊔ K, f o.out :=
    calc classSum Γ K f = ∑ᶠ c : _root_.Quotient (setoid Γ K), f c.out := by
          simp only [classSum, h_aut, Subgroup.card_bot, Nat.cast_one, inv_one, one_smul]
          rfl
      _ = ∑ᶠ c : _root_.Quotient (leftRel (Γ ⊔ K)), f c.out := by rw [h_setoid]
      _ = ∑ o : Gf E Unit ⧸ Γ ⊔ K, f o.out := finsum_eq_sum_of_fintype _
  -- The finite part of a norm-one adele maps the rational points and the units of tame
  -- level `S` into `Γ ⊔ K`, so every character of the classes comes from a tame character.
  have h_le : rationalU1 ⊔ integralU1 S ≤ (Γ ⊔ K).comap unitaryFinitePart :=
    rationalU1_sup_integralU1_le_comap hS hΓ hK
  have h_det (g : Gf E Unit) : unitaryFinitePart (detFin 1 g) = g := by
    ext
    simp [G.det, U.det, Gf.atPlace, unitaryFinitePart_entry, G.toUnitary, mkAdelicGL]
  have h_lift (ψ : AddChar (Additive (Gf E Unit ⧸ Γ ⊔ K)) ℂ) :
      ∃ χ : tameChars S, ∀ g : Gf E Unit, χ.val.1.val (detFin 1 g) = ψ (.ofMul ⟦g⟧) := by
    obtain ⟨χ, hχ⟩ : ∃ χ : tameChars S, ∀ u : unitary (𝔸 E),
        χ.val.1.val u = ψ (.ofMul ⟦unitaryFinitePart u⟧) :=
      AutChar.exists_mem_tameChars
        (ψ.toMonoidHom.comp (QuotientGroup.map _ _ unitaryFinitePart h_le))
    exact ⟨χ, fun g ↦ by rw [hχ, h_det]⟩
  choose χ hχ using h_lift
  -- Translate so that the representative of the trivial class becomes 1. By orthogonality the
  -- normalised class sums add up to `s 1`, and an ultrametric norm of a sum is at most one term's.
  let z : Gf E Unit := (1 : Gf E Unit ⧸ Γ ⊔ K).out⁻¹
  let term (ψ : AddChar (Additive (Gf E Unit ⧸ Γ ⊔ K)) ℂ) : ℂ :=
    classSum Γ K (fun g ↦ (χ ψ).val.1.val (detFin 1 (g * z)) * s (g * z)) / classSum Γ K 1
  have h_orth : ∑ ψ, term ψ = s 1 := by
    simp only [term, hχ, h_sum, ← sum_div]
    rw [sum_comm]
    simp [z, ← sum_mul, AddChar.sum_apply_eq_ite]
  obtain ⟨ψ, -, hψ⟩ : ∃ ψ ∈ univ, ‖∑ ψ', ι (term ψ')‖ ≤ ‖ι (term ψ)‖ :=
    exists_norm_finsetSum_le_of_nonempty univ_nonempty fun ψ ↦ ι (term ψ)
  rw [← map_sum, h_orth] at hψ
  exact ⟨z, χ ψ, hψ⟩

/-- Multiplicative pigeonhole. Let `G` be a finite group and `ι` a ring homomorphism into a normed
field. If the norm of `ι (V^{|G|})` is bounded by the norm of `ι (∏_χ a(χ)b(χ))`, then every
`ψ` has a factorisation `ψ = φχ` with
`‖ι V‖ ≤ ‖ι(a(φ)b(χ))‖`. -/
theorem exists_mul_eq_norm_map_le_norm_map_mul {G F : Type*} [Group G] [Fintype G] [NormedField F]
    (ι : ℂ →+* F) {a b : G → ℂ} {V : ℂ}
    (hV : ‖ι (V ^ Fintype.card G)‖ ≤ ‖ι (∏ χ : G, a χ * b χ)‖) (ψ : G) :
    ∃ φ χ : G, φ * χ = ψ ∧ ‖ι V‖ ≤ ‖ι (a φ * b χ)‖ := by
  -- Take `χ` with `‖ι (a (ψ / χ) * b χ)‖` largest; `χ ↦ ψ / χ` permutes `G`, so the product of
  -- these sizes bounds `‖ι V‖ ^ card G` from above.
  obtain ⟨χ, -, h_max⟩ :=
    exists_max_image univ (fun χ ↦ ‖ι (a (ψ / χ) * b χ)‖) univ_nonempty
  refine ⟨ψ / χ, χ, div_mul_cancel ..,
    le_of_pow_le_pow_left₀ (n := card G) card_ne_zero (norm_nonneg _) ?_⟩
  calc ‖ι V‖ ^ card G = ‖ι (V ^ card G)‖ := by rw [map_pow, norm_pow]
    _ ≤ ‖ι (∏ χ : G, a χ * b χ)‖ := hV
    _ = ∏ χ, ‖ι (a (ψ / χ) * b χ)‖ := by
      simp [← (Equiv.divLeft ψ).prod_comp a, prod_mul_distrib]
    _ ≤ ∏ _, ‖ι (a (ψ / χ) * b χ)‖ := prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) h_max
    _ = ‖ι (a (ψ / χ) * b χ)‖ ^ card G := prod_const _

/-- The point form with vector `v`, supported on one class next to the point `h`, is integral at
`j : ℂ → ℂ_l`, for a prime `l`, if `v` has gauge at most one at `h`. The gauge `weylGauge` is the
largest `l`-adic norm of a coordinate of `h⁻¹ v`, in the representation of weight `O.columnCount`
twisted by the determinant powers `O.detExp`, with coordinates indexed by
`WeylIndex n O.columnCount`. -/
theorem pointForm_mem_integralForms {l : ℕ} [Fact l.Prime] {E r n : Type} [Field E] [CMType E]
    [Fintype r]
    [DecidableEq r] [Fintype n] [DecidableEq n] (j : PadicPlace l) {O : DescentPair E r n}
    {h : Gf E n} {Y : ∀ i : O.ChosenIndex, Matrix n r (ResField (O.placeAt (.inl i)))}
    {hY : ∀ i : O.ChosenIndex, (Y i).mulVec.Injective} {e : r ↪ n}
    {v : WeylIndex n O.columnCount → ℂ} (hv : weylGauge (p := l) O.columnCount O.detExp h v ≤ 1) :
    pointForm h hY e v ∈ LevelPlaces.LevelForm.integralForms j := by
  -- The form is supported on the class of `h * k` with `k` integral, which keeps the gauge.
  let k : stdLevel E n := pointLift hY e
  change deltaForm stdEmbFin _ O.levelChar (h * k) v ∈ _
  intro g
  refine (weylGauge_deltaForm_le LevelPlaces.isOfFinOrder_level_char).trans ?_
  rwa [weylGauge_mul_of_mem_integralAbove h (stdLevel_le_localLevel k.property)]

section ClassSum

variable {n : Type} [Fintype n] [DecidableEq n]
  {X : LValueData D.E n} {m : ℕ} {q : D.CriticalPair}

/-- For a pair `q = (ν, z)` that is flat (`HasEmptyRow`: the character has weight `-z` at every
infinite place, and the index type has `2 z ≥ 4` elements) on `Fin m` and a function `F` on
`U(m)(𝔸_f)` with values in the forms for `X`, this is `D.chosenGroupOrder` times the class sum over
`h` of `d / N(Q) ^ (m - 1) * ⟨1, d • Ξ h⟩ • F h`. Here `Ξ = trivialLift H.hasLiftRank ϑ` is the
normalised lift of `ν ϑ`, `d = q.denomBound`, `N(Q) = ϑ.normQ` is the norm of the modulus of `ϑ`,
and `⟨ , ⟩` is the pairing `gramForm`. -/
def CriticalPair.trivialLiftClassSum (H : q.HasEmptyRow (Fin m)) (ϑ : D.TameChar)
    (F : Gf D.E (Fin m) → X.descentPair.FormV) : X.descentPair.FormV :=
  D.chosenGroupOrder •
    stdClassSum (lValueData H.hasLiftRank ϑ).descentPair.levelGroup fun h ↦
      (q.denomBound / ϑ.normQ ^ (m - 1) *
        gramForm 1 ((q.denomBound : ℂ) • trivialLift H.hasLiftRank ϑ h)) • F h

/-- Let the pair `q = (ν, z)` be flat on `Fin m`, and fix a prime `l` with an embedding `ℂ → ℂ_l`
(`PadicPlace l`), of valuation ring `embValRing`. Let `l` be prime to the norm `ϑ.normQ` of the
modulus of `ϑ`. If `F` takes values in an `embValRing`-module `N` of forms for the lift data `X`,
then `N` contains `trivialLiftClassSum hq ϑ F`, the class sum of `F` over `U(m)` weighted by the
values of the lift of `ν ϑ`. -/
theorem CriticalPair.trivialLiftClassSum_mem {l : ℕ} [Fact l.Prime] {ϑ : D.TameChar}
    {F : Gf D.E (Fin m) → X.descentPair.FormV} (hq : q.HasEmptyRow (Fin m)) [PadicPlace l]
    (hl : l.Coprime ϑ.normQ) {N : Submodule embValRing X.descentPair.FormV}
    (hF : ∀ g : Gf D.E (Fin m), F g ∈ N) :
    trivialLiftClassSum hq ϑ F ∈ N := by
  -- `D.chosenGroupOrder` clears the orders of the stabilisers in the class sum, so it suffices that
  -- each summand lies in `N`; its scalar is a product of two integral numbers.
  have h_rank : card (Fin m) ≤ 2 * D.n D.m := hq.2.1.trans_le D.nat_le_of_hasLogBound
  have h_unit := hl.norm_natCast_eq_one ℂ_[l]
  have h_quot : (q.denomBound / ϑ.normQ ^ (m - 1) : ℂ) ∈ embValRing := by
    generalize ϑ.normQ = Nm at h_unit
    simp [← NNReal.coe_le_coe, norm_natCast_le_one, h_unit]
  -- In jet degree zero the group acts trivially, so the vector `1` has gauge at most one.
  have h_gram (g : Gf D.E (Fin m)) :
      gramForm 1 ((q.denomBound : ℂ) • trivialLift hq.2 ϑ g) ∈ embValRing :=
    gramForm_mem_embValRing _ (by simp [weylGauge, weylRep, schur_eq_one, hq])
      (denomBound_smul_trivialLift_mem_integralForms hq.2 ϑ _ hl g)
  exact smul_classSum_mem N (D.card_classAut_dvd_chosenGroupOrder h_rank levelOf_le_stdLevel)
    fun g ↦
    N.smul_mem ⟨_, mul_mem h_quot (h_gram g)⟩ (hF g)

/-- The squared norm of `Y.trivialLift` factors as the class sum of `1` on `U(1)` at
`Y.chosenLevel` times the class sum over `Y.descentPair.levelGroup` of the conjugated Gram pairing
between `Y.kernelForm g` and `Y.trivialLift`. -/
private lemma norm_trivialLift_sq_eq_stdClassSum (Y : LValueData D.E (Fin m)) (g : Gf D.E Unit) :
    (‖Y.trivialLift‖ : ℂ) ^ 2 = stdClassSum Y.chosenLevel 1 *
      stdClassSum Y.descentPair.levelGroup fun h ↦
        starRingEnd ℂ (gramForm (evalForm h (Y.kernelForm g)) (evalForm h Y.trivialLift)) := by
  -- By adjointness `‖trivialLift‖²` is the class sum over `U(1)` of the pairing of the kernel with
  -- `trivialLift`, which does not depend on the point of `U(1)`, since the operators
  -- `normalizedCentralOp` fix `trivialLift`.
  have h_const (k : Gf D.E Unit) :
      inner ℂ (Y.kernelForm (k * g)) Y.trivialLift = inner ℂ (Y.kernelForm g) Y.trivialLift := by
    rw [mul_comm' k g, ← normalizedCentralOp_kernelForm, ← inner_normalizedCentralOp,
      normalizedCentralOp_trivialLift]
  have h_norm : (‖Y.trivialLift‖ : ℂ) ^ 2 = stdClassSum Y.chosenLevel fun _ ↦
      starRingEnd ℂ (inner ℂ (Y.kernelForm g) Y.trivialLift) := by
    simpa [map_classSum, normalizedDescent_eq_inner_kernelForm, h_const] using
      congrArg (starRingEnd ℂ) (Y.inner_trivialLift g Y.trivialLift)
  have h_inner_eq : starRingEnd ℂ (inner ℂ (Y.kernelForm g) Y.trivialLift) =
      stdClassSum Y.descentPair.levelGroup fun h ↦
        starRingEnd ℂ (gramForm (evalForm h (Y.kernelForm g)) (evalForm h Y.trivialLift)) := by
    rw [LevelPlaces.LevelForm.inner_eq_stdClassSum (Y.kernelForm g) Y.trivialLift,
      map_classSum (starRingEnd ℂ)]
    rfl
  rw [h_norm, h_inner_eq, classSum_mul]
  simp only [Pi.one_apply, one_mul]

-- Keeps definitional checks from unfolding the finite sums.
seal Finset.sum in
/-- Let `ϑ` be a tame character, `g` a point of `Gf D.E Unit`, and `F` a map from `Gf D.E (Fin m)`
to the forms `X.descentPair.FormV`. Let the pair `q = (ν, z)` have an empty row on `Fin m`. Let a
conjugate-linear form `L` take at `F h` the value `B * (A * kernelForm g h i)`, for every `h` and
every coordinate `i` of the theta kernel at `(g, h)` of the lift data `lValueData` of `ν ϑ`. Then
`N * P.vacuumScale D.towerExp ^ m` times the value of `L` at the class sum
`trivialLiftClassSum hq ϑ F` is `B * integralAlgebraicPart * A`. Here
`N = stdClassSum chosenLevel 1` is the class sum of `1` on `U(1)` at the chosen level. -/
theorem CriticalPair.smul_apply_trivialLiftClassSum {ϑ : D.TameChar}
    {F : Gf D.E (Fin m) → X.descentPair.FormV} (hq : q.HasEmptyRow (Fin m)) (g : Gf D.E Unit)
    {A B : ℂ} {L : X.descentPair.FormV →L⋆[ℂ] ℂ}
    (h_pair : ∀ (h : Gf D.E (Fin m))
      (i : WeylIndex (Fin m) (lValueData hq.hasLiftRank ϑ).descentPair.columnCount),
      L (F h) = B * (A * (lValueData hq.hasLiftRank ϑ).kernelForm g h i)) :
    ((stdClassSum (lValueData hq.hasLiftRank ϑ).chosenLevel 1 * P.vacuumScale D.towerExp ^ m) • L)
        (trivialLiftClassSum hq ϑ F) =
      B * integralAlgebraicPart hq.hasLiftRank ϑ * A := by
  let Y : LValueData D.E (Fin m) := lValueData hq.hasLiftRank ϑ
  -- Both sides reduce to the same class sum over `h`, whose summands agree by `h_pair`.
  have h_row : q.rowLengthSum = 0 := by
    simp only [CriticalPair.rowLengthSum, hq.1, Nat.sub_self, sum_const_zero]
  have h_lift : CriticalPair.trivialLift hq.hasLiftRank ϑ =
      P.vacuumScale D.towerExp ^ m • Y.trivialLift := by
    simp only [CriticalPair.trivialLift, Fintype.card_fin, h_row, pow_zero, mul_one, Y]
  have h_gram (h : Gf D.E (Fin m)) :
      starRingEnd ℂ (gramForm 1 (evalForm h Y.trivialLift)) * L (F h) =
        B * starRingEnd ℂ (gramForm (evalForm h (Y.kernelForm g)) (evalForm h Y.trivialLift)) *
          A := by
    rw [conj_gramForm, conj_gramForm, mul_comm _ (L (F h)), mul_right_comm B,
      ← smul_eq_mul, ← map_smul, ← smul_eq_mul (B * A), ← map_smul]
    congr 1; funext j
    simpa only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, mul_assoc] using! h_pair h j
  rw [smul_apply, smul_eq_mul, trivialLiftClassSum, map_nsmul, map_classSum, nsmul_eq_mul]
  simp only [ContinuousLinearMap.map_smulₛₗ, h_lift, apply_eq_evalForm, map_smul, map_mul,
    map_div₀, map_pow, map_natCast, smul_eq_mul, mul_assoc]
  rw [show (fun h ↦ (q.denomBound : ℂ) / (ϑ.normQ : ℂ) ^ (m - 1) *
        ((q.denomBound : ℂ) * (starRingEnd ℂ (P.vacuumScale D.towerExp) ^ m *
          (starRingEnd ℂ (gramForm 1 (evalForm h Y.trivialLift)) * L (F h))))) =
      fun h ↦ ((q.denomBound : ℂ) / (ϑ.normQ : ℂ) ^ (m - 1) *
        ((q.denomBound : ℂ) * starRingEnd ℂ (P.vacuumScale D.towerExp) ^ m)) *
        (B * starRingEnd ℂ (gramForm (evalForm h (Y.kernelForm g)) (evalForm h Y.trivialLift)) *
          A) from
    funext fun h ↦ by rw [h_gram h]; ring]
  simp only [← mul_classSum, ← classSum_mul]
  rw [integralAlgebraicPart, algPart, h_lift, norm_smul, Complex.ofReal_mul, mul_pow,
    ← Complex.mul_conj', map_pow, norm_trivialLift_sq_eq_stdClassSum Y g, Fintype.card_fin]
  push_cast
  ring

end ClassSum

/-- Let the pair `q = (ν, z)` be flat on `Fin m`, let `ϑ` be a tame character and `lValueData` the
data of the lift of `ν ϑ` from `U(1)` to `U(m)`. Every coordinate of its kernel at `(g, h)` is the
theta kernel `modKernelStdSpace`, with polynomial `1` and character `charV = ν ϑ υ ^ z` (`υ` the
splitting character), of the function `residueBlockDatum`, read modulo any multiple `𝔪` of
`levelModulus 2` through the residues `levelResidueAt`. This function is zero unless the residue at
each chosen place is the standard column, and is then the product over the twist places `w` of the
tame part at `w` of the determinant of the chosen row. -/
lemma CriticalPair.kernelForm_eq_modKernelStdSpace_of_hasEmptyRow {q : D.CriticalPair} {m : ℕ}
    (hq : q.HasEmptyRow (Fin m)) (ϑ : D.TameChar) {𝔪 : Modulus D.E}
    (h_le : 𝔪.ideal ≤ ((lValueData hq.hasLiftRank ϑ).levelModulus 2).ideal) (g : Gf D.E Unit)
    (h : Gf D.E (Fin m))
    (i : WeylIndex (Fin m) (lValueData hq.hasLiftRank ϑ).descentPair.columnCount) :
    (lValueData hq.hasLiftRank ϑ).kernelForm g h i =
      modKernelStdSpace (stdSpace D.E Unit) 1 (lValueData hq.hasLiftRank ϑ).descentPair.charV 𝔪
        (fun T : Matrix (Fin m) Unit 𝔪.ResidueRing ↦
          (lValueData hq.hasLiftRank ϑ).descentPair.residueBlockDatum
          fun w : (D.levelPlaces ϑ).ChosenIndex ⊕ (D.levelPlaces ϑ).TwistIndex ↦
            (T.map (Ideal.Quotient.factor h_le)).map (levelResidueAt w)) 1 (1, g) h := by
  have h_deg : (lValueData hq.hasLiftRank ϑ).rowLength = 0 := funext fun τ ↦ by simp [hq.1 τ]
  rw [kernelForm_of_rowLength_eq_zero _ _ _ h_deg, ← modKernel_factor h_le]

section Seesaw

variable {p q q₂ q₃ : D.CriticalPair}

/-- The chosen row of the second of the four blocks of `RankOneIndex z`, the block that carries the
twist. -/
def twistRow (z : ℕ) : Unit ↪ RankOneIndex z :=
  arbitraryIndexEmbedding.trans (.trans .inl (.trans .inr .inl))

open LevelPlaces in
/-- For a main pair `p` and a chosen place `i`, the column over the residue field at `i`, with rows
`RankOneIndex p.z`, made of the residue of `x₀` on the first block, of size `12`, and of a standard
basis vector on each of the other three blocks. -/
def testColumn (H : q.HasEmptyRow (Fin (2 * p.z - 20))) {j : ℕ} (hE : p.IsMainPair j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hE.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    (i : (lValueData hE.hasLiftRank ϑ).ChosenIndex) :
    Matrix (RankOneIndex p.z) Unit
      (ResField ((lValueData hE.hasLiftRank ϑ).descentPair.placeAt (.inl i))) :=
  fromRows
    (fromRows (x₀.map (modulusResidue _ (places_levelModulus_false.ge ⟨_, rfl⟩)))
      (fromRows (inclMatrix _ arbitraryIndexEmbedding) (inclMatrix _ arbitraryIndexEmbedding)))
    (inclMatrix _ (lValueData H.hasLiftRank .one).descentPair.incl)

/-- The column `testColumn` is injective as a linear map, since its last block is a standard basis
vector. -/
lemma testColumn_injective (hq : q.HasEmptyRow (Fin (2 * p.z - 20))) {j : ℕ} (hp : p.IsMainPair j)
    (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    (i : (lValueData hp.hasLiftRank ϑ).ChosenIndex) :
    (testColumn hq hp ϑ x₀ i).mulVec.Injective := by
  intro v v' h_eq
  simp only [testColumn] at h_eq
  exact inclMatrix_mulVecLin_injective _ _ (funext fun k ↦ congrFun h_eq (.inr k))

/-- The `residueBlockDatum` of `lValueData hq.hasLiftRank ϑ`, read modulo an ideal `I` contained
in `(lValueData hq.hasLiftRank ϑ).levelModulus 2`. -/
private noncomputable abbrev blockResidueDatum {m : ℕ} (hq : q.HasEmptyRow (Fin m))
    (ϑ : D.TameChar) {I : Ideal (NumberField.RingOfIntegers D.E)}
    (h_le : I ≤ ((lValueData hq.hasLiftRank ϑ).levelModulus 2).ideal)
    (T : Matrix (Fin m) Unit (NumberField.RingOfIntegers D.E ⧸ I)) : ℂ :=
  (lValueData hq.hasLiftRank ϑ).descentPair.residueBlockDatum fun w ↦
    (T.map (Ideal.Quotient.factor h_le)).map (levelResidueAt w)

/-- The level modulus `(lValueData hp.hasLiftRank ϑ).descentPair.levelModulus 2`, used to compare
the point-form datum and the four block data. -/
private noncomputable abbrev lValueLevelModulus {j : ℕ} (hp : p.IsMainPair j) (ϑ : D.Twist) :
    Modulus D.E :=
  (lValueData hp.hasLiftRank ϑ).descentPair.levelModulus 2

/-- The common level modulus is contained in the modulus for the first block. -/
private lemma lValueLevelModulus_le_first {j : ℕ} (hp : p.IsMainPair j) (ϑ : D.Twist) :
    (lValueLevelModulus hp ϑ).ideal ≤
      ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false).ideal := by
  simp [lValueLevelModulus, New.LevelPlaces.levelModulus, placesPowModulus, sq,
    Ideal.mul_le_left.trans]

/-- The common level modulus is contained in the untwisted level modulus. -/
private lemma lValueLevelModulus_le_untwisted {j : ℕ} (hp : p.IsMainPair j) (ϑ : D.Twist) :
    (lValueLevelModulus hp ϑ).ideal ≤ ((D.levelPlaces TameChar.one).levelModulus 2).ideal := by
  have : IsEmpty (D.levelPlaces TameChar.one).TwistIndex := ⟨nofun⟩
  simp +instances [lValueLevelModulus, New.LevelPlaces.levelModulus, levelPlaces,
    ↓prod_of_isEmpty, Ideal.mul_le_left.trans]

open Ideal.Quotient LevelPlaces in
/-- At a chosen place `i`, the reduction of an integral column `T` modulo `lValueLevelModulus hp ϑ`
agrees with `testColumn hq hp ϑ x₀ i` if and only if its four vertical blocks agree with `x₀` and
the three inclusion columns modulo the residue field at `D.chosenPlace i`. -/
private lemma map_levelResidueAt_eq_testColumn_iff (hq : q.HasEmptyRow (Fin (2 * p.z - 20)))
    {j : ℕ} (hp : p.IsMainPair j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    (T : Matrix (RankOneIndex p.z) Unit (NumberField.RingOfIntegers D.E))
    (i : (k : Fin 2) × D.ChosenPlace k) :
    (T.map (Ideal.Quotient.mk (lValueLevelModulus hp ϑ).ideal)).map
        (levelResidueAt (S := (lValueData hp.hasLiftRank ϑ).toLevelPlaces) (.inl i)) =
      testColumn hq hp ϑ x₀ i ↔
      (T.submatrix (.inl ∘ .inl) id).map (algebraMap _ (ResField (D.chosenPlace i))) =
          x₀.map (modulusResidue ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false)
            (Modulus.mem_places_of_ideal_eq_prod
              (lValueData hp.hasLiftRank ϑ).ideal_levelModulus_one_false i)) ∧
        (T.submatrix ((.inl ∘ .inr) ∘ .inl) id).map
            (algebraMap _ (ResField (D.chosenPlace i))) =
          inclMatrix _ arbitraryIndexEmbedding ∧
        (T.submatrix ((.inl ∘ .inr) ∘ .inr) id).map
            (algebraMap _ (ResField (D.chosenPlace i))) =
          inclMatrix _ arbitraryIndexEmbedding ∧
        (T.submatrix .inr id).map (algebraMap _ (ResField (D.chosenPlace i))) =
          inclMatrix _ (lValueData hq.hasLiftRank .one).descentPair.incl := by
  simp only [← Matrix.ext_iff, testColumn, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
    Function.comp_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, Sum.forall]
  exact ⟨fun ⟨⟨h0, h2, h3⟩, h1⟩ ↦ ⟨Matrix.ext_iff.mp h0, h2, h3, h1⟩,
    fun ⟨h0, h2, h3, h1⟩ ↦ ⟨⟨Matrix.ext_iff.mpr h0, h2, h3⟩, h1⟩⟩

open Ideal.Quotient LevelPlaces in
/-- For a main pair `p` and flat pairs `q₂`, `q₃`, `q` on the last three blocks of
`RankOneIndex p.z`, the datum `pointFormDatum` of the point form with `testColumn` and `twistRow`
modulo `lValueLevelModulus hp ϑ` factors as the product of the indicator of `x₀` on the `Fin 12`
block and `blockResidueDatum` on the three remaining blocks. -/
private lemma pointFormDatum_testColumn_eq_mul (hq : q.HasEmptyRow (Fin (2 * p.z - 20)))
    (hq₂ : q₂.HasEmptyRow (Fin 4)) (hq₃ : q₃.HasEmptyRow (Fin 4)) {j : ℕ}
    (hp : p.IsMainPair j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    (T : Matrix (RankOneIndex p.z) Unit (lValueLevelModulus hp ϑ).ResidueRing) :
    pointFormDatum (O := (lValueData hp.hasLiftRank ϑ).descentPair) (testColumn hq hp ϑ x₀)
        (twistRow p.z) (fun i ↦ T.map (levelResidueAt i)) =
      Pi.single (M := fun _ ↦ ℂ) x₀ 1
          ((T.submatrix (.inl ∘ .inl) id).map
            (Ideal.Quotient.factor (lValueLevelModulus_le_first hp ϑ))) *
        (blockResidueDatum hq₂ ϑ le_rfl (T.submatrix ((.inl ∘ .inr) ∘ .inl) id) *
          blockResidueDatum hq₃ .one (lValueLevelModulus_le_untwisted hp ϑ)
            (T.submatrix ((.inl ∘ .inr) ∘ .inr) id)) *
        blockResidueDatum hq .one (lValueLevelModulus_le_untwisted hp ϑ) (T.submatrix .inr id) := by
  classical
  have h_first := lValueLevelModulus_le_first hp ϑ
  have h_untwisted := lValueLevelModulus_le_untwisted hp ϑ
  let X : LValueData D.E (RankOneIndex p.z) := lValueData hp.hasLiftRank ϑ
  have h_not_chosen (i : (D.levelPlaces ϑ).TwistIndex) :
      ¬D.IsChosen ((D.levelPlaces ϑ).twistPlace i) :=
    (D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl i.property)).2.1
  have : IsEmpty (D.levelPlaces TameChar.one).TwistIndex := ⟨nofun⟩
  obtain ⟨T, rfl⟩ : ∃ T' : Matrix (RankOneIndex p.z) Unit (NumberField.RingOfIntegers D.E),
      T'.map (Ideal.Quotient.mk (lValueLevelModulus hp ϑ).ideal) = T :=
    mk_surjective.comp_left.comp_left T
  -- Both sides are the same product over the twist places under a condition, block by block.
  simp only [pointFormDatum, DescentPair.residueBlockDatum, blockResidueDatum, Pi.single_apply,
    twistRow, univ_eq_empty, Finset.prod_empty, mul_ite, mul_one, mul_zero, ite_mul,
    one_mul, zero_mul, ← ite_and]
  refine ite_congr ?_ (fun _ ↦ ?_) (fun _ ↦ rfl)
  · refine propext ?_
    rw [Modulus.matrix_eq_iff_map_modulusResidue_eq X.isConjApart_chosenPlace.injective
      X.ideal_levelModulus_one_false]
    have h_test_eq := map_levelResidueAt_eq_testColumn_iff hq hp ϑ x₀ T
    refine ⟨fun h ↦ ?_, fun ⟨h1, ⟨h3, h2⟩, h0⟩ i ↦ ?_⟩
    · exact ⟨fun i ↦ ((h_test_eq i).1 (h i)).2.2.2,
        ⟨fun i ↦ ((h_test_eq i).1 (h i)).2.2.1, fun i ↦ ((h_test_eq i).1 (h i)).2.1⟩,
        fun i ↦ ((h_test_eq i).1 (h i)).1⟩
    · exact (h_test_eq i).2 ⟨h0 i, h2 i, h3 i, h1 i⟩
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h_tw : ((T.map (Ideal.Quotient.mk (lValueLevelModulus hp ϑ).ideal)).map
          (levelResidueAt (.inr i))).submatrix
        (arbitraryIndexEmbedding.trans (.trans .inl (.trans .inr .inl))) id =
        ((((T.map (Ideal.Quotient.mk (lValueLevelModulus hp ϑ).ideal)).submatrix
          ((.inl ∘ .inr) ∘ .inl) id).map (Ideal.Quotient.factor le_rfl)).map
          (levelResidueAt (.inr i))).submatrix arbitraryIndexEmbedding id := by
      ext a b; rfl
    rw [h_tw]
    congr 1
    simp [tamePart_eq_one, h_not_chosen]
    rfl

/-- The point form at `diag (1, h₂, h₃, h₁)` with datum `testColumn` at the chosen places,
row `twistRow` at the twist places, and coefficient vector `c`. -/
noncomputable abbrev testPointForm (hq : q.HasEmptyRow (Fin (2 * p.z - 20))) {j : ℕ}
    (hp : p.IsMainPair j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    (c : WeylIndex (RankOneIndex p.z) (lValueData hp.hasLiftRank ϑ).descentPair.columnCount → ℤ)
    (h₂ h₃ : Gf D.E (Fin 4)) (h₁ : Gf D.E (Fin (2 * p.z - 20))) :
    (lValueData hp.hasLiftRank ϑ).descentPair.FormV :=
  pointForm (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))
    (testColumn_injective hq hp ϑ x₀) (twistRow p.z) ((↑) ∘ c)

open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- Seesaw factorisation at one point. Let `X` be the lift data of a main pair `p`, with point
`z = p.z`, at the twist `ϑ`; its `2 z` indices form blocks of sizes `12`, `4`, `4`, `2 z - 20`. Let
`q₂`, `q₃`, `q` be flat on the last three blocks; `q₂` is taken at `ϑ`, the other two at the trivial
character. Take the point form, supported on one class of `U(2 z)(𝔸_f)`, at the block diagonal point
`diag (1, h₂, h₃, h₁)`. Its datum is `testColumn` (`x₀` on the first block) at the chosen places and
reads the row `twistRow` of the second block at the places of the modulus of `ϑ`. Its vector `c` has
as polynomial `a` times the monomial `α` in the first block. If `χ` and the characters of the last
three blocks multiply to the character of `X`, then the inner product of the point form with the
theta kernel `X.kernelForm g`, for `g ∈ U(1)(𝔸_f)`, is `a` times a product of four theta kernels at
`g`, one for each block. The first, `modKernel`, belongs to `χ`, the indicator of `x₀` and `α`. -/
theorem inner_pointForm_kernelForm (hq : q.HasEmptyRow (Fin (2 * p.z - 20)))
    (hq₂ : q₂.HasEmptyRow (Fin 4)) (hq₃ : q₃.HasEmptyRow (Fin 4)) {j : ℕ}
    {α : NumberField.InfinitePlace D.E × Fin 12 × Unit →₀ ℕ} {χ : AutChar D.E}
    (hp : p.IsMainPair j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    {c : WeylIndex (RankOneIndex p.z) (lValueData hp.hasLiftRank ϑ).descentPair.columnCount → ℤ}
    {a : ℂ}
    (h_pol : (lValueData hp.hasLiftRank ϑ).descentPair.fockPoly (star ((↑) ∘ c)) =
      a • renameRowsCols (Function.Embedding.trans .inl .inl : Fin 12 ↪ RankOneIndex p.z) id
        (monomial α 1))
    (h_char : χ * ((lValueData hq₂.hasLiftRank ϑ).descentPair.charV *
        (lValueData hq₃.hasLiftRank .one).descentPair.charV) *
          (lValueData hq.hasLiftRank .one).descentPair.charV =
      (lValueData hp.hasLiftRank ϑ).descentPair.charV)
    (g : Gf D.E Unit) (h₁ : Gf D.E (Fin (2 * p.z - 20))) (h₂ h₃ : Gf D.E (Fin 4))
    (i₁ : WeylIndex (Fin (2 * p.z - 20)) (lValueData hq.hasLiftRank .one).descentPair.columnCount)
    (i₂ : WeylIndex (Fin 4) (lValueData hq₂.hasLiftRank ϑ).descentPair.columnCount)
    (i₃ : WeylIndex (Fin 4) (lValueData hq₃.hasLiftRank .one).descentPair.columnCount) :
    let X : LValueData D.E (RankOneIndex p.z) := lValueData hp.hasLiftRank ϑ
    let u : D.TameChar := TameChar.one
    innerSLFlip ℂ (X.kernelForm g)
        (testPointForm hq hp ϑ x₀ c h₂ h₃ h₁) =
      a * (modKernel (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 1 χ (X.levelModulus 1 false)
          (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1) *
        (lValueData hq₂.hasLiftRank ϑ).kernelForm g h₂ i₂ *
        (lValueData hq₃.hasLiftRank u).kernelForm g h₃ i₃ *
        (lValueData hq.hasLiftRank u).kernelForm g h₁ i₁) := by
  intro X u
  have h_no_twist : IsEmpty (D.levelPlaces u).TwistIndex := ⟨nofun⟩
  -- Read the data of the four blocks modulo the same `𝔪`.
  let 𝔪 : Modulus D.E := lValueLevelModulus hp ϑ
  have h_first : 𝔪.ideal ≤ (X.levelModulus 1 false).ideal := lValueLevelModulus_le_first hp ϑ
  have h_untwisted : 𝔪.ideal ≤ ((D.levelPlaces u).levelModulus 2).ideal :=
    lValueLevelModulus_le_untwisted hp ϑ
  -- The datum of the point form is the product of the data of the four blocks.
  have h_datum (T : Matrix (RankOneIndex p.z) Unit 𝔪.ResidueRing) :
      pointFormDatum (O := X.descentPair) (testColumn hq hp ϑ x₀) (twistRow p.z)
          (fun i ↦ T.map (levelResidueAt i)) =
        Pi.single (M := fun _ ↦ ℂ) x₀ 1
            ((T.submatrix (.inl ∘ .inl) id).map (Ideal.Quotient.factor h_first)) *
          (blockResidueDatum hq₂ ϑ le_rfl (T.submatrix ((.inl ∘ .inr) ∘ .inl) id) *
            blockResidueDatum hq₃ u h_untwisted (T.submatrix ((.inl ∘ .inr) ∘ .inr) id)) *
          blockResidueDatum hq u h_untwisted (T.submatrix .inr id) :=
    pointFormDatum_testColumn_eq_mul hq hq₂ hq₃ hp ϑ x₀ T
  rw [innerSLFlip_apply_apply, ← inner_conj_symm, ← X.normalizedDescent_eq_inner_kernelForm 1,
    normalizedDescent_pointForm, show X.descentPair.fockPoly (star ((↑) ∘ c)) = _ from h_pol,
    ← modKernelBilin_apply]
  rw [mul_assoc (modKernel ..), ← h_char, ← modKernel_factor h_first,
    kernelForm_eq_modKernelStdSpace_of_hasEmptyRow hq₂ ϑ (𝔪 := 𝔪) le_rfl,
    kernelForm_eq_modKernelStdSpace_of_hasEmptyRow hq₃ u h_untwisted,
    kernelForm_eq_modKernelStdSpace_of_hasEmptyRow hq u h_untwisted]
  -- Join the four kernels by the seesaw identity.
  simp_rw [← modKernelStdSpace_block (.refl _)]
  rw [Complex.conj_conj, map_smul, smul_eq_mul, modKernelBilin_apply]
  -- Close leftover goals only up to reducible unfolding, so the finite sums stay folded.
  congr! (postTransparency := .reducible) 3
  · simp [DescentPair.charW]
  · exact h_datum _
  · simp only [map_one, mul_one, rename_rename]
    rfl
  · rfl -- the block identity, which `congr!` now leaves open

open scoped Classical in
open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- Every form `y` of `(lValueData hp.hasLiftRank ϑ).descentPair` annihilated at a place `w`
(`New.DescentPair.IsAnnihilatedAt`) has vanishing period against the `U(2 p.z - 20)`-class sum of
`X₁.kernelForm g` paired with `testPointForm`. -/
private lemma stdClassSum_kernelForm_inner_testPointForm_eq_zero
    (hq : q.HasEmptyRow (Fin (2 * p.z - 20))) {j : ℕ} (hp : p.IsMainPair j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    {c : WeylIndex (RankOneIndex p.z) (lValueData hp.hasLiftRank ϑ).descentPair.columnCount → ℤ}
    (h_fix : ∀ {R : Type} [Field R] [CharZero R] {g : D.Φ → GL (RankOneIndex p.z) R},
      (∀ (τ : D.Φ) (a : Fin 12) (b : RankOneIndex p.z),
        (g τ).val b (.inl (.inl a)) = if b = .inl (.inl a) then 1 else 0) →
      weylRep (lValueData hp.hasLiftRank ϑ).descentPair.columnCount
        (lValueData hp.hasLiftRank ϑ).descentPair.detExp
        g *ᵥ ((↑) ∘ c) = (↑) ∘ c)
    (h₂ h₃ : Gf D.E (Fin 4)) {w : FinPlace D.E}
    {y : (lValueData hp.hasLiftRank ϑ).descentPair.FormV}
    (h_ann : (lValueData hp.hasLiftRank ϑ).descentPair.IsAnnihilatedAt w y)
    (g : Gf D.E Unit) :
    stdClassSum (lValueData hq.2 TameChar.one).descentPair.levelGroup (fun x ↦
      starRingEnd ℂ (gramForm 1 (evalForm x ((lValueData hq.2 TameChar.one).kernelForm g))) *
        innerSLFlip ℂ y (testPointForm hq hp ϑ x₀ c h₂ h₃ x)) = 0 := by
  let X : LValueData D.E (RankOneIndex p.z) := lValueData hp.hasLiftRank ϑ
  let u : D.TameChar := TameChar.one
  let X₁ : LValueData D.E (Fin (2 * p.z - 20)) := lValueData hq.2 u
  have h_not_chosen (i : X.TwistIndex) : ¬D.IsChosen (X.twistPlace i) :=
    (D.normQ_mem_and_notMem_of_mem_Q ϑ (.inl i.property)).2.1
  have h_large : 45 < 2 * p.z := by
    have hz_gt : D.m < p.z := hp.z_mem.1
    have hm : 10000 ≤ D.m := D.ten_thousand_le_m
    omega
  have h_no_twist : IsEmpty (D.levelPlaces u).TwistIndex := ⟨nofun⟩
  let e : Unit ↪ RankOneIndex p.z := twistRow p.z
  refine stdClassSum_period_eq_zero X.fitsParams_descentPair
    (by simpa [X, tamePart_eq_one, h_not_chosen] using! fun i ↦ ϑ.tamePart_ne_one _ i.property)
    h_ann (by simpa using by omega) (.refl _) (testColumn_injective hq hp ϑ x₀)
    (.toSpanSingleton _ _ ((↑) ∘ c) ∘ₛₗ (gramForm (κ := X₁.descentPair.columnCount)).flip 1)
    (fun g g' ζ hg ↦ ?_) (b := X₁.descentPair.charV) (𝔪 := X₁.levelModulus 2) ?_ (e' := e)
    (Ψ := fun T ↦ X₁.descentPair.residueBlockDatum fun i ↦ T.map (Rows.levelResidueAt i))
    (g := (1, g))
    (h₁ := U.blockSumOne (1, U.blockSumOne (h₂, h₃))) (one_mem _) (fun x ↦ ?_) rfl fun k hk ↦ ?_
  · -- equivariance: `g` fixes `c`, and `g'` acts trivially in weight zero
    suffices h_triv : gramForm ζ 1 = gramForm (conjWeylRep X₁.descentPair.columnCount 0 g' ζ) 1 by
      simp [conjWeylRep, X, h_fix, hg, Matrix.one_apply, h_triv]
    simp [conjWeylRep, weylRep, schur_eq_one, hq.1, X₁]
  · simp [places_levelModulus, X, X₁, u, levelPlaces, toAutChar_one_and_toTwist_one_and_Q_one]
  · -- in weight zero every coordinate of `kernelForm` is the same theta constant
    simp [X₁, kernelForm_of_rowLength_eq_zero, kernelVector, nablaBasis_eq_one, hq.1,
      _root_.funext_iff, gramForm_apply, ← apply_eq_evalForm, dot_mulVec_eq_sum_sum, ← mul_sum,
      ← sum_mul, DescentPair.charW, inner_smul_left]
    have h_block (a : Gf D.E (Fin 12 ⊕ Fin 4 ⊕ Fin 4)) :
        U.blockSumOne (a, x) = U.block (.refl _) (a, x) := rfl
    unfold testPointForm
    rw [h_block]
    ring
  · -- an element of the level fixes the unit column at the chosen places, hence both data
    have h_col (i : X₁.descentPair.ChosenIndex) :
        (stdLevel.reduceFamily X₁.descentPair.placeAt k (.inl i)).val * inclMatrix _
          X₁.descentPair.incl =
          inclMatrix _ X₁.descentPair.incl :=
      mem_stabilizer_col_iff.1 ((mem_levelOf.1 hk).2 (.inl i) ⟨⟩)
    refine ⟨?_, by simpa using (map_block_eq_blockGL (reduceAt w) _ 1 k).1, fun i ↦ ?_⟩
    · classical
      simp [X₁, DescentPair.residueBlockDatum, ↓Matrix.map_mul, ↓reductionGL_map_modulusResidue,
        inv_mul_eq_iff_eq_mul_of_invertible, univ_eq_empty, -Sum.elim_inl]
      intro T
      congr! 3
      exact h_col _
    · have h_blk := (map_block_eq_blockGL (reduceAt (X.placeAt (.inl i)))
        (Equiv.refl (RankOneIndex p.z)) (1 : stdLevel D.E (Fin 12 ⊕ Fin 4 ⊕ Fin 4)) k).2
      simp only [OneMemClass.coe_one] at h_blk
      have h_mat : (reindexGL (Equiv.refl (RankOneIndex p.z))
          (blockGL (stdLevel.map (Fin 12 ⊕ Fin 4 ⊕ Fin 4) (reduceAt (X.placeAt (.inl i))) 1,
            stdLevel.map (Fin (2 * p.z - 20)) (reduceAt (X.placeAt (.inl i))) k))).val =
          fromBlocks 1 0 0
            (stdLevel.map (Fin (2 * p.z - 20)) (reduceAt (X.placeAt (.inl i))) k).val := by
        rw [map_one]
        ext a b
        rfl
      have h_col_i : (stdLevel.map (Fin (2 * p.z - 20)) (reduceAt (D.chosenPlace i)) k).val *
          inclMatrix _ (lValueData hq.hasLiftRank .one).descentPair.incl =
          inclMatrix _ (lValueData hq.hasLiftRank .one).descentPair.incl :=
        h_col i
      simp only [inv_one, one_mul, mul_one, stdLevel.reduceAt]
      rw [h_blk, h_mat, testColumn, fromBlocks_mul_fromRows]
      simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add]
      exact congrArg (fromRows _) h_col_i

open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- Let `l` be a prime, `p` a main pair for `j` with point `z = p.z`, whose `2 z` indices form
blocks of sizes `12`, `4`, `4`, `2 z - 20`, and `ϑ` a twist. Let `q` be flat on the last block. Take
the point forms at the block diagonal points `diag (1, h₂, h₃, h₁)` of `U(2 z)(𝔸_f)` whose datum is
`testColumn` at the chosen places and reads the row `twistRow` of the second block at the twist
places. Let their integer vector `c` be fixed by `weylRep`, the representation of weight
`columnCount` twisted by the powers `detExp` of the determinant, at every family `g` over the
infinite places `D.Φ`, over a field of characteristic zero, whose columns in the first block are
those of the identity. Then their class sum `trivialLiftClassSum` over `h₁`, weighted by the values
of the untwisted lift of `q`, is a test form (`IsTestForm`): integral above `l` and orthogonal to
the false lifts, the forms in the kernel of the descent to `U(1)`, in the image of the mean over the
residue units at the chosen places, that the Hecke polynomial of a split place `w` at
`liftHeckeRoot w` kills. -/
theorem isTestForm_trivialLiftClassSum_pointForm {l : ℕ} [Fact l.Prime]
    (hq : q.HasEmptyRow (Fin (2 * p.z - 20))) {j : ℕ} (hp : p.IsMainPair j) (ϑ : D.Twist)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    {c : WeylIndex (RankOneIndex p.z) (lValueData hp.hasLiftRank ϑ).descentPair.columnCount → ℤ}
    (h_fix : ∀ {R : Type} [Field R] [CharZero R] {g : D.Φ → GL (RankOneIndex p.z) R},
      (∀ (τ : D.Φ) (a : Fin 12) (b : RankOneIndex p.z),
        (g τ).val b (.inl (.inl a)) = if b = .inl (.inl a) then 1 else 0) →
      weylRep (lValueData hp.hasLiftRank ϑ).descentPair.columnCount
        (lValueData hp.hasLiftRank ϑ).descentPair.detExp
        g *ᵥ ((↑) ∘ c) = (↑) ∘ c)
    (h₂ h₃ : Gf D.E (Fin 4)) :
    (lValueData hp.hasLiftRank ϑ).descentPair.IsTestForm l
      (trivialLiftClassSum hq .one (testPointForm hq hp ϑ x₀ c h₂ h₃)) := by
  let X : LValueData D.E (RankOneIndex p.z) := lValueData hp.hasLiftRank ϑ
  let u : D.TameChar := TameChar.one
  have hu : l.Coprime u.normQ := .prod_right nofun
  let F : Gf D.E (Fin (2 * p.z - 20)) → X.descentPair.FormV :=
    testPointForm hq hp ϑ x₀ c h₂ h₃
  change X.descentPair.IsTestForm l (trivialLiftClassSum hq u F)
  -- `F` is integral: the point is `1` on the first block, so it fixes the integral vector `c`.
  have h_int (v : PadicPlace l) (h₁ : Gf D.E (Fin (2 * p.z - 20))) :
      F h₁ ∈ LevelForm.integralForms v := by
    dsimp only [F, testPointForm]
    refine pointForm_mem_integralForms v ?_
    -- the coefficients are rational integers, and the point fixes them
    have h_cast : v.ιₚ ∘ (Int.cast ∘ c) = Int.cast ∘ c := funext fun i ↦ map_intCast v.ιₚ (c i)
    have h_col_fix :
        weylRep X.descentPair.columnCount X.descentPair.detExp
          (fun τ ↦ GeneralLinearGroup.map (adeleExtension (weightEmbedding v.ιₚ τ))
            (U.blockSumOne (U.blockSumOne (1, U.blockSumOne (h₂, h₃)), h₁))⁻¹.val) *ᵥ
          ((↑) ∘ c) = (↑) ∘ c :=
      h_fix fun τ a b ↦ by
        simp [← map_inv, U.sum]
        rcases b with ((b | b) | b) <;> simp [Matrix.one_apply]
    dsimp only [weylGauge]
    rw [h_cast, h_col_fix]
    simp [pi_norm_le_iff_of_nonneg, norm_intCast_le_one]
  refine ⟨fun v ↦ trivialLiftClassSum_mem hq hu (h_int v), fun w hw hS y hy ↦
    inner_eq_zero_symm.1 ?_⟩
  -- Pair the sum with a `y` in the image of the idempotent that the Hecke polynomial and the
  -- descent kill.
  -- Expanding `trivialLift` over `U(1)` gives a sum of periods, and these vanish.
  -- `y` is killed by the hyperplane sums, since a main pair is ramified at the chosen places
  have h_chosen (i : X.descentPair.ChosenIndex) :
      X.descentPair.tamePart (X.descentPair.chosenPlace i) ≠ 1 := by
    have h_place : D.IsChosen (X.descentPair.chosenPlace i) :=
      D.isChosen_levelPlaces_chosenPlace ϑ i
    simpa [X, ϑ.toTameChar.tamePart_eq_one_of_isChosen h_place] using (hp.isRamified _).2
      h_place
  have h_ann : X.descentPair.IsAnnihilatedAt w y :=
    .of_mem_falseLiftsAt (fun _ ↦ hyperplaneSumsAnnihilate_of_rank_one h_chosen)
      (fun _ _ h_theta ↦ h_theta) hy
  let X₁ : LValueData D.E (Fin (2 * p.z - 20)) := lValueData hq.2 u
  have h_period (g : Gf D.E Unit) :
      stdClassSum X₁.descentPair.levelGroup (fun x ↦
        starRingEnd ℂ (gramForm 1 (evalForm x (X₁.kernelForm g))) *
          innerSLFlip ℂ y (F x)) = 0 :=
    stdClassSum_kernelForm_inner_testPointForm_eq_zero hq hp ϑ x₀ h_fix h₂ h₃
      h_ann g
  -- Pull out the scalars and exchange the two class sums; the inner sums are the periods.
  let sc : ℂ := starRingEnd ℂ ((q.denomBound : ℂ) / u.normQ ^ (2 * p.z - 20 - 1)) *
    starRingEnd ℂ (q.denomBound : ℂ) *
    starRingEnd ℂ (P.vacuumScale D.towerExp ^ card (Fin (2 * p.z - 20)) *
      (star (D.piMBar : ℂ) * P.jetScale D.towerExp) ^ q.rowLengthSum)
  have h_eval (x : Gf D.E (Fin (2 * p.z - 20))) :
      innerSLFlip ℂ y (((q.denomBound : ℂ) / u.normQ ^ (2 * p.z - 20 - 1) *
          gramForm 1 ((q.denomBound : ℂ) • CriticalPair.trivialLift hq.hasLiftRank u x)) • F x) =
        sc * stdClassSum X₁.chosenLevel fun g ↦
          starRingEnd ℂ (gramForm 1 (evalForm x (X₁.kernelForm g))) * innerSLFlip ℂ y (F x) := by
    rw [ContinuousLinearMap.map_smulₛₗ, CriticalPair.trivialLift, apply_eq_evalForm, map_smul,
      LValueData.trivialLift, map_smul, map_smul, map_classSum (evalForm x),
      map_classSum (gramForm 1), smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      map_mul, map_classSum (starRingEnd ℂ), mul_assoc, mul_assoc, mul_assoc, classSum_mul,
      ← mul_assoc, ← mul_assoc]
  rw [← innerSLFlip_apply_apply, trivialLiftClassSum, map_nsmul,
    map_classSum (innerSLFlip ℂ y), nsmul_eq_mul]
  simp_rw [h_eval]
  rw [← mul_classSum, classSum_comm (K' := X₁.chosenLevel)]
  dsimp only [X₁] at h_period ⊢
  simp only [h_period]
  simp only [classSum, smul_zero, finsum_zero, mul_zero]

open MvPolynomial Ideal.Quotient Selmer Nat LevelPlaces in
/-- Seesaw factorisation. Let `l` be a prime with a chosen embedding `ℂ → ℂ_l`. Let `p` be a main
pair for `j` with point `z = p.z`, and let `X` be the lift data of `p` at the twist `ϑ`, with `l`
prime to `ϑ.normQ`. Let `q₂`, `q₃`, `q` have empty row on blocks of sizes `4`, `4` and `2 z - 20`:
`q₂` is taken at `ϑ`, the other two at the trivial character. Let the monomial `α` have degree
`X.rowLength τ` at each infinite place `τ`, and let `χ` and the characters of the three blocks
multiply to that of `X`. Then there is a test form `Ξ` on `U(2 z)` at `l`. Its inner product with
the theta kernel `X.kernelForm g`, for `g ∈ U(1)(𝔸_f)`, times
`N ^ 3 * vacuumScale ^ (2 z - 20 + 8)`, is `∏ (X.rowLength τ)! / α!` times the three numbers
`integralAlgebraicPart` and the theta kernel `modKernel` of `χ`, the indicator of `x₀` and `α`. Here
`integralAlgebraicPart` is `chosenGroupOrder * denomBound ^ 2 * ‖φ‖² / N(Q) ^ (2 z' - 1)` for the
normalised lift `φ` of a pair with point `z'` at a twist of norm `N(Q)`, `N` is the class sum of `1`
over `X.chosenLevel`, `vacuumScale` scales the vacuum vector of the Weil representation of rank one
to integral values, and `x₀` is read modulo `X.levelModulus 1 false`, the product of the chosen
places. -/
theorem exists_isTestForm_inner_kernelForm_eq {l : ℕ} [Fact l.Prime]
    (hq : q.HasEmptyRow (Fin (2 * p.z - 20))) (hq₂ : q₂.HasEmptyRow (Fin 4))
    (hq₃ : q₃.HasEmptyRow (Fin 4)) {j : ℕ}
    {α : NumberField.InfinitePlace D.E × Fin 12 × Unit →₀ ℕ} {χ : AutChar D.E} [PadicPlace l]
    (hp : p.IsMainPair j) (ϑ : D.Twist) (hl : l.Coprime ϑ.normQ)
    (x₀ : Matrix (Fin 12) Unit ((lValueData hp.hasLiftRank ϑ).levelModulus 1 false).ResidueRing)
    (hα : ∀ τ : NumberField.InfinitePlace D.E,
      ∑ i : Fin 12, α (τ, i, ()) = (lValueData hp.hasLiftRank ϑ).rowLength τ)
    (h_char : χ * ((lValueData hq₂.hasLiftRank ϑ).descentPair.charV *
        (lValueData hq₃.hasLiftRank .one).descentPair.charV) *
          (lValueData hq.hasLiftRank .one).descentPair.charV =
      (lValueData hp.hasLiftRank ϑ).descentPair.charV) :
    let X : LValueData D.E (RankOneIndex p.z) := lValueData hp.hasLiftRank ϑ
    let u : D.TameChar := TameChar.one
    ∃ Ξ : X.descentPair.FormV,
      -- the pairing with the kernel of `X` is a product over the four blocks
      (∀ g : Gf D.E Unit,
        inner ℂ Ξ (X.kernelForm g) *
            (stdClassSum X.chosenLevel 1 ^ 3 * P.vacuumScale D.towerExp ^ (2 * p.z - 20 + 8)) =
          (∏ τ : NumberField.InfinitePlace D.E, (X.rowLength τ)! : ℕ) /
            α.prod (fun _ (k : ℕ) ↦ (k ! : ℂ)) * q.integralAlgebraicPart hq.hasLiftRank u *
            q₃.integralAlgebraicPart hq₃.hasLiftRank u *
            q₂.integralAlgebraicPart hq₂.hasLiftRank ϑ *
            modKernel (stdSpace D.E Unit) (stdSpace D.E (Fin 12)) 1 χ (X.levelModulus 1 false)
              (Pi.single x₀ 1) (monomial α 1) (1, g) (1, 1)) ∧
      -- `Ξ` is an integral test form
      X.descentPair.IsTestForm l Ξ := by
  -- The form is the class sum, against the lifts of the last three blocks, of a point form `F`
  -- whose vector `c` reads the coefficient of the monomial `α` in the first block.
  intro X u
  have hu : l.Coprime u.normQ := .prod_right nofun
  obtain ⟨c, h_pol, h_fix⟩ := exists_int_weylRep_invariant_fockPoly_eq_smul_monomial X
    (.trans .inl .inl) hα
  let F (h₁ : Gf D.E (Fin (2 * p.z - 20))) (h₂ h₃ : Gf D.E (Fin 4)) : X.descentPair.FormV :=
    testPointForm hq hp ϑ x₀ c h₂ h₃ h₁
  -- The class sum over the last block is a test form, and the two outer class sums keep both
  -- integrality and orthogonality to the false lifts.
  have h_test (h₂ h₃ : Gf D.E (Fin 4)) :
      X.descentPair.IsTestForm l (trivialLiftClassSum hq u fun h₁ ↦ F h₁ h₂ h₃) :=
    isTestForm_trivialLiftClassSum_pointForm hq hp ϑ x₀ h_fix h₂ h₃
  refine ⟨trivialLiftClassSum hq₂ ϑ fun h₂ ↦ trivialLiftClassSum hq₃ u fun h₃ ↦
    trivialLiftClassSum hq u fun h₁ ↦ F h₁ h₂ h₃, fun g ↦ ?_,
    fun v ↦ trivialLiftClassSum_mem hq₂ hl fun h₂ ↦ trivialLiftClassSum_mem hq₃ hu fun h₃ ↦
      (h_test h₂ h₃).1 v,
    fun w hw hS ↦ (restrictScalars_mem embValRing ..).1 <|
      trivialLiftClassSum_mem hq₂ hl fun h₂ ↦ trivialLiftClassSum_mem hq₃ hu fun h₃ ↦
        (h_test h₂ h₃).2 w hw hS⟩
  -- Sum out the three blocks one after the other.
  refine .trans ?_ (smul_apply_trivialLiftClassSum hq₂ g fun h₂ i₂ ↦
    smul_apply_trivialLiftClassSum hq₃ g fun h₃ i₃ ↦
    smul_apply_trivialLiftClassSum hq g fun h₁ i₁ ↦
      inner_pointForm_kernelForm hq hq₂ hq₃ hp ϑ x₀ h_pol h_char g h₁ h₂ h₃ i₁ i₂ i₃)
  have h_lvl {m' : ℕ} {q' : D.CriticalPair} (h' : q'.HasLiftRank (Fin m')) (χ' : D.TameChar) :
      (lValueData h' χ').chosenLevel = D.chosenLevel := rfl
  have h_X_lvl : X.chosenLevel = D.chosenLevel := rfl
  simp only [smul_apply, innerSLFlip_apply_apply, smul_eq_mul, h_lvl, h_X_lvl]
  ring

end Seesaw

end New.Data
