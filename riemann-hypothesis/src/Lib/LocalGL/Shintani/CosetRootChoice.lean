module

public import Mathlib.GroupTheory.SemidirectProduct
public import Lib.General.Groups.CharacterTheory
import Lib.GaloisRep.Hilbert90.TameActions
import TauCeti.RepresentationTheory.CharacterTable.InvariantExtension
public import TauCeti.GroupTheory.SemidirectProduct

/-!
# Root choices in a coset, induction, and extension of invariant characters

This file treats descent of class functions along a coset, as in Shintani descent. Given
`π : E →* Γ`, `σ ∈ Γ` and `j : G → E`, it defines root choices over `σ`. It defines the induction
`New.induceClassFn` of class functions and proves Frobenius reciprocity for it. It proves that
descent keeps inner products and commutes with induction. It also proves the following for a
`Γ`-invariant irreducible character `Y` of `G` and a virtual character `Φ` of `G ⋊ Γ` with
|Γ|⟨Φ,Φ⟩ = ⟨Φ|G,Φ|G⟩+|Γ|−1 and ⟨Y,Φ|G⟩ = 1+|Γ|m for some m ∈ ℤ. Under these conditions, the
function equal to `Y` on `G` and to `Φ` off `G` is an irreducible character of `G ⋊ Γ`
(`New.IsIrreducibleChar.extend_semidirect`). Here `New.classInner` is the mean of `conj f * h`,
and `New.virtualChars` is the span of the characters.

## Main definitions and results

* `New.DescendsOnCoset`: the function `h` on `E` descends to `f` on `G` over the coset of `σ`:
  `h s = f γ` for every `s : E` with `π s = σ` and every `γ : G` with `s ^ orderOf σ = j γ`.
* `New.IsRootChoice`, `New.exists_isRootChoice`: a conjugation-equivariant choice, for each `γ`, of
  a root `r γ` over `σ` with `r γ ^ orderOf σ = j γ`, and its existence for the units of an algebra
  over a finite field with a semilinear Galois action.
* `New.IsRootChoice.exists_conj_eq_of_map_eq`, `New.IsRootChoice.index_mul_finMean_eq_classInner`:
  the roots meet every class over `σ`, and descent keeps inner products.
* `New.IsRootChoice.descendsOnCoset_comp`: a function `g` invariant under the kernel of `π` descends
  to `g ∘ r`.
* `New.classInner_induceClassFn_of_surjective`: Frobenius reciprocity for `New.induceClassFn` when
  `π ∘ ρ` is onto.
* `New.DescendsOnCoset.induce`: descent commutes with induction.

Notions from other files:
* `New.IsIrreducibleChar`: `f` is the character of a simple finite-dimensional complex
  representation.

## Relation to the literature

Known; see `Lib.LocalGL.Shintani.LiftingGreenCharacters` and `Lib.LocalGL.Green.CuspidalFunctions`
for sources.
-/

@[expose] public section

namespace New

section CosetRoots

open Finset Function Subgroup ComplexConjugate SemidirectProduct AddMonoidAlgebra
  ZMod

attribute [local instance low] Fintype.ofFinite

variable {E E' Γ G G' : Type*} [Group E] [Group E'] [Group Γ] [Group G] [Group G'] [Finite E]
  [Finite E'] [Finite G] [Finite G'] (π : E →* Γ) (σ : Γ)

/-- The function `h` on `E` descends to `f` on `G` over the coset of `σ`: `h s = f γ` for every
`s : E` with `π s = σ` and every `γ : G` with `s ^ orderOf σ = j γ`. -/
def DescendsOnCoset (j : G → E) (h : E → ℂ) (f : G → ℂ) : Prop :=
  ∀ (s : E) (γ : G), π s = σ → s ^ orderOf σ = j γ → h s = f γ

open scoped Classical in
/-- The number of x in the kernel of π with xtx⁻¹ = s, as a complex number. -/
noncomputable def conjCount (s t : E) : ℂ :=
  ∑ x : E, if π x = 1 ∧ x * t * x⁻¹ = s then (1 : ℂ) else 0

/-- Induction of f along ρ over Γ: at s, the index of ker(π∘ρ) times the mean over t ∈ E' of
f(t)·#{x ∈ ker π : xρ(t)x⁻¹ = s}. -/
noncomputable def induceClassFn (ρ : E' →* E) (f : E' → ℂ) (s : E) : ℂ :=
  (π.comp ρ).ker.index * classInner (conjCount π s ∘ ρ) f

/-- j is injective and r(γ) is a conjugation-equivariant (ord σ)-th root of j(γ) over σ, such
that any x ∈ ker π conjugating one r(δ) to an r(γ) lies in j(G). -/
@[local grind]
structure IsRootChoice (j : G →* E) (r : G → E) where
  /-- The homomorphism `j` is injective. -/
  injective : Injective j
  /-- `r γ` lies over `σ`. -/
  map_apply (γ : G) : π (r γ) = σ
  /-- The power of `r γ` by the order of `σ` is `j γ`. -/
  pow_orderOf (γ : G) : r γ ^ orderOf σ = j γ
  /-- The choice of roots is equivariant for conjugation by `G`. -/
  map_conj (v γ : G) : r (v * γ * v⁻¹) = j v * r γ * (j v)⁻¹
  /-- An element of the kernel of `π` that conjugates a chosen root to a chosen root lies in the
  image of `j`. -/
  mem_range_of_conj (x : E) (γ δ : G) : π x = 1 → x * r δ * x⁻¹ = r γ → x ∈ j.range

variable {π σ} {j : G →* E} {r : G → E} {ρ : E' →* E} {h : E' → ℂ} {g : E → ℂ} {α : Γ →* MulAut G}
  {Y : G → ℂ}

/-! ### Induction of class functions -/

/-- Conjugating `s` by `y` and `t` by `u`, where `u` and `y` have the same image under `π`, does not
change the number of elements of the kernel of `π` that conjugate `t` to `s`. -/
lemma conjCount_conj {u y : E} (h_eq : π u = π y) (s t : E) :
    conjCount π (y * s * y⁻¹) (u * t * u⁻¹) = conjCount π s t := by
  classical
  -- The substitution `x ↦ y * x * u⁻¹` preserves the kernel of `π` and matches the conjugators.
  unfold conjCount
  refine (Fintype.sum_equiv ((Equiv.mulRight u⁻¹).trans (Equiv.mulLeft y)) _ _ fun x ↦ ?_).symm
  have h_ker : π (y * (x * u⁻¹)) = 1 ↔ π x = 1 := by simp [h_eq, ← mul_assoc]
  -- both sides are the same conjugation equation, moved by `y`
  have h_conj : y * (x * u⁻¹) * (u * t * u⁻¹) * (y * (x * u⁻¹))⁻¹ = y * s * y⁻¹ ↔
      x * t * x⁻¹ = s := by
    rw [show y * (x * u⁻¹) * (u * t * u⁻¹) * (y * (x * u⁻¹))⁻¹ = y * (x * t * x⁻¹) * y⁻¹ by group,
      mul_left_inj, mul_right_inj]
  simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight, h_ker, h_conj]

/-- Frobenius reciprocity for `induceClassFn`: let `ρ : E' →* E` with `π ∘ ρ` onto `Γ`, `h` a
function on `E'`, and `χ` a class function on `E`. Then the inner product of `χ` with the induction
of `h` equals the inner product of `χ ∘ ρ` with `h`. Here `induceClassFn π ρ h` at `s` is the index
of ker(π∘ρ) times the mean over t ∈ E' of h(t)·#{x ∈ ker π : xρ(t)x⁻¹ = s}. -/
lemma classInner_induceClassFn_of_surjective (h_surj : Surjective (π.comp ρ)) {χ : E → ℂ}
    (hχ : IsClassFunction χ) : classInner χ (induceClassFn π ρ h) = classInner (χ ∘ ρ) h := by
  classical
  -- The sum over `s` of `conj (χ s) * conjCount π s t` is `#π.ker * conj (χ t)`, and both `π.ker`
  -- and `(π.comp ρ).ker` have index `#Γ`, so the factors `#Γ * #π.ker = #E` cancel.
  have h_index : (π.comp ρ).ker.index = π.ker.index := by
    rw [index_ker, index_ker, MonoidHom.range_eq_top.mpr h_surj,
      MonoidHom.range_eq_top.mpr (h_surj.of_comp (f := π))]
  have h_count_sum (t : E) :
      ∑ s : E, conj (χ s) * conjCount π s t = Nat.card π.ker * conj (χ t) := by
    -- exchange the sums; the conjugate `x * t * x⁻¹` has the same value of `χ` as `t`
    simp only [conjCount, mul_sum, mul_ite, mul_one, mul_zero]
    rw [sum_comm]
    simp [ite_and, hχ, ← sum_filter, Fintype.card_subtype]
  have h_conj_count (s t : E) : conj (conjCount π s t) = conjCount π s t := by
    simp [conjCount]
  have h_kernel (t : E) :
      (π.ker.index : ℂ) * finMean (fun s : E ↦ conj (χ s) * conjCount π s t) = conj (χ t) := by
    rw [finMean, finsum_eq_sum_of_fintype, h_count_sum, ← mul_div_assoc, ← mul_assoc,
      ← Nat.cast_mul, π.ker.index_mul_card,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  have h_weight (s : E) : conj (χ s) * induceClassFn π ρ h s =
      finMean (fun t : E' ↦ (h t * π.ker.index) * (conj (χ s) * conjCount π s (ρ t))) := by
    simp only [induceClassFn, h_index, classInner, comp_apply, h_conj_count, ← finMean_const_mul]
    congr 1
    ext t
    ac_rfl
  calc
    _ = finMean (fun p : E × E' ↦ (h p.2 * π.ker.index) *
        (conj (χ p.1) * conjCount π p.1 (ρ p.2))) := by
      simp only [classInner, h_weight, finMean_prod]
    _ = finMean (fun p : E' × E ↦ (h p.1 * π.ker.index) *
        (conj (χ p.2) * conjCount π p.2 (ρ p.1))) := finMean_equiv (Equiv.prodComm E' E) fun _ ↦ rfl
    _ = _ := by
      simp only [classInner, finMean_prod, finMean_const_mul, mul_assoc, h_kernel, comp_apply]
      simp only [mul_comm]

/-- Let `π ∘ ρ` be onto. If `h` is a `Z`-linear combination of characters of `E'`, then so is its
induction `induceClassFn π ρ h` to `E`. -/
lemma induceClassFn_mem_virtualChars {Z : Type*} [CommSemiring Z] [Algebra Z ℂ]
    (h_surj : Surjective (π.comp ρ)) (h_virtual : h ∈ virtualChars Z E') :
    induceClassFn π ρ h ∈ virtualChars Z E := by
  -- `induceClassFn π ρ h` is a class function: conjugation by `y` is matched by conjugation by an
  -- element `u` of `E'` with the same image in `Γ`.
  have h_class (s y : E) : induceClassFn π ρ h (y * s * y⁻¹) = induceClassFn π ρ h s := by
    obtain ⟨u, hu⟩ : ∃ u : E', π (ρ u) = π y := h_surj (π y)
    have h_term (t : E') :
        conj (conjCount π (y * s * y⁻¹) (ρ (MulAut.conj u t))) * h (MulAut.conj u t) =
          conj (conjCount π s (ρ t)) * h t := by
      simp [conjCount_conj hu, isClassFunction_of_mem_virtualChars h_virtual]
    unfold induceClassFn classInner
    congr 1
    exact finMean_equiv (MulAut.conj u) h_term
  -- a class function whose pairings with all characters come from `Z` is a `Z`-combination of them
  refine IsClassFunction.mem_virtualChars h_class fun (χ : E → ℂ) (hχ : IsChar χ) ↦ ?_
  -- Frobenius reciprocity moves the pairing to `E'`, where `h` is a `Z`-combination of characters
  rw [classInner_induceClassFn_of_surjective h_surj hχ.isClassFunction]
  exact (hχ.comp ρ).exists_classInner_eq h_virtual

/-! ### Semidirect products: existence of roots, extension of characters -/

/-- In the group algebra `k'[C]` of a finite commutative additive group `C` over a finite field
extension `k'/k`, every basis element `single c 1` is the twisted norm of length `orderOf σ` of a
unit under the coefficient action of `σ ∈ Gal(k'/k)`. -/
private lemma exists_twistedNorm_eq_single {k k' C : Type*} [Field k] [Field k'] [Algebra k k']
    [Finite k'] [AddCommGroup C] [Finite C] (σ : Gal(k'/k)) (c : C) :
    ∃ z : k'[C]ˣ,
      (↑((Units.map (mapAlgAut k C σ).toRingHom.toMonoidHom).twistedNorm (orderOf σ) z) : k'[C]) =
        single c (1 : k') := by
  let s : k'[C] →+* k'[C] := (mapAlgAut k C σ).toRingHom
  have h_tame : TauCeti.TameHilbert90.IsTameAtLevel s (orderOf σ) (algebraMap k' k'[C] 1) := by
    have h_semi : Semiconj (algebraMap k' k'[C]) σ s := by simp [s, Semiconj]
    refine (σ.isTameAtLevel_orderOf (isOfFinOrder_of_finite σ)).of_semiconj (algebraMap k' k'[C])
      (RingHom.ext fun x ↦ (h_semi x).symm) ?_
    -- `mapAlgAut_apply` is left out: it turns `s` into `mapAlgEquiv k C σ`, whose power simp
    -- does not evaluate
    ext <;> simp [s, ← AlgEquiv.coe_pow, ← map_pow, -mapAlgAut_apply]
  -- `IsTameAtLevel.exists_prod_range_pow_apply_eq`: a σ-fixed unit of the finite ring `k'[C]` is
  -- the norm of a unit
  obtain ⟨z, -, -, hz_norm⟩ := h_tame.exists_prod_range_pow_apply_eq
    (.inl (Module.finite_of_finite k'))
    ((of k' C).toHomUnits (.ofAdd c)).isUnit (by simp [s]) (one_dvd _)
  refine ⟨z, ?_⟩
  let sU := Units.map s.toMonoidHom
  have h := (Units.coeHom _).map_twistedNorm (τ := sU) (τ' := s.toMonoidHom)
    (fun _ ↦ rfl) (orderOf σ) z
  calc
    _ = (s : k'[C] →* k'[C]).twistedNorm (orderOf σ) (z : k'[C]) := h
    _ = ∏ i ∈ range (orderOf σ), (s ^ i) (z : k'[C]) :=
      MonoidHom.twistedNorm_ringHom_eq_prod_pow s _ _
    _ = _ := hz_norm.trans (by simp only [MonoidHom.coe_toHomUnits, of_apply, toAdd_ofAdd])

/-- Let `S` be an algebra over the finite field `k'`, let `σ ∈ Gal(k'/k)` act on `Sˣ` through a
`σ`-semilinear ring endomorphism `τ`, and let `j` embed the finite group `G` onto the units fixed by
`σ`. Then there is `r : G → Sˣ ⋊ Gal(k'/k)` such that (a) `r` is a root choice: each `r γ` lies over
`σ`, is an `(ord σ)`-th root of `j γ` and is compatible with conjugation, and any unit conjugating
some `r δ` to some `r γ` lies in `j(G)`; and (b) the unit part of `r γ` lies in every
`k'`-subalgebra that contains `j γ`. -/
theorem exists_isRootChoice {k k' S : Type*} [Field k] [Field k'] [Algebra k k'] [Ring S]
    [Finite k'] [Algebra k' S] {β : Gal(k'/k) →* MulAut Sˣ} {σ : Gal(k'/k)} (τ : S →+* S)
    (hβ : ∀ u : Sˣ, β σ u = τ u) (hτ : Semiconj (algebraMap k' S) σ τ) {j : G →* Sˣ}
    (hj : Injective j) (h_range : ∀ u : Sˣ, u ∈ j.range ↔ β σ u = u) :
    ∃ r : G → Sˣ ⋊[β] Gal(k'/k),
      -- (a)
      IsRootChoice rightHom σ (inl.comp j) r ∧
      -- (b)
      ∀ (B : Subalgebra k' S) (γ : G), ↑(j γ) ∈ B → ↑(r γ).left ∈ B := by
  -- Let R = k'[C], with C cyclic of order |G| and σ acting on the coefficients. A generator of C
  -- is the norm of a unit z of R. Evaluate the generator at j γ and put r γ = (z(γ), σ).
  let C : Type := ZMod (Nat.card G)
  let s : k'[C] →+* k'[C] := (mapAlgAut k C σ).toRingHom
  -- the evaluation map R → S that sends the generator to j γ; it turns σ on R into τ on S
  let ev (γ : G) : k'[C] →ₐ[k'] S := lift k' S C
    ⟨⟨fun c : Multiplicative C ↦ j (γ ^ c.toAdd.val), by simp⟩, by simp [C, val_add, pow_add]⟩
  have h_fix (γ : G) : β σ (j γ) = j γ := (h_range (j γ)).mp ⟨γ, rfl⟩
  have h_ev (γ : G) (z : k'[C]) : τ (ev γ z) = ev γ (s z) := by
    induction z using induction_linear with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | single c x =>
      have hs_single : s (single c x) = single c (σ x) := by simp [s]
      rw [hs_single]
      simp only [ev, lift_single, MonoidHom.coe_mk, OneHom.coe_mk, Algebra.smul_def,
        map_mul, hτ.eq, ← hβ, h_fix]
  -- The twisted norm of z is the generator of the cyclic group algebra.
  let sU := Units.map s.toMonoidHom
  obtain ⟨z, h_norm⟩ := exists_twistedNorm_eq_single σ (1 : C)
  -- Evaluation commutes with the action, so it carries this norm to j γ.
  have h_root (γ : G) : (⟨z.map ↑(ev γ), σ⟩ : Sˣ ⋊[β] Gal(k'/k)) ^ orderOf σ = inl (j γ) := by
    let ψ := Units.map (ev γ).toMonoidHom
    have hψ (u : k'[C]ˣ) : ψ (sU u) = (β σ).toMonoidHom (ψ u) :=
      Units.ext ((h_ev γ u).symm.trans (hβ (ψ u)).symm)
    rw [mk_eq_inl_mul_inr, TauCeti.inl_mul_inr_pow, pow_orderOf_eq_one, map_one, mul_one]
    apply congrArg inl
    change (β σ).toMonoidHom.twistedNorm (orderOf σ) (ψ z) = j γ
    rw [← MonoidHom.map_twistedNorm ψ hψ]
    apply Units.ext
    change ev γ (↑(sU.twistedNorm (orderOf σ) z) : k'[C]) = ↑(j γ)
    rw [h_norm]
    simp only [ev, lift_single, one_smul, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      val_one_eq_one_mod, pow_mod_natCard, pow_one]
  -- z(γ) is a polynomial in j γ, so it follows conjugation
  have h_conj {γ : G} (δ : G) (u : Sˣ) (h_eq : j γ = u * j δ * u⁻¹) :
      z.map ↑(ev γ) = u * z.map ↑(ev δ) * u⁻¹ := by
    simp [Units.ext_iff, ev, AddMonoidAlgebra.lift_apply, Finsupp.sum, h_eq, u.conj_pow, mul_sum,
      sum_mul]
  refine ⟨fun γ ↦ ⟨z.map ↑(ev γ), σ⟩,
    ⟨inl_injective.comp hj, fun γ ↦ rfl, h_root, fun v γ ↦ ?_, ?_⟩, fun B γ hγ ↦ ?_⟩
  · ext <;> simp [(h_range _).1, h_conj γ (j v)]
  · -- if u conjugates r δ to r γ, it conjugates j δ to j γ (take powers) and so z(δ) to z(γ);
    -- comparing with u z(δ) σ(u)⁻¹ = z(γ) gives σ(u) = u
    rintro ⟨u, _⟩ γ δ rfl h_conj_root
    have h_j : j γ = u * j δ * u⁻¹ := by
      -- `mk_eq_inl_mul_inr` is left out: it splits `r γ` into `inl _ * inr σ`, and the power of
      -- that product is not reduced
      simpa [h_root, -mk_eq_inl_mul_inr] using
        congrArg (fun x ↦ (x ^ orderOf σ).left) h_conj_root.symm
    have h_fixed : β σ u = u := by
      simpa [h_conj δ u h_j] using congrArg SemidirectProduct.left h_conj_root
    obtain ⟨a, ha⟩ : ∃ a : G, j a = u := (h_range u).mpr h_fixed
    exact ⟨a, congrArg inl ha⟩
  · simp [ev, AddMonoidAlgebra.lift_apply, Finsupp.sum, sum_mem, B.smul_mem, pow_mem hγ]

open scoped Classical in
/-- On a semidirect product `G ⋊ Γ`, take the function equal to `u` on `G` and to `w` off `G`. Its
mean is the mean of `w` plus the difference of the means of `u` and `w` over `G`, divided by
`|Γ|`. -/
@[simp]
lemma finMean_ite [Finite Γ] (u w : G ⋊[α] Γ → ℂ) :
    finMean (fun x : G ⋊[α] Γ ↦ if x.right = 1 then u x else w x) =
      finMean w +
        (finMean (fun g : G ↦ u (inl g)) - finMean (fun g : G ↦ w (inl g))) / Nat.card Γ := by
  -- The difference of the two sums is carried by the copy of G, and |G ⋊ Γ| = |G| |Γ|. The mean
  -- over `G ⋊ Γ` is moved to `G × Γ` (`↓`) before `finMean` is unfolded.
  simp [↓finMean_equiv equivProd.symm, finMean, ite_sub, ← sub_eq_iff_eq_add', ← sum_sub_distrib,
    field, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  rfl

/-- On virtual characters over `ℂ`, `TauCeti.ClassFunction.characterPairing` equals `classInner`. -/
private lemma characterPairing_eq_classInner {H : Type*} [Group H] [Fintype H]
    (f₁ f₂ : TauCeti.ClassFunction ℂ H)
    (hf₁ : (f₁ : H → ℂ) ∈ TauCeti.virtualCharacters ℂ H) :
    TauCeti.ClassFunction.characterPairing f₁ f₂ = classInner f₁.val f₂.val := by
  rw [TauCeti.ClassFunction.characterPairing_apply, classInner, finMean_eq, div_eq_inv_mul,
    Nat.card_eq_fintype_card]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv H) _ _ fun g ↦ by
    simp [TauCeti.conj_apply_of_mem_virtualCharacters hf₁]

open scoped Classical in
/-- Let Y be a Γ-invariant irreducible character of G, Φ a virtual character of G⋊Γ with
|Γ|⟨Φ,Φ⟩ = ⟨Φ|G,Φ|G⟩+|Γ|−1 and ⟨Y,Φ|G⟩ = 1+|Γ|m, m ∈ ℤ. Then the function equal to Y on G
and Φ off G is an irreducible character of G⋊Γ. -/
lemma IsIrreducibleChar.extend_semidirect [Finite Γ] (hY : IsIrreducibleChar Y)
    (h_stable : ∀ (σ : Γ) (g : G), Y (α σ g) = Y g)
    {Φ : G ⋊[α] Γ → ℂ} (hΦ : Φ ∈ virtualChars ℤ (G ⋊[α] Γ))
    (h_self : Nat.card Γ * classInner Φ Φ = classInner (Φ ∘ inl) (Φ ∘ inl) + (Nat.card Γ - 1))
    (m : ℤ) (h_pair : classInner Y (Φ ∘ inl) = 1 + Nat.card Γ * m) :
    IsIrreducibleChar fun x : G ⋊[α] Γ ↦ if x.right = 1 then Y x.left else Φ x := by
  -- Translate `Y` and `Φ` into Tau Ceti's `ClassFunction` and virtual-character API.
  have hY_mem : Y ∈ TauCeti.irreducibleCharacters ℂ G := by
    obtain ⟨V, hV, rfl⟩ := hY
    have : Representation.IsIrreducible V.ρ := (FDRep.simple_iff_isIrreducible V).1 hV
    exact TauCeti.character_mem_irreducibleCharacters V.ρ
  have hΦ_mem : Φ ∈ TauCeti.virtualCharacters ℂ (G ⋊[α] Γ) := by
    -- Both definitions generate virtual characters from the genuine characters over `ℤ`.
    have h_span : Submodule.span ℤ {f : (G ⋊[α] Γ) → ℂ | IsChar f} ≤
        (TauCeti.virtualCharacters ℂ (G ⋊[α] Γ)).toIntSubmodule := by
      apply Submodule.span_le.mpr
      rintro _ ⟨V, rfl⟩
      exact TauCeti.character_mem_virtualCharacters V
    exact h_span hΦ
  let Y' : TauCeti.ClassFunction ℂ G :=
    ⟨Y, TauCeti.ClassFunction.mem_iff.2 hY.isChar.isClassFunction⟩
  let Θ : TauCeti.ClassFunction ℂ (G ⋊[α] Γ) :=
    ⟨Φ, TauCeti.ClassFunction.mem_iff.2 (isClassFunction_of_mem_virtualChars hΦ)⟩
  have hΘ_comap : (TauCeti.ClassFunction.comap inl Θ).val = Φ ∘ inl :=
    funext (TauCeti.ClassFunction.comap_apply inl Θ)
  have h_ext := TauCeti.mem_irreducibleCharacters_semidirectProduct_of_comp_inl_eq (Y := Y')
    hY_mem (fun s ↦ funext (h_stable s)) (Θ := Θ) hΦ_mem
    (by
      rw [characterPairing_eq_classInner Θ Θ hΦ_mem,
        characterPairing_eq_classInner _ _
          (TauCeti.ClassFunction.comap_mem_virtualCharacters inl hΦ_mem),
        hΘ_comap, add_sub_assoc]
      exact h_self)
    (m := m)
    (by
      rw [characterPairing_eq_classInner Y' _
        (TauCeti.irreducibleCharacters_subset_virtualCharacters hY_mem), hΘ_comap]
      exact h_pair)
    (χ := fun x : G ⋊[α] Γ ↦ if x.right = 1 then Y x.left else Φ x)
    (funext fun g ↦ by simp [Y']) (fun x hx ↦ ite_eq_right hx)
  -- Unpack Tau Ceti's irreducible character into an `FDRep` witness.
  obtain ⟨n, ρ, hρ, hchar⟩ := TauCeti.mem_irreducibleCharacters_iff.1 h_ext
  exact ⟨FDRep.of ρ, (FDRep.simple_iff_isIrreducible _).2 ((FDRep.of_ρ' ρ).symm ▸ hρ),
    funext fun x ↦ by rw [FDRep.character, FDRep.of_ρ']; exact congrFun hchar x⟩

namespace IsRootChoice

variable (R : IsRootChoice π σ j r)

include R

omit [Finite E] [Finite G] in
lemma apply_emb_eq_one (γ : G) : π (j γ) = 1 := by
  rw [← R.pow_orderOf γ, map_pow, R.map_apply, pow_orderOf_eq_one]

/-- For a choice of roots `r`, the image of `j` in the kernel of `π`. -/
private abbrev rangeInKer : Subgroup π.ker :=
  (j.codRestrict π.ker R.apply_emb_eq_one).range

/-- For a choice of roots `r`, the map `(x, γ) ↦ x r(γ) x⁻¹` from `(ker π ⧸ j(G)) × G` to the coset
of `σ`, with `x` the chosen representative of its class. -/
private noncomputable def conjRoot (z : (π.ker ⧸ R.rangeInKer) × G) : π ⁻¹' {σ} :=
  ⟨(z.fst.out : E) * r z.snd * (z.fst.out : E)⁻¹, by
    simp [π.mem_ker.mp z.fst.out.property, R.map_apply]⟩

omit [Finite E] [Finite G] in
/-- Equal chosen roots have equal powers in the injective image of `j`. -/
private lemma root_injective : Injective r :=
  fun a b h ↦ R.injective (by rw [← R.pow_orderOf a, ← R.pow_orderOf b, h])

omit [Finite E] [Finite G] in
/-- For a choice of roots, the coset of `σ` has as many elements as the kernel of `π`. -/
private lemma card_preimage_eq :
    Nat.card (π ⁻¹' {σ}) = Nat.card π.ker := by
  rw [← R.map_apply 1]
  exact Nat.card_congr (π.fiberEquivKer _)

omit [Finite E] [Finite G] in
/-- For a choice of roots, `IsRootChoice.conjRoot` is injective: conjugate roots differ by an
element of `R.rangeInKer` by `IsRootChoice.mem_range_of_conj`, and equal roots determine equal
elements of `G`. -/
private lemma injective_conjRoot : Injective R.conjRoot := by
  have h_ker (x : π.ker) : π x = 1 := π.mem_ker.mp x.property
  rintro ⟨y, δ⟩ ⟨x, γ⟩ hc
  have h_val : (R.conjRoot (x, γ) : E) = R.conjRoot (y, δ) := congrArg Subtype.val hc.symm
  have h_conj : (y.out⁻¹ * x.out : π.ker) * r γ * ((y.out⁻¹ * x.out : π.ker) : E)⁻¹ = r δ := by
    simpa [IsRootChoice.conjRoot, mul_assoc] using
      congrArg (fun t : E ↦ (y.out : E)⁻¹ * t * y.out) h_val
  obtain ⟨a, ha⟩ : ∃ a : G, j a = (y.out⁻¹ * x.out : π.ker) :=
    R.mem_range_of_conj (y.out⁻¹ * x.out : π.ker) δ γ (h_ker _) h_conj
  have h_coset : y.out⁻¹ * x.out ∈ R.rangeInKer := ⟨a, Subtype.ext ha⟩
  obtain rfl : y = x := y.out_equiv_out.mp (QuotientGroup.leftRel_apply.mpr h_coset)
  have h_root : r δ = r γ := by simpa [IsRootChoice.conjRoot] using hc
  rw [R.root_injective h_root]

omit [Finite G] in
/-- For a choice of roots, `IsRootChoice.conjRoot` is a bijection onto the coset of `σ`: it is
injective by `IsRootChoice.injective_conjRoot`, and both sides have `|ker π|` elements. -/
private lemma bijective_conjRoot : Bijective R.conjRoot := by
  let : Finite G := Finite.of_injective _ R.injective
  have h_card_le : Nat.card (π ⁻¹' {σ}) ≤ Nat.card ((π.ker ⧸ R.rangeInKer) × G) := by
    rw [R.card_preimage_eq, ← R.rangeInKer.index_mul_card, Nat.card_prod]
    exact mul_le_mul_right (Finite.card_range_le _) _
  exact R.injective_conjRoot.bijective_of_nat_card_le h_card_le

omit [Finite G] in
/-- For a choice of roots `r`, every element `s` of `E` over `σ` is conjugate to some `r γ` by an
element of the kernel of `π`. -/
lemma exists_conj_eq_of_map_eq {s : E} (hs : π s = σ) :
    ∃ (x : E) (γ : G), π x = 1 ∧ x * r γ * x⁻¹ = s := by
  obtain ⟨⟨x, γ⟩, hc⟩ := R.bijective_conjRoot.surjective ⟨s, hs⟩
  exact ⟨x.out, γ, π.mem_ker.mp x.out.property, congrArg Subtype.val hc⟩

omit [Finite G] in
open scoped Classical in
/-- For a choice of roots `r`, let `h` and `g` descend on the coset of `σ` to `f` and `f'` and be
invariant under conjugation by the kernel of `π`. Then the index of the kernel times the mean of
`conj h * g` over `E`, taken as zero off the coset of `σ`, is the inner product of `f` and `f'`. -/
lemma index_mul_finMean_eq_classInner {h g : E → ℂ} {f f' : G → ℂ}
    (hh : DescendsOnCoset π σ j h f) (hg : DescendsOnCoset π σ j g f')
    (hh_conj : ∀ s x : E, π x = 1 → h (x * s * x⁻¹) = h s)
    (hg_conj : ∀ s x : E, π x = 1 → g (x * s * x⁻¹) = g s) :
    π.ker.index * finMean (fun s : E ↦ if π s = σ then conj (h s) * g s else 0) =
      classInner f f' := by
  let : Finite G := Finite.of_injective _ R.injective
  classical
  have h_index : (π.ker.index : ℂ) ≠ 0 := mod_cast index_ne_zero_of_finite
  calc
    _ = finMean (fun s : π ⁻¹' {σ} ↦ conj (h s) * g s) := by
      rw [finMean_eq, ← sum_filter, ← sum_subtype_eq_sum_filter, finMean_eq,
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, R.card_preimage_eq,
        ← π.ker.index_mul_card, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ h_index]
      simp only [subtype_univ]
      congr 1
    _ = finMean (fun z : (π.ker ⧸ R.rangeInKer) × G ↦ conj (f z.2) * f' z.2) := by
      refine finMean_equiv (.ofBijective R.conjRoot R.bijective_conjRoot) fun ⟨x, γ⟩ ↦ ?_
      have hx := π.mem_ker.mp x.out.property
      change conj (h (R.conjRoot (x, γ))) * g (R.conjRoot (x, γ)) = _
      rw [IsRootChoice.conjRoot, hh_conj _ _ hx, hg_conj _ _ hx,
        hh (r γ) γ (R.map_apply γ) (R.pow_orderOf γ),
        hg (r γ) γ (R.map_apply γ) (R.pow_orderOf γ)]
    _ = _ := by
      rw [finMean_prod]
      change finMean (fun _ : π.ker ⧸ R.rangeInKer ↦ classInner f f') = _
      exact finMean_const _

omit [Finite E] [Finite G] in
/-- A choice of roots restricts to a subgroup `H` of `E` and its preimage `H₀` in `G`, if the
roots of the elements of `H₀` lie in `H`. -/
lemma restrict_subgroup (H : Subgroup E) {H₀ : Subgroup G}
    (h_comap : comap j H = H₀) (h_mem : ∀ γ ∈ H₀, r γ ∈ H) :
    IsRootChoice (G := H₀) (π.comp H.subtype) σ (j.restrict h_comap.ge)
      fun γ : H₀ ↦ ⟨r γ, h_mem γ γ.property⟩ := by
  refine ⟨?_, fun γ ↦ R.map_apply γ, fun γ ↦ Subtype.ext (R.pow_orderOf γ),
    fun v γ ↦ Subtype.ext (R.map_conj v γ), fun u γ δ hu h_conj ↦ ?_⟩
  · exact fun a b h_eq ↦ Subtype.ext (R.injective (congrArg Subtype.val h_eq))
  -- An element `u` of `H ⊓ π.ker` that conjugates two roots is `j a`, and `a ∈ H₀` as `j a ∈ H`.
  obtain ⟨a, ha⟩ : ∃ a : G, j a = u := R.mem_range_of_conj u γ δ hu (congrArg Subtype.val h_conj)
  exact ⟨⟨a, h_comap.le (by simp [mem_comap, ha])⟩, Subtype.ext ha⟩

omit [Finite G] in
/-- Given a choice of roots `r`, a function `g` on `E` that is invariant under conjugation by the
kernel of `π` descends on the coset over `σ` to `g ∘ r`. -/
lemma descendsOnCoset_comp (h_inv : ∀ s x : E, π x = 1 → g (x * s * x⁻¹) = g s) :
    DescendsOnCoset π σ j g (g ∘ r) := by
  intro s γ hs h_pow
  -- Restrict the roots to the centraliser of `j γ`, which holds `s` as `s ^ orderOf σ = j γ`.
  have h_root : ∀ δ ∈ (centralizer {j γ}).comap j, r δ ∈ centralizer {j γ} := by
    simp_all [← map_mul, R.injective.eq_iff, ← R.map_conj, ← mul_inv_eq_iff_eq_mul,
      mem_centralizer_iff]
  have h_mem : s ∈ centralizer {j γ} := by simp [← h_pow, pow_mul_comm', mem_centralizer_iff]
  -- There `s` is conjugate to a root `r δ` by some `x` in the kernel of `π`. The power `orderOf σ`
  -- gives `x * j δ * x⁻¹ = j γ`, and `x` commutes with `j γ`, so `δ = γ`.
  obtain ⟨⟨x, hx⟩, δ, h_ker, h_s⟩ :=
    (R.restrict_subgroup (centralizer {j γ}) rfl h_root).exists_conj_eq_of_map_eq
      (s := ⟨s, h_mem⟩) hs
  have h_s_eq : x * r δ * x⁻¹ = s := congrArg Subtype.val h_s
  have h_conj_pow : x * j δ * x⁻¹ = j γ := by
    calc x * j δ * x⁻¹ = (x * r δ * x⁻¹) ^ orderOf σ := by rw [conj_pow, R.pow_orderOf δ]
      _ = j γ := by rw [h_s_eq, h_pow]
  have h_comm : j γ * x = x * j γ := mem_centralizer_iff.mp hx (j γ) rfl
  have h_j_eq : j δ = j γ := mul_left_cancel <| by rwa [← h_comm, ← mul_inv_eq_iff_eq_mul]
  change g s = g (r γ)
  rw [← h_s_eq, h_inv (r δ) x h_ker, R.injective h_j_eq]

omit [Finite G] in
/-- For a choice of roots `r`, the number of elements of the kernel of `π` that conjugate `r δ` to
`r γ` is the number of `v : G` with `δ = v⁻¹ * γ * v`. -/
private lemma conjCount_root [Fintype G] [DecidableEq G] (γ δ : G) :
    conjCount π (r γ) (r δ) = ∑ v : G, if δ = (MulAut.conj v)⁻¹ • γ then 1 else 0 := by
  -- only the elements of `j G` contribute, by `IsRootChoice.mem_range_of_conj`
  refine (Fintype.sum_of_injective j R.injective _ _ ?_ ?_).symm
  · intro x hx
    exact ite_eq_right fun ⟨hx_ker, hx_conj⟩ ↦ hx (R.mem_range_of_conj x γ δ hx_ker hx_conj)
  · -- `↓`: `eq_inv_smul_iff` must act before the action is unfolded to `v⁻¹ * γ * v`
    simp [R.apply_emb_eq_one, ← R.map_conj, ↓eq_inv_smul_iff, R.root_injective.eq_iff]

end IsRootChoice

private lemma conj_classInner {X : Type*} (u v : X → ℂ) :
    conj (classInner u v) = classInner v u := by
  simp [classInner, ← finMean_conj, mul_comm]
omit [Finite G] [Finite G'] in
/-- Descent commutes with induction. Let `ρ₀ : G' → G` be compatible with `ρ : E' →* E`, with
choices of roots on both sides. If the class function `h` descends to `f`, and the class function
`F` is induced from `f` along `ρ₀` in the sense of Frobenius reciprocity (`hF`), then
`induceClassFn π ρ h` (the index of ker(π∘ρ) times the mean over t of h(t)·#{x ∈ ker π :
xρ(t)x⁻¹ = s}) descends to `F`. -/
lemma DescendsOnCoset.induce
    (R : IsRootChoice π σ j r) (h_class : IsClassFunction h) (ρ₀ : G' → G)
    {j' : G' →* E'} (h_comm : ∀ γ : G', ρ (j' γ) = j (ρ₀ γ)) {f : G' → ℂ} {r' : G' → E'}
    (R' : IsRootChoice (π.comp ρ) σ j' r') (h_lift : DescendsOnCoset (π.comp ρ) σ j' h f)
    {F : G → ℂ} (hF_class : IsClassFunction F)
    (hF : ∀ χ : G → ℂ, IsClassFunction χ → classInner F χ = classInner f (χ ∘ ρ₀)) :
    DescendsOnCoset π σ j (induceClassFn π ρ h) F := by
  let : Finite G := Finite.of_injective _ R.injective
  classical
  -- By `IsRootChoice.index_mul_finMean_eq_classInner` for the roots r', the value of the induced
  -- function at s is the pairing on G' of the count `δ ↦ conjCount π s (r δ)`, pulled back by ρ₀,
  -- with f. By `hF` this is the conjugate of the pairing of F with that count on G, which is F γ.
  intro s γ hs hγ
  have h_conj_snd (t x : E) (hx : π x = 1) :
      conjCount π s (x * t * x⁻¹) = conjCount π s t := by
    simpa using conjCount_conj (hx.trans π.map_one.symm) s t
  have h_conj_fst (t t' x : E) (hx : π x = 1) :
      conjCount π (x * t' * x⁻¹) t = conjCount π t' t := by
    simpa using conjCount_conj (hx.trans π.map_one.symm).symm t' t
  -- the count vanishes off the coset of σ
  have h_coset : (fun t ↦ conj (conjCount π s (ρ t)) * h t) =
      fun t ↦ if π.comp ρ t = σ then conj (conjCount π s (ρ t)) * h t else 0 := by
    ext t
    split_ifs with ht
    · rfl
    · have h0 : conjCount π s (ρ t) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ite_eq_right ?_
        rintro ⟨hx, h_eq⟩
        apply ht
        have hπ := congrArg π h_eq
        simp only [map_mul, map_inv, hx, one_mul, inv_one, mul_one, hs] at hπ
        exact hπ
      rw [h0, map_zero, zero_mul]
  have h_lifts :
      DescendsOnCoset (π.comp ρ) σ j' (conjCount π s ∘ ρ) ((conjCount π s ∘ r) ∘ ρ₀) := by
    intro t δ ht hδ
    have h_pow_eq : ρ t ^ orderOf σ = j (ρ₀ δ) := by rw [← map_pow, hδ, h_comm]
    exact R.descendsOnCoset_comp h_conj_snd (ρ t) (ρ₀ δ) ht h_pow_eq
  have h_induce : induceClassFn π ρ h s = classInner ((conjCount π s ∘ r) ∘ ρ₀) f := by
    change ((π.comp ρ).ker.index : ℂ) * finMean (fun t ↦ conj (conjCount π s (ρ t)) * h t) = _
    rw [h_coset]
    exact R'.index_mul_finMean_eq_classInner h_lifts h_lift
      (fun t x hx ↦ by simpa using h_conj_snd (ρ t) (ρ x) hx) fun t x _ ↦ h_class t x
  have h_count (δ : G) :
      conjCount π s (r δ) = ∑ v : G, if δ = (MulAut.conj v)⁻¹ • γ then 1 else 0 := by
    -- `s` may be replaced by the root `r γ`
    have h_at_root : conjCount π s (r δ) = conjCount π (r γ) (r δ) :=
      R.descendsOnCoset_comp (g := fun t ↦ conjCount π t (r δ)) (h_conj_fst _) s γ hs hγ
    rw [h_at_root, R.conjCount_root γ δ]
  have h_count_class : IsClassFunction (conjCount π s ∘ r) := fun γ v ↦ by
    change conjCount π s (r (v * γ * v⁻¹)) = conjCount π s (r γ)
    rw [R.map_conj, h_conj_snd _ _ (R.apply_emb_eq_one v)]
  -- `F` is a class function, so the mean over `δ` of the count at `r δ` times `F δ` is `F γ`
  have h_mean_count : classInner (conjCount π s ∘ r) F = F γ := by
    -- For each `v`, the indicator selects one conjugate of `γ`.
    have h_term (v : G) :
        finMean (fun δ : G ↦ if δ = v⁻¹ * γ * v then F δ else 0) =
          F γ / Nat.card G := by
      have h_value : F (v⁻¹ * γ * v) = F γ := by simpa using hF_class γ v⁻¹
      simp [finMean_eq, h_value, Nat.card_eq_fintype_card]
    have h_card : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    -- Leave out `sum_boole` so the count stays a sum over the conjugators `v`.
    simp [classInner, h_count, apply_ite conj, -sum_boole, sum_mul, finMean_sum, h_term,
      ← Nat.card_eq_fintype_card, field]
  calc induceClassFn π ρ h s
      = classInner ((conjCount π s ∘ r) ∘ ρ₀) f := h_induce
    _ = conj (classInner f ((conjCount π s ∘ r) ∘ ρ₀)) := (conj_classInner _ _).symm
    _ = conj (classInner F (conjCount π s ∘ r)) := by rw [hF _ h_count_class]
    _ = classInner (conjCount π s ∘ r) F := conj_classInner _ _
    _ = F γ := h_mean_count

end CosetRoots

end New
