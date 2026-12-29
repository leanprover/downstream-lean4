module

public import Lib.LocalGL.Iwahori.ParahoricStructure
import Lib.General.LinearAlgebra.HermiteForm
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.RepresentationTheory.Smooth.Iwahori.QuadraticRelation
import TauCeti.RepresentationTheory.Smooth.Iwahori.UOperatorBijective
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

/-!
# Quadratic relation and injectivity of U_t at pro-p Iwahori level

Let `ρ` be a smooth representation of `GL_N(F)`, where `F` has compact ring of integers and a
uniformiser `ϖ`. This file shows that conjugation by a monomial matrix carries one parahoric
subgroup into another. With this it proves the quadratic relation for a simple transposition.
It shows that some operator `U_t` with `t` strictly dominant is injective on the vectors fixed by
`New.proIwahori`. For an exponent, it shows that the mean over `New.proIwahori` in the defining
identity can be dropped at diagonal matrices of units and at certain monomial translates.

## Main definitions and results

* `New.quadratic_relation`: the quadratic relation for a simple transposition.
* `New.exists_iwahoriHeckeHom_injective`: some operator `U_t` with `t` strictly dominant is
  injective on the vectors fixed by `New.proIwahori`. Here `U_t = New.iwahoriHeckeHom ρ t` sends
  such a vector `x` to the mean over `New.proIwahori` of `ρ(diag t) x`.

Notions from other files:
* `New.proIwahori`: The pro-p Iwahori subgroup I₁ of GL_n(𝒪): matrices that are upper triangular
  with ones on the diagonal modulo the maximal ideal.
* `New.dominantTorus`: Dominant elements of the diagonal torus: the `t` with `v (t i) ≤ v (t j)` for
  `i ≤ j`.
* `New.IsExponent`: `l (ρ(t) (mean of x over proIwahori)) = ξ(t) l(x)` for all dominant diagonal `t`
  and all `x`.

## Relation to the literature

Known; see `Lib.LocalGL.Iwahori.SphericalExponents` for sources.
-/

@[expose] public section

/-!
## Monomial matrices and the quadratic relation

Conjugation by a monomial matrix carries one parahoric subgroup into another
(`New.conj_monomial_mem_blockParahoric`); with it the file proves the quadratic relation for a
simple transposition.
-/

namespace New

open Matrix WithZero Valued Equiv Finset IsLocalRing Function Units

attribute [local instance low] Fintype.ofFinite

variable {F W : Type*} [Field F] [AddCommGroup W] [Module ℂ W]
  {N : ℕ} {ρ : Rep ℂ (GL (Fin N) F)}
  {x : ρ} {c : ℕ → ℕ} {d : ℕ → ℕ} {g : GL (Fin N) F} {a b : Fin N} {φ : ρ →ₗ[ℂ] W}

section ConjMonomial

variable (t : Fin N → Fˣ) (σ : Perm (Fin N))

/-- Entry `(a, b)` of `(permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t)` is
`(t a)⁻¹ * g (σ a) (σ b) * t b`. -/
private lemma conj_monomial_apply (a b : Fin N) :
    ((permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t) : GL (Fin N) F) a b =
      (t a).val⁻¹ * g (σ a) (σ b) * (t b).val := by
  simp [← map_inv, Matrix.mul_apply, symm_apply_eq, diagonal, mul_assoc]

/-- The diagonal entries of `m⁻¹ g m`, for `m = σ diag(t)`, are those of `g`, permuted by `σ`; so
they lie in every set `S` that holds the diagonal entries of `g`. -/
lemma conj_monomial_apply_self_mem {S : Set F}
    (hgS : ∀ i : Fin N, g i i ∈ S) (i : Fin N) :
    ((permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t) : GL (Fin N) F) i i ∈ S := by
  rw [conj_monomial_apply, mul_right_comm, inv_mul_cancel₀ (t i).ne_zero, one_mul]
  exact hgS (σ i)

end ConjMonomial

/-- The factorisation `s (1 + u E_ab) = (1 + u⁻¹ E_ab) d (1 + u⁻¹ E_ba)`, for `s` the transposition
of `a` and `b` and `d` diagonal with `-u⁻¹` at `a`, `u` at `b` and `1` elsewhere. -/
@[local simp]
lemma swap_mul_transvectionGL (h : a ≠ b) (u : Fˣ) :
    permGL (Equiv.swap a b) * transvectionGL h u.val =
      transvectionGL h u.val⁻¹ * diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u) *
        transvectionGL h.symm u.val⁻¹ := by
  simpa only [permGL_eq_tauCeti, diagGL_eq_tauCeti, transvectionGL,
    TauCeti.transvectionUnit_eq_transvection, Units.val_inv_eq_inv_val] using
    TauCeti.permutationGL_swap_mul_transvectionUnit h u

variable [Valued F ℤᵐ⁰]

/-- An element `g` lies in `New.blockParahoric c` iff it lies in `GL_N` of the valuation ring and
its entry `g i j` has valuation less than 1 whenever `c j < c i`. -/
@[grind =]
lemma mem_blockParahoric :
    g ∈ blockParahoric c ↔
      g ∈ intGL (Fin N) 𝒪[F] ∧ ∀ i j : Fin N, c j.val < c i.val → v (g i j) < 1 := .rfl

/-- An element lies in `New.proIwahori` iff it lies in the parahoric `New.blockParahoric id` and
every diagonal entry is congruent to 1 modulo the maximal ideal. -/
lemma mem_proIwahori_iff_blockParahoric :
    g ∈ proIwahori ↔ g ∈ blockParahoric id ∧ ∀ i : Fin N, g i i ∈ {x : F | v (x - 1) < 1} :=
  and_assoc.symm

section ConjMonomial

variable (t : Fin N → Fˣ) (σ : Perm (Fin N))

/-- Let `c` and `d` be level functions `ℕ → ℕ` (see `New.blockParahoric`), and let `g` lie in the
parahoric of level function `d`. Let `m = σ diag(t)`, with `σ` a permutation matrix. Suppose that
for all `a`, `b` either `g_{σa,σb} = 0` or
`log v(t_b) + [c(b) < c(a)] ≤ log v(t_a) + [d(σb) < d(σa)]`, where `log` gives the integer exponent
of a valuation. Then `m⁻¹ g m` lies in the parahoric of level function `c`. -/
lemma conj_monomial_mem_blockParahoric_of_mem (hg : g ∈ blockParahoric d)
    (ht : ∀ a b : Fin N,
      g (σ a) (σ b) = 0 ∨
      log (v (t b).val) + (if c b < c a then 1 else 0) ≤
        log (v (t a).val) + if d (σ b) < d (σ a) then 1 else 0) :
    (permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t) ∈ blockParahoric c := by
  set k : GL (Fin N) F := (permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t)
  have h_det : k.val.det = g.val.det := det_units_conj' _ _
  simp only [mem_blockParahoric, mem_intGL_iff_det, k, conj_monomial_apply, h_det, map_mul,
    map_inv₀] at hg ⊢
  obtain ⟨⟨hg_int, hg_det⟩, hg_below⟩ :
      ((∀ a b : Fin N, v (g a b) ≤ 1) ∧ v g.val.det = 1) ∧
        (∀ i j : Fin N, d j.val < d i.val → v (g i j) < 1) := hg
  -- For nonzero entries, `ht` gives the required bound on the log of the valuation.
  refine ⟨⟨fun a b ↦ ?_, hg_det⟩, fun i j hij ↦ ?_⟩ <;>
    grind [Units.ne_zero, =_ log_le_log, =_ log_lt_log, map_eq_zero, log_mul, log_inv, mul_eq_zero,
      one_pos]

/-- Let `g` lie in the parahoric of level function `d`, with diagonal entries in `S`, and let
`m = σ diag(t)` satisfy the condition of `New.conj_monomial_mem_blockParahoric_of_mem`. Then
`m⁻¹ g m` lies in the parahoric of level function `c`, with diagonal entries in `S`. -/
lemma conj_monomial_mem_blockParahoric (S : Set F)
    (hg : g ∈ blockParahoric d ∧ ∀ i : Fin N, g i i ∈ S)
    (ht : ∀ a b : Fin N,
      g (σ a) (σ b) = 0 ∨
      log (v (t b).val) + (if c b < c a then 1 else 0) ≤
        log (v (t a).val) + if d (σ b) < d (σ a) then 1 else 0) :
    (permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t) ∈ blockParahoric c ∧
      ∀ i : Fin N, ((permGL σ * diagGL t)⁻¹ * g * (permGL σ * diagGL t) : GL (Fin N) F) i i ∈ S :=
  ⟨conj_monomial_mem_blockParahoric_of_mem t σ hg.left ht,
    conj_monomial_apply_self_mem t σ hg.right⟩

end ConjMonomial

/-- If `x` is fixed by `New.proIwahori` and `σ a < σ b`, then `ρ(σ⁻¹) x` is fixed by `1 + c E_ab`
for integral `c`. -/
lemma transvectionGL_apply_permGL_inv {σ : Perm (Fin N)}
    (hx : x ∈ levelSpace ρ.ρ proIwahori) (hσ : σ a < σ b) (c : F) (hc : v c ≤ 1) :
    ρ (transvectionGL (ne_of_apply_ne σ hσ.ne) c) (ρ (permGL σ⁻¹) x) = ρ (permGL σ⁻¹) x := by
  have h : a ≠ b := ne_of_apply_ne σ hσ.ne
  -- Moved past the permutation, `transvectionGL h c` becomes an upper triangular element of
  -- `proIwahori`.
  have h_comm : transvectionGL h c * permGL σ⁻¹ = permGL σ⁻¹ * transvectionGL hσ.ne c := by
    simpa using (permGL_mul_transvectionGL σ⁻¹ hσ.ne c).symm
  have h_fix : ρ (transvectionGL hσ.ne c) x = x := by
    simpa using hx ⟨_, transvectionGL_mem_proIwahori hσ.ne (.inr ⟨hc, hσ⟩)⟩
  rw [← mul_apply_eq_comp, ← map_mul ρ.ρ, h_comm, map_mul ρ.ρ, mul_apply_eq_comp, h_fix]

/-- If `c j < c i` forces `j < i`, as it does for monotone `c`, then the pro-`p` Iwahori subgroup
lies in the parahoric subgroup for the blocks of `c`. -/
lemma proIwahori_le_blockParahoric {c : ℕ → ℕ} (hc : ∀ i j : ℕ, c j < c i → j < i) :
    (proIwahori : Subgroup (GL (Fin N) F)) ≤ blockParahoric c := by
  intro g hg
  -- The condition for the level function `id` implies the one for `c`, by `hc`.
  obtain ⟨h_int, h_below⟩ :=
    mem_blockParahoric.mp (mem_proIwahori_iff_blockParahoric.mp hg).left
  exact mem_blockParahoric.mpr ⟨h_int, fun i j hij ↦ h_below i j (hc i j hij)⟩

/-! ### The quadratic relation -/

/-- For adjacent indices (`h : a ⋖ b`, that is `b = a + 1`) and `g` in `New.proIwahori` there is an
integral `c` such that the transposition of `a` and `b` conjugates `g (1 + c E_ab)` into
`New.proIwahori`. -/
lemma exists_swap_conj_mem_proIwahori (h : a ⋖ b) (hg : g ∈ proIwahori) :
    ∃ c : 𝒪[F],
      MulAut.conj (permGL (Equiv.swap a b)) (g * transvectionGL h.ne c.val) ∈ proIwahori := by
  rw [proIwahori_eq_map_iwahoriOne] at hg
  obtain ⟨c, hc⟩ := TauCeti.exists_conj_swap_mul_transvectionUnit_mem_map_iwahoriOne _ h hg
  refine ⟨⟨c.val, c.prop⟩, ?_⟩
  rw [proIwahori_eq_map_iwahoriOne, permGL_eq_tauCeti]
  rw [TauCeti.transvectionUnit_eq_transvection] at hc
  exact hc

/-- If `v u = 1`, every entry of the diagonal torus element with `-u⁻¹` at `a`, `u` at `b` and `1`
elsewhere has valuation `1`. -/
lemma v_mulSingle_neg_inv_mul_mulSingle_eq_one {u : Fˣ} (hu : v u.val = 1) (i : Fin N) :
    v ((Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u : Fin N → Fˣ) i).val = 1 := by
  aesop (add simp Pi.mulSingle_apply)

/-- Transport the pro-Iwahori mean to the averaging projector of an equal compact subgroup. -/
private lemma compactMean_proIwahori_eq [CompactSpace 𝒪[F]] [IsSmoothRep ρ.ρ]
    {H : Subgroup (GL (Fin N) F)} [CompactSpace H] (h : proIwahori = H) :
    compactMean ρ.ρ proIwahori =
      Representation.smoothAverage (ρ.ρ.comp H.subtype) (TauCeti.hasUnitProOrder_of_algebra ℂ) := by
  subst H
  exact compactMean_eq_smoothAverage _ _

/-- The quadratic relation. Let `b = a + 1`, let `s` be the transposition of `a` and `b`, `q` the
order of the residue field, and `φ` a linear map invariant under `New.proIwahori`. Let `x` be fixed
by all `1 + r E_ba` with `r` integral. Let `φ (ρ(d) x) = c` for every diagonal `d` with `-u⁻¹` at
`a`, `u` at `b` and `1` elsewhere, where `v u = 1`. Then
`q φ (s (mean of x over New.proIwahori)) = φ (s x) + (q - 1) c`. -/
lemma quadratic_relation [CompactSpace 𝒪[F]] [IsSmoothRep ρ.ρ]
    (hab : a ⋖ b) (c : W) (hφ : ∀ k ∈ proIwahori, ∀ z : ρ, φ (ρ k z) = φ z)
    (hx : ∀ r : F, v r ≤ 1 → ρ (transvectionGL hab.ne' r) x = x)
    (hc : ∀ u : Fˣ, v u.val = 1 →
      φ (ρ (diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u)) x) = c) :
    Nat.card 𝓀[F] • φ (ρ (permGL (Equiv.swap a b)) (compactMean ρ.ρ proIwahori x)) =
      φ (ρ (permGL (Equiv.swap a b)) x) + (Nat.card 𝓀[F] - 1) • c := by
  let I₁ := (TauCeti.iwahoriOne (Fin N) (Valued.v (R := F)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ F))
  have hI₁ : proIwahori = I₁ := proIwahori_eq_map_iwahoriOne
  have : CompactSpace I₁ := hI₁ ▸ inferInstance
  rw [compactMean_proIwahori_eq (ρ := ρ) hI₁, permGL_eq_tauCeti]
  exact Representation.card_residueField_nsmul_apply_permutationGL_swap_smoothAverage
    ρ.ρ (TauCeti.hasUnitProOrder_of_algebra ℂ) hab φ c
    (fun g hg z ↦ hφ g (hI₁.symm ▸ hg) z)
    (fun r ↦ by
      rw [TauCeti.transvectionUnit_eq_transvection]
      exact hx r.val r.prop)
    (fun u hu ↦ by
      rw [← diagGL_eq_tauCeti]
      exact hc u hu)

end New

/-!
## Injectivity of some U_t, and invariance properties of exponents

Some `U_t` with `t` strictly dominant is injective. For an exponent, the mean over `New.proIwahori`
in its defining identity can be dropped in two cases: at diagonal matrices of units
(`New.IsExponent.apply_diagGL_unit`) and at certain monomial translates
(`New.IsExponent.apply_diagGL_apply_diagGL_mul_permGL`).
-/

section IwahoriInjective

open WithZero Valued Equiv

namespace New

variable {F : Type*} [Field F] [Valued F ℤᵐ⁰]
  {N : ℕ} {ϖ : Fˣ} (ρ : Rep ℂ (GL (Fin N) F)) [IsSmoothRep ρ.ρ] (hϖ : v ϖ.val = exp (-1))

/-- A diagonal matrix whose entries are units of the ring of integers conjugates every element of
`New.proIwahori` into `New.proIwahori`. -/
lemma diagGL_conj_mem_proIwahori_of_v_eq_one {t : Fin N → Fˣ} {k : GL (Fin N) F}
    (hk : k ∈ proIwahori) (ht : ∀ i : Fin N, v (t i).val = 1) :
    diagGL t * k * (diagGL t)⁻¹ ∈ proIwahori := by
  -- All entries of `t` have the same valuation, so every matrix is block triangular for it.
  exact diagGL_conj_mem_proIwahori hk fun i j hij ↦ by simp [ht] at hij

/-- If a linear map `φ` is invariant under `New.proIwahori` and `t` is a diagonal element whose
entries are units of the ring of integers, then the mean over `New.proIwahori` can be dropped
before applying `φ ∘ ρ (diagGL t)`. -/
private lemma apply_diagGL_compactMean_of_v_eq_one {W : Type*} [AddCommGroup W] [Module ℂ W]
    [CompactSpace 𝒪[F]] {ρ : Rep ℂ (GL (Fin N) F)} [IsSmoothRep ρ.ρ] {φ : ρ →ₗ[ℂ] W}
    (hφ : ∀ k ∈ proIwahori, ∀ z : ρ, φ (ρ k z) = φ z) {t : Fin N → Fˣ}
    (ht : ∀ i : Fin N, v (t i).val = 1) (z : ρ) :
    φ (ρ (diagGL t) (compactMean ρ.ρ proIwahori z)) = φ (ρ (diagGL t) z) :=
  map_compactMean_of_factor hφ fun k hk ↦ ⟨k, diagGL_conj_mem_proIwahori_of_v_eq_one hk ht, by simp⟩

/-- Let `F` have a uniformiser `ϖ` (`v ϖ = exp (-1)`) and let `ρ` be a smooth representation of
`GL_N(F)`. For dominant diagonal `t`, `U_t = iwahoriHeckeHom ρ t` acts on the vectors fixed by the
pro-`p` Iwahori subgroup `New.proIwahori`: it applies `ρ (diagGL t)` and then takes the mean
`compactMean` over `proIwahori`. There is a strictly dominant `t` (the valuations `v (t i)`, written
multiplicatively, strictly increase) such that `U_t` is injective. It is a case of the Moy–Prasad
and Morris injectivity of fixed vectors into the Jacquet module. -/
lemma exists_iwahoriHeckeHom_injective [CompactSpace 𝒪[F]] (hϖ : v ϖ.val = exp (-1)) :
    ∃ t : Fin N → Fˣ, ∃ h : StrictMono fun i : Fin N ↦ v (t i).val,
      Function.Injective (iwahoriHeckeHom ρ ⟨t, h.monotone⟩) := by
  let I₁ := (TauCeti.iwahoriOne (Fin N) (Valued.v (R := F)).valuationSubring).map
    (Matrix.GeneralLinearGroup.map (algebraMap _ F))
  have hI₁ : proIwahori = I₁ := proIwahori_eq_map_iwahoriOne
  have : CompactSpace I₁ := hI₁ ▸ inferInstance
  have heq := (Valued.v (R := F)).isEquiv_valuation_valuationSubring
  obtain ⟨t, ht, h_bij⟩ := Representation.exists_strictMono_iwahoriUOperatorHom_bijective ρ.ρ
    (TauCeti.hasUnitProOrder_of_algebra ℂ)
    (ϖ := ϖ) (heq.lt_one_iff_lt_one.mp (by simp [hϖ])) fun x hx ↦ (heq x ϖ.val).mp <| by
      rw [hϖ]
      exact TauCeti.lt_one_iff_le_exp_neg_one.mp (heq.lt_one_iff_lt_one.mpr hx)
  refine ⟨t, fun _ _ hij ↦ heq.lt_iff_lt.mpr (ht hij),
    (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_⟩
  have hx' := (injective_iff_map_eq_zero _).mp h_bij.injective
    ⟨x.val, fun g ↦ by simpa using x.prop ⟨g.1, hI₁.symm ▸ g.2⟩⟩ <| Subtype.ext <| by
      simp only [Representation.coe_iwahoriUOperatorHom_apply, Representation.uOperator_apply,
        ZeroMemClass.coe_zero, ← diagGL_eq_tauCeti]
      rw [← compactMean_proIwahori_eq (ρ := ρ) hI₁]; exact congrArg Subtype.val hx
  exact Subtype.ext (show x.val = 0 from congrArg Subtype.val hx')

/-- Conjugating a lower triangular element of `New.proIwahori` by `diagGL s * permGL σ` lands in
`blockParahoric c` with diagonal entries `≡ 1` modulo the maximal ideal, provided that whenever
`σ b < σ a`, either `v (s (σ b)) ≤ v (s (σ a))`, or `c a ≤ c b` and
`v (s (σ b)) ≤ v (s (σ a)) * exp 1`. -/
private lemma conj_monomial_mem_blockParahoric_of_lower {c : ℕ → ℕ} (σ : Perm (Fin N))
    {s : Fin N → Fˣ} {h : GL (Fin N) F} (hh : h ∈ proIwahori)
    (h_lower : ∀ i j : Fin N, i < j → h i j = 0)
    (hs : ∀ a b : Fin N, σ b < σ a → v (s (σ b)).val ≤ v (s (σ a)).val ∨
      c a.val ≤ c b.val ∧ v (s (σ b)).val ≤ v (s (σ a)).val * exp 1) :
    let g' : GL (Fin N) F := (diagGL s * permGL σ)⁻¹ * h * (diagGL s * permGL σ)
    g' ∈ blockParahoric c ∧ ∀ i : Fin N, v (g' i i - 1) < 1 := by
  rw [diagGL_mul_permGL]
  refine conj_monomial_mem_blockParahoric _ σ _
    (mem_proIwahori_iff_blockParahoric.mp hh) fun i j ↦ ?_
  rcases lt_trichotomy (σ i) (σ j) with h_lt | h_eq | h_gt
  · -- above the diagonal the entry of the lower triangular `h` vanishes
    exact .inl (h_lower (σ i) (σ j) h_lt)
  · -- on the diagonal both sides of the inequality agree
    simp [σ.injective h_eq]
  · -- below the diagonal take `log` of the valuations in `hs` (they are nonzero)
    right
    rcases hs i j h_gt with h_le | ⟨_, h_le⟩
    · have h_log : log (v (s (σ j)).val) ≤ log (v (s (σ i)).val) :=
        (log_le_log (by simp) (by simp)).mpr h_le
      grind [id_eq]
    · have h_log : log (v (s (σ j)).val) ≤ log (v (s (σ i)).val) + 1 := by
        simpa [log_mul] using (log_le_log (by simp) (by simp)).mpr h_le
      grind [id_eq]

variable [CompactSpace 𝒪[F]]

variable {ρ} {y z : ρ} {ξ : (Fin N → Fˣ) →* ℂˣ} {l : ρ →ₗ[ℂ] ℂ} {t : Fin N → Fˣ}
  {K : Subgroup (GL (Fin N) F)} {c : ℕ → ℕ}

/-! ### Exponents -/

namespace IsExponent

/-- An exponent `l` (with character `ξ`) does not change under the mean over `New.proIwahori`:
this is its defining identity at `t = 1`. -/
lemma apply_compactMean (hl : IsExponent ρ ξ l) :
    l (compactMean ρ.ρ proIwahori z) = l z := by simpa using hl (one_mem _) z

/-- An exponent `l` (with character `ξ`) is invariant under `New.proIwahori`:
`l (ρ k z) = l z` for `k` in `New.proIwahori`. -/
lemma apply_proIwahori (hl : IsExponent ρ ξ l) (k : GL (Fin N) F) (hk : k ∈ proIwahori)
    (z : ρ) : l (ρ k z) = l z := by simp [← hl.apply_compactMean, hk]

/-- Let `l` be an exponent with character `ξ`, and let `t` be a diagonal element all of whose
entries are units of the ring of integers. Then `l (ρ(diag t) z) = ξ(t) · l z` for every vector `z`,
so the mean over `New.proIwahori` can be dropped. -/
lemma apply_diagGL_unit (hl : IsExponent ρ ξ l) (ht : ∀ a : Fin N, v (t a).val = 1)
    (z : ρ) : l (ρ (diagGL t) z) = ξ t * l z := by
  -- `t` is dominant and normalises `proIwahori`, so the mean in the eigen-equation `hl` can be
  -- dropped.
  rw [← hl (t := t) fun i j _ ↦ by simp [ht]]
  exact (apply_diagGL_compactMean_of_v_eq_one hl.apply_proIwahori ht z).symm

/-- Let `ρ` be a smooth complex representation of `GL_N(F)`, and let `l` be an exponent with
character `ξ`: `l (ρ(t) (mean of z over New.proIwahori)) = ξ(t) l z` for all vectors `z` and all
dominant diagonal `t`. Let `y` be fixed by a subgroup `K` containing every `g` of
`blockParahoric c` (entries `g i j` in the maximal ideal whenever `c j < c i`) whose diagonal
entries are `≡ 1` mod the maximal ideal; let `σ` be a permutation, `s` a diagonal torus element
and `d` dominant, and suppose that for `σ b < σ a` either `v s_{σ b} ≤ v s_{σ a}`, or `c a ≤ c b`
and `v s_{σ b} ≤ v s_{σ a} · exp 1`. Then at `x = ρ(diagGL s · permGL σ) y` the mean over
`New.proIwahori` can be dropped: `l (ρ(diagGL d) x) = ξ(d) l x`. -/
lemma apply_diagGL_apply_diagGL_mul_permGL (hl : IsExponent ρ ξ l)
    (hy : y ∈ levelSpace ρ.ρ K)
    (hK : ∀ {g : GL (Fin N) F}, g ∈ blockParahoric c ∧ (∀ i : Fin N, v (g i i - 1) < 1) → g ∈ K)
    (σ : Perm (Fin N)) {d s : Fin N → Fˣ} (hd : d ∈ dominantTorus)
    (hs : ∀ a b : Fin N, σ b < σ a → v (s (σ b)).val ≤ v (s (σ a)).val ∨
      c a.val ≤ c b.val ∧ v (s (σ b)).val ≤ v (s (σ a)).val * exp 1) :
    l (ρ (diagGL d) (ρ (diagGL s * permGL σ) y)) = ξ d * l (ρ (diagGL s * permGL σ) y) := by
  -- Write `g ∈ proIwahori` as `u * (u⁻¹ * g)` with `u` upper unitriangular; `d` conjugates `u`
  -- into `proIwahori`, and the lower triangular `u⁻¹ * g` fixes `ρ (diagGL s * permGL σ) y`.
  rw [← hl hd]
  refine (map_compactMean_of_factor hl.apply_proIwahori fun g hg ↦ ?_).symm
  obtain ⟨u, hu, -, h_iw⟩ := exists_iwasawa_bruhat g
  obtain ⟨hu_iw, h_lower⟩ : u ∈ proIwahori ∧ ∀ i j : Fin N, i < j → (u⁻¹ * g) i j = 0 := h_iw hg
  have h_conj : (diagGL s * permGL σ)⁻¹ * (u⁻¹ * g) * (diagGL s * permGL σ) ∈ K :=
    hK (conj_monomial_mem_blockParahoric_of_lower σ (mul_mem (inv_mem hu_iw) hg) h_lower hs)
  have h_fix : ρ (u⁻¹ * g) (ρ (diagGL s * permGL σ) y) = ρ (diagGL s * permGL σ) y := by
    simpa [Representation.inv_apply_eq_iff] using hy ⟨_, h_conj⟩
  exact ⟨u, conj_unitriangular_mem_proIwahori hd ⟨hu, hu_iw⟩, h_fix⟩

/-- The value of an exponent `l` of character `ξ` on monomial translates. Let `y` be fixed by a
subgroup `K` that contains the elements of the parahoric of level function `c` (integral `g` with
`v (g i j) < 1` whenever `c j < c i`) with diagonal entries `≡ 1`. Suppose that for `σ b < σ a`
either `v t_{σ b} ≤ v t_{σ a}`, or `c a ≤ c b` and `v t_{σ b} ≤ v t_{σ a} · exp 1`. Then
`l (ρ(t) ρ(σ) y) = ξ(t) l (ρ(σ) y)`. Here `ϖ` is a uniformiser (`hϖ`). -/
lemma apply_monomial_translate (hϖ : v ϖ.val = exp (-1)) (hl : IsExponent ρ ξ l)
    (hy : y ∈ levelSpace ρ.ρ K)
    (hK : ∀ {g : GL (Fin N) F}, g ∈ blockParahoric c ∧ (∀ i : Fin N, v (g i i - 1) < 1) → g ∈ K)
    (σ : Perm (Fin N))
    (ht : ∀ a b : Fin N, σ b < σ a → v (t (σ b)).val ≤ v (t (σ a)).val ∨
      c a.val ≤ c b.val ∧ v (t (σ b)).val ≤ v (t (σ a)).val * exp 1) :
    l (ρ (diagGL t * permGL σ) y) = ξ t * l (ρ (permGL σ) y) := by
  -- Choose `k` with `t₀ ^ k * t` dominant, `t₀` strictly dominant. Drop the mean at
  -- `(d, s) = (t₀ ^ k, t)` and at `(t₀ ^ k * t, 1)`: the left sides agree; cancel `ξ (t₀ ^ k)`.
  let t₀ : Fin N → Fˣ := fun i ↦ ϖ⁻¹ ^ (i : ℕ)
  have ht₀ : StrictMono fun i : Fin N ↦ v (t₀ i).val := fun i j hij ↦ by simpa [t₀, hϖ] using hij
  obtain ⟨k, hk⟩ := (eventually_pow_mul_mem_dominantTorus ht₀ t).exists
  refine mul_left_cancel₀ (ξ (t₀ ^ k)).ne_zero ?_
  calc ξ (t₀ ^ k) * l (ρ (diagGL t * permGL σ) y)
      = l (ρ (diagGL (t₀ ^ k)) (ρ (diagGL t * permGL σ) y)) :=
        (hl.apply_diagGL_apply_diagGL_mul_permGL hy hK σ (pow_mem ht₀.monotone k) ht).symm
    _ = l (ρ (diagGL (t₀ ^ k * t)) (ρ (diagGL 1 * permGL σ) y)) := by simp
    _ = ξ (t₀ ^ k * t) * l (ρ (diagGL 1 * permGL σ) y) :=
        hl.apply_diagGL_apply_diagGL_mul_permGL hy hK σ hk fun a b _ ↦ .inl le_rfl
    _ = ξ (t₀ ^ k) * (ξ t * l (ρ (permGL σ) y)) := by simp [mul_assoc]

end IsExponent

end New

end IwahoriInjective
