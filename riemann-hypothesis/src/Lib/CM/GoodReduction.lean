module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Lib.CM.Sigma.Basic
import Lib.General.NumberTheory.SUnitsAndClassNumber
import TauCeti.Analysis.SpecialFunctions.Elliptic.CMLattice.Discriminant

/-!
# CM lattices as multiples of fractional ideals, and good reduction of CM curves

Let `K = ℚ(√-d) ⊂ ℂ` (`New.QuadField`), where `d` is a prime `≡ 7 mod 8` (`New.PrimeSevenModEight`).
We show that the lattice of every datum `New.CMLattice d` is a multiple `u 𝔞` of a fractional ideal
of `K` and that every ideal gives one, and we compute the covolumes. We then deduce from Tau Ceti
that the discriminant of a CM lattice, normalised by `℘''(t) = 2`, is a unit at every prime, as it
is for a curve with good reduction.

## Main definitions and results

* `New.CMLattice.latticeModule`: the lattice of a datum as an `𝓞 K`-module;
  `New.QuadField.scaledIdeal`: `(u, 𝔞) ↦ u 𝔞`.
* `New.CMLattice.exists_latticeModule_eq_scaledIdeal`: the lattice of every datum has the form
  `u 𝔞`.
* `New.QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal`: every `𝔞` has a multiple `u 𝔞` that
  is the lattice of a datum.
* `New.QuadField.area_eq_of_eq_scaledIdeal`: the covolume of `u 𝔞` is `|u|² N(𝔞) √d / 2`.
* `New.CMLattice.norm_disc_eq_one`: the discriminant `a₁⁴ - 64` of a CM lattice is a unit at every
  prime.

Notions from other files:
* `New.CMLattice d`: a period lattice `Λ` stable under `𝓞 K`, with a point `t` of order two and a
  number `a₁`.
* `PeriodPair.area`: the area `|Im(ω̄₁ω₂)|` of the fundamental parallelogram spanned by the periods
  `ω₁`, `ω₂` of a period pair.

## Relation to the literature

Known result: lattices stable under `𝓞 K` are the multiples of fractional ideals. Source: Silverman,
Advanced topics in the arithmetic of elliptic curves.

Known result: Siegel units. For a torsion point `u`, the twelfth power of Klein's form at `u` times
the discriminant is an algebraic integer, and a unit if two different primes of `K` divide the
annihilator of `u`. The file proves the case of the point `t`, whose annihilator is `(2)`; there the
number is the discriminant `a₁⁴ - 64`. Source: Kubert, Lang, Modular Units. Up to sign the numbers
`s(u)` are the 24-th powers of Weber's functions. Source: Birch, Weber's class invariants, 1969.
-/

@[expose] public section

noncomputable section

/-!
## CM lattices and multiples of fractional ideals

A datum `New.CMLattice d` is a lattice `Λ` stable under `𝓞 K` with a point `t` of order two such
that `ω t, ω̄ t ∉ Λ`, scaled to `℘''(t) = 2`, and a square root `a₁` of `12 ℘(t)`. The number
`ω = (1 + √-d) / 2` is `New.quadGen` in `ℂ` and `New.QuadField.betaK` in `𝓞 K`; `quadInt d` is the
image of `𝓞 K` in `ℂ`.
-/

namespace New

open Complex Set PeriodPair NumberField Module FractionalIdeal nonZeroDivisors Submodule CMLattice
  QuadField RingOfIntegers NeZero Basis

variable {d : ℕ}

/-- The lattice Λ of a CM datum regarded as an 𝒪_K-submodule of ℂ. -/
def CMLattice.latticeModule [PrimeSevenModEight d]
    (C : CMLattice d) : Submodule (𝓞 (QuadField d)) ℂ where
  toAddSubmonoid := C.Λ.toAddSubmonoid
  smul_mem' y _ hx := C.mul_mem_of_quadInt ⟨y, rfl⟩ hx

/-- The monoid homomorphism (u, 𝔞) ↦ u𝔞 from pairs of a nonzero complex number and a nonzero
fractional ideal of K to 𝓞_K-submodules of ℂ. -/
def QuadField.scaledIdeal (d : ℕ) :
    ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ →* Submodule (𝓞 (QuadField d)) ℂ :=
  MonoidHom.coprod
    -- `u` goes to the span of `u`
    ((Submodule.spanSingleton (𝓞 (QuadField d))).toMonoidHom.comp (Units.coeHom ℂ))
    -- `𝔞` goes to its image in `ℂ`
    (MonoidHom.comp
      ((mapHom (IsScalarTower.toAlgHom (𝓞 (QuadField d)) (QuadField d) ℂ)).comp
        (coeSubmoduleHom (𝓞 (QuadField d))⁰ (QuadField d))).toMonoidHom
      (Units.coeHom _))

variable {C : CMLattice d}
  {x : ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ}

/-- Membership in `u 𝔞`, for `x = (u, 𝔞)`: `z = u y` for some `y` in `𝔞`. -/
lemma QuadField.mem_scaledIdeal {z : ℂ} :
    z ∈ scaledIdeal d x ↔ ∃ y ∈ x.2.val, (x.1 : ℂ) * (y : QuadField d) = z := by
  simp [scaledIdeal, mem_span_singleton_mul]
/-- For a ℤ-basis b₀, b₁ of a fractional ideal of K = ℚ(√−d) and a nonzero complex number c, the
numbers cb₀, cb₁ are linearly independent over ℝ. -/
lemma QuadField.linearIndependent_mul_basis [PrimeSevenModEight d]
    {𝔠 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ} (b : Basis (Fin 2) ℤ 𝔠.val) (c : ℂˣ) :
    LinearIndependent ℝ ![(c * b 0 : ℂ), c * b 1] := by
  -- If `b 0 / b 1` were real, so would be `ω = ω b 1 / b 1`.
  suffices h_not_real : ∀ a : ℝ, (a : ℂ) * b 1 ≠ b 0 by
    simpa [linearIndependent_fin2, b.ne_zero, field] using h_not_real
  intro a ha
  -- the coordinates of `ω b 1`, an element of the ideal, are integers
  obtain ⟨m, n, h_repr⟩ : ∃ m n : ℤ, betaK d • b 1 = m • b 0 + n • b 1 :=
    ⟨_, _, (b.sum_repr (betaK d • b 1)).symm.trans (Fin.sum_univ_two _)⟩
  have h_omega : quadGen d * b 1 = m * b 0 + n * b 1 := by
    have h_two : ((2 : QuadField d) : ℂ) = 2 := map_ofNat (QuadField d).val 2
    simpa [Algebra.smul_def, quadGen, h_two] using
      congrArg (fun y : 𝔠.val ↦ ((y : QuadField d) : ℂ)) h_repr
  have h_real : quadGen d = m * a + n := mul_right_cancel₀ (b := (b 1 : ℂ))
    (by simp [b.ne_zero]) (by linear_combination h_omega - m * ha)
  simpa [quadGen, NeZero.ne] using congrArg im h_real

/-- For `d` a prime ≡ 7 mod 8 and `K = ℚ(√-d)`, every nonzero fractional ideal 𝔠 of K has a multiple
u𝔠, u ∈ ℂ^×, that is the lattice of a CM datum. Such a datum is a lattice stable under 𝓞_K with a
point t of order two such that ℘''(t) = 2 and ωt, ω̄t are not in it, where ω = (1 + √-d)/2, together
with a square root of 12℘(t). -/
lemma QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal [PrimeSevenModEight d]
    (𝔠 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ) :
    ∃ (C : CMLattice d) (u : ℂˣ), latticeModule C = scaledIdeal d (u, 𝔠) := by
  -- `𝔠` is a lattice `L 1` in `ℂ` stable under `𝓞_K`, hence under `ω = TauCeti.cmOmega d`;
  -- `PeriodPair.exists_isCMLattice_smul` gives a multiple `c • L 1 = L c` that is a CM lattice.
  let b : Basis (Fin 2) ℤ 𝔠.val :=
    finBasisOfFinrankEq ℤ 𝔠 (by rw [fractionalIdeal_rank, rank, finrank_eq_two])
  let L (c : ℂˣ) : PeriodPair := ⟨c * b 0, c * b 1, linearIndependent_mul_basis b c⟩
  have mem_iff (c : ℂˣ) (z : ℂ) : z ∈ (L c).lattice ↔ z ∈ scaledIdeal d (c, 𝔠) := by
    trans ∃ y : 𝔠.val, (c : ℂ) * y = z
    · refine mem_lattice.trans (.trans ?_ b.equivFun.symm.surjective.exists.symm)
      simp [L, field, Fin.exists_fin_succ_pi]
    · simp [mem_scaledIdeal]
  have h_smul (c : ℂˣ) (y : 𝓞 (QuadField d)) (z : ℂ) (hz : z ∈ (L c).lattice) :
      y • z ∈ (L c).lattice := (mem_iff c _).2 (smul_mem _ y ((mem_iff c z).1 hz))
  have hω : TauCeti.cmOmega d = quadGen d := by rw [TauCeti.cmOmega_def, quadGen, mul_comm]
  obtain ⟨c, t, a₁, hC⟩ := (L 1).exists_isCMLattice_smul (d := d) fun z hz ↦ by
    rw [hω]
    exact h_smul 1 (betaK d) z hz
  rw [show c • L 1 = L c by ext <;> simp [L]] at hC
  refine ⟨{
    periodPair := L c
    t := t
    a₁ := a₁
    g₂_eq := hC.isNormalizedPointed.g₂_eq
    mul_mem_of_quadInt := by
      rintro _ _ ⟨y, rfl⟩
      exact h_smul c y
    two_t_mem := by simpa [two_mul] using hC.isNormalizedPointed.two_mul_mem
    t_notMem := hC.isNormalizedPointed.notMem
    quadGen_mul_t_notMem := by
      rw [← hω]
      exact ⟨hC.isCMPoint.cmOmega_mul_notMem, hC.isCMPoint.conj_cmOmega_mul_notMem⟩
    a₁_sq := hC.isNormalizedPointed.a₁_sq }, c, Submodule.ext (mem_iff c)⟩

/-- If the fractional ideal 𝔠 has trivial class, then every 𝓞_K-submodule N of ℂ equals u𝔠N for
some u ∈ ℂ^×. -/
lemma QuadField.exists_eq_scaledIdeal_mul_of_mk_eq_one
    {𝔠 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ}
    (h𝔠 : ClassGroup.mk (QuadField d) 𝔠 = 1) (N : Submodule (𝓞 (QuadField d)) ℂ) :
    ∃ u : ℂˣ, N = scaledIdeal d (u, 𝔠) * N := by
  -- `𝔠` is principal, generated by `γ`; take `u = γ⁻¹`.
  obtain ⟨γ, hγ⟩ :
      ∃ γ : (QuadField d)ˣ, toPrincipalIdeal (𝓞 (QuadField d)) (QuadField d) γ = 𝔠 := by
    simpa using congrArg (ClassGroup.equiv (QuadField d)) h𝔠
  use γ⁻¹.map (QuadField d).val
  simp [scaledIdeal, ← hγ, map_span, span_mul_span, ← one_eq_span]

variable [PrimeSevenModEight d]

/-- The lattice of a CM datum is `u 𝔞` for some `u` in `ℂˣ` and nonzero fractional ideal `𝔞`. -/
lemma CMLattice.exists_latticeModule_eq_scaledIdeal (C : CMLattice d) :
    ∃ x : ℂˣ × (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ,
      latticeModule C = scaledIdeal d x := by
  -- Write `ω ω₂ = m ω₁ + n ω₂`. Then `ω₂ = ω₁ * (m / (ω - n))`, so the lattice is `ω₁` times the
  -- fractional ideal spanned by `1` and `m / (ω - n)`.
  obtain ⟨m, n, _⟩ : ∃ m n : ℤ, m * C.ω₁ + n * C.ω₂ = quadGen d * C.ω₂ :=
    mem_lattice.1 (C.mul_mem_of_quadInt quadGen_mem_quadInt C.ω₂_mem_lattice)
  have hn : quadGen d ≠ n := by simp [quadGen, Complex.ext_iff, NeZero.ne]
  have hω₂ : C.ω₁ * (m / (quadGen d - n)) = C.ω₂ := by grind
  have hω₁ : C.ω₁ ≠ 0 := C.indep.ne_zero 0
  use (.mk0 C.ω₁ hω₁, .mk0 (spanFinset _ {1, m / ((betaK d).1 - n)} id) (by simp))
  have h_span : latticeModule C = span (𝓞 (QuadField d)) {C.ω₁, C.ω₂} :=
    C.latticeModule.span_eq.symm.trans (span_span_of_tower ..)
  have h_coe : (((betaK d).1 : QuadField d) : ℂ) = quadGen d := rfl
  rw [h_span, ← hω₂]
  simp [scaledIdeal, map_span, span_mul_span, h_coe]

/-- For a nonzero fractional ideal `𝔠` and a CM datum with lattice `Λ`, some multiple `u 𝔠 Λ`,
`u` in `ℂˣ`, is the lattice of a CM datum. -/
lemma CMLattice.exists_latticeModule_eq_scaledIdeal_mul
    (𝔠 : (FractionalIdeal (𝓞 (QuadField d))⁰ (QuadField d))ˣ) (C : CMLattice d) :
    ∃ (D : CMLattice d) (u : ℂˣ), latticeModule D = scaledIdeal d (u, 𝔠) * latticeModule C := by
  -- if `C` has the lattice `Λ = v 𝔞` and `D` the lattice `u 𝔠 𝔞`, the latter is `(u / v) 𝔠 Λ`
  obtain ⟨⟨v, 𝔞⟩, hC⟩ := C.exists_latticeModule_eq_scaledIdeal
  obtain ⟨D, u, hD⟩ := QuadField.exists_cmLattice_latticeModule_eq_scaledIdeal (𝔠 * 𝔞)
  exact ⟨D, u / v, by simp [hC, hD, ← map_mul]⟩

/-- If the lattice Λ of C is u𝔞, with x = (u, 𝔞), then multiplication by u is an additive
isomorphism 𝔞 ≅ Λ. -/
def QuadField.latticeEquiv (h : latticeModule C = scaledIdeal d x) : x.2 ≃+ C.Λ :=
  AddEquiv.ofBijective
    (AddHom.mk (fun y ↦ ⟨x.1 * y, h.ge (mem_scaledIdeal.2 ⟨y, y.property, rfl⟩)⟩)
      (fun y z ↦ Subtype.ext (by simp [mul_add])))
    ⟨fun y z hyz ↦ Subtype.ext (by simpa using congrArg Subtype.val hyz),
      fun z ↦ by simpa [mem_scaledIdeal, Subtype.ext_iff] using h.le z.property⟩

/-- Let d be a prime ≡ 7 mod 8. If the lattice of C equals u𝔞, with x = (u, 𝔞), u ∈ ℂ^× and 𝔞 a
nonzero fractional ideal of K = ℚ(√−d), then its area is |u|²·N(𝔞)·√d/2. -/
lemma QuadField.area_eq_of_eq_scaledIdeal (hC : latticeModule C = scaledIdeal d x) :
    C.area = ‖x.1.val‖ ^ 2 * absNorm x.2.val * √d / 2 := by
  -- `1, betaK d` is a `ℤ`-basis `B` of the ring of integers.
  obtain ⟨P, hP_gen, hP_dim⟩ : ∃ P : PowerBasis ℤ (𝓞 (QuadField d)), P.gen = betaK d ∧ P.dim = 2 :=
    ⟨.ofAdjoinEqTop' (.of_finite ..) (different_eq_span_and_adjoin_betaK d).2,
      by simp [← PowerBasis.finrank, RingOfIntegers.rank, finrank_eq_two]⟩
  let B : Basis (Fin 2) ℤ (𝓞 (QuadField d)) := P.basis.reindex (finCongr hP_dim)
  have hB (i : Fin 2) : B i = betaK d ^ (i : ℕ) := by simp [B, hP_gen]
  let BK : Basis (Fin 2) ℚ (QuadField d) := B.localizationLocalization ℚ ℤ⁰ (QuadField d)
  -- `f` is division by `u = x.1`; it carries the lattice basis to a basis of the ideal `x.2`,
  -- whose determinant against `B` is the norm of the ideal up to sign.
  let f : C.Λ ≃+ x.2 := (latticeEquiv hC).symm
  have h_norm : |BK.det (Subtype.val ∘ C.latticeBasis.map f.toIntLinearEquiv)| = absNorm x.2.val :=
    abs_det_basis_change B x.2.val _
  have h_equiv (y : x.2.val) : (latticeEquiv hC y : ℂ) = x.1 * y := rfl
  have h_coord (z : C.Λ) : z.val = x.1 * (BK.repr (f z) 0 + BK.repr (f z) 1 * quadGen d) := by
    have h_sum : z.val = x.1 * ((∑ i, BK.repr (f z) i • BK i : QuadField d) : ℂ) := by
      rw [BK.sum_repr, ← h_equiv, AddEquiv.apply_symm_apply]
    have h_two : ((2 : QuadField d) : ℂ) = 2 := map_ofNat (QuadField d).val 2
    simpa [Fin.sum_univ_two, BK, hB, Rat.smul_def, h_two, quadGen] using h_sum
  rw [area, ← latticeBasis_zero, ← latticeBasis_one, ← h_norm, ← sq_eq_sq₀ (by simp) (by bound)]
  -- Compare squares. In coordinates `zⱼ = u (aⱼ + bⱼ ω)` one has
  -- `im (conj z₀ * z₁) = |u|² (a₀ b₁ - a₁ b₀) im ω`, and `im ω = √d / 2`.
  simp [h_coord, BK, det, Matrix.det_succ_row_zero, toMatrix, div_eq_mul_inv, field, quadGen,
    normSq, Complex.sq_norm, -Real.sq_sqrt]
  ring

end New

/-!
## Good reduction of the CM curve
-/

section GoodReduction

open PeriodPair

namespace New

namespace CMLattice

variable {d : ℕ} (C : CMLattice d) [PrimeSevenModEight d]

/-- The underlying period pair and distinguished order-two point of a CM lattice satisfy Tau Ceti's
`PeriodPair.IsCMPoint`. -/
private lemma isCMPoint : C.periodPair.IsCMPoint d C.t := by
  have hω : TauCeti.cmOmega d = quadGen d := by rw [TauCeti.cmOmega_def, quadGen, mul_comm]
  exact ⟨fun hl ↦ by rw [hω]; exact C.mul_mem_of_quadInt quadGen_mem_quadInt hl,
    by simpa [two_mul] using C.two_t_mem,
    by rw [hω]; exact C.quadGen_mul_t_notMem.1,
    by rw [hω]; exact C.quadGen_mul_t_notMem.2⟩

/-- Let `C` be a CM lattice for a prime `d ≡ 7 mod 8`, normalised so that its point `t` of order two
has `℘''(t) = 2`, and let `ι` be a ring homomorphism `ℂ → ℂ_[p]`. Then `a₁⁴ - 64`, where
`a₁² = 12 ℘(t)`, has norm `1`. This number is the discriminant `g₂³ - 27 g₃²` of the lattice
(`disc_eq`).

This is the unit property of Siegel units (Ramachandra; [Robert, *Unités elliptiques et formules
pour le nombre de classes des extensions abéliennes d'un corps quadratique imaginaire*
(§2.3, Remarque after Théorème 2, p. 18)][robert1973]) at the point `t` of order two only,
expressed as norm 1 of the normalised discriminant under every ring homomorphism `ℂ → ℂ_[p]`. -/
lemma norm_disc_eq_one {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) : ‖ι C.a₁ ^ 4 - 64‖ = 1 :=
  PeriodPair.IsCMLattice.norm_map_pow_four_sub_sixty_four_eq_one ‹PrimeSevenModEight d›.mod_eight
    (Fact.out (p := d.Prime)).squarefree
    ⟨⟨C.t_notMem, by simpa [two_mul] using C.two_t_mem, C.g₂_eq, C.a₁_sq⟩, C.isCMPoint⟩ ι

end CMLattice

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {x y : K}

/-- In an ultrametric normed field, an element of the form `x u + y v` with `x, y` integral and
`‖u‖, ‖v‖ < 1` has norm `< 1`. -/
lemma norm_lt_one_of_eq_mul_add_mul (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) {u v z : K}
    (hz : z = x * u + y * v) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) : ‖z‖ < 1 := by
  subst hz
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · exact (norm_mul x u).trans_lt ((mul_le_of_le_one_left (norm_nonneg u) hx).trans_lt hu)
  · exact (norm_mul y v).trans_lt ((mul_le_of_le_one_left (norm_nonneg v) hy).trans_lt hv)

end New

end GoodReduction

end
