module

import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.Root.Lemma
public import Mathlib.LinearAlgebra.Matrix.Swap
public import TauCeti.RingTheory.MvPolynomial.GaussFiltration
public import New.UpperBound.ElementaryDivisors.TwistingData

/-!
# Gauss filtrations and the root lemma

The group GL_k(W) acts on polynomials over R in variables x_{b,s} (b < k, s ∈ ℤ/N) through a
`New.FrobeniusCycle`: a power P of a prime p, ring maps ι_s : W → R with ι_{s+1} ≡ ι_s^P mod p,
and w in R with w² = p. The indices s ∈ ℤ/N are called letters and are alternately even and odd.
This file bridges `New.FrobeniusCycle` to the Gauss filtration and root lemma in Tau Ceti.

* `New.IsRealFiltration`, `New.adicFiltration`, `New.gaussFiltration`: multiplicative filtrations
  indexed by ℝ, the w-adic one, and the Gauss filtration on polynomials with weighted variables.
* `New.rootSL`: the subgroup `SL₂(W)` placed in rows and columns `a`, `a'` of `GL_k(W)`.
* `New.FrobeniusCycle.mem_gaussFiltration_sub_defect_div_three`: a large defect forces a divisible
  coefficient in `SL₂(W)`-invariant Gauss filtration levels.
* `New.FrobeniusCycle.weight_defectWeight_nonpos_of_least`: the root lemma over a field of
  characteristic `T.p`.

Notions from other files:
* `New.FrobeniusCycle.polyAction`: the action of GL_k(W) on polynomials in the variables x_{b,s}; g
  sends x_{b,s} to ∑_c (g_s)_{cb} x_{c,s}, where g_s is ι_s(g) for even letters s and ι_s of the
  inverse transpose of g for odd s.
* `New.levi`: the Levi subgroup of a labelling τ of the indices, the matrices in GL_k(W) whose (i,j)
  entry vanishes whenever τ(i) ≠ τ(j).
* `New.FrobeniusCycle.rootVar`: for indices a, a' and a letter s, the variable (a',s) if s is even
  and (a,s) if s is odd.
* `New.FrobeniusCycle.defectWeight`: at a letter i along a root (a, a'), the weight of x_{b,s} is a
  signed multiple of P^((s - i) mod N) / (q - 1) at the variables X_s, Y_s and 0 elsewhere, plus 1
  at Y_i; the sum of these weights over a monomial is its defect.

## Relation to the literature

The group SL₂(W), placed in two rows and columns of GL_k(W), acts on polynomials in a circle of
variable sets, alternately by Frobenius twists and by inverse transposes, and a term that is least
for valuation plus a suitable weight among all translates has exponents obeying linear inequalities.
Other files use them to bound the elementary divisors of the Hecke operator. Twisted Dickson forms
on Frobenius twists of symmetric powers, weight inequalities via the Lang map, and the count of
zeros against degree are known in the literature. Related work: Ghate–Jana, Modular representations
of GL2(F_q) using calculus, 2025; Imai–Koskivirta, Automorphic vector bundles on the stack of
G-zips, 2021; Bombieri, Counting points on curves over finite fields, Sém. Bourbaki 430, 1973.
-/

@[expose] public section

namespace New

/-! ### Filtrations and Gauss weights -/

/-- A decreasing multiplicative filtration of a commutative ring by additive subgroups F_t, t
real: 1 ∈ F_0, F_s·F_t ⊆ F_{s+t}, and F_t ⊆ F_s for s ≤ t. -/
class IsRealFiltration {R : Type} [CommRing R] (F : ℝ → AddSubgroup R) extends
    SetLike.GradedMonoid F where
  /-- The filtration is decreasing: `F t ≤ F s` for `s ≤ t`. -/
  antitone : Antitone F

open MvPolynomial Matrix Finsupp IsRealFiltration

section Filtration

variable {σ : Type*} {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

/-- For a ring element `w` and real `t`, the additive subgroup of elements divisible by `w` to the
power `max(⌈t⌉, 0)`. -/
@[simp] abbrev adicFiltration (w : R) (t : ℝ) : AddSubgroup R :=
  TauCeti.adicFiltration w t

/-- Membership in the adic filtration: `x ∈ adicFiltration w t` if and only if `w ^ ⌈t⌉₊ ∣ x`. -/
lemma mem_adicFiltration_iff {w : R} {t : ℝ} {x : R} : x ∈ adicFiltration w t ↔ w ^ ⌈t⌉₊ ∣ x :=
  TauCeti.mem_adicFiltration_iff

instance (w : R) : IsRealFiltration (adicFiltration w) where
  toGradedMonoid := TauCeti.adicFiltration.gradedMonoid w
  antitone := TauCeti.antitone_adicFiltration w

/-- The Gauss filtration: for subgroups `F t` of `R` and weights `c` of the variables, the additive
group of polynomials whose coefficient at each `x ^ α` lies in `F (t - c · α)`. -/
def gaussFiltration (F : ℝ → AddSubgroup R) (c : σ → ℝ) (t : ℝ) :
    AddSubgroup (MvPolynomial σ R) where
  carrier := {f : MvPolynomial σ R | ∀ α : σ →₀ ℕ, f.coeff α ∈ F (t - weight c α)}
  add_mem' hf hg α := by
    simpa only [AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply] using
      add_mem (hf α) (hg α)
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero,
      Pi.zero_apply, zero_mem, implies_true]
  neg_mem' := by
    simp only [Set.mem_ofPred_eq, AddMonoidAlgebra.coeff_neg, FunLike.coe_neg,
      Pi.neg_apply, neg_mem_iff, imp_self, implies_true]

private lemma gaussFiltration_eq (F : ℝ → AddSubgroup R) (c : σ → ℝ) :
    gaussFiltration F c = TauCeti.gaussFiltration F c :=
  funext fun _ ↦ AddSubgroup.ext fun _ ↦ TauCeti.mem_gaussFiltration_iff.symm

variable {F : ℝ → AddSubgroup R} {c : σ → ℝ} {w : R} {t : ℝ}

/-- Membership criterion for the Gauss filtration on multivariate polynomials. -/
lemma mem_gaussFiltration_iff {f : MvPolynomial σ R} :
    f ∈ gaussFiltration F c t ↔ ∀ α : σ →₀ ℕ, f.coeff α ∈ F (t - weight c α) := Iff.rfl

/-- If `t ≤ 0` whenever `x ≠ 0`, then `x ∈ adicFiltration w t`. -/
lemma mem_adicFiltration_of_nonpos {x : R} (h_nonpos : x ≠ 0 → t ≤ 0) :
    x ∈ adicFiltration w t :=
  TauCeti.mem_adicFiltration_of_nonpos h_nonpos

/-- The term `x * X ^ α` lies in the level `t` of the Gauss filtration if `x` lies in
`F (t - c · α)`. -/
lemma monomial_mem_gaussFiltration {α : σ →₀ ℕ} {x : R} (hx : x ∈ F (t - weight c α)) :
    monomial α x ∈ gaussFiltration F c t := by
  rw [gaussFiltration_eq]
  exact TauCeti.monomial_mem_gaussFiltration hx

/-- If `x ∈ F t`, then `C x ∈ gaussFiltration F c t`. -/
lemma C_mem_gaussFiltration {x : R} (hx : x ∈ F t) :
    (C x : MvPolynomial σ R) ∈ gaussFiltration F c t := by
  rw [gaussFiltration_eq]
  exact TauCeti.C_mem_gaussFiltration hx

instance {σ R : Type} [CommRing R] {F : ℝ → AddSubgroup R} {c : σ → ℝ} [IsRealFiltration F] :
    IsRealFiltration (gaussFiltration F c) where
  toGradedMonoid := (gaussFiltration_eq F c).symm ▸ TauCeti.gaussFiltration.gradedMonoid
  antitone := (gaussFiltration_eq F c).symm ▸
    TauCeti.antitone_gaussFiltration IsRealFiltration.antitone

/-- Substitution preserves any nonnegative gain `δ`.
Let `G` be a filtration of the `R`-algebra `A` such that the
algebra map sends `F t` into `G t`, and let `f` lie in the level `t` of the Gauss filtration for
`F` and the weights `c` of the variables. Let `χ`, `ψ` be substitutions with `χ X_i` in `G (c i)`
and `ψ X_i - χ X_i` in `G (c i + δ)`. Then `ψ f` lies in `G t` and `ψ f - χ f` in
`G (t + δ)`. -/
lemma algHom_sub_mem_gaussFiltration_of_gain {δ : ℝ} (hδ : 0 ≤ δ)
    (χ : MvPolynomial σ R →ₐ[R] A) (G : ℝ → AddSubgroup A)
    [IsRealFiltration G] {f : MvPolynomial σ R} (hf : f ∈ gaussFiltration F c t)
    (hχ : ∀ i : σ, χ (X i) ∈ G (c i)) (ψ : MvPolynomial σ R →ₐ[R] A)
    (hψ : ∀ i : σ, ψ (X i) - χ (X i) ∈ G (c i + δ))
    (hF : ∀ {s : ℝ} {x : R}, x ∈ F s → algebraMap R A x ∈ G s) :
    ψ f ∈ G t ∧ ψ f - χ f ∈ G (t + δ) :=
  TauCeti.algHom_sub_mem_of_mem_gaussFiltration χ G IsRealFiltration.antitone
    (TauCeti.mem_gaussFiltration_iff.mpr (mem_gaussFiltration_iff.mp hf)) hχ ψ hδ hψ hF

end Filtration

/-! ### One root and one letter -/

section Root

variable {k : ℕ} {W : Type} [CommRing W] {a a' : Fin k}

/-- The group `SL₂(W)` placed in the rows and columns `a`, `a'` of `GL_k(W)`: the matrices of
determinant `1` that agree with the identity matrix at `(i, j)` unless both `i` and `j` are among
`a`, `a'`. It is trivial for `a = a'`. -/
def rootSL (W : Type) [CommRing W] (a a' : Fin k) : Subgroup (GL (Fin k) W) :=
  agreeWithOneOn (fun i j : Fin k ↦ (i ≠ a ∧ i ≠ a') ∨ (j ≠ a ∧ j ≠ a')) W
    (fun _ _ _ hij ↦ hij.imp .inl .inr) ⊓ GeneralLinearGroup.det.ker

/-- Under `τ a = τ a'`, the subgroup `rootSL W a a'` lies in the Levi subgroup `levi W τ`. -/
lemma rootSL_le_levi {τ : Fin k → ℕ} (hτ : τ a = τ a') : rootSL W a a' ≤ levi W τ :=
  fun _ hg i j hij ↦ (hg.1 i j <| by
    by_cases hi : i = a ∨ i = a'
    · refine .inr ⟨fun h ↦ hij ?_, fun h ↦ hij ?_⟩ <;>
        rcases hi with rfl | rfl <;> subst h <;> first | rfl | exact hτ | exact hτ.symm
    · exact .inl (not_or.1 hi)).trans (one_apply_ne (ne_of_apply_ne τ hij))

end Root

/-! ### Consequences -/

variable {R : Type} {N k : ℕ} {W : Type} [CommRing R] [NeZero N] [CommRing W] [IsLocalRing W]

/-- The translate of a polynomial `f` by `g` in `GL_k(W)` has total degree at most that of `f`. -/
lemma FrobeniusCycle.totalDegree_polyAction_le (T : FrobeniusCycle N W R) (g : GL (Fin k) W)
    (f : MvPolynomial (Fin k × ZMod N) R) : (T.polyAction g f).totalDegree ≤ f.totalDegree := by
  rw [← T.twistedAction_toTauCeti g]
  exact T.toTauCeti.totalDegree_twistedAction_le g f

/-- For the variable weights `fun x ↦ depth x - T.defectWeight i a a' x / 3`, the weight of `α` is
`weight depth α` minus a third of `weight (T.defectWeight i a a') α`. -/
lemma FrobeniusCycle.weight_sub_defectWeight_div_three (T : FrobeniusCycle N W R) {a a' : Fin k}
    (i : ZMod N) (depth : Fin k × ZMod N → ℝ) (α : Fin k × ZMod N →₀ ℕ) :
    weight (fun x : Fin k × ZMod N ↦ depth x - T.defectWeight i a a' x / 3) α =
      weight depth α - weight (T.defectWeight i a a') α / 3 := by
  simp only [weight_eq_sum, nsmul_eq_mul, mul_sub, mul_div, Finset.sum_sub_distrib,
    ← Finset.sum_div]

/-- A large defect forces a divisible coefficient. In each letter `s ∈ ℤ/N` let
`Y_s = T.rootVar a a' s` be the variable `(a', s)` for even and `(a, s)` for odd `s`, and
`X_s = T.rootVar a' a s` the other of the two. Let `depth` be weights of the variables that rise by
`1` from `X_s` to `Y_s` in each letter. If in all translates of `f` by `SL₂(W)` in the rows and
columns `a`, `a'` each term has order for `w = T.sqrtPrime` plus depth at least `v₀`, then each term
of `f` has order plus depth at least `v₀` plus a third of its defect at the letter `i` along the
root `(a, a')`. -/
theorem FrobeniusCycle.mem_gaussFiltration_sub_defect_div_three (T : FrobeniusCycle N W R)
    {a a' : Fin k} (i : ZMod N) {depth : Fin k × ZMod N → ℝ}
    (h_step : ∀ s : ZMod N, depth (T.rootVar a a' s) - depth (T.rootVar a' a s) = 1)
    {v₀ : ℝ} {f : MvPolynomial (Fin k × ZMod N) R}
    (hf : ∀ g ∈ rootSL W a a', T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) depth
      v₀) :
    f ∈ gaussFiltration (adicFiltration T.sqrtPrime)
      (fun x : Fin k × ZMod N ↦ depth x - T.defectWeight i a a' x / 3) v₀ := by
  have ha : a ≠ a' := by
    rintro rfl
    have := h_step 0
    linarith
  -- Transfer the hypothesis and conclusion along `T.toTauCeti`.
  have h_res := T.toTauCeti.mem_gaussFiltration_sub_defect_div_three i (v₀ := v₀) (f := f)
    (fun s ↦ by rw [T.toTauCeti.posIndex_eq_ite, T.toTauCeti.negIndex_eq_ite]; exact h_step s)
    fun g hg ↦ by
      have hg' : g ∈ rootSL W a a' :=
        ⟨(TauCeti.mem_rootSL_iff.mp hg).1, Units.ext (TauCeti.mem_rootSL_iff.mp hg).2⟩
      rw [T.twistedAction_toTauCeti]
      simpa only [gaussFiltration_eq, FrobeniusCycle.toTauCeti] using hf g hg'
  simp_rw [← T.defectWeight_eq_toTauCeti ha] at h_res
  simpa only [gaussFiltration_eq, FrobeniusCycle.toTauCeti] using h_res

/-- The root lemma for weights that rise by `1`, over a field of characteristic `T.p`.
Let `height` be weights of the variables that rise by `1` from `X_s = T.rootVar a' a s` to
`Y_s = T.rootVar a a' s` in each letter `s ∈ ℤ/N`; these are the variables with index `a`, `a'` for
even `s` and in reverse order for odd `s`. A term of `f` whose height is least among the terms of
all translates of `f` by `SL₂(W)` in the rows and columns `a`, `a'` has defect at most `0`. -/
lemma FrobeniusCycle.weight_defectWeight_nonpos_of_least {a a' : Fin k} {K : Type} [Field K]
    (T : FrobeniusCycle N W K) [CharP K T.p] (i : ZMod N)
    {height : Fin k × ZMod N → ℝ}
    (h_step : ∀ s : ZMod N, height (T.rootVar a a' s) - height (T.rootVar a' a s) = 1)
    {f : MvPolynomial (Fin k × ZMod N) K} {α : Fin k × ZMod N →₀ ℕ}
    (h_least : ∀ g ∈ rootSL W a a',
      T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) height (weight height α))
    (hα : f.coeff α ≠ 0) : weight (T.defectWeight i a a') α ≤ 0 := by
  have w_zero : T.sqrtPrime = 0 := (pow_eq_zero_iff two_ne_zero).1
    (T.sqrtPrime_sq.trans (CharP.cast_eq_zero K _))
  -- At a least-weight term, positive defect would force its coefficient to be divisible by zero.
  have hmem := T.mem_gaussFiltration_sub_defect_div_three i h_step h_least α
  rw [mem_adicFiltration_iff, w_zero, T.weight_sub_defectWeight_div_three] at hmem
  by_contra! hpos
  have hceil : 0 < ⌈weight height α - (weight height α - weight (T.defectWeight i a a') α / 3)⌉₊ :=
    Nat.ceil_pos.2 (by linarith)
  exact hα (by simpa only [zero_pow hceil.ne', zero_dvd_iff] using hmem)

end New
