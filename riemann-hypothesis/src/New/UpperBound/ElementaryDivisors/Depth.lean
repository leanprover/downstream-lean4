module

import TauCeti.Algebra.BigOperators.Finset.LayerCake
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.DeepCost
import TauCeti.RingTheory.MvPolynomial.LinearSubst
public import New.UpperBound.ElementaryDivisors.TwistingData

/-!
# Few forms have only deep translates

Let `T` be a Frobenius cycle over a field `K` of characteristic `p`. The space
`New.FrobeniusCycle.deepForms` consists of the forms all of whose translates have only monomials of
depth at least `δ`. Tau Ceti's cost theorem gives such a nonzero form a monomial of large weighted
degree (`New.FrobeniusCycle.exists_le_weight_of_mem_deepForms`). The sum of these degrees bounds the
sum of the dimensions of these spaces (`New.FrobeniusCycle.sum_finrank_deepForms_le`). With
`New.FrobeniusCycle.exists_originFunctions_factorization_det_dvd`, the bound leads to the theorem on
elementary divisors, `New.FrobeniusCycle.elementary_divisors`.

Notions from other files:
* `New.FrobeniusCycle N W K`: a prime `p` with a power `P`, ring maps `embedding s : W → K` for the
  letters `s` in `ZMod N`, which are alternately even and odd, and a residue field of `W` with
  `q = P ^ N` elements.
* `New.FrobeniusCycle.deepIndicator`: the indicator of the variables `(b, s)` that are deep for `r`,
  that is, `s` is even and `r ≤ b`, or `s` is odd and `b < r`.
* `New.Exponents N k n`, `New.polyOfCoeffs`: the exponents of the monomials in the variables
  `(b, s)` of degree `n` in each letter, and the polynomial with given coefficients at them.
* `New.FrobeniusCycle.polyAction`: the action of `GL_k(W)` on polynomials in the variables `(b, s)`.

## Main definitions and results

* `New.FrobeniusCycle.exists_le_weight_of_mem_deepForms`: a non-zero form in
  `New.FrobeniusCycle.deepForms` has a monomial of large weight.
* `New.FrobeniusCycle.sum_finrank_deepForms_le`: the dimensions of the spaces of forms all of whose
  translates have depth at least `1, 2, …, M` add up to at most `New.FrobeniusCycle.divisorConstant`
  times the number of exponents.

## Relation to the literature

See `New.UpperBound.ElementaryDivisors.DefectCount` for related work.
-/

@[expose] public section

noncomputable section

/-! ## Deep forms have a monomial of large weight -/

namespace New.FrobeniusCycle

open MvPolynomial Matrix Finset Finsupp IsLocalRing Fintype Ideal

section DeepForms

variable {N k : ℕ} {W K : Type} [CommRing W] [IsLocalRing W] [Field K] (T : FrobeniusCycle N W K)

/-- The local deep indicator takes value one exactly on the deep variables of the Tau Ceti cycle. -/
private theorem deepIndicator_eq_ite_isDeep (r : ℕ) (v : Fin k × ZMod N) :
    T.deepIndicator r v = if T.toTauCeti.IsDeep r v then 1 else 0 := by
  simp only [deepIndicator, TauCeti.FrobeniusCycle.isDeep_iff, toTauCeti]
  cases h_even : T.isEven v.2 <;> by_cases hr : r ≤ (v.1 : ℕ) <;> simp [hr]

/-- For every `r` and every index `b`, the variable `(b, s)` is deep for half of the letters `s` in
`ZMod N`: even and odd letters (`T.isEven`) alternate, and `T.deepIndicator r (b, s)` is `1` if `s`
is even and `r ≤ b`, or `s` is odd and `b < r`, and `0` otherwise. -/
theorem sum_deepIndicator [NeZero N]
    (r : ℕ) (b : Fin k) : ∑ s : ZMod N, T.deepIndicator r (b, s) = N / 2 := by
  have h := T.toTauCeti.two_mul_sum_isDeep r b
  simp_rw [← T.deepIndicator_eq_ite_isDeep] at h
  omega

end DeepForms

section Weight

variable {N k : ℕ} {W K : Type} [CommRing W] [IsLocalRing W] [Field K] [NeZero N]
  (T : FrobeniusCycle N W K)

/-- Let `K` have characteristic `p` and `2 r ≤ k`. A non-zero `F` in `T.deepForms k n r τ` has
`F β ≠ 0` for a monomial `β` of weight at least `τ`. The weight is the sum over the variables of the
exponent (`exponentOf β`) times `P ^ (-2 r)` for a deep variable with `2 r ≤ b`, `1 / P` for a deep
one with `b < 2 r`, and `0` for the others. -/
theorem exists_le_weight_of_mem_deepForms [CharP K T.p] {n r τ : ℕ}
    {F : Exponents N k n → K} (hk : 2 * r ≤ k)
    (hF : F ∈ T.deepForms k n r τ) (hF_ne : F ≠ 0) :
    ∃ β : Exponents N k n,
      F β ≠ 0 ∧
      τ ≤ (exponentOf β).weight fun v : Fin k × ZMod N ↦
          (T.deepIndicator r v / T.P ^ (if 2 * r ≤ v.1 then 2 * r else 1) : ℝ) := by
  classical
  -- The same cycle, read in Tau Ceti's form. Its cost theorem is the statement below.
  let cycle := T.toTauCeti
  have hInd (v : Fin k × ZMod N) :
      T.deepIndicator r v = if cycle.IsDeep r v then 1 else 0 :=
    T.deepIndicator_eq_ite_isDeep r v
  -- Exponents of degree `n` in each letter are Tau Ceti's exponents.
  let e : Exponents N k n ≃ TauCeti.FrobeniusCycle.Exponent N k n :=
    { toFun := fun β ↦ ⟨exponentOf β, fun s ↦ by
        have hmem := (mem_finsuppAntidiag'.mp (β s).property).1
        simpa [exponentOf, Finsupp.sum_fintype] using hmem⟩
      invFun := fun γ ↦ fun s ↦
        ⟨Finsupp.equivFunOnFinite.symm (fun b : Fin k ↦ γ.val (b, s)),
          by
            rw [mem_finsuppAntidiag']
            refine ⟨?_, by simp⟩
            simpa [Finsupp.sum_fintype] using γ.property s⟩
      left_inv := fun β ↦ by
        ext s b
        simp [exponentOf]
      right_inv := fun γ ↦ by
        ext x
        simp [exponentOf] }
  have hcoe (β : Exponents N k n) : (e β).val = exponentOf β := rfl
  -- The coefficient of the form at `β` is the coefficient of its polynomial at `x ^ β`.
  have hcoeff (H : Exponents N k n → K) (β : Exponents N k n) :
      (polyOfCoeffs H).coeff (exponentOf β) = H β := by
    simp [polyOfCoeffs, coeff_monomial, exponentOf.injective.eq_iff]
  -- Each letter matrix takes the coefficient of the same transformed monomial.
  have hvec (g : GL (Fin k) W) (H : Exponents N k n → K) (β : Exponents N k n) :
      (T.letterRep n g *ᵥ H) β = (cycle.letterRep n g *ᵥ (H ∘ e.symm)) (e β) := by
    refine Fintype.sum_equiv e _ _ fun γ ↦ ?_
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    apply congrArg (· * H γ)
    have hsingle : polyOfCoeffs (R := K) (Pi.single γ 1) = monomial (exponentOf γ) 1 := by
      simp [polyOfCoeffs, Pi.single_apply, apply_ite]
    rw [TauCeti.FrobeniusCycle.letterRep_apply, hcoe, hcoe, T.twistedAction_toTauCeti,
      ← hsingle, T.polyAction_polyOfCoeffs, hcoeff]
    simp
  -- Depth is the degree in the deep variables, for either description of them.
  have hdepth (β : Exponents N k n) :
      T.depth k n r β = cycle.depth r (exponentOf β) := by
    rw [depth, TauCeti.FrobeniusCycle.depth_apply, Finsupp.weight_apply]
    refine Finsupp.sum_congr (fun v _ ↦ ?_)
    simp only [hInd]
    split_ifs <;> simp
  -- The constant labelling has the whole of `GL_k` as its Levi subgroup.
  have hlevi (g : GL (Fin k) W) : g ∈ levi W (0 : Fin k → ℕ) := by
    simp [levi, Subgroup.copy]
  have hG : F ∘ e.symm ∈ cycle.deepForms k n r τ := by
    rw [TauCeti.FrobeniusCycle.mem_deepForms_iff]
    intro g γ
    obtain ⟨β, rfl⟩ := e.surjective γ
    rw [hcoe, ← hdepth, ← hvec]
    have hmem : ∀ g ∈ levi W (0 : Fin k → ℕ), ∀ β,
        T.depth k n r β < τ → (T.letterRep n g *ᵥ F) β = 0 := by
      simpa [deepForms, translatesIn, Ideal.mem_bot] using hF
    exact hmem g (hlevi g) β
  have hG_ne : F ∘ e.symm ≠ 0 := fun h ↦ hF_ne <| by
    ext β
    simpa [e.right_inv] using congrFun h (e β)
  obtain ⟨γ, hγ, hcost⟩ := cycle.exists_le_weight_of_mem_deepForms hk hG hG_ne
  obtain ⟨β, rfl⟩ := e.surjective γ
  refine ⟨β, by simpa using hγ, hcost.trans_eq ?_⟩
  refine congrArg (fun w : Fin k × ZMod N → ℝ ↦ (exponentOf β).weight w) ?_
  funext v
  have hpow : (cycle.P : ℝ) = (T.p : ℝ) ^ T.frobExp := by
    simp [cycle, toTauCeti, TauCeti.FrobeniusCycle.P_def]
  rw [hInd v]
  by_cases hv : cycle.IsDeep r v <;> by_cases hb : 2 * r ≤ (v.1 : ℕ) <;>
    simp [hb, hpow, div_eq_mul_inv, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul]

end Weight

end New.FrobeniusCycle

/-! ## Dimension counts for forms of large depth -/

section DepthCount

open Finset Module Finsupp Nat

/-- The number `N n (P ^ (-2 r) + r ^ 2 / (k P))`, for `N` letters, `k` variables and degree `n` in
each letter, the prime power `P = T.P`, and the index `r` at which deep and shallow variables change
places. In `New.FrobeniusCycle.sum_finrank_deepForms_le`, over a field of characteristic `p` and for
`2 r ≤ k`, it bounds, up to the factor of the number of exponents, the sum of the dimensions of
the spaces of forms all of whose translates are deep. -/
def New.FrobeniusCycle.divisorConstant {N : ℕ} {W R : Type} [CommRing W] [IsLocalRing W]
    [CommRing R] (T : FrobeniusCycle N W R) (k n r : ℕ) : ℝ :=
  N * n * (1 / T.P ^ (2 * r) + r ^ 2 / (k * T.P))

/-- `T.divisorConstant k n r` depends on `T` only through `P`, so it is unchanged when the Frobenius
cycle is pushed forward along a ring map. -/
lemma New.FrobeniusCycle.divisorConstant_map {N : ℕ} {W R R' : Type} [CommRing W] [IsLocalRing W]
    [CommRing R] [CommRing R'] (f : R →+* R') (T : FrobeniusCycle N W R) (k n r : ℕ) :
    (T.map f).divisorConstant k n r = T.divisorConstant k n r :=
  rfl

/-- The sum over all exponents (`New.Exponents`) of the entry at the variable `(a, s)` equals
the sum of the entries at `(b, s)`: swapping the rows `a` and `b` permutes the monomials. -/
private lemma New.sum_exponentOf_eq_sum_exponentOf {N k : ℕ} [NeZero N] (n : ℕ) (a b : Fin k)
    (s : ZMod N) :
    ∑ β : Exponents N k n, (exponentOf β (a, s) : ℝ) =
      ∑ β : Exponents N k n, (exponentOf β (b, s) : ℝ) := by
  let swapRows : Equiv.Perm (Monomials (Fin k) n) :=
    Equiv.Perm.subtypePerm (equivCongrLeft (Equiv.swap a b)).symm fun α ↦ by
      simp only [mem_finsuppAntidiag']
      simp
  have h_swap (β : Exponents N k n) : exponentOf (swapRows ∘ β) (a, s) = exponentOf β (b, s) := by
    simp [swapRows, exponentOf]
  rw [← swapRows.bijective.comp_left.sum_comp]
  simp only [h_swap]

/-- By symmetry in the variables, the entry at any variable `x = (b, s)` has the mean `n / k` over
all exponents (`New.Exponents`: `N`-tuples of exponents of monomials of degree `n` in `k` variables,
read at `x` by `New.exponentOf`). -/
lemma New.mul_sum_exponentOf {N k : ℕ} [NeZero N] (n : ℕ) (x : Fin k × ZMod N) :
    k * ∑ β : Exponents N k n, (exponentOf β x : ℝ) =
      Fintype.card (Monomials (Fin k) n) ^ N * n := by
  have h_symm := New.sum_exponentOf_eq_sum_exponentOf (N := N) n (k := k)
  calc k * ∑ β : Exponents N k n, (exponentOf β x : ℝ)
      = ∑ b : Fin k, ∑ β : Exponents N k n, (exponentOf β (b, x.2) : ℝ) := by
        simp [h_symm _ x.1]
    _ = ∑ β : Exponents N k n, (n : ℝ) := by
        simp [Finset.sum_comm (γ := Fin k), exponentOf, ← cast_sum, ← degree_eq_sum,
          Monomials.degree_eq]
    _ = Fintype.card (Monomials (Fin k) n) ^ N * n := by simp

/-- If every nonzero vector of a subspace `S` of functions on `ι` is nonzero at some point of a
finite set `s`, then `dim S ≤ #s`. -/
lemma New.finrank_le_card_of_forall_exists_ne_zero {K ι : Type*} [DivisionRing K]
    {S : Submodule K (ι → K)} {s : Finset ι} (hS : ∀ F ∈ S, F ≠ 0 → ∃ β ∈ s, F β ≠ 0) :
    finrank K S ≤ #s := by
  rw [← Fintype.card_coe, ← finrank_fintype_fun_eq_card K]
  let res : S →ₗ[K] s → K := (LinearMap.funLeft K K ((↑) : s → ι)).domRestrict S
  refine res.finrank_le_finrank_of_injective
    ((injective_iff_map_eq_zero res).2 fun F hF ↦ Subtype.ext ?_)
  by_contra h_ne
  obtain ⟨β, hβ, h_value⟩ := hS F F.property h_ne
  exact h_value (by simpa [res] using congrFun hF ⟨β, hβ⟩)

variable {N k : ℕ} [NeZero N] {W K : Type} [CommRing W] [IsLocalRing W] [Field K]

/-- The variable `x = (b, s)` is deep if `s` is even and `r ≤ b`, or `s` is odd and `b < r`. Give a
deep variable the cost `1 / P ^ (2 r)` if `2 r ≤ b` and `1 / P` otherwise, and the other variables
the cost `0`. The costs add up to at most `N (k / P ^ (2 r) + r ^ 2 / P)`. -/
lemma New.FrobeniusCycle.sum_deepIndicator_div_le (T : FrobeniusCycle N W K) {r : ℕ} :
    ∑ x : Fin k × ZMod N, (T.deepIndicator r x / T.P ^ (if 2 * r ≤ x.1 then 2 * r else 1) : ℝ) ≤
      N * (k / T.P ^ (2 * r) + r ^ 2 / T.P) := by
  -- Each index `b` is deep in `N / 2` letters; at most `k` indices have `2 r ≤ b`, and at most
  -- `2 r` indices have `b < 2 r`.
  have h_row (b : Fin k) :
      ∑ s : ZMod N, (T.deepIndicator r (b, s) / T.P ^ (if 2 * r ≤ b.val then 2 * r else 1) : ℝ) =
        (N / 2 : ℕ) / T.P ^ (if 2 * r ≤ b.val then 2 * r else 1) := by
    rw [← T.sum_deepIndicator r b, cast_sum, Finset.sum_div]
  have hr_sq : (r : ℝ) ≤ r ^ 2 := mod_cast Nat.le_self_pow two_ne_zero r
  have hN_half : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
    simpa only [Nat.cast_ofNat] using (Nat.cast_div_le (α := ℝ) (m := N) (n := 2))
  have hP_nonneg : (0 : ℝ) ≤ T.P := Nat.cast_nonneg _
  have h_card : (#{b : Fin k | 2 * r ≤ b.val} : ℝ) ≤ k := Nat.cast_le.mpr (card_finset_fin_le _)
  calc _ = #{b : Fin k | 2 * r ≤ b.val} * ((N / 2 : ℕ) / (T.P : ℝ) ^ (2 * r)) +
          (min k (2 * r) : ℕ) * ((N / 2 : ℕ) / T.P) := by
        simp only [Fintype.sum_prod_type, h_row]
        simp [apply_ite, sum_ite, Fin.card_filter_val_lt]
    _ ≤ k * (N / 2 / T.P ^ (2 * r)) + 2 * r * (N / 2 / T.P) := by
      gcongr
      exact_mod_cast min_le_right k (2 * r)
    _ = N * (k / T.P ^ (2 * r) / 2 + r / T.P) := by ring
    _ ≤ N * (k / T.P ^ (2 * r) + r ^ 2 / T.P) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (half_le_self (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hP_nonneg _)))
            (div_le_div_of_nonneg_right hr_sq hP_nonneg))
          (Nat.cast_nonneg _)

/-- Let `K` have characteristic `p` and `2 r ≤ k`. For every `M` the dimensions of the spaces
`T.deepForms k n r δ` for `1 ≤ δ ≤ M` add up to at most `T.divisorConstant k n r = N n (P ^ (-2
r) + r ^ 2 / (k P))` times the number of `N`-tuples of monomials of degree `n` in `k` variables. -/
lemma New.FrobeniusCycle.sum_finrank_deepForms_le (T : FrobeniusCycle N W K) [CharP K T.p] (n : ℕ)
    {r : ℕ} (hk : 2 * r ≤ k) (M : ℕ) :
    (∑ d ∈ range M, finrank K (T.deepForms k n r (d + 1)) : ℝ) ≤
      T.divisorConstant k n r * Fintype.card (Monomials (Fin k) n) ^ N := by
  -- Give a deep variable `x` (`T.deepIndicator r x = 1`) the cost `1 / P ^ (2 r)` or `1 / P`. A
  -- monomial of cost `t` is counted for at most `t` depths, and the mean cost is at most
  -- `T.divisorConstant k n r`.
  let c (x : Fin k × ZMod N) : ℝ :=
    T.deepIndicator r x / T.P ^ (if 2 * r ≤ x.1 then 2 * r else 1)
  let cost (β : Exponents N k n) : ℝ := (exponentOf β).weight c
  set total : ℝ := Fintype.card (Monomials (Fin k) n) ^ N
  have h_rank (d : ℕ) :
      finrank K (T.deepForms k n r (d + 1)) ≤ #{β : Exponents N k n | d < ⌊cost β⌋₊} := by
    refine finrank_le_card_of_forall_exists_ne_zero fun F hF hF_ne ↦ ?_
    obtain ⟨β, hβ, h_cost⟩ : ∃ β : Exponents N k n, F β ≠ 0 ∧ (d + 1 : ℕ) ≤ cost β :=
      T.exists_le_weight_of_mem_deepForms hk hF hF_ne
    exact ⟨β, mem_filter.2 ⟨mem_univ β, le_floor h_cost⟩, hβ⟩
  by_cases hk_zero : k = 0
  · subst k
    let : IsEmpty (Fin 0 × ZMod N) := ⟨fun x ↦ Fin.elim0 x.1⟩
    have h_zero (d : ℕ) : finrank K (T.deepForms 0 n r (d + 1)) = 0 :=
      Nat.eq_zero_of_le_zero ((h_rank d).trans_eq
        (by simp [cost, weight_eq_sum, Finset.sum_of_isEmpty]))
    simp only [h_zero, sum_const_zero, Nat.cast_zero]
    unfold divisorConstant
    positivity
  have hk_pos : (0 : ℝ) < k := cast_pos.2 (Nat.pos_of_ne_zero hk_zero)
  have h_mean (x : Fin k × ZMod N) :
      ∑ β : Exponents N k n, (exponentOf β x : ℝ) = total * n / k := by
    rw [eq_div_iff hk_pos.ne', mul_comm, mul_sum_exponentOf]
  calc (∑ d ∈ range M, finrank K (T.deepForms k n r (d + 1)) : ℝ)
      ≤ ∑ β : Exponents N k n, (⌊cost β⌋₊ : ℝ) := by
        exact_mod_cast (sum_le_sum fun d _ ↦ h_rank d).trans <|
          (sum_le_sum_of_subset (range_mono (le_max_left M _))).trans_eq <|
            sum_range_card_filter_lt univ _ fun β _ ↦
              le_max_of_le_right (le_sup (f := fun β ↦ ⌊cost β⌋₊) (mem_univ β))
    _ ≤ ∑ β : Exponents N k n, cost β :=
        sum_le_sum fun β _ ↦ floor_le (by simp only [cost, weight_eq_sum]; positivity)
    _ = total * n / k * ∑ x : Fin k × ZMod N, c x := by
        simp only [cost, weight_eq_sum, nsmul_eq_mul, Finset.sum_comm (γ := Exponents N k n),
          ← Finset.sum_mul, h_mean, ← Finset.mul_sum]
    _ ≤ total * n / k * (N * (k / T.P ^ (2 * r) + r ^ 2 / T.P)) :=
        mul_le_mul_of_nonneg_left (T.sum_deepIndicator_div_le)
          (div_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)) hk_pos.le)
    _ = T.divisorConstant k n r * total := by
        rw [divisorConstant]
        have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
        have hP_ne : (T.P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos T.prime.pos _).ne'
        field_simp

end DepthCount

end
