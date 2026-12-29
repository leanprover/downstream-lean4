module

import Mathlib.Algebra.AffineMonoid.UniqueSums
public import Lib.GaloisRep.Main.Defs
public import Lib.LocalGL.Iwahori.HeckeDegrees
import Lib.LocalGL.Iwahori.QuadraticRelation
import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.RootChain.Basic

/-!
# Chains of roots of the Hecke polynomial of a spherical vector

Let ρ be a smooth representation of GL_N(E_w) with an invariant scalar product B, q = `w.q` the norm
of w, and x ≠ 0 a vector fixed by GL_N(O_w) = `localIntGL` with eigenvalues t_j for the Hecke
operators `heckeGL ρ j`. Its Hecke polynomial is P = `heckePoly q N t`, where
`heckePoly q m t` = Σ_{j ≤ m} (−1)^j q^(j(j−1)/2) t_j X^(m−j).

* `New.Patching.HasRootChain`: P(dX) is (X − 1)(X − q)⋯(X − q^(t−1)) times a divisor of a given
  polynomial.
* `New.Patching.isRoot_chain_of_norm`: a root c with |c|² q^k = q^N starts a chain c, cq, …,
  cq^(k−1) of roots.
* `New.Patching.pairing_aeval_heckeCoset_eq_zero`: of a chain of roots, the operator U of diag(ϖ, 1,
  …, 1) at the level `proIwahori` sees only the top one. If P is a chain with top root c' times S,
  then x is orthogonal to (U − c') S(U) y for every y fixed by `proIwahori`.
* `New.Patching.chain_lemma`: the common source of both results, with a lower bound for the top root
  of a chain (`New.Patching.le_norm_sq_of_isRoot_of_not_isRoot_mul`).

Notions from other files:
* `New.heckeGL`: The j-th Hecke operator on a representation π of GL_n(E_w): the action
  (`New.heckeFun`) of the indicator function of `New.basicDoubleCoset` j, for K = GL_n(O_w).
* `New.proIwahori`: The pro-p Iwahori subgroup of GL_n(O_w): matrices that are upper triangular with
  ones on the diagonal modulo the maximal ideal. `New.partialHecke ρ r m x` is a partial Hecke sum
  of translates of x, with `partialHecke ρ 0 m x = heckeGL ρ m x` and `partialHecke ρ r 0 x = x`.

## Relation to the literature

Known result: the Satake parameters of unitary unramified representations of GL_N come in chains.
Both statements follow from Tadić's classification of the unitary dual and the geometric lemma of
Bernstein and Zelevinsky. The file proves them directly, by two counts of hyperplanes: a root c with
cq not a root has |c|² ≥ q^(N−2), and with the symmetry y ↦ q^(N−1)/ȳ of the roots this gives the
chain; the same counts let the roots of a chain below the top one be cancelled one at a time.
Source: Tadić, Classification of unitary representations in irreducible representations of general
linear group (non-archimedean case), Ann. ENS 19 (1986); Bernstein, P-invariant distributions on
GL(N), LNM 1041 (1983) for the inequality at the ends of segments.
-/

@[expose] public section

open ComplexOrder Finset Module New Pi Polynomial Valued Complex

/-- P has the chain of roots d, dq, …, dq^{t−1}, and the other factor divides e after scaling:
P(dX) equals (X − 1)(X − q)⋯(X − q^{t−1}) times a divisor of the polynomial e. -/
def New.Patching.HasRootChain (P e : ℂ[X]) (q d : ℂ) (t : ℕ) : Prop :=
  ∃ S : ℂ[X], P.comp (C d * X) = (∏ i ∈ range t, (X - C (q ^ i))) * S ∧ S ∣ e

/-- If `P` satisfies `HasRootChain P R q d⁻¹ (k + 1)` with `d ≠ 0`, then `q ^ k / d` is a root of
`P`, and there are polynomials `G` and `F` such that `P = (∏ i ∈ range k, (d X - q ^ i)) * G` and
`((X - q ^ k) * R)(d X) = F * G`. -/
private lemma New.Patching.HasRootChain.exists_factor_and_isRoot {P R : ℂ[X]} {q d : ℂ} {k : ℕ}
    (hd : d ≠ 0) (hR : HasRootChain P R q d⁻¹ (k + 1)) :
    ∃ G F : ℂ[X], P.IsRoot (q ^ k / d) ∧ P = (∏ i ∈ range k, (C d * X - C (q ^ i))) * G ∧
      ((X - C (q ^ k)) * R).comp (C d * X) = F * G := by
  obtain ⟨S, hS, F, rfl⟩ := hR
  have hP : P = (∏ i ∈ range (k + 1), (C d * X - C (q ^ i))) * S.comp (C d * X) :=
    Polynomial.funext fun a ↦ by simpa [hd, eval_prod] using congrArg (eval (d * a)) hS
  refine ⟨(C d * X - C (q ^ k)) * S.comp (C d * X), F.comp (C d * X), ?_, ?_, ?_⟩
  · simp [hP, prod_range_succ, field]
  · rw [hP, prod_range_succ, mul_assoc]
  · simp
    ring

variable {E : Type _} [Field E] [NumberField E] {w : FinPlace E} {N : ℕ}
  {ρ : Rep ℂ (GL (Fin N) (LocField w))}
  {B : ρ →ₗ⋆[ℂ] ρ →ₗ[ℂ] ℂ} {x : ρ} {P : ℂ[X]} {t : ℕ → ℂ}

/-- If `U'` is adjoint to `U` on a set `S` that `U` keeps, then on `S` the conjugate of `G`,
evaluated at `U'`, is adjoint to `G (U)`. -/
lemma New.Patching.adjoint_aeval_map_starRingEnd {U U' : End ℂ ρ} (S : Set ρ)
    (adj : ∀ y ∈ S, U y ∈ S ∧ ∀ a : ρ, B (U' a) y = B a (U y)) (G : ℂ[X]) (a : ρ) :
    ∀ y ∈ S, B (aeval U' (G.map (starRingEnd ℂ)) a) y = B a (aeval U G y) := by
  induction G using recOnHorner generalizing a with
  | M0 => simp
  | MC G c _ _ ih => simp_all
  | MX G _ ih => simp_all [mul_comm]

/-- If `m + i = N`, translating the top partial Hecke sum by the diagonal with `m` entries
`1` and `i` entries `ϖ⁻¹` recovers the spherical vector `x`. -/
private lemma New.Patching.eq_apply_partialHecke_top
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) {m i : ℕ} (h_sum : m + i = N) :
    x = ρ.ρ (diagGL fun a : Fin N ↦ if a.val < m then 1 else ϖ⁻¹) (partialHecke ρ.ρ m i x) := by
  let ρ' := ρ.ρ.comp invTransposeGL.toMonoidHom
  have hx' : x ∈ levelSpace ρ' (localIntGL (Fin N) w) := by simp_all [ρ']
  calc x = partialHecke ρ' m 0 x := (partialHecke_zero_right hx').symm
       _ = _ := partialHecke_dual hϖ hx i (by simpa using h_sum)

/-- Let `x` be fixed by `GL_N(O_w)` and `ϖ` a uniformiser. The top partial Hecke sum
`partialHecke ρ 0 N x` vanishes only for `x = 0`. -/
lemma New.Patching.eq_zero_of_partialHecke_zero_top
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1))
    (h_top : partialHecke ρ.ρ 0 N x = 0) : x = 0 := by
  rw [eq_apply_partialHecke_top hx hϖ (Nat.zero_add N), h_top, map_zero]

section

variable [NeZero N]

/-- The diagonal entries `(1, ϖ⁻¹, …, ϖ⁻¹)` matching `partialHecke_dual` for `m = 1`. -/
private noncomputable abbrev tailInvDiag {w : FinPlace E} {N : ℕ} [NeZero N] (ϖ : (LocField w)ˣ)
    (i : Fin N) : (LocField w)ˣ :=
  if i = 0 then 1 else ϖ⁻¹

/-- The two diagonals from partial Hecke duality differ only in the first entry. -/
private lemma mulSingle_eq_inv_const_mul_tailInvDiag (ϖ : (LocField w)ˣ) :
    mulSingle (0 : Fin N) ϖ = (fun _ : Fin N ↦ ϖ⁻¹)⁻¹ * tailInvDiag ϖ := by
  aesop

/-- Let `x` be fixed by `GL_N(O_w)` and `ϖ` a uniformiser. The inverse of `ρ(diag(ϖ, 1, …, 1))`
carries the top partial Hecke sum `partialHecke ρ 0 N x` to `partialHecke ρ 1 (N - 1) x`. -/
lemma New.Patching.apply_inv_partialHecke_zero_top
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) :
    ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹ (partialHecke ρ.ρ 0 N x) = partialHecke ρ.ρ 1 (N - 1) x := by
  -- both sides are translates of `x`
  let c₀ (_ : Fin N) : (LocField w)ˣ := ϖ⁻¹
  let c₁ : Fin N → (LocField w)ˣ := tailInvDiag ϖ
  have single_eq : mulSingle 0 ϖ = c₀⁻¹ * c₁ := mulSingle_eq_inv_const_mul_tailInvDiag ϖ
  have h_top : ρ.ρ (diagGL c₀) (partialHecke ρ.ρ 0 N x) =
      ρ.ρ (diagGL c₁) (partialHecke ρ.ρ 1 (N - 1) x) := by
    calc _ = x := by simpa [c₀] using (eq_apply_partialHecke_top hx hϖ (Nat.zero_add N)).symm
         _ = _ := by
           simpa [c₁, tailInvDiag, Nat.lt_one_iff, Fin.val_eq_zero_iff] using
             eq_apply_partialHecke_top hx hϖ (Nat.add_sub_of_le (NeZero.pos N))
  simpa [single_eq, ρ.ρ.inv_apply_eq_iff] using h_top

variable [IsSmoothRep ρ.ρ]

/-- Let `k⁻¹ ∈ proIwahori`, where each row of `k` other than row `0` vanishes off the diagonal.
The transpose `invTransposeGL k⁻¹` of `k` need not lie in `proIwahori`, but its conjugate by
`diagGL (tailInvDiag ϖ) = diag(1, ϖ⁻¹, …, ϖ⁻¹)` does (`permGL 1` is the identity). Conjugating
multiplies the entries `(0, b)`, `b ≠ 0`, by `ϖ⁻¹` and the entries `(a, 0)`, `a ≠ 0`, by `ϖ`; the
former vanish by the shape of `k`, as do the other entries below the diagonal. -/
private lemma conj_invTransposeGL_mem_proIwahori {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) {k : GL (Fin N) (LocField w)}
    (h_row : ∀ i ≠ (0 : Fin N), ∀ l ≠ i, k.val i l = 0) (hk : k⁻¹ ∈ proIwahori) :
    (permGL 1 * diagGL (tailInvDiag ϖ))⁻¹ * invTransposeGL k⁻¹ *
        (permGL 1 * diagGL (tailInvDiag ϖ)) ∈ proIwahori := by
  obtain ⟨-, -, hk_diag⟩ := mem_proIwahori.mp (inv_mem hk)
  obtain ⟨hk_int, -⟩ := hk
  have hk_dual : invTransposeGL k⁻¹ ∈ localIntGL (Fin N) w :=
    (invTransposeGL_mem_intGL _).mpr hk_int
  refine mem_proIwahori_iff_blockParahoric.mpr
    (conj_monomial_mem_blockParahoric (tailInvDiag ϖ) 1 _ (d := 0) ⟨⟨hk_dual, nofun⟩, hk_diag⟩ ?_)
  -- the valuation condition on the entries, row by row
  suffices h_log : ∀ a b : Fin N, k.val b a = 0 ∨
      ((if b = 0 then (0 : ℤ) else 1) + if b < a then 1 else 0) ≤ if a = 0 then 0 else 1 by
    simpa [tailInvDiag, invTransposeGL, transposeGL,
      apply_ite fun u : (LocField w)ˣ ↦ WithZero.log (v u.val), hϖ] using h_log
  grind

/-- Let `x` be fixed by `GL_N(O_w)`, let `ϖ` be a uniformiser (valuation `exp (-1)`), and let `a` be
the inverse of `ρ(diag(ϖ, 1, …, 1))`. Write `M(y)` for the mean of `ρ` over `proIwahori` applied to
`y`, and let `partialHecke ρ r m x` be the partial Hecke sum of `ρ g x` over the cosets in
`New.partialCosets r m`. If `1 + (i + 1 + j) = N`, the count of `New.partialHecke_hyperplane_count`,
read in the dual representation, gives `q^(N-1) • M(a (partialHecke ρ 1 (i+1) x)) = q^j • (M(a
(partialHecke ρ 0 (i+1) x)) - partialHecke ρ 1 i x)`, where `q = w.q`. -/
lemma New.Patching.compactMean_apply_inv_partialHecke_one_succ
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) {i j : ℕ} (h_sum : 1 + (i + 1 + j) = N) :
    (w.q ^ (N - 1) : ℂ) • compactMean ρ.ρ proIwahori
        (ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹ (partialHecke ρ.ρ 1 (i + 1) x)) =
      (w.q ^ j : ℂ) • (compactMean ρ.ρ proIwahori
          (ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹ (partialHecke ρ.ρ 0 (i + 1) x)) -
        partialHecke ρ.ρ 1 i x) := by
  let ρ' : Representation ℂ (GL (Fin N) (LocField w)) ρ := ρ.ρ.comp invTransposeGL.toMonoidHom
  have hx' : x ∈ levelSpace ρ' (localIntGL (Fin N) w) := by simp_all [ρ']
  -- `diagGL c₀` and `diagGL c₁` are the matrices of `partialHecke_dual` for `m = 0` and `m = 1`
  let c₀ (_ : Fin N) : (LocField w)ˣ := ϖ⁻¹
  let c₁ : Fin N → (LocField w)ˣ := tailInvDiag ϖ
  have single_eq : mulSingle 0 ϖ = c₀⁻¹ * c₁ := mulSingle_eq_inv_const_mul_tailInvDiag ϖ
  have dual₀ (i : ℕ) {j : ℕ} (h_sum : 0 + (i + j) = N) :
      partialHecke ρ' 0 j x = ρ.ρ (diagGL c₀) (partialHecke ρ.ρ 0 i x) := by
    simpa [ρ', c₀] using partialHecke_dual hϖ hx i h_sum
  have dual₁ (i : ℕ) {j : ℕ} (h_sum : 1 + (i + j) = N) :
      partialHecke ρ' 1 j x = ρ.ρ (diagGL c₁) (partialHecke ρ.ρ 1 i x) := by
    simpa [ρ', c₁, tailInvDiag, Nat.lt_one_iff, Fin.val_eq_zero_iff] using
      partialHecke_dual hϖ hx i h_sum
  -- the map `φ` is admissible because `diagGL c₁` conjugates `invTransposeGL k⁻¹` into
  -- `proIwahori`
  let φ : End ℂ ρ := compactMean ρ.ρ proIwahori * ρ.ρ (diagGL c₁⁻¹)
  have hφ (k : GL (Fin N) (LocField w)) (h_row : ∀ i ≠ (0 : Fin N), ∀ l ≠ i, k.val i l = 0)
      (hk : k⁻¹ ∈ proIwahori) (z : ρ) : φ (ρ' k⁻¹ z) = φ z := by
    have conj_mem := conj_invTransposeGL_mem_proIwahori hϖ h_row hk
    simpa [φ, ρ', c₁] using compactMean_apply (ρ := ρ.ρ) conj_mem (ρ.ρ (diagGL c₁⁻¹) z)
  have h_count : (w.q : ℂ) ^ (Fin.rev (0 : Fin N)).val •
        φ (ρ' (diagGL (mulSingle 0 ϖ)) (partialHecke ρ' ((0 : Fin N).val + 1) j x)) =
      φ ((w.q : ℂ) ^ j • (partialHecke ρ' (0 : Fin N).val (j + 1) x -
        partialHecke ρ' ((0 : Fin N).val + 1) (j + 1) x)) :=
    partialHecke_hyperplane_count hϖ hx' 0 hφ j
  rw [Fin.val_zero, dual₁ _ h_sum, dual₀ (i + 1) (by lia : 0 + (i + 1 + (j + 1)) = N),
    dual₁ i (by lia : 1 + (i + (j + 1)) = N)] at h_count
  have inv_diag (t : Fin N → (LocField w)ˣ) :
      invTransposeGL (diagGL t) = diagGL (t⁻¹ : Fin N → (LocField w)ˣ) :=
    Units.ext (Matrix.diagonal_transpose _)
  -- `partialHecke ρ.ρ 1 i x` is fixed by `proIwahori`, so the mean leaves it unchanged
  have h_fixed : compactMean ρ.ρ proIwahori (partialHecke ρ.ρ 1 i x) = partialHecke ρ.ρ 1 i x :=
    compactMean_eq_self _ (levelSpace_anti (proIwahori_le_blockParahoric fun _ _ h ↦ by omega)
      (partialHecke_mem_levelSpace hx))
  simpa [φ, ρ', single_eq, inv_diag, h_fixed] using h_count

variable (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w)) in
include hx in
/-- Let x be fixed by GL_N(O_w) (`hx`) and ϖ a uniformiser, and let a be the inverse of ρ(diag(ϖ, 1,
…, 1)). Then (a) the count of `New.partialHecke_hyperplane_count`, read in the dual representation,
gives, for i + 1 + j = N − 1, a recursion between the mean over `proIwahori` of a applied to the
partial Hecke sums `partialHecke ρ 0` and `partialHecke ρ 1`; (b) a carries `partialHecke ρ 0 N x`
to `partialHecke ρ 1 (N - 1) x`; (c) `partialHecke ρ 0 N x` vanishes only for x = 0. -/
lemma New.Patching.partialHecke_hyperplane_count_dual {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) :
    let a : ρ →ₗ[ℂ] ρ := ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹
    -- (a)
    (∀ i j : ℕ, 1 + (i + 1 + j) = N →
      (w.q ^ (N - 1) : ℂ) • compactMean ρ.ρ proIwahori (a (partialHecke ρ.ρ 1 (i + 1) x)) =
        (w.q ^ j : ℂ) •
          (compactMean ρ.ρ proIwahori (a (partialHecke ρ.ρ 0 (i + 1) x)) -
            partialHecke ρ.ρ 1 i x)) ∧
    -- (b)
    a (partialHecke ρ.ρ 0 N x) = partialHecke ρ.ρ 1 (N - 1) x ∧
    -- (c)
    (partialHecke ρ.ρ 0 N x = 0 → x = 0) := by
  intro a
  exact ⟨fun i j h_sum ↦ compactMean_apply_inv_partialHecke_one_succ hx hϖ h_sum,
    apply_inv_partialHecke_zero_top hx hϖ, eq_zero_of_partialHecke_zero_top hx hϖ⟩

end

/-- The local `heckePoly` coincides with `TauCeti.glnHeckePolynomial`. -/
private lemma New.Patching.heckePoly_eq_glnHeckePolynomial (q n : ℕ) (f : ℕ → ℂ) :
    heckePoly q n f = TauCeti.glnHeckePolynomial n (q : ℂ) (fun i ↦ f i) := by
  rw [heckePoly, TauCeti.glnHeckePolynomial_def]
  exact (Fin.sum_univ_eq_sum_range (fun j ↦ _) (n + 1)).symm

/-- The linear algebra of the chain lemma. Let `B` be a positive definite sesquilinear form, and let
`U'` be adjoint to `U` for `B`. Let `P = heckePoly q (n+1) t` with `1 < q`, `T 0 ≠ 0`,
`t 0 • T 0 = T 0` and `t (n+1) ≠ 0`, and suppose `U (T j) = q^j • (t (j+1) • T 0 - T (j+1))`, `U' (T
(i+1)) = q^(n-i-1) • ((t (i+1) / q^n) • U' (T 0) - T i)` for `i < n`,
`U' (T 0) = q^n • t (n+1)⁻¹ • T n` and `U (T n) = q^n • t (n+1) • T 0`. Then (a) every root `c` of
`P` such that `q * c` is not a root satisfies `q^(n+1) / q^2 ≤ ‖c‖^2`; and (b) if `d ≠ 0`, `q^k / d`
is a root of `P`, and `P = (∏_{i<k} (d X - q^i)) * R`, then `R` with complex-conjugated
coefficients, evaluated at `U'`, kills `T 0`. -/
lemma New.Patching.chain_lemma_of_adjoint (U U' : End ℂ ρ) (T : ℕ → ρ)
    (hB : ∀ f ≠ (0 : ρ), 0 < B f f)
    (adj : ∀ a y : ρ, B (U' a) y = B a (U y)) {q n : ℕ}
    (hP_def : P = heckePoly q n.succ t) (hq : 1 < (q : ℂ)) (hT_ne : T 0 ≠ 0)
    (ht_zero : t 0 • T 0 = T 0) (ht_last : t n.succ ≠ 0)
    (rec_U : ∀ j : ℕ, U (T j) = (q : ℂ) ^ j • (t j.succ • T 0 - T j.succ))
    (rec_U' : ∀ i < n,
      U' (T i.succ) = (q : ℂ) ^ (n - i.succ) • ((t i.succ / q ^ n) • U' (T 0) - T i))
    (U'_first : U' (T 0) = (q : ℂ) ^ n • (t n.succ)⁻¹ • T n)
    (U_last : U (T n) = (q : ℂ) ^ n • t n.succ • T 0) :
    -- the top root of a chain is large
    (∀ c : ℂ, P.IsRoot c → ¬P.IsRoot (q * c) → q ^ n.succ / q ^ 2 ≤ ‖c‖ ^ 2) ∧
    -- a chain that goes on by one more root can be cancelled
    ∀ d ≠ (0 : ℂ), ∀ (k : ℕ) (R : ℂ[X]), P.IsRoot (q ^ k / d) →
      P = (∏ i ∈ range k, (C d * X - C (q ^ i : ℂ))) * R →
      aeval U' (R.map (starRingEnd ℂ)) (T 0) = 0 := by
  let Tfin (j : Fin (n + 1)) := T j
  let tfin (j : Fin (n + 2)) := t j
  have hP : P = TauCeti.glnHeckePolynomial (n + 1) ((q : ℝ) : ℂ) tfin := by
    simpa [tfin] using hP_def.trans (heckePoly_eq_glnHeckePolynomial q (n + 1) t)
  have hq_real : 1 < (q : ℝ) := by exact_mod_cast hq
  have h_forward (j : Fin n) :
      U (Tfin j.castSucc) = ((q : ℝ) : ℂ) ^ (j : ℕ) •
        (tfin j.succ.castSucc • Tfin 0 - Tfin j.succ) := by
    simpa [Tfin, tfin] using rec_U j
  have h_reverse (j : Fin n) :
      U' (Tfin j.succ) = ((q : ℝ) : ℂ) ^ (n - (j : ℕ) - 1) •
        ((tfin j.succ.castSucc / ((q : ℝ) : ℂ) ^ n) • U' (Tfin 0) - Tfin j.castSucc) := by
    simpa [Tfin, tfin, Nat.sub_sub] using rec_U' j j.isLt
  have h_first :
      U' (Tfin 0) = ((q : ℝ) : ℂ) ^ n • (tfin (Fin.last (n + 1)))⁻¹ • Tfin (Fin.last n) := by
    simpa [Tfin, tfin] using U'_first
  have h_last :
      U (Tfin (Fin.last n)) = ((q : ℝ) : ℂ) ^ n • tfin (Fin.last (n + 1)) • Tfin 0 := by
    simpa [Tfin, tfin] using U_last
  rw [hP]
  refine ⟨fun c hc hqc ↦ ?_, fun d hd k R hroot h_factor ↦ ?_⟩
  · exact Module.End.div_sq_le_norm_sq_of_isRoot_glnHeckePolynomial U U' Tfin hB adj hq_real
      hT_ne ht_zero ht_last h_forward h_reverse h_first h_last hc (by simpa using hqc)
  · exact Module.End.aeval_map_starRingEnd_apply_eq_zero_of_isRoot_glnHeckePolynomial U U' Tfin hB
      adj hq_real ht_zero ht_last h_forward h_reverse h_first h_last hd k R
      (by simpa using hroot) (by simpa using h_factor)

variable [NeZero N] [IsSmoothRep ρ.ρ]

/-- Let x ≠ 0 be a spherical eigenvector with Hecke polynomial P in a smooth unitary representation
of GL_N(E_w), q the norm of w, ϖ a uniformiser.
* Root bound: if P(c) = 0 and P(qc) ≠ 0, then |c|² ≥ q^(N−2), written q^N / q² to avoid subtraction.
* Orthogonality: let U be the Hecke operator of diag(ϖ, 1, …, 1) for the group `proIwahori`. If
d ≠ 0 and P(X/d) = ∏_{i ≤ k} (X − q^i) · S with S dividing R, so that c, cq, …, cq^k are roots for
c = 1/d, then x is orthogonal to ((dX − q^k) · R(dX))(U) y for every y fixed by `proIwahori`.

The root bound also follows from Tadić's classification of unitary spherical representations of
GL_N; the proof here is direct and does not use the classification. -/
lemma New.Patching.chain_lemma (hB : IsUnitary ρ.ρ B)
    (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w))
    (hx_ne : x ≠ 0) (hP_eq : P = heckePoly w.q N t) (ht : ∀ j : ℕ, heckeGL ρ.ρ j x = t j • x)
    {ϖ : (LocField w)ˣ} (hϖ : v ϖ.val = WithZero.exp (-1)) :
    -- root bound: the top root of a chain is large
    (∀ c : ℂ, P.IsRoot c → ¬P.IsRoot (w.q * c) → w.q ^ N / w.q ^ 2 ≤ ‖c‖ ^ 2) ∧
    -- orthogonality to `x`, once all roots but the top one of a chain of `k + 1` are cancelled
    ∀ d ≠ (0 : ℂ), ∀ (k : ℕ) (R : ℂ[X]),
      HasRootChain P R w.q d⁻¹ (k + 1) →
      ∀ y ∈ levelSpace ρ.ρ proIwahori,
        B x
          (aeval (heckeCoset ρ.ρ proIwahori (diagGL (mulSingle 0 ϖ)))
            (((X - C (w.q ^ k : ℂ)) * R).comp (C d * X)) y) = 0 := by
  -- Apply `chain_lemma_of_adjoint` to `T j = partialHecke ρ.ρ 1 j x`, `U = u ϖ` and `U' = u ϖ⁻¹`,
  -- where `u g` is `q ^ (N - 1)` times `ρ (diag (g, 1, …, 1))` between two means over `proIwahori`.
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  let u (g : (LocField w)ˣ) : End ℂ ρ :=
    (w.q : ℂ) ^ n •
      (compactMean ρ.ρ proIwahori * ρ.ρ (diagGL (mulSingle 0 g)) * compactMean ρ.ρ proIwahori)
  let T (j : ℕ) : ρ := partialHecke ρ.ρ 1 j x
  have avg_T (j : ℕ) : compactMean ρ.ρ proIwahori (T j) = T j :=
    compactMean_eq_self _
      (levelSpace_anti (proIwahori_le_blockParahoric fun _ _ h ↦ by omega)
        (partialHecke_mem_levelSpace hx))
  have T_zero : T 0 = x := partialHecke_zero_right hx
  have avg_x : compactMean ρ.ρ proIwahori x = x := by simpa only [T_zero] using avg_T 0
  have adj (g : (LocField w)ˣ) (y z : ρ) : B (u g⁻¹ y) z = B y (u g z) := by
    simp [u, mulSingle_inv, hB.adjoint_eq_inv, hB.compactMean_adjoint]
  -- The count of hyperplanes (row `0`, tested by the mean) is the recursion for `U`.
  have rec_U (j : ℕ) : u ϖ (T j) = (w.q : ℂ) ^ j • (t j.succ • x - T j.succ) := by
    simpa [u, T, partialHecke_zero_eq_heckeGL, ht, avg_T, avg_x] using
      partialHecke_hyperplane_count hϖ hx 0 (fun _ _ ↦ compactMean_apply) j
  -- The dual count gives the recursion for `U'`, its top degree, and `t N ≠ 0`.
  obtain ⟨dual, dual_last, dual_ne⟩ := partialHecke_hyperplane_count_dual hx hϖ
  have t_last : t n.succ ≠ 0 := by simpa [partialHecke_zero_eq_heckeGL, ht, hx_ne] using dual_ne
  replace dual_last : t n.succ • ρ.ρ (diagGL (mulSingle 0 ϖ))⁻¹ x = T n := by
    simpa [partialHecke_zero_eq_heckeGL, ht] using dual_last
  have rec_U' (i : ℕ) (hi : i < n) :
      u ϖ⁻¹ (T i.succ) = (w.q : ℂ) ^ (n - i.succ) • ((t i.succ / w.q ^ n) • u ϖ⁻¹ x - T i) := by
    simpa [u, T, mulSingle_inv, partialHecke_zero_eq_heckeGL, ht, avg_T, avg_x, smul_smul,
      w.q_bounds] using dual i (n - i.succ) (by lia)
  have U'_x : u ϖ⁻¹ x = (w.q : ℂ) ^ n • (t n.succ)⁻¹ • T n := by
    rw [← avg_T, ← dual_last]
    simp [u, mulSingle_inv, avg_x, t_last]
  have U_last : u ϖ (T n) = (w.q : ℂ) ^ n • t n.succ • x := by
    simp only [u, LinearMap.smul_apply, mul_apply_eq_comp, avg_T]
    simp [← dual_last, avg_x]
  have ht_zero : t 0 • x = x := by rw [← ht, heckeGL_zero hx]
  have linear := chain_lemma_of_adjoint (u ϖ) (u ϖ⁻¹) T hB.pos (adj ϖ) hP_eq (by simp)
  rw [T_zero] at linear
  obtain ⟨root_bound, kills⟩ := linear hx_ne ht_zero t_last rec_U rec_U' U'_x U_last
  refine ⟨root_bound, ?_⟩
  rintro d hd k R hR y hy
  -- On `proIwahori`-fixed vectors the Hecke operator `H` is `U`, so its adjoint is `U'`.
  set H : End ℂ ρ := heckeCoset ρ.ρ proIwahori (diagGL (mulSingle 0 ϖ))
  have hecke_adj (z : ρ) (hz : z ∈ levelSpace ρ.ρ proIwahori) :
      H z ∈ levelSpace ρ.ρ proIwahori ∧ ∀ a, B (u ϖ⁻¹ a) z = B a (H z) := by
    have hecke_z : H z = u ϖ z := by
      simp [H, u, (heckeCoset_mulSingle_zero_eq hϖ hz).right, hz]
    rw [hecke_z]
    exact ⟨by simp [u], fun a ↦ adj ϖ a z⟩
  -- The cofactor of the first `k` roots, conjugated and evaluated at `U'`, kills `x`.
  obtain ⟨G, F, h_root, h_factor, factor⟩ := hR.exists_factor_and_isRoot hd
  have killed : aeval (u ϖ⁻¹) (G.map (starRingEnd ℂ)) x = 0 := kills d hd k G h_root h_factor
  rw [factor, ← adjoint_aeval_map_starRingEnd _ hecke_adj _ x y hy]
  simp [killed]

namespace New.Patching

section SphericalEigenvector

variable (hB : IsUnitary ρ.ρ B) (hx : x ∈ levelSpace ρ.ρ (localIntGL (Fin N) w))

include hB hx

/-- The top root of a chain is large. Let x ≠ 0 be a spherical Hecke eigenvector in a smooth unitary
representation of GL_N(E_w), with Hecke polynomial P. If P(c) = 0 and P(qc) ≠ 0, then
|c|² ≥ q^(N−2), written q^N / q² to avoid subtraction. -/
lemma le_norm_sq_of_isRoot_of_not_isRoot_mul (hx_ne : x ≠ 0) (hP_eq : P = heckePoly w.q N t)
    (ht : ∀ j : ℕ, heckeGL ρ.ρ j x = t j • x) {c : ℂ} (hc : P.IsRoot c)
    (hqc : ¬P.IsRoot (w.q * c)) :
    (w.q : ℝ) ^ N / w.q ^ 2 ≤ ‖c‖ ^ 2 := by
  obtain ⟨h_bound, -⟩ := chain_lemma hB hx hx_ne hP_eq ht (v_uniformizer w)
  exact h_bound c hc hqc

omit [NeZero N] [IsSmoothRep ρ.ρ] in
/-- Let x be a spherical Hecke eigenvector, with eigenvalues t_j, in a unitary representation of
GL_N(E_w) with invariant scalar product B. Up to the centre, the adjoint of the d-th Hecke operator
is the (N − d)-th: if N = d + b, then `star (t d) * B x x = t b * B (ϖ x, x)`, where the
uniformiser ϖ = `uniformizer w` acts through the scalar matrix ϖ · 1. -/
lemma star_heckeEigenvalue_mul_eq (ht : ∀ j : ℕ, heckeGL ρ.ρ j x = t j • x)
    {d b : ℕ} (hN : N = d + b) :
    star (t d) * B x x = t b * B (ρ (.scalar _ (uniformizer w)) x) x := by
  set z : ℂ := B (ρ (.scalar _ (uniformizer w)) x) x
  calc
    _ = B (heckeGL ρ.ρ d x) x := by simp [ht]
    _ =
      B x (heckeFun ρ.ρ (localIntGL (Fin N) w)
        (fun g ↦ (basicDoubleCoset (Fin N) w d).indicator 1 g⁻¹) x) := by
      simpa [Set.indicator, heckeGL] using
        ((isHeckeFunction_basicDoubleCoset d).heckeFun_adjoint B hx hB.map_map_eq hx).right
    _ = B (ρ (.scalar _ (uniformizer w)) x) (heckeGL ρ.ρ b x) := by
      rw [← heckeGL_dual hx (v_uniformizer w) (by simpa using hN), hB.map_map_eq]
    _ = t b * z := by simp [ht, z]

/-- Let x ≠ 0 be a spherical Hecke eigenvector in a smooth unitary representation of GL_N(E_w), with
Hecke polynomial P. If P(c) = 0 and |c|² q^k = q^N, then c, cq, …, cq^(k−1) are all roots of P.

This also follows from Tadić's classification of the unitary spherical representations of GL_N; the
proof here is direct, from `le_norm_sq_of_isRoot_of_not_isRoot_mul` and the symmetry y ↦ q^(N−1)/ȳ
of the roots of P. -/
lemma isRoot_chain_of_norm (hx_ne : x ≠ 0) (hP_eq : P = heckePoly w.q N t)
    (ht : ∀ j : ℕ, heckeGL ρ.ρ j x = t j • x) {c : ℂ} {k : ℕ} (hc : P.IsRoot c)
    (h_norm : ‖c‖ ^ 2 * w.q ^ k = w.q ^ N) {i : ℕ} (hi : i < k) :
    P.IsRoot (c * w.q ^ i) := by
  subst hP_eq
  rw [heckePoly_eq_glnHeckePolynomial] at hc ⊢
  simpa using TauCeti.isRoot_glnHeckePolynomial_mul_pow_of_norm_sq_mul_pow_eq (q := (w.q : ℝ))
    (mod_cast w.one_lt_q) (hB.pos x hx_ne).ne'
    (fun d ↦ star_heckeEigenvalue_mul_eq hB hx ht (by rw [Fin.val_rev]; omega))
    (fun r hr hqr ↦ le_norm_sq_of_isRoot_of_not_isRoot_mul hB hx hx_ne rfl ht
      (by simpa [heckePoly_eq_glnHeckePolynomial] using hr)
      (by simpa [heckePoly_eq_glnHeckePolynomial] using hqr))
    (by simpa using hc) h_norm hi

/-- Of a chain of roots, U sees only the top root. Let x be a spherical Hecke eigenvector in a
smooth unitary representation of GL_N(E_w), with Hecke polynomial P, and let U be the Hecke operator
of diag(ϖ, 1, …, 1) for the group `proIwahori`. If d ≠ 0 and P(X/d) = ∏_{i ≤ k} (X − q^i) · S with S
dividing R, then x is orthogonal to ((dX − q^k) · R(dX))(U) y for every y fixed by `proIwahori`. -/
lemma pairing_aeval_heckeCoset_eq_zero (hP_eq : P = heckePoly w.q N t)
    (ht : ∀ j : ℕ, heckeGL ρ.ρ j x = t j • x) {ϖ : (LocField w)ˣ}
    (hϖ : v ϖ.val = WithZero.exp (-1)) {d : ℂ} (hd : d ≠ 0) {k : ℕ} {R : ℂ[X]}
    (h_chain : HasRootChain P R w.q d⁻¹ (k + 1)) {y : ρ} (hy : y ∈ levelSpace ρ.ρ proIwahori) :
    B x (aeval (heckeCoset ρ.ρ proIwahori (diagGL (mulSingle 0 ϖ)))
      (((X - C (w.q ^ k : ℂ)) * R).comp (C d * X)) y) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx_ne
  · simp
  obtain ⟨-, orthogonal⟩ := chain_lemma hB hx hx_ne hP_eq ht hϖ
  exact orthogonal d hd k R h_chain y hy

end SphericalEigenvector

end New.Patching
