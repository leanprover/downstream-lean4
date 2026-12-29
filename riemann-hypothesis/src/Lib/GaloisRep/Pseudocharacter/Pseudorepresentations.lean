module

import TauCeti.Algebra.Group.Semiconj
import TauCeti.RepresentationTheory.Irreducible.ConjugatePow
import TauCeti.RepresentationTheory.Character.TraceIdentities
import TauCeti.Topology.Algebra.ApproximatingMonoid
public import Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations

/-!
# Spanning criteria, limits of traces and pseudorepresentations

This file gives a criterion for the image of a lattice to span the matrix algebra over the
coefficient ring `O`, using a tame pair with incongruent eigenvalues. It studies uniform
approximation of eigensystems through `New.IsApproximatingMonoid`. It proves that over an
algebraically closed field of characteristic `0`, a function obeying every polynomial identity
among traces is the trace of a representation. It also proves that a limit of traces of
continuous representations is such a trace.

## Main definitions and results

* `New.exists_rep_of_trace_identities`: over an algebraically closed field of characteristic `0`, a
  function on `G` that obeys every polynomial identity among traces of homomorphisms `G → GL n k` is
  the trace of such a homomorphism with non-degenerate trace form (`New.IsTraceNondeg`).
* `New.GaloisRep.exists_continuous_isTraceNondeg_of_tendsto_trace`: a limit, in the sense of
  `IsApproximatingMonoid` (uniform approximation by linear combinations), of traces of continuous
  representations is the trace of a continuous representation.

Notions from other files:
* `New.IsTraceNondeg`: Non-degeneracy of the trace form on the span of r(G): any x in that span with
  tr(x r(g)) = 0 for all g is zero.
* `New.CoeffRing`: Rings of integers of finite Galois extensions of `ℚ_ℓ` inside `ℚ̄_ℓ`, where the
  class `ThePrime ℓ` records that ℓ is the fixed prime.
* `New.Selmer.IsLatticeIn`: an `O`-valued representation `u` is conjugate in `GL n ℚ̄_ℓ` to a given
  ℓ-adic representation `r`.

## Relation to the literature

Known result: a function obeying the trace identities is the trace of a representation
(pseudocharacters), and the lattice stable under a family spanning the matrix algebra is unique up
to scalars. Here all polynomial identities among traces are assumed, not only the Frobenius
identity, so no invariant theory is needed.
Semisimple means a non-degenerate trace form on the span of the image, in characteristic 0. The file
also proves that a limit of traces of continuous representations is the trace of a continuous
representation. Source: R. Taylor, Galois representations associated to Siegel modular forms of low
weight, Duke Math. J. 63 (1991), Theorem 1; R. Rouquier, Caractérisation des caractères et
pseudo-caractères, J. Algebra 180 (1996); K. Conrad, Compact subgroups of GL_n(Qbar_p) (note).

See also `Lib.GaloisRep.WeightCongruence`.
-/

@[expose] public section

noncomputable section

/-!
## A spanning criterion from a tame pair with incongruent eigenvalues

A criterion for residual absolute irreducibility, in the strong form that the image of the group
spans the matrix algebra over the coefficient ring
(`New.Selmer.IsLatticeIn.span_range_eq_top_of_map_pow_eq_map_conj`). In the application `γ` and `φ`
come from tame inertia and Frobenius at an auxiliary place.
-/

section ResidualIrreducibility

open Matrix IsLocalRing Fintype Module Submodule Set End

/-- If the differences `ζ ^ q ^ i - ζ ^ q ^ j` for distinct `i, j < d` have norm `1`, then the
residues of the `ζ ^ q ^ i`, `i < d`, are pairwise distinct: a difference of norm `1` is a unit of
`O`, so its residue is not zero. -/
private lemma New.injective_residue_pow_pow_of_norm_sub_eq_one {ℓ : ℕ} [ThePrime ℓ]
    {O : CoeffRing ℓ} {ζ : ↑O} {q d : ℕ}
    (h_dist : ∀ i < d, ∀ j < d, i ≠ j → ‖ζ.val ^ q ^ i - ζ ^ q ^ j‖ = 1) :
    Function.Injective fun j : Fin d ↦ residue O ζ ^ q ^ (j : ℕ) := by
  refine .of_lt_imp_ne fun i j h_lt ↦ ?_
  have h_unit : IsUnit (ζ ^ q ^ (i : ℕ) - ζ ^ q ^ (j : ℕ)) := by
    rw [O.isUnit_iff_norm_eq_one]
    simpa using h_dist i i.isLt j j.isLt (Fin.val_ne_of_ne h_lt.ne)
  simpa [sub_ne_zero] using (residue_ne_zero_iff_isUnit _).2 h_unit

/-- A square matrix that commutes with every member of a family spanning all matrices is a scalar
multiple of `1`. -/
private lemma Matrix.exists_eq_smul_one_of_commute_of_span_eq_top {R n ι : Type*} [CommSemiring R]
    [Fintype n] [DecidableEq n] {v : ι → Matrix n n R} (h_span : Submodule.span R (range v) = ⊤)
    {M : Matrix n n R} (h_comm : ∀ i : ι, Commute (v i) M) : ∃ α : R, M = α • 1 := by
  simpa [eq_comm, smul_one_eq_diagonal] using
    mem_range_scalar_of_commute_of_span_eq_top h_span h_comm

/-- The tame monomial `φ ^ i * γ ^ j` for `(i, j) : Fin (card n) × Fin (card n)`. -/
private abbrev tameMonomial {G : Type} [Group G] (n : Type) [Fintype n] (φ γ : G)
    (p : Fin (card n) × Fin (card n)) : G :=
  φ ^ (p.fst : ℕ) * γ ^ (p.snd : ℕ)

/-- If `u` is an `O`-lattice in `R` with `u γ * u φ = u φ * u γ ^ q` and `R γ` has an eigenvalue
`ζ ∈ O` whose `q ^ i`-th powers (`i < card n`) differ by units, then the images of the monomials
`φ ^ i * γ ^ j` span all `n × n` matrices over `O`. -/
private lemma New.Selmer.IsLatticeIn.span_tameMonomial_eq_top {G n : Type} [Group G]
    [Fintype n] [DecidableEq n] {γ φ : G} {q ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}
    {R : G →* GL n (PadicAlgCl ℓ)} {u : G →* Matrix n n O} {ζ : ↑O} (h_lattice : IsLatticeIn R u)
    (h_mul : u γ * u φ = u φ * u γ ^ q)
    (h_dist : ∀ i < card n, ∀ j < card n, i ≠ j → ‖ζ.val ^ q ^ i - ζ ^ q ^ j‖ = 1)
    (h_root : (R γ).val.charpoly.IsRoot ζ) :
    Submodule.span O (range (u ∘ tameMonomial n φ γ)) = ⊤ := by
  -- Tau Ceti's spanning criterion lifts the residual eigenvalue argument by Nakayama's lemma.
  have hζ_u : ((u γ).charpoly.map O.val.val).IsRoot (ζ : PadicAlgCl ℓ) := by
    rwa [h_lattice.charpoly_eq_map γ] at h_root
  have h_root_u : ((u γ).map (residue O)).charpoly.IsRoot (residue O ζ) := by
    rw [charpoly_map]
    exact .map (residue O) (.of_map hζ_u O.val.subtype_injective)
  simpa [Function.comp_def, tameMonomial, map_mul, map_pow] using
    IsLocalRing.span_range_pow_mul_pow_eq_top_of_mul_eq_mul_pow h_mul
      ((Group.isUnit φ).map u) h_root_u (injective_residue_pow_pow_of_norm_sub_eq_one h_dist)

/-- A tame pair with incongruent conjugate eigenvalues spans all matrices. Let `u` be an
`O`-lattice in `R`, `d = card n`, let conjugation by `φ` raise `R γ` to the power `q`, let
`R (γ ^ q ^ d) = R γ`, and let `R γ` have an eigenvalue `ζ ∈ O` whose powers `ζ ^ q ^ i`, `i < d`,
differ by elements of norm `1`. Then (a) `u` spans all matrices over `O` and (b) `u (φ⁻¹ ^ d)` is
a scalar: a case of Burnside's theorem, lifted to `O` by Nakayama's lemma. -/
lemma New.Selmer.IsLatticeIn.span_range_eq_top_of_map_pow_eq_map_conj {G n : Type} [Group G]
    [Fintype n] [DecidableEq n] {γ φ : G} {q ℓ : ℕ} [ThePrime ℓ] {O : CoeffRing ℓ}
    {R : G →* GL n (PadicAlgCl ℓ)} {u : G →* Matrix n n O} {ζ : ↑O} (h_lattice : IsLatticeIn R u)
    (h_tame : R γ ^ q = R (φ⁻¹ * γ * φ))
    (h_dist : ∀ i < card n, ∀ j < card n, i ≠ j → ‖ζ.val ^ q ^ i - ζ ^ q ^ j‖ = 1)
    (h_root : (R γ).val.charpoly.IsRoot ζ) (h_fix : R (γ ^ q ^ card n) = R γ) :
    -- (a) the image of `u` spans all matrices
    span O (range u) = ⊤ ∧
    -- (b) `φ⁻¹ ^ card n` acts by a scalar
    ∃ α : ↑O, u (φ⁻¹ ^ card n) = α • 1 := by
  have ⟨P, hP⟩ := h_lattice
  -- `u` is determined by `R`: `u a` is `R a` conjugated by `P`, read in `O`.
  have u_congr {a b : G} (hab : R a = R b) : u a = u b :=
    map_injective (f := O.val.val) Subtype.val_injective (by simp only [← hP, hab])
  -- Iterating `h_tame`: conjugation by `φ ^ k` raises `R γ` to the power `q ^ k`.
  have h_semiconj : SemiconjBy (R φ) (R γ ^ q) (R γ) := by
    rw [SemiconjBy, h_tame, ← map_mul, ← map_mul]
    simp [mul_assoc]
  have h_conj (k : ℕ) : R (γ * φ ^ k) = R (φ ^ k * γ ^ q ^ k) := by
    simpa [map_mul, map_pow] using (h_semiconj.pow_left_pow_pow k).eq.symm
  have h_mul : u γ * u φ = u φ * u γ ^ q := by
    simpa [map_mul, map_pow] using u_congr (h_conj 1)
  have h_span : Submodule.span O (range (u ∘ tameMonomial n φ γ)) = ⊤ :=
    New.Selmer.IsLatticeIn.span_tameMonomial_eq_top h_lattice h_mul h_dist h_root
  refine ⟨eq_top_mono (span_mono (range_comp_subset_range (tameMonomial n φ γ) u)) h_span, ?_⟩
  -- By `h_conj` and `h_fix`, `R γ` commutes with `R φ ^ card n`, so `R (φ⁻¹ ^ card n)` commutes
  -- with every `R (tameMonomial n φ γ p)`. As `u` is `R` conjugated by `P`, read in `O`, also
  -- `u (φ⁻¹ ^ card n)` commutes with every `u (tameMonomial n φ γ p)`.
  have h_comm_φ : Commute (R γ) (R φ ^ card n) := by
    rw [commute_iff_eq, ← map_pow, ← map_mul, ← map_mul, h_conj, map_mul, map_mul, h_fix]
  have h_comm (p : Fin (card n) × Fin (card n)) :
      Commute (u (tameMonomial n φ γ p)) (u (φ⁻¹ ^ card n)) := by
    have h_R : R (tameMonomial n φ γ p * φ⁻¹ ^ card n) = R (φ⁻¹ ^ card n * tameMonomial n φ γ p) :=
      by
        have h_pow :=
            (Commute.pow_pow_self (R φ) p.1.val (card n)).mul_left (h_comm_φ.pow_left p.2.val)
        simpa only [tameMonomial, map_mul, map_pow, map_inv, inv_pow] using h_pow.inv_right.eq
    simpa only [map_mul, commute_iff_eq] using u_congr h_R
  exact Matrix.exists_eq_smul_one_of_commute_of_span_eq_top h_span h_comm

end ResidualIrreducibility

/-!
## Uniform approximation of eigensystems and pseudorepresentations

* `New.IsApproximatingMonoid`: a closed submonoid of pairs of a value and a family of values, in
  which each value is a uniform limit of linear combinations of the family.
* `New.exists_isApproximatingMonoid_of_mem_uniformClosure`: an eigenfunction in the closure of the
  span of eigenfunctions of operators that do not increase the sup norm gives such an approximation
  of its eigenvalues.
-/

section Pseudorepresentation

open Filter MvPolynomial Finset Submodule Metric Matrix MonoidAlgebra Ideal.Quotient LinearMap
  Module IsAlgClosed IsUniformAddGroup

namespace New

variable {k K G n ι : Type} [Field k] [NormedField K] [Group G] [Fintype n] [DecidableEq n]

/-- For a set `S` of functions `ι → K`, `K` a normed field, the closure of the `K`-span of `S` in
the topology of uniform convergence. -/
def uniformClosure (S : Set (ι → K)) : Submodule K (ι → K) :=
  (topologicalClosure (M := UniformFun ι K) (span K S) :)

variable {S : Set (ι → K)} {f : ι → K}

/-- A function lies in the uniform closure of the span of `S` exactly when, for every `ε > 0`, some
element of the span is within `ε` of it at all points. -/
lemma mem_uniformClosure :
    f ∈ uniformClosure S ↔ ∀ ε > (0 : ℝ), ∃ g ∈ span K S, ∀ x : ι, ‖f x - g x‖ ≤ ε := by
  -- The closure in `UniformFun ι K`, read through the basis of entourages `‖a - b‖ ≤ ε`.
  simpa [dist_eq_norm] using!
    mem_closure_iff_nhds_basis (UniformFun.hasBasis_nhds_of_basis _ _ f uniformity_basis_dist_le)

/-- Approximation of a submonoid `N` of pairs `(t, φ)`, with `t` in `K` and `φ` a family indexed by
pairs `(η, i)` with `i < s η`. The set `N` is closed. As `η > 0` tends to `0`, the sum over `i` of
`c η i * φ (η, i)` tends to `t`, uniformly over `(t, φ) ∈ N`. -/
def IsApproximatingMonoid (s : Set.Ioi (0 : ℝ) → ℕ) (c : ∀ η : Set.Ioi (0 : ℝ), Fin (s η) → K)
    (N : Submonoid (K × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → K))) :
    Prop :=
  IsClosed N.carrier ∧
  TendstoUniformly (fun (η : Set.Ioi (0 : ℝ)) (p : N) ↦ ∑ i : Fin (s η), c η i * p.val.snd ⟨η, i⟩)
    (fun p : N ↦ p.val.fst) atBot

/-- The monoid `N` of an approximation `New.IsApproximatingMonoid s c N` is closed. -/
lemma IsApproximatingMonoid.isClosed_carrier {s : Set.Ioi (0 : ℝ) → ℕ}
    {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K}
    {N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))}
    (h_apx : IsApproximatingMonoid s c N) : IsClosed N.carrier :=
  And.left h_apx

/-- In an approximation `New.IsApproximatingMonoid s c N`, the sum over `i` of
`c η i * p.val.snd (η, i)` tends to `p.val.fst` as `η > 0` tends to `0`, uniformly over `p ∈ N`. -/
lemma IsApproximatingMonoid.tendstoUniformly {s : Set.Ioi (0 : ℝ) → ℕ}
    {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K}
    {N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))}
    (h_apx : IsApproximatingMonoid s c N) :
    TendstoUniformly (fun (η : Set.Ioi (0 : ℝ)) (p : N) ↦ ∑ i : Fin (s η), c η i * p.val.snd ⟨η, i⟩)
      (fun p : N ↦ p.val.fst) atBot :=
  And.right h_apx

/-- Let `S` be a set of functions `ι → K`, with `K` a normed field, and let `f ≠ 0` lie in the
closure of the `K`-span of `S` for uniform convergence. Then there exist `s : (η > 0) → ℕ`,
coefficients `c η i ∈ K`, a closed submonoid `N` of pairs `(t, φ)` (with `t ∈ K` and `φ` a family
indexed by pairs `(η, i)`, `i < s η`) such that `∑_i c η i * φ (η, i) → t` as `η → 0` uniformly on
`N`, and functions `y (η, i)` in `S`, with the following property. If a linear operator that does
not increase the sup norm has `f` as eigenfunction with eigenvalue `t` and each `y (η, i)` as
eigenfunction with eigenvalue `φ (η, i)`, then `(t, φ) ∈ N`. -/
lemma exists_isApproximatingMonoid_of_mem_uniformClosure (hf : f ≠ 0)
    (hf_mem : f ∈ uniformClosure S) :
    ∃ (s : Set.Ioi (0 : ℝ) → ℕ) (c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K)
        (N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))),
      IsApproximatingMonoid s c N ∧
      ∃ y : (Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → S,
        ∀ p : K × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → K),
        (∃ T : End K (ι → K),
          -- (a) `T` is a contraction for the supremum norm
          (∀ (g : ι → K) (r : ℝ), (∀ x : ι, ‖g x‖ ≤ r) → ∀ x : ι, ‖T g x‖ ≤ r) ∧
          -- (b) `f` and the `y i` are eigenvectors, with eigenvalues `p.fst` and `p.snd i`
          T f = p.fst • f ∧
          ∀ i : (η : Set.Ioi (0 : ℝ)) × Fin (s η), T (y i) = p.snd i • y i) →
        p ∈ N := by
  -- Normalise `f z = 1` and approximate `f` within `η` by a combination of vectors of `S`. A
  -- contraction `T` keeps the error `≤ η`; evaluating at `z` puts the eigenvalue at `f` within
  -- `η` of a combination of the other eigenvalues. The bound passes to the closure of the monoid
  -- `N` of such eigenvalue systems.
  obtain ⟨z, hz : f z ≠ 0⟩ := Function.ne_iff.mp hf
  have h_approx (η : Set.Ioi (0 : ℝ)) : ∃ (m : ℕ) (a : Fin m → K) (y : Fin m → S),
      ∀ w : ι, ‖((f z)⁻¹ • f - ∑ j, a j • (y j).val) w‖ ≤ η := by
    simpa [mem_span_set'] using mem_uniformClosure.1 (smul_mem _ (f z)⁻¹ hf_mem) η η.prop
  choose s a y hy using h_approx
  -- `N`: the eigenvalue systems of contractions with eigenvectors `f` and all `y η j`.
  let N : Submonoid (K × ((Σ η : Set.Ioi (0 : ℝ), Fin (s η)) → K)) :=
    { carrier := {p | ∃ T : End K (ι → K),
        (∀ (g : ι → K) (r : ℝ), (∀ x : ι, ‖g x‖ ≤ r) → ∀ x : ι, ‖T g x‖ ≤ r) ∧
        T f = p.fst • f ∧ ∀ i, T (y i.fst i.snd) = p.snd i • y i.fst i.snd}
      mul_mem' := by
        rintro p p' ⟨T, hT_le, hT_f, hT_y⟩ ⟨T', hT'_le, hT'_f, hT'_y⟩
        exact ⟨T' * T, fun g r hg x ↦ hT'_le _ _ (hT_le g r hg) x,
          by simp [hT_f, hT'_f, mul_smul], fun i ↦ by simp [hT_y, hT'_y, mul_smul]⟩
      one_mem' := ⟨1, by simp⟩ }
  -- Evaluating at `z` the image under `T` of the approximation of `f / f z`.
  have h_dist (η : Set.Ioi (0 : ℝ)) :
      ∀ p ∈ N, dist p.fst (∑ j, a η j * (y η j).val z * p.snd ⟨η, j⟩) ≤ η := by
    rintro p ⟨T, hT, hTf, hTy⟩
    have h_bound : ‖T ((f z)⁻¹ • f - ∑ j, a η j • (y η j).val) z‖ ≤ η := hT _ _ (hy η) z
    simpa [hTy ⟨η, _⟩, hTf, hz, ← dist_eq_norm, mul_comm, ← mul_assoc] using h_bound
  refine ⟨s, fun η j ↦ a η j * (y η j).val z, N.topologicalClosure,
    ⟨isClosed_closure, tendstoUniformly_iff.2 fun ε hε ↦ ?_⟩, fun i ↦ y i.fst i.snd,
    fun _ hp ↦ subset_closure hp⟩
  filter_upwards [eventually_lt_atBot (⟨ε, hε⟩ : Set.Ioi (0 : ℝ))] with η hη p
  exact (le_on_closure (h_dist η) (by fun_prop) (by fun_prop) p.prop).trans_lt hη

/-- Given `New.IsApproximatingMonoid s c N`, let `B` be a polynomial in the variables `ι`, and let
`f p x` be elements of `N`. Then the sum over `i` of `c η i` times the value of `B` at the `(η, i)`
components of the `f p x` tends to the value of `B` at their first components, uniformly in `p`. -/
lemma IsApproximatingMonoid.tendstoUniformly_eval {P : Type*} {s : Set.Ioi (0 : ℝ) → ℕ}
    {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K}
    {N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))}
    (h_apx : IsApproximatingMonoid s c N) (B : MvPolynomial ι K) (f : P → ι → N) :
    TendstoUniformly
      (fun (η : Set.Ioi (0 : ℝ)) (p : P) ↦
        ∑ i : Fin (s η), c η i * B.eval fun x : ι ↦ (f p x).val.snd ⟨η, i⟩)
      (fun p : P ↦ B.eval fun x : ι ↦ (f p x).val.fst) atBot := by
  have hN : N.IsApproximating atBot c :=
    ⟨h_apx.1, tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.2 h_apx.2⟩
  exact tendstoUniformlyOn_univ.1 <|
    ((hN.tendstoUniformlyOn_eval B).comp fun p x ↦ (f p x).val).mono fun p _ x _ ↦ (f p x).prop

/-- A weak form of the Procesi–Taylor theorem: over an algebraically closed field `k` of
characteristic `0`, a function `T : G → k` that satisfies every polynomial identity holding among
the traces of homomorphisms `G →* GL n k` is the trace of such a homomorphism `r` with
non-degenerate trace form (`New.IsTraceNondeg`). -/
lemma exists_rep_of_trace_identities [IsAlgClosed k] [CharZero k] {T : G → k}
    (h_identities : ∀ B : MvPolynomial G k,
      (∀ x : G →* GL n k, eval (fun g : G ↦ (x g).val.trace) B = 0) → eval T B = 0) :
    ∃ r : G →* GL n k, IsTraceNondeg (n := n) r ∧ ∀ g : G, (r g).val.trace = T g := by
  obtain ⟨r, hr, htrace⟩ := TauCeti.exists_gl_trace_eq_of_trace_identities h_identities
  exact ⟨r, (isTraceNondeg_iff_isSemisimpleRepresentation r).2 hr, htrace⟩

/-- Let `N` be an approximating monoid (`IsApproximatingMonoid s c N`) and `F` a nontrivial filter
on `N` along which each coordinate `p.val.snd x` tends to `a x`. Then the first components are
Cauchy along `F`: the approximating sums converge along `F`, and they tend to the first component
uniformly on `N`. -/
private lemma cauchy_map_fst_of_tendsto {s : Set.Ioi (0 : ℝ) → ℕ}
    {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K}
    {N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))}
    (h_apx : IsApproximatingMonoid s c N) (F : Filter N) [F.NeBot]
    {a : (η : Set.Ioi (0 : ℝ)) × Fin (s η) → K}
    (h_tendsto : ∀ x : (η : Set.Ioi (0 : ℝ)) × Fin (s η),
      F.Tendsto (fun p : N ↦ p.val.snd x) (nhds (a x))) :
    Cauchy (F.map fun p : N ↦ p.val.fst) := by
  -- For each `η` the approximating sums converge along `F`: their differences tend to `0`.
  -- A uniform limit of such families is again Cauchy.
  have sum_diff (η : Set.Ioi (0 : ℝ)) :
      Tendsto (fun q : N × N ↦
          ∑ i, c η i * q.fst.val.snd ⟨η, i⟩ - ∑ i, c η i * q.snd.val.snd ⟨η, i⟩)
        (F ×ˢ F) (nhds 0) :=
    ((cauchy_map_iff_tendsto F _).mp
      (tendsto_finsetSum _ fun i _ ↦ (h_tendsto _).const_mul _).cauchy_map).right
  refine (cauchy_map_iff_tendsto F fun p : N ↦ p.val.fst).mpr ⟨map_neBot, ?_⟩
  exact ((h_apx.tendstoUniformly.comp Prod.fst).sub
    (h_apx.tendstoUniformly.comp Prod.snd)).tendsto_of_eventually_tendsto
      (.of_forall sum_diff) tendsto_const_nhds

/-- A limit of traces is a trace. Let `N` be a closed submonoid of pairs `(t, φ)` on which
`∑ i, c η i * φ (η, i)` tends to `t` uniformly as `η → 0` (`IsApproximatingMonoid s c N`). For each
`g` let `F g` be a nontrivial filter on `N` along which `t` eventually lies in the complete set `L`
and each `φ x` tends to the trace of `r x g`, with each `r x` continuous. Then some continuous `R`,
whose trace form is non-degenerate on the span of its matrices, has `(tr (R g), (tr (r x g))_x) ∈ N`
for all `g`. -/
lemma GaloisRep.exists_continuous_isTraceNondeg_of_tendsto_trace [TopologicalSpace G]
    [IsTopologicalGroup G] [IsAlgClosed K]
    [CharZero K] {s : Set.Ioi (0 : ℝ) → ℕ} {c : (η : Set.Ioi (0 : ℝ)) → Fin (s η) → K}
    {N : Submonoid (K × ((η : Set.Ioi (0 : ℝ)) × Fin (s η) → K))}
    (h_apx : IsApproximatingMonoid s c N) (F : G → Filter N) [∀ g : G, (F g).NeBot] {L : Set K}
    (hL : IsComplete L) (h_mem : ∀ g : G, ∀ᶠ p : N in F g, p.val.fst ∈ L)
    {r : (η : Set.Ioi (0 : ℝ)) × Fin (s η) → G →* GL n K}
    (hr_cont : ∀ x : (η : Set.Ioi (0 : ℝ)) × Fin (s η), Continuous (r x))
    (h_tendsto : ∀ (g : G) (x : (η : Set.Ioi (0 : ℝ)) × Fin (s η)),
      (F g).Tendsto (fun p : N ↦ p.val.snd x) (nhds (r x g).val.trace)) :
    ∃ R : G →* GL n K,
      Continuous R ∧ IsTraceNondeg R ∧
      ∀ g : G,
        ((R g).val.trace, fun x : (η : Set.Ioi (0 : ℝ)) × Fin (s η) ↦ (r x g).val.trace) ∈ N := by
  -- Along `F g` the first components have a limit `T g`. The approximation passes to the limit,
  -- so `T` is continuous and obeys the trace identities: it is a trace.
  have h_lim (g : G) : ∃ t : K, (F g).Tendsto (fun p : N ↦ p.val.fst) (nhds t) :=
    (hL _ (cauchy_map_fst_of_tendsto h_apx (F g) (h_tendsto g))
      (tendsto_principal.mpr (h_mem g))).imp fun _ ht ↦ ht.2
  choose T hT using h_lim
  -- The limit system at `g`, as a point of the closed monoid `N`.
  let point (g : G) : N := ⟨(T g, fun x ↦ (r x g).val.trace), h_apx.isClosed_carrier.mem_of_tendsto
    (.prodMk_nhds (hT g) (tendsto_pi_nhds.2 (h_tendsto g))) (by simp)⟩
  have T_cont : Continuous T := by
    have sum_cont (η : Set.Ioi (0 : ℝ)) :
        Continuous fun g : G ↦ ∑ i : Fin (s η), c η i * (r ⟨η, i⟩ g).val.trace := by fun_prop
    exact (h_apx.tendstoUniformly.comp point).continuous (.of_forall sum_cont)
  -- A polynomial `D` that vanishes on all traces vanishes on their limit `T`.
  have T_identities (D : MvPolynomial G K)
      (hD : ∀ x : G →* GL n K, eval (fun g : G ↦ (x g).val.trace) D = 0) : eval T D = 0 := by
    have h_lim : Tendsto (fun η : Set.Ioi (0 : ℝ) ↦
        ∑ i : Fin (s η), c η i * D.eval fun g : G ↦ (r ⟨η, i⟩ g).val.trace) atBot
          (nhds (D.eval T)) :=
      (h_apx.tendstoUniformly_eval D ![point]).tendsto_at 0
    simpa [hD, eq_comm] using h_lim
  obtain ⟨R, hR, trace_R⟩ := exists_rep_of_trace_identities T_identities
  obtain rfl : (fun g ↦ (R g).val.trace) = T := funext trace_R
  exact ⟨R, hR.continuous_of_trace T_cont, hR, fun g ↦ (point g).prop⟩

end New

end Pseudorepresentation

end
