module

public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.LinearAlgebra.Matrix.Echelon.Rows
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.Monotonicity.Lemmas
public import Lib.Weil.Unramified.HeckeGL
public import Lib.LocalGL.Iwahori.ParahoricStructure
import Lib.Adelic.Adeles.IdeleModulus
import Lib.General.LinearAlgebra.HermiteForm
import Lib.LocalGL.Iwahori.QuadraticRelation

/-!
# Iwahori degrees, partial Hecke sums and Satake's formula

Let `F` be the completion at `w`, with ring of integers `𝒪`, uniformiser `ϖ` and residue field of
order `q`, and let `K0 = New.proIwahori` be the pro-`p` Iwahori subgroup of `GL_N(𝒪)`. An exponent
is a linear form that is an eigenform for the torus character
`New.torusChar θ = ∏ θ_i(t_i) |t_i| ^ (N - 1 - i)`. This file computes the Hecke operator of a
dominant double coset `K0 t K0` on `K0`-fixed vectors by counting its cosets. It defines partial
Hecke operators as sums over the `g` in `New.basicDoubleCoset` (`ϖ 𝒪^N ⊆ g 𝒪^N ⊆ 𝒪^N`,
colength `j`) whose lattice contains the first `r` basis vectors. A count of hyperplanes over the
residue field relates `r` and `r + 1` and gives Satake's formula for the eigenvalue on an exponent.
It also proves a duality of lattices for these operators.

## Main definitions and results

* `New.heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul`: the operator of a dominant double coset
  `K t K` (`K = proIwahori`) on `K`-fixed vectors, through the number `New.iwahoriDegree t` of its
  cosets.
* `New.partialCosets`, `New.partialHecke`: the lattices that contain the first `r` basis vectors,
  and the sum over them. It is the `j`-th Hecke operator for `r = 0`, and `0` for `r = N`, `0 < j`.
* `New.echelonRows`, `New.card_echelonRows_mem_residueKer`: the rows `(0, …, 0, 1, *, …, *)` over
  the residue field, and how many of them kill a lattice.
* `New.partialHecke_hyperplane_count`: a count of hyperplanes that relates `r` and `r + 1`.
* `New.IsExponent.apply_partialHecke`: Satake's formula for the eigenvalue on an exponent, by
  descent in `r`.

Notions from other files:
* `New.dominantTorus`: The diagonal t with `v (t i) ≤ v (t j)` for i ≤ j.
* `New.blockParahoric`: For a level function b on the indices, the g in GL_N(𝒪) with g_ij in the
  maximal ideal whenever b(j) < b(i).
* `New.IsExponent`: For a character ξ of the torus, the linear form l satisfies l(ρ(t) · mean of x
  over K0) = ξ(t) l(x) for all x and all dominant t.
* `New.heckeCoset`: The Hecke operator of the double coset KgK: the sum of ρ(h) over chosen
  representatives h of the cosets hK in KgK.
* `New.compactMean`: The mean of ρ(h)x over h in a compact subgroup H, for a smooth ρ.

## Relation to the literature

Known; see `Lib.LocalGL.Iwahori.SphericalExponents` for sources.
-/

@[expose] public section

noncomputable section

section HeckeCounts

open Matrix Module WithZero Valued Finset DoubleCoset Ideal Pi Fin Quotient Nat
  Function.HasFiniteSupport

namespace New

variable {E V : Type*} [Field E] [NumberField E] {w : FinPlace E} [AddCommGroup V] [Module ℂ V]
  {N j : ℕ} {ρ : Representation ℂ (GL (Fin N) (LocField w)) V} {ϖ : (LocField w)ˣ}
  {g k : GL (Fin N) (LocField w)} {m : ℕ} {x : V} (r : Fin N)

/-! ### Double cosets of the pro-`p` Iwahori subgroup -/

attribute [-simp] WithZero.inv_exp
attribute [local simp] WithZero.exp_neg

/-- The product of `‖t j / t i‖` over the pairs `i < j`. For dominant `t` it is the number of
cosets in `K0 t K0 / K0`, the factor in `New.heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul`. -/
@[simp]
def iwahoriDegree (t : Fin N → (LocField w)ˣ) : ℂ :=
  ∏ p : Fin N × Fin N with p.1 < p.2, ‖(t p.2 / t p.1).val‖

/-- Let `t` be a torus element and `x` be fixed by `K = proIwahori`. If the `r c * t`, for `c` in a
finite type `C` and `r c ∈ K`, represent each coset of `K t K / K` exactly once, then the operator
of the double coset `K t K` sends `x` to `#C` times the mean over `K` of `ρ t x`. -/
private lemma heckeFun_iwahoriDoubleCoset_eq_card_smul [IsSmoothRep ρ] {t : Fin N → (LocField w)ˣ}
    {C : Type*} [Fintype C] {r : C → GL (Fin N) (LocField w)} (hr_mem : ∀ c : C, r c ∈ proIwahori)
    (h_unique : ∀ k ∈ proIwahori, ∃! c : C, (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori)
    (hx : x ∈ levelSpace ρ proIwahori) :
    heckeFun ρ proIwahori ((iwahoriDoubleCoset t).indicator 1) x =
      (Fintype.card C : ℂ) • compactMean ρ proIwahori (ρ (diagGL t) x) := by
  set f : GL (Fin N) (LocField w) → ℂ := (iwahoriDoubleCoset t).indicator 1
  have hf : IsHeckeFunction proIwahori f := isHeckeFunction_doubleCoset isOpen_proIwahori (diagGL t)
  -- The `r c * t` represent the cosets of the double coset, each once.
  have h_sum : heckeFun ρ proIwahori f x = ∑ c : C, ρ (r c) (ρ (diagGL t) x) := by
    have hs := heckeCoset_eq_sum (t := diagGL t) (s := univ) (r := fun c ↦ r c * diagGL t) hx
      (fun c _ ↦ (DoubleCoset.mul_mem_doubleCoset_iff (hr_mem c)).2 (mem_doubleCoset_self _ _ _))
      (fun c _ d _ h ↦ (h_unique (r c) (hr_mem c)).unique (by simp [one_mem]) h)
      (fun k hk ↦ by
        obtain ⟨c, hc, -⟩ := h_unique k hk
        exact ⟨c, mem_univ c, by simpa using inv_mem hc⟩)
    simpa [heckeCoset, f] using hs
  -- The left side is fixed by `K`, so it equals its mean.
  calc heckeFun ρ proIwahori f x
      = compactMean ρ proIwahori (heckeFun ρ proIwahori f x) :=
        (compactMean_eq_self _ (hf.heckeFun_mem hx)).symm
    _ = ∑ _c : C, compactMean ρ proIwahori (ρ (diagGL t) x) := by
        simp [h_sum, map_sum, compactMean_apply (hr_mem _)]
    _ = (Fintype.card C : ℂ) • compactMean ρ proIwahori (ρ (diagGL t) x) := by
        simp [Nat.cast_smul_eq_nsmul]

/-- For dominant `t`, the families `c` of classes `c (i, j)` in `𝒪 / (t i / t j)`, over the pairs
`i < j`. -/
private abbrev UnitriangularClasses (t : Fin N → (LocField w)ˣ) (ht : t ∈ dominantTorus) : Type _ :=
  ∀ p : {p : Fin N × Fin N // p.fst < p.snd}, 𝒪[LocField w] ⧸
    span {(⟨(t p.val.fst / t p.val.snd).val,
      by simp [v.mem_integer_iff, ht p.property.le, div_le_one_of_le₀]⟩ : 𝒪[LocField w])}

/-- The upper unitriangular integral matrix whose entries above the diagonal are representatives of
the classes `c`. -/
private def unitriangularOfClasses {t : Fin N → (LocField w)ˣ} {ht : t ∈ dominantTorus}
    (c : UnitriangularClasses t ht) : Matrix (Fin N) (Fin N) (LocField w) :=
  of fun i j ↦ (if h : i < j then (c ⟨(i, j), h⟩).out else diagonal 1 i j : 𝒪[LocField w]).val

/-- Let `t` be dominant, and let `r c ∈ K = proIwahori` have the matrix `unitriangularOfClasses c`
for each family `c` of classes. Then for each `k ∈ K` exactly one `c` has `(k t)⁻¹ (r c t) ∈ K`: the
cosets `r c * t * K` are those of the double coset `K t K`, each once. -/
private lemma existsUnique_inv_mul_mem_proIwahori {t : Fin N → (LocField w)ˣ}
    (ht : t ∈ dominantTorus) [Finite (UnitriangularClasses t ht)]
    {r : UnitriangularClasses t ht → GL (Fin N) (LocField w)}
    (hr_mem : ∀ c : UnitriangularClasses t ht, r c ∈ proIwahori)
    (hr : ∀ c : UnitriangularClasses t ht, (r c).val = unitriangularOfClasses c)
    {k : GL (Fin N) (LocField w)} (hk : k ∈ proIwahori) :
    ∃! c : UnitriangularClasses t ht, (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori := by
  have hr_tri (c : UnitriangularClasses t ht) : r c ∈ unitriangular id (LocField w) := by
    simp +contextual [hr, unitriangularOfClasses, not_lt_of_ge, apply_ite, Matrix.one_apply]
  -- Replace `k` by an upper unitriangular `u` with `k t K = u t K`, and let `Ψ c` be the classes
  -- of the entries of `u⁻¹ * r c` above the diagonal.
  obtain ⟨u, ⟨hu_tri, hu_mem⟩, huk⟩ : ∃ u ∈ unitriangular id (LocField w) ⊓ proIwahori,
      (diagGL t)⁻¹ * (u⁻¹ * k) * diagGL t ∈ proIwahori :=
    exists_unipotent_conj_mem_proIwahori ht hk
  have h_entry_int (c : UnitriangularClasses t ht) (p : {p : Fin N × Fin N // p.fst < p.snd}) :
      (u⁻¹ * r c).val p.val.fst p.val.snd ∈ 𝒪[LocField w] :=
    (mem_proIwahori.mp (proIwahori.mul_mem (inv_mem hu_mem) (hr_mem c))).left _ _
  let Ψ (c : UnitriangularClasses t ht) : UnitriangularClasses t ht := fun p ↦
    Ideal.Quotient.mk _ ⟨(u⁻¹ * r c).val p.val.fst p.val.snd, h_entry_int c p⟩
  have h_iff (c : UnitriangularClasses t ht) :
      (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori ↔ Ψ c = 0 := by
    have h_conj_tri : (diagGL t)⁻¹ * (u⁻¹ * r c * diagGL t) ∈ unitriangular id (LocField w) := by
      rw [← mul_assoc]
      exact conj_mem_unitriangular (blockTriangular_diagonal _)
        (mul_mem (inv_mem hu_tri) (hr_tri c))
    rw [← mul_mem_cancel_left huk]
    -- Conjugation by `t` divides the entry `(i, j)` by `t i / t j`.
    simp only [mul_assoc, _root_.mul_inv_rev, mul_inv_cancel_left]
    rw [← mul_assoc u⁻¹, mem_proIwahori_iff_of_unitriangular h_conj_tri]
    have h_entry (i j : Fin N) (hij : i < j) :
        v (((diagGL t)⁻¹ * (u⁻¹ * r c * diagGL t)).val i j) ≤ 1 ↔ Ψ c ⟨(i, j), hij⟩ = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_dvd, (Valuation.integer.isIntegers v).dvd_iff_le]
      have h_val : ((diagGL t)⁻¹ * (u⁻¹ * r c * diagGL t)).val i j =
          (u⁻¹ * r c).val i j / (t i / t j).val := by
        rw [Units.val_mul, Units.val_mul, ← map_inv, coe_diagGL, coe_diagGL, diagonal_mul,
          mul_diagonal, Pi.inv_apply, Units.val_inv_eq_inv_val, Units.val_div_eq_div_val,
          div_div_eq_mul_div, div_eq_mul_inv]
        ring
      rw [h_val, map_div₀, div_le_one₀ (v.pos_iff.mpr (t i / t j).ne_zero)]
      rfl
    exact ⟨fun h ↦ funext fun ⟨(i, j), hij⟩ ↦ (h_entry i j hij).mp (h i j hij),
      fun h i j hij ↦ (h_entry i j hij).mpr (congrFun h ⟨(i, j), hij⟩)⟩
  -- `Ψ` is injective: in each column compare the entries from the bottom up.
  have h_inj : Ψ.Injective := by
    refine fun c d hcd ↦ funext fun ⟨(i, j), hij⟩ ↦ ?_
    induction i using WellFoundedGT.induction with | ind i ih =>
    have h_below (a : Fin N) (ha : i < a) : (r c).val a j = (r d).val a j := by
      by_cases haj : a < j
      · simp [hr, unitriangularOfClasses, haj, ih a ha haj]
      · simp [hr, unitriangularOfClasses, haj]
    have h_sub : (r c).val i j - (r d).val i j = (u⁻¹ * r c).val i j - (u⁻¹ * r d).val i j :=
      (mul_apply_sub_mul_apply_of_unitriangular (inv_mem hu_tri) h_below).symm
    -- The representatives of `c` and `d` at `(i, j)` differ by the difference of the entries of
    -- `u⁻¹ * r c` and `u⁻¹ * r d`, which lies in the ideal as `Ψ c = Ψ d`.
    have h_out : (c ⟨(i, j), hij⟩).out - (d ⟨(i, j), hij⟩).out =
        ⟨(u⁻¹ * r c).val i j, h_entry_int c ⟨(i, j), hij⟩⟩ -
          ⟨(u⁻¹ * r d).val i j, h_entry_int d ⟨(i, j), hij⟩⟩ := by
      apply Subtype.ext
      simpa [hr, unitriangularOfClasses, show i < j from hij] using h_sub
    refine Quotient.out_equiv_out.mp ((Submodule.quotientRel_def _).mpr ?_)
    rw [h_out]
    exact Ideal.Quotient.eq.mp (congrFun hcd ⟨(i, j), hij⟩)
  exact (existsUnique_congr h_iff).mpr (h_inj.bijective_of_finite.existsUnique 0)

/-- Let `K = proIwahori` be the pro-`p` Iwahori subgroup (upper unitriangular modulo the maximal
ideal), `ρ` smooth, and `t` dominant (`v (t i) ≤ v (t j)` for `i ≤ j`). Then for `x` fixed by `K`,
the Hecke operator of the indicator of the double coset `K diag(t) K` sends `x` to `iwahoriDegree t`
times the mean over `K` of `ρ (diag t) x`. Here `iwahoriDegree t` is the product of `‖t j / t i‖`
over `i < j`, the number of cosets in `K t K / K`. -/
@[simp↓] lemma heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul [IsSmoothRep ρ]
    {t : Fin N → (LocField w)ˣ} (ht : t ∈ dominantTorus) (hx : x ∈ levelSpace ρ proIwahori) :
    heckeFun ρ proIwahori ((iwahoriDoubleCoset t).indicator 1) x =
      iwahoriDegree t • compactMean ρ proIwahori (ρ (diagGL t) x) := by
  -- The cosets in `K t K / K` are those of `r c * t`, where `r c` is upper unitriangular with
  -- entries `(i, j)` running over `𝒪 / (t i / t j)`. There are `iwahoriDegree t` of them, and each
  -- contributes the same vector after the mean over `K`.
  let C : Type _ := UnitriangularClasses t ht
  have h_card : iwahoriDegree t = (Nat.card C : ℝ) := by
    -- `𝒪 / (a)` has `‖a‖⁻¹` elements.
    rw [Nat.card_pi, Nat.cast_prod]
    -- `↓` makes both rewrites fire before their subterms are simplified.
    simp [↓genIndex_eq_inv_norm, ↓← genIndex_eq_card (isOpen_integer _) (isCompact_LocInt _),
      prod_subtype _ mem_filter_univ]
  have h_card_ne : Nat.card C ≠ 0 := by
    have h_degree_ne : iwahoriDegree t ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p _ ↦ by
        rw [Complex.ofReal_ne_zero, norm_ne_zero_iff]
        exact (t p.2 / t p.1).ne_zero
    rw [h_card] at h_degree_ne
    exact_mod_cast h_degree_ne
  have : Finite C := Nat.finite_of_card_ne_zero h_card_ne
  let : Fintype C := Fintype.ofFinite C
  -- An element `r c` of `K` with the matrix `unitriangularOfClasses c`.
  have hM_tri (c : C) : (∀ i j : Fin N, j < i → v (unitriangularOfClasses c i j) < 1) ∧
      ∀ i : Fin N, v (unitriangularOfClasses c i i - 1) < 1 := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simp only [unitriangularOfClasses, of_apply, hij.asymm, ↓reduceDIte,
        diagonal_apply_ne _ hij.ne', ZeroMemClass.coe_zero, map_zero, _root_.zero_lt_one]
    · simp only [unitriangularOfClasses, of_apply, lt_irrefl i, ↓reduceDIte, diagonal_apply_eq,
        Pi.one_apply, OneMemClass.coe_one, sub_self, map_zero, _root_.zero_lt_one]
  have h_lift (c : C) : ∃ g ∈ proIwahori, g.val = unitriangularOfClasses c :=
    exists_proIwahori_coe_eq (unitriangularOfClasses c)
      (fun i j ↦ (if h : i < j then (c ⟨(i, j), h⟩).out else diagonal 1 i j : 𝒪[LocField w]).2)
      (hM_tri c)
  choose r hr_mem hr using h_lift
  have h_unique (k : GL (Fin N) (LocField w)) (hk : k ∈ proIwahori) :
      ∃! c : C, (k * diagGL t)⁻¹ * (r c * diagGL t) ∈ proIwahori :=
    existsUnique_inv_mul_mem_proIwahori ht hr_mem hr hk
  rw [heckeFun_iwahoriDoubleCoset_eq_card_smul hr_mem h_unique hx, h_card,
    Fintype.card_eq_nat_card, Complex.ofReal_natCast]

/-- The value of the norm character at `x` is the norm of `x`. -/
lemma coe_normAbsChar_locField (x : (LocField w)ˣ) : (normAbsChar x).val = ‖x.val‖ := by
  simp [normAbsChar, norm_locField_eq_q_zpow, ← card_ResField,
    show Nat.card 𝓀[LocField w] = Nat.card (ResField w) from rfl]

/-- For `N ≥ 1` and a uniformiser `ϖ` (`hϖ`), write `t = (ϖ, 1, …, 1)` and `K0 = proIwahori`.
Then (a) `t` is dominant; (b) on `K0`-fixed vectors the Hecke operator of `K0 t K0` is
`q ^ (N - 1)` times the mean over `K0` of `ρ t`, where `q` is the order of the residue field. -/
lemma heckeCoset_mulSingle_zero_eq (hϖ : v ϖ.val = exp (-1)) [IsSmoothRep ρ] [NeZero N]
    (hx : x ∈ levelSpace ρ proIwahori) :
    let t : Fin N → (LocField w)ˣ := mulSingle 0 ϖ
    t ∈ dominantTorus ∧
    heckeCoset ρ proIwahori (diagGL t) x =
      (w.q : ℂ) ^ (N - 1) • compactMean ρ proIwahori (ρ (diagGL t) x) := by
  intro t
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne N)
  have h_dom : t ∈ dominantTorus := by
    simp +decide [t, dominantTorus, Monotone, hϖ, Fin.forall_fin_succ]
  -- Only the pairs `(0, j)` with `0 < j` contribute to the degree, each the factor `‖ϖ⁻¹‖ = q`.
  have h_deg : iwahoriDegree t = (w.q : ℂ) ^ n := by
    simp +decide [t, hϖ, norm_locField_eq_q_zpow, prod_filter, Fintype.prod_prod_type,
      Fin.prod_univ_succ]
  refine ⟨h_dom, ?_⟩
  rw [heckeCoset, heckeFun_iwahoriDoubleCoset_eq_iwahoriDegree_smul h_dom hx, h_deg,
    Nat.add_sub_cancel]

/-! ### Lattices that contain the first basis vectors -/

/-- The `g` in `New.basicDoubleCoset` (colength `j`) whose lattice `g 𝒪^N` contains the first `r`
basis vectors, that is, the first `r` columns of `g⁻¹` are integral. -/
def partialCosets (r j : ℕ) : Set (GL (Fin N) (LocField w)) :=
  {g ∈ basicDoubleCoset (Fin N) w j | ∀ b a : Fin N, b.val < r → v (g⁻¹ a b) ≤ 1}

/-- The sum of `ρ g` over the cosets `g localIntGL` in `New.partialCosets r j`, one for each such
lattice. -/
def partialHecke (ρ : Representation ℂ (GL (Fin N) (LocField w)) V) (r j : ℕ) : End ℂ V :=
  heckeFun ρ (localIntGL (Fin N) w) ((partialCosets r j).indicator 1)

/-- `partialCosets m j` is stable under left multiplication by the parahoric subgroup
`blockParahoric (fun i ↦ i + 1 - m)` and under right multiplication by `GL N (𝒪)`
(`localIntGL`). -/
private lemma mul_mul_mem_partialCosets {l : GL (Fin N) (LocField w)}
    (hl : l ∈ localIntGL (Fin N) w) (hk : k ∈ blockParahoric fun i ↦ i + 1 - m)
    (hg : g ∈ partialCosets m j) : k * g * l ∈ partialCosets m j := by
  obtain ⟨hg_basic, hg_cols⟩ := hg
  obtain ⟨hk_int, -⟩ := mem_blockParahoric.mp hk
  refine ⟨mul_mul_mem_basicDoubleCoset hg_basic hk_int hl, fun b a _ ↦ ?_⟩
  -- Every term of the entry `(i, b)` of `g⁻¹ * k⁻¹` is integral, for a column `b < m`.
  have h_term (i c : Fin N) : v (g⁻¹ i c) * v (k⁻¹ c b) ≤ 1 := by
    by_cases hc : c.val < m
    · exact mul_le_one (hg_cols c i hc) (hk_int.isIntMatrix_inv c b)
    · -- Here `v (g⁻¹ i c) ≤ exp 1` only, but `k⁻¹ c b` lies in the maximal ideal as `b < m ≤ c`.
      have h_small : v (k⁻¹ c b) < 1 := (mem_blockParahoric.mp (inv_mem hk)).2 c b (by lia)
      obtain ⟨-, hg_inv_le, -⟩ := hg_basic
      grw [hg_inv_le]
      simpa [← lt_mul_exp_iff_le] using h_small
  -- `(k * g * l)⁻¹ = l⁻¹ * (g⁻¹ * k⁻¹)` and `l⁻¹` is integral.
  exact 𝒪[LocField w].sum_mem fun i _ ↦ mul_mem (hl.isIntMatrix_inv a i)
    (v.map_sum_le fun c _ ↦ (map_mul v _ _).trans_le (h_term i c))

/-- `partialCosets m j` is the set of `g` in the basic double coset of colength `j` whose lattice
`g 𝒪^N` contains the first `m` standard basis vectors. This set is (a) invariant under left
multiplication by the parahoric subgroup `blockParahoric (fun i ↦ i + 1 - m)`, whose first block has
size `m` and all others size `1`, and (b) invariant under right multiplication by `GL N (𝒪)`
(`localIntGL`). -/
@[simp]
lemma mul_mem_partialCosets_iff :
    -- (a)
    (k ∈ blockParahoric (fun i : ℕ ↦ i + 1 - m) →
     (k * g ∈ partialCosets m j ↔ g ∈ partialCosets m j)) ∧
    -- (b)
    (k ∈ localIntGL (Fin N) w → (g * k ∈ partialCosets m j ↔ g ∈ partialCosets m j)) := by
  -- Prove stability; for `k` and for `k⁻¹` it gives both directions of each equivalence.
  have h_mul_mul_mem (g k l : GL (Fin N) (LocField w)) (hl : l ∈ localIntGL (Fin N) w)
      (hk : k ∈ blockParahoric fun i ↦ i + 1 - m) (hg : g ∈ partialCosets m j) :
      k * g * l ∈ partialCosets m j :=
    mul_mul_mem_partialCosets hl hk hg
  refine ⟨fun hk ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun hk ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · simpa using h_mul_mul_mem (k * g) k⁻¹ 1 (one_mem _) (inv_mem hk) h
  · simpa using h_mul_mul_mem g k 1 (one_mem _) hk h
  · simpa using h_mul_mul_mem (g * k) 1 k⁻¹ (inv_mem hk) (one_mem _) h
  · simpa using h_mul_mul_mem g 1 k hk (one_mem _) h

lemma hasFiniteCosets_partialCosets :
    HasFiniteCosets (A := ℂ) (localIntGL (Fin N) w) ((partialCosets m j).indicator 1) := by
  have h_sub : partialCosets m j ⊆ basicDoubleCoset (Fin N) w j := Set.sep_subset _ _
  refine (isHeckeFunction_basicDoubleCoset (A := ℂ) j).left.subset ?_
  -- The indicator of the smaller set vanishes wherever that of the larger one does.
  simpa using fun g hg ↦ h_sub hg

/-- For `r = 0` the condition on basis vectors is empty, and `New.partialHecke ρ 0 j` is the `j`-th
Hecke operator `New.heckeGL ρ j`. -/
lemma partialHecke_zero_eq_heckeGL : partialHecke ρ 0 j = heckeGL ρ j := by
  simp [partialHecke, partialCosets, heckeGL]

/-- No lattice of positive colength contains all `N` basis vectors, so
`New.partialHecke ρ N (j + 1)` is `0`. -/
@[simp]
lemma partialHecke_top_eq_zero : partialHecke ρ N (j + 1) = 0 := by
  -- `partialCosets N (j + 1)` is empty: `g` and `g⁻¹` integral force `v (det g) = 1`.
  have h_empty (g : GL (Fin N) (LocField w)) : g ∉ partialCosets N (j + 1) := by
    rintro ⟨⟨h_int, -, h_det⟩, h_inv⟩
    have hg : g ∈ localIntGL (Fin N) w := mem_intGL.mpr ⟨h_int, fun a b ↦ h_inv b a b.isLt⟩
    have h_exp_ne : (exp (-↑(j + 1)) : ℤᵐ⁰) ≠ 1 := fun h_eq ↦ nomatch h_eq
    exact h_exp_ne (h_det.symm.trans (mem_intGL_iff_det.mp hg).2)
  simp [partialHecke, heckeFun, h_empty]

/-- In the inverse matrix, the first `m` columns must be integral and every other
column may have valuation up to `exp 1`. -/
private lemma mem_partialCosets_iff_entry_bounds :
    g ∈ partialCosets m j ↔ (∀ a b : Fin N, v (g.val a b) ≤ 1) ∧
      (∀ a b : Fin N, v (g⁻¹.val a b) ≤ if b.val < m then 1 else exp 1) ∧
      v g.val.det = exp (-↑j) := by
  have h_one : (1 : ℤᵐ⁰) ≤ exp 1 := by rw [← exp_zero]; exact exp_le_exp.mpr (by decide)
  constructor
  · rintro ⟨⟨h_entries, h_inv, h_det⟩, h_first⟩
    refine ⟨h_entries, fun a b ↦ ?_, h_det⟩
    split_ifs with hb
    · exact h_first b a hb
    · exact h_inv a b
  · rintro ⟨h_entries, h_inv, h_det⟩
    refine ⟨⟨h_entries, fun a b ↦ (h_inv a b).trans ?_, h_det⟩, fun b a hb ↦ ?_⟩
    · split_ifs <;> first | exact h_one | exact le_rfl
    · simpa [hb] using h_inv a b

/-- Dividing row `r` by the uniformiser `ϖ` (`hϖ`): the product lies in `partialCosets (r + 1) j`
iff `g` lies in `partialCosets r (j + 1)` and row `r` of `g` vanishes modulo `ϖ`. -/
lemma inv_mul_mem_partialCosets_iff (hϖ : v ϖ.val = exp (-1)) (r : Fin N)
    (g : GL (Fin N) (LocField w)) :
    (diagGL (mulSingle r ϖ))⁻¹ * g ∈ partialCosets (r + 1) j ↔
      g ∈ partialCosets r (j + 1) ∧ g.val.map residueOrZero r = 0 := by
  -- Row `r` of the product is row `r` of `g` divided by `ϖ`: it is integral iff row `r` of `g` lies
  -- in the maximal ideal. Column `r` of the inverse gains the factor `ϖ`, the determinant `ϖ⁻¹`.
  have h_inv_val : v ϖ⁻¹.val = exp 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hϖ, WithZero.exp_neg, inv_inv]
  have h_mul (a b : Fin N) :
      ((diagGL (mulSingle r ϖ))⁻¹ * g).val a b = (if a = r then ϖ⁻¹.val else 1) * g.val a b := by
    rw [Units.val_mul, ← map_inv, coe_diagGL, diagonal_mul, Pi.inv_apply, mulSingle_apply]
    split_ifs <;> simp
  have h_im (a b : Fin N) :
      (((diagGL (mulSingle r ϖ))⁻¹ * g)⁻¹).val a b =
        g⁻¹.val a b * (if b = r then ϖ.val else 1) := by
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, coe_diagGL, mul_diagonal, mulSingle_apply]
    split_ifs <;> simp
  have h_det : v ((diagGL (mulSingle r ϖ))⁻¹ * g).val.det = exp 1 * v g.val.det := by
    rw [Units.val_mul, Matrix.det_mul, map_mul, ← map_inv, coe_diagGL, Matrix.det_diagonal,
      map_prod, Finset.prod_eq_single r (fun i _ hi ↦ by simp [hi]) (by simp)]
    simp only [Pi.inv_apply, mulSingle_eq_same, h_inv_val]
  have h_mul_exp_le_one (x : ℤᵐ⁰) : exp 1 * x ≤ 1 ↔ x < 1 := by
    rw [mul_comm (exp 1), ← lt_mul_exp_iff_le one_ne_zero, mul_lt_mul_iff_left₀ exp_pos]
  -- The divided row is integral exactly when its original entries reduce to zero.
  have h_row (a b : Fin N) :
      v (((diagGL (mulSingle r ϖ))⁻¹ * g).val a b) ≤ 1 ↔
        v (g.val a b) ≤ 1 ∧ (a = r → residueOrZero (g.val a b) = 0) := by
    rw [h_mul, map_mul]
    by_cases h : a = r
    · subst a
      simp only [↓reduceIte, h_inv_val, h_mul_exp_le_one, forall_const]
      exact ⟨fun h ↦ ⟨h.le, (residueOrZero_eq_zero_iff_lt h.le).mpr h⟩,
        fun ⟨h, h_zero⟩ ↦ (residueOrZero_eq_zero_iff_lt h).mp h_zero⟩
    · simp [h]
  -- Multiplying inverse column r by the uniformiser changes its bound from exp 1 to 1.
  have h_col (a b : Fin N) :
      v ((((diagGL (mulSingle r ϖ))⁻¹ * g)⁻¹).val a b) ≤
          (if b.val < r.val + 1 then 1 else exp 1) ↔
        v (g⁻¹.val a b) ≤ if b.val < r.val then 1 else exp 1 := by
    rw [h_im, map_mul]
    by_cases h : b = r
    · subst b
      simp only [↓reduceIte, Nat.lt_succ_self, lt_self_iff_false, hϖ, WithZero.exp_neg,
        mul_inv_le_iff₀ (exp_pos (a := (1 : ℤ))), one_mul]
    · have h_lt : b.val < r.val + 1 ↔ b.val < r.val := by
        have h_ne : b.val ≠ r.val := fun heq ↦ h (Fin.ext heq)
        omega
      simp [h, h_lt]
  have h_degree : exp (-(j : ℤ)) = (exp 1 : ℤᵐ⁰) * exp (-(↑(j + 1) : ℤ)) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [mem_partialCosets_iff_entry_bounds, mem_partialCosets_iff_entry_bounds, h_det, h_degree,
    mul_right_inj' exp_pos.ne', funext_iff]
  simp only [h_row, h_col, Matrix.map_apply, Pi.zero_apply]
  constructor
  · rintro ⟨h_rows, h_inv, h_det⟩
    exact ⟨⟨fun a b ↦ (h_rows a b).1, h_inv, h_det⟩, fun b ↦ (h_rows r b).2 rfl⟩
  · rintro ⟨⟨h_rows, h_inv, h_det⟩, h_zero⟩
    exact ⟨fun a b ↦ ⟨h_rows a b, fun h ↦ h.symm ▸ h_zero b⟩, h_inv, h_det⟩

/-- The diagonal projection onto the first `m` coordinates of `Fin N` over `LocField w`. -/
private abbrev firstCoordsProj (w : FinPlace E) (N m : ℕ) :
    Matrix (Fin N) (Fin N) (LocField w) :=
  diagonal fun i : Fin N ↦ if i.val < m then 1 else 0

/-- A vector `u` over the residue field lies in the residue kernel of the diagonal projection
`firstCoordsProj w N m` onto the first `m` coordinates iff `u i = 0` for all `i < m`. -/
private lemma mem_residueKer_firstCoordsProj (u : Fin N → ResField w) :
    u ∈ residueKer (firstCoordsProj w N m) ↔ ∀ i : Fin N, i.val < m → u i = 0 := by
  have hz_map : (firstCoordsProj w N m).map residueOrZero =
      diagonal fun i : Fin N ↦ if i.val < m then 1 else 0 := by
    ext a b
    rw [Matrix.map_apply]
    dsimp only [firstCoordsProj]
    by_cases hab : a = b
    · subst hab
      rw [diagonal_apply_eq, diagonal_apply_eq]
      split_ifs
      · exact (residueOrZero_coe 1).trans (IsLocalRing.residue _).map_one
      · exact (residueOrZero_coe 0).trans (IsLocalRing.residue _).map_zero
    · rw [diagonal_apply_ne _ hab, diagonal_apply_ne _ hab]
      exact (residueOrZero_coe 0).trans (IsLocalRing.residue _).map_zero
  rw [LinearMap.mem_ker, mulVecLin_apply, hz_map, funext_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · have hi' := h i
    rw [mulVec_diagonal, Pi.zero_apply] at hi'
    simp only [hi, ↓reduceIte, one_mul] at hi'
    exact hi'
  · rw [mulVec_diagonal, Pi.zero_apply]
    split_ifs with hi
    · rw [one_mul, h i hi]
    · exact zero_mul _

/-- Let `g` lie in `basicDoubleCoset (Fin N) w j`. The lattice of `g` contains the first `m` basis
vectors iff the rows that kill `g` modulo the maximal ideal vanish at the indices below `m`. -/
lemma mem_partialCosets_iff_residueKer (hg : g ∈ basicDoubleCoset (Fin N) w j) :
    g ∈ partialCosets m j ↔
      ∀ u ∈ residueKer (transposeGL g).val, ∀ i : Fin N, i.val < m → u i = 0 := by
  -- For integral `z`, `z * (gᵀ)⁻¹` is integral iff the kernel of `gᵀ` modulo the maximal ideal lies
  -- in that of `z`; take for `z` the projection to the first `m` coordinates.
  let z : Matrix (Fin N) (Fin N) (LocField w) := firstCoordsProj w N m
  have h_integral_iff : (∀ a b : Fin N, v ((z * (transposeGL g)⁻¹.val) a b) ≤ 1) ↔
      (∀ a b : Fin N, v (z a b) ≤ 1) ∧ residueKer (transposeGL g).val ≤ residueKer z :=
    v_mul_inv_le_one_iff (transposeGL_mem_basicDoubleCoset.mpr hg)
  have hz : ∀ a b : Fin N, v (z a b) ≤ 1 := fun a b ↦ by
    dsimp only [z, firstCoordsProj]
    by_cases hab : a = b
    · subst hab
      rw [diagonal_apply_eq]
      split_ifs <;> simp
    · rw [diagonal_apply_ne _ hab, map_zero]
      exact _root_.zero_le
  have h_lhs :
      g ∈ partialCosets m j ↔ ∀ a b : Fin N, v ((z * (transposeGL g)⁻¹.val) a b) ≤ 1 := by
    refine ⟨fun h a b ↦ ?_, fun h ↦ ⟨hg, fun b a hb ↦ ?_⟩⟩
    · dsimp only [z, firstCoordsProj]
      rw [diagonal_mul]
      split_ifs with ha
      · rw [one_mul]
        exact h.2 a b ha
      · rw [zero_mul, map_zero]
        exact _root_.zero_le
    · have hba := h b a
      dsimp only [z, firstCoordsProj] at hba
      rw [diagonal_mul] at hba
      simp only [hb, ↓reduceIte, one_mul] at hba
      exact hba
  have h_rhs (u : Fin N → ResField w) : u ∈ residueKer z ↔ ∀ i : Fin N, i.val < m → u i = 0 :=
    mem_residueKer_firstCoordsProj u
  rw [h_lhs, h_integral_iff, and_iff_right hz]
  exact ⟨fun h u hu ↦ (h_rhs u).mp (h hu), fun h u hu ↦ (h_rhs u).mpr (h u hu)⟩

/-- The rows `(0, …, 0, 1, *, …, *)` over the residue field, with the entry `1` at the index `r`. -/
def echelonRows : Finset (Fin N → ResField w) :=
  @TauCeti.echelonRows (ResField w) (.ofFinite (ResField w)) _ _ N r

/-- The rows of `echelonRows r` are those with entry `1` at `r` and `0` before it. -/
lemma mem_echelonRows {u : Fin N → ResField w} :
    u ∈ echelonRows r ↔ u r = 1 ∧ ∀ i < r, u i = 0 := by
  let : Fintype (ResField w) := .ofFinite (ResField w)
  exact TauCeti.mem_echelonRows (ResField w) r

/-- There are `q ^ (N - 1 - r)` rows `(0, …, 0, 1, *, …, *)` with the entry `1` at `r`, where `q` is
the order of the residue field. -/
lemma card_echelonRows : #(echelonRows (w := w) r) = w.q ^ r.rev.val := by
  let : Fintype (ResField w) := .ofFinite (ResField w)
  simpa only [echelonRows, Fintype.card_eq_nat_card, card_ResField] using
    TauCeti.card_echelonRows (ResField w) r

open scoped Classical in
/-- Let `g` lie in `partialCosets r (j + 1)`: it is in the basic double coset of colength `j + 1`
and its lattice `g 𝒪^N` contains the first `r` standard basis vectors. Consider the rows `u` in
`echelonRows r` over the residue field, which are `(0, …, 0, 1, *, …, *)` with the `1` at index `r`.
The number of such `u` in the kernel of the transpose of `g` reduced modulo the maximal ideal is `0`
if `g` also lies in `partialCosets (r + 1) (j + 1)`, and `q ^ j` otherwise, where `q` is the order
of the residue field. -/
lemma card_echelonRows_mem_residueKer (hg : g ∈ partialCosets r (j + 1)) :
    #{u ∈ echelonRows r | u ∈ residueKer (transposeGL g).val} =
      if g ∈ partialCosets (r + 1) (j + 1) then 0 else w.q ^ j := by
  let : Fintype (ResField w) := .ofFinite (ResField w)
  have hg_basic : g ∈ basicDoubleCoset (Fin N) w (j + 1) := hg.left
  have h_low : ∀ u ∈ residueKer (transposeGL g).val, ∀ i < r, u i = 0 :=
    (mem_partialCosets_iff_residueKer hg_basic).mp hg
  have h_iff : g ∈ partialCosets (r + 1) (j + 1) ↔
      ∀ u ∈ residueKer (transposeGL g).val, u r = 0 := by
    rw [mem_partialCosets_iff_residueKer hg_basic]
    refine ⟨fun h u hu ↦ h u hu r (Nat.lt_succ_self r), fun h u hu i hi ↦ ?_⟩
    obtain hi | hi := Nat.lt_succ_iff_lt_or_eq.mp hi
    · exact h_low u hu i hi
    · rw [Fin.ext hi]
      exact h u hu
  have h_dim : finrank (ResField w) (residueKer (transposeGL g).val) = j + 1 :=
    finrank_residueKer (transposeGL_mem_basicDoubleCoset.mpr hg_basic)
  simpa only [echelonRows, h_iff, h_dim, add_tsub_cancel_right, Fintype.card_eq_nat_card,
    card_ResField] using Fin.card_echelonRows_mem_submodule r _ h_low

/-- If `x` is fixed by `GL_N(𝒪)` (`hx`), then `partialHecke ρ m j x` is fixed by the parahoric
subgroup whose blocks are given by the level function `i ↦ i + 1 - m` (truncated subtraction). -/
lemma partialHecke_mem_levelSpace (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) :
    partialHecke ρ m j x ∈ levelSpace ρ (blockParahoric fun i : ℕ ↦ i + 1 - m) := by
  classical
  exact heckeFun_mem_levelSpace hasFiniteCosets_partialCosets
    (fun g k ↦ by simp only [Set.indicator, mul_mem_partialCosets_iff.2 k.property, Pi.one_apply])
    (fun g k ↦ by simp only [one_apply, one_mul, Set.indicator,
      mul_mem_partialCosets_iff.1 k.property, Pi.one_apply])
    hx

/-- Every lattice of colength `0` is `𝒪^N` and contains all basis vectors, so
`partialHecke ρ m 0` fixes a vector `x` fixed by `GL_N(𝒪)`. -/
lemma partialHecke_zero_right (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) :
    partialHecke ρ m 0 x = x := by
  -- Every `g ∈ basicDoubleCoset (Fin N) w 0` is integral with unit determinant, so `g⁻¹` is
  -- integral too.
  have h_cosets : partialCosets m 0 = basicDoubleCoset (Fin N) w 0 :=
    Set.sep_eq_self_iff_mem_true.mpr fun g ⟨hg_int, _, hg_det⟩ b a _ ↦
      (mem_intGL_iff_det.mpr ⟨hg_int, hg_det⟩).isIntMatrix_inv a b
  rw [partialHecke, h_cosets]
  exact heckeGL_zero hx

/-- Let `b` be diagonal with `ϖ` at `r` and `1` elsewhere, and for each row
`u = (0, …, 0, 1, *, …, *)` let `n u ∈ proIwahori` have row `r` equal to `u` modulo the maximal
ideal. Then the sum over these `u` of the indicator of `partialCosets (r + 1) j` at
`((n u)⁻¹ * b)⁻¹ * g` is `q ^ j` times the indicator of `partialCosets r (j + 1)` minus that of
`partialCosets (r + 1) (j + 1)`, at `g`. -/
private lemma sum_echelonRows_indicator_partialCosets_eq (hϖ : v ϖ.val = exp (-1)) (r : Fin N)
    {n : (Fin N → ResField w) → GL (Fin N) (LocField w)}
    (hn_mem : ∀ u : Fin N → ResField w, n u ∈ proIwahori)
    (hn_row : ∀ u ∈ echelonRows r, (n u).val.map residueOrZero r = u)
    (g : GL (Fin N) (LocField w)) :
    ∑ u ∈ echelonRows r,
        (partialCosets (r + 1) j).indicator 1 (((n u)⁻¹ * diagGL (mulSingle r ϖ))⁻¹ * g) =
      (w.q ^ j : ℂ) * ((partialCosets r (j + 1)).indicator 1 g -
        (partialCosets (r + 1) (j + 1)).indicator 1 g) := by
  classical
  set b : GL (Fin N) (LocField w) := diagGL (mulSingle r ϖ)
  have h_shift (g' : GL (Fin N) (LocField w)) : b⁻¹ * g' ∈ partialCosets (r + 1) j ↔
      g' ∈ partialCosets r (j + 1) ∧ g'.val.map residueOrZero r = 0 :=
    inv_mul_mem_partialCosets_iff hϖ r g'
  have hn_fix (u : Fin N → ResField w) :
      n u * g ∈ partialCosets r (j + 1) ↔ g ∈ partialCosets r (j + 1) :=
    mul_mem_partialCosets_iff.left (proIwahori_le_blockParahoric (by lia) (hn_mem u))
  by_cases hg : g ∈ partialCosets r (j + 1)
  · -- `g` is integral, as a member of `basicDoubleCoset`.
    obtain ⟨hg_int, -, -⟩ : g ∈ basicDoubleCoset (Fin N) w (j + 1) := Set.sep_subset _ _ hg
    have h_kills (u : Fin N → ResField w) (hu : u ∈ echelonRows r) :
        (n u * g).val.map residueOrZero r = 0 ↔ u ∈ residueKer (transposeGL g).val := by
      simp [map_residueOrZero_mul (hn_mem u).1.isIntMatrix hg_int, mul_apply_eq_vecMul,
        transpose_map, hn_row u hu]
    simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, Set.indicator, h_shift, hn_fix, hg,
      true_and, Pi.one_apply, sum_boole, filter_congr h_kills,
      card_echelonRows_mem_residueKer r hg]
    split_ifs <;> simp
  · have hg_succ : g ∉ partialCosets (r + 1) (j + 1) := fun ⟨h_basic, h_cols⟩ ↦
      hg ⟨h_basic, fun c a hc ↦ h_cols c a (hc.trans (Nat.lt_succ_self r))⟩
    simp [mul_assoc, h_shift, hn_fix, hg, hg_succ]

/-- For each row `u` over the residue field there is an element `n u` of the pro-`p` Iwahori
subgroup `proIwahori` whose off-diagonal entries vanish outside row `r`, and whose row `r` reduces
to `u` modulo the maximal ideal when `u` lies in `echelonRows r`. -/
private lemma exists_proIwahori_row_eq (r : Fin N) :
    ∃ n : (Fin N → ResField w) → GL (Fin N) (LocField w), (∀ u, n u ∈ proIwahori) ∧
      (∀ u ∈ echelonRows r, (n u).val.map residueOrZero r = u) ∧
      ∀ u, ∀ i ≠ r, ∀ l ≠ i, (n u).val i l = 0 := by
  classical
  -- `M u` is the identity matrix with row `r` replaced by representatives of `u` right of `r`.
  let M (u : Fin N → ResField w) : Matrix (Fin N) (Fin N) (LocField w) :=
    of fun i k ↦ (if k ≤ i ∨ i ≠ r then diagonal 1 i k else (u k).out : LocInt w).val
  have hM_tri (u : Fin N → ResField w) :
      (∀ i k : Fin N, k < i → v (M u i k) < 1) ∧ ∀ i : Fin N, v (M u i i - 1) < 1 := by
    refine ⟨fun i k hk ↦ ?_, fun i ↦ ?_⟩
    · simp only [M, of_apply, hk.le, true_or, ↓reduceIte, diagonal_apply_ne _ hk.ne',
        ZeroMemClass.coe_zero, map_zero, _root_.zero_lt_one]
    · simp only [M, of_apply, le_refl, true_or, ↓reduceIte, diagonal_apply_eq, Pi.one_apply,
        OneMemClass.coe_one, sub_self, map_zero, _root_.zero_lt_one]
  have h_lift (u : Fin N → ResField w) : ∃ g ∈ proIwahori, g.val = M u :=
    exists_proIwahori_coe_eq (M u)
      (fun i k ↦ (if k ≤ i ∨ i ≠ r then diagonal 1 i k else (u k).out : LocInt w).2) (hM_tri u)
  choose n hn_mem hn_val using h_lift
  refine ⟨n, hn_mem, fun u hu ↦ ?_, fun u ↦ by simp +contextual [hn_val, M, eq_comm]⟩
  obtain ⟨h_one, h_zero⟩ := (mem_echelonRows r).mp hu
  ext i
  simp only [hn_val, M, Matrix.map_apply, of_apply, residueOrZero_coe]
  split_ifs with h
  · rcases lt_or_eq_of_le (h.resolve_right (not_not.mpr rfl)) with hi | rfl
    · rw [diagonal_apply_ne _ hi.ne', (IsLocalRing.residue _).map_zero, h_zero i hi]
    · rw [diagonal_apply_eq, Pi.one_apply, (IsLocalRing.residue _).map_one, h_one]
  · exact (u i).out_eq

/-- For any family `n : (Fin N → ResField w) → GL (Fin N) (LocField w)` in `proIwahori` whose
row `r` reduces modulo `ϖ` to `u`, summing `ρ ((n u)⁻¹ * diagGL (mulSingle r ϖ))` applied to
`partialHecke ρ (r + 1) j x` over `u ∈ echelonRows r` equals
`w.q ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x)`. -/
private lemma sum_echelonRows_partialHecke_eq (hϖ : v ϖ.val = exp (-1))
    (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) (r : Fin N) (j : ℕ)
    {n : (Fin N → ResField w) → GL (Fin N) (LocField w)}
    (hn_mem : ∀ u, n u ∈ proIwahori)
    (hn_row : ∀ u ∈ echelonRows r, (n u).val.map residueOrZero r = u) :
    ∑ u ∈ echelonRows r, ρ ((n u)⁻¹ * diagGL (mulSingle r ϖ)) (partialHecke ρ (r + 1) j x) =
      (w.q : ℂ) ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x) := by
  classical
  -- The coefficient of the coset of `g` on the two sides.
  have h_coeff (g : GL (Fin N) (LocField w)) :
      ∑ u ∈ echelonRows r,
          (partialCosets (r + 1) j).indicator 1 (((n u)⁻¹ * diagGL (mulSingle r ϖ))⁻¹ * g) =
        (w.q ^ j : ℂ) * ((partialCosets r (j + 1)).indicator 1 g -
          (partialCosets (r + 1) (j + 1)).indicator 1 g) :=
    sum_echelonRows_indicator_partialCosets_eq hϖ r hn_mem hn_row g
  -- `ρ y` turns the operator of a function `f` into that of `g ↦ f (y⁻¹ * g)`.
  have h_translate (y : GL (Fin N) (LocField w)) :
      heckeFun ρ (localIntGL (Fin N) w) (fun g ↦ (partialCosets (r + 1) j).indicator 1 (y⁻¹ * g)) x
        =
        ρ y (heckeFun ρ (localIntGL (Fin N) w) ((partialCosets (r + 1) j).indicator 1) x) :=
    heckeFun_comp_inv_mul (by simp [Set.indicator]) hx y
  have h_finite (y : GL (Fin N) (LocField w)) : HasFiniteCosets (localIntGL (Fin N) w)
      (fun g ↦ (partialCosets (r + 1) j).indicator (1 : GL (Fin N) (LocField w) → ℂ) (y⁻¹ * g)) :=
    hasFiniteCosets_partialCosets.comp_inv_mul (by simp [Set.indicator]) y
  -- Write both sides as sums over cosets and compare coefficients.
  unfold partialHecke
  -- Each `ρ ((n u)⁻¹ * diagGL (mulSingle r ϖ))` moves into the operator, as a left translate of
  -- the function.
  simp only [← h_translate]
  -- Both sides become one sum over cosets, each term a coefficient times `ρ g`.
  simp only [heckeFun, ← LinearMap.sum_apply, ← LinearMap.sub_apply,
    ← LinearMap.smul_apply, ← finsum_sum_comm, smul_finsum, ← finsum_sub_distrib,
    fun_smul_left hasFiniteCosets_partialCosets, fun_smul_left (h_finite _), implies_true,
    ← sum_smul]
  congr with g
  rw [h_coeff, mul_smul, sub_smul]

/-- The count of hyperplanes. Let `ϖ` be a uniformiser (`v ϖ = exp (-1)`), `q = w.q`, `x` a vector
fixed by `GL_N(𝒪_w)` (`localIntGL`), and `T r j = partialHecke ρ r j`, the sum of `ρ g` over the
cosets in `partialCosets r j`. Let `b` be diagonal with `ϖ` at the index `r` (counted from `0`) and
`1` elsewhere, and let the linear map `ψ` be invariant under `ρ k` for every `k` in the pro-`p`
Iwahori subgroup `proIwahori` whose off-diagonal entries vanish outside row `r`. Then
`q ^ (N - 1 - r) ψ (ρ b (T (r + 1) j x)) = ψ (q ^ j (T r (j + 1) x - T (r + 1) (j + 1) x))`. -/
lemma partialHecke_hyperplane_count_of_invariant (hϖ : v ϖ.val = exp (-1))
    (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) (r : Fin N) {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ψ : V →ₗ[ℂ] W}
    (hψ : ∀ k ∈ proIwahori, (∀ i ≠ r, ∀ l ≠ i, k.val i l = 0) → ∀ z : V, ψ (ρ k z) = ψ z) (j : ℕ) :
    (w.q ^ r.rev.val : ℂ) • ψ (ρ (diagGL (mulSingle r ϖ)) (partialHecke ρ (r + 1) j x)) =
      ψ ((w.q : ℂ) ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x)) := by
  classical
  -- Write `q ^ (N - 1 - r) • ψ ∘ ρ b` as `ψ ∘ ∑ u, ρ ((n u)⁻¹ * b)`, where `n u ∈ proIwahori` has
  -- row `r` congruent to `u = (0, …, 0, 1, *, …, *)` and the other rows of `1`. In this sum a
  -- lattice of `partialCosets r (j + 1)` occurs once for each `u` that kills it modulo `ϖ`: never
  -- if it contains the basis vector `r`, and `q ^ j` times otherwise.
  -- `n u ∈ proIwahori` has row `r` congruent to `u` and the other rows of `1`.
  obtain ⟨n, hn_mem, hn_row, hn_diag⟩ := exists_proIwahori_row_eq (w := w) r
  have hψ_inv (u : Fin N → ResField w) (z : V) : ψ (ρ (n u)⁻¹ z) = ψ z := by
    simpa using (hψ (n u) (hn_mem u) (hn_diag u) (ρ (n u)⁻¹ z)).symm
  have h_sum :
      ∑ u ∈ echelonRows r, ρ ((n u)⁻¹ * diagGL (mulSingle r ϖ)) (partialHecke ρ (r + 1) j x) =
        (w.q : ℂ) ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x) :=
    sum_echelonRows_partialHecke_eq hϖ hx r j hn_mem hn_row
  -- `ψ` does not see `(n u)⁻¹`, and there are `q ^ (N - 1 - r)` rows `u`.
  rw [← h_sum]
  simp [hψ_inv, card_echelonRows, ← Nat.cast_smul_eq_nsmul ℂ]

/-! ### The hyperplane count, Satake's formula and the duality of lattices -/

/-- The count of hyperplanes of `partialHecke_hyperplane_count_of_invariant`, for `ψ` invariant
under `ρ k⁻¹` whenever `k⁻¹ ∈ proIwahori` and `k` has no off-diagonal entry outside row `r`. Write
`T r j` for `partialHecke ρ r j` and `b` for the diagonal matrix with `ϖ` at `r` and `1` elsewhere:
`q ^ (N - 1 - r) ψ (ρ b (T (r + 1) j x)) = ψ (q ^ j (T r (j + 1) x - T (r + 1) (j + 1) x))`. -/
lemma partialHecke_hyperplane_count (hϖ : v ϖ.val = exp (-1))
    (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) (r : Fin N) {W : Type*} [AddCommGroup W]
    [Module ℂ W] {ψ : V →ₗ[ℂ] W}
    (hψ : ∀ k : GL (Fin N) (LocField w), (∀ i ≠ r, ∀ l ≠ i, k.val i l = 0) →
      k⁻¹ ∈ proIwahori → ∀ z : V, ψ (ρ k⁻¹ z) = ψ z)
    (j : ℕ) :
    (w.q ^ r.rev.val : ℂ) • ψ (ρ (diagGL (mulSingle r ϖ)) (partialHecke ρ (r + 1) j x)) =
      ψ ((w.q : ℂ) ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x)) := by
  refine partialHecke_hyperplane_count_of_invariant hϖ hx r (fun k hk h_diag z ↦ ?_) j
  -- apply the invariance to `k⁻¹ ∈ proIwahori` and the vector `ρ k z`
  simpa using (hψ k h_diag (inv_mem hk) (ρ k z)).symm

/-- Let `ϖ` be a uniformiser with `v ϖ = exp (-1)` and `t` the diagonal with `ϖ` at the index `i`
and `1` elsewhere. For `b < a`, either `v (t b) ≤ v (t a)`, or
`a + 1 - (i + 1) ≤ b + 1 - (i + 1)` (truncated subtraction) and `v (t b) ≤ v (t a) * exp 1`. -/
private lemma valuation_mulSingle_le_or (hϖ : v ϖ.val = exp (-1)) {i : ℕ} (hi : i < N)
    {a b : Fin N} (hba : b < a) :
    v ((mulSingle ⟨i, hi⟩ ϖ : Fin N → (LocField w)ˣ) b).val ≤
        v ((mulSingle ⟨i, hi⟩ ϖ : Fin N → (LocField w)ˣ) a).val ∨
      a.val + 1 - (i + 1) ≤ b.val + 1 - (i + 1) ∧
        v ((mulSingle ⟨i, hi⟩ ϖ : Fin N → (LocField w)ˣ) b).val ≤
          v ((mulSingle ⟨i, hi⟩ ϖ : Fin N → (LocField w)ˣ) a).val * exp 1 := by
  by_cases hb : b = ⟨i, hi⟩
  · left
    have ha : a ≠ ⟨i, hi⟩ := by rintro rfl; exact hba.ne hb
    rw [hb, mulSingle_eq_same, mulSingle_eq_of_ne ha, hϖ, Units.val_one, map_one, ← exp_zero]
    exact exp_le_exp.mpr (by decide)
  · by_cases ha : a = ⟨i, hi⟩
    · right
      refine ⟨by rw [ha, Fin.val_mk, Nat.sub_self]; exact Nat.zero_le _, ?_⟩
      rw [ha, mulSingle_eq_same, mulSingle_eq_of_ne hb, hϖ, Units.val_one, map_one,
        ← exp_add, neg_add_cancel, exp_zero]
    · left
      rw [mulSingle_eq_of_ne ha, mulSingle_eq_of_ne hb]

open Multiset in
/-- Satake's formula, in stages. Let `ρ` be a smooth representation of `GL_N` over the completion at
`w`, `ϖ` a uniformiser (`v ϖ = exp (-1)`), `q = w.q`, `x` fixed by `GL_N(𝒪_w)` (`localIntGL`),
`r ≤ N`, and `l` an exponent (`New.IsExponent`) for the torus character `New.torusChar θ`; put
`y i = θ i ϖ`. Then `l (partialHecke ρ r j x)` (the sum of `ρ g` over the cosets in
`partialCosets r j`) is `e_j (y r, …, y (N - 1)) / q ^ (j (j - 1) / 2)` times `l x`, with `e_j` the
elementary symmetric function. The case `r = 0` is Satake's formula for the `j`-th Hecke operator of
`GL_N`. -/
lemma IsExponent.apply_partialHecke (hϖ : v ϖ.val = exp (-1))
    (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) [IsSmoothRep ρ] {θ : Fin N → (LocField w)ˣ →* ℂˣ}
    {l : Rep.of ρ →ₗ[ℂ] ℂ} (hl : IsExponent (Rep.of ρ) (torusChar θ) l) {r : ℕ} (hr_le : r ≤ N) :
    ∀ j : ℕ, l (partialHecke ρ r j x) =
      esymm ((List.ofFn fun i : Fin N ↦ (θ i ϖ).val).drop r) j / w.q ^ j.choose 2 * l x := by
  -- Descend in `r` from `r = N`. The count of hyperplanes for `ψ = l` becomes the
  -- recursion `e_{j+1}(y_r, …) = e_{j+1}(y_{r+1}, …) + y_r e_j(y_{r+1}, …)`.
  intro j
  induction hr_le using Nat.decreasingInduction generalizing j with
  | self => cases j <;> simp [partialHecke_zero_right hx, esymm]
  | of_succ r hr ih =>
    obtain _ | j := j
    · simp [partialHecke_zero_right hx, esymm]
    have hq : (w.q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr w.q_ne_zero
    set t : Fin N → (LocField w)ˣ := mulSingle ⟨r, hr⟩ ϖ
    -- the valuations of the entries of `t`, against the levels `i + 1 - (r + 1)` of the
    -- parahoric subgroup that fixes `partialHecke ρ (r + 1) j x`
    have h_levels : ∀ a b : Fin N, b < a → v (t b).val ≤ v (t a).val ∨
        a.val + 1 - (r + 1) ≤ b.val + 1 - (r + 1) ∧ v (t b).val ≤ v (t a).val * exp 1 :=
      fun a b hba ↦ valuation_mulSingle_le_or hϖ hr hba
    -- the eigenvalue of the diagonal matrix with `ϖ` at `r`, on a vector fixed by the parahoric
    have h_eigen : l (ρ (diagGL t) (partialHecke ρ (r + 1) j x)) =
        θ ⟨r, hr⟩ ϖ / w.q ^ (N - (r + 1)) * l (partialHecke ρ (r + 1) j x) := by
      simpa [t, coe_normAbsChar_locField, norm_locField_eq_q_zpow, hϖ, div_eq_mul_inv] using
        hl.apply_monomial_translate hϖ (partialHecke_mem_levelSpace hx (m := r + 1) (j := j))
          And.left 1 h_levels
    -- divide the count of hyperplanes by `q ^ j`; the factors `q ^ (N - (r + 1))` cancel
    have h_rec : l (partialHecke ρ r (j + 1) x) = l (partialHecke ρ (r + 1) (j + 1) x) +
        θ ⟨r, hr⟩ ϖ / w.q ^ j * l (partialHecke ρ (r + 1) j x) := by
      have h_count : (w.q ^ (N - (r + 1)) : ℂ) • l (ρ (diagGL t) (partialHecke ρ (r + 1) j x)) =
          l ((w.q : ℂ) ^ j • (partialHecke ρ r (j + 1) x - partialHecke ρ (r + 1) (j + 1) x)) :=
        partialHecke_hyperplane_count_of_invariant hϖ hx ⟨r, hr⟩
          (fun k hk _ ↦ hl.apply_proIwahori k hk) j
      rw [h_eigen, map_smul, map_sub, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        mul_div_cancel₀ _ (pow_ne_zero _ hq)] at h_count
      have h_div := congrArg (· / (w.q : ℂ) ^ j) h_count
      rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hq), mul_div_right_comm] at h_div
      exact eq_add_of_sub_eq' h_div.symm
    rw [h_rec, ih, ih, List.drop_eq_getElem_cons (i := r) (by simpa using hr)]
    -- `e_{j+1}(y_r ::ₘ s) = e_{j+1}(s) + y_r e_j(s)` and `(j + 1).choose 2 = j.choose 2 + j`
    simp [esymm, sum_map_mul_left, Nat.choose, ← cons_coe, pow_add, div_eq_mul_inv]
    ring

/-- The diagonal in lattice duality has valuation `exp (-(i + j))`, so it exchanges the two
determinant conditions. -/
private lemma dual_partialCosets_det_iff (hϖ : v ϖ.val = exp (-1)) {i : ℕ}
    (h_sum : m + (i + j) = N) :
    v ((diagGL fun a : Fin N ↦ if a.val < m then 1 else ϖ⁻¹)⁻¹ * invTransposeGL g).val.det =
      exp (-(i : ℤ)) ↔ v g.val.det = exp (-(j : ℤ)) := by
  set c := diagGL (fun a : Fin N ↦ if a.val < m then 1 else ϖ⁻¹) with hc
  have h_prod_c :
      ∏ a : Fin N, v (if a.val < m then (1 : (LocField w)ˣ) else ϖ⁻¹)⁻¹.val =
        exp (-((i + j : ℕ) : ℤ)) := by
    subst h_sum
    -- The first m diagonal factors are 1; each of the remaining i + j has valuation exp (-1).
    have tail (a : Fin (i + j)) : ¬ m + a.val < m := by omega
    simp [Fin.prod_univ_add, tail, hϖ, ← WithZero.exp_nsmul]
  have h_det :
      v (c⁻¹ * invTransposeGL g).val.det = exp (-((i + j : ℕ) : ℤ)) * (v g.val.det)⁻¹ := by
    rw [Units.val_mul, Matrix.det_mul, map_mul, hc, ← map_inv, coe_diagGL, Matrix.det_diagonal,
      map_prod, det_invTransposeGL, Units.val_inv_eq_inv_val,
      Matrix.GeneralLinearGroup.val_det_apply, map_inv₀]
    simp only [Pi.inv_apply, h_prod_c]
  have h_ne : v g.val.det ≠ 0 := by simp [-det_unique, GeneralLinearGroup.det_ne_zero]
  rw [h_det, Nat.cast_add, neg_add, exp_add, mul_assoc, mul_eq_left₀ exp_pos.ne',
    ← div_eq_mul_inv, div_eq_one_iff_eq h_ne, eq_comm]

/-- For a uniformiser `ϖ` and `m + (i + j) = N`, the duality involution `g ↦ c⁻¹ * (gᵀ)⁻¹`,
where `c = diag (1, …, 1, ϖ⁻¹, …, ϖ⁻¹)` has `m` entries `1`, sends `partialCosets m j` into
`partialCosets m i`. -/
private lemma inv_mul_invTransposeGL_mem_partialCosets (hϖ : v ϖ.val = exp (-1)) {i : ℕ}
    (h_sum : m + (i + j) = N) :
    g ∈ partialCosets m j →
      (diagGL fun a : Fin N ↦ if a.val < m then 1 else ϖ⁻¹)⁻¹ * invTransposeGL g ∈
        partialCosets m i := by
  set c := diagGL (fun a : Fin N ↦ if a.val < m then 1 else ϖ⁻¹) with hc
  have h_inv_val : v ϖ⁻¹.val = exp 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hϖ, WithZero.exp_neg, inv_inv]
  have h_mul (a b : Fin N) :
      (c⁻¹ * invTransposeGL g).val a b = (if a.val < m then 1 else ϖ.val) * g⁻¹.val b a := by
    rw [Units.val_mul, hc, ← map_inv, coe_diagGL, diagonal_mul, Pi.inv_apply,
      invTransposeGL_apply]
    dsimp only [transposeGL]
    rw [transpose_apply]
    split_ifs <;> simp
  have h_im (a b : Fin N) :
      ((c⁻¹ * invTransposeGL g)⁻¹).val a b =
        g.val b a * (if b.val < m then 1 else ϖ⁻¹.val) := by
    rw [_root_.mul_inv_rev, inv_inv, ← map_inv, Units.val_mul, hc, coe_diagGL, mul_diagonal,
      invTransposeGL_apply, inv_inv]
    dsimp only [transposeGL]
    rw [transpose_apply]
    split_ifs <;> simp
  intro hg
  obtain ⟨h_entries, h_inv, h_det⟩ := mem_partialCosets_iff_entry_bounds.mp hg
  refine mem_partialCosets_iff_entry_bounds.mpr
    ⟨fun a b ↦ ?_, fun a b ↦ ?_, (dual_partialCosets_det_iff hϖ h_sum).2 h_det⟩
  · -- Each row of the dual lattice comes from a column of the original inverse.
    rw [h_mul, map_mul]
    by_cases ha : a.val < m
    · simpa [ha] using h_inv b a
    · simpa only [ha, ↓reduceIte, hϖ, WithZero.exp_neg,
        inv_mul_le_iff₀ (exp_pos (a := (1 : ℤ))), mul_one] using h_inv b a
  · rw [h_im, map_mul]
    by_cases hb : b.val < m
    · simpa [hb] using h_entries b a
    · simp only [hb, ↓reduceIte, h_inv_val]
      simpa only [one_mul] using
        (mul_le_mul_iff_left₀ (exp_pos (a := (1 : ℤ))) (b := v (g.val b a)) (c := 1)).2
          (h_entries b a)

/-- Duality on `partialCosets`: for a uniformiser `ϖ`, `m + (i + j) = N`, and the diagonal matrix
`c = diag (1, …, 1, ϖ⁻¹, …, ϖ⁻¹)` with `m` entries equal to `1`, the involution
`g ↦ c⁻¹ * (gᵀ)⁻¹` maps `partialCosets m j` into `partialCosets m i` and back. -/
lemma mem_partialCosets_invTransposeGL_iff (hϖ : v ϖ.val = exp (-1)) {i : ℕ}
    (h_sum : m + (i + j) = N) :
    g ∈ partialCosets m j ↔
      (diagGL fun a : Fin N ↦ if a.val < m then 1 else ϖ⁻¹)⁻¹ * invTransposeGL g ∈
        partialCosets m i := by
  set c := diagGL (fun a : Fin N ↦ if a.val < m then 1 else ϖ⁻¹)
  -- Dualizing twice recovers the original lattice. For the converse, exchange the two indices.
  refine ⟨inv_mul_invTransposeGL_mem_partialCosets hϖ h_sum, fun h ↦ ?_⟩
  have hc_inv : invTransposeGL c = c⁻¹ := Units.ext (Matrix.diagonal_transpose _)
  have h_back := inv_mul_invTransposeGL_mem_partialCosets hϖ (i := j) (by rwa [Nat.add_comm j i]) h
  rwa [map_mul, map_inv, hc_inv, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul,
    show invTransposeGL (invTransposeGL g) = g from invTransposeGL.symm_apply_apply g] at h_back

/-- Duality of lattices. Let `ϖ` be a uniformiser, `x` a vector fixed by `GL N (𝒪)`, and
`m + i + j = N`. The operator `partialHecke _ m j` of the representation `g ↦ ρ (gᵀ)⁻¹` sends `x`
to `partialHecke ρ m i x` followed by the diagonal matrix with `m` entries `1` and then `ϖ⁻¹`. -/
lemma partialHecke_dual (hϖ : v ϖ.val = exp (-1)) {m : ℕ} {x : V}
    (hx : x ∈ levelSpace ρ (localIntGL (Fin N) w)) (i : ℕ) (h_sum : m + (i + j) = N) :
    partialHecke (ρ.comp invTransposeGL.toMonoidHom) m j x =
      ρ (diagGL fun a : Fin N ↦ if a.val < m then 1 else ϖ⁻¹) (partialHecke ρ m i x) := by
  classical
  set c := diagGL (fun a : Fin N ↦ if a.val < m then 1 else ϖ⁻¹)
  -- The two side conditions of `heckeFun_comp` are the right invariance of the translated
  -- indicator and `mem_partialCosets_invTransposeGL_iff` read on indicators.
  calc
    _ = heckeFun ρ (localIntGL (Fin N) w) (fun g ↦ (partialCosets m i).indicator 1 (c⁻¹ * g)) x :=
      heckeFun_comp _ (by simp [← mul_assoc, Set.indicator]) hx hasFiniteCosets_partialCosets
        invTransposeGL.surjective invTransposeGL_mem_intGL (fun _ ↦ rfl)
        (fun g ↦ by
          simp only [Set.indicator_apply, MulEquiv.coe_toMonoidHom,
            mem_partialCosets_invTransposeGL_iff hϖ h_sum, c, Pi.one_apply])
    _ = _ := heckeFun_comp_inv_mul (by simp [Set.indicator]) hx c

end New

end HeckeCounts

end
